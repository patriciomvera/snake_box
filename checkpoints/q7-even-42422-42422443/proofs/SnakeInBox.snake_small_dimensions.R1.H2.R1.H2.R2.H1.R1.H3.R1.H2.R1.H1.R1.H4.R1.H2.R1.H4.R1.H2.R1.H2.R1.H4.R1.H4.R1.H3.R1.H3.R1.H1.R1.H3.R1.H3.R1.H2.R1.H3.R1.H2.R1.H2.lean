import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1
import Mathlib
namespace Q7.Orbit112466
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem balance (w : List Nat) (bounds : ∀ x ∈ w, x < 64)
    (pairs : paired w) : 2 * w.countP odd6 = w.length := by
  match w with
  | [] => simp
  | [_] => exact False.elim pairs
  | x :: y :: xs =>
    have ih := balance xs (fun z hz => bounds z (by simp [hz])) pairs.2
    have f := flip x y (bounds x (by simp)) pairs.1
    cases ex : odd6 x <;> cases ey : odd6 y <;>
      simp [ex,ey] at f ⊢ <;> omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
-- true indexes odd holes (the two even ports).
def fstPort (b : Bool) : Nat := if b then 0 else 52
def sndPort (b : Bool) : Nat := if b then 3 else 56
def common (b : Bool) : List Nat := if b then [1,2] else [48,60]
def exclL (b : Bool) : List Nat := if b then [4,8,16,32] else [20,36,53,54]
def exclR (b : Bool) : List Nat := if b then [7,11,19,35] else [24,40,57,58]
def region (b : Bool) := common b ++ exclL b ++ exclR b
def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
def outside (b : Bool) := (columns b).filter (fun x => !(region b).contains x)
def missing (w l : List Nat) := (l.filter (fun x => !w.contains x)).length

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem balanceBoth (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w) (b : Bool) : missing w (columns b) = 8 := by
  have no : (columns b).Nodup := List.nodup_range.sublist List.filter_sublist
  have bal := balance w bounds pairs
  have cnt : w.countP (fun x => odd6 x == b) = 24 := by
    have splitCount (l : List Nat) :
        l.countP odd6 + l.countP (fun x => !odd6 x) = l.length := by
      induction l with
      | nil => simp
      | cons x xs ih => cases e : odd6 x <;> simp [e] <;> omega
    have := splitCount w
    cases b
    · simp; change w.countP (fun x => !odd6 x) = 24; omega
    · simp; change w.countP odd6 = 24; omega
  have eq : ((columns b).filter w.contains).length = w.countP (fun x => odd6 x == b) := by
    rw [List.countP_eq_length_filter]
    apply Nat.le_antisymm
    · apply List.Nodup.length_le_of_subset (no.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem] at hx ⊢
      exact ⟨hx.2,hx.1.2⟩
    · apply List.Nodup.length_le_of_subset (nd.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem,List.mem_range] at hx ⊢
      exact ⟨⟨bounds x hx.1,hx.2⟩,hx.1⟩
  have part := partition (columns b) w (fun _ => true)
  have trivialFilter (l : List Nat) : l.filter (fun _ => true) = l := by
    induction l with
    | nil => rfl
    | cons x xs ih => simp [ih]
  simp only [List.countP_eq_length_filter, trivialFilter] at part
  have total : (columns b).length = 32 := by cases b <;> decide
  unfold missing
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem missing_append (w a b : List Nat) :
    missing w (a++b) = missing w a + missing w b := by simp [missing,List.filter_append]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem demand (w ns : List Nat) (x : Nat) (nsOk : ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y)
    (degree : w.countP (adjacent x) ≤ 2) : 4 ≤ missing w ns := by
  have part := partition ns w (adjacent x)
  have all (l : List Nat) (h : ∀ y ∈ l, adjacent x y) : l.countP (adjacent x) = l.length := by
    induction l with
    | nil => rfl
    | cons y ys ih =>
      simp [h y (by simp),ih (fun z hz => h z (by simp [hz]))]
  have sub := subsetCount ns w (adjacent x) nsOk.1
  rw [all ns nsOk.2.2,all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1),
    all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at part
  rw [all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at sub
  unfold missing; omega

-- A reusable local statement. The two lists of six distinct neighbors
-- certify the decomposition directly, without choosing a cube isometry.
def neighborhood (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y
instance (x ns) : Decidable (neighborhood x ns) := by unfold neighborhood; infer_instance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem exclusive_demand (w : List Nat) (x y : Nat) (shared left right : List Nat)
    (nx : neighborhood x (shared ++ left)) (ny : neighborhood y (shared ++ right))
    (dx : w.countP (adjacent x) ≤ 2) (dy : w.countP (adjacent y) ≤ 2) :
    4 - missing w shared ≤ missing w left ∧
    4 - missing w shared ≤ missing w right := by
  have a := demand w _ x nx dx
  have c := demand w _ y ny dy
  rw [missing_append] at a c
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pair_geometry (b : Bool) :
    odd6 (fstPort b) = odd6 (sndPort b) ∧
    (List.range 6).countP (fstPort b ^^^ sndPort b).testBit = 2 ∧
    (common b).length = 2 ∧ (exclL b).length = 4 ∧ (exclR b).length = 4 ∧
    (region b).Nodup ∧
    neighborhood (fstPort b) (common b ++ exclL b) ∧
    neighborhood (sndPort b) (common b ++ exclR b) := by
  cases b <;> decide

structure PoolCut (w : List Nat) (b : Bool) : Prop where
  eight : missing w (columns b) = 8
  left : 4 - missing w (common b) ≤ missing w (exclL b)
  right : 4 - missing w (common b) ≤ missing w (exclR b)
  outer : missing w (outside b) ≤ missing w (common b)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,3,52,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs b
  obtain ⟨_,_,_,_,_,_,nx,ny⟩ := pair_geometry b
  obtain ⟨dl,dr⟩ := exclusive_demand w _ _ _ _ _ nx ny
    (degree _ (by cases b <;> decide)) (degree _ (by cases b <;> decide))
  have sub : region b ++ outside b ⊆ columns b := by cases b <;> decide
  have nod : (region b ++ outside b).Nodup := by cases b <;> decide
  have bound : missing w (region b ++ outside b) ≤ missing w (columns b) := by
    apply List.Nodup.length_le_of_subset (nod.sublist List.filter_sublist)
    intro x hx
    obtain ⟨m,u⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨sub m,u⟩
  simp only [region,missing_append] at bound
  exact ⟨eight,dl,dr,by omega⟩
end Q7.Orbit112466
namespace Q7.Orbit112466
abbrev Path := Fin 52 → Bool × Fin 64
abbrev pack (x : Fin 64) := x.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_lt (x : Fin 64) : pack x < 64 := x.isLt
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_injective : Function.Injective pack := fun _ _ e => Fin.ext e
abbrev col (p : Path) (i : Fin 52) := pack (p i).2
abbrev Good (p : Path) := Function.Injective p ∧ ∀ i j,
  ((p i).1=(p j).1 ∧ adjacent (col p i) (col p j)) ∨ ((p i).1≠(p j).1 ∧ (p i).2=(p j).2) ↔
  i.val+1=j.val ∨ j.val+1=i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adj_pack (x y : Fin 64) : adjacent (pack x) (pack y) ↔ adjacent (pack x) (pack y) := Iff.rfl
def Ports (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47) :=
  [col p ⟨a,by omega⟩,col p ⟨a+1+b+1,by omega⟩,
   col p ⟨a+1+b+1+c,by omega⟩,col p ⟨a+1+b+1+c+1+d+1,by omega⟩]

def side (p : Path) (k l m n : Nat) (i : Nat) :=
  if i ≤ k ∨ (l < i ∧ i ≤ m) ∨ n < i then (p 0).1 else !(p 0).1


def Shape (p : Path) (a b c d e : Nat) :=
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sides (p : Path) (a b c d e : Nat) (_ : a+b+c+d+e=47) (sh : Shape p a b c d e) :
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val := sh
structure Cuts where
  k : Nat
  l : Nat
  m : Nat
  n : Nat
  kl : k+1 < l
  lm : l+1 < m
  mn : m+1 < n
  hi : n < 51

def Cuts.cross (t : Cuts) (i : Nat) := i=t.k ∨ i=t.l ∨ i=t.m ∨ i=t.n
def Cuts.rank (t : Cuts) (i : Nat) :=
  if i ≤ t.k then i else if i ≤ t.l then i-1 else if i ≤ t.m then i-2 else if i ≤ t.n then i-3 else i-4

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem step (t : Cuts) (p : Path) (ord : Good p)
    (sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val)
    (i j : Fin 52) (ij : i.val+1=j.val) :
    (t.cross i.val ∧ t.rank i.val = t.rank j.val ∧ col p i = col p j ∧ (p i).1 ≠ (p j).1) ∨
    (¬t.cross i.val ∧ t.rank i.val + 1 = t.rank j.val ∧ adjacent (col p i) (col p j)) := by
  have a := t.kl
  have b := t.lm
  have c := t.mn
  have dh : (p i).1 ≠ (p j).1 ↔ t.cross i.val := by
    rw [sh,sh]
    unfold side Cuts.cross
    split <;> split <;> simp <;> omega
  rcases (ord.2 i j).mpr (Or.inl ij) with h | h
  · have nc := mt dh.mpr (fun z => z h.1)
    refine Or.inr ⟨nc,?_,(adj_pack _ _).mpr h.2⟩
    unfold Cuts.cross at nc
    unfold Cuts.rank
    repeat' first | omega | split
  · have cr := dh.mp h.1
    refine Or.inl ⟨cr,?_,congrArg pack h.2,h.1⟩
    unfold Cuts.cross at cr
    unfold Cuts.rank
    repeat' first | omega | split

def Cuts.pick (t : Cuts) (i : Fin 48) : Fin 52 :=
  ⟨if i.val ≤ t.k then i.val else if i.val+1 ≤ t.l then i.val+1 else
    if i.val+2 ≤ t.m then i.val+2 else if i.val+3 ≤ t.n then i.val+3 else i.val+4,
    by repeat' first | omega | split⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.right (t : Cuts) (i : Fin 48) : t.rank (t.pick i) = i.val := by
  unfold pick rank
  simp only
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.bound (t : Cuts) (i : Fin 52) : t.rank i.val < 48 := by
  have := t.kl; have := t.lm; have := t.mn; have := t.hi
  unfold rank
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.fiber (t : Cuts) (i j : Fin 52) (le : i.val < j.val) :
    t.rank i.val = t.rank j.val → i.val+1=j.val := by
  have := t.kl; have := t.lm; have := t.mn
  unfold rank
  repeat' first | omega | split | intro

structure Trace (t : Cuts) (p : Path) : Prop where
  ord : Good p
  sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val

variable {t : Cuts} {p : Path}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.same (h : Trace t p) (i j : Fin 52) :
    col p i = col p j ↔ t.rank i.val = t.rank j.val := by
  have f : ∀ u v : Fin 52, u.val + 1 = v.val →
      (col p u = col p v ↔ t.rank u.val = t.rank v.val) := by
    intro u v uv
    rcases step t p h.ord h.sh u v uv with a|a
    · exact iff_of_true a.2.2.1 a.2.1
    · have ne : col p u ≠ col p v := by
        intro eq
        have ad := a.2.2
        rw [eq, adjacent,Nat.xor_self] at ad
        contradiction
      exact iff_of_false ne (by have := a.2.1; omega)
  constructor
  · intro eq
    by_cases s : (p i).1 = (p j).1
    · rw [h.ord.1 (Prod.ext s (pack_injective eq))]
    rcases (h.ord.2 i j).mp (Or.inr ⟨s,pack_injective eq⟩) with a|a
    · exact (f i j a).mp eq
    · exact ((f j i a).mp eq.symm).symm
  · intro e
    by_cases l : i.val < j.val
    · exact (f i j (t.fiber i j l e)).mpr e
    by_cases g : j.val < i.val
    · exact ((f j i (t.fiber j i g e.symm)).mpr e.symm).symm
    rw [show i=j from Fin.ext (by omega)]

def walk (t : Cuts) (p : Path) := List.ofFn fun i : Fin 48 => col p (t.pick i)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.mem (h : Trace t p) (x : Nat) : x ∈ walk t p ↔ ∃ i, col p i = x := by
  rw [walk,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩; exact ⟨_,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨⟨_,t.bound i⟩,(h.same _ _).mpr (t.right _)⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.nd (h : Trace t p) : (walk t p).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt eq
  simp only [walk,List.getElem_ofFn] at eq
  have e := (h.same _ _).mp eq
  rw [t.right,t.right] at e
  exact Nat.ne_of_lt lt e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem paired_fn {n : Nat} (f : Fin n → Nat) (even : n%2 = 0)
    (adj : ∀ i j, i.val+1=j.val → adjacent (f i) (f j)) : paired (List.ofFn f) := by
  match n with
  | 0 => simp [paired]
  | 1 => omega
  | n+2 =>
    rw [List.ofFn_succ,List.ofFn_succ,paired]
    exact ⟨adj 0 (Fin.succ 0) rfl,paired_fn _ (by omega) (fun i j e =>
      adj i.succ.succ j.succ.succ (by simp; omega))⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.pairs (h : Trace t p) : paired (walk t p) := by
  apply paired_fn _ (by decide)
  intro i j ij
  have r := t.right j
  have pos : 0 < (t.pick j).val := by
    apply Classical.byContradiction; intro e
    rw [show (t.pick j).val=0 by omega] at r
    simp [Cuts.rank] at r
    omega
  let v : Fin 52 := ⟨(t.pick j).val - 1,by omega⟩
  have ev : v.val+1=(t.pick j).val := by simp [v]; omega
  rcases step t p h.ord h.sh v (t.pick j) ev with a|a
  · have ne : (t.pick j).val ≠ 0 := by omega
    have pick_first : ∀ u : Fin 52, t.rank u.val = j.val → (t.pick j).val ≤ u.val := by
      intro u
      unfold Cuts.rank Cuts.pick
      simp only
      repeat' first | omega | split | intro
    have := pick_first v (a.2.1.trans r)
    omega
  · have eq := (h.same v (t.pick i)).mpr (by rw [t.right]; have := a.2.1; omega)
    rw [← eq]
    exact a.2.2

def Double (p : Path) (x : Nat) := ∃ i j : Fin 52, i.val+1=j.val ∧
  col p i = x ∧ col p j = x ∧ (p i).1 ≠ (p j).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.doubled (h : Trace t p) (i : Fin 52) (cr : t.cross i.val) : Double p (col p i) := by
  have b : i.val < 51 := by
    have := t.kl; have := t.lm; have := t.mn; have := t.hi
    unfold Cuts.cross at cr
    omega
  let j : Fin 52 := ⟨i.val+1,by omega⟩
  rcases step t p h.ord h.sh i j rfl with a|a
  · exact ⟨i,j,rfl,rfl,a.2.2.1.symm,a.2.2.2⟩
  · exact (a.1 cr).elim

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.degree (h : Trace t p) (x : Nat) (dbl : Double p x) :
    (walk t p).countP (adjacent x) ≤ 2 := by
  obtain ⟨i,j,ij,ci,cj,ne⟩ := dbl
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(j.val+1)%52,by omega⟩
  rw [List.countP_eq_length_filter]
  suffices sub : (walk t p).filter (adjacent x) ⊆ [col p l,col p r] from
    (h.nd.sublist List.filter_sublist).length_le_of_subset sub
  intro y mem
  obtain ⟨m,a⟩ := List.mem_filter.mp mem
  obtain ⟨v,rfl⟩ := (h.mem y).mp m
  have sep : col p v ≠ x := by
    intro eq
    rw [eq,adjacent,Nat.xor_self] at a
    contradiction
  have vi : v ≠ i := fun e => sep (e ▸ ci)
  have vj : v ≠ j := fun e => sep (e ▸ cj)
  have close : ∀ u, col p u = x → (p u).1 = (p v).1 →
      u.val+1=v.val ∨ v.val+1=u.val := by
    intro u c s
    rw [← c] at a
    exact (h.ord.2 u v).mp (Or.inl ⟨s,(adj_pack _ _).mp a⟩)
  by_cases si : (p i).1 = (p v).1
  · have := close i ci si
    have eq : v = l := Fin.ext (by simp [l]; omega)
    exact List.mem_cons.mpr (Or.inl (congrArg (col p) eq))
  · have sj : (p j).1 = (p v).1 := by
      cases e : (p i).1 <;> cases f : (p j).1 <;> cases g : (p v).1 <;> simp_all
    have := close j cj sj
    have eq : v = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show j.val+1<52 by omega)]; omega)
    simp [eq]

def cutsOf (a b c d e : Nat) (len : a+b+c+d+e=47) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) :
    Cuts := ⟨a,a+b+1,a+b+c+2,a+b+c+d+3,by omega,by omega,by omega,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem port_double {a b c d e : Nat} {len : a+b+c+d+e=47} {hb : 2≤b} {hc : 2≤c} {hd : 2≤d}
    (h : Trace (cutsOf a b c d e len hb hc hd) p) (x : Nat)
    (hx : x ∈ Ports p a b c d e len) : Double p x := by
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false] at hx
  have after : ∀ i : Fin 52, i.val = a+1+b+1 ∨ i.val = a+1+b+1+c+1+d+1 → Double p (col p i) := by
    intro i e1
    let j : Fin 52 := ⟨i.val-1,by omega⟩
    have cr : (cutsOf a b c d e len hb hc hd).cross j.val := by
      simp only [Cuts.cross,cutsOf,j]
      rcases e1 with e1|e1
      · right; left; omega
      · right; right; right; omega
    rcases step _ _ h.ord h.sh j i (by simp [j]; omega) with g|g
    · rw [← g.2.2.1]; exact h.doubled j cr
    · exact (g.1 cr).elim
  rcases hx with rfl|rfl|rfl|rfl
  · exact h.doubled _ (Or.inl rfl)
  · exact after _ (Or.inl rfl)
  · apply h.doubled; right; right; left; simp [cutsOf]; omega
  · exact after _ (Or.inr rfl)

end Q7.Orbit112466
namespace Cert112466
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

def pos (i : Nat) := 2^(2*i)
def neg (i : Nat) := 2^(2*i+1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem resolve (f : Nat → Bool) (a b i : Nat) (u : Valid f a) (v : Valid f b) :
    Valid f ((a ^^^ pos i) ||| (b ^^^ neg i)) := by
  obtain ⟨x,hx,ex⟩ := u
  obtain ⟨y,hy,ey⟩ := v
  by_cases h : 2*i=x
  · by_cases g : 2*i+1=y
    · subst x y
      rw [show 2*i/2=i by omega,show 2*i%2=0 by omega] at ex
      rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega] at ey
      simp_all
    · exact ⟨y,by simp [Nat.testBit_or,Nat.testBit_xor,neg,g,hy],ey⟩
  · exact ⟨x,by simp [Nat.testBit_or,Nat.testBit_xor,pos,h,hx],ex⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem empty (f : Nat → Bool) (h : Valid f 0) : False := by
  obtain ⟨k,hk,_⟩ := h
  simp at hk
end Cert112466
namespace Cert112466
open Q7.Orbit112466
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,3,52,56]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

structure Model (f : Assignment) : Prop where
  port : ∀ x s, x ∈ ports → s < 2 → f (slot x s) = true
  sep : ∀ x, x < 64 → x ∉ ports → f (slot x 0) = true → f (slot x 1) = true → False
  upper : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 2 else 3) → f (slot x s) = true →
    (∀ y ∈ ns, f (slot y s) = true) → False
  lower : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 6 else 5) → f (slot x s) = true →
    (s = 0 ∧ f (endpoint x) = true) ∨ ∃ y ∈ ns, f (slot y s) = true
  bit : ∀ x i, x < 64 → i < 6 → f (endpoint x) = true → f (digit x i) = true
  conflict : ∀ k, k < 12 → f (193+2*k) = true → f (194+2*k) = true → False
  limit : ∀ b xs cs, xs.Nodup → cs.Nodup → xs ⊆ outside b → cs ⊆ common b →
    xs.length + cs.length = 3 → (∀ y ∈ cs, present f y) → ∃ x ∈ xs, present f x

def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

namespace Model
variable {f : Assignment} (m : Model f)
include m
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pinC (x s : Nat) (h : x ∈ ports ∧ s < 2) : Valid f (pos (slot x s)) :=
  posOk (m.port x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sepC (x : Nat) (h : x < 64 ∧ x ∉ ports) : Valid f (neg (slot x 0) ||| neg (slot x 1)) := by
  by_cases a : f (slot x 0)
  · exact right (negOk (m.sep x h.1 h.2 a))
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem upC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 2 else 3)) :
    Valid f (neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · apply right
    apply Classical.byContradiction
    intro no
    apply m.upper x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a
    intro y hy
    exact Classical.byContradiction (fun ne => no (anyOk (g:=fun z => neg (slot z s)) hy (negOk ne)))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem lowC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 6 else 5)) :
    Valid f (neg (slot x s) ||| (if s = 0 then pos (endpoint x) else 0) |||
      lits (fun y => pos (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · rcases m.lower x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a with ⟨rfl,b⟩|⟨y,hy,b⟩
    · exact left (right (posOk b))
    · exact right (anyOk (g:=fun z => pos (slot z s)) hy (posOk b))
  exact left (left (negOk a))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bitC (x i : Nat) (h : x < 64 ∧ i < 6) : Valid f (neg (endpoint x) ||| pos (digit x i)) := by
  by_cases a : f (endpoint x)
  · exact right (posOk (m.bit x i h.1 h.2 a))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem conC (k : Nat) (h : k < 12) : Valid f (neg (193+2*k) ||| neg (194+2*k)) := by
  by_cases a : f (193+2*k)
  · exact right (negOk (m.conflict k h a))
  exact left (negOk a)
def both (x : Nat) := pos (slot x 0) ||| pos (slot x 1)
def regionList (b : Bool) : List Nat :=
  if b then [13,14,21,22,25,26,28,31,37,38,41,42,44,47,49,50,55,59,61,62]
  else [5,6,9,10,12,15,17,18,23,27,29,30,33,34,39,43,45,46,51,63]
def which (s t x : Nat) := if x = 1 ∨ x = 48 then s else t
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem poolC (b : Bool) (xs cs : List Nat) (s t : Nat)
    (h : xs.Nodup ∧ cs.Nodup ∧ xs ⊆ regionList b ∧ cs ⊆ common b ∧
      xs.length + cs.length = 3 ∧ s<2 ∧ t<2) :
    Valid f (lits both xs ||| lits (fun y => neg (slot y (which s t y))) cs) := by
  obtain ⟨nx,nc,xo,cc,len,hs,ht⟩ := h
  have sub : regionList b ⊆ outside b := by cases b <;> decide
  by_cases a : ∀ y ∈ cs, f (slot y (which s t y)) = true
  · have pc : ∀ y ∈ cs, present f y := by
      intro y hy
      have e := a y hy
      have dy : which s t y < 2 := by unfold which; split <;> assumption
      rcases (show which s t y = 0 ∨ which s t y = 1 by omega) with g|g
      · rw [g] at e; exact Or.inl e
      · rw [g] at e; exact Or.inr e
    obtain ⟨x,hx,p⟩ := m.limit b xs cs nx nc (fun _ h => sub (xo h)) cc len pc
    apply left
    apply anyOk hx
    exact p.elim (fun u => left (posOk u)) (fun u => right (posOk u))
  · apply right
    apply Classical.byContradiction
    intro no
    apply a
    intro y hy
    exact Classical.byContradiction (fun ne =>
      no (anyOk (g:=fun z => neg (slot z (which s t z))) hy (negOk ne)))
end Model
end Cert112466
namespace Q7.Orbit112466
open Cert112466
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

structure Physical (t : Cuts) (p : Path) : Prop extends Trace t p where
  dbl : ∀ x ∈ ports, Double p x
  only : ∀ i : Fin 52, t.cross i.val → col p i ∈ ports

variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physical {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : Ports p a b c d e len = ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x (portsEq.symm ▸ hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  rw [←portsEq]
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.endLayer (h : Physical t p) : layer p 51 = 0 := by
  have e := h.sh 51
  rw [side,if_pos (by right; right; exact t.hi)] at e
  exact if_pos e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.both (h : Physical t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
    Seen p x s := by
  obtain ⟨i,j,_,a,b,c⟩ := h.dbl x hx
  have ne := mt (layer_eq p i j).mp c
  have := layer_lt p i
  have := layer_lt p j
  by_cases g : layer p i = s
  · exact ⟨i,a,g⟩
  exact ⟨j,b,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.sameCol (h : Physical t p) (i j : Fin 52) (eq : col p i = col p j) (ne : i ≠ j) :
    col p i ∈ ports := by
  have dif : (p i).1 ≠ (p j).1 := fun e => ne (h.ord.1 (Prod.ext e (pack_injective eq)))
  have cross : ∀ u v : Fin 52, u.val+1=v.val → col p u = col p v → col p u ∈ ports := by
    intro u v uv e
    rcases step _ _ h.ord h.sh u v uv with g|g
    · exact h.only u g.1
    · have := (h.toTrace.same u v).mp e
      have := g.2.1
      omega
  rcases (h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective eq⟩) with a|a
  · exact cross i j a eq
  · rw [eq]; exact cross j i a eq.symm

def color (p : Path) (i : Fin 52) : Bool := odd6 (col p i) != (p i).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flipSix (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.opp (h : Physical t p) : odd6 (col p 0) ≠ odd6 (col p 51) := by
  have flip : ∀ i j : Fin 52, i.val+1=j.val → color p j = !(color p i) := by
    intro i j ij
    unfold color
    rcases (h.ord.2 i j).mpr (Or.inl ij) with ⟨s,a⟩|⟨s,a⟩
    · have e := flipSix _ _ (col_lt p i) ((adj_pack _ _).mpr a)
      rw [s]
      revert e
      change (odd6 (col p i) != odd6 (col p j)) = true → _
      cases odd6 (col p i) <;> cases odd6 (col p j) <;> cases (p j).1 <;> decide
    · rw [show col p i = col p j from congrArg pack a,Bool.eq_not_of_ne s]
      cases odd6 (col p j) <;> cases (p j).1 <;> decide
  have parity : ∀ n (hn : n < 52), color p ⟨n,hn⟩ =
      if n%2=0 then color p 0 else !(color p 0) := by
    intro n
    induction n with
    | zero => intro; rfl
    | succ n ih =>
      intro hn
      rw [flip ⟨n,by omega⟩ ⟨n+1,hn⟩ rfl,ih]
      split <;> split <;> first | omega | simp
  have e : color p 51 = !(color p 0) := parity 51 (by decide)
  have s : (p 51).1 = (p 0).1 := (layer_eq p 51 0).mp (by rw [h.endLayer];simp [layer])
  intro eq
  unfold color at e
  rw [eq,s] at e
  exact (Bool.not_eq_self _).mp e.symm

open scoped Classical
noncomputable def assign (p : Path) (n : Nat) : Bool := by
  classical
  exact decide (if n ≤ 128 then Seen p ((n-1)%64) ((n-1)/64)
                else if n ≤ 192 then EndAt p (n-129)
                else ∃ x i, EndAt p x ∧ i < 6 ∧ digit x i = n)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,if_pos (by omega),show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem atEnd {x : Nat} (hx : x < 64) : assign p (endpoint x) = true ↔ EndAt p x := by
  unfold assign endpoint
  rw [decide_eq_true_eq,if_neg (by omega),if_pos (by omega),show 129+x-129=x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bits {x i : Nat} (hx : x < 64) (hi : i < 6) (a : assign p (endpoint x) = true) :
    assign p (digit x i) = true := by
  have lo : 192 < digit x i := by unfold digit; omega
  unfold assign
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)]
  exact ⟨x,i,(atEnd hx).mp a,hi,rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.conflict (h : Physical t p) (k : Nat) (_ : k < 12)
    (a : assign p (193+2*k) = true) (b : assign p (194+2*k) = true) : False := by
  unfold assign at a b
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)] at a b
  obtain ⟨x,i,ex,hi,dx⟩ := a
  obtain ⟨y,j,ey,hj,dy⟩ := b
  unfold digit at dx dy
  have eq : odd6 x = odd6 y ∧ i = j := by
    cases px : odd6 x <;> cases py : odd6 y <;>
      cases bx : x.testBit i <;> cases byy : y.testBit j <;>
      simp only [px,py,bx,byy,Bool.toNat_false,Bool.toNat_true] at dx dy <;> simp <;> omega
  have xy : x = y := by
    have neq := h.opp
    rcases ex with rfl|rfl <;> rcases ey with rfl|rfl <;> first | rfl | exact (neq eq.1).elim | exact (neq eq.1.symm).elim
  rw [xy,eq.2] at dx
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.present_iff (h : Physical t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ walk t p := by
  rw [present, cell hx (by decide),cell hx (by decide), h.toTrace.mem]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adjBound {x y : Nat} (bx : x < 64) (a : adjacent x y) : y < 64 := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => decide ((i.val ^^^ k) < 64)) = true := by decide
  have g := List.all_eq_true.mp (all ⟨x,bx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp [← Nat.xor_assoc] at g
  exact g

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.upper (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 2 else 3)
    (a : assign p (slot x s)) (all : ∀ y ∈ ns, assign p (slot y s) = true) : False := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have close : ∀ j : Fin 52, (i.val+1=j.val ∨ j.val+1=i.val) →
      col p j ∈ [col p l,col p r] := by
    intro j e
    rcases e with e|e
    · have g : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)]; omega)
      simp [g]
    · have g : j=l := Fin.ext (by simp [l]; omega)
      simp [g]
  have sub : ns ⊆ [col p l,col p r] := by
    intro y hy
    have adj := n.2 y hy
    obtain ⟨j,cj,lj⟩ := (cell (adjBound bx adj) bs).mp (all y hy)
    rw [← ci,← cj] at adj
    rw [← cj]
    exact close j ((h.ord.2 i j).mp (Or.inl ⟨(layer_eq p i j).mp (li.trans lj.symm),
      (adj_pack _ _).mp adj⟩))
  split at sz
  · rename_i hit
    have hp : x ∈ ports := List.contains_iff_mem.mp hit
    have xx : x ∉ ns := by
      intro hx
      have ad := n.2 x hx
      rw [adjacent,Nat.xor_self] at ad; contradiction
    have ox : x ∈ [col p l,col p r] := by
      obtain ⟨j,cj,lj⟩ := h.both x (1-s) hp (by omega)
      have dif : (p i).1 ≠ (p j).1 := by
        intro e
        have := (layer_eq p i j).mpr e
        omega
      rw [← cj]
      exact close j ((h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective (ci.trans cj.symm)⟩))
    have b := (List.nodup_cons.mpr ⟨xx,n.1⟩).length_le_of_subset (List.cons_subset.mpr ⟨ox,sub⟩)
    simp [sz] at b
  · have b := n.1.length_le_of_subset sub
    simp [sz] at b

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.lower (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 6 else 5)
    (a : assign p (slot x s)) :
    (s = 0 ∧ assign p (endpoint x) = true) ∨ ∃ y ∈ ns, assign p (slot y s) = true := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  by_cases lo : i = 0
  · subst i
    exact Or.inl ⟨by simpa [layer] using li.symm,(atEnd bx).mpr (Or.inl ci)⟩
  by_cases hi : i = 51
  · subst i
    exact Or.inl ⟨li.symm.trans h.endLayer,(atEnd bx).mpr (Or.inr ci)⟩
  right
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨i.val+1,by omega⟩
  have le : l.val+1=i.val := by simp [l]; omega
  have re : i.val+1=r.val := rfl
  have lr : col p l ≠ col p r := by
    intro eq
    have := t.fiber l r (by omega) ((h.toTrace.same l r).mp eq)
    omega
  apply Classical.byContradiction
  intro no
  have near : ∀ j : Fin 52, i.val+1=j.val ∨ j.val+1=i.val →
      (col p j = x ∧ x ∈ ports) ∨ (adjacent x (col p j) = true ∧ col p j ∉ ns) := by
    intro j ij
    rcases (h.ord.2 i j).mpr ij with ⟨sl,adj⟩|⟨dif,eq⟩
    · right
      refine ⟨ci ▸ (adj_pack _ _).mpr adj,?_⟩
      intro mem
      exact no ⟨_,mem,(cell (col_lt p j) bs).mpr ⟨j,rfl,((layer_eq p i j).mpr sl).symm.trans li⟩⟩
    · have same : col p i = col p j := congrArg pack eq
      exact Or.inl ⟨same.symm.trans ci,ci ▸ h.sameCol i j same (by omega)⟩
  have six : ∀ y, adjacent x y → y ∉ ns → ns.length ≤ 5 := by
    intro y ad ny
    have b := sixCap (x:=x) (List.nodup_cons.mpr ⟨ny,n.1⟩) (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · exact ad
      exact n.2 _ m)
    simp at b
    omega
  have u := near l (Or.inr le)
  have v := near r (Or.inl re)
  simp only [pin,List.contains_iff_mem] at sz
  rcases u with ⟨u,hp⟩|⟨u,nu⟩ <;> rcases v with ⟨v,hq⟩|⟨v,nv⟩
  · exact lr (u.trans v.symm)
  · rw [if_pos hp] at sz; have := six _ v nv; omega
  · rw [if_pos hq] at sz; have := six _ u nu; omega
  · have nd : (col p l :: col p r :: ns).Nodup :=
      List.nodup_cons.mpr ⟨by simp [lr,nu],List.nodup_cons.mpr ⟨nv,n.1⟩⟩
    have b := sixCap (x:=x) nd (by
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl|rfl|m
      · exact u
      · exact v
      exact n.2 _ m)
    simp at b
    split at sz <;> omega
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 3 52 56 = [1,1,2,4,6,6] := by decide

-- A pair of ports has a two-column intersection. If k of these are occupied,
-- at most 2-k columns can be missing outside the two neighborhoods.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.limit (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b)
    (b : Bool) (xs cs : List Nat) (nx : xs.Nodup) (nc : cs.Nodup)
    (xo : xs ⊆ outside b) (cc : cs ⊆ common b)
    (len : xs.length + cs.length = 3) (pc : ∀ y ∈ cs, present (assign p) y) :
    ∃ x ∈ xs, present (assign p) x := by
  apply Classical.byContradiction
  intro no
  let w := walk t p
  have xm : xs.length ≤ missing w (outside b) := by
    apply nx.length_le_of_subset
    intro x hx
    have o := xo hx
    have bx := List.mem_range.mp (List.mem_filter.mp (List.mem_filter.mp o).1).1
    have nw : x ∉ w := fun yes => no ⟨x,hx,(h.present_iff bx).mpr yes⟩
    exact List.mem_filter.mpr ⟨o,by simp [nw]⟩
  let vacant := (common b).filter (fun x => !w.contains x)
  have nd : (common b).Nodup := by cases b <;> decide
  have both : (cs ++ vacant).Nodup := by
    refine List.nodup_append.mpr ⟨nc,nd.sublist List.filter_sublist,?_⟩
    intro x hx y hy e
    subst y
    have bx : x<64 := List.mem_range.mp ((show common b ⊆ List.range 64 by cases b <;> decide) (cc hx))
    have mem : x ∈ w := (h.present_iff bx).mp (pc x hx)
    have miss := (List.mem_filter.mp hy).2
    simp [mem] at miss
  have sub : cs ++ vacant ⊆ common b := by
    intro x hx
    exact (List.mem_append.mp hx).elim (fun u => cc u) (fun u => (List.mem_filter.mp u).1)
  have sum := both.length_le_of_subset sub
  rw [List.length_append,show (common b).length = 2 by cases b <;> decide] at sum
  change cs.length + missing w (common b) ≤ 2 at sum
  have bound : missing w (outside b) ≤ missing w (common b) := (cut b).outer
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.limit cut⟩
  · intro x s hx hs
    have bx : x<64 := by
      simp [ports] at hx;omega
    exact (cell bx hs).mpr (h.both x s hx hs)
  · intro x bx out a b
    obtain ⟨i,ci,li⟩ := (cell bx (by decide)).mp a
    obtain ⟨j,cj,lj⟩ := (cell bx (by decide)).mp b
    apply out
    rw [← ci]
    exact h.sameCol i j (ci.trans cj.symm) (by intro e; subst j;omega)
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physicalSet {p : Path} {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x ((portsEq x).mpr hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  apply (portsEq _).mp
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridgeSet (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,3,52,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit112466
open Q7.Orbit112466 Cert112466



namespace ReplayFast

def Sat (f : Nat → Bool) (m : Nat) : Prop :=
  ∃ i, m.testBit i = true ∧ f (i / 2) = (i % 2 == 0)

def merge (x y k : Nat) : Nat :=
  (x ^^^ (2 ^ (2 * k))) ||| (y ^^^ (2 ^ (2 * k + 1)))

theorem merge_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) :
    Sat f (merge x y k) := by
  obtain ⟨i, h, e⟩ := a
  obtain ⟨j, g, d⟩ := b
  by_cases u : 2 * k = i
  · by_cases v : 2 * k + 1 = j
    · subst i j
      have e' : f k = true := by simpa [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using e
      have d' : f k = false := by
        have h1 : (2 * k + 1) / 2 = k := by omega
        have h2 : (2 * k + 1) % 2 = 1 := by omega
        rw [h1, h2] at d
        exact d
      rw [e'] at d'; cases d'
    · refine ⟨j, ?_, d⟩
      simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, v, g]
  · refine ⟨i, ?_, e⟩
    simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, u, h]

theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) : Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i, a, _⟩ := h
  simp at a

def evenMask (n : Nat) : Nat := (4 ^ n - 1) / 3

theorem evenMask_succ (n : Nat) : evenMask (n + 1) = 1 + 4 * evenMask n := by
  have hdiv : ∀ t, 3 ∣ (4 ^ t - 1) := by
    intro t
    induction t with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      have hgk : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      refine ⟨4 * q + 1, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm]
      omega
  unfold evenMask
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMask n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMask n) / 2 = 2 * evenMask n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMask n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMask n) / 2 / 2 = evenMask n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

def res (mask x y : Nat) : Nat :=
  let m := (x &&& (y >>> 1)) &&& mask
  if m != 0 then
    let p := m ^^^ (m &&& (m - 1))
    (x ^^^ p) ||| (y ^^^ (p * 2))
  else
    let m2 := ((x >>> 1) &&& y) &&& mask
    if m2 != 0 then
      let p := m2 ^^^ (m2 &&& (m2 - 1))
      (y ^^^ p) ||| (x ^^^ (p * 2))
    else
      x ||| y

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Sat f x) (b : Sat f y) :
    Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact merge_sound a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact merge_sound b a (j / 2)
    · exact or_sound a

/-- Compact sparse clause decoder: packs 13-bit literal indices (supports up to 4,096 vars). -/
def mkLits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 8191)) ||| mkLits n (v >>> 13)

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def lf (v : Nat) : Store4 := .tip (mkLits 64 v)

def get4 : Store4 → Nat → Nat
  | .tip v, _ => v
  | .node a b c d, i =>
    let r := i % 4; let q := i / 4
    if r < 2 then if r == 0 then get4 a q else get4 b q
    else if r == 2 then get4 c q else get4 d q

def put4 : Nat → Store4 → Nat → Nat → Store4
  | 0, _, _, x => .tip x
  | n + 1, .tip v, i, x =>
    let t := Store4.tip v; let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n t q x) t t t else .node t (put4 n t q x) t t
    else
      if r == 2 then .node t t (put4 n t q x) t else .node t t t (put4 n t q x)
  | n + 1, .node a b c d, i, x =>
    let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n a q x) b c d else .node a (put4 n b q x) c d
    else
      if r == 2 then .node a b (put4 n c q x) d else .node a b c (put4 n d q x)

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Sat f x) :
    Good4 f (put4 n s i x) := by
  induction n generalizing s i with
  | zero => intro _; exact hx
  | succ n ih =>
    cases s with
    | tip v =>
      have hv : Good4 f (.tip v) := h
      have t := ih hv (i / 4)
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first | exact t (k / 4) | exact hv 0)
    | node a b c d =>
      have ha : Good4 f a := fun j => by
        have := h (4 * j); simpa [get4, show (4 * j) % 4 = 0 by omega, show (4 * j) / 4 = j by omega] using this
      have hb : Good4 f b := fun j => by
        have := h (4 * j + 1); simpa [get4, show (4 * j + 1) % 4 = 1 by omega, show (4 * j + 1) / 4 = j by omega] using this
      have hc : Good4 f c := fun j => by
        have := h (4 * j + 2); simpa [get4, show (4 * j + 2) % 4 = 2 by omega, show (4 * j + 2) / 4 = j by omega] using this
      have hd : Good4 f d := fun j => by
        have := h (4 * j + 3); simpa [get4, show (4 * j + 3) % 4 = 3 by omega, show (4 * j + 3) / 4 = j by omega] using this
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first
        | exact ih ha (i / 4) (k / 4) | exact ih hb (i / 4) (k / 4)
        | exact ih hc (i / 4) (k / 4) | exact ih hd (i / 4) (k / 4)
        | exact ha (k / 4) | exact hb (k / 4) | exact hc (k / 4) | exact hd (k / 4))

def Claims4 (f : Nat → Bool) : Store4 → Prop
  | .tip m => Sat f m
  | .node a b c d => Claims4 f a ∧ Claims4 f b ∧ Claims4 f c ∧ Claims4 f d

theorem init4 {s : Store4} {f : Nat → Bool} (h : Claims4 f s) : Good4 f s := by
  induction s with
  | tip m => exact fun _ => h
  | node a b c d iha ihb ihc ihd =>
    obtain ⟨ha, hb, hc, hd⟩ := h; intro i; rw [get4]
    split <;> split
    · exact iha ha _
    · exact ihb hb _
    · exact ihc hc _
    · exact ihd hd _

inductive Prog where
  | w4 : Nat → Nat → Nat → Nat → Prog
  | seq : Prog → Prog → Prog

def stepTok (depth : Nat) (mask : Nat) (st : Store4 × Nat) (tok : Nat) : Store4 × Nat :=
  let tag := tok &&& 3
  let slot := tok >>> 2
  if tag == 0 then st
  else if tag == 1 then (st.1, get4 st.1 slot)
  else if tag == 2 then (st.1, res mask st.2 (get4 st.1 slot))
  else (put4 depth st.1 slot st.2, st.2)

def stepWord (depth : Nat) (mask : Nat) (st : Store4 × Nat) (w : Nat) : Store4 × Nat :=
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  stepTok depth mask st (w >>> 15)

def runProg (depth : Nat) (mask : Nat) : Store4 × Nat → Prog → Store4 × Nat
  | st, .w4 a b c d =>
    let st := stepWord depth mask st a
    let st := stepWord depth mask st b
    let st := stepWord depth mask st c
    stepWord depth mask st d
  | st, .seq p q => runProg depth mask (runProg depth mask st p) q

theorem stepTok_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Sat f (runProg depth (evenMask n) st p).2 := by
  induction p generalizing st with
  | w4 a b c d =>
    unfold runProg; dsimp only
    have h1 := stepWord_sound depth n hs ha a
    have h2 := stepWord_sound depth n h1.1 h1.2 b
    have h3 := stepWord_sound depth n h2.1 h2.2 c
    exact stepWord_sound depth n h3.1 h3.2 d
  | seq p q ihp ihq =>
    unfold runProg
    have h1 := ihp hs ha
    exact ihq h1.1 h1.2

/-- Chunked splice: transfers ONLY the changed live slots between independent kernel theorems,
    resetting Lean's WHNF cache so peak RAM stays flat across arbitrary numbers of chunks! -/
def fits4 (s : Store4) : List (Nat × Nat) → Bool
  | [] => true
  | (i, v) :: t => (get4 s i == mkLits 64 v) && fits4 s t

def carry4 (depth : Nat) (s : Store4) : List (Nat × Nat) → Store4
  | [] => s
  | (i, v) :: t => put4 depth (carry4 depth s t) i (mkLits 64 v)

theorem splice4 {f : Nat → Bool} {depth n : Nat} {s : Store4} (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth s a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hs
  | cons hd tl ih =>
    rcases hd with ⟨i, v⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    apply put4_sound depth (ih ok.2) i
    rw [← ok.1]
    exact r i

theorem finish_prog {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = 0) : False := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact refute h

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h


-- A source-format decoder only: returns the existing certified Prog, preserving each w4.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s37977 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3547567) (lf 155653) (lf 155653)) (node (lf 794655) (lf 1144050653720461432) (lf 794655) (lf 794655)) (node (lf 17114325179) (lf 1022421578413490188) (lf 17114325179) (lf 17114325179)) (node (lf 1071984270166999238) (lf 8560136003903971360780) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 1253521) (lf 3375481) (lf 1253521) (lf 1253521)) (node (lf 12416589993) (lf 1135019264605519900) (lf 12416589993) (lf 12416589993)) (node (lf 14027399365) (lf 1022407285701640218) (lf 14027399365) (lf 14027399365)) (node (lf 17114718439) (lf 7010501419716539875348) (lf 17114718439) (lf 17114718439))) (node (node (lf 5436219409) (lf 138547525812252) (lf 5436219409) (lf 5436219409)) (node (lf 105015105904783) (lf 1144008871808237612) (lf 105015105904783) (lf 105015105904783)) (node (lf 131406606491847) (lf 1022424879901212728) (lf 131406606491847) (lf 131406606491847)) (node (lf 141303956054201) (lf 7969741122048971030554) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 50029725442059) (lf 102261024309253) (lf 50029725442059) (lf 50029725442059)) (node (lf 136351858360472) (lf 9371873833230728282170) (lf 136351858360472) (lf 136351858360472)) (node (lf 12765696388745191374922) (lf 124809469689944) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 3260685) (lf 7010609525898806263864) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1138823) (lf 3457359) (lf 1138823) (lf 1138823)) (node (lf 1351717) (lf 1144001175226662940) (lf 1351717) (lf 1351717)) (node (lf 499761) (lf 1022418280012775438) (lf 499761) (lf 499761)) (node (lf 15638257893) (lf 1153002877996924942) (lf 15638257893) (lf 15638257893))) (node (node (lf 11476770955) (lf 3408255) (lf 11476770955) (lf 11476770955)) (node (lf 11745452195) (lf 126450683084828) (lf 11745452195) (lf 11745452195)) (node (lf 13893197963) (lf 1022413883442593828) (lf 13893197963) (lf 13893197963)) (node (lf 130857454665904) (lf 7969840197942238478356) (lf 130857454665904) (lf 130857454665904))) (node (node (lf 10403111059) (lf 1116979577932939294) (lf 10403111059) (lf 10403111059)) (node (lf 97318524526737) (lf 1144009971319865390) (lf 97318524526737) (lf 97318524526737)) (node (lf 12396644407632502259728) (lf 936852083230507068) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 68727329366109) (lf 7674701303260138422298) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 837756402512576650) (lf 1026932874152804428) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 105015911211163) (lf 1117004865827717196) (lf 105015911211163) (lf 105015911211163)) (node (lf 12839492372788972978204) (lf 7674485122781442850828) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 3277079) (lf 999903583497863228) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1155205) (lf 3490139) (lf 1155205) (lf 1155205)) (node (lf 56628003282983) (lf 927837185984806940) (lf 56628003282983) (lf 56628003282983)) (node (lf 13758931139) (lf 1022413882368851988) (lf 13758931139) (lf 13758931139)) (node (lf 909355) (lf 6936714440123032567822) (lf 909355) (lf 909355))) (node (node (lf 774698310208405636) (lf 3489890309) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 90673421238057828838834188) (lf 783713203023888414) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 114912724082885) (lf 1022418281623388198) (lf 114912724082885) (lf 114912724082885)) (node (lf 2007219) (lf 1153049057888632852) (lf 2007219) (lf 2007219))) (node (node (lf 1252013892092182534) (lf 1144008872412823596) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 33538930286629) (lf 9371972905825460846638) (lf 33538930286629) (lf 33538930286629)) (node (lf 16443482309) (lf 140754334220348) (lf 16443482309) (lf 16443482309)) (node (lf 14093884496544902529086) (lf 140752387866660) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 51131384569877) (lf 125353251864666) (lf 51131384569877) (lf 51131384569877)) (node (lf 68723570860077) (lf 136347495694426) (lf 68723570860077) (lf 68723570860077)) (node (lf 843875) (lf 6493947545257412608012) (lf 843875) (lf 843875)) (node (lf 3162407) (lf 999920076306743358) (lf 3162407) (lf 3162407)))) (node (node (node (lf 598021) (lf 3211625) (lf 598021) (lf 598021)) (node (lf 3825541159) (lf 138546787024924) (lf 3825541159) (lf 3825541159)) (node (lf 8486430125394151096454) (lf 1022407285433204758) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315693645) (lf 140752387686414) (lf 7315693645) (lf 7315693645))) (node (node (lf 113811198828687) (lf 6442680327) (lf 113811198828687) (lf 113811198828687)) (node (lf 1433647) (lf 1134993975838195742) (lf 1433647) (lf 1433647)) (node (lf 44535523106831) (lf 1022420481317765168) (lf 44535523106831) (lf 44535523106831)) (node (lf 2072821) (lf 1153022669743390742) (lf 2072821) (lf 2072821))) (node (node (lf 3825410069) (lf 112159112134708) (lf 3825410069) (lf 3825410069)) (node (lf 12819259543) (lf 6443188276) (lf 12819259543) (lf 12819259543)) (node (lf 14899789974) (lf 140752723673156) (lf 14899789974) (lf 14899789974)) (node (lf 3227907) (lf 7674692308155511570480) (lf 3227907) (lf 3227907))) (node (node (lf 105014031999119) (lf 139647037456480) (lf 105014031999119) (lf 105014031999119)) (node (lf 138551150198956) (lf 9372063007504822370404) (lf 138551150198956) (lf 138551150198956)) (node (lf 134705812644005) (lf 6936768482219049484300) (lf 134705812644005) (lf 134705812644005)) (lf 3375413)))) (node (node (node (node (lf 548871) (lf 3260741) (lf 548871) (lf 548871)) (node (lf 6509797393) (lf 774706000279355420) (lf 6509797393) (lf 6509797393)) (node (lf 12819226783) (lf 1022435872064864268) (lf 12819226783) (lf 12819226783)) (node (lf 1071983720075411622) (lf 8560145011103226118156) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1646745) (lf 3473785) (lf 1646745) (lf 1646745)) (node (lf 3154485291) (lf 1026933971449659420) (lf 3154485291) (lf 3154485291)) (node (lf 15638077641) (lf 846761398985261082) (lf 15638077641) (lf 15638077641)) (node (lf 17114718383) (lf 6936723450620822208532) (lf 17114718383) (lf 17114718383))) (node (node (lf 11879456909) (lf 774706006252159006) (lf 11879456909) (lf 11879456909)) (node (lf 7010555477762724118670) (lf 9371783753541599313964) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8781587041621250719886) (lf 1022438074040942648) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1153058410180837560) (lf 8117360110635189665818) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 50031738707979) (lf 1026922978548154426) (lf 50031738707979) (lf 50031738707979)) (node (lf 94905178124558541550665770) (lf 1035930175722487866) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 12765696388194831515674) (lf 124809469722716) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3244303) (lf 999902483717783608) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1204363) (lf 3244369) (lf 1204363) (lf 1204363)) (node (lf 55528894341157) (lf 918828887084204060) (lf 55528894341157) (lf 55528894341157)) (node (lf 4765294659) (lf 1022425976594284558) (lf 4765294659) (lf 4765294659)) (node (lf 16712016101) (lf 6789077437138304417806) (lf 16712016101) (lf 16712016101))) (node (node (lf 13624270987) (lf 3539327) (lf 13624270987) (lf 13624270987)) (node (lf 12550758539) (lf 1117018059967332380) (lf 12550758539) (lf 12550758539)) (node (lf 51132727140427) (lf 1130506871569350692) (lf 51132727140427) (lf 51132727140427)) (node (lf 958563) (lf 1153024868632461332) (lf 958563) (lf 958563))) (node (node (lf 1220629) (lf 94566925893676) (lf 1220629) (lf 1220629)) (node (lf 11879686313) (lf 9297996778346138517550) (lf 11879686313) (lf 11879686313)) (node (lf 14027448465) (lf 1022435875286089788) (lf 14027448465) (lf 14027448465)) (node (lf 14020088513050138345532) (lf 1153012775078117412) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 6241361947) (lf 1144026464464650316) (lf 6241361947) (lf 6241361947)) (node (lf 9224227824150619963546) (lf 1117004865827766348) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 17114587343) (lf 6493920523659648335884) (lf 17114587343) (lf 17114587343)) (node (lf 3195163) (lf 8560172059089269456956) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1105927) (lf 3318163) (lf 1105927) (lf 1105927)) (node (lf 10847144904496058220550) (lf 1035923578652311580) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 15369609413) (lf 1130506870495608852) (lf 15369609413) (lf 15369609413)) (node (lf 109412288176133264657432618) (lf 7674638246268285353998) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 918828891648401540) (lf 102263507337244) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 103915460059301) (lf 1144001175226843166) (lf 103915460059301) (lf 103915460059301)) (node (lf 112713566560397) (lf 1022421580158320678) (lf 112713566560397) (lf 112713566560397)) (node (lf 137455329886386) (lf 7010456384819777716246) (lf 137455329886386) (lf 137455329886386))) (node (node (lf 10268893331) (lf 927837189676056622) (lf 10268893331) (lf 10268893331)) (node (lf 93091568025198314593337380) (lf 9298276001523035996206) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 134155184308420) (lf 1022435875420307518) (lf 134155184308420) (lf 134155184308420)) (node (lf 141304358887647) (lf 1153018272770555942) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 4228112411) (lf 139646903238746) (lf 4228112411) (lf 4228112411)) (node (lf 8389107765) (lf 1117018059967332442) (lf 8389107765) (lf 8389107765)) (node (lf 1892579) (lf 7969687071156861091852) (lf 1892579) (lf 1892579)) (node (lf 3309863) (lf 7969930296323065118788) (lf 3309863) (lf 3309863)))) (node (node (node (lf 598041) (lf 3359083) (lf 598041) (lf 598041)) (node (lf 7046766629) (lf 102260621656092) (lf 7046766629) (lf 7046766629)) (node (lf 5973286983) (lf 846759199962005526) (lf 5973286983) (lf 5973286983)) (node (lf 7315497005) (lf 7010438369321756573716) (lf 7315497005) (lf 7315497005))) (node (node (lf 7600842271574581174406) (lf 125351036682247) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 34637770743823) (lf 1134993975838244894) (lf 34637770743823) (lf 34637770743823)) (node (lf 12322920480632667160590) (lf 1022425978875985968) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 8523800679) (lf 999902481436082198) (lf 8523800679) (lf 8523800679))) (node (node (lf 5973155865) (lf 8926265396) (lf 5973155865) (lf 5973155865)) (node (lf 104465954128022) (lf 138546787385396) (lf 104465954128022) (lf 104465954128022)) (node (lf 1549291054346862616) (lf 1022438074980466758) (lf 1549291054346862616) (lf 1549291054346862616)) (node (lf 3514795) (lf 8560136023695180660784) (lf 3514795) (lf 3514795))) (node (node (lf 855771350710796430) (lf 1135032459349426276) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4228341807) (lf 138001326563388) (lf 4228341807) (lf 4228341807)) (node (lf 1044961022799544484) (lf 1153018271025725452) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3277113)))) (node (node (node (node (lf 286739) (lf 3211591) (lf 286739) (lf 286739)) (node (lf 10625756948515482959888) (lf 918821190502694940) (lf 10625756948515482959888) (lf 10625756948515482959888)) (node (lf 1144019321196232862) (lf 140752723214348) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 57731273498665) (lf 1153035863212032012) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1006739467) (lf 3391869) (lf 1006739467) (lf 1006739467)) (node (lf 3154468899) (lf 1144027563506122780) (lf 3154468899) (lf 3154468899)) (node (lf 5302231115) (lf 1022425977399590938) (lf 5302231115) (lf 5302231115)) (node (lf 17248936113) (lf 1153018271562596372) (lf 17248936113) (lf 17248936113))) (node (node (lf 1204243) (lf 927828393583034398) (lf 1204243) (lf 1204243)) (node (lf 8781505959783715618958) (lf 1135001672419639340) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 53331750412365) (lf 140754334187576) (lf 53331750412365) (lf 53331750412365)) (node (lf 1024123) (lf 7674674281662374150170) (lf 1024123) (lf 1024123))) (node (node (lf 85232590957989897477251082) (lf 1116994971095728186) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 94905178124557991190806554) (lf 8486529196882861523002) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 53332555816989) (lf 127558584352872) (lf 53332555816989) (lf 53332555816989)) (node (lf 3195157) (lf 8560172056890246201400) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1597587) (lf 3211609) (lf 1597587) (lf 1597587)) (node (lf 88255274414894044227608580) (lf 1026915279751708700) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 13624729795) (lf 124809469083662) (lf 13624729795) (lf 13624729795)) (node (lf 16712016041) (lf 1153003977508569102) (lf 16712016041) (lf 16712016041))) (node (node (lf 1155085) (lf 86863432089607) (lf 1155085) (lf 1155085)) (node (lf 33538393350181) (lf 1135033558256893980) (lf 33538393350181) (lf 33538393350181)) (node (lf 51132727140421) (lf 1022431475628900388) (lf 51132727140421) (lf 51132727140421)) (node (lf 974931) (lf 1153025968144105492) (lf 974931) (lf 974931))) (node (node (lf 10182836929063844724740) (lf 94566926204972) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 3959857203) (lf 9150503890549486485550) (lf 3959857203) (lf 3959857203)) (node (lf 6107586627) (lf 1130524465366270012) (lf 6107586627) (lf 6107586627)) (node (lf 141304224522429) (lf 7231916400593078714404) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 51129237069837) (lf 1026933973664432206) (lf 51129237069837) (lf 51129237069837)) (node (lf 4094124085) (lf 9371981929517390020684) (lf 4094124085) (lf 4094124085)) (node (lf 139652943691934) (lf 7674512144379207122956) (lf 139652943691934) (lf 139652943691934)) (node (lf 3211553) (lf 8117504244514963456060) (lf 3211553) (lf 3211553)))) (node (node (node (lf 581639) (lf 3490145) (lf 581639) (lf 581639)) (node (lf 11745419427) (lf 102258474123292) (lf 11745419427) (lf 11745419427)) (node (lf 12027628456416746422278) (lf 1022425976996937748) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1958059) (lf 8560117990604973473806) (lf 1958059) (lf 1958059))) (node (node (lf 81605370651179753903570950) (lf 112159246352412) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 97318390243469) (lf 9297996769550045495326) (lf 97318390243469) (lf 97318390243469)) (node (lf 121510062301325) (lf 1022435873809694758) (lf 121510062301325) (lf 121510062301325)) (node (lf 8121131061) (lf 999883789738131478) (lf 8121131061) (lf 8121131061))) (node (node (lf 1237139) (lf 1026916381478387758) (lf 1237139) (lf 1237139)) (node (lf 93091568025198314593222676) (lf 1026922976333217844) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 134155184144532) (lf 140752723623998) (lf 134155184144532) (lf 134155184144532)) (node (lf 1148555359906676926) (lf 7969840207837843128358) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 17044242358287) (lf 125353386082400) (lf 17044242358287) (lf 17044242358287)) (node (lf 33538661785629) (lf 1144039658134208608) (lf 33538661785629) (lf 33538661785629)) (node (lf 59930430971941) (lf 6789140486433576091660) (lf 59930430971941) (lf 59930430971941)) (node (lf 3391789) (lf 1153042464845299792) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1187975) (lf 3539307) (lf 1187975) (lf 1187975)) (node (lf 89464347826477860678582308) (lf 1116994970222805020) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 7047028805) (lf 1022424877619511318) (lf 7047028805) (lf 7047028805)) (node (lf 7449927727) (lf 6493947549655459119124) (lf 7449927727) (lf 7449927727))) (node (node (lf 139279) (lf 126452897726492) (lf 139279) (lf 139279)) (node (lf 91277957943850287122137102) (lf 9150620975343705309214) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 122609573945543) (lf 124809469362224) (lf 122609573945543) (lf 122609573945543)) (node (lf 13872496543863466164280) (lf 7969849206241004863510) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 12416393365) (lf 126452763508788) (lf 12416393365) (lf 12416393365)) (node (lf 1515577) (lf 1144039658134208564) (lf 1515577) (lf 1515577)) (node (lf 1777865) (lf 140754334302278) (lf 1777865) (lf 1777865)) (node (lf 3211529) (lf 8117450194722365145136) (lf 3211529) (lf 3211529))) (node (node (lf 999903581552427150) (lf 1144039658134208519) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 8523341871) (lf 1022401787203895308) (lf 8523341871) (lf 8523341871)) (node (lf 65427989127207) (lf 7674674273965792755724) (lf 65427989127207) (lf 65427989127207)) (lf 3440955)))) (node (node (node (node (lf 1138821) (lf 3375437) (lf 1138821) (lf 1138821)) (node (lf 11208532131) (lf 1026907583170199580) (lf 11208532131) (lf 11208532131)) (node (lf 516153) (lf 1022401787338113038) (lf 516153) (lf 516153)) (node (lf 66527500738601) (lf 5534689832924518449166) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 5033287691) (lf 3506557) (lf 5033287691) (lf 5033287691)) (node (lf 11745468587) (lf 136347495645212) (lf 11745468587) (lf 11745468587)) (node (lf 13893214411) (lf 124809469181978) (lf 13893214411) (lf 13893214411)) (node (lf 15638077617) (lf 8560117993903508357140) (lf 15638077617) (lf 15638077617))) (node (node (lf 1812127763) (lf 86867861291015) (lf 1812127763) (lf 1812127763)) (node (lf 3288719401) (lf 9298194935630231552044) (lf 3288719401) (lf 3288719401)) (node (lf 12396644407632502292552) (lf 1022424880169648188) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 2072827) (lf 7674692296060883664922) (lf 2072827) (lf 2072827))) (node (node (lf 86871821664394) (lf 1144016568994218042) (lf 86871821664394) (lf 86871821664394)) (node (lf 103916399648939) (lf 9298194943326812946490) (lf 103916399648939) (lf 103916399648939)) (node (lf 68725987057741) (lf 140754334580840) (lf 68725987057741) (lf 68725987057741)) (node (lf 3326229) (lf 1153040264211398712) (lf 3326229) (lf 3326229)))) (node (node (node (lf 106501) (lf 3359067) (lf 106501) (lf 106501)) (node (lf 1026913085091496068) (lf 1144008871808172060) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 11953832472922519257092) (lf 1022399588717477908) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 892971) (lf 7010456380421731205134) (lf 892971) (lf 892971))) (node (node (lf 81000834017446539126980612) (lf 95660598853637) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 59926403915789) (lf 1144052852273938460) (lf 59926403915789) (lf 59926403915789)) (node (lf 51132458639373) (lf 1044959919126413348) (lf 51132458639373) (lf 51132458639373)) (node (lf 679987) (lf 999920073488171028) (lf 679987) (lf 679987))) (node (node (lf 83572884127876) (lf 1035922481221517356) (lf 83572884127876) (lf 83572884127876)) (node (lf 1466515) (lf 1035923578652721198) (lf 1466515) (lf 1466515)) (node (lf 14832836757) (lf 1044959920737026108) (lf 14832836757) (lf 14832836757)) (node (lf 9445872513900345000124) (lf 1153022670682914852) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 6241361941) (lf 1144027563976278094) (lf 6241361941) (lf 6241361941)) (node (lf 33539064504365) (lf 9298194954321929224270) (lf 33539064504365) (lf 33539064504365)) (node (lf 6510288977) (lf 1153002877862707212) (lf 6510288977) (lf 6510288977)) (node (lf 3178789) (lf 1153042463503122492) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1630343) (lf 3424613) (lf 1630343) (lf 1630343)) (node (lf 8486285992611741450374) (lf 6442876956) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12027736546106338197510) (lf 124809469132820) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 2056363) (lf 1153024868229808142) (lf 2056363) (lf 2056363))) (node (node (lf 113810124972175) (lf 8926216220) (lf 113810124972175) (lf 113810124972175)) (node (lf 792728653582860428) (lf 9371864810638310735902) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 990906280989769868) (lf 140752723427366) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 16980582645) (lf 6936768487716607623190) (lf 16980582645) (lf 16980582645))) (node (node (lf 204823) (lf 1144009971790233646) (lf 204823) (lf 204823)) (node (lf 12819308711) (lf 1144026463994478644) (lf 12819308711) (lf 12819308711)) (node (lf 14966907031) (lf 1022435875822960708) (lf 14966907031) (lf 14966907031)) (node (lf 17249050873) (lf 1153022671488221232) (lf 17249050873) (lf 17249050873))) (node (node (lf 122606218076311) (lf 126452897726560) (lf 122606218076311) (lf 122606218076311)) (node (lf 139100906021037) (lf 1135043453861691488) (lf 139100906021037) (lf 139100906021037)) (node (lf 107598678076773038304280612) (lf 8117306059743079727116) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3408175))) (node (node (node (lf 1187973) (lf 3424627) (lf 1187973) (lf 1187973)) (node (lf 15637749927) (lf 112156629106716) (lf 15637749927) (lf 15637749927)) (node (lf 13490512069) (lf 1022438071759241238) (lf 13490512069) (lf 13490512069)) (node (lf 1958119) (lf 8117261028144852451348) (lf 1958119) (lf 1958119))) (node (node (lf 3288473613) (lf 136348502523932) (lf 3288473613) (lf 3288473613)) (node (lf 131403519221927) (lf 9371729710346070769708) (lf 131403519221927) (lf 131403519221927)) (node (lf 131405666967695) (lf 140754334122032) (lf 131405666967695) (lf 131405666967695)) (node (lf 141303956283577) (lf 140752387751958) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1269787) (lf 138547525812276) (lf 1269787) (lf 1269787)) (node (lf 8120639513) (lf 1144052852273938484) (lf 8120639513) (lf 8120639513)) (node (lf 16711884953) (lf 1044959922079203408) (lf 16711884953) (lf 16711884953)) (node (lf 3326217) (lf 1153040263674527792) (lf 3326217) (lf 3326217))) (node (node (lf 253977) (lf 1135033558995271782) (lf 253977) (lf 253977)) (node (lf 69823216705567) (lf 1022418279878557708) (lf 69823216705567) (lf 69823216705567)) (node (lf 108203214782563297027211302) (lf 7674692288364302270476) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3350935))))) (node (node (node (node (node (lf 548869) (lf 3178821) (lf 548869) (lf 548869)) (node (lf 237593) (lf 1144050653854679160) (lf 237593) (lf 237593)) (node (lf 105015911243935) (lf 1022424876948422668) (lf 105015911243935) (lf 105015911243935)) (node (lf 1071984270166999206) (lf 1153024868095590412) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 1384593) (lf 3408249) (lf 1384593) (lf 1384593)) (node (lf 15637815465) (lf 1144026463994478620) (lf 15637815465) (lf 15637815465)) (node (lf 14564270277) (lf 1022408385213284378) (lf 14564270277) (lf 14564270277)) (node (lf 16040911055) (lf 7231862348601457147924) (lf 16040911055) (lf 16040911055))) (node (node (lf 9731956877) (lf 139646903238684) (lf 9731956877) (lf 9731956877)) (node (lf 105015105872015) (lf 837764095133827116) (lf 105015105872015) (lf 105015105872015)) (node (lf 122609439662223) (lf 1022425979412856888) (lf 122609439662223) (lf 122609439662223)) (node (lf 136904835801273) (lf 6789194537325686030362) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 50031738724379) (lf 102263507648570) (lf 50031738724379) (lf 50031738724379)) (node (lf 1531963) (lf 102261024571450) (lf 1531963) (lf 1531963)) (node (lf 12765696388745191374874) (lf 1044959922616074328) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 3293453) (lf 7674692312553558081592) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1204359) (lf 3490127) (lf 1204359) (lf 1204359)) (node (lf 55528894275619) (lf 783720896249823260) (lf 55528894275619) (lf 55528894275619)) (node (lf 466993) (lf 846754801915494414) (lf 466993) (lf 466993)) (node (lf 136904835916005) (lf 5682272792713718054926) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 13624254603) (lf 3441023) (lf 13624254603) (lf 13624254603)) (node (lf 12550791339) (lf 136347495694364) (lf 12550791339) (lf 12550791339)) (node (lf 927853687049044106) (lf 1022418281489170468) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 140753461969072) (lf 8117414150532183326740) (lf 140753461969072) (lf 140753461969072))) (node (node (lf 12013723795) (lf 1144001175697211422) (lf 12013723795) (lf 12013723795)) (node (lf 11879702701) (lf 7600896323561772761134) (lf 11879702701) (lf 11879702701)) (node (lf 12396644407632368042000) (lf 1022431477239513148) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 14020088513050675347548) (lf 7969849208440028119066) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1946378261) (lf 1035940073407561804) (lf 1946378261) (lf 1946378261)) (node (lf 102816351084699) (lf 1135019264605634636) (lf 102816351084699) (lf 102816351084699)) (node (lf 12839492374438441746460) (lf 8117206980551277395980) (lf 12839492374438441746460) (lf 12839492374438441746460)) (node (lf 3293463) (lf 8560145037491505184828) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1220741) (lf 3539291) (lf 1220741) (lf 1220741)) (node (lf 56628003266595) (lf 95663551791132) (lf 56628003266595) (lf 56628003266595)) (node (lf 15369543875) (lf 1022418280415428628) (lf 15369543875) (lf 15369543875)) (node (lf 811083) (lf 1153011674090078222) (lf 811083) (lf 811083))) (node (node (lf 918813498284261508) (lf 8925904924) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 90673421238059478307602444) (lf 9371729702649489375262) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 121510062301387) (lf 846767996055027750) (lf 121510062301387) (lf 121510062301387)) (node (lf 2056419) (lf 6493947550754970746902) (lf 2056419) (lf 2056419))) (node (node (lf 1252017190694215686) (lf 95666437521454) (lf 1252017190694215686) (lf 1252017190694215686)) (node (lf 33538930286613) (lf 9150620984139798331438) (lf 33538930286613) (lf 33538930286613)) (node (lf 14832672917) (lf 1022424880303865918) (lf 14832672917) (lf 14832672917)) (node (lf 1720444884832141374) (lf 6789194543922755797030) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 1302559) (lf 126452763508826) (lf 1302559) (lf 1302559)) (node (lf 68723570860061) (lf 138546787385434) (lf 68723570860061) (lf 68723570860061)) (node (lf 811075) (lf 6789095450437302304780) (lf 811075) (lf 811075)) (node (lf 3211559) (lf 1153042463637340222) (lf 3211559) (lf 3211559)))) (node (node (node (lf 204817) (lf 3228009) (lf 204817) (lf 204817)) (node (lf 7046766631) (lf 139646432870428) (lf 7046766631) (lf 7046766631)) (node (lf 1646665) (lf 1022408384944848918) (lf 1646665) (lf 1646665)) (node (lf 7315693613) (lf 1153049057485979662) (lf 7315693613) (lf 7315693613))) (node (node (lf 6420178585566483398790) (lf 9060483100) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 34637904994343) (lf 1026907583170740254) (lf 34637904994343) (lf 34637904994343)) (node (lf 12322920481182758551622) (lf 1130506872374657072) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 2007269) (lf 7010609507207108591638) (lf 2007269) (lf 2007269))) (node (node (lf 5972893717) (lf 113258623778868) (lf 5972893717) (lf 5972893717)) (node (lf 12013854871) (lf 125351037239348) (lf 12013854871) (lf 12013854871)) (node (lf 1777753) (lf 140754334285892) (lf 1777753) (lf 1777753)) (node (lf 3260675) (lf 7969840213335401267248) (lf 3260675) (lf 3260675))) (node (node (lf 122606218043535) (lf 1035953267547095140) (lf 122606218043535) (lf 122606218043535)) (node (lf 138551150198956) (lf 9372081021903331885156) (lf 138551150198956) (lf 138551150198956)) (node (lf 128108474179749) (lf 7010555458514021908492) (lf 128108474179749) (lf 128108474179749)) (lf 3391797)))) (node (node (node (node (lf 155659) (lf 3293509) (lf 155659) (lf 155659)) (node (lf 794653) (lf 783713199668314140) (lf 794653) (lf 794653)) (node (lf 17114325167) (lf 1022438071088152588) (lf 17114325167) (lf 17114325167)) (node (lf 1908841) (lf 1153025967607234572) (lf 1908841) (lf 1908841))) (node (node (lf 1646761) (lf 3187075) (lf 1646761) (lf 1646761)) (node (lf 3020251171) (lf 1035941170838618140) (lf 3020251171) (lf 3020251171)) (node (lf 15638143177) (lf 1022420479841370138) (lf 15638143177) (lf 15638143177)) (node (lf 16040714415) (lf 6789194534027151147028) (lf 16040714415) (lf 16040714415))) (node (node (lf 14026940557) (lf 783713205506916382) (lf 14026940557) (lf 14026940557)) (node (lf 8781505959783715651750) (lf 918828888426643500) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8781650092566125297806) (lf 124809469427768) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1121530463204868280) (lf 1153018271965249562) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 85231410240267290920763402) (lf 1026922978682372154) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 94905178124558541550665754) (lf 1116994970223116346) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1810525) (lf 1044959922884509788) (lf 1810525) (lf 1810525)) (node (lf 3260687) (lf 8560136028093227171896) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1335435) (lf 3260753) (lf 1335435) (lf 1335435)) (node (lf 88253503491431971867082756) (lf 927836086473162780) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5570650179) (lf 1022431474152505358) (lf 5570650179) (lf 5570650179)) (node (lf 136904835899593) (lf 6936651389728249266190) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 11476885643) (lf 8926265351) (lf 11476885643) (lf 11476885643)) (node (lf 6862972516324592599178) (lf 1135032458745249820) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 51132458688581) (lf 1022421580024102948) (lf 51132458688581) (lf 51132458688581)) (node (lf 958547) (lf 7231979442191768993812) (lf 958547) (lf 958547))) (node (node (lf 29139004465171) (lf 837764097616855084) (lf 29139004465171) (lf 29139004465171)) (node (lf 11879686289) (lf 9371783754641110941742) (lf 11879686289) (lf 11879686289)) (node (lf 14027432137) (lf 1130522266342981692) (lf 14027432137) (lf 14027432137)) (node (lf 114852565098911132447113276) (lf 6789194542823244169252) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 15944730714125) (lf 113258623877198) (lf 15944730714125) (lf 15944730714125)) (node (lf 9224218816401005428890) (lf 1135019264605683788) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 14966972575) (lf 6936642381429482881036) (lf 14966972575) (lf 14966972575)) (node (lf 3244315) (lf 1153029269363392572) (lf 3244315) (lf 3244315)))) (node (node (node (lf 122887) (lf 3375457) (lf 122887) (lf 122887)) (node (lf 10847144907794660253702) (lf 1116988373152940060) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 8412634141899923931268) (lf 1022421578950361108) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1958115) (lf 1153018271159943182) (lf 1958115) (lf 1958115))) (node (node (lf 1171471) (lf 102263641554972) (lf 1171471) (lf 1171471)) (node (lf 95119232770189) (lf 837756398552432670) (lf 95119232770189) (lf 95119232770189)) (node (lf 121509793849485) (lf 1022424878693253158) (lf 121509793849485) (lf 121509793849485)) (node (lf 2007157) (lf 7674539171474529533974) (lf 2007157) (lf 2007157))) (node (node (lf 10671562903) (lf 95666437832750) (lf 10671562903) (lf 10671562903)) (node (lf 93091568025198314593337364) (lf 9372062977818008420398) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 120960776175764) (lf 1022438074443595838) (lf 120960776175764) (lf 120960776175764)) (node (lf 141304358756543) (lf 8560118003799113007142) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 2080563215) (lf 125351037239301) (lf 2080563215) (lf 2080563215)) (node (lf 4094009373) (lf 1035953265466703968) (lf 4094009373) (lf 4094009373)) (node (lf 1859779) (lf 8117261023746805940236) (lf 1859779) (lf 1859779)) (node (lf 3326247) (lf 8560226106682844512324) (lf 3326247) (lf 3326247)))) (node (node (node (lf 598057) (lf 3391851) (lf 598057) (lf 598057)) (node (lf 3825606697) (lf 102261024309276) (lf 3825606697) (lf 3825606697)) (node (lf 7047028807) (lf 1022420479572934678) (lf 7047028807) (lf 7047028807)) (node (lf 1957999) (lf 7969669061156398088212) (lf 1957999) (lf 1957999))) (node (node (lf 7600842271574514024582) (lf 125353386082332) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 34637770711055) (lf 1144001175227203614) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912858300615) (lf 1022431476434206768) (lf 114912858300615) (lf 114912858300615)) (node (lf 2039929) (lf 8560136009401529499670) (lf 2039929) (lf 2039929))) (node (node (lf 10268893333) (lf 9060483124) (lf 10268893333) (lf 10268893333)) (node (lf 101167016493206) (lf 139646433230900) (lf 101167016493206) (lf 101167016493206)) (node (lf 1549304248486395928) (lf 124809469542470) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 3547567) (lf 1153024870511509552) (lf 3547567) (lf 3547567))) (node (node (lf 999886538786652302) (lf 1135032459483644004) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4228341791) (lf 1022395190134030348) (lf 4228341791) (lf 4228341791)) (node (lf 9003056068993060733092) (lf 6936804511016068513804) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3309881)))) (node (node (node (node (lf 548883) (lf 3227975) (lf 548883) (lf 548883)) (node (lf 2617548835) (lf 927828389891653660) (lf 2617548835) (lf 2617548835)) (node (lf 4228358193) (lf 140754333827084) (lf 4228358193) (lf 4228358193)) (node (lf 66527500755017) (lf 999920072951300108) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1812045835) (lf 3416479) (lf 1812045835) (lf 1812045835)) (node (lf 3959808043) (lf 6443188252) (lf 3959808043) (lf 3959808043)) (node (lf 6107537483) (lf 1022431474957811738) (lf 6107537483) (lf 6107537483)) (node (lf 16040730801) (lf 6936804515414115024916) (lf 16040730801) (lf 16040730801))) (node (node (lf 1543675923) (lf 86870344810526) (lf 1543675923) (lf 1543675923)) (node (lf 8781505959233624260750) (lf 1144008871808598060) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 53331750412361) (lf 855787289937690684) (lf 53331750412361) (lf 53331750412361)) (node (lf 1040507) (lf 8117396139432208695322) (lf 1040507) (lf 1040507))) (node (node (lf 102815008776339) (lf 1135009369605242938) (lf 102815008776339) (lf 102815008776339)) (node (lf 105016045559987) (lf 9150611983537613340730) (lf 105016045559987) (lf 105016045559987)) (node (lf 68725718605901) (lf 17181728990) (lf 68725718605901) (lf 68725718605901)) (node (lf 3227925) (lf 1153029269094957112) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1597603) (lf 3227993) (lf 1597603) (lf 1597603)) (node (lf 125905692598437) (lf 1035922479140667420) (lf 125905692598437) (lf 125905692598437)) (node (lf 1017924579749298371) (lf 1044959917650018318) (lf 1017924579749298371) (lf 1017924579749298371)) (node (lf 9150634525732254580904) (lf 6493947546356924235790) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 42334217805837) (lf 86870478536732) (lf 42334217805837) (lf 42334217805837)) (node (lf 26941055082509) (lf 1144040757645852700) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535388872717) (lf 1022435873675477028) (lf 44535388872717) (lf 44535388872717)) (node (lf 974899) (lf 1153029266679037972) (lf 974899) (lf 974899))) (node (node (lf 10182836931262867980292) (lf 94566926254124) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 3557187603) (lf 9298086850338686091310) (lf 3557187603) (lf 3557187603)) (node (lf 6107586579) (lf 122058407960636) (lf 6107586579) (lf 6107586579)) (node (lf 139104664395965) (lf 8560081973902582349860) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 51131384569883) (lf 1035941172919189582) (lf 51131384569883) (lf 51131384569883)) (node (lf 4094124077) (lf 9372062994310682837068) (lf 4094124077) (lf 4094124077)) (node (lf 53332555800657) (lf 8117234002149041668108) (lf 53332555800657) (lf 53332555800657)) (node (lf 3244321) (lf 1153035866433257532) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1171591) (lf 3514795) (lf 1171591) (lf 1171591)) (node (lf 127005338427555) (lf 112155286732828) (lf 127005338427555) (lf 127005338427555)) (node (lf 98531217785703672605851654) (lf 1022431474555158548) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1859787) (lf 1153022669206519822) (lf 1859787) (lf 1859787))) (node (node (lf 81605370723237347941498886) (lf 113258623778844) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 103915728511117) (lf 918821191442595870) (lf 103915728511117) (lf 103915728511117)) (node (lf 121509793800333) (lf 1022438072832983078) (lf 121509793800333) (lf 121509793800333)) (node (lf 8389566565) (lf 1153006177068728342) (lf 8389566565) (lf 8389566565))) (node (node (lf 1302679) (lf 1035923580733145134) (lf 1302679) (lf 1302679)) (node (lf 12819308723) (lf 1135009369000722484) (lf 12819308723) (lf 12819308723)) (node (lf 14967054535) (lf 140754334236734) (lf 14967054535) (lf 14967054535)) (node (lf 141304359002361) (lf 1153024869840420902) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 34636696838159) (lf 126450683084805) (lf 34636696838159) (lf 34636696838159)) (node (lf 68723570810925) (lf 1117019159478976608) (lf 68723570810925) (lf 68723570810925)) (node (lf 57731139018789) (lf 6936714439023520940044) (lf 57731139018789) (lf 57731139018789)) (node (lf 3440941) (lf 1153049062720471132) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1253511) (lf 3285391) (lf 1253511) (lf 1253511)) (node (lf 11342766245) (lf 1135009369000722460) (lf 11342766245) (lf 11342766245)) (node (lf 5973352521) (lf 1022425977131155478) (lf 5973352521) (lf 5973352521)) (node (lf 8523735119) (lf 6789095454835348815892) (lf 8523735119) (lf 8523735119))) (node (node (lf 3288473615) (lf 136347495137285) (lf 3288473615) (lf 3288473615)) (node (lf 97318524510351) (lf 9298194927933650157598) (lf 97318524510351) (lf 97318524510351)) (node (lf 131405666967751) (lf 1044959919931719728) (lf 131405666967751) (lf 131405666967751)) (node (lf 13872496543863466033208) (lf 8117423158830949711894) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 14563877013) (lf 136348368306228) (lf 14563877013) (lf 14563877013)) (node (lf 3825639465) (lf 1135033558256894004) (lf 3825639465) (lf 3825639465)) (node (lf 2040025) (lf 1022435876628267088) (lf 2040025) (lf 2040025)) (node (lf 3227913) (lf 1153029268558086192) (lf 3227913) (lf 3227913))) (node (node (lf 8191210140077751713934) (lf 1144039658738401380) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8523341855) (lf 1022407284762116108) (lf 8523341855) (lf 8523341855)) (node (lf 57731273252903) (lf 8560117989505461846028) (lf 57731273252903) (lf 57731273252903)) (lf 3473723)))) (node (node (node (node (lf 1204357) (lf 3457357) (lf 1204357) (lf 1204357)) (node (lf 11476967587) (lf 1035914782559158300) (lf 11476967587) (lf 11476967587)) (node (lf 516145) (lf 1022407284896333838) (lf 516145) (lf 516145)) (node (lf 13282128667113555558440) (lf 6936642382528994508814) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 2885902347) (lf 3539325) (lf 2885902347) (lf 2885902347)) (node (lf 11611234467) (lf 138546787336220) (lf 11611234467) (lf 11611234467)) (node (lf 13758980291) (lf 1044959918455324698) (lf 13758980291) (lf 13758980291)) (node (lf 17248690353) (lf 1153022669609173012) (lf 17248690353) (lf 17248690353))) (node (node (lf 10134659219) (lf 86870479077406) (lf 10134659219) (lf 10134659219)) (node (lf 3288703017) (lf 9371981911925203976236) (lf 3288703017) (lf 3288703017)) (node (lf 101553310987325458780586000) (lf 891816086956720188) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2089211) (lf 7969840201240773361690) (lf 2089211) (lf 2089211))) (node (node (lf 102265185853586) (lf 927853682350473292) (lf 102265185853586) (lf 102265185853586)) (node (lf 103916399648923) (lf 9372080998813587701818) (lf 103916399648923) (lf 103916399648923)) (node (lf 53332555702301) (lf 5460875833932270125068) (lf 53332555702301) (lf 53332555702301)) (node (lf 3162391) (lf 1153042463234687032) (lf 3162391) (lf 3162391)))) (node (node (node (lf 172037) (lf 3391835) (lf 172037) (lf 172037)) (node (lf 1026915284114751620) (lf 95661001654300) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 97926681079912863791333380) (lf 1022401787740766228) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 909411) (lf 999883789201260558) (lf 909411) (lf 909411))) (node (node (lf 81000834017453136398098436) (lf 95666437472284) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 90671650296583557193433100) (lf 6862963501421172195358) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 100344827939109294114947140) (lf 140752723410980) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 111830139851395718072385586) (lf 8560280123490093989908) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1237015) (lf 1116987274514333740) (lf 1237015) (lf 1237015)) (node (lf 12550824099) (lf 1116988373153349678) (lf 12550824099) (lf 12550824099)) (node (lf 16443449541) (lf 1130531062436134972) (lf 16443449541) (lf 16443449541)) (node (lf 1139548161054572732) (lf 1153024869706203172) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 4093878285) (lf 1144027564110495822) (lf 4093878285) (lf 4093878285)) (node (lf 33539064504349) (lf 9298276019115222040654) (lf 33539064504349) (lf 33539064504349)) (node (lf 1585320401323098192) (lf 5682272791614206427148) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3195173) (lf 140752388063292) (lf 3195173) (lf 3195173)))) (node (node (node (lf 139271) (lf 3457381) (lf 139271) (lf 139271)) (node (lf 1384489) (lf 125351036878876) (lf 1384489) (lf 1384489)) (node (lf 13893165251) (lf 1044959918052671508) (lf 13893165251) (lf 13893165251)) (node (lf 1663147) (lf 1153029266276384782) (lf 1663147) (lf 1663147))) (node (node (lf 96217938911371) (lf 9060433948) (lf 96217938911371) (lf 96217938911371)) (node (lf 846773498580123788) (lf 927828391100006430) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 990904631520952460) (lf 140754334040102) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16712114405) (lf 1153018271696814102) (lf 16712114405) (lf 16712114405))) (node (node (lf 3825410071) (lf 1144009971924451374) (lf 3825410071) (lf 3825410071)) (node (lf 12819308695) (lf 113256140750900) (lf 12819308695) (lf 12819308695)) (node (lf 14899937478) (lf 1022438074846249028) (lf 14899937478) (lf 14899937478)) (node (lf 141304291885304) (lf 7010609521500759752752) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 105014032031887) (lf 136348502524000) (lf 105014032031887) (lf 105014032031887)) (node (lf 12685099180) (lf 1144050653250650208) (lf 12685099180) (lf 12685099180)) (node (lf 107598678058756990325784612) (lf 1153011673955860492) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3457327))) (node (node (node (lf 1253509) (lf 3473779) (lf 1253509) (lf 1253509)) (node (lf 11879653541) (lf 1026932871938015260) (lf 11879653541) (lf 11879653541)) (node (lf 14027399367) (lf 124809469149206) (lf 14027399367) (lf 14027399367)) (node (lf 2089199) (lf 1153006176934510612) (lf 2089199) (lf 2089199))) (node (node (lf 5435957261) (lf 138546786828293) (lf 5435957261) (lf 5435957261)) (node (lf 105015240155279) (lf 837764092583641132) (lf 105015240155279) (lf 105015240155279)) (node (lf 122609439695047) (lf 846777891659677752) (lf 122609439695047) (lf 122609439695047)) (node (lf 136905641238713) (lf 6936714446720102334490) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 32437673631771) (lf 139646903238708) (lf 32437673631771) (lf 32437673631771)) (node (lf 11511308765289616048152) (lf 918836585008037946) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 16711885001) (lf 140752723771472) (lf 16711885001) (lf 16711885001)) (node (lf 3178765) (lf 1153042462697816112) (lf 3178765) (lf 3178765))) (node (node (lf 6509813785) (lf 1144040758115811430) (lf 6509813785) (lf 6509813785)) (node (lf 69823216607263) (lf 846753702403866636) (lf 69823216607263) (lf 69823216607263)) (node (lf 131407277777063) (lf 7969840193544191967244) (lf 131407277777063) (lf 131407277777063)) (lf 3375425))))) (node (node (node (node (node (lf 90119) (lf 3195205) (lf 90119) (lf 90119)) (node (lf 6509797401) (lf 1144052852743716988) (lf 6509797401) (lf 6509797401)) (node (lf 140200551866543) (lf 1022425976460066828) (lf 140200551866543) (lf 140200551866543)) (node (lf 8781695141208057757862) (lf 7231979437793722482700) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1646737) (lf 3424633) (lf 1646737) (lf 1646737)) (node (lf 15637881001) (lf 113255738097692) (lf 15637881001) (lf 15637881001)) (node (lf 15638012101) (lf 1022413882771505178) (lf 15638012101) (lf 15638012101)) (node (lf 16040911023) (lf 8117306064141126238228) (lf 16040911023) (lf 16040911023))) (node (node (lf 11879456911) (lf 139646432673799) (lf 11879456911) (lf 11879456911)) (node (lf 131403384938639) (lf 8412553061706957799468) (lf 131403384938639) (lf 131403384938639)) (node (lf 131406606491791) (lf 1022431476971077688) (lf 131406606491791) (lf 131406606491791)) (node (lf 1153058410180968664) (lf 6936768489915630878746) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 50031738740763) (lf 102261024309255) (lf 50031738740763) (lf 50031738740763)) (node (lf 34638710399003) (lf 1026922976333479994) (lf 34638710399003) (lf 34638710399003)) (node (lf 12765696388745191309338) (lf 140752723837016) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 3162383) (lf 7969840217733447778360) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1335431) (lf 3178833) (lf 1335431) (lf 1335431)) (node (lf 55528357437477) (lf 94561490010140) (lf 55528357437477) (lf 55528357437477)) (node (lf 1441185969646010416) (lf 1022420479036063758) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 16712016103) (lf 6124994650483552600078) (lf 16712016103) (lf 16712016103))) (node (node (lf 10403045515) (lf 3473791) (lf 10403045515) (lf 10403045515)) (node (lf 11745452171) (lf 138546787385372) (lf 11745452171) (lf 11745452171)) (node (lf 1679437) (lf 846766896543399972) (lf 1679437) (lf 1679437)) (node (lf 140753059315888) (lf 999902481301864468) (lf 140753059315888) (lf 140753059315888))) (node (node (lf 12013756563) (lf 1144001175831429150) (lf 12013756563) (lf 12013756563)) (node (lf 11879702697) (lf 837765194645454894) (lf 11879702697) (lf 11879702697)) (node (lf 14027448525) (lf 1130517868296405052) (lf 14027448525) (lf 14027448525)) (node (lf 14020088513050675347516) (lf 8117423161029972967450) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1946378253) (lf 1117004866700378188) (lf 1946378253) (lf 1946378253)) (node (lf 9224227824150620029098) (lf 1026932871938179148) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16980353229) (lf 5682263784414951669772) (lf 16980353229) (lf 16980353229)) (node (lf 3326231) (lf 1153025970828460092) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1351813) (lf 3244381) (lf 1351813) (lf 1351813)) (node (lf 10846892702916925472774) (lf 95663954444316) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 13758963909) (lf 846758100450377748) (lf 13758963909) (lf 13758963909)) (node (lf 811051) (lf 1153012773601722382) (lf 811051) (lf 811051))) (node (node (lf 7527046280383705464964) (lf 3489890311) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 103915728511147) (lf 837756396002246686) (lf 103915728511147) (lf 103915728511147)) (node (lf 114912724082829) (lf 1022420480646676518) (lf 114912724082829) (lf 114912724082829)) (node (lf 2056371) (lf 6789095455934860443670) (lf 2056371) (lf 2056371))) (node (node (lf 1252017190627065862) (lf 837765197128482862) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 31339638464533) (lf 9298194936729743179822) (lf 31339638464533) (lf 31339638464533)) (node (lf 16443482261) (lf 1022425979815510078) (lf 16443482261) (lf 16443482261)) (node (lf 1720444884832075838) (lf 6936768496512700645414) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 2080595991) (lf 136348368306266) (lf 2080595991) (lf 2080595991)) (node (lf 4094074925) (lf 139646433230938) (lf 4094074925) (lf 4094074925)) (node (lf 811043) (lf 6936669403027247153164) (lf 811043) (lf 811043)) (node (lf 3227943) (lf 140752388079678) (lf 3227943) (lf 3227943)))) (node (node (node (lf 335889) (lf 3309929) (lf 335889) (lf 335889)) (node (lf 3288670245) (lf 918836583665713180) (lf 3288670245) (lf 3288670245)) (node (lf 4899528773) (lf 1022413882503069718) (lf 4899528773) (lf 4899528773)) (node (lf 8389501005) (lf 6789077440436839301140) (lf 8389501005) (lf 8389501005))) (node (node (lf 7600770206283894702214) (lf 125351036682245) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 26941189316623) (lf 1035914782559698974) (lf 26941189316623) (lf 26941189316623)) (node (lf 100949364581849158054887438) (lf 1022421580829409328) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 8523817079) (lf 7674692293861860409366) (lf 8523817079) (lf 8523817079))) (node (node (lf 466969) (lf 113258757996596) (lf 466969) (lf 466969)) (node (lf 12819161239) (lf 126450683084852) (lf 12819161239) (lf 12819161239)) (node (lf 66526963769417) (lf 1022431477910601798) (lf 66526963769417) (lf 66526963769417)) (node (lf 3293443) (lf 8117414165925346115632) (lf 3293443) (lf 3293443))) (node (node (lf 122608365592727) (lf 1117018060839911524) (lf 122608365592727) (lf 122608365592727)) (node (lf 16912982188) (lf 9298276032309361573990) (lf 16912982188) (lf 16912982188)) (node (lf 1099005867797004484) (lf 7231916387398939181068) (lf 1099005867797004484) (lf 1099005867797004484)) (lf 3424565)))) (node (node (node (node (lf 286731) (lf 3342661) (lf 286731) (lf 286731)) (node (lf 794649) (lf 86864908501020) (lf 794649) (lf 794649)) (node (lf 17114325151) (lf 124809469067276) (lf 17114325151) (lf 17114325151)) (node (lf 66527500755045) (lf 1153029266142167052) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 7379454317793767374980) (lf 3219847) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 3959791659) (lf 1117005965339246620) (lf 3959791659) (lf 3959791659)) (node (lf 8560262142083443769540) (lf 1130506870898262042) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 17248936169) (lf 6936768486617095995412) (lf 17248936169) (lf 17248936169))) (node (node (lf 14027202705) (lf 86870344499230) (lf 14027202705) (lf 14027202705)) (node (lf 8781442908838841073806) (lf 1026915279752134700) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8781650092016033906830) (lf 1044959920468590648) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1153058409375531192) (lf 6936804518712649908250) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 85232590831888008332066826) (lf 1035930177802911802) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 94905178124558541550600218) (lf 1135009369001033786) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 53332555817037) (lf 140752723869788) (lf 53332555817037) (lf 53332555817037)) (node (lf 3326223) (lf 1153024871048380472) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1597579) (lf 3342673) (lf 1597579) (lf 1597579)) (node (lf 88255274378863047984037892) (lf 94564040146972) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13356277955) (lf 1022435872199081998) (lf 13356277955) (lf 13356277955)) (node (lf 136904835899561) (lf 7010438366023221690382) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 13624369291) (lf 86863432089605) (lf 13624369291) (lf 13624369291)) (node (lf 1417261) (lf 1144039658134208540) (lf 1417261) (lf 1417261)) (node (lf 42336231399437) (lf 1022424878559035428) (lf 42336231399437) (lf 42336231399437)) (node (lf 958515) (lf 8117423157731438084116) (lf 958515) (lf 958515))) (node (node (lf 83417800140907063963435012) (lf 918828890909671468) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 797232803100295312) (lf 918829987535618094) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14027432081) (lf 990895278759051324) (lf 14027432081) (lf 14027432081)) (node (lf 141304224719069) (lf 6936768495413189017636) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 33537051025429) (lf 113258623926350) (lf 33537051025429) (lf 33537051025429)) (node (lf 9224227823600260169882) (lf 1144026463994642508) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 17114587295) (lf 7010429357724455305228) (lf 17114587295) (lf 17114587295)) (node (lf 3277083) (lf 1153030368875036732) (lf 3277083) (lf 3277083)))) (node (node (node (lf 188423) (lf 3408225) (lf 188423) (lf 188423)) (node (lf 10847144907794593103878) (lf 1135002771930857500) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1630279) (lf 1022424877485293588) (lf 1630279) (lf 1630279)) (node (lf 2056431) (lf 7010591488410552565774) (lf 2056431) (lf 2056431))) (node (node (lf 43433863667727) (lf 112159112134684) (lf 43433863667727) (lf 43433863667727)) (node (lf 103915460059277) (lf 8412553054010376405022) (lf 103915460059277) (lf 103915460059277)) (node (lf 121510062301381) (lf 1022425978204897318) (lf 121510062301381) (lf 121510062301381)) (node (lf 8389599349) (lf 7969687076654419230742) (lf 8389599349) (lf 8389599349))) (node (node (lf 10671546515) (lf 95666437881902) (lf 10671546515) (lf 10671546515)) (node (lf 93091568007182266614972436) (lf 9372080992216517935150) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 134155184308372) (lf 124809469476926) (lf 134155184308372) (lf 134155184308372)) (node (lf 1153061709118554334) (lf 1153022670817132582) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 4228112407) (lf 125353251864672) (lf 4228112407) (lf 4228112407)) (node (lf 8389107757) (lf 1117018059967332448) (lf 8389107757) (lf 8389107757)) (node (lf 1859747) (lf 999883789067042828) (lf 1859747) (lf 1859747)) (node (lf 3457321) (lf 8560262135479863541828) (lf 3457321) (lf 3457321)))) (node (node (node (lf 79791760605869320014184452) (lf 3457387) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 7046832169) (lf 1026922976333217820) (lf 7046832169) (lf 7046832169)) (node (lf 5436416069) (lf 1130506870629826582) (lf 5436416069) (lf 5436416069)) (node (lf 8523735143) (lf 8117243013746342936596) (lf 8523735143) (lf 8523735143))) (node (node (lf 1187857) (lf 126452763508764) (lf 1187857) (lf 1187857)) (node (lf 91277957943850287122169894) (lf 8486529181489698734110) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 122609573945547) (lf 1022435874480783408) (lf 122609573945547) (lf 122609573945547)) (node (lf 66527500640313) (lf 1153024868766679062) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12416393367) (lf 125353251864628) (lf 12416393367) (lf 12416393367)) (node (lf 104465954029718) (lf 1117018059967332404) (lf 104465954029718) (lf 104465954029718)) (node (lf 12691900407449987383320) (lf 1044959921408114758) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3383707) (lf 1153025970023153712) (lf 3383707) (lf 3383707))) (node (node (lf 999903581552459926) (lf 1144039658134208517) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 8523341883) (lf 1022398488668962828) (lf 8523341883) (lf 8523341883)) (node (lf 1099004218327990436) (lf 7010591487311040937996) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3359035)))) (node (node (node (node (lf 548899) (lf 3260743) (lf 548899) (lf 548899)) (node (lf 2886000675) (lf 86867458637852) (lf 2886000675) (lf 2886000675)) (node (lf 516157) (lf 1022398488803180558) (lf 516157) (lf 516157)) (node (lf 66527500754985) (lf 8560280119092047478796) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 2885787659) (lf 3441021) (lf 2885787659) (lf 2885787659)) (node (lf 3154468875) (lf 125351037190172) (lf 3154468875) (lf 3154468875)) (node (lf 6107553867) (lf 1022435873004388378) (lf 6107553867) (lf 6107553867)) (node (lf 17248886993) (lf 7231952420594004721684) (lf 17248886993) (lf 17248886993))) (node (node (lf 1812111379) (lf 86867861291013) (lf 1812111379) (lf 1812111379)) (node (lf 1450033) (lf 9298185928430976794668) (lf 1450033) (lf 1450033)) (node (lf 53331750395977) (lf 1022421581634715708) (lf 53331750395977) (lf 53331750395977)) (node (lf 1007707) (lf 1153022670011826202) (lf 1007707) (lf 1007707))) (node (node (lf 102815008776331) (lf 1135009369739460666) (lf 102815008776331) (lf 102815008776331)) (node (lf 105016045559979) (lf 9298185936127558189114) (lf 105016045559979) (lf 105016045559979)) (node (lf 51133398229021) (lf 17181925598) (lf 51133398229021) (lf 51133398229021)) (node (lf 3277077) (lf 1153030368606601272) (lf 3277077) (lf 3277077)))) (node (node (node (lf 7158066364012550996100) (lf 3277145) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 774711505958748292) (lf 1116987273641295900) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1613893) (lf 140752723230734) (lf 1613893) (lf 1613893)) (node (lf 909421) (lf 6789095451536813932558) (lf 909421) (lf 909421))) (node (node (lf 80999653353768227677749252) (lf 94566925828124) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 33538393350157) (lf 1135043453861691420) (lf 33538393350157) (lf 33538393350157)) (node (lf 51132727140365) (lf 1022438072698765348) (lf 51132727140365) (lf 51132727140365)) (node (lf 811091) (lf 8117504222524730900500) (lf 811091) (lf 811091))) (node (node (lf 10182836931263069331460) (lf 94567060471852) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 1532083) (lf 95663954804782) (lf 1532083) (lf 1532083)) (node (lf 14832836805) (lf 124809469460540) (lf 14832836805) (lf 14832836805)) (node (lf 1153060609606975708) (lf 1153018272636338212) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1946329101) (lf 1117005966212005966) (lf 1946329101) (lf 1946329101)) (node (lf 4094124061) (lf 1117005965339394126) (lf 4094124061) (lf 4094124061)) (node (lf 6510321753) (lf 999880490532110348) (lf 6510321753) (lf 6510321753)) (node (lf 3277089) (lf 8117540273311982485564) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1237127) (lf 3375461) (lf 1237127) (lf 1237127)) (node (lf 15503515811) (lf 113254932578332) (lf 15503515811) (lf 15503515811)) (node (lf 12027736542807803314182) (lf 1022435872601735188) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1859755) (lf 7674692289463813898254) (lf 1859755) (lf 1859755))) (node (node (lf 81605370723245044590043142) (lf 113258757996572) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 103915460010125) (lf 918821191845249054) (lf 103915460010125) (lf 103915460010125)) (node (lf 990906280989769924) (lf 124809469280294) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 8389566517) (lf 1153011674626949142) (lf 8389566517) (lf 8389566517))) (node (node (lf 1253401) (lf 1035923580867362862) (lf 1253401) (lf 1253401)) (node (lf 12416606375) (lf 1144016568389681204) (lf 12416606375) (lf 12416606375)) (node (lf 14967054487) (lf 1022425980218163268) (lf 14967054487) (lf 14967054487)) (node (lf 17249067261) (lf 6936804530807277813808) (lf 17249067261) (lf 17249067261))) (node (node (lf 87421577519247) (lf 126452763508832) (lf 87421577519247) (lf 87421577519247)) (node (lf 68723570810909) (lf 1135033558256894048) (lf 68723570810909) (lf 68723570810909)) (node (lf 59930162274341) (lf 7010501415318493364236) (lf 59930162274341) (lf 59930162274341)) (lf 3457325))) (node (node (node (lf 1384583) (lf 3482023) (lf 1384583) (lf 1384583)) (node (lf 11879653543) (lf 1144016568389681180) (lf 11879653543) (lf 11879653543)) (node (lf 7047094345) (lf 1022431474689376278) (lf 7047094345) (lf 7047094345)) (node (lf 8523735087) (lf 6936669407425293664276) (lf 8523735087) (lf 8523735087))) (node (node (lf 5435957263) (lf 136348368306204) (lf 5435957263) (lf 5435957263)) (node (lf 105015240155303) (lf 9371981904228622581790) (lf 105015240155303) (lf 105015240155303)) (node (lf 114912858267791) (lf 140749300326448) (lf 114912858267791) (lf 114912858267791)) (node (lf 13872496542763149099064) (lf 1153029266813255702) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 14564139161) (lf 136347495333895) (lf 14564139161) (lf 14564139161)) (node (lf 8120639541) (lf 1144040757645852724) (lf 8120639541) (lf 8120639541)) (node (lf 1777817) (lf 1022438075651555408) (lf 1777817) (lf 1777817)) (node (lf 3260681) (lf 1153030368069730352) (lf 3260681) (lf 3260681))) (node (node (lf 253981) (lf 1117019160351539302) (lf 253981) (lf 253981)) (node (lf 34638576082975) (lf 1022408384273760268) (lf 34638576082975) (lf 34638576082975)) (node (lf 108203214782563847118798918) (lf 1153022669072302092) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3506491)))) (node (node (node (node (lf 1335429) (lf 3490125) (lf 1335429) (lf 1335429)) (node (lf 12013838499) (lf 1116979577059786780) (lf 12013838499) (lf 12013838499)) (node (lf 4094107697) (lf 1022408384407977998) (lf 4094107697) (lf 4094107697)) (node (lf 108807751456828358694338600) (lf 7010429358823966933006) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 9597722763) (lf 3359103) (lf 9597722763) (lf 9597722763)) (node (lf 12550774955) (lf 139646433181724) (lf 12550774955) (lf 12550774955)) (node (lf 13758980235) (lf 140752723329050) (lf 13758980235) (lf 13758980235)) (node (lf 140753462165712) (lf 7010609506107596963860) (lf 140753462165712) (lf 140753462165712))) (node (node (lf 10403094675) (lf 1026907585385365534) (lf 10403094675) (lf 10403094675)) (node (lf 11215841098488869093392) (lf 9372062976718496792620) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12396576851988690042896) (lf 1022425979681292348) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2056379) (lf 8117414153830718210074) (lf 2056379) (lf 2056379))) (node (node (lf 102265185853578) (lf 112156629106695) (lf 102265185853578) (lf 102265185853578)) (node (lf 103916399583387) (lf 9150512914241415659596) (lf 103916399583387) (lf 103916399583387)) (node (lf 68725987057693) (lf 6051171644292049518604) (lf 68725987057693) (lf 68725987057693)) (node (lf 3211543) (lf 7231979464182001549372) (lf 3211543) (lf 3211543)))) (node (node (node (lf 303109) (lf 3440987) (lf 303109) (lf 303109)) (node (lf 1026915284316102788) (lf 837765192095219740) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 11953940559313576148996) (lf 1022407285298987028) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1007727) (lf 1153006176531857422) (lf 1007727) (lf 1007727))) (node (node (lf 112709673787531) (lf 95660598853639) (lf 112709673787531) (lf 112709673787531)) (node (lf 90673421238059478307651620) (lf 774706003769131038) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 100344827939109294114947084) (lf 140754334023716) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 2056437) (lf 1153042460818767892) (lf 2056437) (lf 2056437))) (node (node (lf 10256524826167014998022) (lf 1135001673023848492) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12550824083) (lf 1144009971320225838) (lf 12550824083) (lf 12550824083)) (node (lf 14564237461) (lf 140750105632828) (lf 14564237461) (lf 14564237461)) (node (lf 2089087) (lf 1153025969217847332) (lf 2089087) (lf 2089087))) (node (node (lf 6241361933) (lf 8926265434) (lf 6241361933) (lf 6241361933)) (node (lf 68723570860085) (lf 125351037239386) (lf 68723570860085) (lf 68723570860085)) (node (lf 1859683) (lf 6936651388628737638412) (lf 1859683) (lf 1859683)) (node (lf 3260709) (lf 1153049060572987452) (lf 3260709) (lf 3260709)))) (node (node (node (lf 139269) (lf 3424615) (lf 139269) (lf 139269)) (node (lf 2751782949) (lf 126450682724380) (lf 2751782949) (lf 2751782949)) (node (lf 15503777987) (lf 140752723279892) (lf 15503777987) (lf 15503777987)) (node (lf 1126030763894587562) (lf 1153030365788028942) (lf 1126030763894587562) (lf 1126030763894587562))) (node (node (lf 113810124955787) (lf 6442680325) (lf 113810124955787) (lf 113810124955787)) (node (lf 846771849111306380) (lf 9371873817837565493278) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 990906280989720716) (lf 1022418282294476848) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 2040053) (lf 6936804516513626652694) (lf 2040053) (lf 2040053))) (node (node (lf 5972893719) (lf 102263507337268) (lf 5972893719) (lf 5972893719)) (node (lf 12416508055) (lf 1035941170838618164) (lf 12416508055) (lf 12416508055)) (node (lf 14899937430) (lf 124809469526084) (lf 14899937430) (lf 14899937430)) (node (lf 3162371) (lf 7231970450385677025328) (lf 3162371) (lf 3162371))) (node (node (lf 122606218076303) (lf 138547391594592) (lf 122606218076303) (lf 122606218076303)) (node (lf 138551150198956) (lf 1144052852273938528) (lf 138551150198956) (lf 138551150198956)) (node (lf 107598678076771388835266596) (lf 7969741114352389636108) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3244337))) (node (node (node (lf 1384581) (lf 3539315) (lf 1384581) (lf 1384581)) (node (lf 12416524453) (lf 1035940071326973980) (lf 12416524453) (lf 12416524453)) (node (lf 14564270279) (lf 1044959918186889238) (lf 14564270279) (lf 14564270279)) (node (lf 1958095) (lf 6789140490831622602772) (lf 1958095) (lf 1958095))) (node (node (lf 401425) (lf 138547391594524) (lf 401425) (lf 401425)) (node (lf 131403519221903) (lf 94564442865708) (lf 131403519221903) (lf 131403519221903)) (node (lf 113813078204559) (lf 1022420481854636088) (lf 113813078204559) (lf 113813078204559)) (node (lf 141303956185305) (lf 1153011674895384602) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 50029859676187) (lf 139647037456436) (lf 50029859676187) (lf 50029859676187)) (node (lf 16711622825) (lf 9371864826031473524794) (lf 16711622825) (lf 16711622825)) (node (lf 16711884953) (lf 140754334384208) (lf 16711884953) (lf 16711884953)) (node (lf 3195149) (lf 140752387964976) (lf 3195149) (lf 3195149))) (node (node (lf 253969) (lf 1144040758250029158) (lf 253969) (lf 253969)) (node (lf 12819325103) (lf 1022420478901846028) (lf 12819325103) (lf 12819325103)) (node (lf 128108608413863) (lf 8117414146134136815628) (lf 128108608413863) (lf 128108608413863)) (lf 3408193))))) (node (node (node (node (node (lf 155655) (lf 3227973) (lf 155655) (lf 155655)) (node (lf 237585) (lf 1144052852877934716) (lf 237585) (lf 237585)) (node (lf 140200551866527) (lf 1022431474018287628) (lf 140200551866527) (lf 140200551866527)) (node (lf 1044962122311188646) (lf 8117423153333391573004) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 1384601) (lf 3449251) (lf 1384601) (lf 1384601)) (node (lf 1400875) (lf 113256140750876) (lf 1400875) (lf 1400875)) (node (lf 14564335817) (lf 1022418280818081818) (lf 14564335817) (lf 14564335817)) (node (lf 17114718415) (lf 1153011674492731412) (lf 17114718415) (lf 17114718415))) (node (node (lf 14026940559) (lf 139647037456412) (lf 14026940559) (lf 14026940559)) (node (lf 131404458745999) (lf 9297996777246626889772) (lf 131404458745999) (lf 131404458745999)) (node (lf 8781650092566125297862) (lf 1022435875017654328) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1153058410180968632) (lf 7010555466210603302938) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 50031738707987) (lf 102263641866298) (lf 50031738707987) (lf 50031738707987)) (node (lf 32439015923739) (lf 1026922976333529146) (lf 32439015923739) (lf 32439015923739)) (node (lf 104576584816600607743361050) (lf 140754334449752) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3211535) (lf 8117414170323392626744) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1597575) (lf 3211601) (lf 1597575) (lf 1597575)) (node (lf 55528894308389) (lf 837764092583575580) (lf 55528894308389) (lf 55528894308389)) (node (lf 1597507) (lf 1022424877082640398) (lf 1597507) (lf 1597507)) (node (lf 15638257833) (lf 6493929531958414721038) (lf 15638257833) (lf 15638257833))) (node (node (lf 11476787339) (lf 3506559) (lf 11476787339) (lf 11476787339)) (node (lf 12550758563) (lf 139646433230876) (lf 12550758563) (lf 12550758563)) (node (lf 44535388921925) (lf 1022420480512458788) (lf 44535388921925) (lf 44535388921925)) (node (lf 974965) (lf 8560136008302017871892) (lf 974965) (lf 974965))) (node (node (lf 801725406134829203) (lf 783720902088310828) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 11879702673) (lf 9150422825756193669166) (lf 11879702673) (lf 11879702673)) (node (lf 14027448521) (lf 972880880249536572) (lf 14027448521) (lf 14027448521)) (node (lf 14020088513050675216444) (lf 1153042461221421082) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 4093878299) (lf 1135019265209892940) (lf 4093878299) (lf 4093878299)) (node (lf 9224227824150620029082) (lf 1035940071327137868) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16913244364) (lf 6051198665889813790732) (lf 16913244364) (lf 16913244364)) (node (lf 3162395) (lf 7969876248729490063420) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1613957) (lf 3342685) (lf 1613957) (lf 1613957)) (node (lf 88859811084653856798556166) (lf 1026916379263352860) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15369576645) (lf 1022420479438716948) (lf 15369576645) (lf 15369576645)) (node (lf 614443) (lf 6936768483318561112078) (lf 614443) (lf 614443))) (node (node (lf 918828891447050372) (lf 9060122652) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 97318390292621) (lf 86867861471262) (lf 97318390292621) (lf 97318390292621)) (node (lf 121509793849541) (lf 1130506871703568422) (lf 121509793849541) (lf 121509793849541)) (node (lf 1859763) (lf 6936669408524805292054) (lf 1859763) (lf 1859763))) (node (node (lf 10268893331) (lf 918829990421299246) (lf 10268893331) (lf 10268893331)) (node (lf 33538661720085) (lf 9371981913024715604014) (lf 33538661720085) (lf 33538661720085)) (node (lf 16443285653) (lf 1022431477373730878) (lf 16443285653) (lf 16443285653)) (node (lf 14093884496544902529086) (lf 8560081975002093977638) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 2080595983) (lf 138547525812314) (lf 2080595983) (lf 2080595983)) (node (lf 4094074909) (lf 1035953265466703962) (lf 4094074909) (lf 4094074909)) (node (lf 1876195) (lf 7674539165976971395084) (lf 1876195) (lf 1876195)) (node (lf 3260711) (lf 1153049060707205182) (lf 3260711) (lf 3260711)))) (node (node (node (lf 598033) (lf 3342697) (lf 598033) (lf 598033)) (node (lf 3825541157) (lf 927843783054671900) (lf 3825541157) (lf 3825541157)) (node (lf 5436416071) (lf 1022418280549646358) (lf 5436416071) (lf 5436416071)) (node (lf 8389500973) (lf 6936651393026784149524) (lf 8389500973) (lf 8389500973))) (node (node (lf 7600842263877932630150) (lf 125353251864604) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 34637904994319) (lf 1116979577060327454) (lf 34637904994319) (lf 34637904994319)) (node (lf 12322920481182758551566) (lf 1022424879364341808) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 8121147495) (lf 7969840199041750106134) (lf 8121147495) (lf 8121147495))) (node (node (lf 729113) (lf 8926216244) (lf 729113) (lf 729113)) (node (lf 104465954128038) (lf 136347495694388) (lf 104465954128038) (lf 104465954128038)) (node (lf 66526963769369) (lf 1022435875957178438) (lf 66526963769369) (lf 66526963769369)) (node (lf 3416479) (lf 999902483180912688) (lf 3416479) (lf 3416479))) (node (node (lf 122608365592719) (lf 1117018059967332359) (lf 122608365592719) (lf 122608365592719)) (node (lf 1564735) (lf 9372063008604333998182) (lf 1564735) (lf 1564735)) (node (lf 1099005867797004452) (lf 8117360102938608271372) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3473717)))) (node (node (node (node (lf 548875) (lf 3162439) (lf 548875) (lf 548875)) (node (lf 794641) (lf 837756396002066460) (lf 794641) (lf 794641)) (node (lf 140200551768223) (lf 1044959917515800588) (lf 140200551768223) (lf 140200551768223)) (node (lf 57731273498697) (lf 8117504218126684389388) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1138699) (lf 3375485) (lf 1138699) (lf 1138699)) (node (lf 3020251147) (lf 1135020364117164060) (lf 3020251147) (lf 3020251147)) (node (lf 1663051) (lf 1022424877887946778) (lf 1663051) (lf 1663051)) (node (lf 17248936145) (lf 8117360107336654782484) (lf 17248936145) (lf 17248936145))) (node (node (lf 936845489248256140) (lf 837756401035460638) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 8781505959783715651726) (lf 1116987273641721900) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1712209) (lf 140752723574840) (lf 1712209) (lf 1712209)) (node (lf 2056315) (lf 7231952423892539605018) (lf 2056315) (lf 2056315))) (node (node (lf 85232590957989897477251090) (lf 1035930177937129530) (lf 85232590957989897477251090) (lf 85232590957989897477251090)) (node (lf 94905178115550791936065562) (lf 1144016568389992506) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 68725987057755) (lf 140754334482524) (lf 68725987057755) (lf 68725987057755)) (node (lf 3178773) (lf 1153025970560024632) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1335443) (lf 3178841) (lf 1335443) (lf 1335443)) (node (lf 88255274414891845003001860) (lf 94564442800156) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13624713411) (lf 1022438071222370318) (lf 13624713411) (lf 13624713411)) (node (lf 16712016073) (lf 999881590177972238) (lf 16712016073) (lf 16712016073))) (node (node (lf 7453250302387237781643) (lf 86870344319004) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 26941055131685) (lf 1117019159478976540) (lf 26941055131685) (lf 26941055131685)) (node (lf 51132458688525) (lf 1022425978070679588) (lf 51132458688525) (lf 51132458688525)) (node (lf 974947) (lf 8560145015501272629268) (lf 974947) (lf 974947))) (node (node (lf 10182728842672787832836) (lf 927836090164428844) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1466419) (lf 918829987938271278) (lf 1466419) (lf 1466419)) (node (lf 941365585509941392) (lf 1022438074309378108) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 141304224719037) (lf 7010555471708161441828) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 51129237069845) (lf 113258758144078) (lf 51129237069845) (lf 51129237069845)) (node (lf 1548349) (lf 9150621000632472748108) (lf 1548349) (lf 1548349)) (node (lf 140202699514015) (lf 7231790286609372577804) (lf 140202699514015) (lf 140202699514015)) (node (lf 3178785) (lf 7969930291925018607676) (lf 3178785) (lf 3178785)))) (node (node (node (lf 319495) (lf 3440993) (lf 319495) (lf 319495)) (node (lf 11745435815) (lf 1144009971319816220) (lf 11745435815) (lf 11745435815)) (node (lf 56630151028807) (lf 1130511268542185492) (lf 56630151028807) (lf 56630151028807)) (node (lf 1958091) (lf 7231952417295469838350) (lf 1958091) (lf 1958091))) (node (node (lf 81604190059559036492267526) (lf 112155286536199) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 103915728511141) (lf 9150422816960100646942) (lf 103915728511141) (lf 103915728511141)) (node (lf 114912724033677) (lf 1022431475763118118) (lf 114912724033677) (lf 114912724033677)) (node (lf 8121131109) (lf 8117261029244364079126) (lf 8121131109) (lf 8121131109))) (node (node (lf 10671546515) (lf 95666572099630) (lf 10671546515) (lf 10671546515)) (node (lf 93091568025196665124454420) (lf 102261024309300) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 134154915709076) (lf 1044959920871243838) (lf 134154915709076) (lf 134154915709076)) (node (lf 1153061709118554302) (lf 7674692302657953431590) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 4228112399) (lf 125351037239303) (lf 4228112399) (lf 4228112399)) (node (lf 8389107741) (lf 1135032458745249888) (lf 8389107741) (lf 8389107741)) (node (lf 1876069) (lf 1153006176397639692) (lf 1876069) (lf 1876069)) (node (lf 3375405) (lf 8560262142076933308496) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1106053) (lf 3506539) (lf 1106053) (lf 1106053)) (node (lf 7046897705) (lf 1035930175722176540) (lf 7046897705) (lf 7046897705)) (node (lf 5973286981) (lf 1022421579084578838) (lf 5973286981) (lf 5973286981)) (node (lf 7449927759) (lf 1153003977911222292) (lf 7449927759) (lf 7449927759))) (node (node (lf 1140973581) (lf 126450682527751) (lf 1140973581) (lf 1140973581)) (node (lf 91277957943850287122169870) (lf 9371972897029367824414) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 114912858300559) (lf 1022438073504071728) (lf 114912858300559) (lf 114912858300559)) (node (lf 13872496543863466164312) (lf 7674701301061115166742) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 14563877015) (lf 125351036878855) (lf 14563877015) (lf 14563877015)) (node (lf 104465551376534) (lf 1135032458745249844) (lf 104465551376534) (lf 104465551376534)) (node (lf 12691900407449987383320) (lf 140752723689542) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3178761) (lf 7969876242132420296752) (lf 3178761) (lf 3178761))) (node (node (lf 999903581552459918) (lf 1144039658604183652) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4228243487) (lf 1022399588180606988) (lf 4228243487) (lf 4228243487)) (node (lf 1892455) (lf 7231952416195958210572) (lf 1892455) (lf 1892455)) (lf 3391803)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342663) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3422871587) (lf 86867861291036) (lf 3422871587) (lf 3422871587)) (node (lf 4228325425) (lf 1022399588314824718) (lf 4228325425) (lf 4228325425)) (node (lf 66527500738633) (lf 1153042460281896972) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1812062219) (lf 3473789) (lf 1812062219) (lf 1812062219)) (node (lf 3959775267) (lf 126450683035676) (lf 3959775267) (lf 3959775267)) (node (lf 6107521091) (lf 1022438072027676698) (lf 6107521091) (lf 6107521091)) (node (lf 17248886961) (lf 8117396136133673811988) (lf 17248886961) (lf 17248886961))) (node (node (lf 5570207763) (lf 86870344859678) (lf 5570207763) (lf 5570207763)) (node (lf 3288719405) (lf 9371972904725949218860) (lf 3288719405) (lf 3288719405)) (node (lf 53331750395921) (lf 882808887701962812) (lf 53331750395921) (lf 53331750395921)) (node (lf 1007675) (lf 7010609509406131847194) (lf 1007675) (lf 1007675))) (node (node (lf 837756402512576650) (lf 1144016568860000314) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 105016045559963) (lf 9371972912422530613306) (lf 105016045559963) (lf 105016045559963)) (node (lf 68725718605853) (lf 140753059471464) (lf 68725718605853) (lf 68725718605853)) (node (lf 3293461) (lf 1153035866164822072) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1089541) (lf 3342681) (lf 1089541) (lf 1089541)) (node (lf 8412490009117514285188) (lf 1135001672419213340) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 55530505150531) (lf 140754333843470) (lf 55530505150531) (lf 55530505150531)) (node (lf 893003) (lf 6936669404126758780942) (lf 893003) (lf 893003))) (node (node (lf 81000833945388945089052676) (lf 94567060045852) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 33538124849165) (lf 1144050653250650140) (lf 33538124849165) (lf 33538124849165)) (node (lf 59929625468997) (lf 124809469263908) (lf 59929625468997) (lf 59929625468997)) (node (lf 811059) (lf 1153035863748902932) (lf 811059) (lf 811059))) (node (node (lf 10268876947) (lf 1026915281966759980) (lf 10268876947) (lf 10268876947)) (node (lf 1466531) (lf 1026916379263762478) (lf 1466531) (lf 1466531)) (node (lf 16443482329) (lf 1044938474623098940) (lf 16443482329) (lf 16443482329)) (node (lf 1153060609606975676) (lf 8560118002699601379364) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 4093878293) (lf 1135020364721520718) (lf 4093878293) (lf 4093878293)) (node (lf 8389107771) (lf 1144027563506270286) (lf 8389107771) (lf 8389107771)) (node (lf 6510321745) (lf 8559955859918876213260) (lf 6510321745) (lf 6510321745)) (node (lf 3326241) (lf 1153040264479834172) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1368199) (lf 3391845) (lf 1368199) (lf 1368199)) (node (lf 15503581351) (lf 6040223772) (lf 15503581351) (lf 15503581351)) (node (lf 12027736546106405347334) (lf 1022438071625023508) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 2056395) (lf 7969840194643703595022) (lf 2056395) (lf 2056395))) (node (node (lf 96217938927759) (lf 6040027141) (lf 96217938927759) (lf 96217938927759)) (node (lf 846773498580123812) (lf 9298077834343338311710) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 936861435992506508) (lf 1044959919260631078) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 7852564533) (lf 1153012774138593302) (lf 7852564533) (lf 7852564533))) (node (node (lf 1677910037) (lf 1116988374025961518) (lf 1677910037) (lf 1677910037)) (node (lf 12416606359) (lf 112156629106740) (lf 12416606359) (lf 12416606359)) (node (lf 14564253847) (lf 1022431477776384068) (lf 14564253847) (lf 14564253847)) (node (lf 17249067257) (lf 8560118009296671146032) (lf 17249067257) (lf 17249067257))) (node (node (lf 105014032031895) (lf 126450683084807) (lf 105014032031895) (lf 105014032031895)) (node (lf 68723570745373) (lf 1144040757645852768) (lf 68723570745373) (lf 68723570745373)) (node (lf 107598678076773038304280644) (lf 7231862344203410636812) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3359023))) (node (node (node (lf 1646727) (lf 3391859) (lf 1646727) (lf 1646727)) (node (lf 12416524455) (lf 112156226453532) (lf 12416524455) (lf 12416524455)) (node (lf 7047159881) (lf 1022435872735952918) (lf 7047159881) (lf 7047159881)) (node (lf 7449731119) (lf 7674539170375017906196) (lf 7449731119) (lf 7449731119))) (node (node (lf 139277) (lf 136347495137287) (lf 139277) (lf 139277)) (node (lf 97318524477583) (lf 9372062969021915398174) (lf 97318524477583) (lf 97318524477583)) (node (lf 122609573945487) (lf 140752723509296) (lf 122609573945487) (lf 122609573945487)) (node (lf 141303956283625) (lf 999920073622388758) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 972878684850667668) (lf 138547391594548) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 8120639529) (lf 1144050653250650164) (lf 8120639529) (lf 8120639529)) (node (lf 16711885001) (lf 124809469624400) (lf 16711885001) (lf 16711885001)) (node (lf 3293449) (lf 1153035865627951152) (lf 3293449) (lf 3293449))) (node (node (lf 6509813789) (lf 1135033558861054054) (lf 6509813789) (lf 6509813789)) (node (lf 69823216705583) (lf 1022413881831981068) (lf 69823216705583) (lf 69823216705583)) (node (lf 108203214782563847118798886) (lf 7010609501709550452748) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3522875)))) (node (node (node (node (lf 1597573) (lf 3359055) (lf 1597573) (lf 1597573)) (node (lf 12013887651) (lf 1134993975837704220) (lf 12013887651) (lf 12013887651)) (node (lf 499769) (lf 1022413881966198798) (lf 499769) (lf 499769)) (node (lf 13282196222757367775272) (lf 8117234003248553295886) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 10403029131) (lf 3383707) (lf 10403029131) (lf 10403029131)) (node (lf 11611234443) (lf 125351037239324) (lf 11611234443) (lf 11611234443)) (node (lf 13893198019) (lf 1022408385884373028) (lf 13893198019) (lf 13893198019)) (node (lf 140753462165680) (lf 7674692292762348781588) (lf 140753462165680) (lf 140753462165680))) (node (node (lf 12013707411) (lf 1035914784640122910) (lf 12013707411) (lf 12013707411)) (node (lf 97318524526761) (lf 9372080991117006307372) (lf 97318524526761) (lf 97318524526761)) (node (lf 12396644407632502292496) (lf 1130512370738184252) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2072701) (lf 1153024869035114522) (lf 2072701) (lf 2072701))) (node (node (lf 102264984453258) (lf 112159246516300) (lf 102264984453258) (lf 102264984453258)) (node (lf 105015911276699) (lf 112156629221452) (lf 105015911276699) (lf 105015911276699)) (node (lf 68725718491165) (lf 6493893502061884063756) (lf 68725718491165) (lf 68725718491165)) (node (lf 3227927) (lf 8117423179721670639676) (lf 3227927) (lf 3227927)))) (node (node (node (lf 565253) (lf 3473755) (lf 565253) (lf 565253)) (node (lf 1368103) (lf 918829986595848220) (lf 1368103) (lf 1368103)) (node (lf 11953940561512800755716) (lf 1022408384810631188) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 909387) (lf 6789140487533087719438) (lf 909387) (lf 909387))) (node (node (lf 112711552835723) (lf 95666571690012) (lf 112711552835723) (lf 112711552835723)) (node (lf 90673421238059478307651596) (lf 9371720695450234617886) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 100344827939107644646129676) (lf 1022413883576811558) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 2007267) (lf 140752387735572) (lf 2007267) (lf 2007267))) (node (node (lf 10256524826167014998022) (lf 1144008872278605868) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 29140480991253) (lf 8486529190285791756334) (lf 29140480991253) (lf 29140480991253)) (node (lf 16443449493) (lf 140752723607612) (lf 16443449493) (lf 16443449493)) (node (lf 1720444884832141422) (lf 1153029267752779812) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 6241624093) (lf 9060483162) (lf 6241624093) (lf 6241624093)) (node (lf 33539064438813) (lf 126450683084890) (lf 33539064438813) (lf 33539064438813)) (node (lf 827491) (lf 8117243009348296425484) (lf 827491) (lf 827491)) (node (lf 3309861) (lf 1153029269497610302) (lf 3309861) (lf 3309861)))) (node (node (node (lf 335877) (lf 3457383) (lf 335877) (lf 335877)) (node (lf 3288670247) (lf 136347495333916) (lf 3288670247) (lf 3288670247)) (node (lf 15503843527) (lf 1022401787874983958) (lf 15503843527) (lf 15503843527)) (node (lf 8389501029) (lf 1153040261392826382) (lf 8389501029) (lf 8389501029))) (node (node (lf 113811198697611) (lf 8926265372) (lf 113811198697611) (lf 113811198697611)) (node (lf 846773498580074636) (lf 86867861782558) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1695823) (lf 846773493613166640) (lf 1695823) (lf 1695823)) (node (lf 16980549861) (lf 7010591492808599076886) (lf 16980549861) (lf 16980549861))) (node (node (lf 204821) (lf 102263641554996) (lf 204821) (lf 204821)) (node (lf 12819259559) (lf 1144027563506122804) (lf 12819259559) (lf 12819259559)) (node (lf 14497136790) (lf 1044959921273897028) (lf 14497136790) (lf 14497136790)) (node (lf 3195139) (lf 7305757426680649449520) (lf 3195139) (lf 3195139))) (node (node (lf 122608365592731) (lf 139646903238752) (lf 122608365592731) (lf 122608365592731)) (node (lf 16912982202) (lf 9371981942711529554020) (lf 16912982202) (lf 16912982202)) (node (lf 134705812644037) (lf 6789194529629104635916) (lf 134705812644037) (lf 134705812644037)) (lf 3309873))) (node (node (node (lf 1646725) (lf 3252619) (lf 1646725) (lf 1646725)) (node (lf 15637749925) (lf 1117004865827602460) (lf 15637749925) (lf 15637749925)) (node (lf 15638012103) (lf 140752723296278) (lf 15638012103) (lf 15638012103)) (node (lf 1958063) (lf 6936714443421567451156) (lf 1958063) (lf 1958063))) (node (node (lf 663569) (lf 138546786828295) (lf 663569) (lf 663569)) (node (lf 96218744414351) (lf 1135001672419278892) (lf 96218744414351) (lf 96218744414351)) (node (lf 122609439694991) (lf 1022421581366280248) (lf 122609439694991) (lf 122609439694991)) (node (lf 141303956185273) (lf 6936723453919357091866) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 32437539397643) (lf 927843786745823290) (lf 32437539397643) (lf 32437539397643)) (node (lf 16711622809) (lf 927843784262795322) (lf 16711622809) (lf 16711622809)) (node (lf 51133398278171) (lf 1022438076188426328) (lf 51133398278171) (lf 51133398278171)) (node (lf 3244301) (lf 1153049059767681072) (lf 3244301) (lf 3244301))) (node (node (lf 6509813777) (lf 1135043454465704056) (lf 6509813777) (lf 6509813777)) (node (lf 12819325087) (lf 1130506869958737932) (lf 12819325087) (lf 12819325087)) (node (lf 131407143297191) (lf 999902480764993548) (lf 131407143297191) (lf 131407143297191)) (lf 3522881))))))
set_option maxRecDepth 524288 in
private def p37977 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x32a466dc08d205201542af4ca98b9e1c7419583dd047a336c5838b5304520f146544cdb8e3a0f748888aff07623502663c229195132f6446877c972b25e45a8c70322192c560f2836a93f3054c1b5499587ce0d9a4c5c05500ae0daa4bcc95f160a1b0c32686bd0d3e1a74383910f050204344c58995011a40b402c860312f227e24c5c98b132b01140238d99197a174c6b1498f87820ef4494498b821a1af43838281062a443c046902d0c9a1b0c30180590da6197c35e870706e21c6c387871d12f2263c4fe83b707da1094851872492f3366466d85f31ae1257e58286c30c9a1af48808b51131618a434f869d0bca1c1c140810d008e023481689790e3a35041e483b712bd25e632686c30c06016438e89f9132a2c541d88978962b34ec66385f31a3d262e582864d1a22262c14086310d3d2c1632686bd0c5e1a744f5c4870e09262e880898b1a82108467c498b96a2440438e89eb1a820f341db8b051316262487d49eb96a2440438e8b9513d227ac046832b162a44461d98d409a2344046a0841f1a212dbe475808c96a3440438e910f1a8218a45a88b9507622dba5a8c62907920edc5a8510f8d7a1c140ba8706a21b1af4885c5730e1144262be8708a20f27344e8808ca20b1eec3b851038ade1dd603687751069440638e83dea1fb43f43b950ff88e6059c2dc856f0a4620cc87ec87f105143ee195808ca1f30fc44a850f78e3a0f8287ac053062543ce4f789f3011943c6083808c9fbb3f7421250ef82ea02320cec5730ab9066e0ce8029033543b614683c1071943ae19190e98cfe0c3a873c38d21c21622872c667079a1ca2871c33d067641ca844c71b0d124222870c7f71002210a86fc71b0d021d3a429c8531045437624390db82ea0a0486cc10d0119406e38b81830b2a406a86bc8010fed217e43a885ea0bb192482e87f2a1ab0c5c17750d388be1802868c89d0fda1d0638987410d660e2280cd011111d3f8638b83eb030a3f841c586472031433e38b81850b093f861f58fe0a19b1c7439b86c10749207e447889f103d432e374866d0e7d432608280e4a0db214483650c785020e02862c55906dd430e2928508a183121404647a791161e9a85fc77500d91fae42487eaa17b17f4319476d8eda1f3a85dc86d0c9142e633d874ca16f19fc18547678ece224285ac33520c5419e38a84930cca419a859c76d111e1c92858c2a30cb942be839865ca15b112426a50ab888a1522854c6c10a9920e644f8838a0db1c542c285830c7e41b23a2c7130e89429e22f8fd4a14b19cc3a250a39122224c3fe48518e222274450876d0ece223c41d90a28ed31da44284fef8e3a3fba851c5850b0618dc3558722a14304840cc506987fe41a284fcb670416297a82dc71d066a416a846c667211a1cfa84ec71d08021d4284dc15306dd426633e865ca12f128424f8034a12b4184849c7130dd219b43a045f98b8217e2848c5c90d06117c304508f893240ca846d0610e51422e3aa874ea11310143a7508788161d3a842c27904e6179a841c5c90b9a0962434c76d10d21922840c649111e227c4345037a06e0b5c191825890831da4420507f8b2e41ea83ec6650b2641ee38990770e4641e6447876d107222743ff5077892a19cc38986a70d561cfc8078580a0eb224c41d5073893a126c01a500fa01e20ea838c031033141be1ec82d690bb2174451506d8d621cfa835c5cb0b9a00d2834c71d066a0eb240dc8751035419e4508767107622743b6888f0b261c8c3558580a0cb1c4c3a04eb18b8e1b7c2f34e0b9d6206d4705506382a60da2830d05511392176443885ca0bf0a4c176505d90ea21b282dc3ff07491cfe389873ea0b305d41c050579072415644f888ea0a721d43ed477590e61dd2828c3390d91413e21684608bf7015c2fd82f904b141360228273043208e2060c04105a60302825c791032322343d8418f8322002c0c75049823e1b22823c06500be024c05a504580860ce409c5043808605c404650418b9217fc32e503f843208d281ec219046d40ee276852ea073171c2e5844aa06f09d413982d6a06b11e423d84d4a0671c7414e865ca0631a0c817c4990cb940b602b8277011940ae08e8171027140a602c847f0119409e08e8138a04b0b5c8105023872e065a810c04101811eee44687ba901f222c407501f8e2240742c2838b10721ab43b6888f0e55407638887ed0fea1db43b4888f1082160c2c286ab0c6e1caa80dc38f20331ae42c350178212030a80ac4890119207640e86490ed221ba809c68b0a19404644f87eca01f1d9c45041f382a607ca806c511092212f2805c71307ee19d414987451fea0e327f6c5bf0dae198c7f6500982a61572803c5c70bc940163cf887f0f111ffe3898673092a1cfc35885808ed71dac3ff500389061c12800c3350d913ffe7ed884a9ffb171c22485ec9ff71b5433383d30e493fe638e833507493fde38987430e8a1a9c31a87249fd30e2c3568fe89feb22847f9c8930fdd3fc619883889fdf0cd415183a49fdb08a42ee4feb8a2216ea7f4c38d0c721c927f3c713107220ec3b68767111e228439186350e7d3f96389867505121d04435c6491142224c4354fe38da20dd43794fe18e2a06141c64fdf862e19d41f884250e823f763fd8fdb913e22727ecc6e10e753f5e3b488a69fab172434282570c11) (ReplayFast.packedGroup 6 0xba403c80430082006c00c806f008a0f24436840d01c606641ef8efb1cfe390488f912490db197c2df86d50e2225644cb829306620e243f6889f10aa1f842ec83490c160dc489842e98daa0104022829d05ba0ebc46c82e9008601040228f3d1d0e376c1f881b511750ba619a83ad220a197c2df871100f20064037801d008a01f44ac8903131a0fbc49189c90b2e1cac44b887510b621b42ec860b1baa096433c860120821a74275848f01ce26e4721867705d219226eac36f03aa390c1758f28931b010c02080451ba9236603c801900de0ffc1cb80e3008601040228e871c86376c8938efc867f35c4012833f220a197c36a871107923b0446c8f9d0c4a27ec4a9898d07e219d47dfc2931f471c9482a90d09f3b0f2438880471f3a44847df4f9da1fa0c54882804712b2265c1f49129058a3e747d148d9a20a010c02088d90c4a27ec4a988ed07e2382a46cc29d0cbe011c46c8fbf07e2254c45d86790c0243dc820869d09d63f1e4a5907f12913efe7e385d31f7d236614e91050cbe1c444fd895911b2240c33c860120821a7422684eb091e143c4dc86771392165c395881f09c5208643a88209d830f24882865f0daa3b048968959132e42cc1f490fd0c1612aa896d09522430fc41f68944a1670f2432f85bf0e22011c4ac899707d2448425582c51f3b174c7ce4ec180fa01bc00e85ef04b2197c19a83671d562364757c6fb0d913aae38886e90cda1c944478e09913e227439f48d9866a256448188d91c0b0fbc84d892291b3010c02088d90ba63abc0da8e0891b3010c02080471d5606d4702433f9ae2197c36a871107ce3b04312833f12a60f2446c90b31319236631283ff123e07d4476433f80de3b0430583e71ae2197c36a807900320f2484a912d0956103407183df0792010c020801b0032011402382df05ba1a64143865b09ae065c19f8e751c3636ac0d29124867f006c00c81970792010419f88d9223f068c0da8dc491b31c4446488af119a0e2446c81850b264072255c65f0b7e1b543888041008e265c88f895905260cc41c4848f0fda227c42a888f0bae1cac2c584ab09b626a2896c40122470ffc8914ec19ae244bc2e990fd062a0f9c32f804307921b54388912d1d8144c636e8706a1670a4c198838921661fb2897d0fd062a0f9c32f8043008e0f2436a87111d6644b639283452257226c3b58424a253265c4fd895905260cc41c486790c0243dc82087f30d3a13ac11f887513721f6c33b82eca24f06ac892c1c7115d425638890950e4944860208047223e123c32e867d0d2626e426b9120a247248c0fa8902a24312444d4511f932e25641498331071219c482e47d384521f4a625c0430082312c0da8c00894f198436b85bf0e2e0a4c19883890fda1fcc44f887510aa21b42eb8649095a129c603511d86620d22740c8a92125375674081b51ba9446e42d88750fcd446619a83fd07ca0e9288bc041008a2166191829905b11f4e36b85bf0cc60c5c14483c50bb20af442c88870fa5361e18b8d86a22b0f7c16e47d7913e1f5a889c25d19ad2dce5b9806ca2230bcc17d83aca21f01b45b980baa21b01e403e832c9b3b03c4020804501ee3672882c67b0e9d43f602080450d3e194416c50f78cf2180a80bc5ad2171365680887fa9b0f0a241764c138b8e304a6bec33506cd35c647e89dc98271b6c31485e491fb082c47e4025804a010c02386bd16a315cc2a7497990ea216a3c2c04b11161e1406845f58cda17d23b9c87f0ee601b2419c82d04221fe43db456da1fa01b2012c56d12f200945a88832965301b4882822a960b21644438894906735f407f86eb1b0e11cc0b385b90a4220a443f88330add15b635e8b0512f218c432680250d462ca431286eb1afa03fc6ca87091b0e059c2dc8d7d1b0e11cc26f856d106621fc4148523182635c42af81051ac705b40464c13894a1184827802d1ac612cc80b8c129b2b15e404681051ae2154c6ca50a385ea09626ccc82f0f37222c3cd4b2996521c0c69d4877912621dc35d4d719afa35c42708c369aa7163c83d402592f22c1401286bd0ae61c243188d3b06fe02325cac211172a1e7a69dc05500b2157a4afcd3b025e1e46418870f911a1e42012c95f12f200942b986990c1614b43874b03877a2c0a69dc46f0add1c3e67c870f0b4e363a66dc06d016a2dce65e87708e1f1b4c32f85bf0e1e1af42c58549086a175c42c8887112a10843924b2980ae0154362836a827f044c09f4025804a44323bec57d011906460c8877c804b19345b986a312f218c45828659004a0f9c66d837f011a041c187871b0e3a34ec5cd83f1165134ee1f683e91699336e1f386c51633015402b836e804b25e43188b05004a0dfc66d4aff878e0f2c57f40258c9a2dcc3518107004a25e438186250c62182c4af85cf0b7e1c6c38786590e3a354c69d835906b608f41868b191a222e6c5bc8b4d163e0ec418b8ce29a7743dc012c9790e0619345b986a30c4a18c44af85cf160a19641bf8cdb0216009416c4cdb8e06336a43cc88710f21aea012c2390066009404685291aa611841ad855e8fc7224c3f14d1f90fe20ca663c7af1953222c3c24b9990662e5643f87b296e725e44af8b050d7a2e54384837f19512c6638e83dd16322e646638b729a231ba4336855f089a1d1c42e85f4998f0ec46634ca98c62)) (q (ReplayFast.packedGroup 6 0x30608480c09fb31c647ec50858b8e4212827c059209d41be14e906ea07b09cc81e502b808640aa813c043204d096602b825888c30164230474f8e361d3a3a6c71b0e991d4638d8750846f011411b43ad8e3a0eb239cc7190e71031e02080c68187010406144338b9610ca09cc0430271039e02980e681d7014c07546098b921822074c05301d1038e02980e281cb014c07240c580820312064c0410191179e2e385e68bd7171c2f546078b92181a302c5c90c09180e2e486028c0317243004235808a08d211ec045047908e602282388477011411d444b808e112a1d2c71d07490e9e38e83a687531c741d443ab8e3a0eaa7fdc7111ff517a62e385e88bdb171c2f6473b8e321cea39bc7190e6d1cd638c8734a247014c891508380ae420a81cc04720711d763ae8016a26b038c053913381521972898cf7f1ef21bb47ac512f8d92049c893512d8caa1b22894cfb30b723eda893c655224d257e0b1803f12bd449e32980af20d52c5658a8366a24b3e342118f6a9faf00c401484a2904719b42fb47478e2619cc27387471fae208a891c10709de4462890c43108c1446605480e4a2130a8c1fe830ea1a7014c02b830c90b7172412b885aa1a31b6c3148704a167198c11482bca0ff0cd41ff909aa0bb19f42e4862521a5415633886e90e8d400e2e6865504720b627f8c4910a22139a7dfc6dd22113e8e195889e9c830dfc72045e58db6400c2f24f9d88463cfe78581a51bd13cf674d81a31e293bf636e910a9d5b19d43368b449c0f381c0da8eac9d83068c0da8dca9d7305bc0b687089d571b743644e818cfa12642854e4186fa0232709ce13037206f46da4e139d7206d47094e0b8c620df43834e058042008c0cc4c4b989607d41008aa498972ba41058a1e931b19f429286a292a71b742bd8704913f19f429486a282970dfc0a58368913b19f431785270d3922463fb88011d011fbe7ed88548fdb0a4c3f3c3f70cea1db63888fa28e4b1db43f6433f8b7e21543f085d90692182c1b8870685e31b4c32f82ab8e221c92037c5c910b5009619f8047182625b46b8806f222e0aac3f787110cbe1b4c392888f113e22746b8802500de445c15587ef067e25741ee83ed05e23e92012c06f067e00943f347ef879a0edc49547e78cfe421c4bd42f187ce424c4b885c905e10cfe03791171ae20f2419f82ab07ba34fa255c3f321290cfe6b8806f222e009415583dd0792445c33f80471826421c19f84ab13de26241f68fa489570f2402284ab1e763e9411483ed12551f6e3f387d590ea1f5219fc3c90daa445c0238c1307ce0bc419f83c90daa011432f84ab212a3cec1148938895701144c6893e867f27bc720893685e319fc312860305ea21b2155c06f0546445c012911880df35c40238c13004a01bc15587db1d810aae6b886d500de0aac2e48047182600941e482f112a2254c32f912d12b24414206890b04022532178cd71079201bc15585c9008e304c022802505e2441419f89fb132e0fa46558d4313de174c255433f87e23542178c2ab0caa0114020806f1ae20f2417883dd05b20c5436a8711008e304c02183e718ba32ec1a284250ffa224c44887ef0e4a236432f898885e3192c32a86bf00f2010c0208045008e01f416e82f1065a1a7c381854e80df0aac32a85c91ae20094037804718260104022833f12da250c4b8897b0cbe1b4c1f89095075e0f3416e892885e3010c0228c47194e0d1467e406f9ae20f2436a82ab0b92011c6098025067e0bc403783f112a2254c32f8eaa80df011465d804318ba0d1468783c91a7e1b542e48079003201bc6a883ff072e0d6c0718c9d18fe30d40e8891d1c16247a178c06f00fa420c36389591206448c7028c4a855735c40238c13004a0aac76082f10fb74484388896d1286257432f86d30cea0edc7df44eb8cfa1a7a178cec10e22011c60980790082011403e833512da250c32f86d307e219d477e89710c4a19e4301886d0c021a7411f8315065a0a7481982dd09d60ebc4b18725112e224443a88930fb61ff41788425019a0dc448683ff20c53bf6760894307e2011c609896d0da6197c84a83cf11853b064bd9105081a243410089689c17197c84a47278e221c9a46cc2931fe1216e31290f6858b0b1432e42ab9ae21c440238c13004a0aac4a883c910b627bc1f88e0b11b22622720c667212a278a705c675008e304c149833107121fcc3fb887510021f6c454909313c6189487b886d1bab08fc18a82ec91b3010c02088e71c160ffc0fa891c90b7441420682e9923a08044e642ab9ae21b5403c807d004a197c174832d10da216c1ee88d90cbe16fc02282ab07a626361148f3a8557007400c82ab0e2224fc4958927127219ec1db829306620fa4338865d0712123c82e485b80f201f4196865f0daa0cfc42d88d991b20f4c11480451e6a0c5c20d909512a5236636a892712720f241f8909490db1894431c6790d3d216e03c807d065a01144ac893f062e08a479a433f88024412174cd71004a1bac19f82e910da4484156865f0b7e1b543888043008200dc0228047079244b479f8e871bb61c940af80f7036a225c44888751126216c3fe85d90c1611c487e8315084a0dcc30f886310ca21fc424877f0eee02d4002806c90db00946b8833f05d223648828959132e0f241f4886c91b30f9c0128d71067e) (q (ReplayFast.packedGroup 6 0x17bc31950c1808e4302627c03b007e313a922c8470de1490e36786e50de2222444089791fb6175c31a90648fa31f4421252418d660e2291fc119027948f60b88380a477025c0684f6f88e611b47b7451f8102408228cc51900ce147a91cc67505261db291bc4731af148d60408380a4671efc3b8523184162ab2917cbdb0c1a2f42916c6e9212621742fa522b8b4a1d6a177c29305dd48a642388a2a44f084c115522585a208da911cc5b068e32e2910c3b1078a0f1c513521f879a0edc1e48afaa43b011c02084d6a437199c3945219853a485c8f650018e3a400290bc6c1075547e619a91f8a42b418439352138d06095430452118e1e1e72907c09f033148360528198a417040c06452098cea4192903c7e506951f463e887fca40b0cd41b4520384d242fa900c6cd0e4d477e19a840123be47828ffc33508020e9a8fec7810f2947ee19883b1071547e61fe91f785460eb28f8d0bf23e147d66cc856aa3e71b943a151f1906a15aa8f7d12d074947b61ec8736a3d7095c1b7519b830a466a8f4c6b10c7e16028f3c8a7113247963a287430c6a478e3538722a3370edc1f5919aa3c310043a751df8ca20eb28eec6e5236d474e421884121ae229c8e951db8d06476622f8600a3af08a436b85d8a3ab0fec3a151d387f21d143a186410d660e428e8c3fb2399473e1de8874a39b19d43a248858d1222128e5c33704b1472614c82daa38f0a6418751c5853219728e1c185071d47061148348a37f1a24202875089d3125433b84e8a37b0e6c36451bba01e16128dcd0970cb946de39191b5a0c21d0a8bdc68322f5190e3218580a35f1b5433391aea367199c39151b19fce41b28d7c3d30e5546b64288742a07719dc81d51ab830a0e4432390cea3530f548d3c6d50e4d3bc60e281c91de146963b98788a34743842c251a18d9a44e28cfc65b05b5467624a80cd0cee139a8cdd01d07154666042844aa32f415c2c25195888215228c9c17b071546461cb819aa31f1c3c3b7518d87660a341c6518b8d1619728c4c8470fe1461e14e83a4a30b0fcc3a151839082229c3a151818cbe1b4c391517f814e03aa8bec0a1204145ee22f8506a2f31a043a651778cce0f34155517592f2175a8b9c5630ddd45c683082aaa2df041c187516d86ea0334729516b91321c8a8b4c439101a01b28b3c6df0e69459623e847f0e0918ae36785d68bcb18ac2f25163814a038a8b0c6d92146122c384515f8ece220a8aec6cf0c1a1bc28adc7710f9209128acc2630ee5455e018915582e204e28a9c2a3074945268a48584a2a30fe43fb883aa29f0294075514da09204e28a5c7cd0871452682b872aa28f09bc1308822a28b05048a1c79b0ec545063719006a27f1b7c803513d814a039289dc58d217544e62cc91378cca1c8a89ac6e322231124803510fa0ae1c9a87fd0570e4543b608380e8a1cf1a1c3a650e58b4a1cd285dc4930b01428e36c8706a11b12542c0508b89261612843c65f0e5541561498390a07f0414074503b8512212219fc6d7067d34463898d10a06f00e4887501b8e2e439a80bc7112119400e02991349fd3171c8014fdf8926406a760c057206d2366022903e91271c447f4488d8e263f7a2f2c5c70bc9222e07f90fe8987130c81d48238b82208a443c71320a9221638d908690ff06e4760487d8e3a444243dc1b7223d21d638b88d8827f013409f45f58b8217d2439c71b202d21c602b90a290df1c5c87648678e224392432c71b21150e3638b838c8baf16fc2eb412d807604b2116c03d045908be01e822e845700f4115443b807e10ea21cc03f087110f601f843c817300e405c40b5807202d205bc039016d02ee01c80ba828301340a04145809a05120a1c04d028504f6026813c826300ec09840cf8096033a069c04b01a5034602580d081ab012c06a4247809e091a124c04f049109160278244849b013c1264135807604d221fc03f087d08c601e82308497013c1254133807604ca097c03b025d114e028845288ab014422a445180a2114222cc05108b1115e02884568e871c4c3a145f78b8217da3e8c8930fa1215e4498856802f21cc00b480990e620223e3c8730f8d1ef643987bc8f0321cc3c0478b90e61e2a415c8731055205643988148ec321fc3b0480790fe201a3e2c87f0f891e7e43f879e8f2721fc3c9481390fe204a424c875217509c643a8270908f221c44247e5910e1f923fcc7f9108d20363fc880c906f1fe4433482d8ff220da40bc7f9105920163fc88169003212443247df90921f7a3e4c8490f911efe42487be8ebf22343af47cd911a20123d4c88d0f511d76445875c8f83222c3e046bb90fa1aea3bcc87b0d75192643886488eef21bc32442718f9a09c2036c77900d91dc63bb806c8edf1dc403647638ede01b200bc763002d1d963b280168ec31d8400b475f8ebe005a3fbc7f7100222a4832483b87f206141c586b90e260e3432386b30c824194450889310761622852c71321490e2638b838887231c5c1c8438b8e2e0e2a1c7c717071d1c8e38887228e571c4439547298e221ca22c2c7150b09162638a85888b031c542c045838e2a160a2c3c7150b0d17662df85d88bb716fc2ed45dd8b7e1772890c059224144660299118a20b1c6c88250c980a6432287bc5c921ed3a062928e80a1d70a6487550b98e3642e22fdc2750bf5) (ReplayFast.packedGroup 6 0x14948bd4e0994760cfc98b8a4c94473824440481f847a206633d909c888f1d5485c433f847a0cfc52587590db24c7422384bd8ae61c12223ca3b144618a49798a4704523d0219fc6e1067e0f6451186eb25f2292440c8a470b8e400219fc6e1147608f439b844714460f1469a9000847b28ec888930f149e1c7425e8a4b25d2291c40f8a230452198c96a8a4d0db21cdc1d792fd1492432c7ed833f065e382c364823d19754bf6037886d263609d497e52d58cc608a496d8ffb07a6225c44a888f12f21f947ed85d92196182c524867920ba180452085530ce61c3498983710d660d2240fc4bd149644449878a4f25b64c74526865f263229242e4867920ba189498d86012066290428792d5089a123c33983af09c6207c1555319a22212f4525931d149a4c3c52790cb11421d9c98c531d8db247b298dc6790c4a1a7296ac6dd053a44449878a4f25b647b4526865f0ae61c1430586250d32292416b90cb04424b52974c5c70db6400225eca45097a293497488a10ece4c5e9689316a6330f241785317a5b60f2439352e9a61e4c5c52744bd948a12f497453178dca47cc39f83f30ce6282c2d58a40a603153c269854ca22328ec9878a4f25b644443ac86dd149a29141e48a430b1e4854980511194764c3c5278a4b0dca0dd43ad86e1097a282c1f987432002228c2e485c7108e29248ae8a46897b16ac5218a41148a1b841ba930f149e1b9496d838309be19cc98085b1114a228c45081c310421f9442390750de212f43058563262e28fc97283af22214c5e24a858d1fe244ec2c280970a66083c0c580cf0f161eb2888c6e125b64b942d2911107b215345238a23025208a41a8530f8b5a4c3c50553158dc21cda989d1710e7d4c463708734a61f0804522530d8eaa4782985c67b23c14c263919307a0ae4232982d15f0ddd4c0e22f855aa603432c97c8a48a5ff124427152f98b92400297bc23f10454b962d28fd8a5b31b7480050318b9240c296bc4350bad3ff63718ffca3b309641b34819a5b6292c373860d0a2a28ea28bc7550e6d1456331837504524b5a25ed2db0de5111e7ec8755149e1b9497287430e5a111c96d88a3108e4be43784447949e4b943728a4525b6182c97f84470c6a19848328a47114622842e385e70fca41d41108a3b06ea290c89d86b906920ec48008a3c888f182c97286e5055a291425e850f0a2e144428a8a410cfa1a84194832b0e86229445090751036182c2c58713117a22ec45c88bf1486124c96c85850d6a4764524860d0c2a19b45238849200e026c21a8447097e023405a815516e512f637288190c7e12f43a152e587da28f414e92f6897b182c2c58a45117a22e445288a1114e206c83a8769097612f421a8471200e291c30c8a430b0a16ec04993009033182c2c586e50e26291445e88b910324b9421a8471200e291c2df861914861cfc24988a5114e212425e8769012a16ec980c567041e336a972d2e510331b947048818a5ff169451f52fd821a0cb297dd0650c820e2288ec37522394be61ba8a3aa5ef0f9c7fc477990921de2914d22920c94bd61ba833110ee220c37852f384fe08f2978d1550e114bbe242844aa5db163c846884111321ca2975d105081a4ba61008a0aa5c31d5439a4d959b2a109296dd2db25c2291c36b8a3aa5c34b8452686cb25d21cd4609853521a14ba6970875914994b9e2c68a42a5cb162c25d849314854b8e1468388a5c31b5451d52dba5b6292a96fc44918254b763059134a5b3162c96c52db8da228ea96cc5810b4a124c51f5245a48a228a96bc5d90de2215e42b8882a2eb45d444452d58fde1762969c6d5077a0aaa968c58f14854b3e2248550a59b18c4012808c836306c40e89266a5970bac12252c9868a08aa091c1230d914b1e04e81032042030c3fe80e309321a2c8e252c58d0a0c2a961c64f09ad4b06265865c906703fc419851aa57f0cec15383aaa57b1194214812f253610e295dc7bf10154ae618291c4848f17cc12352b781fe1ecc41482110a36070c26f87fc8f0303dc01c815f026a1e543c090bf000a02da95ac79b0f8204f412281c305c2038a959c03901f61d8a958c0f700720134089876f0e1e4aaa957c65b09b14ab60da80baa55706d409752a9822a068c09752a78e06122c2f68632a54b20143d252a3885210e23efc7710fbe0c72950c13d0022091294fc64f09b14a76266854ca53720343cc4785812e1e1294cc46b0ee54a5e34282570c054a56262865ca527099c01e804d02b642fa948c163251f044c0a047eb8426018c03287c90fd61efc124837b0c1a08ba946c53b0d914a2e27a80e6a513049404f839b033d4a1e3cf8140a50b04943645283822604ba940c12f242204fa93fc21d047149f613f802f209249ee2f08238a4f304b493bc00b016949d61ab86c8a4e70d8c3645271813e030a937c0ab033149b63108460a4d71efc3cb52698f360502933c09101a202dc932ccbd0f0d498e096921102794986040852ea4bf0ce401a40d38122034a92ec119031a04f43cf87aa8ffb027408180e48e831ff43fd8ff31fb61d0292dc6c706d5496638b925710921fcc4528740a4af1abc35b9255a0ca494e7fa8388a4a3042c061524f84f608e2926c27d046d46b62c791aca497164c2cb8a78a493072c0ac923b02321e243cf813ca48f084c11782490b9e)))) (q (q (ReplayFast.packedGroup 6 0x17442f8860f0ce24ce41f488750fe6414c177933d0856239c5b7533d9a9e303c62d835b041e08341008c7d022604f4048879d267732f405a5339919623245bd442b87d210aa307c8ed11e202322f8c8c3118e02322e8c8bb117e0232215c6d7066218443078717052619c443a87f30fe2414c3f282ed05de0d2c1a4804f048617c401d815f0ba2083c43c88490ede045c21580990ebd4cb6994873101ae171c9968aa90b8e172499993350c66122c24493379b0a16e46bd533586520a1422753338c96171c2e5869d0d3e365c1678cbb0ba63584998c4cd265f1204225532d8416035a995c329050a1a7a994c0d707b20ebc35f87350eb21d5410585bd0b8e172455b8a5f14e22aa4557871307da0cc436b86e92126228c45088791fe621d48fd8a4b153206142bf8a1d0812352a4c5c6c713154bce02192f2a64f32e462d83451a194c96036880d087d390e4508ff3071512fe6c581a9037217d464d8c5b00e6409a06bce43097e1d6406b5323a646302c0da8c56a64706e40de8beca63306e498c53219a1a108c679531998864bde0d481b9084645828b2cca30ba634028b0cc41204e32128a3cd09084633ba86ed0dd181606d40d28c572222325a86ec1bd035206e45f8911117d92dfe2e385c9170e2d8c54f8bcb212622847f991fb03062ef22facd8b03524c620a5c8350add035e06b814b0be92dee0ba808d05022dfa4a9ce410e1117d61f68d50829719542e385cd0bea254c0a5823906460b624a9cb7b1b261cf41ec89528beb2dec6c9873d07b217d44a9c5ab082117d616989530c96195486985f51df92e0e0a8836a96f7364c39e85b108122dea0a5c65502960c7c5bfc27d05b12dee2e489530b9611846c9873d07b210440f289eb8ae6157a4c2c10b0a5d260636385c90b9a021c0ba825906d5254e4a9916106b62604381855e93071afc24489ea93031afc8b2477d80aa01642b045f58b8e17341ac837d04720c8c325865505b20c3402081031c8109c613e823884831b5c2e98348829717d485140d787b2260c4c3824101ae052c851916104e217d6141844f9a1e108c67b42718d7e1c2432582711fd21a8c085877c84e317242e686bf10e20cac0468eb924b5052e4c389830c961afc0a587050d3a437434f414b8e060d6c2ae40d787b24c84565898713061b1c6a883f1164a052c138864b0caa43ac19180d706161a8c34f8489205909c63638369029a41ac06d90ea84830f649908acb048235442fa88a510be17245c4864b0caa1b1c1f88b2504e20df4227836f03c60c4a2fac5c921962e22227c5c917121ba432585cd047e0964411860b06330c8c34f42718dd21b1c851860b25ee0d9a120c3d926422b2c2e48b890cda1ba44c28981169e171c5c38a6b075e1b1c2e683e703ca077c83288a510be080c1038409164a0c6412087630f3609c41b88423162a33dc13a825884e3228c3f285c7170e2d3c36b8a6b170604f45bd424190be1ba43088241044e451c13843198dd2183c2fa844f0b562dfa138c31904e12dee2e38b87169e1b5c53586bf0e6a162c62f81a316f630e25c1c12b06660d2a5bdc8a120ea228c3f28b4f02520d2c87286b9170642ec5bd532183ea29aa25fce4307b2192c25f8a6b171e1d4c3a7840d1cb707d45654bc582fa2e0a25fce430c961afc25f8a59154e1d4c3a7873507ce162c5498bc523f61fd442085850926439453c4bc5830a103450b44bf9c8612fc0c1817b1cb61d4c5e24e5b8c962f143a7840d15bd12fe721864b1cb612fc3a9874f0e9a077c64e44bf9c861afc25f87590e694c7e35f854ca633326c6c581b9037a316c60792f3823a42f604f906a897f1cc464e873116d60cc472183af097e47ec20d841919ee343c169902b16a330440da8c5c897f162c2e38bd116d61b5c35f87f10fca12fc1a583710e1214e462e44bf8fe6206c2e38bd10d7e04a40da90e5178a2eb43308493097e10d45a84e5b9cb639760fa8aea9cb7390c1ec875303363272722c84321ae0e2a721c3d9075e192c35f8b6715462e2c7218e5b0e6a162c7228bdb10ca39743fa88411ca642f48fac1f515cd42f62d78bc11cc72ed472fc4950b0939761f391fb10ea05ec59d840f15cd39162e48e4517a5396e2e48bd30eaa2f6c722c6e907da19b472290649ca7060c5e04e4387b22e2c5518b670b922f4c721844717b6424c722c8a117823fcc0c191fa9c870f9c1f483ed16762f6c34487509c431b7c39d4c378d0e16bc3a849e788fe42f24bac3810dd647d40a04363809a0d8c71847758eea15a21b1c04f1c8a30d461b927300a239740278e4506c617f47318c37186a1b04371835d209a394c72189751cbe4a3429f8e5b25e638821b1c04f1c8a014472e8c37186a0d8c1ae8e530aae1b2477e8e5f0dc641344f38e4312ea398a4f3c27913cd4c5e803904c93cf11fc31949758dc61b744f386ed1cb625d42a383451c414c0e08d8138a17b09e485e49e78dda174c4f352f9901220d2979c3450ba625ba872c6e121c94ba60849020a5ab0cec15383a4a5a317b413f9006a22305cc8134f418212043426b4e098df21b2240fc6930cb90cfe3109006847b291440f8a4f067e293411e8e09112a223c42388391fb6432c5248f41147e166488892db20ba476c9818a4b0c16158c37286ee9e834b447a0911194821ffc5214f418932) (ReplayFast.packedGroup 6 0x366642487f3071d2e0e041923496ff0224045838096cb06e463c4b639b1206a464c4b5782b2057c63b89cf18a92cde09e8d990ad12746813807325e525ae0d2896a939f05ac981496b81ee024c0e28243816a06460c882108447171c2e481b1850a18cc044838081af06c406b86eb07b20ebc32a8b5713a225ac12189cb05b2088c1408731070202240ba8b7e9397171c2e682708487035c0d8896b245e081c10189d10b922e0c3989343089e14e4167824316ca0dd45fc81b51885090e2e385c90b9a0ab430686130c2a2d8c4e789cb0ede0ca419183750f76096459b8ca3045a090c660522f8b8e17245c3caa10c1a2a7a5c1d0dd13ae06f460486ed17f1275e68486ed1afd25ae4e88b570362035c4eb8b831a1a0dd46cb896b12d2296439885f497071bac140923d070202240ba931f0e622dfe215935893af19542e385cd05b209c499049d196ae06c406b83d900820b5416989d113ae365c39884bf0eaa49124ebc3af0c96088c4e9c7310d3d088e37585c70d7e1cd4111860d170e1d5491783ed16fd088e1b885c70b922e244e989d717962d9455086cf0c2e186410182070ee21d543e48bd707da2e0c65a8d4b04460d641248cd297070cc40dc81a9069647ec3f0d0110fc1274632585c9089e4c84398914713a218345b28aa106ea4bdc350916501124d5a4e8c5c716c62a7c4e88375037206a462192f3190d2d5e0d880d70dd6192c32985c70b922e0c98c863301121224242838126661cc435182d309ae4d249a08b56a69335ec6b084b318214d1e6828d0109662fe2999c6bf0a914c665c186bf26661cd43aa9318a6670a0c04580d70dd6192c39893530d454c661418285010e035c30581b107b2491497bd14726324bdc0d49027190d49162e385c915422a7c52c8aa714d61b9c36783ed06ea49148494b83a67a035c37585c90b8e194c32a86bf091618cc03a807d0106021c142827905060b6499987350d2a2e0c29e813909aa4cd601480c297071afc2a88b8320714c6698c9146a66717242e380d70dd6122c319873126691d066438c81068a30ea0d8c0d70dd6171c2e4874126aa121c0d88695266a18ca8b0ca5d0c1a296a0d8d35526661d040d884872072133c02386bf0e6a195434d8fe905b209f48b085551a16108c67851619fd2195416c827d0b8e2926826925a83631afc99987350e824d542438b6f01ae0f641d78653055a1544094804302e604e481380230052044408d808d04b61a6c3aa93490aa606c425284db0a4a0b542d881c322c229243ee879f100e05146308c7318e231f42e98465087d292607e869b0eaa0c74211841b05c22924686902d268d45866798ce71942319423885d302b204f421f900b90121e820d8c48716de192c32a85c70a5e030c26f84f70b56437416c8b7b26b64134186900b19ce31945fb9161183e03dc25c81b0a01703f49af900b0846319a9afc4231841402e0e59249141e28848058a0aa69317242e5856108c213d426f8525018630346788c7b1862326407c9248a68f1b1c1b783e70b92172c3aa852508c215849ae85b10812079c5248d5f18fa335c6798d6d186600fc0ac80fd08ca129a524c5c70b92082c9a48ab314de292452e86750dca4d1a999d35501ae1bac32587310a721a7c167832920b2192c2e3869f05a6343c62e8cbb266630441a281b514b54d76028804d18e54d6e6778c9718f230bc07e9248a6ab1d0406b93550116122424093598dd61afc2a4854f0e6248f49a2535581ae1bac3a093530b8e173435f935504724d6434d842b268a48f42a753598c96195435f869f05b21cc42a49357899e40e29aac0d70dd61d049a9864b0d7e021c194869f0e62153409c811b26954d4e5b786550b8e172435f8695267a18cc141842b21ca021c16c854f26a3030c9a7c02902714d360b6934b8b92172c2af855d09e211829a2cd97268736143768d0ea6830dd4687474181ae1bac9a087410c96171c2e4869d0d460ca424586328e834d0406b86eb07b20ebc32585c70b921cc49a193450eaa1a84191831505a643749a48ab314ba29bc52483ed0cea0dd4149874108494d2630686e714b62ab45368a470cda0fb49a3d0651fea21d29a2cd8b0b6e35e29a1c5c70b921a5c2458633050a09e49a18d770aaa496a9a1c5b7228d4d0699b8731267f4cfc2dc85b71afd4cfe6ba85b51ae52e0e05f906b0d8e2e0a99ec5c70b9a09fc11c533983ce4cb627b87fca6530cac351442ba1ca40e206bd32d26521cc406b83d908552dbe03c8083021604347f4498189164cda307c8010ee110ae105842a8b7b042c35144a785ca1f7a215c3af085618bc3188b6f26720c54169832b06461a642de85cd0b92096435f933d267e129c47688f11302183a99fc6bf1186231c4c085f0a67b1afc45d88bf0ba226067208eb913021c22253c3310c160a4c1f486710712129c80887fb267a496c1b88424a67b194c35f80551d72430404684d7119916f62e685c904b21afc46588c90b7a023299cc5c70b9a18c411c862f0c96195435182d90082134408580c300424ce25b7c6310c5e192c2e388e711d62dbc3518fe902164ce6720844e96df171c47585c911ce173435f832b0646023412c85bd9d720dfc92d442b875e192c32a85bd0b8e172435f82ad0e0e1c1434e869f06e24cac0ba8539090e0c54169832b0646)) (q (ReplayFast.packedGroup 6 0x13dc072898503ba12942688f05257a3d92a06cf610d2a3daaa05c02f2521402e017900b1eba4a462f18238a01708e42e784292522402c21e53fb805e4fec7aa826f1ed2099c796825b19c2338c93d9050a813178c3195407a5f215a2a01c1b527b637829fdcce319c2500c796825d1e8a0ce41348f6927f61b2437d86e313cd4feea018f2d04d23da419c8ce119c63abca018f2d04d23da49fd940582ea4f3a9fdd3fb0abd500e19c825b005e338467186c90dc608e2a00c50301c94ffe8038238a7fb134c06153fb84b6338467193fd1eaa0d747a2826304ba3da49fd8f2ca7fb3384671826104ce09bc7a28f2d1ed2178409153fb805e49ec09153f98396071c76c81211e094fde267852ea7eb03ec25980b6a7e7024c05b46878b521a1a9f8c46708a14e960ac93a4a7df0a1404653ed8a6a3d729f5c5d315c54fa60ab9280a7cf024407780d0a7cb18a434f53e382ea40b29f0c3610d914ce607b80f11bc24ce472353df8eae44129eec1dd258d4f6e6708ce30386072c9638e46a7b3044c9cc53d7813a040c06153d586a61b229e9c7fd08064c7a9e8c53f24e9248e492892301194f3e1428380a79b027c812529980a24a629e5c01b004602329e4c0190042023293cccbd24f14f1e25c80b6a78b01340ab8b92a78710bc22553c182721b7482453bf80a210a48b453bd850a18ca954c15f2551028605080a30cb94eee2f1844a91b30bac067427384e623629dcc4e101a12e4e01d8b92a76f00ec0b1847317254ed621485f308a54ece0ed91628e731b8439c44f982064082277c4ef09f21972343c6870ea14ec61d883e910e946fe36682aaa1cf16a48df42fd8b52439a179c2f305fa197295ec115035e4af2161c115068a04b215dc2bb0c720b0a9d7c47f0bfa44825ccc211173215a22f0c5e120994eb6027846b0be61dc49d5c7c904914ea601e815d009a11dc90153a782b204649d2c1c5172a04f29d1c163025e1e442b4511989fe44629d0c25d042608ba9cfc5730dba153a9ced211025d000e40a90bf000611429cdc0a705e6039a9ccc1b920970844825812ea72f1be41c05015821a40529cac2f704b200ac0735393807e11bc85f5391812e033a43dc87b1b4a069c6d5538f9442283c1fb8a0a9a17342c0dd81a717e14e3667f84191a294e2e16b82dd0212030a9bec6550b8e17349b580c3010604249be53898836105467052ad81ee4ab29c0cc070b72302267fc41f082a33fa9bfc0a520d54dee0789248a6f332542dc8c92a17b4d5c85e5039a072328c67e8347188506c60788c2a81af1afc06b87370eb206c29bbc6bf086a153a05dc4b301f602ea5aec5f316b94dd61a1816102594dc60ab813ea44f4dc46af846d1af1444e9ba9113197145861a392269793059c0af8c54972742fc118c795025d06c606b81b104622db69bc841f26f525be081809d01c508c69bf86c70caa035c4b783ab0b96171c35f873b04624db49bb81b105a245849b7938116da14e469c8c8b194e346469485d30dda2e4c0c18bc8a2c31b1c06b81b10d7e4dfc168865512de0eac2e585c70e7608c49b6937722c20ca49c451618b8e33f4686916522c20ec4536537f81ae4dae32a82dd249e0b6a685cc8b034a2ff24b7c0d70caa25bc68582dd04f60b6a685c0d712de020c35f936b0e7525be2e380d70caa17349bf8d0b021225ba685c0d70d7e1cec9b580d727190d06022804105b908c69bb81b10d7e035c39d86550b8e173403b807f010a022c2318d0b26fe08c44b782d125e64e2c1a0841f1a1a328c1a39160a71734e467e903922c108c69bf82ad271634e467e826f02ca4e34168809f24e24bcc653906b09a613449ac9039024234646918c6b0ba603fc0268230a71b19542e385cd12dd4e2e9bf86550b8e17340db834112df08e416e43418b8e0ab4168927125e630f426984d126b2316c6218c53189a099c1a085d302ca03fc4b78230a6ff19549bf4b6da7024dbc2e381bb034e2fc464d82d10a86320464785390682174c64a86ed16d94e0667e81a7190d342e363865501ae0eac04581b10d7e1cdc2e485cd27024e2467e87550646096420a8cff1a162c5420853898d8e195406b83ab03621afc39b85c90b9a1d5419182590832107c68a8411162a34d29c3c41f1a714e1607b9383812602d29c0c65501ae022c9bfc5c70b9a4df611c82d6a6f7108c670537999fa108466e53778d7e035c39b86550d2e4cf416b524f8b8e1734927536d8b4a112a81cd039188e0d0461e503986860d1465341b18b8e17240d89038a6d3348c2dc8d28a6cf13440615039a6d21afc06b87370e76192c9b686a1050240e41c0817126cd45862e385c922c2297a81cc4d316fe40e29bac26904c6327a118d23304614dce01f803d19594dc623a84711aad2ca61098b28a6db19549b6536fa6de06dc0d38c3aa6df311c0d18c8aa6db1a6c4e582d6a6d71694938536981ae19544e582dca6cf05d42a75365a6be1dba9b1c0f701fe301a9b0d22f154549e63879278a6bf1c3c09a535b94fa183453d5359807600fc6265319a6322ff40da8c46a63306dc98c5357804201c406153559af216e46c153538d7e153a9a4c04f2683012c60e531f813a039a98cc1bb17d94c0e9818cf304be335a981c26d04c632fa97bcd770b723602922cc550b72314a91ac1a31925090e07b80930485) (q (ReplayFast.packedGroup 6 0x1e7465e801501164fec018939d1eba00fc85f846508e23d7c7b484f50c4e11829cec0150106022c7b384f70a5e129426793f31bc14cd60268159022207140a287a1257a4fec07f93a50b7216dc7b18f6527da4cb601f846d217d4af600a808327f600a40d181a503523a346f08f65023e4cb40618f5d09a200fc7b080ff2579492608881c5028a1e840ac804d002a020c9fd802901e249240d181a503523a346f08f65023e4cb40618f5d09a200fc7b092bd827e42fa924c0f12492137c08881c5028a1e843c5879d0f9a32f40ac804d002a020c04593fb274a3d9c95e8f5f0aa63d8c2dc93930b6a3d847ae8f65099a14ba95ec0970106022c1828f610a5e129405b8de1099e3d7476cc42908ca10e200ad3fb0222005408e811b1e0a3b6402681c502b24af47b093351c8e03c404b93b71ec64e740858de1007206949dc8f5f028a49749d2879d0f4232f485f80b708ca16347ae85431ec94ee6a0a93b7a66a391c078801502363b640ac811d1e0a071402693fb02224ee47b28543276d4ee60788111035216d49d253b7a76e3d7299ad2bd1ec200546708ce3020e4cd47ae939d1ec64ee46f093f90f3a1f34a008f5f08524f5c23784a5087150060838029006211ec27a93d708c24c7c2628685238a40829fcc01502363b640ac811d1e0a0714088813ca773005495e8f61273a3d8c99a8f5d02363b640ac811d1e0a071402693fb022203dc9dbd39328414e76011801b02e64d9e243808ca66b4af47b08015090204dc9e54191832202da996c1a927fa3d9295ed2bd007e3d7400a811d1e0a150c7b281a90b6e237295ec015023e04fc07f811b1db2056408e8f05038a0134a11528d88fa0232182c0972771050601c80ff02b20714026941c827f3384671846d08e63d749468f62802b4af418280151ed205047b1813f1d1a048478281a308ee4fec0889418a57b505c18280f71bc23d9c95180f11c8d4a8e0f1932c860b04fc74681111db20c140979269a4d21e3a3c8c12f0f2215aa182ced9009a00547b481411ec611dc09f8e8d00764fec01481a3036a06e49288f051bc23d947b0941f049716e43ba4147a17e1ed410841418282503c7af4141827e00547b48e8d27f60444014805108d6051c7b0848724a2092c76c816f02824f2a125c0291d1a051c7b09251090e04fc00a8f6927f60444011801b005e338467185df254603b407b80f1011a378409e8e4702ea1e8c3ce8f550f921c3c09683451e5a08d416584ef263e0b8495e830504954af624392950a5d4a8e0a38f610bbe3a3400a8f6908d6014409f94248bbf070c2ef5251836a06e46f08f650def042c9b345df80524fe47b38e4709ee041c072424b9e8a17cc125414983460714108414780a24fec00a8f6908d604fc74680ff0222051c76c92bd1725051e02893fb002a3da4235813f1d1a00ec07f87630f364fec088813d28064f120a0c0ed172504fe0af8e8c802b3a340af8141280249440a38f2d1d1a00ec9fd81110046006c00a8f630916052404680ed0206042c7238f6127f24e7409f8ed90242155c7828f5f012e119c8d293b8829305bc0ba8ed91eaa0d14088812d0f1e1e6ca094015829205049288e8d27f60444097878f0f2a1f0440486f7094a177c7ae846f254610fc21c8f5f0b9e005423f89e70c663d142f782488def3a34928940102824cd49fd811101da042c9db8f608bbf0444a0093fb099e3d8407f93b6829305247b187030dfa44920a4c6f71eba12140a0940124a23a349fd8111006205249db8f61099e18a422541498292158c2ef81408def3a349288111025e05242b18795028250049fd93930bbf03b401493010185052637b8f6a82833a3492894011bc2509ca068f6302c605049fd811108c61224a088b928283378492881111d1a509ca068f6302c604bc3c7879b0bbe4f2c0a481411db1177e0888163025e1e54a0093fb006203b49db93931ec23d742ef94298a5a112aa06c53b1eba503476c815727f6503c7af846525615036245940127f60444011801b02de0234076815f17261194a06542799c2338c8285401809a4f6e0a88ed8a4a33a3401492bd1db2068c0da81b91e0a37847b2812527b650047b1941f284e11cc2378f611eba1334928542782ae0134a12c03b28474fec088941ca8431e8409e541f81da03fc93884d11ec1507685f941b8f420512a0bc0ff1ec150066708ce30a6e1b2295ec1212017068c7824147a0163b64011801b28364af47b08489028e023295ed41b257a402c76c81211e0a3a3407f9401282e3d8aa00c0ff0346057c9fd8111005216e45c9904b00a2012c0e18f5f1c8e50047b3541b9d1a402c76c81211e0a068c0af92bd27f604440769419972601447af85591ecd505e746900b1db2048478281a302be4af49fd811117260144a06c5571ebd502e0258b92a57b402c76c92bd1ebe502c7ae846f0aae3d8a805d00b1ebe502c7ae940d08de50567b1940f8aa63d9aa06d40b1eba3a34a0794150b9e055c088940d087e49a4401540d805212940618de109665032a0ac157009a00ec9fd811101da1d8c5c9879b036a3784a09d3db0279504607d8f60a017402c95ec46528163d72805ce8d02ae013401d93fb20163d8c245940b1eba10a47b392bd00da2034a0785cf0879503e0178238a57b00a407680f701fe03c46f08f611c8e) (ReplayFast.packedGroup 6 0x53760f4874b03d5525ea009496a9b70c5c6ca54d9880a454aa6bc6810c01207606b91c48d13207425d440f8d12103aa6ac6df0bd9103e2d6840ea9a7011c02285ec881f103c3a854958cce45dc18b8289292a225aa68c151024d533e20492c4a99b188494b4bb18c1a2ec2a65c4231e19532619a83ff20d2065458c819320d5531e27c8508a98b028406354c3853a0f92a60c6450d6e0e221d4c3e5075152fe55f81f5147152f65b982caa9770a8c20183a8a9731b0438554b78cee2122a5ac05700b21822a59c65b05b11f1e12287c70f4152c60458258a95f05e48fc54ad998e08420c8c09301ee06940c854ab822a04b2a2fc40128bd139606584e48ecb1f243b254a983065292a53c40923d552961f482930719528e33185d6a943501c350549f8b8219bc424549d8cde21a2a4dc5870c8e0e3288ec3b12239005600a81a3036a3c146f09499813e067a187c359061d525e942819ea92b1f5415f4f1383463c4aa49c6810c0552463b992b6a91f196c16e548d808a010416f548b8d12102c3a8548989321362a43c1090189521675181b51bf9520e6f081b51d195206140832ca8ff10bc251547d85460ea2a3dc4c90cb947de20291f69e233c440d28df0a8f32ab40fa8aeea8ef06dc0dd8db6a8eb0284061544b853a512aa39c109019151be32784d49e133c240dc946e9fdf0ff47f75071805a41c2a38cde1034a3c12703ce07037206f46d6546f835239c2784ce8f03463c22a36c05908ba00d2a35c33520c641fca34c27704b1519e0859250a27b0c2c184868b22794b1612b92c4a38f0b6c9eb91c6a8cb015402981f0a8c70c2c8648312a8c30cec8a483aca10b421412c545f9ff219443a8545d8c6e161aa2dc5ed25a208d2a2cc2a308060eb27efc4991d0213e426c46498926192442490d7107e3f7aa2bc8410b09515604f80c69bab19e43508dd521ed514e12b929706ce182c1b886f08bb3197c36985d8a32f124c2c991972301366638b8d98a8a30f1418b82892165513e33f829906460c2c82682d6a873223c3209438a89b0a747fc501b830a1d143a186410c7e1ac480d544b866a0eaa8a4c02b005e06626e9c4930b2645221e8c0b307a2374a866c29d219951268b89064a88f4b4c80c91cea3270cc41dd9192a5c70cc41dc92e2a48f09749235433876a50ca966c62f259947be38e91ee9a231704688543f8e2650fa9edc46f27b5412e0af904aa7b305649ec479182c61e429dfc465277d4eb613193ac80070144001539982be4e623c0c1b50f01145636b8514a4db11ec936512d8e3a44b26cac3b11b294be623492f8a88b420c8284f678dca3d9a0a0c119028105260ac81488487069412152b182b24ac2953c285254d495e31d92568adf11dc2b7541182c25042a01c48128050b0e0b082c2860b03d418253b588e24ed2a21c15d0279458612e9160a72f05c49cb4b5782ce2d5a4b5c15912d542f602090bca72b04149ca538d86e24e32955c15f2555499e0779266848f098c12352c984ce4b22925c58f24954576373915ca81309fca04542b89ee50aaa10c47f28414a4613f9290a4f709fc93d4f5f893a3d7a9e9c10327a54eee24293baa70b06949c2521987b24862069c0ef01a5489613d922490471ba4411487184ea21c2432c67b10c928f611e8a3c89f3027427c539b820a4e6a1b1c04b06c54c7e081931e986f103461b504f88f2413a81ec0452079510634580e1062550fe2e0886b21254476368911c9b2b0fa46ca93b0a87b0c8c8e4543ba1ae226c3935439a0220e22a1bc1830b0950d620093dea61b19ec986531d8eb24c72a19c3ed03061fdc1c654318c6a18e492a50c59faa095c86250ef850243baa17c27b04694be60ae8429087a4be42b552bb8216032221fc4710ba6030c81084a5055a10fc95d9426a7d30ec49f448618f9a2182a04c485281150b62a386c8a857078c876542784c6174ca12c2130459508e36d85e6a2670414073939b226550862fe8460a83f041c27b941d83ba44f2a0cc68b0a1105a60b487728adf05a4376856ea82f00fc4038773001210e2a0ac10924a1504e0829162a4ef04bc1569276a8230d1409a540f82161344938540d838e4e42a03c65105ad500e023810b099e0234013844a99c7042c671501585064052a00c0ad015619729fdc0ad094502f605e8034a7f3043429753ed89ee041c297502f8cfa40ba9f4c33127621f841a553dba80e10e29dcc75721714ede1e4837505e2457c8ae53a585e64e7608290028977124425d431188f61182184c3110ca20c2299cc5ad15b54cd64548744a57b41ac36e842d0d920cec01a528187760e2a928c09f204149261418699218213527b3c6cd26253d7e05f8f5b853e02ba7aac6790d4106360c687a70f1d3d1608993e89c8f055c9414015802a4f6a671c4cf0189177e156823a860f0ce409342cb812203bc05b413f8596197200ac04d27f604440ac80151e0a049408e8e8d00760c1c7b080ff027e4512183c0151e0a04747468159022200a42ef9251250100560888179038a05143d187c92492391c99a8f611ebe3d9c07b8de10276005404193fb0052338467180e705c20c1c99c8f5b08323d5413b827d1e8a3cb47b4c21304890c1e01480e701ca07b41838301252a030a7b3c4f71ecd3d7e99a8f61009a056408881c5028a1e8495e92491c8e))))) (q (q (q (ReplayFast.packedGroup 6 0x416e12b9440a0ab416c59d8335261a2f6c1f98ae707ce054c83f90632b2e47ac11f824f176a2f4c1c086730dd205d439f855f114a113482a530da8be398c98683e4a8bf572482dc3e71cc62c3c17083ef07e20c5c5738bdb066a2d9c1e2905b074e517c0ec8aa306d20dbc5c1902b29e24944a41505b9cc60f941f8930d17b5398e5518e6317b20f6414e905b23e9398e7318fc395ce07d45514e6395462d9c1ea86d50e3e0a7438e83ff20d205e45e085970e4e223c41c8fdb1cc62f6c3ad87ff176a3f0cacb8b3a9f872f042cb8727111e20e438f921507e21ac4a2e8fc29cc730dc73150318b2e05f42c284950d0e2ed27e1cbd917822a8c2cb907b176a42547e18bd32062169aae6c09f0069460e8c18584ab97165c55155c99fde2ceaae3c58b0b0a124c2d28ba8a66b435c99a505590be17e23fbc6b90d620fdc3fb9054a8931ae435886ab076e0fb4a1cd431289250e415541f183da02940f855c58b5a101ca8e4b29809e2ca2ae1c67b0d39570635c8588ab7f11fc23053f98d3a4fe434f55bd8cb61352addcf730ba63cd2adcc10505ee53c282fc67921ee561c11f905eab6f0b0407c82bcaa271b2c3609512a36b1b941db83ed23692c8e3398675164546d68da82f0ab6b0fc43a255b387e24732ad8d0610e8956be1fb8744a4270f0c551517b88be551c8bd921302a2425a920c7450e86190492054a3852652da80fc5970786407a3f7c7ef294556b618b82baa48f1f243df9246a7cb054caa351e780a2013c2fc51ad88b6158282fc31520bd45ae339873e8bcb1b6c2f2461fa5d21a8a2f2c67b0bc9183e307861ea1ff19942c686b10d4e43fc89d50db8b1a419c8f3874321a32104358913a9097213442590751fb644ec35887428bcb18a49f290d10bca1a7486d870690a3214483691ad0e8a2104353863522d556ae1ba8424ab530fcc85253ef89124fbaad3c3750da21bc2ad2c40d2a39568e372873eab4316b4223559f82520d42acec67b29c12e262c7918094df29bc5c4559b9fb6546a961d29f0a6a4b0aaccc02b005e067aacbc0e10b5610240a981f083e703842d581f294df082c537559587e629d2594c25d16514a863cf87c52541564e04880ceab230b4ca0a558f809e42faac6c6d90e69562e241804700a60414877495f836a257a0a4c1cb01e205246639390a2eb45743069174ab130f647ec4f8f88363e3aac3c75b0d3d561624c95838a4a1352ac0c029010204e2abfc691014155f606b94008f5b005c3d6818aa3170a8c8c54b058bb22c148c0557b96e64e12abccb3700021dd2abbc3b5076628e2abac113172520ee1fc883aaa4b198ca9254fb8e3a53eaa30c2a728c117e637485f8903b1c6440e54c98caa53228ebc66323ad43361ec90cc84e30874138497582ba25d295ec059257955ce310913490af198c30691d710ae4572ab8c15f172555be1dd83bf160155b6243852eaad710d489f5569907a210c43c90d70c8a0e3aab3c6210bd1404e07090128d13124434455658a2212eaab1c84d0b75074604b81d0a4c7044c931556185260e22aafcb050e45557619186a0aab70ec41a4555988ee1f7aaabc3b507622982aaac42d0895554e30583198cfe0c620e8c1d124b9554633e8508aa9f1aac89d52ff8a224bfaa74c67929d14b5e35084d50c164b5a8b9c6e3226a112430591730a9146e633e91b8a36f163c8db4b3782ba2cda940c183250155362df86610e2e19d41498848aa7354e43f8554b908e5402a9fc7192a7d540ea819544a037413c2af483b90763fd480d5549853219fc191830aaa8f117c2b055458ce64192599c6750ce62ccaaa1c44d09c513a606684e8a89350c4a245541852654eaa9fc68b103954f60c18adeaa770e2480c872aaa731f941a45537a8da1822906c1dd241954d61409042aa67116c219553180aa014c0f4552f808e010426d5207a40e2252a96c4890a5d54aea00819e8c871c5439f88a30c86228292ac3f70cea0a4c92a500fa01e160aa94c879107a160242ad01110a952de24a94b6aa4f194416d52fb9fb6404497d549d8b825272a92c60d23ad17e633685f88fcf0f0414686670fcd548e7f792d504b150ee1de943aa72b09d49ca43f587ea511a92fc33724bd397672e8aa6aa433edc7de86ed1f19547e95d94730d4554261ba86e52a11547633d8750aa370fc4904506fa0de1a5c2f341f3881207caa8cc409289d471e14c8323238d545ea768b4e8c8721e483a8642aa2b19f429286a08d771c4c35d54c18e2e3fcca6055138812514aa63c525298e4ce2a88c5c70dbe4002a87c33507fa53ec58c906aaa1b53b4a85c3cf14d554261e2888caa0f1cc474747d1878a514418b87d0aa0b1b04197873b075e0e22a81d00f211954063f895008d77495c35d887921ae540645192faa4af191492b4b2587e22c92a7fc1f103da0294073543ba87621d2a7ed4fd16d20f1458854fd87920f3457e52158cea0fc41e7921520c953ee33f90b0a9f3199c1e694488173024407780b8a9ef19fc8e254f5a63e07aaa79c3ed07d22cf2a78c275065953be75e81b51c2d53b61d883b514b1530ea6183aca9d70e7432e4fdf8a4a3f7aa60d4c110ed53a631086a0a9cf0fac1c653398a4a52222d7c5af0b522b6a2d7c1c30b5e4ce2a72c52529c7126426b54e1881a16b43a854df88363a3aa26c3d92899) (ReplayFast.packedGroup 6 0xc541b88bdd0d7e44ac15d804700860094af2c7010a9d44ae36385c712fa27cc58c83c907ce0d4689582f085772f74375860b13965784380869b05760dc41a8895fa99217769408e5c86a30c8c18a835116d62e3c6ca8b3c86a317745aa83c906a117761db835187be4da215dc31506e2579436982bb22ee0bc41e48b0085770aec5b58b01079a0d4215dc6d30cbe0f2415d8b1306a30f949b442bb912a1f9444b87d512f208a46598cb10bba0aec1a483510b720ccc4af55e58b8e2f445b883c928f24da4a6483dcabc72e5ca649478abc3192c34e8983021a3902aefc6c70b9217341b4887124b557760a681e1224d576e32a82d906460ca48414bdd97ba082c55c55d999720acc60755d7947208a45564be397c608a458f555faabe175aaeacbef18ea12cc63855d382060232ae8c331077a0d22ae7c4091a9d572e1148cb899ef32ec67b82b31821572665d8d0f068a3172ae3c279210556fe2e485cb2b7d48c69188bd0ab370f6c81391f89717171c2e48d971976343c62e834516e9093e3638367072e02945c5824f082155ee36382fb05ee0d9aab1c5c70b9a0b3ca9dc27b046d1f6e19886d7051a08a485987db069154e665a85d31ab5548e241854ca9e3300c64780f702be55eaa67c15f01ee1dcc85f877f0f2a02d4a61c00b2555529606b83dea90732bc6b685d31aa951ae0e781c91866326c9bfc12126fd51766198d4f05ce33ca946cc331a9e0bac66b424f8c961954127830ca50308041058a20a063171c8184b7789121aea5bacb7716e218345ba5109956e2ab43068ab2a1e319fc88450b5835206f46e7507f837206f46dc50318dc6400242ec48721e1140690994c920fe0ffc85a8277066a054c38e945d011205d40b8928d032a064ca4195231a9614042a5855f0aba169c2d5928108c240c4a3545f9a19621742fc528d87fe42d40b88175242641fc13b833502a60eb494694d10552520a90ac6cd2429520e12a946d0abd517e33391bea8bb41fc1ff90b504ee4c341c054418f42050a986d21329924b62946d4591cc609621d3d4c3074d4a06019825508c1494e380875a9d0f0f947f74ddb808601040228e87036a376a90bc3d307ae17c2909c3ff20fe42d413b807b0702481e0218047273d47d6acd8880a3d7481c3955193876e1ca28c6d25f0d91435631786310119430e288858f2ac62ea683a876722761aac5d450818cfa01640298499218541a633995a2a0bf18943004fd1851243526fbc6d92001162619b86c8892f125c2c44bdb8842106c7d245018aba1b242af86e10dc6413c21683e507be112c280908e97b301649464bd38a2216647e84bcd87da4b8a392d3b10e4a51423b6c6750ed92f061ec829d242e1cea5d4c593226d2e2e1b381d706d52d9e0da8df695cf19048324823a12621744114aa38fca5402433c3310daa54ea272cbc110ce2e2c2728bdb07da2a8c0c18b6723f6435c45484e523d62f6a3bbc3e91ed913962728bd917522b9c3bb8bb58dc24b825d4c4e52b422f623bbc4e517b21ddc420886717160614ae34b3b8b7e197c84082f089cb2cec573959d09c92cee4338b8b076e1ddc42081852b963f8486b889b0e4e1ca4355945c8d7717242e3863289cb2d9c4338b8b09ca18e431a8bdb076e0fb4a24865f179a1c7c19886d50d760e2437487f317a6414ca66862120be2cea272c8671716484c5ed886717160fb42724b0f92f2475a272cbdb09ca19b45e98675167653345e686d3175113965ed871f10ce2e2c3b682870c8e0a4c1468b3b161e0c8c834888f17b63f6c8498bd30cfe1ddc429875b0d46143c7ea8257214e113418684e5176941a64338b8b25a62d9a729c3ed0edb1db472986ad24a5394e83286a70ed91dde5b3886717162a8c7298bd90eee229c3fa93b116760a6419190690eaa2f6c1f6919321262b9ca678bd2a0d31fd45518bc110ce2e2c9d88b3b06624a041f6888517b5394e5518b67113246a42cb8bc08eef2c3c3bb8b0f0fea219c5c583b3114e394c59d83e92ac25294359951b17b621cc573817b1545394e3fa8867171622145ed83ed231a394c55147778fea219c5c583b3114e2264146871723ea2cec8f58bdb0eaa2f648bb866705e21aa43568bcd071253348348bd3176a2f0433784950eed47d64338b8b0766229c3fa889907d2558435686b322ee546c5ec875517b547ae4338b8b07da47aa8e7c841114e210c86b917187da4902834c86717160fac61b8ae6a0ab0cc48e783bd0daa54e27e1c27f046d398e19d82a70759219e731886723f1398e7e183ff1cc53c1e05080c09cc7398c5878b3b062e3f0c4339055154645c45c1906929020aa47839021034a378a8b8d0b51f85219e4338bc0a063126ca7d49db9dda072c72c486793b62f6c5518867080e47d2433c86717b2276c4328bda90cf2a8c4ed8bdb02f2398c58785972a3a219c44788392062161424a85ae9a971b8480049db93b62a8a5d4d17123d5276e0bc905523d6228483a89db176a397c2cb859517b22ea437092e5072e40045b390551cc62c3c2e685c704762f341148caa93b7398c38e89db1a96162c2cb859517b22ea497286e109320e74817867d26723f7ca6392f30aa615326a5d05523d6228483a81790e3a41b42c28bd90926571c5d492e5072e0e746a5902ea3d742943a290cb176a19d45e990a71675)) (q (ReplayFast.packedGroup 6 0xc5c64f8cf30c5e43ca64fc2bb049e1f4c18b897d0bba33ca561c2ad0caa1b1c2e383e5075640ac98c8aad047a1f4c5314923924625ae481820b13bd248ea6494bf05762f8c561835b2992093c32a89cb26d60b641cb8281250225ac111862f06fe43544918c8583ea241a4b5cc0f18fa25ac64d4ac3a9920aec12786550d8e2c641d6916313960b64aed828106de05b404690c70c5e353c946946b15852f8e15d865517c62f9ca6494bf0646272c16c4be7a22e24fa5f1c2ad1d0d257e8df915f22b917761bf86ff25990aee15d85dd16da19544af8bdd85b20f924afc5dd16da01044af83de976f32142118c8697631b9c9db4b9798be2e2e0e58c18970309e412c45dd8576093caef85dd17012dd65ba841f1a1a1a5c6874b81939e40e45318b79079e2dd22eec2bb0d8e0f9416995db06ce0f7c1ff85dc96fb122c35d4b759a721a5c69f4b718b8e2c7c5bc8b9b07662f8c6534af5810a020c35d4add99de32d41598c0a93db337465182b317f1262e133826b194119c62dc856885770aec927933d13e50de6245854e85771afc15d933d0e150aee15d898b0c960de435095df02de15ec4dc4379808a262c32585c70b9a1afc31786311f861bf499486a3011a3ae4aef43258d7e1c2c34a87088577093c35f933d0e0e1a6c990424f85760de419286710c161afc38587070d361b1c2e385cd047208ec826836b0aae1b1c1b58367008a262c2e48b6d13da0b541278bd70402577457a49ed93da108c67485f3197d27b666085f31a05093e363836b131617342e5824f024200d2338c60b05761afc1bc870b064a1c1c34d867113da14f456e4b6f87ca2db24f6c6bf0c160aec1bc8707064a1a6c338870b13da14d456ed1650846280665085d319cd27b630582bb0d7e0de438383250d362db430582bb0d7e0de43858325090e1c1c34d86550b8e172c1f282d90c1e2656267844a8c1f1afc2a8432597ba19c436983790d7e182c15d870b0dd6262c32586530b8e172c35095df02de26542ab89b90c1e011c29e844b0a6a13640588109011a0ca4192827513da280456e8b0120720f7410094c9157d2d666b485b71ac92b7636982291642280e1e6949494032c4ca7e9495167927b62e48cb1195e32d464f85f30b6e2f5a4dcc5c70b9a011413d90fb046d183e325860b0d42262c32985c90b9a183c13a825906460c9cabd808d283225ec90e89df127e26e411489a90a2232c2307d1650c16489c30749958c160aec35f83790af61c2a307c26f26e605944ca804f13da32c465780ff0be6183a4f6c5d30426355c6aa80ff2759265664f85d3199519c62e3923086f3182c4f982bb0b8e28045f0860b06f21d6c9a243798b8e28045f085c90c160aecaef8bdf0c2a184c5ee86c70ac605bc56e867121e60c9c1958b17079a420c4ca83788ce3192c243875b0d390de62e485c717be2d0433883150d9a27c44f68b17065a199c8bb828901da280c44b837906ea1f548298771057a361c3df93a095bb0c542e485c717be1b9c36689f113da1b1c194832504ea2c5c5a083670cce0f348bb9495051219c41f38897112a1f54829884701ee0af46c386f31fc64e841bc923294030aec5ee85c70b92197c56e8a0117ce2dbc1d791bf112e1f545ac8329064a27f45a3945116e92d662e48a0117ce182c15d89fb15ba2f744c595df16b2192c3ad869d17164d0c086816b26cd2dbe2e385c916ea0dd41e48cfc96b317242e395632bce1d6c69f4a018c1a139415d8add2bbe054c1008af693f727ec3068a00963b2ec45d94b1b8566300a56ec60b13e7192cac342bb8c16192c15d869f13e61d6a4fecb1d0c1a2c6a4f9c60b0c960aec34f870113962f744f986a10d7e2d6456e8b5f13fa010c2a74b5f808e2e5a5acc6d30caa45dc17883af07920b5c58049fd93fa2b764f0820b120d27f6447901113fa182c32582bb0d3e1c043508e4116de042c32a86c70d7e153c81583e50756342c9c48a6314ea4b8c51c49fd8c16192c15d869f0e0227cc3508bdd09022b644fe918095b31afc2c5854893fb192c30582bb0d4214ac29384810d3e1c045ee89f306e227f472e8ad904022b7444a87e5112e206c369865f0d7e0804ab28ac90ba60f24acf854e95b3080456c49fd912e206c325860b05761a84295852709021a7c38089cb0d7e2f744f986d30cbe143c1b894c913fa2d7c5b88b59176e2df25afc6bf16be2e045dbc54f07920cc409491ea96e3197c32a9565201a174c05882d9243e0f7465349fd912a1f9444b881b0cbe2dac5c78bb7175a0f241988241097527ce305864b05761a7c3508bdd0b8e27bc4f989fd0e022dc45cbc5c70b961204a148e4096e3171c5b886d5079227bc1b886bf0a9e1524094858b0e4e22543f2834b0662578a4fec60b0c96561c15dc2bb17ba2e5c9a685c913fa182c325869d253a57a469f529d821a0a042e385cb0d7e558c91e8cbb0ba635840238481089643bc94e55e98b8e1724af3c3cf22114d36305864b172e1a7415d82810b8e17242e689ed13e22f7c5f086130c2a4d346b785f319b20d641ae825905ee354463f8c3503a648f462e811302ae04f43d080f1217d4d362e389f313de0434140847b21e643bc9a64b9785761d6a501c5c713de0c54193832b16822c5c8bb83cd11361dac21283e907de2e5ca648aee93fb27f43068a028577) (q (ReplayFast.packedGroup 6 0x2e6c1eb8a74849f0aec215824f0eb23bf2215c5bd049e035c15d86bf0eb2382c32586530d860dfc215869d130604349e493cb065a219c3ed950f0416240a3edc37f049e1d64325869d1306171c35f8e0b021a43cc49f8371062a1cdc1d789412bc2265c3ed897a928325f43ed899890cf093c3ac89df13c25782215c2bb0e0616f434c860b06fe1afc12787590e6e035c2e3842b266e2502215c24f05761d64317842b10cd2506acd8980927f093c3ac80d7127e2504af086990e064cdc58945bd849e0aec3ac864b0d3e182c35185c701ae1afc39b85bd00f2041c1ed94c921e24a044c0cb1317a22dac3e98b3c8b7b0aec12787590c961a7c31786bf1c16113c1bf93cb22aa093c3ac864b0d3e18bc2158867089d0aee4c08a01049e260415d85bd01ae28e455389f90d2a33cc18b841b2502573c52749f9849e035c4818aa70c961a844fc933f0e624da4abb8a7529924a024fcc6c70b8e172424593bd0d7609e44fc9280930316f44c0869b0d2e35e412782bb01ae28e45538903250216dca648d8b14ea1cc41d98d3893030aec2de8aa71b2e1a644c089f09247122c4f84379836a069461d42bb8b7a093c4918a0106f233cc105842113be278415d437986f2248c500824f01ae171c2e68fc3140e2db43989147041606a40de8b13176e49445fb842313d9281e1bc892314021a5412780d70b8e17347e185c90d7e2564953820b01ae1afc58985490b4a0f2c39880c912b62eb2500c64b0d3e1a8c22789fd850a2dda491c5bd1246257e34d86991b2d248e2de824f01ae192c4af89f10d3a082c4ef89e1124527c614186ba92bf16f412780d70c96257c34e848b266e2c4c8729473175a02cc608495f80fe01dc12780d70d2e082c491c5f516261cc41e58d388bbb171c2e6953a8b7b17242ee89230b8e16f2491c4e50c1a2f5a1bcc24f01ae192c2e385c90b9a172c042808301da08dc319837912461a84085852d08964dcc4af89f117be2c5c5f08bd10c261854100820d28f242fc3d0814302a62fbc63282b318c1257e2e385cb010a112c2e680d7010608dc2e489fd163a28044af8bf3016644224afc5d31635248e04285c90b8e020c31985cd049e035c11b864b0ca60424086869d0bba27f44918f41163a257ca9c87311376174c60182b71a3126ee6588bf3096632b24afc95f0ba612c4658495f980612d46ab49238ca6171c2e5936d09b2112a2eec5c70b922f442dec20b22110f761ba8d9486f302142e485c7010618cc2e6824f01ae08dc65c807100f2192c1bc8109021a303c34e83dd16260adc69c87310bea2a9a1eec0850b92171c04186331af2173406b823704164d542db8d8b0e6214e469c922314c50de604285c90b8e020c319824f01ae192c3508cf306f22c4c1058a3886fb32c42dc8cb286f3171c2e68083021608dcaec42bb8bea1cc469c424f86f21d6c15d824f1b2d0aee1bc822305750de61bc8a0707ba0aec325837d0dfe177408485bc86fb0de415d8b7906fe0df44e583dd049e192c2e386bf1246488c69c895f0d421a7ca0195e492470de415d8b7906fe0df450383dd049e192c979892322aa257c01486a11376042c9e549bb810a14ac06149238caa1b1c69c83ab07622e6a1bcc3dd0576093c32a86c706f2248c4e889bb16022b644f9895f1a720eac1e483b716a92b66240848715b2362c37b802922a92c061be81710c96171c35f8b0116321a8434f94030e02152258cc04106e20c54084912b1c8126ee15d83dd06f2248c1be81710082171c2e586bf0c5e1c0c58085492806112c4f9810912be4354814805312fa42041e489bb1a4634742708c24960305c48aa802927961bdc08489f29247248c57cc2852479248e3258b2124790de61ee82bb0c960de457c895912462c645808b218502561a58cc64b09021a84169844528e52c0615d837915f2256449183af07ba01041b8864b0d8e171c2e586bf08964c04ac38175062a042487790f306a20f9c58c49598b8e1724142895895f30de41ee82bb0b8e172c35f837d06fe500c4f9895f124612143818ac3a602112a4f9c64b0d421bfc351437987ba0aec32586bf06f2248c4f9895f2bca1a7a4f9c37912460f7415d89f312bf04241699591290247e41f04923849e34e41e483cf14c50de615d837910cf1c0c9a9437985760a141bc43dd9246219c1ee43798b8e172435f83790c65256e5fe8d190966348a4acc4850c650f7615d824f0caa272c111911507ba25645b8486792460aec12785c713960df41bf886712b60ab41ee8b71079a34e4653862f0bba43cc114897c92b7248c15d86551396093c43391150576093c4a083dd163e17744acd21f1a71219e1b8865512b6219c16c83dd163e487c4ac48678b8e0c9c19583dd15f22c5c58f8b0116120fa4149865f243e219c82a8bfd037a575a4adc2ad07ba2dc41e689599a721bfc69f49238576093c5f18ac30576248c03c94c91396256419594be92b3195416c94be92472f8c15d8371049e171c2e48923055a52044ac895f062e256c5a0495f8b8e17242e68cf317ee0a14ae38fc30c6611fc242848b007203dc65f8ca108c612246748ce719da013c12e8ceb0852059c3b784b32295256e3318b4d168e2d2c1e6895e92b30aec1569481049e171c4e5837f193e25644ad8b4116424354ae54c9f85760dfc1be824f0b8e) (ReplayFast.packedGroup 6 0xdee6018011189a236c9798c8f09f2309c0e38a15145a171c54a8a9b0da6300c0088c4d11b64bcc36383cd292a3464521945907c10ad62c58d5d0022313435f871f01ae1cd42da85b71ab2355c2a98173090e355415a8c03140e13e495d810b191e309c2529021035203c401493c911ae455412d8d010b420594211884519ce4a645b842b581ae06f451685c7152a173452b823b045232b2115c10b09a2032406b85a683a7014c58440d5856e0ad465685dd19cd00466ae801118060354680822b02c20dec6ac855518e2044c0e9813086f704a435f82e38ac6153a008c2e3036a0042171c0d51a0209ac13389b88457035468085c70b9a0d141a18cad1a32075616a823a80230044638811301aa34040b085c703a604b41a28a491959074e08980d51a020584934401183a6355c06a8d0102c200ec2e4805516022c7c3f4879501fe0754613804b0ede1eec1718cad068a0b0c0968c8f02220044115822f094e300c1598ce714ba0dec5a58b78894f17342e580412b990b8e0e98d5701fe2c040ea8c2701aa493c673804b1a02058401d85c70b9a413411d8ccb055a129a0eac1d31aae03fc58f87951602015406a8d0102c200ec2e385cd03aa339c5a08cad008a4dfc6478115025a0d0c826933d047634646658d5f055a0b545eb8c03197a0b8a5a0cb1f0f2a075467381d31aae03fc580805501aa34040b0803b068a0b0c0968c8f000e00449bf876f00821eec60182b30455075606a8d01249e32b41618c8f03aa55eca094b1f83a6355c3de8b1f020203d45a08ce7184e332c5a6c27505ee420a58fc1d31aae2c0406a8d0102c200ec32590bf00a2013c0258d551996309c58f808b08fe420c17b86a0963f00ec0e98d57160203546808161217e012c61380511aaa17242e584610a063572580c47308ce2d346ac42e3812603e405a41d381aa34042118b9a81ab04a435f85511602339c07e8bdf02be074c06a82e30caa503c6018b1f24f2272c65682d9068e34641f28c658e6235825efc1d301aa06d40dc8c03281e356a5d6c2fb27652c0658080d49737339c580c69b1ac1074e64782e302671c3c95440d585c61eec094803b0d8e17342e580d51996013c5a0813319ce097c0af841b1a862e6c17082e5184e014c5d681d30082040c04e80351602038a0e9cbad01aa332c0998ce704be013c0e9803b18062c7ca784bad8266339c06a8ccb0076013c17187bb1682097c0af841b1a862e6c1728c2700a60b8438785cd0b964ecc0528079020600d4601811125552e6e0e987730f12194c3ef8421055a2c7c6b08d19180613e4613940d191e51541cb84d50e620f8258fc5c70b9a0ab4159924d195904ce5cd8c270266300c04882e30f7603546658b41009e074c6ab8cbd0076057c58f81b5195a0b2c12e87730f661e245ef81cf175a350a5efc0d10a2208425d6cbdf06b631c2099cb9b184e0a0417187bb01aa332c5a0804f03a600ec2e385cd244a0424656825d02660b4cac8832d191e0b8404b815f038e1dcc3c480ce826717342e39225195a035466582e30f761c3c68c834722c20ab4974809f191e04540d6813297370b8c3878053139632b40af8b9b008202748358111164234641a381b702592e6e06a8ccb05c61eec5a089cb03a6057c3878cbd180606d493b8cad04ba0414140832d05c22e6a5a0cd570b8e173408080f501f6339c6138c03164248945a08d19195a0ab48b040d583a6355c13b908301aa040407a8ce705ee309a0e9c4631759035606a835d18e2055c1ac8d4317a200ec85f87a118c9035613b908305c20d646a1835d18e2171c2e68c9f0f421e2c67e8ce705ee309c0e9959301aa300c26f84e1244a355465695bf04d2357a67ec5c704ca413465642e38f3a0b8c64fc35d06b231c46a18c65839a4dc25f1c2850e062dda5d6c5c70b92355c23992271ab21c0c9de42e399962f8c1718d5c96ab03fc10849b999ce493c65642e382be0d6c6a187c3007626e45aa82e31abe2eb410989cb19592eb69658249048a309c2f982e103c603a42818d5485c726e41ad8d4302da013c3e18285139632b410992cb048a309c17082e303c6038c6738019013a4f246018463175a1dba5aac25f04c6339c5a58d5e937305b402a808516aa097412f8cad1372339a5aac0ed010a0d6c6a1804f0f86171c2e4876f16aa357c9de89cb0e0632b46ac821308e64b2c6ab8107184d2f8e3ce8c7117c3055c9474bdf8396309c08282fb276607146474bd7809e098c3b74bd1809e0134665835d18e12eb607d80ef1aae309c02990149737013c65693730426456a5bcc60d1abd2dc634b8d5e96ab24fc2358b4d8aae35525a5c6971ac12d1e23189f1244d2d0604e92e8964302740604b1faac6177468c82ad037602d258ed4a507b52c6e07880fd183d2c6667f938d19f92c5e13c8b76962707140e38c16885710ac02b864b0caa100c87a842b8d8e10aa584c0430b9a172c052811d00692c060f0812695b3318c63e85f318e5281e979807124a127e662c8c0d256231ea4f0c9411ac9266626f904e9307260c23b84751ae5260e91b8d82930311ac2348d8292fb171c2e59330928335e42f98cce927f11c423b8d5890cf192c329852d1e821a82215c42b28b11f6e97983aa8b7b365c6b085d3197510ae0c9819520d50aee15d8b1f14720f0c58442bb8766)))) (q (q (ReplayFast.packedGroup 6 0x44242844b094a0ac4254933f017a06a46ba8d43050a0a0c8a34d438d761bac44540bd82f2171c2e58011090a112c25284a9008e17346ac8d5d0d761bac6a18055023602f48604d5d850a0a0c6adcd05084633aa6acc46902ce171c2e58011090a112c2528523135f20a468f8568904b171c2e58011090a112c15884a9267e26bc9798c951ab220946b34d599afe06a49d38c770ab23602412c011056212a499f84850b8e172c22589af25e632546b984a50ca6119c2918825195235546168103218249241428d5799da108c6834d55838e0c124d7cd7300a601648408c2d1ace13844d74d439116324c9d38c7496bf2d7c4ac4d1d8d2a3612638cc71181e30246058bf302ce16d413487749a3307145d54d01802212049a54cff81fa03dc5fb4ccd99ce33343b78cbd016e33f660485b5181526064c08d6708ee35b2673c16702b231da666d0bf0ede1ed465e8211016e2fbc0e28bf09997072c0e78c7d06b6353a656c051009e333264fcd79096a303a647c16702ca341a643cd1d083e340a638c03d00722fca632c04b002217240e38c2704220b843d787b5195248ec26f904f189a42fc01e8cb1060a32ba626c25b2106444a613c1c7295a50320d8c0ff0361300e2e485cd0ede444c58c887116d92f7e60a8c5118a62f56270883297a300ec01e8c3c979f192c329931f01c6079c28343038d8e17242e6825906060da25dfcc7d08d631ca5decc9519361bb46434bab82322cda5d1c6ff12b12e6e92786a0970f134c9eb4b7980a6011c32985c70b96120c29a81750896574c26c4b71850a410a5a5c4f5209d27c632589f10d452d06325869c963f35e42708d6c963b1724584c525209d2c0632586a09587055caba4a818d2a30420b4c46902d11cae1e0872a94ef171c2e586bf2a46112a503c74b0b6114863c688170a41271e32f86d321291e1607a80cb0c96194c2e4904f09be142c28d8559104a2c4c3c2499592fa011c32586530d8e172402c904f224e142c2a18559024d1fbe37684e48953171c2e584811329129e1fb824e88271b4c32f955e880f171c2e5809f09a646649fe437b80aa048425342b18b8e172c35f848515850abe39885a68297499405a40d5a752052a008c01101aa35742038d60802303540088c4d0d7e0abc6ac82b10a724b82157cd571ac20abc06a87570b721392157c0d51aba35843a58d43055e1a5c1bd42af9ac203541578d5d080f1d2c6a1869b06f7106c67342af802231346af82af1ab21bb468086eb0c961a8415ac28124790ac615a8011189a194c29c82b11ab50abe0088c4d01aa357429c85ad055e356a158c4d50fb50abe06a8d61056a1d54503922f0b1e312a06ac0d50dd6093c20382af1ab60dec2548d610b8e173406b8fc3195a182c34b873119ce34641588a31083a104c921437b855e356c1bd87ee927f046c83547ef81aa1bac254c75b1ac10abe20380d50dd6093c15a8d5d0ca61b1c35f858b055e16442ca84a90fb6152426a89c7162e2f8c58a85b08953182c32985c70b921afc06b87350d2a13545d28ba716161b3c3f790ca855f162c32985c70b9a1afc49f80d70e6a3f0c34b8695195a339c6ab84d50b6e171c2e48a9f154229e451786cf0cc219b48ba84a9055e105ca1f493f8b16194c3ed84d50d2a3582203c0d5056a171c2e48d5f127e356c2038a07245e163c555860d1561281e2e385c90b22165c5ea860d179d1f6e9258a070fb5101e49f8d5b1abe035415a86530b8e17242038c0309b606f4524858d170d29262e385c926b5219e2db81bd14f1101e06b864b080e51cc95d86a0880f035c0088c4d127e1afc39a80d50ca6135443390210052455468084071ab205cc09c493f8022313429c8d5f01aa1bac6ac893f0dda35846808bd1139632b49b982692456169c06b87311a3229240b3877501da03dc0648c02949316e46ab869b0842339a06ac0d51ac1281e2c885951755271e329958281ab035450380d50eb235740088c4d0a72169c6ac84a5138e222c6ab4a078d7e15cc2a447dba4962a942c68a8081ab0ad40088c4d0ca613943ad80d701aa356c2c8858d14fe135426d852d0d36408467380290846455468040d581ae1cc41bd8d190022313432a86c711f228d41d980d514e21f6c60149c7808617242e5852b0a4a13442d8846113724d2c02a811b03b2449a4dcc5b111af078c2af42b591ae082c15a44078dda1a546af42b5880e0ad46ae85c70b922ef45df8bc30da6197c6b09181112e223c4bc8fdb0bae432c306824f09ca1d2c9ef48d7856a101c54d85c7152a197c36985c9152e35848c08897111e25e47ed85d72196183412787571531101e15a8d5b0022313432a86c701ae101c5168c651a3203546018a0707560ecc5344407856a356c1bdc0d7002231341bd8c03140e101c647484589a24aea1bdc1bb06f5101e0d3837b98ca346215ac011189a0ad4549837b01ae06a40de8c8f140e300a1bdc2b5137e2a4c2c58011189a194c5e1859f173e101c26d42b58b16194c15a837b0162136c2d087e99536166453b45a18b3616745d1437b8022313415a8c0306f616744e38407a5e606a4647437b856a2a6c2cc8a7711b60044626804318064bcc64785c7152a172454b86550d8e17342e5837b017e00d408d8c7114ae071450a83c91a320bc458e888f075a101c7ed90cb049d) (q (ReplayFast.packedGroup 6 0x3dc01c8c8f130616e468286ed04de08146b2805123e108162ac92b118e9034e0088543017b1afc05e854d01a6085c67e81bd034a325c81582b101a6085c10282090d7e153401c81bd034a35fc6c58d09192e11dc376826f03a630bc02591f0842f034c35f854d042e00e407b81bd034a35fc64b816703a640ac6178d0900960ac46c584770dda09bc88142b181a606f435f82b10a9a069464b902b0d32451a10bc0d30d7e0ac42a680bd181606a45f8902b15022fe460486bf181e1c2c3f74215864a1aea069cb570d7e004415884810a9a171c2e5844b017a011c36385c90b9a08540698b090a5a0dfc4dc80f7042e176c4388275208602340b583688bb733cc42a8cee842f004402382b1090208542ed8b0916ae059c05e85c906fe26e401c898116961f04523821716e5260605e82b1002212045ab8215008e2c241bf89b90072176c0b38981195a1dcc3bf8a4696130ac402a8d00948f08545ab85c70b96004415884810896129405e804706fe26e405b808f2696054483545db8b8e173412d823922250dfe35f8a4681a708545ab81670b8e172c00882b10902112c25286bf0a9a02f402385c901fa09140698053020e2d2c4c0837f195a176c4dc8a479c821c2a2edc1d300721dcc3b1877f016e023c005800d012624fc64192b518bd0dfe10a85c900220ac40698b4b13021afc240854d03a6091407e8b5702ce171c2e5844b094a02f4023837f1372176c02888e911de23dc3068d6c8bb700e42e390370ee60ab4159877f207a4fcc64040d380220ac42408215048a03f45ab81670b8e172c22584a5017a011c06987c106fe26e410b85da9373303c60588558b6a4d821bfc6bf0e160dfc43347c18b8e172c240844b0b9201440258b091851176e01c85c70ee640dc3bf82ad05660b2c81e8c1a848b09b4132826b1972272c6864217802217244c08477209e13c46c840d381fa0c5410a8b5702ce171c2e580110562120422584a5017a4c0c9a482170072034c66b8c1d08ee52f2069c0bd0562171c2e580110902112c5ab8215042e00e49a48315260603f40b384a501a630cc23b8bd7206e1d8c65e83170f8202dc006824481a700e42e482cb05ca1dfc3bd8773195226044cc80d2842f19543258315061a302c5f58bf50b6a0b94522421596ae059c35f80110562153405e864b0caa1b1c34c8cff042e176c186821517ea2fac6058bf705ca16d445f823d184e2d7c5f8836b06ce075c0cd4215a692004424086990b8e172c22584a50b9200e410a8cef197e307c2da82cb11c61dfc5af8cdd04c205a46748cf109e2413a2edc2170d8e17240298b4b16be0dac1b3855b09ee50ac20589b8842f015c5b742158022085466985b511c62d7c2118cc0842b1954325801109021a64186860b0b8e172c22584a504be2ef416582e50efe1dec5238a3d25b61f1465482452b2650341098215042e073c1c888550bb52ef600886c7185e16d44718b5f139e0daa5abcbbd16ad2f5614290c0977b34741584b6f962e2d7c1924b578d7e004415884810a9a171c2e5844b094a02f460480f717aa32f45b780391b062ef44c08cd116ae2f5a5eac0b70596024c61681d319292ef615880bd18122dbc4c08d831ace014407b80390b8e172c00884810896129435f854d177a30b40e98b4d192a33b4049826d139e33325dec0f7007217242e682cb0efe1dec6548bbd04b20b84ac981cf039635241b28c76977b096c13b8c8f25312dbe00885c9209e13c46c048678c9619542e485cd04ee09648168359021a45ba158c0bd0ca613641588b6f1afe302425a886696df0ac400885c70b9602f432984d9089611e4242846301164cfc0b38569106a20ac5b7882b01fe148c5de8039096a35a402890bf04de09a468489cb19692ef62e385cd180a014411c8c7096df03fc00885c70b96194c26c844b090a118c6c58c9f0a4511165f989cb17f10ac600885c70b9602f432984d9089611e42428463267e35cc6038d791aca059c01c80f700a21dd413782691a0a272c65840bd8022011c35f84a9017a03b407f80fd036233ac029809d20d60ac42a68053008e0274835813708890ac61588283026e430205ec6bf017a15324ebc1c717a920964128c970346315a412c1a9037230ea06acd750372314a05ec0d5002202f441244bf897e06a40d38d2e927f015449f4825888a04e225fcc97037e322a222c0290952011c32586550b8e173435084bf018248949748445271512fe01480230c961a8497481090652023206ac011095202f44c1933f008e171c2e685cb0d7e0224043807302aa112c2a68137094a273c8aa89d1047200d404e80d5097e326c6328c32897f260c25f8c65185630b461086ed111512fe64a8c93177a222a06ac011008e12fc41289d70352325464080d518bd275e6bf8cb501aa31e2412cbbd0352275a05ec011008e171c2e685cb090a0ac422580bd010e01cc09b81710d7600d47df80bf0d2e1d645b740bd8b8e172c00884850896129415884a9267e17244128167017a016482792f309be26bc6ba8c9303524e9c63a85591aed26be23989af0a3502f641285c70b960044242844b094a12a405e8d651a860a141418bb79a06108c67440bd904a171c2e58011090a112c25282b1095202f45db8d4319260dec2af4bb780ea0a1414192f3176d02f641285c70b96) (ReplayFast.packedGroup 6 0x4e0088003017a25f400989f312b1004e0098011017a25f42e385cb0006121422584d326c612942a1936d0c16162c32586550b92034c6b98c551812341c6688ced007606d4135804f04124bdc15884671ace413c28185ab185a0c344ca819b05ca08f2104ca9f08262a92069c011017a25f400184850b8e172c22584d30a8612949b6865501a64c640a48d4304fe2f720a4cc07036a314a069c011017a25f4001860b0b16171c0698413153e052410440d38b96171c00880bd000612149b6897d154a034c104c5b919d5052600880bd12fa171c2e58003090a112c2699363094a17244748a9f11ca4bdc2dc8d05180e09ac15884691aca413c28185590b5630ac63a81cb1431034e00880bd12fa171c2e58003090a112c2699363094a4db42e488ff11f62a9497b85b91a0a301c13582b108d2359482785030ab216ac6158c750396287a009c0bd0022171c2e58003090a112c252897d008e09e435d801313e6034c6a18d5a81a70044001848504f202f44be804700261aec4f98d56802709e435d95c700ae1afc34b832712a5000e2e385c90b9a000c12d80d31b06004c136826319da3344912823704b1034e06980030412004405e897d130605241348407088a0d641ae89cb187a32c46558c610b72044c0e68b36888b171c2e69303244a444a203c0030412101c0698003029209a4104825b04da1484032835d088914864e58ca0888b17242e6825905c20d645a68237187a2fcc6558c6118360734ac9900526e108de2e385cd046e558ca1e44079396444a0a4c0d30006082400880bd12fa4d5462d89cb029108160828bac829301940089113189a32e41ac82e104ca0d746a78cf318fa07345a6937118661e840a4878b1936564c2038c0e8027360c1348cb28007004405e8543000631545e48209040a115c00880bd12fa35cc07f898306fe325400984071811004e0018011017a25f44c18bc918aa35cc07f8209040a115c1bf8c950076360c6b392990f66004c02381b52562084463b805526fe0d6c61681cf1a9108160098011017a25f40018d7301fe08241b889830b8e17242e5904f08f2137c2258543094a134c5e48c550a36302422281b5105223843b940138006004405e897d13064bdc1028c09002615642a18c7725624912009c20906e2081422280031812004405e897d1306115c0098d668563004405e897d0a862f24922876f036a32f405b800b1725004e00880bd12fa35cc07f8543179249143b7806d036a32f44028b930016004c05b851127e1081600880bd12fa000c6b980ff0412260c2e385cb0a86134c5e492450896021423c845706fe49c49bc4003802202f44be82b1000616e41048011017a25f44c1820508ae059c2e385cb0a4200ec3b7806d197a1c3c40287c1089602141bf93790fde49c460347ef9aca4aac958801318ea11541ae89e08f83004405e897d0b72129426987c1180d14860018011017a25f42a19244842f1dbc65e856e8007082400880bd12fa260c102845702ce0dc400184a50fde085c2228774842f02f4008897d130608241028003094a150c3f7885508ae059c20393d7042e314461d8c1509c214846aa485588ae059c008897d042e314a3f7c01112fa06c49eb93628007004405e897d056202f4008897d13060824102800308ae059c1b887ef10aa1114036881712fa150c2918c5292830414a0e4855802225f42a184d318a6314427093d718291fbe05e801112fa260c104820508ae059c10b47c1836a176ea6180b68adf06949f94445807a00e42224457995a0d749ae4003802225f4001437f8346177a158c0ed03624d8c04e93fc8007059c2b4882f101e000c07f80fd036235946758457169a2502001c569106a26bc0018d64840b004405e897d0b8e17242e5904f08f2137c2258543094a134c10293630561081605e80110b8e172c23c844b09a6150c4be92f70b7249141028c068563059c2b489af105a301c6298039036a2384036421780761dd2104c011017a25f44c185c70b96323c10b82090562360c6bc8c0f26aa03fc2a184d318b6112c01d847906fe35b2158c011017a085c1048c8f12fa260c2e385cb0a860ac46838d0517f2310c2dc80ff09a600ec22584791a060dfe02887748563004405e897d0a86176c10b82090d7e1c2c64789830562012c2b7837f0b72301c5c38c2a856302f4008854312fa1f046b98c55181203fc20382b10ede04cc9bc47c1817a00442a1897d0dda13942dc9245180e134c20393d7246a4de40d885df822a2e4a2edc64b17362f422b7c011017a085c10486bf0e16012c3f7837f98122e1c61642b1817a00443b7806d0e1e20b42b78c5518124aa42038c94842f085c136826f04d233749278ca2842f3434135826719e6493c65c4209841203dc01c86bf0e16323c00880bd12fa260c2e485cd0562360c686837f0a86085c62d841926420dd46a7813510e21e54ac78cd686ff00440da854318b50ac605e801105620dfc0da854318850dfe10486bf0e164d82158c2090d7e1c2c00880bd05621fbc2a18c548563082435f870b036a4d8210bc8f7220508266478011017a25f44c192f726aa034c92282091a0e09bc10b8d670ab24ac463b421784de06d407b80390b8e173402892990ede1dfc38792ab2822002c65985df0169082600880bd12fa4d54069924525ee))) (q (ReplayFast.packedGroup 6 0x14f453b84a5105214642918467176d14660348d5a846f108c682420980d203fc07e8cea817b01a400880030a6a14f453b84a509be02f441485191ab502f600880030a6a14f453b865309b207ec0af8069008e192c32a86c70f2608242838509013a41ac2aa85ab0222049c071812f227a464405e42098f26004400185350a7a29dc32984d903f6057c023864b0aa6155c285809d20d604440978b6503f6057c94341fb8022000c29e81fb0aa631620fdc011000614f462881fb00d231043258423188631745d186a083f70044001853d03f6316c00880030a7a1a5462e41fb8022000c29e84a917da00e429a932300a201a462080fd14ee129424180470c9619542e4826d08d608dc621817510ce082461f81070be60c3460a82cb05ca1dfc3bd8b390ee632a40fd9592846f01a400880030a7a310413684a917da00e429a932301fa29dc252816525321dfc165856f18b23054a0f8c3a841301a400880030a7a31042548bed0a6a4c8c24180470caa17240ba902d187e17cc1048c1500a621745bd827d187a0acc51942098022000c29e848302ea011c8168c3f0be62fb429a932300d2310453b84a50c9619542e480cb05960b94186877f12aa1f14046824704fa084c61e4149800600442e482091696052464842099852154c61841498b922d2ca0f8d6a81a7326c619941f1b2101a600880030a6a14f453b865300d2136434c80470b92034c0298b4b169a493c8898149283e4dfc6c88d6b08d627e20a4c011000614d429e8a770ca601a426c869901a62d3492791130b922d2c65681490d36057c00880030a6a14f453b865300d2136434c8d97182232746b780f7046d034e0698208880f03dc95491fd0add082600880030a6a14f453b865300d2136434d8d9281a705240088003090614d429e8a770ca601a426c8699021a011c2a9855501a62fac6198c29182e11ac958826f04c630849f18c1c81a7052400880030a6a14f453b865300d2136406984a50412101c165877f0f26391c34d8c7e880f3d145f7420981e2057c01d8011000614d429e8a770ca601a426c869901a612942e485cd0396073c5f78bbf18fa31bc1658871197a2f5c63141498022000c29a853d14ee194c03484d90d363172034c011000614d429e84a900d2052462b85b718a5052603481492b22004425480030a6a082420385b7185e325c6c492a90aa61e3c5ac8ca91aa9101e00884a9041206c40af8069029256442e685c7244a000c29a8cb11856324c0258d771af6154c34b8b591af209a411bc46b06fd08260af80690292564408480110952034c0018535090614f402386c700a602745a6906b0222049c0b78557011a32b45ac825b050608245c9846708d635e2104c20f00d30524ac881090b9a171c91280110952000c29e8483008e1b1c03480ff0362314c6588c9300a602745a6958b255241ac6678d050f2e049c1a2816f011a0a0c3f58d7880d30524ac880110952034c00185350a7a29dc252820918a630ec11b8c15038e101c3c68ca9102e1ebc10880690a361e142708c50880f071c00880030a7a17246aa923b1332314211bc5cd0b8e489400880030a7a082461e84a918a60524ac88bd101a614d453b84a5008e1b1c029809d169a562c8358c3f1886049c027825d02ca155c628846729210826084801101a6000c023820900a60274ac5906b0222412c0e1957b01c508260a49591021217342e39225002212a406980030906011c10490ef046e101c2d18c5f0b9a171c9128011000614f40848047090643bc0a495910e8212a4649864b0ca617240b78557011a142414182751906324464d84e116b9168e08a81c72095101e0af8003184230646158c1b182e099c2ab8c2900a2119c1bf4237827608da104c15f00aa01642038209046f044c8258b131715082600880030a6a14f453b84a518e6305c62f846713ad052608485cd0b8e489400884a901a6000c24180470c96194c0a482092b1643bc0d8805500ae01642848237080e168c6398c1718c231ac270834712c9168e00880030a6a14f453b84a50226391c82587950f32072c3de87f9185e306c60e8c2522c20f342d144078362004400185351aea30ac63a81cb27b108de02c8057009201540d8815f0022000c29a8b59046e32c46918c2b18ea0d1c0e59262846f004400185350b6e119c65a8c7919a6097456142098292057c00880030a7a17342e3922517a2034c29a9039026a1e54104820f046e16dc65a8d091b12099c2a98d6900a2119c85f4237802212a411b42b188d642fa104c0110952082407f823684130044001814901a6057c2e685c7244a14f481c81350e1e1e4c25485c9163221c411b82090c162dd211bcd05083e348a104c2090022000c29e8bd10a6a29dc252847517ae300c95b934084134e1c68641498022000c29e81090906011c623814900aa43bc20f8c4282930044001853d1872577c0ac8011000614f42548c530a6a315c2db810901a629dc2528483008e562c8778c1500b2072c628846717bd034e00880030a6a14f499180132b2202f462b81bf188d02f600880030a6a06e40db8d2e8027004400185350a7a2092001c0110b8e172c05e897d000612142258543094a134c009828301a605246a18c55036a3022069c011017a25f400184850b8e004c34b93370b964db4305858b0411) (q (ReplayFast.packedGroup 6 0x2fac5a68bf526c61a646078069180a17cc00185c70b92558c5f985d301aa07840fe8aec81ab2fc432586550d8e171c2e48c01075a07245378aed03c6036c3a884a7167d018e07b805b17e200440788beb26c603b4031956300b603dc00880f117d62d345fa8bf300064d8c34c8c0f0ba601a460285f30b8e17240968c0103922bb40f18c0c80c72fc45f681a3169a2fd434c8c0f0caa1b1c5fe83ab00c603540a4cc01025b0beca158c0c81ab17241c281c914de283c2f980dd04123012031c053029230041c281c91192283c0a7906a80b7004407f80ed00b606c45908053013a2d346918ccf00c604b406a8149082a351a096c5cd0b8e489465892f318a64584156941481ab03fc02d8011000617342e39225196203542e98d7903622d340298041013a41ac07686c7024e0dbc141809d00820bec0718bcf03ce40a40b9855c80c703fc02d85cd0022171c9128cb103622d34667821300a6010404e906b02222c84031806501da1ee43de8795025a4ad463a412d9a46010409640d581fe173400885c7244a016c65881b1169a333c10980530082027483581111642348c03180d50f721ef43ca81fb18ea04b61bd893f26de314c1a3812c83f7018c03280ed256903561098065045a0ab497440d3842601949d5405b802203c402d869b186901a627a820880b7016c35f940f000610d402992f30aa1016e0298041013a41ac0088b4d0d3217342e3922500b603b4363806901a6432407382e110fa07ec104814d0222000c2e48c5f18c2318c6398ad9042610a41238a6f01aa1f0a104c5c90b960c420fdc95f0021034e2e680110b8e489434c809d00a60104835811100d2137c27b84f501a505260f082fb01c50356001803f0b8e172410985d30ebe06245e340d38d8e00445a6805b01da000c01f86550b8e172466a8cb7193231ec6b58d910426034c21485d30be64ed45768bc7102207843af83ad03122e42069c1c30392038c17d8d4c80d301a40e181c50ffa13dc64c406980220274029804120d62d34076806901ce137c27b84f519aa0444031813d00221e8440a8d6b00064ed434c8d90817b10a42284069813a014c020906b00d20444031813c80d3004417d82e1013a03045a685cd0b8e489403287a30f9201a420a8cab1ed23322034ccc51ed2329a009c7c70279004607e8cff163603fc67584f919e2010404e80ed0b8e13dc3fe80e703ce10aca52944e80070044034800319fe12a410440038022000c29e853500264c8c53b865309b207ec0af80690b8e173406a823704b6052405e877f0f2604d472380d304721a54889932706ba31f20a4c26d04de09a42908cdc81ab004c0fd8011000614d429e8a77094a03542038c0d0aa6301206ac011000614f429a8013264603543ce8a770ca613640fd81490562044c0e581448563000c1588d6b0aae31ea158c5530aaa31ca11bc011000614f429a80132646035453b865309b207ec0af803b00a211343b7846b017a1dfc3c98e4701a61a546c88555177d034e6c9855518fd02f600880030a6a14f453b84a503f6194c26c80bd080e4c8c03485c70b9a0b2c95682ad01a61a547e18cf6817b304434a8c0e802702f40fd80690022000c29a84a90562155c1bd8b590a3601449548795002616dc67582371af5004e008800303f612a4158837b0a364aa43ca801301aa1e1c29a80bd0906155c5ac805102de01540af803b008e35d42338d55217e30bc12d95d28563004425480bd03f6057c01d8069000614d428c8795056235d46778c79009a36246c6855316b2119c85f826d04d6362c5d18d088563004425485190f2a02f403480030a6a16dc6758c751aee35ec026855316b208de11b81fb02be00ec0088ba31af20c3c1584519817a07ec28c81b90b6e391c63a4519817a07ec0af803b00d2004400185351aea33bc63c804d1c8e36240fb855316b2119c28c90bf0f424dc228cc5c70b9a096c132823919690356008800303f61c3c95480bd0a6a14f453b84a50a32391c06a84a90a360dec63a85b718f1146e05e8011000614d464985b7192d03560018bef0aaa303205ec011000614f429a80bd09524c8c0348cff03f629dc25280d50e1e14647238bf70a362fbc20d835b180103560fd815f0022000c05e84a900d233fc3a080d50c1600ec24180470b8e17242ed817510ce4c0c22b876f08d635bc38084e50c2e184c5e54741817a004400185350a7a2c7453b45db800615cc00880bd0952146c001806901aa33fc0fd815f007614d429e8a770b921394292904f0bb63374681826d00a211ac3b745db83f601a400880030a6a14f453b84a504de108c1ba8ce908d61e0228dc069089f2fdc2118bf881ab02f403480d50a361a54227451b81aa01a499040d58022000c29e8535017a12a4991806919fe07ec0af8a77094a2f8c6078cf301aa101c2268c9b0a321ec4108841b1996353c619835b283e158228cccbd0e1e176a05ec64b00d202f4350430f80d2000c008864b0caa17242e6825b26062de4187825881ab000c6b685531b2102f60018011017a1c0c4ac40bd841207ec0af803b00d200440018535090614f432585c70b921a8c37e94090c6601d4041825b04f202f48278cad0a321e4c3b9851b08ce035468294111961146e0fd8011000614d46b48caf1a0606e4a084519841201a400880030a6a) (ReplayFast.packedGroup 6 0x1e8c2ed801f03e6182c3069297138510de0269144880741a483091a083e7007c28d87a30dca176c88b81f30f2e007c28d87a30dca176c88b81f32196429c4e141f3812a1fac49840958d9e010c02388a31142211c3b386ef2302158c2c5854a803f176c33087a30d9e146c37285bf0b261c4c00c801f092602540f985630806128c4d6867320d241f445288a313ba19fc42488470e320a1c377865d0c1a17244ea44038bb61e8c04a81f30ac61b3c28d86e508061bbc4408fdb086e429c4ea4437a196146a201c60b0c1a476c4ea41f38d9e146c02180470a96162c20189ad03e644dc4478fdb214e432c4ea41f38086011c0f944038086011c83e81f38ef6277204ac4930bb619843d185bf0a361c4c17080370b1a07cc3d984030ac615942b387b90ce6144483488a51142206c410884920ea403425d84e309ce025489d8585034a03dc21b8051281a14cc3c487870ec21dcc65e828b208d1ee60218047136e1dee370854e880700642c9801f0f66128c28d85db0f4607cc2c6804100361ee44db877b0dc21ec44698403033e02cc4bf8183077e37143988dce88070114023807d00fe100ca7d86c70d7616f439891528f733fac7ff90688807163428d83e70806212c7f5820112211ece3d983e707fa1f1a3d9c5db0b9e01f403f87b90f66429c31947b38f8e1ecc0f9851b0f461b942ed92970ff21fac86588108fd722944518979108e1faa408c7ef0a351fe63d185db0a3618343f7c3ed14dd1f1e3d9851b0bb61e8c0f986e50e86229445188a112f2211c83a8ff322761ae43f5860b0c1a4a5c3e347eb8d9e010c02391d70dde158c2a786e112ed1f1e537828d0f830ecc1c447b98f72163424988a120ea52bc2c247b98a36432c2c6851b0926176c3d186cf0dca47e419a81790b0a20f44239453041623b23d9c51b0f461b9400d8019222e1ecc42088a721961d0c49c83e70f7224ac15191f920b606623dcc3ed0a351ece88b88b50b1a124c2c2817902fa060c484892b08061eca0f9c51b20fa419c86581f30ef6445c85389388ef7445c49741f38bb6146c8cb81791752220c3d186e50d9e163483390cb1fce41f424981f313661ee448892972a26182c3bd47b9a19e47e44bf41f38bb6146c8cb81790cc21e8c37286cf236e419c86581f30f721f041e0883b214e247a3dcc3e70f711f0628d90cb0f7b429c53747b98e3e164c15183ad0d82169c3d841f38bb6465c0bc81f28f6703842d581ee8f4723d410584e48bb7176c3c289cc8bb71e142ed477b8dca010c02386cd2342225442382e30ddd176e10588e68b27146c2c980451ffa176c30587b30ef627a4306929713ed1dee28d87b3008a3ff402080470ef6273432f911729ca1e8a3bdc51b0bb61ecc36686e5008a3ff43dc877b222e1f0425389370f7a26c23e0c65f0a36445c4d589310f7b0f3433993128ef7146c305877b0cbe18346a9929713651dee28d89b10ef6354a3dcc041008e53923d9c041008e1e36a72859313fe01147fe89e50cbe13943c689b48bb7146c2c980451ffa0104023911729ca176c27289e513fe26d432f878d9aa627122edc041008e53942c980451ffa176c253878d0f4726b4499867312d20f4c7b3478d808a3ff42c98041008e53942ed84a70d9a1b9402187a30dde158c2a5878d0b16270483d89b08f471b34020804729ca220c44087671fb61c8c2c78797a0d226aa3c6c0451ffa129c3668043008e152c2c58723160a223c7ed9069125e08a44b145db93d224f44db9069114a25e48eb89768b27010c02386e10b25146e2ed851b0dc225ec502878d1392163c4ef451b8bb6146c4d487a3140a1ec42c587968f63010c02385508f47010c02385938b4a154228dc5db1392164c50289df0b1a124c5f391170a36210c86b8719049e352c48189970d9255bc1468183065e0e3a28dc5db0b0a05e48fc851b132d164e2ed89c90b261e5e4bd878d8bb6481c3c289ef17ce46bc44b897923ae182c94b89fa8f0b011402386e30bd91dee88b84a68bb7176c207877a8f03176c3bdc9170bb6082c45747418cca374a309c3b72aad183e3ab88848bb708040fa88de8a4339142c1451b8306240a28ccdab034a39d2254c9890856264a253c65f0cce24da0a5c09101de052cac944838b7e21a43e790b288f31d64ac6442b8dbe534a203c05700a6196c3278312870b041c27a852e868f11e4aaa430f81ce00b401580a701524104a58846085874b2493582c28563020c043934f204108261f983eb165507ee38c91008363432c33a8a6f214e28f20a4c1fb0dc629b40d88209029229d211bc2c722f90826104959d141d08261008a6a83f71b7453841b18dc229ca0a4ca5107921b941ba86cb276e0bc45378895111e211c7ed86f12a36182c94b8a3c825b000c21a860e81ab13c4104406380c6157a034c003086a4cca031c47b2695016e9bb80028023019c00180f701e2004402d936317d61a645a68c0f17ea01a460284290be6018c5f780d517e204640e28455254a051206ad41f1819018e07b805b00224d8c34c8c0f01e22fac5a68bf500d230142f980d500a64dfc03140d58006171c2e4804501aa278a031c05b01ee00440788beb169a2fd49b18699181e01a460285f30caa1b1c2e48bf100c62ff41d58a6f070a052206ac5d317e5018e0318043127e016c07b801101e2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x437c20683dd00fa01ec1ca8381003e006c00c81a1090612a44a189451216252c1ba81851e2912a600d80190342007c03c80e309522574487916d12fd12a603c8019003e038c21584a912d226f448b89ad06ea06140668e34895312a4256c201123912a61498717008a011c2df8201121a244c48893b106ea19dc24a87f31f263ce42ea884889071394100892087bb1ec403e807b072a0e0415c801f003a478419a84010d0247621e8c33506dd0e5615c875310e61e021a0c6d723810ae6012896a83e71c5432440998cf61a7a04ac33124a9009604a81f312ee07cc215896d03e6009403d807900fa01fc04c83cb0be102661e883f10cea009415c86e52a3622948298fd10b7e198c7f2809905120c5c17687d50dd607cc156801f221a01ec03c804300fa01fc15f82bd01e20d0474681b50be10d060218045008e01f403f8341072a3dccadd84ad1efe02dc9238782872b123c02080470e62136c46684af095a1d821a0c1b5037a541c74842b983e625cc04a83d103e60fc40128675062e0d04a8d88a520a625dc7e882ad003e44340218041008a011c2538759075e3cd47488f731bd233d444682b901de02440b081b51fca12b405b877f0f2604d21a0c1f3012a25dc37481f3004a0ab400f83410eb24bf44b8434192e607ce01282ad003e44341e8831707e20a2433a80950e2601141e2950903e61ba41a0871908560f744f289f50cc61c9411485c90cf2120c4c88f2d1e5e123c1ca865c87bb10ac156801f221a01143ac92fd1e6a08a44f1434193fe27dc28d806f28a208fc3e787d71b0d07ce1e880252a120f14156801f221a0254446951b114a1f54a2881f30a3627fa0f9c42b13ca1d643c688e6804b0f4425480250f8e07cca468341062a0a744c8895d0dca0fc41ba951b11521dac3cb842483e712a404a83d1004a0f740218047125224ec372951b1146211c0f98fe28f8f0f4401287c7125224ec19886e524aa0eec45a47c7812a0f44254802507ba52340208045291e10ac02387c712da25cc372951b114a1f9c34d84d712c2553424989668fcf12a41e88095004a4c541ee47c787a2164e1fb8675266a4ec21eec93d13fe523418a8341053a25dc1ee8992804b12a404a84a7127a523401283410d2e1a6c2c9829d1325164e253809512ee0f4414983f70cea025419883b1276249543f986e920a637544fb44a78db2129a254c0950952277404a88fc8953164c90384a90f631cc439787b089530f641d783d109520c543e3899112ba1b941ba83f11fba48223e3c3d10cea0fdc3b6933510e91db6461820b12d112a603e807b07020f4433a8041008a0b6487e82870c1612a43b688c312e61b94a1989668edb0f44020833124aa1a9c37288f50eda1e3602184231bb60d14748476da7d217460da8df489530f4404a89910952257437286cf06ea47d43784593916a082c49944a78eb21cda1e8c01f00f601e403e807f0ba2082c4a642e387ee1db204ac7850b26129c00f80951286249c4a88229003e249c4a1871f0082011417188ba812b164c40880950f1a24dc49483d105e2223c7ed8043008e4e7c909893b12121b948ea478d9022129c3328043008e1e343f583d30f8e1b949cf89e48f8f19d4989478d80f601e403e807f242e0a2433a84a70e2601ec03c807d00fe0bc459d889712f21e3405984ad1fda17c23c6c2f1112e1f5425382890cea1c4c59d84930cca0b041148966812b129c332878d0f8e24ac04a89888f8f263c3f640958b7e19d43328713051202543f3889712ba25e43ea884907a608a47f684ad05811e36389801f1286249c4a889450f1a3fec2df8331112a512443c4593894e19942c987c71022205c1db9238902f205c1d78341053a0f244ae481790221f1c33a8593094e1994ad882aa90231b4c36a87ea8f8f164c2538665003e250c36a878d129646dc4a6478d803e010c02386e5273e255a2c9c3ed003e0fc44a283f30a02242a253c811094e25843c289a1003e251c1e482f1111e3f6cad944a78082011ca728593125e1e1425388248b27010402394e50b261e143c6865f07e2007c40b478d803e43e22c9c78d0c6a197c3f586d500f601e403e807f0f0a441c3a288a10ece0f242c987268f1b010402394e50f1a258c4b48d5312cd1e3602080450daa1e343e388a10ece1c8c155858b075e523ca97478d808e010c372939f0f1920a633c905e904b24c46a989328edb0a4c3b648179f8e22ea408c01f0f0a20444a1896d0cea0f341f895b105e1204600f8041008e1b54408894722ee539444789491fb64044ad49069179a242c4ab930d1289204633a8ffb111e3f6cada478d8082011c3c689a48ff319d47b347eb8f0a25b23e3c01f0082011c9049065128e19cca7289488f73011402395668f6740447ed83f924811e8e0a9836c8f2f0f1c4644761808201140238f311bca3dc415b87311eb9176e8e7913a803f481c00f45938b3a239a28dc047182627a225dc6d322710f461ea88b485c70f941e840959ff60aac1e0895c803f146c03e807f0b26176c2e787a30dca007c171860b0c661d844d3809509751d862c9801f00fa01fc2ed85cf05c6445c49686330c161e8c28d86e50e3e1fac25dd069214e266a171c593003e176c3d186cf0a361b940218047252e268c30690cb1146025442389a70dde07ce37082e2803f) (ReplayFast.packedGroup 6 0xe4445390930fea42943a292410cd619d4105804114de08f454588f10d060b0496c8699064e185a020c6d90c4a21b498d94b521461c14243817500810e361c884a7113d0e2e45387f507161ae41c645218d720e2a1c8c89f114e148435991cd07211ace35991f30b921d146a5889c8d6747cc84991cd1685148644f88a723e6424c17083910d6629bc2908d4b07fa1cc46a846b3914e47cc17090a5041622ea1c8c8a723e6424c3fa90a50e861d1435986410722060c47ac8bb155d227e45391f311ea162c44c8723a12642943a187450d4e18d433a8723113d23d62c588a7113223d43a187450d4e18d439188ec91eb229c3a2858b114e226431a88f523c61d0a47ac8a721263ab433981f79772565c57981f7156123b682e885b166522ee54690a71495227e3cb8be4913b19d4591905d164d1e5e5a490a7177514865378fef16850e36290838d0d662b9a341c89d0cfa1a7c44f88cd10963efa286c7190cf2197212ac1f1115505468ed909104f2095422f8683296a22ec2ad954702a205bc41e885d0a191d9602787650f2d239e24d843291cb04e4017823491bf00e401e803f00763a146d384d31d05034635c838e8003002c00080f5234a0342433c7db0b422f0a00cc01910cd234e00c893e90bb006442e48cd80324352464c01917b1230e00c918c917700648bd45e58032179245ac019237122be00c95369157006492f488d803251b2443c01921dd220600c92bc90fb006480a45f5803217d243cc01916f521a600c8fe890c7006489748558032449a425c0191c81210e00c90e2907b006484b4825803241ca40bc01920d5205600c902c902300648144035803200d2046c01901191fde36990868fdb1c6c364433b80321b1419e833b053a46e23f5c019090e43623f3c15b02791f860c1901e802b06dc00a401d866200720b4c05102d11f5e3888b3a8fa700f459447cf8e2a528a3c2c67d0f0912a60d184a8829f16ac0a747c78e3a462a10ac48904291ee636a95d08e57199c39545a18b2216822c4c5cd0b111d8633a87f68bd31b7c3b044a1822a17a21eec10707b902f623280bc80f7128403d47b1879a517a3cbc25d1ed102663aa80988f2703c4a0644978a62125a3c6c0ef2b251e2e19c94d08f0b1264a6347838662556a3c0c6d528751db638a94b68ec341bc8f6401f807e4efa002c4b3282e1dfc05b8005001e007a383c2d128291bd625982e889070f3c24146498ece3fcc19892d30c720e22203c3d91c4105f60be8407041622ca203c20102fb1c1c32486f500a601644df899f0cfa14240be859511c505f6a5a89d90926246c203894f07f6221c450907502fa1612203d4b513b21ba433685c10cb6124c389840721a60f9c1919065126a22943348849051a0ff44c3417d82fa238a383d0810c910cce2b983328deb3214492468b80b201544f546498b621df2313c32309f1185e00c90d50af24cda161c2130585180628284ff0cb917a60d693748bbf059c0d485b50421175681f85052739168e00c9051215d15be31388628a37448c07480e5014e19fc32e44bd80324fba257c10522c6039424c82f2842f00e410b44ad838a04f2254c0f10b45120e1e483cd144911463c5881501a2003c228442b8852119421e43dd89ea03921cac55b0abe054c2d8425386da472c1b4414f80321a2c22f86092026094c84b814f0ac10d3e957929f09ba0b642f186a086671b742a642e981ee15ba160c6dd09790ae61dc828d066208a436b8663112e225444789790faa1f948088fed057a56dc16095d1069e0e3c238826b035605842ef424180321b1487190b0844f3aa40da8e0282c700b4018819e81bf108c7c740af820e4a2a03fc29f017e0b6203ec03d240501ee15280df015d01e63fa90d71082226c2c380478c6e1ca2022c83920223f82020c019021a40548778706806f18a4a114025803201546b1401f807e12cc2369168803b1b541de95408037196c26b40198eda00944b58045008e00dc2f4920700fa01ec1c0801b003200dc020801d003e09644ab89e50cbe010c4c883e9288d010e2008d7c8083007c4ab83c90cf61ee430089e505e2223c80893b11322100484e83350ab20da201bd207003e01f403d8381003600644ab83c900820114305878513ca1f4c178893b111e40449d88991053a4c2c34b82d880330f2436a807d00fe0dd415c85cf0cbe0bc444b889512f21f9442380190c1618cc37891d70bb2175c37a86b3044e11bc1a580430d2e1a540b18037048206d403c4241808200dc6ef8df101fa16e4455877480f303dca678005000e02d48fe92aa8087010401b8df522f206d495894cf1dc201442ac8f9480330dd415c83c905e2225442387e5112e25e436a801f00f2010c020803700320114023959d01c6090479b8df31f223a6472891d70dea089c0da804b08de533a120c3750086010401b80470c32185c1208fed1d2a37bc727815f036a03dc025809119b5090630b861906ea010c02080450ba6090473e8dd11c7e3674199815f036a502a15cc045008e0ae42f4867b29c20ba215cc07b00f201f403f82b90f0a441a15cc67b29c20ae43dc84ac857301f403f87850c65006e00d8d7083430cc49d887e12ab5006e00d93150eaa0ae200dc7b100fe0e54215807d003618cc15c90e50cf60bf403f93f880371ec415c82fd0572)) (q (ReplayFast.packedGroup 6 0x380a57dc1b51b9d2b4e7a485f31ee91d965688950879748841e58afa81e7084c3b2400d81e600322cfcad30b3e2b4c2ca8ae085f70bec81f49839306449420f8f58963b3ee40d38f26823f04e408f89e0963714fc4e14b1985a651ca584cb091c7a072c7694b0dab763dfa584c1c7038a38c2492c925038e07147134995932a3c2a583c37f1d212c161d483e095e73a440d18f0a8fb716843ed497192e223d40db81cd039e38aa576c1b9037e06a473a4ae7942e2b662c78a1495af126485649f793ee36a40dd8e8c801b056c00649f7836a06dc6f040c5813e03124f7c9ef13ee37f40d28f1c93df069c0df89ee95a72b5c2cb8ad29383270475d81b51c292b461da83cf07962c1a561c159001d2abe55781bd037236a22d1c5a31c3d2abe6f381b51d1d24fe32984d490cf194c26d47e9904a24fc21947db8fb61fa454945a18b42219c2cf8597173d049e36381269503105420c8f8694ef378420f8dde935705ec78e49a5934a26ac79582691ead291e43f8e79034a36ca518cb1f186528160088003003e351420c8d0293ff0ed41e78ad093f7082c72d49f9a8ee38040da8ea686f30de45f681a317e127de0de81a91b8926b64d6842308423a4a4fac283124127be0dd8dca93d736fc0da8e6c93d3108c6f549e5810e094a4f1cdb1037a3ad24f0d027074e0f7a4efc1f50416246a16ec65505b9277684e83de93b30b1c32e49d78caa0b6a4eac11d033d273626a80c293933a7c0d18f18938b27140dd81b7037e36ca4e2d485037206f46d542c9859219724e1c17322991f4e1a287d2938306e40de8db68b4706d40dc8da2866f0cdc2d149bf851a36624dec83d0a1126e62009204936f522c2068252936b1b842a84433886600d242ac10910a905860b08b9286ff057c1bf49b382b2007a4d8c03b007e00e46d749a7a7fe49fc4d349a59356269240bc03b007a00e46d342df80060b7c5fb8ce119e6243c6504127824e205a4d7d1412099268602689a092ef03f44bb49ad9d1a107c745498f82be263a4d5c26d04ca09ac4af8f36801f00fc3b9877f09724f1c0079168934b257c4d249a9921608ec4d3c5cd0d91257e98b895e934b099c1378f32934700f42e9847126492686027804b1c49267e2588ba49337015c13a808c93334f9c91d8dc0932f392c0e58eda932b071476d495592aa157a4c9c03b26c9253e76681cd1e4524860298920929b25344a781cf039a388a4c8c0f701fe03c46d0498f82ca0564732497781e203fc724497192ee25c470c46238902188a4c4c0f701e2367a4c3c5b71eed25ce7258e9109523c2a311c10b12e51216242842d068e188c2304983862a108489249818d0a52d24bfc1c727cd2436159890c92f705640b38e6a92ef072c0e78e6892e74f246714971839a38724b6c08f267520262c7859d153900260af92a906fe1e540048809087125ae9088e4692d300fc8b44967a65a51024b2c74b0eb5258e32984d681f703ec3b1877319521dfc9f38511016d2586168948692bf257c4b0826d04be3d2a4b0c95f1e86098c7ab495f84c209bc1358f4692bb3d3412f8f5892b34a6c2154957814240824aac1d90ab521ee19a912c8a3314640dd887a92a746ecad14951a44229441d98a248a33447c28c494f9d92072c71c494d8392071c0e28e2c801b0b94006494b834a068c6dc4949838e07147174947928e2b1c1058a0c928f08040fa8a58928b392c2708f74909f099c1358f34800b11b4002484d8a2216ec427884d108e41d4aa786f29287042ca3a493f888200d249ec66705121c4424a8677127a212441f8897211a1aac8d9493d8d6a1aa4984493ba0c246ca2f2c7570bc924e6412903284831b1c120485d823a483a11ac05310b9086e10d8234926f11cc5d549358d821522499c6530c961422498c05908fe2dc2497c10b09024fda496c167173124ae41293c29253468c8fd49278dca4612492ce3303963b0a490c105011905ee0bd8a172a7a2b2a0bdc17b178a29aa0bdc17b030a2a4a48fcf990b723e5a48ec573139e4f040ce855f0b5656fa48bc05500ae0db2489c05704f202321ddc53925e10e2e0c183bb28ae0e2a485c21d047523d648581b711e924466ff81b51d490d061a0911b1fd9243e15b890d8ba6240a0f9c3bf03e51c8601f803d0072375a324ced1039638ea0f9c28d0cd207ca323c30122461972068cff320ea060c32485830c8e034231bc6370d561c842c0490b96ce3a72428c3f9030a2142484c33107620e22481cb0d041628c247fc26d0ee923f6364854911f710d400148f5837636b2476c88f232522ee34282a307fa095c8fc90a728c60294189489f879a0a34729489d88de10f2436c3ed20ca3fd48fd47978cf61d5434e444b88961b8c2a647238b6a059c9ed46498b2250da31fc3bd0c9118ee31f863b2a511ace53683c115551a0e2e386db0d91185e28086e91436082c572439183ee1d0c3a2884123d1004e094854c801b097c9508789019e002c0068012871b03bca56878c83ef07dc45388990b1e47921c2c47b070907de0fb8391071a229c34141f78c2e0e344539093168a42940fb468391da1d1230bc8a723990e461c688a723e60e448498be50e8a19d433987968723229c8f988990b1e1c8a1c6c8a70e8a19d4852832708f247cc849820b11e90e2e0c1838a864f227c1c68731075e) (q (ReplayFast.packedGroup 6 0x56aa1dfc49303e60efc2c34c2d95f644445ac49818ce60ed424a81830a411aa614983f724b1161e35485869127380c0d28f1e8a1719f4a3a93d70a151ade4c0814e8a43473cae08cb680f351241f680791126415c29045878d6a1abc35b8c2d0b0d165e1e7859699d71b949044ce9876a52a2671c841113248022cbc59717a11f3e2df87ce99c31b4497a45218a42526a009c0130695336e19a83a68e831b543a04cd788921b8ca2d4cd5a8d20dba618c1e927ae252a58ac371162930b638b956885570bc4155866712052dce1698b73185a30c2668c3df0a3123ee1ec8a59145e54248fc8a4489ab1c6458c80c105a6169487280a30d3631bc47d84d4999b13442d348f593ee106c47a4b3d86460f6a592cb25167917b680385ed0d1a0b22592d4f31649332e33f83230d45332675481a31e3d330643f87310a3126b64d681a3162132fe1ec873a996f0fb47218744996b1694a444cb38caa525a658ce03037a3ee2657d59102124b949384c75a1024d5a00ec3e9003924467098731195e244259fcb3f18ea3ee2657c1bb036e36d25c7cf1f164e06a475485391f710956a3282548caf1f6c7bd450b8cae142a59ecb3d07d22e3a655c83d0865328648b8bac993f071c93344a18076463c2504c9184c209ac7a4497d8d7e25f42a74963800610d44b14c858d7e1b1c47e4c8384d609b47c548e7922e239c5d64c81800610d44334c5f8d7e1c2a5edd08520992e3632786a08a0b14149d24b69aa4e1a82328c6510d41063608a818d295525864b082d1005650ba20acbdb1ed610547b64a7794ee07240e28eee94ef3c840e68eca93d329dc21089e896232c44782841f1e052c4621094ca929f3bc44a74b0395d2165c56f4afda32a00d21fdc3fb18bd0f4e57e8b1107a62c0a57ecb69169e0f0457e4b1196220ee45c64c7f84de4a6263dc10b257645f494a4c778d7a1c2a0dfc1bb037e385a63acb3f036e3af2639c10b24e131c61fd8fef047931beabf92e898cb4e3c1fc83fb14792c3e3338b0e98c31b445114c5f8d9a4772511c6e514461bc262cd2ef265e1a8262bd37d013e4daa62ac33107625302628cc5118a930d661a950a913f199c44f4c559f6a16e47d848cd919a1c12296c52d0a560232629c08924c131462da85b71f5d310614d8034987f1d6c7dc4c3d83ea2b7a61dd2df153d30d61db83b116d130ce50c8a1d0c1a286a618c64f0d45268e00189a3003e32ba03fc07f0fd126de27c80c72576028c28546818b5a53840a98681136d0bee17d90ed0d4530b61669295130930ae1ba86d10341309e529858d14ad196e53f858d1531136e94a86a28553196c15495bd09b614b48104c2189b2307e347865c983b000c25c84b1180d27c632589f10d39306e0a9840906d9306637283ed0662552c7f14c17a5c63fd48f943d1866a0f441b4451b820e146a60acac715d22b8c5d88ae4980b19ec3514c0382ea431a1e8c17517062dfc40a83d098030d1ca74904e97eb52cc16c829f08652fce76281cb1c692fb624584870d412f9e5f381cd038a3c925f3cecf03923bca5f2c48727d92f86001847108ca35b21bcc0230042014c02a819906f22c4c45940478b1e011a5efc3290656023212ac25506d118de39486370e4d2f662c78bd0808f51241f68391239e22842c08767008d2f5e33c86250d411f3e3fb865f0f9e225a5e8d07720f21c9a587c65f12050ae644b82b9161d0b0e5fc8bf117da2fcc1618bf4979f56e41b645d18ba23a6a073c49d01cd2f261ba8ac6978f15c42ba93c8978b1e7c9b84bc38cae135a5dfc42908ca11523e9ce6f1dc23bd476a8ed708da1f4a599cb331d21252640784548c9325243244bbd9c1a06d47594ba382322e8a5ddc121241d2ee6723878f176f1e6c5f04bad91560da227ac94d09ee13d42b0433b8d8e0cea362c6c10d8921462c788509747056425647038e0650124bdc15f12f514362e4850c8c5b0974a1242338c5a08ca5cfc49f2a652e6e0ae9578842f03dc10b48818e3a22025ccc1a9034a302a5cbcb75033508261f7820896e702845b94b9187d6565259ad0e527ad2cbe04b925c965b1afc39a459b8b362cbc2ca8b348b37166c2c88b2c83df07a42aa81ee964354fc1ed40df81be2c847b64b8ba09a0b624d2c71907b226925c3c12520c52cae329864b0a152696595819e92bf257c4d24b7b8d82418a5bcd28920c52dd638e91bc96ab16dc5aa4b7396464082362c6c50d8e270a5b8c059006a10b42a84b6f8dc64b3a002c0f700092d9e3fe896f27ae13e424c953e8a0f52cc16c86510a0d0d9e45583668643057c097431f86420c7c0464b6580aa07ac4594aed96ca2d9c57681a71cf12d9e0db8b6596ca2bb47514b6595da068c78e4b5f947e4b9c52249e393c606d40dc8e0e846708cca114b5da08a0da25acd0b51c2e069479349d5813e275259fc1b9167d2d5e93881ea95f741fca77494b92962bec73d4b4b96961b841ef4b4b8e6a0f7a5a4c26704c23ca24c4c0fd13112d160dd81b71b7114261a393c30a112d0e76d81cd1ed92cfe0df8ea896773b6c59ccf451d212cce0da8de89657035c9424b299c2206d475b4b1f963e3af40d48e7a964f068c0db8f1e96470b3432e4ad395a63dfa590c4191eb12c4e5898b96948f36340d48c9c90ff21fc52381a9037a369258fc1a303723c9a0d5c1ab035a) (ReplayFast.packedGroup 6 0x108c7c346fd899251fa263c4c713891a36888902b0dba25542a4870b0c4a413a345c1bd0372366a326c68f0af118c634780630af34a544a1451f801a1a044f78aed139e131c2d5875b0b421b742b985490abe133c5eb904e898f273c12540e7a55e136442183ac801b039c006851f0b4e1cc439687190a02054c0b185611aae1df42ae84c708fa14b4230867d2632369a296c5c90cf2369a28fc0e7001a0abc2d386e10e321d640ef8d230a02058c26386810b5607649fd88f502c614e4813811d20560e54044819f06da11840559040898f027ca2a8c571185092e0ce875a801b003407385a7098e16ac07385a70e321cb4398824b001a1a046608539072a56fc824915513d1092e00680e70496169c263cd571981092e280815301ce169c38c86e1055e16ac00685190a72150c8a08277171a1944350850d0c9619fc824914d22aa021c12981e713121c645b48d5f0d4235644d483cb0c961c84a388d6b1b0e4f546418167049509de6298063229909660d381bb1b8500366bf800d0d2a1a3407393d70b4e1cb40a981eb0b5609dc12c841d8e0626b213bc719018e035ca3a801581024532006c15301ce169c396871927ae07ac2d584c7001a1a3c085956d12fa51d2006c15303d21404396871903861a8432586c927aa0d7c13b8d4f001a00540d18d66801b399c7448e1b001a3a3213bcc4f083a09da263c719018e150c06b9141229a021c62989a7294109de0db8d6284b31dec600855e81cf054c073869504ee258c12c868d0d02131c38c872d1b4d131e34a875b0c4a1bf4317819d0b56147c4aa425981ce1a54346868104ee258c12c89cf0a7214b42d2875b033a150c2af85ab275e135a12cc6811982146412c83e507be131c819452d81ce09dc34085a50d2a1d6c03786fd0c5e06742af85ab0a3f413c89084d684ef039c340827702a6134c2d285010eb609641ef8c130c4a1bf40ce855f0b5650846ce802d00622e0409c95190a3d09de2d284d301ce1a5434684a50d02070c3ad82590dd601bc60986310dfa18bc37f868b139e355c2af85ab2b7e36742308239005a00c409c8081204224e41ef8b53204a0a6498f857911162c4212cd39f0eb5039e34080e704ee0964326852d099a36d2296cda51b66235a12cc4d109a61944350867f0cf236bc2698731227e41349e6808304b21404acc42779b62039c13b89cf198214641f283df226a0a745c542779b62039c02b86810b4a1d6c2b986dd0abe1c2c13b8db31b4a4e7c0b8852c9b6754542668f55209d36c62688db081cf054c0734cd199823342073c0e70cfe36cc3504db58ae64e7c36e902b0e15039e0738db38a56133487b95150c9a15cc9cf86dd0abe1c2c8ab84608c9b1a0491540e7a1ee5454073864d1b4a413c46bc53512a9193607386a10d02134c6d7872d0a02027c325864d2932058c01188c281cf1a8487b95151b6607a498f80e72586235a6d9c6a10c9619343408db11b4a150c66085190eb60f7c1c98eaa9b631a0435084d30b4a36be325864d0eb64e7c36e8573278205c43854dad8612552427c46bd80b6153c35e80a09b5711dc2378fa8989f00540d38e7091bf4d6446f8c4f027d36a638e94ea9b4f1404a4b4da5971a135a6d1c3c72a2d36868d68034973701345cd48d791ae156a6cfc12d0d91365639789a507b535c694294989ab336546b88fcf08e23f224e4cd59139136562398d9498933c040d28ddc81cf413c07384d7010a44825ffcbff036a31226b5cd6b1e353676019802f08c2022409c40e7a9c6039c26b4d9982a606726cac46d08ea3f326b8c46f08ee3f2a2bccd711ec515de2bc85770119361e026804b1c55361678b81a31d3935fe3988aff8a020f7a0f6c1531afe07b2241c48315fd360e239846d1f4d36060b3815f1d4135fe0a9840929e906560c981949afb32340d28bfe8bff07640ef85ab0a020db4aef8395292e058c2ff846096233e0c7728f61162239520a6d59903b2077c2d5836d122e0534828949705f209d41298825015641041ca4d5b84da25ec6ad8477217e1e840a18e67036a36f26b8cf851dce395c0068f509ad706946fd4d679d8e38dc0068efe9ac7069c7394bc392c62f0c8244d6182a607a2485c90b043a516a6afcd5f034e06ec6e34d5f9bf2069478c4d5d8b7224da6adcea1036a37ea588c00d1e9d27a64f48b109ab3069c0db8e76910315cc4aa8195832a22025a9c3c716a5355e4e78d518a7215726a7cf0d03463a4a6a6ce1b034638da1e5c3b507951a0661b840d02a6103c2d694ff02a616b4041855d0d021c0482c4d498a86135a19bc9cf0a8a150c1b4801b066d08de08482372581351e5c189cf02e241146774d4587be0f941d38e630d8e0cf449c4d438cfe471a5a9c3b5079e2d4a4f4c1a513d1348e03a80730702245a68ecb4b0e7134261468717293901063ac86790081254e24a89529a0f0fdc99a956081a3164406840e181c210248754d03a19a077c90c4d0187ca3daa67fc179297505360b18917033e05345d64cfd991a34ac0d285b917fe13446924cf7a5ca5152063c0c72b02032266bc02b19ad33c667881b9035239ca678cf131d2d33be1b7836916fe2052676c87f072e381a4dbc67d09f23a044db486b8dba1c2a357c289092a1c5435786b10d6a21acaa246af892a1c548469503107e1abc81d4587878e)))) (q (q (ReplayFast.packedGroup 6 0x2bca016c14d09b20f6c06b85ab0b5a1c64006843f072a00b409c810b08f600c45b941398d4a1a8c23f80318cf21182016c02d006204e404090e5018513660a6800d262905360a9814c838303fc996414d801a3bf40e0814d15fe003426c41c1801a21cc0e08501001a06ba0e0cd51029b003477e814d0a0200341ef8b53044e33240ef8602829b05340d9c00d10e614040d7c3df16a630fc0de81a91c06275478f414d801a21cc29c85450a8614042d385ed001a070c1ef8b531a7e3bb47db8fab1a8211bc0a688931e3e33348948baa835b06bc0d681b3038239ea301cb87293106be78f8ea9035e3ee22ffcb53199117b657f85ec821f00347cb8f150352070c4e78ee1021e3e6448f89368bdb00344c14577a81e089a285cba31e3d089e5a2822689b33afc0db8fba898f069c73d444b88921b8c2a741ad9d7a3c9c0d68fb8887f1c6429f8539165a270a187ce9103723dea138c0a1164610c401a410f801a14e46c6810e84972b4444941edaada14bc240877a821f363c58d8b1e81cf4394063400d801a043c073868103d907be3808c0283db0a040a981ed20b215720f6c7590495043e08780e7001a1a4434081ed02a61404aef81ef04e207ec1ef94011b2907be0a9810f01ce00340849415065215742b08575119107b60a980e7033a043c00686910d021d6c38c872d0a15043e08780e7001a054caef81ed13de21fc0fd844a83db039c0a981eb03da0c3c9eb8aed2b0a14f42ae410f801a1a5c3488681021e140466881532bbe065438c843e832b0424263410f9aae039e006869103de0654073810f138a07ec28083df07b655f46ca410f801a039c2d581950d0240ac346902722221d6c37080890e3217fa073c1ef032a21fc0ca81ef021e16ac00686970d361a4434089cf13de54c40f480e70aee047c0b884d88aef4e6c0fd89cf0d2e1a44397857707b6398c1d6942f0d8a3ac42af83470a9115de19180d72265039e0fd8c8101ce2cf489944d98eb60f7c2b994b9074d06562d5800d09b20a042bb81950e321d643968b7f20b2140429681630a3f11844aa41958aee003426c81ef0a3e1a4434092530eb6016c36e939f12aa06545a983df17fe525a2bbc00d09b207bc28f810f0d2254c428c8cc11a8a0aba28fc69b22aa05c42a28543218e1d645e185a689b3003434b86910d0210fc38c872d09b20764285d5df1b4d1366340800d0d2e10fc0f78cc1139e1a040068697087e1cc438c81ef021e16ac34881e9179e50f49b5913283df043c2d5800d0d02142c0f7815303d240ac6578691282a042493884d906661d6a26cc4d90e32035c11b44d9a4a61d6c36e930083df1364006810f03de147cac88b7b0e75147e00685ab0a16043c6b041ef89b200342d5850b0212043c34b86810eb607bc0ec94150652147c48b85768a3f52e41b441ef801a1a5c34881ef03d231dc62f89cf1e0e2bb2285c627263d136600686910d0213642d28719021251cc06b947489b31a5c21fc50b0eb5043e00681df0a02043c21f851f07be13644f7451f8eb20ad466044d9887e043c1a9850103be003434d85a712ca2d4c1ef89630df235f4364443f801a043c140840903be0424a4082d3087e2bb48aa8171272e008c01493cb218e15dc85580c2887f1024006810f02125204348843f0e32035c263443f801a1024087810929020b4c168835306b214040f281df0d2e1a6c34081c324a6169c4b28b53017e13647048003198a34e421f8ca689b333f412ccc8d18da34ac49b8d24821f14040f281df001a1a5c34895df09b2043c4f7887f0a3e07ec1ed8b1b0e5e0b3c1629049229a179c04480730a921624495410f801a1a6c0f384d913220794aef850103be1a5c0e1810f0e321cc43968cc11abe270c8a6808702aa150c3649007134e3564390835f134209646b585ed028636f40d28ec68bdb1e94416867084b3070c12c8da30bda42fc3d081430376069c6dd45ed84c216e462444d9801a0794aef86970d22136428f87191e0e3f6228fc00d0d2e043a285c57310d51366084850b021f1364087450b8e32131a26cc57312c9131e11b9474821f21ac4b2400d821e14040a9800d03f60f6c1ef80d7061e2444225cb1b0ab90c3e28083df07b6035c0fd82cd0c9a0c3c04f8d94861f054c0f681eb205e036428542719fb2131a128c5fd170100360068fd9021e054c340824a821f14040a9800d0a3e1c643ac825103ba077c0b195991a460c3c7ec872f07b6365429680d721d602b40558c1f09b20b64087860317b6426c1b6827116fe17b443c844a8c0740ac4f29026861f1404006809f1b2a3f62128c51f0eb21c642d58153001a1a0430181e904a221fc6a38b5d20c60db40408173126a0e54216830f01b63282128c7591a461c649eb84f9013a4c7c06b82990cfe36b4128881d0c9a1a84a3d93af104a239c6a3878a8c07147c38c85ab0a02003434081e70e161cbc1ed80d70c6221fc58d914d11fa1524039839506be10b4461904f1ebe19e4301862118b118c628f85010e160f6c06b872f0e324f54340800d02a616ac28f871903ce1c2c397850107b6035c3188f09084633c2326c7190c9918c61668b1b229a18c42a48073072a10b44618f5f18011c2e28f800d1fb1147e2d5800d0d021d6c28f868d0665147e28083df16a6003428f8aed1a623d9469793c102e2) (ReplayFast.packedGroup 6 0x22d214dc00d08221a32138c681087d064e09f89cf03e21a040068b530326096438d92c704e225943a4894d1a8e00b420e819501424b1c87589cf16360be42a184d125821a8414d836d04a2239a20eca811f3d0be62d394751e3a042c628817a84e3064c006868103e204fc4e78b5304b21c6c9638f1f09b22e3c0bd85a709a244a212cc75b0b62350478f8eed09be4b1c9bd8e5883272d4c09f89cf03e21a040068d7d13de14e42d38545085e259412c943d04ee189c2af8f5f1a460be422e8bac827f07c4340936f027e09c43aa813f03e21a040068aed04e21cb42d8851f0a321c6457680a10dee31d40068b6725ca51d4042841d0326153a20ecaed0a6a069e3648b9f115504fe0f88681001a2bb42c58519055a2d4c0fd85a70e36134426984cb258e27246a6804b01ea131c4b287491b0a276409f88df034e1a84173841d1b02360c3ef82651df6068c73f442f8d0207c421f427183e21a0426342538cf651d4085932883f71d6c26341f187be094c397873101ae07ec340800d0eaa147c2d8842f139e270c2a481f10ba209c20f8c00d03e216c2138c17d0b1241242af86c9107a10b41388f5b1155174600683df04a61d5435e442f801a0f7c12987550b62147c39880d703f61a0443f89b50bfe2c8c0508c75085e22aa13bc1712299094e34883df01ae07ec00682530ba21a92129c3df1696169413b8b4b0d22273c1ef80d703f61a040068253180a0ca419185d5247a150c584820b056300340bd84e517922b546e18f1109663c3a129c27716961a4429c89cf001a147c2d886a305620ca4191923d0822094a13bc3df16961694362867b16961a4429c83df0e66035c0fd827709da0b141ef8b4b0d22150c362867b03f6035c399853904ee13b41649099053613c437c4277939e09da37cd14d209201cc5fa46c596961a4429c89cf001a1af60d785b08d230f7c06b81fb001a1a4416986a5859a147c2bc86a28d231a044a5468d9a46230a340c00d033519c634882c4898f332459384c68cb33b1c0e58e368c9b07340e48ec68c633b8c0e28f168c4f03acac080e88c0713444c245ff8dc2367a0d3c5ff034e06dc73845ffa0163a322f6c083010e4d422e8c2d301ce0f8a2cecd6b0376069c6e44591a20a16c2296c2590b4d10fe21f88928a3f19ec33e85b08a1b32540d28c088a1340d423044f380b64b0226ccb09005a2c72180cfa3131a030a17cc253010e2d72158c45f0abd0966a7285432671092e180860083e3140c2af41af89e2157a0c9c5090886230a0b1c00d03362b4463d8c51135502ae01491550d7900b658185910b3a2b82006c1af001a04e461680ab005a04e4006819302c506ce37292290de506be09c8539001a14040a9802d015604e40b181930e321b844a5822707b6035c4d293d503e1064e0a98573170643949eb8b5682c704e42b9800d0a020f7c0b18b3f0366058e016850116a60f7c09c8175070209f40068b83180614e42798537199249449e694070cb232ca09cd0090157140409c802d205602ac00683db044e00b40c980ab07960f6c09c8163001a494404f8071115613620c9c139005a40ac055800d17060f6c928822682731404055800d02720f6c98a4139815604e400683e3049504e6280800d015604e42808193015600341f18ad11991064e055802d001a070c4e7915502e2039c15880292042042c1c085730582247438e83e315a244a412c40ab801a064c05585ad0b5606bc016902b05f1064e28680ab035e00b4815800d044e0f7c0c98881273d143605581af001a143438c8d0301ae1b646b8450d8a0202ac0d7802d001a52641ef8b53024a136669f8d411d5e0b02055c52d001a00b40d7902b0a021364279816317062dfc0ef8d230b562bec39989a5015a02ac43c850d0a3d14b6006802d035e40ac26c822689e70f7c11344d9835e00b4280816317062dfc0ef8d2303b240ac2d585ad001a027c93888ab19de05d41ca8461218a43941ef8b53167e3e94a07912916490be62b986d90e0a43949cf8275890a0e520d7c1530a0206bc13a80d70e3200b400690e50dc24f546184275801a0f7c2ff41af805a05c40d7871901ae1b848a641af805a05c4280800d07be2d4c0d782c11a8224720d7c50116a60f7c01681710b5a00340d78d411a7e09562a2914c83b70224319414d858218949cf8573203500b6296802d02a60be426c8501029a1c6400686e10ac234742ae81630a6a09540ed827501ae1cdc4d294970d92027c2798b2913222ef415685d1044e263c0e181db06be0d8c2f682cf08462cca2f6cb4912ce1f4a296c02d02a60be4280814d0e321b842b0855d02c611f4296846089b344442ae42f9801a054c016814d03d62cd40068b591aae252a13ac14d001a09d467b822684eb0e5c1ed40318db2442a016c00d1dfa00b401881df0f4609d483186c102a6577c0a6871905f2369a018c501029a003401883db079604e44494031805a14042d585ad001a1364018820b09ca0dd45ad8b4f16d626045b044d9829a0034169931485f30be42968252887f069c0dd8dce82730f6c1e580e7199100b6280802c806300c478a410f80c64cda016c02d09b216ac0a68719001a0f6c06b80df03be2d644a58733229a022404090e50a5e3e740874031834a37d2016c50109b200b40ef8b78805b00340168f3d0846)) (q (ReplayFast.packedGroup 6 0x2e600a80890c96478400d8089015a035c35f8735108a00345b3864b0b9a1a8c34e89f1018201dc23f8029137a16c2056c3e50112192c32a86c70b8e172400d80150e3a0b4c16a80ad01721d2c1d389d106f6058ca0785a70d4213cc25282230aa62fb44c7863304b628120b1c0890036005436383a706f6000c21a86530b92173404f89b902c62e0c875941f139902e600d8089002a0b4c16a80ad0c964782056c00d0c961d6c351869f04462ddc4a380872b92409c2f684d1148d022605681950112006c00a80b90326031c576872d066a21ec1d540c7a5ca031a0c9c0e7098d02e600a8089289602b60ca8015017202b40c98014815b00540ca801b001a02b41ec871d0e5e07ec2d8902f07321b220fdc71d03f502b60068195002a0f6400d871d015a07ee28f94c4832b022400a819523fe00340ca8089003600540fd89cf2896120c12c41bf992225720cac01b07ca08dc0ca8089002a06fc26590330e92477a11bc01500361c7400681bf0eb602b605685b0837f169c0cac1950112005400d871d001a4b1c8ff800d15da273c3ad84d8832b022400a81bf002a02248ef808907ca006c00a871d001a4b1c0ca8f5f05a60c042d84195803600540448195037f259466d4195801a1c7496383e505a6003458f89cf0bda2c2491e859f1ef6108c7cd41938112477a092c5532aa102b633e8f0713190226006801500360224056920f281e1c7428f81950d461cb494240ad81123f64044801b002a1c741ce959107b25154056867b0eaa136a056c01b002a02241ec871d073a5154817800d0b610226006801b0112483c09085a70996005438e851f258240cc8be83a117064812044c089001a006c04f8015032625943ad867b015a49445c190a1137102b68199187024a02b20c9c089001a006c42e8b3e8113006c0448015073a1c740068193037e1d6c33d947b10ba152a0dfc0150e3a02241ce902f072e00342c84193802a0e5c2aa83d08113006c9388b83002a0e5c1cd800d013e42841b4401b802a1c7400d80890d8e19541d683ab0802064c3ad8731034d064e60881a5193904fe37292148113006c00a8089027e1d543a58cda827f022498580148113006c09f89ef002a02243ad872d200104fe00a80890eb602e63979000811300342d8801b12962d6400a8d4b0a59010e5f981c7038a38a200dc01b0c96010c98c89cf204e40ac8888089010e018c35d95df0d41010e02180150e3a006c0d387310172273c81391110112018c4f840b9802a1c7400d81a700861cc45a84043802a006c36386bf00864dac8f7848312ca34fa021c00d002a1c7400d81a7000610d42d394e50b62258ca0f86550b92173435f839707ca1644875869b05b2272c5ed80428037006c05c81bf0e5a00348388e05002a1c7428f94011185006e09f80b9001a005438e85a7037e25943ad87492802066419e8121023a4a148c383a50a6e1504241801b13621a6ca0f869513ee26240c989f8837f04fc0068015037e089c08e926f1ff106fe05c813f002a1c741cf82270a8a1b220b1ccd506d104fe09f8d4b002904fe05c85a7002a0e6c1ce83af001a162c0bc871d0a3e40bc6d485b1091e1fb4365820b18961c9c44788390b0a30f205cc0b91fb202e44e2902b139e00544dc875b026f06fc65840ad815a066205cc015072e02e443280b9002a0e6c006871d1c0a452428f85b11b5220f408e85fe817300541cb839b073a003438e83e5055a08dc33d8da9280206640888121023a33b40b185911fae1fb425282710d3612bc167869713c6264409b813f102e2704016847513d626e40f7897b027a10dc3ce8269197a02e46ec4271a2920ab455782d924f61a844e0941f04da04dc09f898905ce00b418e89eb29be2f143ee4163802a1c7411b867b280200340cc811d072e0e741d781792672180409f820b02c508de00a839d001a1c743ad8afb023a409c0399149116a16c20f8c003011a420c0aa9349035f007c4d18d6c834f437464241939b0e25c46ad416395be2b545748741158d04fe09b81cf1c0d04de34585a2802b0034340813f07960f6c0c980150e3204fc09b83db001a147c97294c4802b04dc09f83db07961a04006851f035e25943ad871b03e2273c58d81a7005a02840b190210a8a00520f8caed0b4e4b0411b917d170626b20d7c00d0a3e04dc09f83db07961a040d789cf04b21c6c0508c7b0c3d06be57681fb108a169c38d82370d4504de0f882710d0204fc1ed89ef0e5a14641e58d7d229a04fc1ed868103e200344f78271035e357c28c854325ca1d542d8851f079635f40398081026e0a6c88c86012006140c05382a108650a6e1ed851902e227bc29c859d079616e40068519139e05ec32c82b0835f003409f83db0d0214644f781f104e21d542d88539139e06ba138c13f07b609c20f8c13f07b60034340851913de14e42ce89cf079635f428f85a70a5a15142a185b104ee1fb42af890b00b21c8421f8965034e0cdc0b3869b0d2a146c4c4895f1b56361c85f91f10f42050c76e86ed1dd5069e3268630827f1a0400681f1027e035c5a981939916082c0bd413f8536003420e81930eaa16c463a813f0e32147c05081f11fb21b842a181a6883b064c0f8931485371a040f8800d13de04fc2a18193085e1cb438c8755287a16c45cf829b05f300ac0108029053e) (q (ReplayFast.packedGroup 6 0x4d740938863011e2f9418184a50ede32f405b844e85cf192c32a83e505b2085666686a08033018c00a82e70aa6192c32a81750736115c4b2875b17da1a842aa801900221a1c2d693030616169c876831d094a066c11e8215134651721d0c06300b6122c35d82790b92171c2aa93bd24b50dee9c4837b19c90e7e9b4839e8447018c111439f988e322c2548c24873b000c6bc8005181d0df64ff8a1f076e283a181c25b06064c0a180c0031af63044180800486a319542e382d915ba240a19bc003194e174c69c43279a7e107c687432584ce264a16ec2dd0006171c69f8d971822243c65d42e78c961a7a138c00308ca11b46b2421582be056461c41d58b8e17340ea41d3800610d42e38051290623a20c9c011041a268a087c2d5108902ae0af81651885018e2b986c300c6317c055805b031e08540878c84831f021c813410f80b602ac03186bf0e121d6400184350ca6274413840ab8d8632140318c5f0d7e1c2434b80aa81cf043c5a68cac8183273caef40ab8156018c5b640ab80c60c9435f80630e12317c34b80aa8177046425640ab8d7e018c384873107ca039c008806318be4cf409c865505b202ec97b860b191e1afc38480e701564de439883af000600fc32a86c70b9208041ef8383075a0f9c3a5824f0182063c3d5877300a248b447740c18b16000c2e48391064e169c4508841094a1d9c00f8637245a2ac205dc6bf00c61c24398805b00c6323c05588e10b8e2a7c55286d30cbe172455089cf075e000c01f86c7028e070c58984ab07be25bc8fb824e80c7016c05d89cf00c502ee02d902b0d863214060805b139602ac00185c703261bfc0e9938101764da416e816ba6aa243c1be40bb81ce272c0b88003007e1b1c2e485cd139e1cc44f083e5066e00446738871055a444c0b580ba83a7064c3ac80ab0182016c0c982e70caa1b1c1d581d285cf05c41b886c70b8e0ebc39889e1153e2a9419b83e7062a0d420c9c0ab01824cdc0c986550d8e0eac35f873703a7272c16e8003086a194c26b8a7907a6256a0c9d337000610d432980c109ae016c4e580ab0b8e296453c8a9f137608a451780d705cd03060c986ff00b6195436380c10756074c063c0d7018d074e00880e7139602ac00185c703a64da49aa837d0ba62aac1db8a6c83a702ac37585c70b922a9454f88e1154230d4001803f1a52074c69c86112205030602d9155005203020c9c05b266e1afc0c981710156238c466439988420e621cdc003086a1b0c2e386bf04fa269a1ccc0030b8e2ff4653890d1a710e5e03b80710a5d0dee9c484211a290cde32a89cb17b90c7632a86c7075a0f7a05dc76f197a000c9c180bb19250c0665d825d19b108ae16e8003086a194c26b85c712b6329c53d8a53045228a20e9c1671a51064e32581090d4504e6180898b04ca328a087c051009630a2073c00308da11bc6b940e3800610d408e8539127e42f2055c57300b6038c05581d3021e317c19280e6821f016c81580ab8156038c18e40ab81c6016c055877d25e502ae071805b0d7e02ac3848c5f0d2a1574469809d01cf156c59595be815701a411580ab01c64bdc09c86550d8e0eac0bd8c98815701a400184350c9602ac37b80c1818227ca071c05b0d7e038c4e880e70e1201a43ac85a7064a258a073c05b2056038e071832501c6039c0c986bf0e12342c398829a81cf1b0c64280e30d7e1c2402d83370d7e038c3848c5f0d2a039c09c86550d8e0eac1cb8b5326d205ea073c1390b161afc071870918be016c32a86c70b92172c4e783df075a0f9c3a5824f0c5e039c45087430abe11842818b130c2d039e3b389472352312a071c05b0caa1b1c2e4837102e2272c0738069021e342c1d789cf0e620f7c1f2800d22aa278416c802907ce1d2c18a824f06460cac0718b130c2e3f743a1410f81ce016c087833781ae1cc4063410f999a04e407386ff0caa1b1c02d810f0756272c1cb80030b8e273c5a98c6b194e4da469c81c527d5043e00184350c960f9405582d30dee1a82073c05b01ce342c8aa8111139e000c286846f0d7e1c14142860b02e210d432a86c70b920b9c06b90e507b60eb420083e7049e018c0878d1112ea57545d342e78d7e1c141429155004605c417383e50d320cdc96640e78d86321409c805b02e21afc382839901ce0dea1ccc4d102164d5c25e40e781ae039a1bdd33700b61954363837b075605ec1cbc6550d8e0eac64589fb0786312a1bdc6bf0e0a05c436383df13c20f948fc8401066e25bc49889330b610cde3259328863b32640d28c0c8603262c66e42e790d20f920b5c04f009a318a00dc16b00aa194c5ef801b0a56169a158c8d3017e169a14dc003086a194c138c4d70b4d096616988448173192c05c869e846f01dc03a86ba83f72c5c92d419598ba068c0da8c9d2b2230420c9cb99192e06f45f8416382b2059463340b993fa1a8a056caeb07da2b2a044c1df23210216029917f0a061fa200dcd490b4d005600a801b011217242e386c70caa192c05683ab017250549289467010a020c31986a08173022432a86c7002a02b41d2801b01ae259436386550756274469f81b718b902b604486550d8e006c00a80ad01ae02e43988163075a1d2c05680b90e62022400d80d7001a000c21a864b0b62561458c80c925762bd43504163800610d4a2a9467127d) (ReplayFast.packedGroup 6 0x4b40b980b71b1611c4060893f10ce121c08592f3011a325c12d80c718f201340ac91431745031e00285551b1103060028019025a05cc0608487023e038c063411f800a1a6c6c640c7800a006405b8d8b018e272c8a340e3821617b404640c7800a000c21a953906a103060028019025a00146ba80b71b16018c00185c70b9203046c485531ad2031c28884b318164f5c0d7893315162a343068a88818f000c21480051aea362c23880110c9610e435087cd100e209c3bf851d09be1384617894127ae325c37a8c0a818300146ba8d8b0006192c06a86a1017212cc60580e3163212fa05cc06309ca171c2e48ba50c1a2e9a05bc00500c6171c2e4892309164ef48a3406980c62df202dca4900c629fa00dc4b10a4500660348005800a01c4010877d0036035c02d85390b4a40841bc81af0b5655b400c405b9a76001200dc0050efa06bc002858b00c6171c2e4890111f223ac4788d3b0d9a4604373860d0ac64c1200cc05300b224cc03182370b8e172447c88eb11e223543068a30800b006c00280c10036031c002c01b0032016c0029319016e035c2ee80b92072018c2e385c914b6297452f8a25066e18340ed40b98d7e047c39b40b78036006400280b70d360a6a05bc05b03e1001605b800507ca1cc46c940b78036558c05b8019000610d42e3805b01721a6c0ca85bd2b92296a05cc0d7053502de00d812701ae0a6c00cc01b0b8e173491280b700b6018c00184350b9202e4a0a884509f24dbc5a381392072296c52e8a5f118a183400c4139a6de195436383ab00c60a0482c8951073d02e6002801b0b8e173491280b700b6018c32580d7199a1a743ad811f207256944a340b78036192c169884500b61a7439883e480b7018c491805a803719542e380b9003604e416d823b016d04e605c864b027208ec06b82148273006c05c864b0caa0b5c42286a081ab018c9b040b9803607ea055c06315e9006e031800501721cc43ad864b13b9006669c8d0d1972316c64d80110156099c250400581aa006435f8139044606bc00c813902de14e4002816b02aa177429c81550b8e1734912801b2bbd05ae00c816f018f05c4063413982de006406080d50d7e04e439b801901ae17740d7816f000a000c2e38371031e1d541278539044a05ac9b4422580c6171c2e484e5153e2a8491786cf0cda288a0b5c16b270104e60b78019018200140d78b4102de04e406a801900c6272c0b8828112ca1d6c115811b044a54d449088548457195436383ab00c6171c2e485cd06de3b045a6876529ba2c4c6198d38844b000c21a85390ab21232111c69b0e6d076e65c82b7181d05be0b780190d3605bc00c80d503b507c692782dc81cf043407341db821a016c2438887064d05be00c80d5035e00140318003086a171c2e4816f01ae17740ed896303e240e40558a5f14b62974529860d268e26ec133839c83e31774031828117060cb47f7822a83b7035c0c7d2e528e505be00c80d5000a171c2e6816f244a0a6a0b7c003086a489c0d780630b8e17240b79039118a297c52d8a5d0c1a00440558c5b19720c94686416f9682047e0f7805a81ab00640318015000a035415a811f0a72558c0aac69b00c6000c21a85c7268a16f455440d58032018c08f80d501120434363805b0aea15546774127821a016c073c487110d035606a8019023e096436386c30d7e016c2d28be50aaa218a06ac3e5023e0064002810d01aa558c1918329189a039c2d3941f094a14ac00881f081cf001400c956300c600541918c4d023e0964aed8329055a03545f080e7000600fc02d87eb02aa05bc0ba8011024e0b0c4b6876e823f0014325811f0e621a7208fc0050032047c14d80630c961954ac8869d12ca2c1208fc01905a60a6a002c01900c61a5c002869912461afc39b933700c613942e385c9002a296454f8aa117622a92063c063218d001600c80630d32171c34b8923000610d400a9563266e2a7c00280d709aa16945178a79137608a452c40058032018c49180150d32171c34b933700b60ad46478a9f075e182c18a858b00062a9432f87f7112e25e43ea85d9018e28bc112811f057e00146bd411f8b8e2a7c32f806309ca1904144828d1ece29145359089049d031eab186990d2e0b4caed83008033047c00c80c701ae063c4228b6d0b8e272c05b418f80322c02063c64b13a5006600c80630b92171c063818f03b6409a063c019023e088c06386bf0e6e1a542e380d70b9a3f0c32a86c70756342c115c9510455088e39880b8835f018c00a4139a5e60a6a08fc0630172047c4b2837a823f006429c864b0032088c35080d50172018c00a800312ca0ac4647811f03a604e400882af094a06ba08fc003086a1b0c2e386bf134e021c08f42b180c62594815831c844702e400c86950562018c32a896504462c12158c003086a194c15792f309ad088e0318af9267a195436382d905620da205cc0631401006600c80b901ae192c2e381fb0d4208ec16f41fb84462db205cc0190e62018c02d864b17da155434f89f1017207ea11dc5c70b9a08ea00cc3a10032192c2e385cd0d420b9c11d8ccd13ad0b9e32586a10caa171c16b82df908a02de1cc82de8033016c1d086c7003202dc2aa808906d102de02d83a10032154c5f08063002a000c01f864b0d8e1b0c35f82e70d421554087801102c6))))) (q (q (q (ReplayFast.packedGroup 6 0x29140238a4d041a061c5228045149e07dc42090e5147e003c8454187841a28f40228a4f07da29140fb8841008e293445e88b9030e06240c2839d02a60f2c35886b90a621d0c51d88a121ca0ec47f983d30712290414b85ab002e506c77c43cb948a44ec8728a3e841b01145278a45147a011c52683cb008a293c5228a3d008e2934370820d14821c641f691f311423fcc51e8045149e0fb445f8589032a28ec19c8909050e0a22106c045149e291451e8047149a0fb40fb885325b622e426f8673092a4294451884707a216c40e183d325ca16941d785210842083c10685b50b6e138c273844d27221e242178a4b0dca06cc63f86ee885f15cc19989cf0abd108651e8045149e291424a8673075e14840c4818707da42944508ff303ee210496d88bd1172160435886b90a620e2414b875d0ebe1e1c51d878f214a228c3f2820f041a4aa43c9834b0e8e0dcc289876287a701145278a45147a0fb485288a3108e07dc420867310a61da496d88bd117228fc00790bb25fe3fc47f58e5f041e0834298846927221e244098d1f0ee611540aa856a87a328f40228a4f07da29140fb90a511423fcc33984df10a61da40238a4d117a22e41e883d3147e003c20ed2ff1fd611342b1839487a714c429986b90d621b8438c83ed25ca16941d79151196e0e240c4857f052e3f0400b80d70f42051477b43d1947a011452783ed148a42944508047149a4b6c51d8c550dca0f2e3ac8a4a808b4c3c02243c38b1e0edc8878580808b0efc0228755149901165218a45147a4b6c2c783b70e4e223c02295a514150efe9758a44874b299453f8a5300d22a0a1cfc39f0846378a1d0caa70b1a2a721cfcddf083637b21cec183030a282a1cdc29f188103d607a84e108a10e6633986ae86f711dc496437984b2448c87540a981520692129c67b04a6547a125c577098d000e001824a85f3000c17c436f800615e212ac00304a9094e001825286d3000c338436780063aba1a8c0030a090cde0018c6e864f000c4ec43258006426218ec0031bed0c2e0018c208607000c5cb430180062dd2162c00305890bce00194c48593000c16442e78006525a16fc00313850b76001895685b7000c32342d9800654aa16bc0030c010b4e00187c68587000c28d42bf800649d215bc0030fd90ac60019474855f000c9e842a98006230a14dc0031a950a2600188b484ef000c8474271800653ea12cc00329ed093e001942c848b000c81740a18006028211dc00309dd08de00182f28457000c9ee422580064a12111c00327a90856001881e8247000c09141fb800649ca0f8c003258d076e00192b883ab000c8e241d3800649f20d7c0032091069e0019032834b000c32e419580061b220c9c00325b104e61db8138831f060c1df416f8cfe55720b5c6f111fe1bca0b1c3751591055637383770c2a1bc209cc04511d904b64e786271611049e08e920c823f060c03c40fb800609da079ca0d0792287a073cb9101c70fb450740d780064f8206ac0032001031e36087088187000c37d9274818319d435440b98cea341a03cc3b700f102de14e82a881571b0448540a3834a327a023c3b7008d01a61d88c1880c70f2c4a8405b81461bf2024c04b01f5006e2c6884c800f006c3214001800e000200dc63d0c7500660298b648023245c1b3400f8b362d7a002c03d01e5000e00780630b8e1724001800511d623e430688f0800b003c03180150ef9000e00780550022018c11b805900ae0014001843518fa35b40ac8019094a219c222801e8033003c0318019046e01c401080030186303c05c84b911a10066031823700b22f8402a801100ae01240028003007e31e46698d691b16056413184290be625243b1400f800a000c21a800f10ce006432a86c70d7e006c97980690e760eac02d855511a634d405f876480b701a42e4800f000a194c2e58003086a016c433801b003224fc24381730216023412d95850a12004425280ab02c6007c64340aba6ba195497986c707561afc002873b090e042c0b9808d04b600444e580e713460b5c0ac876518d501a62e4800f000a194c2e58003086a016c433801b25e6006449f848702e6042c046825b015601a4ac285090c1612940ea81d3032502ae06a8069800a06bc5b1405b802200140018435001e24fc433810b0032121c252801b02e6023412d805b1b22154c2aa8d6d136631f202dc011000a000c21a800f127e129400c86530b92172c34a8be32b0a343c2848165003e35ba00dc0050259003e00c8005016e003c096801b00d2000c05580b900b6163425c8c11181a1a6c5f2855517ee2fac5f7815903962cbc2118bf120562fe205cc063037a005460640ab800a1b0c0d380d48037003c05b801b183a02e402d85b7037a301a00dc60b0c961f6c06b94730d41003e05b8019001e006c00880050bea000c0348c0f0972233c6cb8d910d36154c2aa8cf317c231f41228ac280d3030495d401b800a003c05b8695165a1f6a007c019016e0014001800f0bea35e425885b714f1003e034827f04b6171c03185c909164ef4002812d02e602ac48989230022000c063801b0b6e35dc6678d05180e154c0278165037a09c4007401b8caa0b6460e8011000600fc4ce8a79161606f44f68c0702ca11b42b6801a818f02ac06480c181ae1f6a05bc019000a000c01f84350022) (ReplayFast.packedGroup 6 0x261c0a3816702be3de4748853d0a7e2c34a3785eb0c0a2f2a12ecf7701fe0a1409d827d1e6a00f4041808b010e20547a4804f04b609747bd80e5130e051c0b3815f1ef23a4429e853f1ee62c342f5899e84bb096c04192711e1609740b3815f069e3de212ec0ff007a013c3b18ca91aaa0972187cf59018a3ddc07f8285023604ec13e8f35007a020c0458087102a3d24027825b03860c3c85f876f0f6a1eec213831124e23c2c2308543160d11867bf8f351ee6509c15680c88623070c7ac80c51eee0c3c13e8f35007a096c142811b0276020c0458087102a3d2402780ff217e1ed42138f7f0622134cadd44279ef603945aa43119eb20a1408d813b04fa3cd401e80830116021c40a8f49009e03147bb80ff04b60c3c3b787bb274218b41e290e5055a3402187c15902ce10da062cf59050a046c09d827d1e6a00f4041808b010e20547a4804f04b60a0c7b98b0d018a261430184a50d3e3dec2b7867f263e392c078830f0622109c21d87230f9a3de43b7855702b23b6a187cf7f1eea2b4c214861b10c210ea062cf5902360a0c0e184df04fa0a147b9813b1e6a00f4041808b010e20547a4804f1efe096c4c6867d26560314187920b1e16392c91d878910261dcc9da815902ce3dd421bcedb0aae3de2141c92f0cfa0a0a09dcf7f08ea11c47bb8f7309d624ba08dcf5904fa3cd401e80830116021c40a8f49009e0a147bf8de9027610dc7be81e503be079c76d8f0b1c96118423b846b0235118607b825b0106022c3b18141042e32a47bb84a512fe137c297443782b20d6c76d413b9bd209f479a80830116021c40a8f490426096c0e18f6d086e392c09d8edb08af078c7be413b8386096c041808b010e2054142827d1e6a3d241098de91eda10dc72580f71efe056409d8f7927521e84228d23f089f3c2c222c1dd1ef904ee0ac813b1bd203dc1428f7f0106022c04388151e9209f412d844516662cea222cf35007a013c29e8f7308e242fc3d0923f20563c2a21bc0f71e92024446c87890f8a4b2a1b3c4f705850d3e29c8e90861f03dc0788de92416392a12ed3d71c9507fe0ff80e5014a09741878edb069e1c0c2ab835d15a6181c1ab909b14350d3e0ff830f1db640ac0728f7b014a3de42da90a906ba426c50b430f83fe40ac187425d83fe40ac74880e506b63b6c4b580a503fe0d6c76d902b04b90c3e74880e5014a3d1212ed3711d2107fe06f89832322071e06f81df1ef903967bd830f035206f47858de9001a2172052ccf9038603944ca89971efa02940f88127166502960e380e5132e3df44ca941f1eee06fc0e180a5088a2d0c100834f1bd248348388111023a3a4412e83671efe0c843ca8437094a12cc7b993bb03fd09760728995132e3b6c7be920d023a3a4408881c3283e3ddc0df80a5088a4f120ffcf3504ba07fa21bc82b0a450d9e13181ff86b23d220e3c0e51efa26544c18089168506fe239846702373de42a98f7481cb3df40e180e50236273c579920f1665046e0ff84371ef215647ba846900a210b40e38f0b139e3a440df85b91eee507c72581cf1eda0d6c0448f591ed60d0c08d8992837f10dc7bc85591eea273c748803b03fe11a4028842d037e1dd20ffc0ff01ee03c47bb8de92546392a0dfccf903fe3d640df826f109e3dfc11cc5e103f507fe67c816d06ba0d5c7a482631efe0d9c9e741c7886e3de42ac8f7508d201440e1842d19f2071c0e48e4b1eda0d6c08d81ff1d22035c2a285471ef63dcc2da803f0eea03dc222809d1bd107fe7bc846900a208e40ff837e84733de42348121822a4e8a08dc365037d039621b8f79038610b4014811b02422bcc78581c70392392c7b6844501ca13dc2818f771eea11cc028835b1eb2046c7488111005e33e409186e31726096c11c884e81cb048478581c71c96046c5798e91022200a421b8f79038603940838f770b7211cc9d1444581da03fc07284f71eed10de2aa8f7c885b33e40b3816502b2057c7bc8f591db60abc748434f838633e41a781f11c950d3e0e180cb038e265c5dd8f0a850733e408584cf056109fe37b884505f2180a121c2851021063625281a902f20a0c1428f5902ca09fc79a803d04f23d24027825b0106032c078818d048603241a7424385060a147ac816519f20ab412185b51ef214fc16f4243848617b46f4418d9c963c2c04b8e9112e60d142c6818c869f37a425c8f730a7a3de42da85df069e1ebc7ba8ca9085a0d1c4cc84df24d90d3e2348774859f3ff489a92e521ca169416a82cf0d2a0d3a068ca7f076a10dc45080d1174110de1f687452126429433a8baf173a429c598418394de060c0c28a1a8867126433e898d01420c9c9744191896a0642024c091009603dc01c8049028d0eee0d783ba885f4624ad344218dc20ada1e5d0111fb60e761db917086f716b41e585ab06f6070c1ce8421150d0a5e1f6829688432964549849503670fb40d9439d8dd600520d9d0691146211c45288210ce61b941ba839d03650f4e33785c1092a1c5c333828d137e34243bc888f0afe1caa1e8c62121ee09cc2f343cb801a2a9a1bdc6d1001a29620d9c1b306f61bc21cec0f101fe139a14bc0690ac6004e19883b12a021f943688375002508361fc83bd0f6618fc44788a11fed03ae2c78fe0815345fc05480ea830f1b740ca400f948628f40228a4f07da)) (q (ReplayFast.packedGroup 6 0x294000841500fa3a447a28edb06b63d641a18a0c80fb000400480a5142e16d47bd804b082a33e42a282231305012e0048001085a0294025807d1bd200e407b809d142e22c44e78a1d0aca3b6c0a1842d0f4242fc12d8377247a3d6204ece9100960ebc00480a50002285c4588a1d0b6a15947a28edb013a0c8495481171e16066c1808a150dc2160c6718a1e813b01f46f480f70072012c2168795217e096c1bb8f5902da0e0203ec07d009600242b180a5000233e450b8a1d0b7216d47bb8f7b0dee09fc014848922aa44c203ec0090ac602940008cf9142e16e42da8f771ef60a0c087827f0a9e12243718b0d1431012e00080a50012285c2da8f7b0b723ddc7be856319f21b741608efd018603ec2a7855f099a13c424240099efa00040258de91e7e06ec004404b81ca3df42b18cf900923c2c579801500fa012c7bb407d8dee09fc014848922aa1c32025c9cf1db602946ae40498002217474881b700133dac00a86dd060500060048e4b089e0024725804b1eee041c0518de901ee00e40578cbd00023de404e8edb02b201340e1811905d212941c28f7508d2510c3d090bf1efa079c27b84152a5a3dfc03e82631e6a01247a4404b80023de404e8edb0386012c6ae8f0a8147002472593d701461e9441680011ef2027476d81590386012c7858d5d1eee0a0c2688f731ef611bc2da8568815f1e74051c09d1db605640048e4b03861142000c09d1db605640048e4b03863df40ee8f0b02320004045c79d027900060578001130e3dec29c870f0012392c7be81dd01163c2a000c0091c96000411a817501be00240518e4a815f027476d80091c9600040e180af1eee08d40b981751d224dc4748879d0e1e071c9548f0a815f03fc04e8edb0012392c7be81dd1e1600349d3409d80120312043cf451db500260048f0b00973df40ef81d91db600340e180df20562ce2004c179019602bc0f585ad1db6046404b81c3001a2e8c3ce87a903160274004815901e207449d385ab010e000467c80c91eb2260c20f8f5905263b6c5d1879d197a4dec24a86770f4205641f380f119ea012c197835f071232443f988210eda046c29e85530a723dcc7ba8f7b096e007a08dcf79072a16e4aa1404b9eb23b6c0ac80f1009633e41b5824f032a01247b9853f109e4e4c7bc40c982e20e041a98186815f02740f28f7c813b021c0bc80cb139e07a2043c009012e05e40e18e9115e604540438edb01161e3c3d38f7d031607943bb408ba5523a42043ce91010e04cc3ce4087838600f2004c1c30f261e243cf8009007a3b6a024c273055a0b549c28de880130024024835d01bd01261b28009819600242048308807b056491f4009801a003a000c00102363c2a000c08b0092000400484d11ef600f42da8086807b022c0248009099e3dcc01f84d101ca027472580f106c600f40b2800104b6070c0a3846f274e10da004c09d1c9603c41b1803d02ca022c02481790002096c7bb80af1eee129412d89870b723dec7bc84d31ee611b429c80091d2102be05780e515e6134c0648539106a3de47b78568815f03c49d38144813b00f40b2808b0092000412d81c319f213e404e8f77027602bc98f85031ef904ee07f84cb09923dec0728f730b6e00fc23688e1028d02be01e837119f2076c60d409d813a131412c80ae819313442698f7703823dca045c03d06e2022c06f80a383ce3df2045ce4b06c637a402484a5000200f412d81650146085c26f856f209e3dcc23780879ef2154c7be4049800200f4041808b0386021c72580490a5e13c47be404982ca05e412d80831eee04ec0648de91e7e0122064c0c90282051676d85591ef905060788119028a1e8420f92931ed60b5479a413b88da11cc7b98f79068e14d48b38656810f00041c28f7727ae37a412d8f7d03c63b6c0df81408003046c78580871eea00f41b8825b0106022c0e180011bd23cfc0ad813b1c9605847bb846702823b6c0f080de82c3070c045808304b600f47ba808702363c2c0008de91e7e056c09d8e4b27da3df209dc0f7007205940b0813b1eed058623380488277014429784df24761e243b981690275056e0008de901ee00e408d803d02ca3c2c0438f7504b6020c04581c31ef6056c72581611eee14bc26f80a324761e2494c818d1efd056e01e84191efa079c7b640018236021c000815a82c3109c663830482b73dec04180c90fb62f0468e4001807a05940438f7504b6022c0e18cf904fe4f5c7bb8e4b02b6119c4a2800082b7021c7ba8051007a096c0458cf904fe4f5c7bb8977001a17b423381611d2104ee2328f790a6a3dca08dcf7d03be00f41b880de810f021c01e83711efa079406f40c588ae392a043c0871eea3df401e8371094a3dec76d815b01ca07fc78580c51c96079c06f40c59db6096c0788ba326f64e9c3ce84df130e32f400f82e91ee624bc6f44087810e37a42528f75007a096c0b280f7018a3ddc266801f1ee503167ba80510386119c10b92b31e1632a406293e7088a392a062c4451289021e2528f75007a13442698f771ee6059407f825b003d00f612d80870106022c0e18f59102a09f41428f491e6a3dfc109811b027603147bb830f1eea0974252803d09a63dcc58684290876202c40187c9101e091c9da82e109be4c7c4a2403d95a63ddc07f8f35007a3d240278f7b01ca) (q (ReplayFast.packedGroup 6 0xe5c2978035010618cc22194d480271d542d284210dc2145c8828885077e1c641118efd01520d841ed825300f2009c218855f0ae215d45ef801280f31d542d284210dc2145c8828885077e01a438c82231dfa02a41b083db04a6128c03c87970d464ca41948bc70abe247c4088177025a01ee50e8375141901e62d2871918a609540f6832b002752cc1108b09141e28746158a0c800f0a6c28f85a9000e1b8438c819508b6156427d81a500b2140c45582a508222534197833911560e6c15283db00c6129c00a8086800f1b8438c8195000601e400a8069053608042d48079065e16942c586e10e32162419c8015116628845078a15143a284450682890dca124c36880070d6a01ec00982f9054a28241dc808680f70a1c38988b30abe273c0fd854f2122286c33690cb114a2124334866114122864221839a80f31c642b98759013a157c0618030802715cc29a8015116632aa001c29b0dc21c645da85b11fb2147c00981950aa6000c14d8bb50b623f641d78479002a1c643708013032a154c03c832f0a3e01ec043ca21141e021605c800e80f71c6403d86e108f21c642c483391a4602b4042407b814201ea042c32f0dc211e438c85890672348c7ea8289010e32ac14384350146021457b8abf1592058c1a08aee81472b145678a6f15762b341ba8856810b0fb4a8290d7115247cc8498af080f33f6438c86e1002606542a9851f176a16c414d8079000710440018589067202142768b20810b05f44de40798dc2004c2aa87350a3e2ed42d8807903de1c0c27a86a080f311e400a87190dc2004c0ca85550ac62ed42d8829b09ea25345f38a7705ae13fc1a880a3043e19441b682ff04f251144b78209010a0e7c25a83a480271b842a689cf0dc211e400a8bb5053601e45108a0f143a039c3728013141901e67ec86e10a9a11e400a8bb50b620a6c38c806900f210442c483db1a7606bc056c83d04b1029e14d83da8147029c16b4079929a253c5f384f70b6629da034c07900d200b40518aa707e6439453c80ad0b162a4c24980b309ca1b948c1829b02f502ce03c8efd0dc21c64160860b0ae601a401680a3154e0fcc0208aa1057e3442056c0792621028e03c82fd150e439453c849108421b840348a9325c2145c882858b07260f9c52c817b125229aa034c07910e6028c2728aa7014a054c14d855d14d629642b18068814b0dec05640a380f2439437087190ae63bf416080fb273e36642d5827480f31c643708755154e02940ca832f00f2003c53594ed017101e603c80a32b2e2a1a051c0a30eb22a4c9728a7909263f642c584e50eaa2a9c0628aa10dd201e40e180b2818b01e40e18755154e028c471814f150e1d6427286e525ca3f6453c8a930b161244059d16b20ee228452c81b320ea29ac67f8e5e815f20fc45287fe815b140453540a58a0201e2051c0790a0229ac52c872f0e624b843ac8aa709ca1b9414b40798eaa00b43ac86e100f22a4c55380a325ca29e4249829b02f629ac8e985850b161cea051caa709ca0ebc41d88fb14d501e63ac8755005a1b84272819b02f22a4c55386e5014a01e405140a58dc2162c051c73b09ca2a9c37288e111ba0ebc52c83f3124e1b441ba88a31152211c3b581fd03f21bccad3842508ee05aa03cc7310b4a29e42498c71230500b656f8a1701460054272807915d619ec223875115d200b41e79201111e404403c8aeb0cf6285c205909d158233a456540a380f22bac3ab871b05fa028c57486d908f200c41dd82bf0299028e03c8aeb15be4ee42d784951236179457193df07ce285c32f87e1014501e650b891b00f202940568ae9005a2b7c08f859715962b6c38e833b030d02b6563931d159611e42c5873d015a285c2d28ad515be124c1c540a580f20ab439e8a171232245427286e5014a2b2c05683b5158e0cc403480952a024bec10182070fca211c3fd911d2b4e161c1349558814b2b1c50b80a515d20f5427286d1005a1c9c44a88470dca1cf43ad813f2b4e554c56040a589ca029456386d1053a1c74372958907b20b3c2f48bc90b162b5411080af11062284ad3951b0c162b0433f832323920dbc35040af95be285c1e390750fc60d2435c90ba814b2b8c27286e5142e0294560951b11421d9c057829b15d102be32f83cf237d02967f788bb07b2305203cc0a5157a285c0578ae907ae139433380790ff22b0203cc0af00f23a1c56540af80f20a6c56540a580f2028e0c98aca813b1d641604079942e02745748383005a05ec03c8ade813b0e0c04e83db25c9027604e8719157a2b5450b80b30706066c0bd8adf0b2a063c33582f3002a373204ecabd142e11e40208ae50b8219b42d28ad503e62b7a043c6e3006a110ca2d407d83524e9a025c959025d012633e89848013013c8ac400180023c2c004858b03fd00267bd80091ef214e4748804900963df2024c0011e1600247bc80e50a722ccc0248f7c80030004052809d01ca285c04e8f7b1efa00247bc807d0a7a3dcc07280871c96025c21680a50aaa154c76d8f75023204f492e842908ca1e742c6914a813b00247bc853900f9021e03e80091ef214e40438f7700123de4000842d014a3dec0728987032237a429e87fd1ee6137c23684b11065021e0008cf906ce3df203ecf7d02f22bcc748804b80123de40528555010d00260258f6b0012) (ReplayFast.packedGroup 6 0x169433e8525093232d426a92d680ff02dc5318759156e4b9414d83db14ea01fc33c867f1566442400786e7010d01fe5318759156e1c6436883750dc24b942d28cbf14ea06542c4833901ce014c00781a506d20b249f4829f00fe04a45b840b7859e169405b864f0d1e42b205bc5a51c420f6c05b8a39075e1b7c5318759156e1124a2d94d5227e0cfc10c82210c161a5434b8ab309ba1b9c05884f92b4e0c34444823d0faa56b205bc5a5089202da099c4170579005e00b8230825b28941ba8a34823f295c51695091531046e24c82d2822f080400c410fa0c2249a079c2cd255d015602a953e815f09a41bf409ba27614cc29884930b0a1c5433980af1092206c410809b201a052c7f8409b81360a4c14887ac81cb0fe48d540e382a6529a044c221223901ee19883ed07622a8c3c14045ab2e003a013c159172a050a00cc089143e011444790111fb60064510807b004e283a046c6752b5d01ee0448a1f00322884022888f1fb601ecad9800e80f7022450f8019144201144478fdb219601ea044c01914422834044800f0b260a6c5074089811a28240448a0f141a006451083ed07b6305c2538a1c811b1c6433f881d01c6284c17c849f0dc20232071c01914420a64191808901c619fc40e8a0f141a1c6485288a30fca0394aa4830d16ce0b6ca598ccb04421d6488e8a1c81cb006451086e109be16c438c823f04ae286c2fc844d03f61582044c08914120f647f74089aa22286400c8a21141a22ec30b831d143a30cc28a407b9176286a022c02d15b21c7c50680f3234d0066022801901e50116087807b0816011203dc0e51412006450f80890eae28743d8889b0ed6043c1f3831700f61092087c687005a006450f80e51412199c38888ad1162284c0878a1b142a163c97684950e521aac35886b90a6214cc44b888f07a6527c41c828f05161eb42c2410f942600b400c8a1f01ca28244588a0d1ff6223c41c8a150b1e125449e8585008a05e41f2947d141e0ae4a668a1881cb02240728757143903960728117111e20e4016867b021e069a08bc019143e2b9c900410f891e006450f8401066a0e9c50a81790b1e1612072c01901ca003c03cc3df2916102c2d4807881cf014c0ea40e5941e285401683e90032287c2c787811419022685c85a901ce02243058019143e1c6c0168a150b1e043c36e8efd0ae603ec9cf844b086a0392087c02d0032287c50a858f0112182c5098a1d021e283407995a724021ac4983410f8032287c0168a150b1e220c83a876701e618da073c0890c16284c00c8a1f0e36284401685a7142a2f4c5d490ff0d32220c00080e7143a1b3421186f081cf1b7477e80fb066503962098a188113006450f80891422199450982c1005a1f6c2d38a15143a430c8d08fd30d9a158c44b88950dda4c2440d87e50d72559421a91410a96286409485d3069a2832044ca130032287c252913514321b4c32f82c1005a285450e8b89092a163c44b889511324c2441088470ed214c433d869f2b86441428785bb0aca159c107808929ae524c22682f509c619dc0074089943a286436988b1143630cc0aa8969082500663aa867b0e9e1d3498a80890005004e00c801281bf00641cd40c980323682062c01915f901fe00c807e8187006418f40bf80322f5205cc019048102b600c87ea812b006425e408d80320aa203bc0190bc901d600c88aa80e7006443e40718032430202cc0191095015e00c884280ab006441e40538032209201ac0190069010e00c808c8047092c59f40198032277c006801880431ba4a1c401980a6008400c84a712010086056802111960ffc1fe88b3004638140614023815a008446583ff066a014c14e8e050755008601083b1118d00861c188f9015a008c0108055120e103445981970085015647c807300ea0e040568055117e1024459883b11b50156372805700aa4954197836a80a702b41d780530172232c2068409120e003c02c88f90dca01c202cc053015a10344838059105223c43748409001e02e446583af00e301cc038807500ee02542f840b987fe02b2029c0ad0046008481188b3003224040298055017223e406280bf119622cc1d780ad00b2241c2088fd511e21ba4336915111b50316056801912020f641fe80c3916e01c4029805500ea003c1968317124902fe3a98b08817322cc021c6eb00e601c4029805500ea01dc2f8838106ea010a056c0ad004600840cf805300aa2534a9888b2816719cc4a940ad80322404056831d11f102b63758d22803302b40298055003222cc7028648815b02b4459801991c6006405c88d48033006448380b311e2432c05f88a081730064483850111b6232c1db8bd8815b016402b80b9015a23c205cc019120e238c86588a1017202fe84088d11752236a05cc019038616c2059c05900ae02b633c860880331c7c011802100a6015400c88b30332253458486490eae259200cc0230042070cae285ad033e0062054c673113d028e33382e3001d027624a86ad0d720f0a04cc5350ab9021e21793b0810714ccab8407985320c8ca1e87fd21d100a63f988a52481009e1be917080271274014839b017e0c2a003c6e10e320652001c0030b4a0a6c37087190a3e001c2d884210a2e1d54882825307b61624442833904460d7c0548efd002a004c16482c51eb6026435188af0912)))) (q (q (ReplayFast.packedGroup 6 0x1e349f382e105ca137c661942100660942032c79b002231a402685c50b86044c044875d0386072c04783dd184500be2e285c102e6244c03b402b801611c469b846d1a4211bc693880d0f320044634807900e605cc622802b2505002e401879b10161efc406803f002231a4027800b01da0194038400b814a311401f880d0016349c0088c69009a01e45f4806d005e337c12f826d04ca330c69b8ca50bc20b7a017c01118d2013403c880d007e01b412d800b1a4e02946228173009e200c3cd880f0b8617040568d21005e308c08288c91a36114c69984df283a01c601e8c88805f002c69380a5188a05cc403877f1006203c01f80711a3600bc0848bfb01224fd429c81bd1a5901c62e185c100e1029601f880d009e200c3cd808980224dc4634407189c2114a027c01118d2013403c81c5039607346448c231a26081466f80fd00da09ac12f8cfb06b2330a005c80d0f3200446348be9001631140898321255600ac5fd800d1a4207c42dc8c23039600b2005c5c1002231a4401880f177e346c01f880d009e32243cd8ca9101620043df804d00f201c4040817119f6029469b806500da099c130826b194a330c66f82190bfa094443882e105ee344c61181cd0fce002c06740658b8a16fc03280fd01ee337c5fd92510e0e0ab41168ca480e3200c02790271911013e3cd801118d201e405d402f901a202c0088c69009a01e42e0847d1192096c036810119be266c13d8cc301a63292012c281004900ae0da81a303722fec644940f1a59004603c80891a4e0334661801102da0d6c689802b1a2e00bc622804f04b6098c12f8d3719be01c40398105021234846118bfb0b7206d40e782eb0719013e0178c45007600ac68b8011019a330c02780891a4e01e42e285c104921f2405f827d01aa337c0128d2108e603fc3b840258902043401240d580220d6c20d8d12817f17142e080cd198609243e187bb0056345c008816d0112349c2df8ca50c5a0ab405f847308ee348469b8073050a337c31182b317f502fe2e285c1019a330c12485bf002200bc3e588370f92311401d802b1a2e05b402780790ee203b405f861b1a6d00be0158d1700220d5c5f4824e805700441ad8d1302da033466180891a4e17142e185c10b7e11bc06b826304be34dc66f843d1016200c3e4880f049a0bac61189f508fe115468d4011819a330c0448d270b8a170467d826104921f0c3e6801101aa345a008ccfb019a330c13085c50b8209243e1870f0112349c3e58837014a34dc4e78c450f76043c6528131252200cc017802b009e01e4095812f0022045464481d7033104ae94885e3005e00ac01d85c50b8616fc006812b0ebe066464492bf030205fc5c24131a52200bc0158079026204d408a800d03323222087c5c50b7e0d1411740d78b8a17040668cc304921f0c3e680891a4e03562e185bf113903361b28d1306ba106467d40a58b8216fc376826f08ee1872044cbe9011214ec15f80d7019a33ea044c5c50b8216fc68b80a506ba330c044810e814b345c2e285c10b7e33ec05280d51986043e12487c30f9a10ac2ab8d1a81ab0d94066c4191a2502965f4826104de099c6618d3704723292044c25f19be07bc69e407997d2057c0b3816502b231146938cfb055e31a203bc249198501a6006801780d2029400b800f00ee02242728079154e1d6c37289270632228c30588472b4e296203cc017001e01dc191867f014a070c38d8079080a43acaa4837903e21a8442c85e101a901e603b8017001e02940e1806900f1022600b800f0112183c55340899526029409f819314d6543441d4077827e02945178089154e03342728077032629aa066c10f0f61022600b800f00ee29ac1518a2f152619fc034813f080a4f7c1d484e502f21ec4447883921ce2a1c72f83e50fb602e4a6c407780d253f45178a93014a04fc1c183eb030a0f8443790d711361ec427280a503860e0c0cd8a93030a20ec78f8757154d005e044807714d602941f78017154e19d409f84e50d9a1b94a7c8a2f053a33ac452882100d21d6c38e82e103862a4c8338a79048a2a1c2d880cd09d246747e28e61089a143c9e982fb25860e52044c07714d61c7419a80890d062a7a044c13f14b20f2400b8aa7014a0fbc17889c7111e2a847ed8829214a117c543401780ee29aca1a813f09ca19ec03b8a6b014a0fbc17081c300d223744708a5907920dd419a8819080240c41d385a928c22a7c0bc914f15262a1c17887d1232e19dc24a80cd111e28bc53c87d71c9a20e40d3805305220a5481581f9092e044400b8e1c80ef29640ad8293027e02941f789090fe21f941fa813f0cbe199454f8a7900ee13940448ffc82b704fc1db80a5154e20ec54940a582c229ac052802d02b616ac54385ad154e2a4c09f950d079641f44478a7905e230ea0b0c50100590296016815b014a13920adc02d0a0205840078a6b02b62a9c0168069027e54341f6840907be3e820b0c16109ca3664016416182b62a9c53583f7027e33ac450863f14b1056ead2802c82ab00b41058018811b02343b0900e829f0ce40ca414da52e29720a5c6e50da20dd4198886d06fe0d2a0a3d01b0a910516207801881b71a1412b8fd501c60c4c22e80db00e9050e86587ee82832a3c8ed8ab0827f01a4552413b810e003a094c6b70031039e33a800e816f) (q (ReplayFast.packedGroup 6 0x7c00480151e3e000477681c51e8a3aa2004cf1f002a3aa46a080090359007e00a80231f76507c00089db002a3aa40008f451dd900560008eed1f7600540128039003e3ecc0158fab0a7a150c2a38fb722523ee439c84731aba00b44968b371e3e044404f89d503be168496a80c48057007c7d98fbb004a00ac7db85390aa63ee47d685b7096210a4024401f9f76009400a80011dda0564026810b007a3eac01f802b00763edc0b985530ae2010c7d6825b003e1d8c252879b18e6142a01ec039002a3eec29e8543125e3edc7dc85ab0b6a00b201dc46f08ca012c7db4039802a3eec0008eed1a8207144ed822b1e3d00ae2b18fbb004a00540008eed02b210d4237802b1ed6042401c803b1f1a05c401e8243012a3eb489484291a324f6c78f84a524e100f67de826904c63cec4d78f52804b03fc0788fb31cb213dc012403b802a04246a0826f04ce09847de8f3b1ea60b4410c85fb05b900ae07e803904d600ac7c640398ac600540008eed02b201349c987a1007216d48948fb9281e3c7c08c81c5288500e60008eed02b201349c9883508de15a2015c26d04ca097c79d8f530056455200ace03002a3c7c04980011dda10fc01d85391f6e150c7d5846f01ee05640268ba30f3a1e843d28cbd272620b405a856b0dd60ddc18d8f8d056a3daa00ac03b0a7200f489485431f6e15147018fbb00023bb46a0811d024e276c00a801903be3e9420d8f6b021a1a6401c8fad08f606542618693042a0e8c16c40159f7640ac77e8014807b3eec000803d024e005c4ed800d005900f621f801680773ee409b803d1f7614f47d5803b1f7216dc7d98e03097204dc0008eed009e3c7c174877f0f3e2e8a027d41f1cb20b2c3bf88071db2012e2a98fac809311b421c87cd104e148a01ecfb70b6a005a01dc137002d00060008fba805f03dc0178e02804b350407e80f701e23dac7018e5927ae4c7c2628236801309fc0d54001809200f42aa85591f6e3eb40b3805108d2273c754803b00023e3400487750ad220c41b9935e80133edc234805102ce44a44c18f8d1d5200ec7db86991f7a548413791f0800300240a9800117763c7a000c001139e3aa42aa8fb70ab23eb4234803d0241000600489cf0aaa3edc2ac8fad08d2014402491290b6a3ee4268940f1e3e0094000841b00bd00960b6810b012a3ef47548961015e3cea004c16d139e3aa42aa8fb70ab23eb4234805102ce012401e8009038607640f28f1f1f4a24b408a841b22523dac01280731f563ef4025837f0c321e42004ce030aaa00f402e91290012013c02fc35b1f4900260b689cf1d5200ec2aa8fb70ab23eb4234816700920d6ca0f8fa506ba39647a981cf0122236420d87891ed600240398fbc80bb00f400b404f9e3e072400c404981fe03dc0788fb31c064a8c72c403d939e131c11381d9177500e60ae8fab1f7a11ac01c804d007a3dac027842b25f2200c406880f177e02f42f785f30c2a137c7a9804900d9013e0268fbd1f5605742358039009e203c417856b0c3203dc3b1404f807a3dac2358039177e02f42f785f30c1a184426f8f5323e201269ca80ef1cb100f6235803901f209b43b7876323e21f34407842b0c1a2efa017cd4101fe03f40788fb31ed639649eb84f9098a0b1c11d8237263d00ae7de85e11a8208940e98123060d004624c86e3089200442a794e50a4a26dc27c8124804f1b8c22492d11ffa086c12240118dc611249688ffd29ca23940408cd72041002e0178be90016308c00882c3005e002c6118d331a7a079c34d8d130836337a008c02f0016308c27b8d328017170c2e2801118d2009c6228113007a01340058bfb01221d7c3ce9371005600ba005c00b1a2e00bc2408be9099e042c02482b0804f002c68b853d1a4e00bc0058d17002231a42a18d2d009e2fec01585b501ee06f4013404f8016345c2a18d2d005e004463484cf18e632242da807d00ce346201ec02f0016345c0088c690076017c030805d188a00ac29e8d270a8634b42da8b9a805f002c68b802f1a4e00f401d8068807b34cc032803d03ba013c0178d271a42002c68b802d0b6e14d4696404f9a7a00446348d33039a344c0e180651a42170c2e08a0709be140c68d846708b22014027406580ca3114038806b1a5901c60178d27001614d468b406b802231a40898c230396348407f85b7273101960178d27001614f468b403d802231a46448119038a00f4611809700c900f60088c691912348407f803d011e024c5fd810300e201ac2db93a680d7002c0358d1680e3002c0388d16807b004463481c5023201342e285c30ebe1e7401e4071835201ae9fe8d2c80d314f46224065802231a402680790b8a170c3af808a805f348423980ff0b7200bc6228d33007601ac5fd8065002231a49b880690f4901960088c690386072c0278c23100a1ff403285031a3501ae01d81b500d201e43db804f042101a603c882d0ad100be0088c69005e07140e58c891846049c699402f805e3482032c5c30b821152017c5b900d200b2015c011005e31a2005c00b0b8616fc0158d3708e210f2015c00b0b8616fc21e846d00563482017c1c503963224611941f1a6500ae34a8d3c801700fc0088c691016200c3e48ca90016118c035846f08da11c42328d271a4234dc68d802b19be0194622802f020e042c6118bfb0396) (ReplayFast.packedGroup 6 0xbc004803d120a0aec51c8ab71522199c1469201092a225ca4f8ab32ae600cc556403d805e005c2c5803d007e567400c403d805e004451580398cf6005ca70803d003100262b98009007101060a2800e807300bc008802d0b4a162c15d8a391522125414686670e2a4b7c55687f70f9e225c007949f10b62aca017c011005a289c53a8a67002e162c49e800f081e045a008c011002e00b453a8c37022d00462c5802d005e00e400b83c1007e006461b8ab72402225c4bc85ab02a200448848aad23ae009a01fc28d0782061480e80eb071e210435688990e5500e60248a38805f00b42c58011161e00bc51c8a27186e04e400c402f805a16940178a750eca0f843ab8000805f162c2d28017005a004401786d307821cac4478839202203ac00c8c37120a00ce15c8026805f2ab453686b3186e0a3400c8185203a539a016c033005e00b40c98a68805b00fc020800f002e00b4017873d0b16289c49e8a67002229b48c0888f1fb60e448658c65007229ba020c017005a00bc2c5803f144e199c6a98a67002229b48c0888f10723f6cacb90a720da432c0c1403f832600ce016802f002e162c01f8667008e003c0198d53008229c408d8a8c8083199c6a986e50d9a01048d8866d02f247e43de8a668067011c0078a6915320cd41fe86e50d9a46cc44a888f108e3f6ca298032808f19d40208a71008e1a9c1e69016808f46cc44785011fb6474400c40418d9a24ecad1403f945a28d451386e50d9a3f9c83681790a0240c48fc8019161e0fec007402d805e16942c58a73153600b401f8041156a1b94138848f295e460a020c5a5005e29cc023803f801e16940178a37005a00fc55a819314e500fe2d28a731536005c2c58391114a25e48188aab004e198ca9291d70732182c0a0402d805a169401f8ab507ce00bc539871d1536162c151867f048a02e454783ad02f202ca01fc5a5005e29cc023802c805f005c2d2802f153628dc2c583ed072222847f992e3004d00be017858b009628b454283c10146486c4478fdb0f66006435b8033a1962a5a017c5a50b1600bc0548a2c805f0e0c3b28bd0804f005c0198a51007e298c52b802714aa12543398713005e1c64370804f0082427c3729069009a2284143864505260a3483a800f144a0c8c12c83ed00a2162c6138fd9075e20ec2908019070e15fc20488772a924b14367823f14ba296c96e882280a300cc528803f14c6295c0138a55092a230446290cf0136294c0ca849d093601d2020c02f0066294401f8a6314ae009c52a84951182231423c8041094e0f6c2c585a514ba0ebc8e782ad219e294c2e0809a809f005c017803314a200fc5318a57004e295424a8639009a427c23c8041094e162c52e83af07da473c2c086e90d7250c2026c017007e298c0138a550ce641a445288a710421da40268a53184e1072026c02714aa00fc531906911423fcc0198a51005e1b8438c85a507da54140ca402f8066294401f8a63005e295a023c71d04e2015c0c3403394ae009c52a803f14c60a6c530803320f6197c8188a5a80670a6c5308a570b1e005a017c04714c1009e00b8a57007e298c01985ab0032009c528819b10a2000c5304027806616ac00c8017007e298c017871d053629842d384990cfa09c413b800f004e4742019c94702a6054452e80330a022942019c03f14c6295c00b90cb114a414c336802f0b16565c6ab800f07ee02340bc81eb0f16032c06e80d905de032418a83170066011c5128a6101be1c6433e823b0d46091419282b10e62467a017c02f0e32298438e8a5114ae00fc531804b808e005a017c02f009629840268525048a03cc972404d807e298c0258a6108f2427c372801714ae00bc529804d1c42101c1d78a511076176c00c86b924aa0112026ca5714a6124c00b8c27007e298c0258a6108f2427c372802f14b6198402691f303ee460c450884102f23fcc89d8bc11fb21ae452883af01ca030400c80e1001d013601f8a6307ce013400783f7289a2942026c259053243ac19190b7047613fc27e93d7209a141a025c017007e298c52b802f0096294c86d906721fe0f9c865873f14ba19d40078259053243ac19190b7047613fc27e93d70a0e53a4826404b802e295c2c7802f0cfa149424c93392b0a0c9c21a86a10c16104c56b8a5a805f005c52b803f14c6012c8658a5d009a29842c78391005e427cad180e7007e298c86590a714b900be01f802f14c5013601f8a630096432c52e8479213e1b94ad18675001e4614094404b804e29840538fd8804f22843b38a571712419c52d802714a5012661b802b80560062021c613000100feace8946807b163c04e919a807730dc00c40398b564f92017c5ef0c4a0534016c3f1001d009620480da80471c5c670401f8af615f402140158d82153a004c71b030e1d5c9ef8353018d00060178009003e44a401280011dda005475489db00463d12012c02d1f75007e00f802500123edc0008eed002a3aa40ab8569176e20ba012c0091f6e005423980231f65007e0008eed002a2ee475440099f7600940048fb3000239644ed801e804b0094016c0151d5200047768039005a082c7a2402d80023bb400a8ea90226412c01681dd098d00e60fa802b8402005a012c00901fe3eca00fc0011dda0054754811302ae154c09e8fad0f42119c07a4009890e))) (q (ReplayFast.packedGroup 6 0xfdc019c00f02de50f42678d42800b001400ac01700560054ace8a74802b00540258a710dca00cc533804d08062992019c04b14e200540198a652342223c7ed804b009229c2025c015009e29940258a6714d2419c865905d14dd012e00a804f14ca199402585990ce61cfc45288a110361d9cab284bb086a304c536404f802a4b7c536865f009600cc026404b802a1ba4537905d14ce354c534403394d200540258a6d1712223c7ed90cb14de4174019404d802a299c339873f11421d9c5348b8914da012e96f803394e21b9400a86cd0096228c45088470ece00cc178920114da162c8b940338066009a025d06914ce01260d895a2808b18fc45083bd248240647fb4003a2723fec001403f851a199c1e481330f7100f611483c9051a4b8c3dc8417216500060148000806700c41e48014800b00140194031800a184a016c005189500a6002875a804b001455a4023800a2a6a00dc005146d00560028a7280270014558400b800a2ae2004c0051555001e1ef8005804600540028007001228d2002c00b0026001414d8a74800b004c0138005004a2ada009c0170e7a001c013800505360f6c02492e500261d6400d8a990cb60a341d983ed0bb60e4435c8ff50f8100961c180248027001c00283db0025000e0018a28804b129c00383da804700340154009800a009a003c2ad0e32001c360802b038600340048017000a0a6c0058023002a2adc5388a8d07620fb42c991cf24ae429400788a11fe6242431c8025005216942a68549035e0964191805300b60874a594029953223dc4798a7f0cb6026a012c02b0012001400680151532005c0058ab7053629c41f681f70ed2008c5468563004a29fc32d8fea804b00ac00680090016001400a8ab700460a6c5388593001e2a341d885710aea030c00386c10e320b7c1f690a511423fcc4848639005225e42d28b6f0aa22aa421a86d704b2175c260860b171900562b984790b4a008c00583950eb2008c38c80150061008e01585ab004606740a9802a804700ac14d800b001200140068ab714e2164c022401b81a22eca009c4a714e10016002800bab4200aa002c02b001a005c00286e50e3214040a9800b114a228c41088472b4e3f8c3058563003600948ed800f0b2619d4a84814914ce289c2af8589029e113422e888d25fe29942d2801321c9006e015800d002e0014372800b1146211c7f185650ac6569c30587e5114a217c45081530a02006c33691e70c1a18540118a6d0abe44fc01e855c80470ec4107814a80370dd437286d1152e23bc53787ef06620ec403d8c550696083c134808280171404372951b001e00940a191f2800b00ac006804b1506002c305800d002e2a741d084930a0229d40028ab3004a003c9d8808721a21fd2002c00d0a0229d41ba8a9d0da2170437380230de2021c29985311112220c007885f20ea1f8cacb8585223a2a440c4866f000a17da005c02b001a005c54e804b15061b841ba86d10e3214040a981950b1229d419c800b007e00b455986e7009a003c02a8a910036158c18c8731028d0136015800d15661b9c1ba86eb0da2068404382211d624422016c00d0a0229d40a981c3252e003c1f493e921ee00b41af83551dbd00fe015800d00962a0c005850114ea0ec438c86e1032a0dd439d803f15664a5c87b800f06be0d541f48f80807f00342808a750dd617bc373803f22825464884813a807f054c01f400b8056003400b8a9d0a0229d41d0871506ea28e41e2866907b60a34a6d800b001e0094acb8ab31522215c3378511155a55ac344404b80fe4392024c3db00c60002023c3ed11222f32015c0390055010e7c4874b1f0100fe29a80990abe00f62d5904e807307d40aa403587da289a019c3df0085005616086dd030e15cc24280fb0029009601280e31faa0a841528339111900b60068f44802300640cd8648801300340134003800628e4004802d00221b8c2248ffd01560ada016c5a91fbd00460088a2b092a00240018a39176a28dc48180170b1e2e2444788390b0a05e41f291ff0072289a001c00312064b7c89a9573146a182c519866d004e04b46304003801200442e7800308f228dc00b8b0f1aa62e24515888f20ba3f6c8658a32800728d42e78009006628ac33e95851fbe4ce43c28435088200b451391b5146e1c6437092e509aa0284a8a807507da182c4f3924305ce2c54001402d801200cc5159585088210d499c867d093228d4372871d04e2069401680a1001e0a9c19b8675006a1cfca8a833d114a182c4bc81950c561b8432f8a368067005c3398a350022568c4508767171200cc51b402d88664ce2008ca2d001200b424c8525267242b40588a9500222a7401e8a9908f22a6c36991771406223c0078fdb2022046c1ce8a68807b1bac516802d0a4a002424c90ad152a198c01f803d14d2047c08d800e807f0ebc1e692e5153500f636791b507da2a6c01492e512f202da016c02d153600ce05392e4805b2a140088a9d145a02a4534871f07ca3fbc0078193023d004633d8011002d00260048017005a2a74017c67b0023538408b40098012140401540098b4a00240168ab900222a3c61b8c4a802316943b285a5001200b455c849514e628dc146858b004e0f8c1988011003216b40a98d571dd23d147524011a19e43848e140098e2a00b42d2858b0022) (q (ReplayFast.packedGroup 4 0x2e0c206840b01d20042004c009001d004e007803b0002070c016400f800600a4002400b87d20fac0204009800216b40164001802e000c00a83b7005e001c0004003802a00143ab80170032018c00e800f004e0fa443a90d71136000c005801b0e4a011c00480130db60f42001c6d500050076002801900c61d5c00a885b003a009c19886d5003e00dc1108023147228cc01a802080473fec44b8895111e1f543f29011007e4b8a00fc6d500c60aac44b8895111e1f543f2901100c6005400f8a39120628cc01a89c6803f2f3401e8aac803b216c005801b0026011c0134019800a1d5c00a801d001600c40138007003e304c3148023107600642c9800f01c2012200fc005002a007400380310eae002c0118027107600642c98032803b00540188007002a00143ab80270662007c00b801d041a0064a8c8084803b009c4048aad0402197c00c801d00675464007401f802a00dc1108027003e01bc42d823f001e0a4c1f49055288e18fc31a87d908460bb200fc005000e009c119862918261d5c00a80330cfa011414c816f287a149c294836f00b2007c63b4045804e00143ab8015001e0fa4a2387810c7e1994450804521264b7c53e40459012005a019c017008a00cc024800f10121e02024c16f125e50f2019c3e707d200ca022c04507ce) (ReplayFast.packedGroup 1 0x10a0200aa000c00300720002001c00d0003004c0028001000600940138375002a00c4003800f00160024021951d06b6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37977 : (runProg 6 (evenMask 217) (s37977,get4 s37977 0) p37977).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3947 := (m.poolC true [47] [1, 2] 1 0 (by decide))
  have Z3973 := (m.poolC true [13, 14] [1] 0 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3981 := (m.poolC true [13, 22] [1] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3983 := (m.poolC true [13, 22] [2] 0 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4093 := (m.poolC true [14, 47] [1] 0 0 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h16 h32 h47 h64 h78 h90 h91 h96 h106 h107 h109 h112 h118 h120
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u80 := (R u16 Z758 16)
  have u27 := (R u91 Z1341 91)
  have u42 := (R u106 Z2136 106)
  have u43 := (R u107 Z2189 107)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u107 (R u91 Z3041 91) 107) 121)
  have u105 := (R u121 (R u107 (R u106 Z2112 106) 107) 121)
  have good : Claims4 f s37977 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3620,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u32 (R u16 Z768 16) 32),Z4726,(R u32 (R u16 Z768 16) 32),(R u32 (R u16 Z768 16) 32)⟩,⟨(R u91 Z1592 91),Z5994,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2660 u123 123),Z6846,(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨(R u68 Z168 68),Z3858,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u68 Z1013 68),(R Z4847 u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1857 68),Z6238,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2843 117),Z7086,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4044 u78 78),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1169,(R Z5087 u90 90),Z1169,Z1169⟩,⟨Z2020,Z6502,Z2020,Z2020⟩,⟨Z3097,Z7327,Z3097,Z3097⟩⟩,⟨⟨Z608,(R Z4393 u112 112),Z608,Z608⟩,⟨(R (R Z1446 u90 90) u96 96),Z5541,(R (R Z1446 u90 90) u96 96),(R (R Z1446 u90 90) u96 96)⟩,⟨(R Z2316 u47 47),(R Z6678 u47 47),(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨Z3376,Z7688,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3684,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z864,(R Z4750 u78 78),Z864,Z864⟩,⟨(R u32 (R u16 Z1620 16) 32),Z6058,(R u32 (R u16 Z1620 16) 32),(R u32 (R u16 Z1620 16) 32)⟩,⟨(R u120 Z2693 120),(R Z6900 u64 64),(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨(R u65 Z207 65),Z3882,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u117 Z1062 117),(R (R Z4884 u78 78) u112 112),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u117 Z1913 117),Z6354,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u120 (R Z2908 u118 118) 120),Z7132,(R u120 (R Z2908 u118 118) 120),(R u120 (R Z2908 u118 118) 120)⟩⟩,⟨⟨(R u65 Z424 65),Z4110,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1211,(R Z5207 u90 90),Z1211,Z1211⟩,⟨(R Z2055 u56 56),Z6545,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z3175,Z7364,Z3175,Z3175⟩⟩,⟨⟨(R Z651 u109 109),Z4490,(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1487,(R Z5684 u109 109),Z1487,Z1487⟩,⟨(R Z2373 u42 42),Z6725,(R Z2373 u42 42),(R Z2373 u42 42)⟩,⟨Z3427,(R Z7738 u47 47),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3739,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z924,(R Z4773 u78 78),Z924,Z924⟩,⟨(R u106 Z1743 106),Z6122,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u53 Z2729 53),Z6949,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R Z275 u78 78),(R (R Z3985 u78 78) u90 90),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1101,(R Z4930 u112 112),Z1101,Z1101⟩,⟨Z1951,Z6406,Z1951,Z1951⟩,⟨(R u121 Z2934 121),(R Z7172 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R Z517 u27 27) u43 43),Z4188,(R (R Z517 u27 27) u43 43),(R (R Z517 u27 27) u43 43)⟩,⟨Z1299,Z5302,Z1299,Z1299⟩,⟨(R u106 Z2179 106),(R Z6568 u64 64),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R Z3233 u64 64),(R (R Z7565 u47 47) u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z671,(R Z4626 u109 109),Z671,Z671⟩,⟨Z1509,(R (R Z5820 u109 109) u112 112),Z1509,Z1509⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6767,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3498,(R Z7791 u47 47),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3794,(R u4 Z151 4),(R u4 Z151 4)⟩,⟨(R u4 Z978 4),(R (R Z4797 u78 78) u90 90),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1814,Z6178,Z1814,Z1814⟩,⟨(R u53 Z2759 53),(R (R Z7035 u47 47) u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z327,(R (R Z4023 u78 78) u112 112),Z327,Z327⟩,⟨Z1129,(R Z5034 u109 109),Z1129,Z1129⟩,⟨Z1984,Z6454,Z1984,Z1984⟩,⟨(R u121 (R u106 Z2978 106) 121),(R Z7247 u64 64),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4266 u90 90),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u91 Z1379 91),(R (R (R Z5390 u90 90) u109 109) u112 112),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R (R u107 (R Z2241 u105 105) 107) u123 123),(R Z6626 u64 64),(R (R u107 (R Z2241 u105 105) 107) u123 123),(R (R u107 (R Z2241 u105 105) 107) u123 123)⟩,⟨Z3321,Z7646,Z3321,Z3321⟩⟩,⟨⟨Z748,(R Z4672 u112 112),Z748,Z748⟩,⟨(R (R Z1550 u78 78) u96 96),Z5861,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2601,Z6819,Z2601,Z2601⟩,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3637,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u16 Z773 16),(R Z4733 u78 78),(R u16 Z773 16),(R u16 Z773 16)⟩,⟨(R u91 Z1596 91),Z6010,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2665 u123 123),Z6854,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R u68 Z172 68),Z3862,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u53 Z1027 53),(R Z4853 u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1863 68),Z6253,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2847 117),Z7097,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u68 Z372 68),Z4050,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1176,Z5114,Z1176,Z1176⟩,⟨Z2026,Z6518,Z2026,Z2026⟩,⟨(R Z3101 u123 123),Z7339,(R Z3101 u123 123),(R Z3101 u123 123)⟩⟩,⟨⟨Z619,Z4398,Z619,Z619⟩,⟨Z1469,(R Z5567 u112 112),Z1469,Z1469⟩,⟨(R Z2321 u47 47),(R Z6690 u47 47),(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨Z3385,(R Z7694 u47 47),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3691,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z882,(R Z4756 u78 78),Z882,Z882⟩,⟨(R u1 Z1663 1),Z6074,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u120 Z2703 120),Z6906,(R u120 Z2703 120),(R u120 Z2703 120)⟩⟩,⟨⟨(R u65 Z214 65),Z3886,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u117 Z1069 117),(R Z4891 u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1926,Z6364,Z1926,Z1926⟩,⟨(R u57 Z2916 57),(R Z7136 u64 64),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z440,(R Z4126 u90 90),Z440,Z440⟩,⟨(R u120 Z1221 120),Z5233,(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨(R u120 Z2066 120),Z6550,(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R Z3182 u64 64),(R Z7500 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u16 Z656 16),Z4510,(R u16 Z656 16),(R u16 Z656 16)⟩,⟨Z1497,(R Z5690 u112 112),Z1497,Z1497⟩,⟨(R u107 Z2444 107),Z6736,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3443,Z7746,Z3443,Z3443⟩⟩⟩,⟨⟨⟨Z88,Z3756,Z88,Z88⟩,⟨(R Z941 u27 27),(R Z4779 u78 78),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u106 Z1755 106),Z6132,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u53 Z2736 53),Z6976,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R Z280 u78 78),(R Z3994 u78 78),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1107,(R Z4951 u90 90),Z1107,Z1107⟩,⟨Z1957,Z6414,Z1957,Z1957⟩,⟨(R (R u121 (R Z2945 u105 105) 121) u123 123),Z7179,(R (R u121 (R Z2945 u105 105) 121) u123 123),(R (R u121 (R Z2945 u105 105) 121) u123 123)⟩⟩,⟨⟨(R u107 Z523 107),Z4210,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1310,Z5310,Z1310,Z1310⟩,⟨(R u106 (R Z2183 u105 105) 106),Z6582,(R u106 (R Z2183 u105 105) 106),(R u106 (R Z2183 u105 105) 106)⟩,⟨Z3245,(R Z7577 u64 64),Z3245,Z3245⟩⟩,⟨⟨(R u16 Z708 16),(R Z4646 u109 109),(R u16 Z708 16),(R u16 Z708 16)⟩,⟨(R u32 Z1513 32),(R Z5825 u109 109),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6774,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3505,Z7803,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3801,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u4 Z986 4),(R (R Z4818 u78 78) u109 109),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1827 4),Z6193,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2763 53),Z7044,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z332,(R Z4027 u78 78),Z332,Z332⟩,⟨Z1143,(R Z5040 u112 112),Z1143,Z1143⟩,⟨(R Z2003 u47 47),Z6466,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u57 Z3010 57),(R Z7254 u47 47),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4286 u90 90) u112 112),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R (R u91 Z1390 91) u123 123),(R (R Z5401 u90 90) u112 112),(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,⟨(R (R Z2264 u42 42) u43 43),Z6638,(R (R Z2264 u42 42) u43 43),(R (R Z2264 u42 42) u43 43)⟩,⟨Z3337,Z7650,Z3337,Z3337⟩⟩,⟨⟨(R Z752 u80 80),Z4686,(R Z752 u80 80),(R Z752 u80 80)⟩,⟨(R u32 Z1555 32),Z5914,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R Z2609 u118 118),(R Z6828 u64 64),(R Z2609 u118 118),(R Z2609 u118 118)⟩,Z3585⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3644,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u16 Z780 16),(R Z4739 u78 78),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R Z1603 u96 96),(R Z6026 u64 64),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2670,(R Z6873 u64 64),Z2670,Z2670⟩⟩,⟨⟨(R u1 Z176 1),Z3874,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u53 Z1036 53),(R Z4858 u78 78),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u53 Z1874 53),Z6266,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u120 Z2894 120),(R Z7117 u64 64),(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨Z387,Z4078,Z387,Z387⟩,⟨Z1180,(R Z5176 u112 112),Z1180,Z1180⟩,⟨Z2032,(R Z6532 u64 64),Z2032,Z2032⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7347,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z623,Z4410,Z623,Z623⟩,⟨Z1473,Z5572,Z1473,Z1473⟩,⟨Z2352,(R Z6702 u47 47),Z2352,Z2352⟩,⟨Z3413,Z7710,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3726,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z890,(R Z4762 u78 78),Z890,Z890⟩,⟨(R u65 Z1698 65),(R Z6090 u47 47),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u120 Z2710 120),(R Z6916 u64 64),(R u120 Z2710 120),(R u120 Z2710 120)⟩⟩,⟨⟨Z228,(R Z3975 u78 78),Z228,Z228⟩,⟨Z1087,(R Z4896 u78 78),Z1087,Z1087⟩,⟨Z1935,Z6378,Z1935,Z1935⟩,⟨(R u57 Z2921 57),(R Z7144 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R Z464 u42 42),(R Z4158 u109 109),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u57 Z1242 57),Z5255,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2100 57),Z6556,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3200,Z7504,Z3200,Z3200⟩⟩,⟨⟨Z661,Z4530,Z661,Z661⟩,⟨(R u32 Z1501 32),Z5701,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R (R Z2451 u109 109) u112 112),Z6742,(R (R Z2451 u109 109) u112 112),(R (R Z2451 u109 109) u112 112)⟩,⟨Z3470,Z7755,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3762,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u91 Z954 91),(R (R Z4785 u78 78) u90 90),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R Z1787 u43 43),Z6142,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u117 Z2745 117),Z6990,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z303,(R Z4004 u78 78),Z303,Z303⟩,⟨Z1114,Z4977,Z1114,Z1114⟩,⟨Z1965,Z6430,Z1965,Z1965⟩,⟨(R u57 Z2950 57),(R Z7185 u47 47),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u107 (R u91 Z535 91) 107),Z4230,(R u107 (R u91 Z535 91) 107),(R u107 (R u91 Z535 91) 107)⟩,⟨Z1314,(R Z5334 u90 90),Z1314,Z1314⟩,⟨(R u106 (R Z2187 u105 105) 106),(R Z6598 u64 64),(R u106 (R Z2187 u105 105) 106),(R u106 (R Z2187 u105 105) 106)⟩,⟨(R Z3263 u123 123),Z7592,(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩,⟨⟨Z716,(R Z4652 u112 112),Z716,Z716⟩,⟨Z1517,(R Z5842 u112 112),Z1517,Z1517⟩,⟨Z2573,Z6795,Z2573,Z2573⟩,⟨Z3528,(R Z7839 u64 64),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3809,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z992,(R Z4823 u78 78),Z992,Z992⟩,⟨(R u4 Z1834 4),Z6202,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2819 53),Z7056,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u16 (R u4 Z339 4) 16),(R Z4032 u78 78),(R u16 (R u4 Z339 4) 16),(R u16 (R u4 Z339 4) 16)⟩,⟨Z1154,Z5048,Z1154,Z1154⟩,⟨Z2008,(R Z6482 u47 47),Z2008,Z2008⟩,⟨(R Z3074 u64 64),Z7260,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4294 u90 90),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1394,(R Z5407 u90 90),Z1394,Z1394⟩,⟨(R u107 (R u106 Z2270 106) 107),(R Z6652 u64 64),(R u107 (R u106 Z2270 106) 107),(R u107 (R u106 Z2270 106) 107)⟩,⟨Z3352,Z7663,Z3352,Z3352⟩⟩,⟨⟨(R Z756 u80 80),Z4691,(R Z756 u80 80),(R Z756 u80 80)⟩,⟨(R u32 Z1562 32),Z5966,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2622,Z6833,Z2622,Z2622⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3671,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z840 65),(R Z4745 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u32 (R u16 Z1612 16) 32),Z6038,(R u32 (R u16 Z1612 16) 32),(R u32 (R u16 Z1612 16) 32)⟩,⟨Z2681,Z6884,Z2681,Z2681⟩⟩,⟨⟨(R u1 Z188 1),Z3878,(R u1 Z188 1),(R u1 Z188 1)⟩,⟨(R u117 Z1053 117),(R (R Z4880 u78 78) u109 109),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u117 Z1900 117),(R Z6282 u47 47),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u120 Z2904 120),Z7126,(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4095 u112 112),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u32 Z1187 32),Z5185,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R Z2051 u56 56),Z6538,(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7356,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),Z4420,(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨Z1478,Z5579,Z1478,Z1478⟩,⟨Z2362,(R Z6712 u64 64),Z2362,Z2362⟩,⟨Z3420,(R Z7726 u64 64),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3733,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z914 u90 90),(R Z4767 u78 78),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R Z1734 u42 42),Z6102,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u53 Z2725 53),Z6923,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z251,(R Z3981 u78 78),Z251,Z251⟩,⟨Z1095,(R Z4903 u78 78),Z1095,Z1095⟩,⟨Z1942,Z6394,Z1942,Z1942⟩,⟨(R u57 Z2928 57),(R Z7167 u47 47),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z4170,(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5293 u112 112),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u106 Z2175 106),Z6562,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨Z3207,(R Z7521 u64 64),Z3207,Z3207⟩⟩,⟨⟨(R u16 Z665 16),Z4550,(R u16 Z665 16),(R u16 Z665 16)⟩,⟨Z1505,Z5745,Z1505,Z1505⟩,⟨(R u16 Z2472 16),(R Z6747 u64 64),(R u16 Z2472 16),(R u16 Z2472 16)⟩,⟨Z3488,(R Z7765 u64 64),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3778,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z966,(R (R (R Z4792 u78 78) u90 90) u112 112),Z966,Z966⟩,⟨(R Z1791 u43 43),(R Z6158 u47 47),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u117 Z2750 117),(R Z7000 u64 64),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z316,(R (R Z4018 u78 78) u109 109),Z316,Z316⟩,⟨(R Z1125 u118 118),Z5001,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R Z1974 u118 118),(R Z6446 u64 64),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u121 Z2973 121),Z7228,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u16 (R u4 Z551 4) 16),Z4250,(R u16 (R u4 Z551 4) 16),(R u16 (R u4 Z551 4) 16)⟩,⟨(R u91 Z1372 91),(R Z5362 u90 90),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u107 Z2233 107),Z6610,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u120 Z3301 120),(R Z7642 u64 64),(R u120 Z3301 120),(R u120 Z3301 120)⟩⟩,⟨⟨Z744,(R Z4656 u112 112),Z744,Z744⟩,⟨Z1535,(R Z5850 u112 112),Z1535,Z1535⟩,⟨Z2582,Z6802,Z2582,Z2582⟩,Z3538⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3837,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u68 Z1006 68),(R (R Z4842 u78 78) u112 112),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1848 68),Z6218,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u120 (R u117 Z2833 117) 120),Z7064,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4040 u78 78),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1162,Z5072,Z1162,Z1162⟩,⟨Z2013,(R Z6492 u64 64),Z2013,Z2013⟩,⟨Z3091,(R (R Z7291 u47 47) u64 64),Z3091,Z3091⟩⟩,⟨⟨Z599,(R Z4308 u90 90),Z599,Z599⟩,⟨(R u32 Z1413 32),(R Z5417 u90 90),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u107 Z2278 107),Z6666,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3359,(R Z7681 u64 64),Z3359,Z3359⟩⟩,⟨⟨(R u32 (R u16 Z764 16) 32),Z4704,(R u32 (R u16 Z764 16) 32),(R u32 (R u16 Z764 16) 32)⟩,⟨Z1569,Z5986,Z1569,Z1569⟩,⟨Z2639,Z6842,Z2639,Z2639⟩,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3632,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u32 (R u16 Z770 16) 32),Z4728,(R u32 (R u16 Z770 16) 32),(R u32 (R u16 Z770 16) 32)⟩,⟨Z1593,Z5998,Z1593,Z1593⟩,⟨(R Z2661 u123 123),(R Z6847 u64 64),(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨(R u68 Z169 68),Z3859,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u68 Z1015 68),(R Z4848 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1859 68),Z6242,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2844 117),Z7087,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4046 u78 78),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1172,(R Z5108 u112 112),Z1172,Z1172⟩,⟨Z2021,Z6506,Z2021,Z2021⟩,⟨Z3098,Z7332,Z3098,Z3098⟩⟩,⟨⟨Z609,(R Z4394 u112 112),Z609,Z609⟩,⟨Z1447,(R (R Z5559 u109 109) u112 112),Z1447,Z1447⟩,⟨(R Z2318 u47 47),Z6682,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3378,Z7691,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3686,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z873,(R Z4751 u78 78),Z873,Z873⟩,⟨(R u32 (R u16 Z1623 16) 32),Z6061,(R u32 (R u16 Z1623 16) 32),(R u32 (R u16 Z1623 16) 32)⟩,⟨Z2694,Z6901,Z2694,Z2694⟩⟩,⟨⟨(R u65 Z208 65),Z3883,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u117 Z1064 117),(R (R Z4886 u78 78) u112 112),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z1919 u109 109),Z6358,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u120 (R Z2909 u118 118) 120),Z7133,(R u120 (R Z2909 u118 118) 120),(R u120 (R Z2909 u118 118) 120)⟩⟩,⟨⟨(R u65 Z427 65),Z4118,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u120 Z1212 120),Z5224,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R Z2056 u56 56),Z6546,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R Z3179 u64 64),Z7365,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u16 Z653 16),Z4494,(R u16 Z653 16),(R u16 Z653 16)⟩,⟨Z1490,(R Z5685 u109 109),Z1490,Z1490⟩,⟨(R Z2374 u42 42),Z6727,(R Z2374 u42 42),(R Z2374 u42 42)⟩,⟨Z3428,Z7739,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3741,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z930,(R (R Z4776 u78 78) u109 109),Z930,Z930⟩,⟨(R u106 Z1746 106),Z6126,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u53 Z2731 53),(R Z6958 u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R Z276 u78 78),(R (R Z3986 u78 78) u90 90),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1102,Z4936,Z1102,Z1102⟩,⟨Z1952,Z6409,Z1952,Z1952⟩,⟨(R u121 Z2939 121),Z7176,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R (R Z518 u27 27) u43 43),(R Z4190 u90 90),(R (R Z518 u27 27) u43 43),(R (R Z518 u27 27) u43 43)⟩,⟨Z1300,Z5304,Z1300,Z1300⟩,⟨(R u106 Z2180 106),Z6570,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R (R Z3234 u47 47) u64 64),Z7567,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨Z705,(R Z4630 u109 109),Z705,Z705⟩,⟨Z1510,(R (R Z5821 u109 109) u112 112),Z1510,Z1510⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6768,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3500,(R Z7793 u64 64),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3795,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u4 Z980 4),(R (R Z4798 u78 78) u90 90),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1818,Z6182,Z1818,Z1818⟩,⟨(R u53 Z2760 53),(R Z7036 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z328,(R (R Z4024 u78 78) u112 112),Z328,Z328⟩,⟨Z1134,(R Z5036 u112 112),Z1134,Z1134⟩,⟨(R Z1998 u47 47),Z6456,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u121 (R u106 Z2980 106) 121),Z7248,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4270 u90 90),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u91 Z1381 91),(R (R Z5397 u90 90) u112 112),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2242,(R Z6628 u64 64),Z2242,Z2242⟩,⟨Z3323,Z7647,Z3323,Z3323⟩⟩,⟨⟨Z749,Z4674,Z749,Z749⟩,⟨(R (R Z1551 u78 78) u90 90),Z5862,(R (R Z1551 u78 78) u90 90),(R (R Z1551 u78 78) u90 90)⟩,⟨Z2602,Z6820,Z2602,Z2602⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3639,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u32 (R u16 Z774 16) 32),(R Z4734 u78 78),(R u32 (R u16 Z774 16) 32),(R u32 (R u16 Z774 16) 32)⟩,⟨(R u91 Z1597 91),Z6014,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2666,(R Z6855 u64 64),Z2666,Z2666⟩⟩,⟨⟨(R u68 Z173 68),Z3866,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u53 Z1030 53),(R Z4854 u78 78),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u68 Z1864 68),Z6254,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2848 117),Z7107,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u68 Z373 68),Z4054,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1177,(R Z5131 u112 112),Z1177,Z1177⟩,⟨Z2027,(R Z6522 u47 47),Z2027,Z2027⟩,⟨(R Z3102 u123 123),(R Z7342 u64 64),(R Z3102 u123 123),(R Z3102 u123 123)⟩⟩,⟨⟨Z620,Z4400,Z620,Z620⟩,⟨Z1470,(R Z5569 u112 112),Z1470,Z1470⟩,⟨Z2348,Z6694,Z2348,Z2348⟩,⟨Z3386,Z7695,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3692,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z885,(R Z4757 u78 78),Z885,Z885⟩,⟨(R u1 Z1677 1),Z6078,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2706,Z6907,Z2706,Z2706⟩⟩,⟨⟨(R u65 Z218 65),(R Z3947 u112 112),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1070,(R Z4892 u78 78),Z1070,Z1070⟩,⟨Z1929,Z6366,Z1929,Z1929⟩,⟨(R u57 Z2917 57),Z7137,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z446,Z4134,Z446,Z446⟩,⟨(R u120 Z1224 120),Z5234,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u120 Z2068 120),Z6552,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨Z3183,Z7501,Z3183,Z3183⟩⟩,⟨⟨Z657,(R Z4522 u109 109),Z657,Z657⟩,⟨Z1498,(R Z5691 u112 112),Z1498,Z1498⟩,⟨(R u107 Z2445 107),Z6738,(R u107 Z2445 107),(R u107 Z2445 107)⟩,⟨Z3445,(R Z7747 u64 64),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3758,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z942 u27 27),(R Z4781 u78 78),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1761,Z6134,Z1761,Z1761⟩,⟨(R u117 Z2742 117),(R Z6981 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z281,(R Z3996 u78 78),Z281,Z281⟩,⟨Z1108,(R Z4972 u112 112),Z1108,Z1108⟩,⟨Z1959,Z6418,Z1959,Z1959⟩,⟨Z2946,Z7182,Z2946,Z2946⟩⟩,⟨⟨(R u91 Z525 91),(R Z4222 u109 109),(R u91 Z525 91),(R u91 Z525 91)⟩,⟨Z1311,Z5311,Z1311,Z1311⟩,⟨(R u106 (R Z2184 u105 105) 106),Z6586,(R u106 (R Z2184 u105 105) 106),(R u106 (R Z2184 u105 105) 106)⟩,⟨Z3247,Z7586,Z3247,Z3247⟩⟩,⟨⟨(R u16 Z710 16),(R Z4649 u112 112),(R u16 Z710 16),(R u16 Z710 16)⟩,⟨(R u32 Z1514 32),(R Z5838 u112 112),(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6775,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3506,Z7806,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3803,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u4 Z987 4),(R (R Z4819 u78 78) u112 112),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1828 4),Z6194,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2806,Z7048,Z2806,Z2806⟩⟩,⟨⟨Z333,(R Z4028 u78 78),Z333,Z333⟩,⟨Z1146,(R Z5041 u112 112),Z1146,Z1146⟩,⟨Z2004,Z6470,Z2004,Z2004⟩,⟨Z3052,Z7255,Z3052,Z3052⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4288 u90 90) u112 112),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R (R u91 Z1391 91) u123 123),(R (R Z5402 u90 90) u112 112),(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨(R (R Z2266 u42 42) u43 43),(R Z6642 u47 47),(R (R Z2266 u42 42) u43 43),(R (R Z2266 u42 42) u43 43)⟩,⟨Z3339,(R Z7651 u64 64),Z3339,Z3339⟩⟩,⟨⟨(R Z753 u80 80),Z4688,(R Z753 u80 80),(R Z753 u80 80)⟩,⟨(R u32 Z1556 32),Z5954,(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2610,Z6829,Z2610,Z2610⟩,Z3586⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3645,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z814 1),(R Z4740 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u32 Z1608 32),(R Z6028 u64 64),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2674,(R Z6878 u47 47),Z2674,Z2674⟩⟩,⟨⟨(R u1 Z180 1),Z3875,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u53 Z1038 53),(R (R (R Z4876 u78 78) u109 109) u112 112),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u53 Z1879 53),Z6270,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u120 Z2895 120),Z7118,(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4090 u109 109),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1181,(R Z5177 u112 112),Z1181,Z1181⟩,⟨Z2035,Z6533,Z2035,Z2035⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7349,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z637,Z4414,Z637,Z637⟩,⟨Z1474,Z5574,Z1474,Z1474⟩,⟨Z2356,(R (R Z6706 u47 47) u64 64),Z2356,Z2356⟩,⟨Z3415,(R Z7711 u64 64),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3727,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z903,(R Z4763 u78 78),Z903,Z903⟩,⟨(R Z1706 u105 105),Z6094,(R Z1706 u105 105),(R Z1706 u105 105)⟩,⟨Z2716,Z6920,Z2716,Z2716⟩⟩,⟨⟨Z248,(R Z3976 u78 78),Z248,Z248⟩,⟨Z1088,(R Z4897 u78 78),Z1088,Z1088⟩,⟨Z1937,Z6382,Z1937,Z1937⟩,⟨(R u57 Z2922 57),(R Z7151 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R Z465 u42 42),(R Z4162 u112 112),(R Z465 u42 42),(R Z465 u42 42)⟩,⟨(R u57 Z1245 57),Z5266,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u57 Z2102 57),(R Z6557 u47 47),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3203,Z7510,Z3203,Z3203⟩⟩,⟨⟨Z662,Z4534,Z662,Z662⟩,⟨(R u32 Z1502 32),Z5706,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2465,Z6744,Z2465,Z2465⟩,⟨Z3471,(R Z7758 u64 64),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3763,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z956,(R (R Z4787 u78 78) u90 90),Z956,Z956⟩,⟨Z1788,Z6146,Z1788,Z1788⟩,⟨(R u117 Z2747 117),(R Z6991 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z304,(R Z4006 u78 78),Z304,Z304⟩,⟨Z1116,(R Z4994 u109 109),Z1116,Z1116⟩,⟨Z1968,Z6434,Z1968,Z1968⟩,⟨(R u57 Z2951 57),(R Z7187 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u107 (R u91 Z538 91) 107),Z4234,(R u107 (R u91 Z538 91) 107),(R u107 (R u91 Z538 91) 107)⟩,⟨(R u91 Z1368 91),(R Z5338 u90 90),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u107 Z2220 107),(R Z6600 u64 64),(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨Z3291,(R Z7596 u64 64),Z3291,Z3291⟩⟩,⟨⟨Z722,(R Z4653 u112 112),Z722,Z722⟩,⟨Z1518,(R Z5844 u112 112),Z1518,Z1518⟩,⟨Z2576,Z6796,Z2576,Z2576⟩,⟨Z3530,(R Z7851 u64 64),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3823,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u68 Z999 68),(R Z4824 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1836 4),Z6206,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2820 53),Z7057,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4037 u78 78),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1158,Z5049,Z1158,Z1158⟩,⟨Z2009,Z6486,Z2009,Z2009⟩,⟨(R Z3075 u64 64),Z7261,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4302 u90 90),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u32 Z1405 32),(R Z5410 u90 90),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R u107 (R u106 Z2271 106) 107),Z6654,(R u107 (R u106 Z2271 106) 107),(R u107 (R u106 Z2271 106) 107)⟩,⟨Z3353,(R Z7666 u64 64),Z3353,Z3353⟩⟩,⟨⟨Z757,Z4692,Z757,Z757⟩,⟨(R u32 Z1563 32),Z5974,(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨Z2623,Z6837,Z2623,Z2623⟩,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3675,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z843 65),(R Z4746 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u32 (R u16 Z1614 16) 32),Z6046,(R u32 (R u16 Z1614 16) 32),(R u32 (R u16 Z1614 16) 32)⟩,⟨(R Z2689 u56 56),Z6891,(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨(R u1 Z192 1),Z3879,(R u1 Z192 1),(R u1 Z192 1)⟩,⟨(R u117 Z1056 117),(R (R Z4881 u78 78) u109 109),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 Z1903 117),Z6286,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u120 Z2905 120),(R Z7127 u64 64),(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4096 u112 112),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u32 Z1193 32),Z5186,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2052,Z6541,Z2052,Z2052⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7357,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),Z4470,(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨Z1479,Z5586,Z1479,Z1479⟩,⟨Z2363,Z6713,Z2363,Z2363⟩,⟨Z3422,(R Z7729 u64 64),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3735,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z915 u90 90),(R (R Z4768 u78 78) u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1735,Z6106,Z1735,Z1735⟩,⟨(R u53 Z2726 53),(R Z6929 u47 47),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z254,(R Z3982 u78 78),Z254,Z254⟩,⟨Z1097,Z4907,Z1097,Z1097⟩,⟨Z1945,(R Z6398 u64 64),Z1945,Z1945⟩,⟨(R u57 Z2929 57),Z7168,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z493,Z4178,Z493,Z493⟩,⟨(R u121 Z1279 121),(R Z5295 u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u106 Z2176 106),Z6564,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R Z3209 u118 118),(R Z7530 u64 64),(R Z3209 u118 118),(R Z3209 u118 118)⟩⟩,⟨⟨(R u16 Z666 16),Z4552,(R u16 Z666 16),(R u16 Z666 16)⟩,⟨Z1506,Z5750,Z1506,Z1506⟩,⟨(R (R Z2475 u47 47) u64 64),Z6748,(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,⟨Z3489,(R (R Z7767 u47 47) u64 64),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3780,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z970,(R (R Z4793 u78 78) u90 90),Z970,Z970⟩,⟨(R u107 Z1802 107),Z6162,(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨(R u117 Z2751 117),(R Z7015 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z321,(R (R Z4020 u78 78) u109 109),Z321,Z321⟩,⟨(R Z1126 u118 118),(R Z5005 u112 112),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R Z1975 u118 118),(R Z6448 u64 64),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u121 Z2974 121),(R Z7237 u64 64),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u4 Z554 4),Z4252,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u91 Z1373 91),(R (R Z5366 u90 90) u112 112),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R (R u107 (R Z2236 u105 105) 107) u123 123),Z6614,(R (R u107 (R Z2236 u105 105) 107) u123 123),(R (R u107 (R Z2236 u105 105) 107) u123 123)⟩,⟨(R (R Z3313 u96 96) u112 112),Z7643,(R (R Z3313 u96 96) u112 112),(R (R Z3313 u96 96) u112 112)⟩⟩,⟨⟨Z745,(R Z4664 u112 112),Z745,Z745⟩,⟨(R (R (R Z1547 u78 78) u90 90) u96 96),(R Z5851 u112 112),(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96)⟩,⟨Z2584,(R Z6805 u64 64),Z2584,Z2584⟩,Z3540⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3839,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u68 Z1008 68),(R Z4843 u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1851 68),(R Z6222 u47 47),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u120 (R u117 Z2834 117) 120),(R Z7067 u64 64),(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4041 u78 78),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1163,(R Z5074 u90 90),Z1163,Z1163⟩,⟨Z2014,Z6493,Z2014,Z2014⟩,⟨Z3093,Z7310,Z3093,Z3093⟩⟩,⟨⟨Z602,(R Z4310 u90 90),Z602,Z602⟩,⟨(R Z1418 u27 27),(R Z5525 u112 112),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R u106 Z2282 106),(R Z6670 u64 64),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3372,(R Z7684 u64 64),Z3372,Z3372⟩⟩,⟨⟨(R u16 Z765 16),Z4706,(R u16 Z765 16),(R u16 Z765 16)⟩,⟨Z1573,Z5989,Z1573,Z1573⟩,⟨Z2646,Z6843,Z2646,Z2646⟩,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3633,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u16 Z771 16),Z4730,(R u16 Z771 16),(R u16 Z771 16)⟩,⟨Z1594,Z6002,Z1594,Z1594⟩,⟨Z2662,Z6848,Z2662,Z2662⟩⟩,⟨⟨(R u68 Z170 68),Z3860,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u68 Z1016 68),(R (R Z4851 u78 78) u109 109),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1860 68),Z6246,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2845 117),Z7091,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4047 u78 78),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1174,Z5109,Z1174,Z1174⟩,⟨Z2023,Z6510,Z2023,Z2023⟩,⟨(R Z3099 u123 123),Z7333,(R Z3099 u123 123),(R Z3099 u123 123)⟩⟩,⟨⟨Z615,(R Z4395 u112 112),Z615,Z615⟩,⟨Z1450,(R Z5560 u109 109),Z1450,Z1450⟩,⟨(R Z2319 u47 47),(R Z6686 u64 64),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3382,Z7692,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3689,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z877,(R (R Z4752 u78 78) u90 90),Z877,Z877⟩,⟨(R (R u32 Z1628 32) u64 64),Z6062,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨(R u120 Z2697 120),Z6904,(R u120 Z2697 120),(R u120 Z2697 120)⟩⟩,⟨⟨(R u65 Z212 65),Z3884,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u117 Z1065 117),(R (R Z4887 u78 78) u112 112),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1924,Z6361,Z1924,Z1924⟩,⟨(R u120 (R Z2911 u118 118) 120),(R Z7134 u47 47),(R u120 (R Z2911 u118 118) 120),(R u120 (R Z2911 u118 118) 120)⟩⟩,⟨⟨(R u65 Z430 65),Z4120,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u120 Z1215 120),(R Z5228 u112 112),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨(R u120 Z2059 120),Z6548,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R Z3180 u64 64),Z7366,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u16 Z654 16),Z4502,(R u16 Z654 16),(R u16 Z654 16)⟩,⟨Z1495,(R Z5687 u112 112),Z1495,Z1495⟩,⟨(R u106 Z2391 106),Z6732,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3430,(R Z7740 u64 64),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3745,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z938 u27 27),(R (R Z4777 u78 78) u112 112),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u106 Z1749 106),Z6129,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u53 Z2732 53),(R Z6970 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z277,(R (R Z3987 u78 78) u90 90),Z277,Z277⟩,⟨Z1104,(R Z4938 u90 90),Z1104,Z1104⟩,⟨Z1954,Z6410,Z1954,Z1954⟩,⟨(R u121 Z2941 121),Z7177,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R (R Z519 u27 27) u43 43),Z4198,(R (R Z519 u27 27) u43 43),(R (R Z519 u27 27) u43 43)⟩,⟨Z1302,Z5305,Z1302,Z1302⟩,⟨(R u106 Z2181 106),Z6574,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R (R Z3235 u47 47) u64 64),Z7568,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R u16 Z706 16),(R Z4638 u109 109),(R u16 Z706 16),(R u16 Z706 16)⟩,⟨(R u32 Z1511 32),(R (R Z5822 u109 109) u112 112),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6769,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3501,(R (R Z7795 u47 47) u64 64),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3799,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u4 Z982 4),(R Z4814 u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1822 4),Z6186,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2761 53),Z7042,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z329,(R Z4025 u78 78),Z329,Z329⟩,⟨Z1135,(R Z5037 u112 112),Z1135,Z1135⟩,⟨Z2000,Z6458,Z2000,Z2000⟩,⟨(R u57 Z3000 57),Z7251,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u16 (R u4 Z563 4) 16),(R Z4272 u90 90),(R u16 (R u4 Z563 4) 16),(R u16 (R u4 Z563 4) 16)⟩,⟨(R u91 Z1384 91),(R (R Z5398 u90 90) u112 112),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2259,Z6630,Z2259,Z2259⟩,⟨Z3325,Z7648,Z3325,Z3325⟩⟩,⟨⟨Z750,Z4682,Z750,Z750⟩,⟨(R (R (R Z1552 u78 78) u90 90) u96 96),Z5866,(R (R (R Z1552 u78 78) u90 90) u96 96),(R (R (R Z1552 u78 78) u90 90) u96 96)⟩,⟨(R Z2607 u118 118),Z6821,(R Z2607 u118 118),(R Z2607 u118 118)⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3641,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u32 (R u16 Z777 16) 32),(R (R Z4735 u78 78) u90 90),(R u32 (R u16 Z777 16) 32),(R u32 (R u16 Z777 16) 32)⟩,⟨(R u91 Z1598 91),(R Z6018 u47 47),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2668,(R Z6862 u64 64),Z2668,Z2668⟩⟩,⟨⟨(R u68 Z174 68),Z3868,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u53 Z1032 53),(R Z4856 u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1865,Z6256,Z1865,Z1865⟩,⟨(R u120 Z2890 120),Z7108,(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4058 u90 90),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1178,(R Z5172 u112 112),Z1178,Z1178⟩,⟨Z2029,Z6526,Z2029,Z2029⟩,⟨(R Z3103 u123 123),Z7343,(R Z3103 u123 123),(R Z3103 u123 123)⟩⟩,⟨⟨Z621,Z4402,Z621,Z621⟩,⟨Z1471,(R Z5570 u112 112),Z1471,Z1471⟩,⟨Z2350,(R Z6698 u64 64),Z2350,Z2350⟩,⟨Z3390,(R Z7696 u64 64),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3696,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z887,(R (R Z4760 u78 78) u109 109),Z887,Z887⟩,⟨(R u65 Z1689 65),Z6082,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2707,Z6908,Z2707,Z2707⟩⟩,⟨⟨(R u65 Z219 65),(R Z3973 u78 78),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1076,(R Z4893 u78 78),Z1076,Z1076⟩,⟨Z1931,Z6370,Z1931,Z1931⟩,⟨(R u57 Z2918 57),Z7141,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z461,Z4142,Z461,Z461⟩,⟨(R Z1229 u96 96),(R Z5250 u109 109),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u120 Z2072 120),Z6553,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨Z3196,Z7502,Z3196,Z3196⟩⟩,⟨⟨Z658,(R Z4526 u112 112),Z658,Z658⟩,⟨Z1499,(R Z5692 u112 112),Z1499,Z1499⟩,⟨(R u107 Z2446 107),Z6739,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3446,(R Z7753 u64 64),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3759,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z943 u27 27),(R Z4782 u78 78),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1765,Z6138,Z1765,Z1765⟩,⟨(R u117 Z2743 117),Z6983,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z301,(R Z4002 u78 78),Z301,Z301⟩,⟨Z1110,Z4973,Z1110,Z1110⟩,⟨Z1961,Z6422,Z1961,Z1961⟩,⟨(R u57 Z2947 57),Z7183,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u91 Z531 91),(R Z4226 u112 112),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨Z1312,Z5312,Z1312,Z1312⟩,⟨(R u106 (R Z2185 u105 105) 106),(R Z6590 u47 47),(R u106 (R Z2185 u105 105) 106),(R u106 (R Z2185 u105 105) 106)⟩,⟨(R Z3258 u123 123),(R Z7587 u64 64),(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩,⟨⟨(R u16 Z711 16),(R Z4650 u112 112),(R u16 Z711 16),(R u16 Z711 16)⟩,⟨(R u32 Z1515 32),(R Z5840 u112 112),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6776 u47 47),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3512,Z7810,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3806,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u4 Z989 4),(R Z4820 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1831 4),Z6196,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2817 53),Z7049,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z334,(R Z4030 u78 78),Z334,Z334⟩,⟨Z1151,Z5042,Z1151,Z1151⟩,⟨Z2005,Z6474,Z2005,Z2005⟩,⟨Z3072,(R Z7256 u64 64),Z3072,Z3072⟩⟩,⟨⟨(R u68 Z580 68),(R Z4290 u90 90),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R (R u91 Z1392 91) u123 123),(R Z5405 u90 90),(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨(R Z2267 u43 43),Z6646,(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨Z3341,(R Z7659 u64 64),Z3341,Z3341⟩⟩,⟨⟨(R Z754 u80 80),Z4689,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u32 Z1557 32),Z5958,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R Z2611 u118 118),Z6830,(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3647,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z823 1),(R (R Z4743 u78 78) u109 109),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u32 (R u16 Z1609 16) 32),Z6030,(R u32 (R u16 Z1609 16) 32),(R u32 (R u16 Z1609 16) 32)⟩,⟨Z2675,Z6879,Z2675,Z2675⟩⟩,⟨⟨(R u1 Z181 1),Z3876,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R u53 Z1039 53),(R (R Z4877 u78 78) u109 109),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u53 Z1885 53),Z6274,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u120 Z2902 120),Z7120,(R u120 Z2902 120),(R u120 Z2902 120)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4093 u112 112),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1182,Z5181,Z1182,Z1182⟩,⟨Z2041,Z6534,Z2041,Z2041⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7352 u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z639,Z4416,Z639,Z639⟩,⟨Z1475,Z5575,Z1475,Z1475⟩,⟨Z2357,(R (R Z6708 u47 47) u64 64),Z2357,Z2357⟩,⟨Z3417,(R Z7717 u64 64),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3729,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z911 u90 90),(R Z4765 u78 78),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨Z1712,(R Z6098 u64 64),Z1712,Z1712⟩,⟨(R u53 Z2721 53),Z6921,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z249,(R Z3978 u78 78),Z249,Z249⟩,⟨Z1090,(R Z4901 u78 78),Z1090,Z1090⟩,⟨Z1939,Z6386,Z1939,Z1939⟩,⟨(R u57 Z2926 57),Z7159,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R Z466 u42 42),(R Z4164 u112 112),(R Z466 u42 42),(R Z466 u42 42)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z5285 u109 109) u112 112),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u106 Z2173 106),(R Z6558 u47 47),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R Z3205 u118 118),(R Z7511 u64 64),(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨(R u16 Z663 16),Z4542,(R u16 Z663 16),(R u16 Z663 16)⟩,⟨(R u32 Z1503 32),(R Z5735 u112 112),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u16 Z2467 16),(R Z6745 u47 47),(R u16 Z2467 16),(R u16 Z2467 16)⟩,⟨Z3472,Z7759,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3775,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u91 Z958 91),(R (R Z4788 u78 78) u90 90),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R Z1789 u43 43),Z6150,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u117 Z2748 117),Z6995,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z306,(R Z4008 u78 78),Z306,Z306⟩,⟨Z1119,(R Z4995 u112 112),Z1119,Z1119⟩,⟨(R Z1971 u118 118),(R Z6438 u47 47),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u57 Z2953 57),(R Z7214 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z546,Z4236,Z546,Z546⟩,⟨(R u91 Z1369 91),(R Z5339 u90 90),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u107 Z2222 107),Z6602,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R u120 Z3292 120),Z7633,(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨Z742,(R Z4654 u112 112),Z742,Z742⟩,⟨Z1519,(R Z5845 u112 112),Z1519,Z1519⟩,⟨Z2579,Z6797,Z2579,Z2579⟩,Z3531⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3830,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u68 Z1002 68),(R Z4825 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1837 4),Z6210,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2821 53),Z7058,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4038 u78 78),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1160,Z5050,Z1160,Z1160⟩,⟨Z2010,(R Z6489 u64 64),Z2010,Z2010⟩,⟨(R Z3078 u64 64),(R Z7271 u64 64),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4303 u90 90),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u32 Z1407 32),(R Z5411 u90 90),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R u107 (R u106 Z2272 106) 107),Z6658,(R u107 (R u106 Z2272 106) 107),(R u107 (R u106 Z2272 106) 107)⟩,⟨Z3355,(R Z7672 u64 64),Z3355,Z3355⟩⟩,⟨⟨(R u32 (R u16 Z761 16) 32),Z4698,(R u32 (R u16 Z761 16) 32),(R u32 (R u16 Z761 16) 32)⟩,⟨Z1567,Z5978,Z1567,Z1567⟩,⟨Z2634,(R Z6838 u64 64),Z2634,Z2634⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3677,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z845 65),(R Z4748 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u32 Z1617 32),Z6050,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2690,Z6892,Z2690,Z2690⟩⟩,⟨⟨(R u65 Z202 65),Z3880,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u117 Z1058 117),(R (R Z4882 u78 78) u109 109),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 Z1907 117),(R Z6290 u64 64),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u120 (R Z2906 u118 118) 120),Z7128,(R u120 (R Z2906 u118 118) 120),(R u120 (R Z2906 u118 118) 120)⟩⟩,⟨⟨(R u65 Z418 65),Z4098,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1205 u56 56),Z5191,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R Z2053 u56 56),Z6542,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7358,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R Z4487 u112 112),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨Z1481,Z5660,Z1481,Z1481⟩,⟨Z2364,Z6717,Z2364,Z2364⟩,⟨Z3424,Z7733,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3737,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z916 u90 90),(R Z4770 u78 78),(R Z916 u90 90),(R Z916 u90 90)⟩,⟨(R Z1736 u42 42),Z6114,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u53 Z2727 53),(R Z6931 u64 64),(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨Z258,(R Z3983 u78 78),Z258,Z258⟩,⟨Z1098,(R Z4914 u112 112),Z1098,Z1098⟩,⟨Z1948,(R Z6400 u64 64),Z1948,Z1948⟩,⟨(R u121 Z2931 121),(R Z7169 u64 64),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z514 u27 27),Z4182,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u121 Z1280 121),(R Z5297 u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u106 Z2177 106),(R Z6565 u64 64),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3211,(R Z7538 u64 64),Z3211,Z3211⟩⟩,⟨⟨(R u16 Z667 16),(R (R Z4622 u109 109) u112 112),(R u16 Z667 16),(R u16 Z667 16)⟩,⟨Z1507,(R (R Z5817 u109 109) u112 112),Z1507,Z1507⟩,⟨Z2507,Z6754,Z2507,Z2507⟩,⟨Z3493,(R Z7768 u64 64),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3787,(R u4 Z148 4),(R u4 Z148 4)⟩,⟨(R u4 Z973 4),(R (R Z4794 u78 78) u90 90),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u107 Z1805 107),(R Z6166 u64 64),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R (R u117 Z2752 117) u118 118),(R Z7021 u64 64),(R (R u117 Z2752 117) u118 118),(R (R u117 Z2752 117) u118 118)⟩⟩,⟨⟨Z322,(R (R Z4021 u78 78) u112 112),Z322,Z322⟩,⟨(R Z1127 u118 118),Z5011,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R Z1976 u118 118),Z6450,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u121 (R u106 Z2975 106) 121),Z7238,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4258 u90 90),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u91 Z1375 91),(R Z5368 u90 90),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R (R u107 (R Z2238 u105 105) 107) u123 123),(R Z6618 u47 47),(R (R u107 (R Z2238 u105 105) 107) u123 123),(R (R u107 (R Z2238 u105 105) 107) u123 123)⟩,⟨Z3317,Z7644,Z3317,Z3317⟩⟩,⟨⟨Z746,(R Z4666 u112 112),Z746,Z746⟩,⟨(R (R Z1548 u90 90) u96 96),(R Z5852 u112 112),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨Z2585,Z6813,Z2585,Z2585⟩,Z3547⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3841,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u68 Z1010 68),(R Z4844 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1853 68),Z6226,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u120 (R u117 Z2835 117) 120),Z7084,(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨(R u16 (R u4 Z351 4) 16),(R Z4042 u78 78),(R u16 (R u4 Z351 4) 16),(R u16 (R u4 Z351 4) 16)⟩,⟨Z1165,(R (R Z5081 u90 90) u112 112),Z1165,Z1165⟩,⟨Z2016,Z6494,Z2016,Z2016⟩,⟨Z3095,(R Z7319 u64 64),Z3095,Z3095⟩⟩,⟨⟨Z603,(R Z4312 u90 90),Z603,Z603⟩,⟨(R u91 Z1429 91),Z5531,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u106 Z2284 106),(R Z6672 u64 64),(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3373,(R (R Z7686 u47 47) u64 64),Z3373,Z3373⟩⟩,⟨⟨(R u32 (R u16 Z766 16) 32),Z4708,(R u32 (R u16 Z766 16) 32),(R u32 (R u16 Z766 16) 32)⟩,⟨(R u91 Z1590 91),Z5990,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2649,Z6844,Z2649,Z2649⟩,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3635,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u32 (R u16 Z772 16) 32),Z4732,(R u32 (R u16 Z772 16) 32),(R u32 (R u16 Z772 16) 32)⟩,⟨Z1595,Z6006,Z1595,Z1595⟩,⟨(R Z2663 u123 123),Z6852,(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨(R u68 Z171 68),Z3861,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1023,(R (R Z4852 u78 78) u112 112),Z1023,Z1023⟩,⟨(R u68 Z1862 68),Z6250,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2846 117),(R Z7094 u64 64),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4048 u78 78),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1175,Z5113,Z1175,Z1175⟩,⟨Z2024,Z6514,Z2024,Z2024⟩,⟨(R Z3100 u123 123),Z7334,(R Z3100 u123 123),(R Z3100 u123 123)⟩⟩,⟨⟨Z618,(R Z4396 u112 112),Z618,Z618⟩,⟨Z1464,(R Z5566 u112 112),Z1464,Z1464⟩,⟨Z2320,(R Z6688 u64 64),Z2320,Z2320⟩,⟨Z3384,Z7693,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3690,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z879,(R Z4754 u78 78),Z879,Z879⟩,⟨Z1659,Z6070,Z1659,Z1659⟩,⟨(R u120 Z2699 120),Z6905,(R u120 Z2699 120),(R u120 Z2699 120)⟩⟩,⟨⟨(R u65 Z213 65),Z3885,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u117 Z1067 117),(R (R Z4888 u78 78) u112 112),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1925,Z6362,Z1925,Z1925⟩,⟨(R u57 Z2914 57),Z7135,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R Z436 u105 105),Z4122,(R Z436 u105 105),(R Z436 u105 105)⟩,⟨(R u120 Z1218 120),Z5232,(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨(R u120 Z2062 120),Z6549,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R Z3181 u64 64),(R Z7394 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u16 Z655 16),Z4506,(R u16 Z655 16),(R u16 Z655 16)⟩,⟨Z1496,(R Z5688 u112 112),Z1496,Z1496⟩,⟨(R (R (R Z2398 u78 78) u109 109) u112 112),Z6734,(R (R (R Z2398 u78 78) u109 109) u112 112),(R (R (R Z2398 u78 78) u109 109) u112 112)⟩,⟨Z3441,Z7743,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3749,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z940,(R Z4778 u78 78),Z940,Z940⟩,⟨(R u106 Z1752 106),Z6130,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u53 Z2735 53),Z6972,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R Z279 u78 78),(R (R Z3988 u78 78) u90 90),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1105,(R (R Z4945 u90 90) u112 112),Z1105,Z1105⟩,⟨Z1955,Z6412,Z1955,Z1955⟩,⟨(R u121 Z2943 121),Z7178,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u91 Z522 91),Z4206,(R u91 Z522 91),(R u91 Z522 91)⟩,⟨Z1305,Z5306,Z1305,Z1305⟩,⟨(R u106 Z2182 106),Z6578,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R Z3237 u47 47),Z7576,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R u16 Z707 16),(R Z4644 u109 109),(R u16 Z707 16),(R u16 Z707 16)⟩,⟨(R u32 Z1512 32),(R Z5823 u109 109),(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6773,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3503,(R Z7796 u64 64),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3800,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u4 Z984 4),(R Z4815 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1825 4),Z6190,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2762 53),Z7043,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z330,(R Z4026 u78 78),Z330,Z330⟩,⟨Z1137,(R Z5039 u112 112),Z1137,Z1137⟩,⟨(R Z2001 u47 47),Z6462,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u57 Z3001 57),Z7252,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u16 (R u4 Z564 4) 16),(R (R Z4282 u90 90) u109 109),(R u16 (R u4 Z564 4) 16),(R u16 (R u4 Z564 4) 16)⟩,⟨(R (R u91 Z1389 91) u123 123),(R (R Z5400 u90 90) u112 112),(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨Z2261,Z6634,Z2261,Z2261⟩,⟨Z3331,(R Z7649 u47 47),Z3331,Z3331⟩⟩,⟨⟨Z751,Z4683,Z751,Z751⟩,⟨Z1553,Z5867,Z1553,Z1553⟩,⟨(R Z2608 u118 118),Z6825,(R Z2608 u118 118),(R Z2608 u118 118)⟩,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3642,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u32 (R u16 Z778 16) 32),(R Z4737 u78 78),(R u32 (R u16 Z778 16) 32),(R u32 (R u16 Z778 16) 32)⟩,⟨Z1599,Z6022,Z1599,Z1599⟩,⟨Z2669,Z6870,Z2669,Z2669⟩⟩,⟨⟨Z175,Z3873,Z175,Z175⟩,⟨(R u53 Z1033 53),(R Z4857 u78 78),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨Z1871,Z6262,Z1871,Z1871⟩,⟨(R u120 Z2893 120),Z7114,(R u120 Z2893 120),(R u120 Z2893 120)⟩⟩,⟨⟨(R Z384 u80 80),Z4066,(R Z384 u80 80),(R Z384 u80 80)⟩,⟨Z1179,(R Z5175 u112 112),Z1179,Z1179⟩,⟨Z2030,(R Z6530 u64 64),Z2030,Z2030⟩,⟨Z3105,Z7345,Z3105,Z3105⟩⟩,⟨⟨Z622,Z4404,Z622,Z622⟩,⟨Z1472,(R Z5571 u112 112),Z1472,Z1472⟩,⟨Z2351,(R Z6700 u64 64),Z2351,Z2351⟩,⟨Z3412,(R Z7704 u64 64),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3725,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z888,(R (R Z4761 u78 78) u112 112),Z888,Z888⟩,⟨(R u65 Z1692 65),Z6086,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u120 Z2709 120),(R Z6914 u47 47),(R u120 Z2709 120),(R u120 Z2709 120)⟩⟩,⟨⟨Z225,(R Z3974 u78 78),Z225,Z225⟩,⟨Z1077,(R Z4895 u78 78),Z1077,Z1077⟩,⟨Z1933,Z6374,Z1933,Z1933⟩,⟨(R u57 Z2920 57),Z7143,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R Z462 u42 42),Z4146,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1235,(R Z5251 u112 112),Z1235,Z1235⟩,⟨(R Z2078 u112 112),Z6554,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨Z3197,Z7503,Z3197,Z3197⟩⟩,⟨⟨Z659,(R Z4528 u112 112),Z659,Z659⟩,⟨Z1500,Z5699,Z1500,Z1500⟩,⟨Z2447,Z6740,Z2447,Z2447⟩,⟨Z3469,Z7754,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3760,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u91 Z948 91),(R Z4783 u78 78),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1771,Z6140,Z1771,Z1771⟩,⟨(R u117 Z2744 117),Z6984,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z302,(R Z4003 u78 78),Z302,Z302⟩,⟨Z1113,Z4976,Z1113,Z1113⟩,⟨Z1963,Z6426,Z1963,Z1963⟩,⟨(R u57 Z2948 57),Z7184,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u107 Z532 107),(R Z4228 u112 112),(R u107 Z532 107),(R u107 Z532 107)⟩,⟨Z1313,(R (R Z5333 u90 90) u112 112),Z1313,Z1313⟩,⟨(R u106 (R Z2186 u105 105) 106),Z6594,(R u106 (R Z2186 u105 105) 106),(R u106 (R Z2186 u105 105) 106)⟩,⟨(R Z3259 u123 123),Z7591,(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩,⟨⟨(R u16 Z713 16),(R Z4651 u112 112),(R u16 Z713 16),(R u16 Z713 16)⟩,⟨(R u32 Z1516 32),(R Z5841 u112 112),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨Z2560,(R Z6778 u64 64),Z2560,Z2560⟩,⟨Z3527,Z7835,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3808,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u4 Z990 4),(R Z4821 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1833 4),Z6198,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2818 53),(R Z7052 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4031 u78 78),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1153,Z5046,Z1153,Z1153⟩,⟨Z2007,Z6478,Z2007,Z2007⟩,⟨(R Z3073 u64 64),Z7259,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4291 u90 90),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R u91 Z1393 91) u123 123),(R Z5406 u90 90),(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨(R Z2268 u42 42),(R Z6650 u64 64),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z3351,Z7662,Z3351,Z3351⟩⟩,⟨⟨(R Z755 u80 80),Z4690,(R Z755 u80 80),(R Z755 u80 80)⟩,⟨(R u32 Z1561 32),Z5962,(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨Z2613,Z6831,Z2613,Z2613⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3651,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u1 Z825 1),(R (R Z4744 u78 78) u112 112),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u32 Z1611 32),Z6034,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2680,(R Z6880 u64 64),Z2680,Z2680⟩⟩,⟨⟨(R u1 Z186 1),Z3877,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u53 Z1041 53),(R (R Z4878 u78 78) u109 109),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u53 Z1888 53),Z6278,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u120 Z2903 120),Z7124,(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4094 u112 112),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u32 Z1184 32),Z5182,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2045,Z6537,Z2045,Z2045⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7353,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R Z646 u78 78),Z4418,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1476,Z5576,Z1476,Z1476⟩,⟨Z2358,(R Z6710 u64 64),Z2358,Z2358⟩,⟨Z3418,(R Z7722 u64 64),Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z35,Z3732,Z35,Z35⟩,⟨Z913,(R Z4766 u78 78),Z913,Z913⟩,⟨Z1718,(R Z6100 u64 64),Z1718,Z1718⟩,⟨(R u53 Z2724 53),Z6922,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z250,(R Z3980 u78 78),Z250,Z250⟩,⟨Z1093,(R Z4902 u78 78),Z1093,Z1093⟩,⟨Z1941,(R Z6390 u47 47),Z1941,Z1941⟩,⟨(R u57 Z2927 57),(R Z7162 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u106 Z470 106),Z4166,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5292 u112 112),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u106 Z2174 106),Z6561,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R Z3206 u118 118),Z7520,(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨(R u16 Z664 16),Z4546,(R u16 Z664 16),(R u16 Z664 16)⟩,⟨(R u32 Z1504 32),(R Z5737 u112 112),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u16 Z2469 16),Z6746,(R u16 Z2469 16),(R u16 Z2469 16)⟩,⟨Z3475,(R Z7762 u64 64),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3776,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u91 Z961 91),(R (R (R Z4791 u78 78) u90 90) u109 109),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R Z1790 u43 43),Z6154,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u117 Z2749 117),Z6996,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z315,(R (R Z4017 u78 78) u109 109),Z315,Z315⟩,⟨(R Z1124 u118 118),Z5000,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R Z1973 u118 118),Z6442,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u57 Z2955 57),(R Z7226 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u4 Z548 4),Z4242,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u91 Z1370 91),(R (R Z5356 u90 90) u112 112),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u107 Z2224 107),Z6606,(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨(R u120 Z3295 120),Z7641,(R u120 Z3295 120),(R u120 Z3295 120)⟩⟩,⟨⟨Z743,(R Z4655 u112 112),Z743,Z743⟩,⟨Z1520,(R Z5846 u112 112),Z1520,Z1520⟩,⟨Z2581,Z6798,Z2581,Z2581⟩,Z3536⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3835,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u68 Z1004 68),(R (R Z4841 u78 78) u109 109),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1838 4),Z6214,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2822 53),Z7062,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u16 (R u4 Z345 4) 16),(R Z4039 u78 78),(R u16 (R u4 Z345 4) 16),(R u16 (R u4 Z345 4) 16)⟩,⟨Z1161,Z5055,Z1161,Z1161⟩,⟨Z2012,(R Z6490 u64 64),Z2012,Z2012⟩,⟨Z3089,(R Z7287 u47 47),Z3089,Z3089⟩⟩,⟨⟨(R Z595 u80 80),(R Z4306 u90 90),(R Z595 u80 80),(R Z595 u80 80)⟩,⟨(R u32 Z1412 32),(R Z5416 u90 90),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u107 Z2276 107),(R Z6662 u47 47),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3357,(R Z7677 u64 64),Z3357,Z3357⟩⟩,⟨⟨(R u16 Z762 16),Z4702,(R u16 Z762 16),(R u16 Z762 16)⟩,⟨Z1568,Z5982,Z1568,Z1568⟩,⟨Z2635,Z6839,Z2635,Z2635⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3680,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z854 65),(R Z4749 u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u32 (R u16 Z1618 16) 32),Z6054,(R u32 (R u16 Z1618 16) 32),(R u32 (R u16 Z1618 16) 32)⟩,⟨(R Z2691 u56 56),Z6897,(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨(R u65 Z206 65),Z3881,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u117 Z1059 117),(R (R Z4883 u78 78) u112 112),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u117 Z1909 117),Z6350,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u120 (R Z2907 u118 118) 120),Z7131,(R u120 (R Z2907 u118 118) 120),(R u120 (R Z2907 u118 118) 120)⟩⟩,⟨⟨(R u65 Z421 65),Z4102,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1209,Z5192,Z1209,Z1209⟩,⟨(R Z2054 u56 56),Z6544,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨Z3158,(R Z7361 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4488 u112 112),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1485,(R (R Z5680 u109 109) u112 112),Z1485,Z1485⟩,⟨Z2368,Z6719,Z2368,Z2368⟩,⟨Z3425,Z7737,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3738,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z917,(R Z4772 u78 78),Z917,Z917⟩,⟨(R Z1738 u42 42),Z6118,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u53 Z2728 53),Z6948,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z264,(R Z3984 u78 78),Z264,Z264⟩,⟨Z1100,Z4920,Z1100,Z1100⟩,⟨Z1949,Z6402,Z1949,Z1949⟩,⟨(R u121 Z2932 121),(R (R Z7171 u47 47) u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z515 u43 43),Z4186,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1296,Z5298,Z1296,Z1296⟩,⟨(R u106 Z2178 106),(R Z6566 u64 64),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z7545 u64 64),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u16 Z668 16),(R (R Z4624 u109 109) u112 112),(R u16 Z668 16),(R u16 Z668 16)⟩,⟨Z1508,(R (R Z5818 u109 109) u112 112),Z1508,Z1508⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6760,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3495,(R Z7775 u64 64),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3789,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨(R u4 Z976 4),(R (R Z4796 u78 78) u90 90),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u107 Z1808 107),Z6170,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u53 Z2758 53),(R Z7030 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z323,(R (R Z4022 u78 78) u112 112),Z323,Z323⟩,⟨(R Z1128 u118 118),(R (R Z5029 u109 109) u112 112),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z1977,Z6453,Z1977,Z1977⟩,⟨(R u121 Z2977 121),Z7239,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u16 (R u4 Z557 4) 16),(R Z4260 u90 90),(R u16 (R u4 Z557 4) 16),(R u16 (R u4 Z557 4) 16)⟩,⟨(R u91 Z1378 91),(R Z5372 u90 90),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R (R u107 (R Z2239 u105 105) 107) u123 123),Z6622,(R (R u107 (R Z2239 u105 105) 107) u123 123),(R (R u107 (R Z2239 u105 105) 107) u123 123)⟩,⟨Z3319,Z7645,Z3319,Z3319⟩⟩,⟨⟨Z747,(R Z4670 u112 112),Z747,Z747⟩,⟨(R (R (R Z1549 u78 78) u90 90) u96 96),Z5856,(R (R (R Z1549 u78 78) u90 90) u96 96),(R (R (R Z1549 u78 78) u90 90) u96 96)⟩,⟨Z2600,Z6818,Z2600,Z2600⟩,Z3550⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3854,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u68 Z1012 68),(R Z4846 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1854 68),(R Z6230 u64 64),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u120 (R u117 Z2836 117) 120),Z7085,(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨(R u16 (R u4 Z352 4) 16),(R Z4043 u78 78),(R u16 (R u4 Z352 4) 16),(R u16 (R u4 Z352 4) 16)⟩,⟨Z1167,(R Z5086 u90 90),Z1167,Z1167⟩,⟨Z2018,Z6498,Z2018,Z2018⟩,⟨Z3096,Z7322,Z3096,Z3096⟩⟩,⟨⟨Z607,Z4378,Z607,Z607⟩,⟨(R u91 Z1430 91),(R Z5535 u112 112),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2302,Z6674,Z2302,Z2302⟩,⟨Z3375,(R Z7687 u64 64),Z3375,Z3375⟩⟩,⟨⟨(R u16 Z767 16),Z4722,(R u16 Z767 16),(R u16 Z767 16)⟩,⟨(R u91 Z1591 91),Z5992,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2658,(R Z6845 u47 47),Z2658,Z2658⟩,Z3619⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37977 ok37977)
