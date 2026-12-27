import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1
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
private def s28038 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 810742499852582956) (lf 8191291225207982391364) (lf 90117)) (node (lf 11342766245) (lf 138546787303452) (lf 11342766245) (lf 11342766245)) (node (lf 131955422724240) (lf 891790799799894030) (lf 131955422724240) (lf 131955422724240)) (node (lf 2007219) (lf 114358739402766) (lf 2007219) (lf 2007219))) (node (node (lf 1138699) (lf 12483354682) (lf 1138699) (lf 1138699)) (node (lf 131403384938639) (lf 139649654702126) (lf 131403384938639) (lf 131403384938639)) (node (lf 1826911) (lf 1022431475763118118) (lf 1826911) (lf 1826911)) (node (lf 14093884496544902398014) (lf 7969687076654419230742) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1220629) (lf 139647037456460) (lf 1220629) (lf 1220629)) (node (lf 12550824091) (lf 16912449612) (lf 12550824091) (lf 12550824091)) (node (lf 1892455) (lf 8191020978444014092300) (lf 1892455) (lf 1892455)) (node (lf 3522875) (lf 107762474844186) (lf 3522875) (lf 3522875))) (node (node (lf 2214780943) (lf 1144046255204073477) (lf 2214780943) (lf 2214780943)) (node (lf 5436416071) (lf 125351037091916) (lf 5436416071) (lf 5436416071)) (node (lf 8389533805) (lf 8191020979543525720078) (lf 8389533805) (lf 8389533805)) (node (lf 3482023) (lf 107763145932836) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1597575) (lf 1080958477495304236) (lf 122059079008326) (lf 1597575)) (node (lf 11611234467) (lf 1117024657037197340) (lf 11611234467) (lf 11611234467)) (node (lf 134154915709076) (lf 1022438071625023508) (lf 134154915709076) (lf 134154915709076)) (node (lf 16980549861) (lf 5903651739295679725588) (lf 16980549861) (lf 16980549861))) (node (node (lf 42334217805837) (lf 16107217008) (lf 42334217805837) (lf 42334217805837)) (node (lf 16174686383) (lf 1135002771931185198) (lf 16174686383) (lf 16174686383)) (node (lf 53332690051105) (lf 1044959920468590648) (lf 53332690051105) (lf 53332690051105)) (node (lf 3211529) (lf 7674638250666331865110) (lf 3211529) (lf 3211529))) (node (node (lf 83573018345606) (lf 139646433083397) (lf 83573018345606) (lf 83573018345606)) (node (lf 4228341807) (lf 126458870415456) (lf 4228341807) (lf 4228341807)) (node (lf 66527500755045) (lf 8559982881516640485388) (lf 66527500755045) (lf 66527500755045)) (node (lf 3490125) (lf 6494001599448057430048) (lf 3490125) (lf 3490125))) (node (node (lf 10551960982613844508686) (lf 1116987273641295900) (lf 10551960982613844508686) (lf 10551960982613844508686)) (node (lf 14564335817) (lf 125351037157454) (lf 14564335817) (lf 14564335817)) (node (lf 1957999) (lf 6493947546356924235790) (lf 1957999) (lf 1957999)) (node (lf 3539325) (lf 108862791794726) (lf 3539325) (lf 3539325)))) (node (node (node (lf 1613957) (lf 1008901982968873006) (lf 1613957) (lf 1613957)) (node (lf 11068532859376786292748) (lf 131952938975276) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 66526963769417) (lf 1022418280818081818) (lf 66526963769417) (lf 66526963769417)) (node (lf 2039929) (lf 7969714097152671875092) (lf 2039929) (lf 2039929))) (node (node (lf 1187857) (lf 102260353220615) (lf 1187857) (lf 1187857)) (node (lf 837768498751226002) (lf 8264979113515059462196) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 123710025179345) (lf 1022439175163199568) (lf 123710025179345) (lf 123710025179345)) (node (lf 3473693) (lf 118757322850326) (lf 3473693) (lf 3473693))) (node (node (lf 12416393367) (lf 139646433148933) (lf 12416393367) (lf 12416393367)) (node (lf 1450145) (lf 139654083887216) (lf 1450145) (lf 1450145)) (node (lf 136904835899593) (lf 7010510422517748121612) (lf 136904835899593) (lf 136904835899593)) (node (lf 3293529) (lf 7305793446681575456800) (lf 3293529) (lf 3293529))) (node (node (lf 1351717) (lf 15301640220) (lf 1351717) (lf 1351717)) (node (lf 100344237589254090412032012) (lf 9298185957018279116896) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 17114718383) (lf 7305649321597894688782) (lf 17114718383) (lf 17114718383)) (node (lf 98964972404764) (lf 120958090969136) (lf 98964972404764) (lf 98964972404764)))) (node (node (node (lf 1106053) (lf 98961818288133) (lf 1106053) (lf 1106053)) (node (lf 34637904994343) (lf 810743595539005486) (lf 34637904994343) (lf 34637904994343)) (node (lf 14832722075) (lf 1022439171941974048) (lf 14832722075) (lf 14832722075)) (node (lf 1121531562716496056) (lf 8191210134026410508308) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 11879456909) (lf 123154228576332) (lf 11879456909) (lf 11879456909)) (node (lf 9002839869819446395028) (lf 9150666023434607001652) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1859779) (lf 6124958620587021942796) (lf 1859779) (lf 1859779)) (node (lf 3244337) (lf 91269800181786) (lf 3244337) (lf 3244337))) (node (node (lf 51129505521691) (lf 1117018059967332357) (lf 51129505521691) (lf 51129505521691)) (node (lf 15369543875) (lf 1035930175722405946) (lf 15369543875) (lf 15369543875)) (node (lf 811051) (lf 108861046964236) (lf 811051) (lf 811051)) (node (lf 3408231) (lf 118757993938976) (lf 3408231) (lf 3408231))) (node (node (lf 783718705347707014) (lf 126450682920988) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 62127843434573) (lf 1022408384273760268) (lf 62127843434573) (lf 62127843434573)) (node (lf 1085498367919587504) (lf 7231979438893234110478) (lf 1085498367919587504) (lf 1085498367919587504)) (node (lf 125353251864604) (lf 108864402407486) (lf 125353251864604) (lf 125353251864604))))) (node (node (node (node (lf 155659) (lf 837764092583575557) (lf 120959433146436) (lf 155659)) (node (lf 11879653541) (lf 1080987063388209180) (lf 11879653541) (lf 11879653541)) (node (lf 14832836805) (lf 1022439170734014478) (lf 14832836805) (lf 14832836805)) (node (lf 135256306630834) (lf 120955809267726) (lf 135256306630834) (lf 135256306630834))) (node (node (lf 5033271307) (lf 1089614) (lf 5033271307) (lf 5033271307)) (node (lf 8781442908838841073806) (lf 1035923578652557358) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 69825498701903) (lf 1022418282294476848) (lf 69825498701903) (lf 69825498701903)) (node (lf 140204310257855) (lf 6493974572352735019030) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 10182836929063844724740) (lf 123154362794062) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 105015911211163) (lf 16107044942) (lf 105015911211163) (lf 105015911211163)) (node (lf 131407277777095) (lf 5903633720499123699724) (lf 131407277777095) (lf 131407277777095)) (node (lf 3195205) (lf 8191291202118238208026) (lf 3195205) (lf 3195205))) (node (node (lf 6375612431) (lf 1135043454599921784) (lf 6375612431) (lf 6375612431)) (node (lf 5973286981) (lf 126450683002956) (lf 5973286981) (lf 5973286981)) (node (lf 7315693645) (lf 5903633721598635327502) (lf 7315693645) (lf 7315693645)) (node (lf 3375481) (lf 120957285662756) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1335443) (lf 1135001673023848492) (lf 118761215164496) (lf 1335443)) (node (lf 12550791339) (lf 783720898397323308) (lf 12550791339) (lf 12550791339)) (node (lf 52232775721031) (lf 1022401787874983958) (lf 52232775721031) (lf 52232775721031)) (node (lf 2007221) (lf 7674539170375017906196) (lf 2007221) (lf 2007221))) (node (node (lf 81000834017453136398098436) (lf 16912449541) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 16174686381) (lf 8486529190285791756334) (lf 16174686381) (lf 16174686381)) (node (lf 53332555800657) (lf 1022431477776384068) (lf 53332555800657) (lf 53332555800657)) (node (lf 3326217) (lf 101165136543766) (lf 3326217) (lf 3326217))) (node (node (lf 1677910037) (lf 123154362794070) (lf 1677910037) (lf 1677910037)) (node (lf 12819325103) (lf 139653010145376) (lf 12819325103) (lf 12819325103)) (node (lf 62129454227497) (lf 6789122472035066576908) (lf 62129454227497) (lf 62129454227497)) (node (lf 3440975) (lf 7674638256163890004000) (lf 3440975) (lf 3440975))) (node (node (lf 6509830173) (lf 95662746484764) (lf 6509830173) (lf 6509830173)) (node (lf 1663171) (lf 1026943867054456910) (lf 1663171) (lf 1663171)) (node (lf 7584210991) (lf 8191048001141289992206) (lf 7584210991) (lf 7584210991)) (node (lf 3441023) (lf 8117396151526836600880) (lf 3441023) (lf 3441023)))) (node (node (node (lf 581639) (lf 1080959577006932014) (lf 581639) (lf 581639)) (node (lf 11611234469) (lf 8486340038001930223660) (lf 11611234469) (lf 11611234469)) (node (lf 103972048137830297584074776) (lf 1022438072027676698) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 13872496543863466033208) (lf 90169885884436) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 5435957263) (lf 1026922978548154426) (lf 5435957263) (lf 5435957263)) (node (lf 64325255864341) (lf 1080962874132234292) (lf 64325255864341) (lf 64325255864341)) (node (lf 123709890961569) (lf 1022438076188426328) (lf 123709890961569) (lf 123709890961569)) (node (lf 3211553) (lf 127553416003606) (lf 3211553) (lf 3211553))) (node (node (lf 14563877013) (lf 1026943869403299936) (lf 14563877013) (lf 14563877013)) (node (lf 4765294659) (lf 102259816497210) (lf 4765294659) (lf 4765294659)) (node (lf 9150666052579048063176) (lf 96766418878476) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3408225) (lf 8560172043696106668064) (lf 3408225) (lf 3408225))) (node (node (lf 88255274414891845003001860) (lf 16912449564) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 100344827939109294114897932) (lf 9298194966416557129828) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 13577312605488510992464) (lf 7674593210272011567118) (lf 13577312605488510992464) (lf 13577312605488510992464)) (node (lf 1105948) (lf 8191210153817619808312) (lf 1105948) (lf 1105948)))) (node (node (node (lf 1646727) (lf 1026919677798285319) (lf 1646727) (lf 1646727)) (node (lf 91277957943850287122169894) (lf 8486313017503677579310) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 122060556288154) (lf 1022413883442593828) (lf 122060556288154) (lf 122060556288154)) (node (lf 1007675) (lf 8117504222524730900500) (lf 1007675) (lf 1007675))) (node (node (lf 14027202705) (lf 125353386082380) (lf 14027202705) (lf 14027202705)) (node (lf 1405189058262794264) (lf 123157785346106) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 107598678076773038304280644) (lf 8117206980551277395980) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3473717) (lf 96767358402586) (lf 3473717) (lf 3473717))) (node (node (lf 18143888187405) (lf 1144039658134208517) (lf 18143888187405) (lf 18143888187405)) (node (lf 47834058006599) (lf 8486511182484352008250) (lf 47834058006599) (lf 47834058006599)) (node (lf 1941731) (lf 8191345237617185357836) (lf 1941731) (lf 1941731)) (node (lf 3260777) (lf 122056528871456) (lf 3260777) (lf 3260777))) (node (node (lf 1035923583015338118) (lf 139646433067036) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 62127843418185) (lf 1022431474018287628) (lf 62127843418185) (lf 62127843418185)) (node (lf 1085497268139327664) (lf 8191210130727875624974) (lf 1085497268139327664) (lf 1085497268139327664)) (node (lf 131948911755269) (lf 8117540274411494113342) (lf 131948911755269) (lf 131948911755269))))) (node (node (node (node (lf 77978150488493595035746308) (lf 94563234840581) (lf 8560226107782356140102) (lf 77978150488493595035746308)) (node (lf 15637815465) (lf 1035953265466703900) (lf 15637815465) (lf 15637815465)) (node (lf 14564237461) (lf 1022399588717477908) (lf 14564237461) (lf 14564237461)) (node (lf 8121131061) (lf 5903633724897170210836) (lf 8121131061) (lf 8121131061))) (node (node (lf 13624254603) (lf 1106006) (lf 13624254603) (lf 13624254603)) (node (lf 62125695688749) (lf 1008901980485697582) (lf 62125695688749) (lf 62125695688749)) (node (lf 6376054863) (lf 11811971120) (lf 6376054863) (lf 6376054863)) (node (lf 140204243140798) (lf 7674566193072293806102) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 12147925139) (lf 126452763508814) (lf 12147925139) (lf 12147925139)) (node (lf 2072763) (lf 15033172054) (lf 2072763) (lf 2072763)) (node (lf 135805189808295) (lf 82472767504396) (lf 135805189808295) (lf 135805189808295)) (node (lf 3227975) (lf 120956614574106) (lf 3227975) (lf 3227975))) (node (node (lf 6375563287) (lf 783720896249823260) (lf 6375563287) (lf 6375563287)) (node (lf 7047159881) (lf 1144037459110920268) (lf 7047159881) (lf 7047159881)) (node (lf 7315497005) (lf 7010438366023221690382) (lf 7315497005) (lf 7315497005)) (node (lf 3187075) (lf 8560081975002093977638) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1089541) (lf 11677319173) (lf 122059750096976) (lf 1089541)) (node (lf 6862972516324592599178) (lf 9371729710346070769708) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 52232641372183) (lf 1022425977131155478) (lf 52232641372183) (lf 52232641372183)) (node (lf 8121147479) (lf 8559982885914686996500) (lf 8121147479) (lf 8121147479))) (node (node (lf 94567664820356) (lf 17046741118) (lf 94567664820356) (lf 94567664820356)) (node (lf 8855234388183685070992) (lf 9372026949020989390894) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 12986944728738600517712) (lf 1022435875957178438) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3326221) (lf 8191210135125922136086) (lf 3326221) (lf 3326221))) (node (node (lf 2214797333) (lf 126450683002885) (lf 2214797333) (lf 2214797333)) (node (lf 139650796044462) (lf 138553766936676) (lf 139650796044462) (lf 139650796044462)) (node (lf 136905372803303) (lf 7969714092754625363980) (lf 136905372803303) (lf 136905372803303)) (node (lf 3244369) (lf 7674674284960909033504) (lf 3244369) (lf 3244369))) (node (node (lf 123156108083344) (lf 837768490630152220) (lf 123156108083344) (lf 123156108083344)) (node (lf 51132458688581) (lf 1080990361923141710) (lf 51132458688581) (lf 51132458688581)) (node (lf 8523735119) (lf 7010483402019495477262) (lf 8523735119) (lf 8523735119)) (node (lf 1105925) (lf 8117423173124600873008) (lf 1105925) (lf 1105925)))) (node (node (node (lf 1630343) (lf 1144009971924451374) (lf 1630343) (lf 1630343)) (node (lf 11879686285) (lf 1008900880974053420) (lf 11879686285) (lf 11879686285)) (node (lf 15101272217) (lf 1022407286104293408) (lf 15101272217) (lf 15101272217)) (node (lf 136905641238745) (lf 8117360107336654782484) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 3288604689) (lf 1116994970222804997) (lf 3288604689) (lf 3288604689)) (node (lf 101716973740181) (lf 8855446060660679245876) (lf 101716973740181) (lf 101716973740181)) (node (lf 1013431976714764448) (lf 1044959922884509788) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3309863) (lf 7674566195271317061658) (lf 3309863) (lf 3309863))) (node (node (lf 7969822190145161576596) (lf 1135030260326170720) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 13624729795) (lf 1135009369000869946) (lf 13624729795) (lf 13624729795)) (node (lf 9150666052579047833768) (lf 7674701295563557027852) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3514795) (lf 8560181050895361425440) (lf 3514795) (lf 3514795))) (node (node (lf 6641602578041397330052) (lf 1026922976333217820) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 52232104501263) (lf 9298276032309361573990) (lf 52232104501263) (lf 52232104501263)) (node (lf 132507192074449) (lf 7010555459613533536270) (lf 132507192074449) (lf 132507192074449)) (node (lf 8926117916) (lf 114361557975096) (lf 8926117916) (lf 8926117916)))) (node (node (node (lf 1646725) (lf 1080962875541815348) (lf 1646725) (lf 1646725)) (node (lf 105015240155303) (lf 11677581358) (lf 105015240155303) (lf 105015240155303)) (node (lf 68725987057741) (lf 1022431475628900388) (lf 68725987057741) (lf 68725987057741)) (node (lf 1711436586065756252) (lf 120956211920916) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 1812111379) (lf 131948912148485) (lf 1812111379) (lf 1812111379)) (node (lf 16711622809) (lf 138550948364346) (lf 16711622809) (lf 16711622809)) (node (lf 130307766132933) (lf 6051198665889813790732) (lf 130307766132933) (lf 130307766132933)) (node (lf 3277113) (lf 7231979445490303877146) (lf 3277113) (lf 3277113))) (node (node (lf 10478164982626875818004) (lf 1080990363332509798) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 98531217821732469624815622) (lf 8486529196882861523002) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1958091) (lf 5534689832924518449166) (lf 1958091) (lf 1958091)) (node (lf 3457387) (lf 6789194542823244169252) (lf 3457387) (lf 3457387))) (node (node (lf 3825541159) (lf 126450682937372) (lf 3825541159) (lf 3825541159)) (node (lf 62128917192721) (lf 1044959917515800588) (lf 62128917192721) (lf 62128917192721)) (node (lf 958515) (lf 7674728318260832927758) (lf 958515) (lf 958515)) (node (lf 136348502523932) (lf 8560280146579838173246) (lf 136348502523932) (lf 136348502523932))))) (node (node (node (node (lf 1597573) (lf 1026915279751708677) (lf 8560262136579375169606) (lf 1597573)) (node (lf 3154485291) (lf 1080990361923141660) (lf 3154485291) (lf 3154485291)) (node (lf 16443285653) (lf 1022418280415428628) (lf 16443285653) (lf 16443285653)) (node (lf 16980582645) (lf 7674521155976508391444) (lf 16980582645) (lf 16980582645))) (node (node (lf 11476885643) (lf 15301910628) (lf 11476885643) (lf 11476885643)) (node (lf 11216124826914795094032) (lf 1008901980485763118) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 17047486687) (lf 1022425979412856888) (lf 17047486687) (lf 17047486687)) (node (lf 3416479) (lf 87970996813846) (lf 3416479) (lf 3416479))) (node (node (lf 5838675991) (lf 136348368306254) (lf 5838675991) (lf 5838675991)) (node (lf 2072749) (lf 16643981398) (lf 2072749) (lf 2072749)) (node (lf 9076843046387410583718) (lf 7674539165976971395084) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3375437) (lf 6493992592248802672672) (lf 3375437) (lf 3375437))) (node (node (lf 4228046863) (lf 94563234840604) (lf 4228046863) (lf 4228046863)) (node (lf 15638012103) (lf 1080990361923141708) (lf 15638012103) (lf 15638012103)) (node (lf 16980484325) (lf 8191029986742780477454) (lf 16980484325) (lf 16980484325)) (node (lf 3416479) (lf 101166210285606) (lf 3416479) (lf 3416479)))) (node (node (node (lf 565253) (lf 95666437718062) (lf 127557845188696) (lf 565253)) (node (lf 59926672416781) (lf 11543363628) (lf 59926672416781) (lf 59926672416781)) (node (lf 1777753) (lf 1022439171270885398) (lf 1777753) (lf 1777753)) (node (lf 17114800375) (lf 6789122476433113088020) (lf 17114800375) (lf 17114800375))) (node (node (lf 783705509597364358) (lf 102263507484730) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 12148170915) (lf 126455917625396) (lf 12148170915) (lf 12148170915)) (node (lf 12986944728738332016672) (lf 1044943973456347206) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3293461) (lf 108861718052886) (lf 3293461) (lf 3293461))) (node (node (lf 5972959257) (lf 136347495612421) (lf 5972959257) (lf 5972959257)) (node (lf 12819308705) (lf 138553901154406) (lf 12819308705) (lf 12819308705)) (node (lf 136904835915945) (lf 87970325725196) (lf 136904835915945) (lf 136904835915945)) (node (lf 3490135) (lf 7969849211738563002400) (lf 3490135) (lf 3490135))) (node (node (lf 12013838499) (lf 622620) (lf 12013838499) (lf 12013838499)) (node (lf 44535388872717) (lf 1080990361923141718) (lf 44535388872717) (lf 44535388872717)) (node (lf 17114734831) (lf 87970459942926) (lf 17114734831) (lf 17114734831)) (node (lf 94567060045852) (lf 107763951239216) (lf 94567060045852) (lf 94567060045852)))) (node (node (node (lf 204817) (lf 837768490630152197) (lf 204817) (lf 204817)) (node (lf 8707655931444491223180) (lf 1008900880974069804) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 136904298930329) (lf 1022425977802244128) (lf 136904298930329) (lf 136904298930329)) (node (lf 1121531563521933528) (lf 101165002326036) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 10805715087) (lf 8926117964) (lf 10805715087) (lf 10805715087)) (node (lf 12416622757) (lf 8855464075059188760628) (lf 12416622757) (lf 12416622757)) (node (lf 827491) (lf 15571116136) (lf 827491) (lf 827491)) (node (lf 3457325) (lf 87971265249306) (lf 3457325) (lf 3457325))) (node (node (lf 12550627467) (lf 1035953265466703877) (lf 12550627467) (lf 12550627467)) (node (lf 11953832472922519257092) (lf 1116994970222968890) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 893003) (lf 104463000387596) (lf 893003) (lf 893003)) (node (lf 3457381) (lf 8191291205416773091360) (lf 3457381) (lf 3457381))) (node (node (lf 8412526040113757855876) (lf 1144016568389681180) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 100949364644900102929432590) (lf 1022399588180606988) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132507057856689) (lf 96766553096206) (lf 132507057856689) (lf 132507057856689)) (node (lf 123151744991237) (lf 127555697705016) (lf 123151744991237) (lf 123151744991237)))) (node (node (node (lf 1384601) (lf 1135006071070359604) (lf 1384601) (lf 1384601)) (node (lf 131404458762415) (lf 126455514972206) (lf 131404458762415) (lf 131404458762415)) (node (lf 1843421) (lf 15235055652) (lf 1843421) (lf 1843421)) (node (lf 139104597410012) (lf 6493947550754970746902) (lf 139104597410012) (lf 139104597410012))) (node (node (lf 10403111059) (lf 138546787221509) (lf 10403111059) (lf 10403111059)) (node (lf 11585104751532957843482) (lf 15033172044) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 9003074085041039229092) (lf 7305577262904345001996) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3391803) (lf 8117423161029972967450) (lf 3391803) (lf 3391803))) (node (node (lf 2214813719) (lf 1144040757645852677) (lf 2214813719) (lf 2214813719)) (node (lf 126457260597382) (lf 9371981919621785370682) (lf 126457260597382) (lf 126457260597382)) (node (lf 1663147) (lf 6124985643284297842702) (lf 1663147) (lf 1663147)) (node (lf 3375473) (lf 8117396144929766834212) (lf 3375473) (lf 3375473))) (node (node (lf 7046766629) (lf 123151745466396) (lf 7046766629) (lf 7046766629)) (node (lf 132506252353737) (lf 1022401787338113038) (lf 132506252353737) (lf 132506252353737)) (node (lf 811059) (lf 8191246159524894654478) (lf 811059) (lf 811059)) (node (lf 139646903238684) (lf 7674737355146901635140) (lf 139646903238684) (lf 139646903238684)))))) (node (node (node (node (node (lf 90119) (lf 11543085061) (lf 8560226106682844512324) (lf 90119)) (node (lf 11879653543) (lf 139646433148956) (lf 11879653543) (lf 11879653543)) (node (lf 131956429430928) (lf 936826794463068174) (lf 131956429430928) (lf 131956429430928)) (node (lf 2023651) (lf 8191327224318187470862) (lf 2023651) (lf 2023651))) (node (node (lf 1006739467) (lf 622597) (lf 1006739467) (lf 1006739467)) (node (lf 131404458745999) (lf 95662746730542) (lf 131404458745999) (lf 131404458745999)) (node (lf 53332690001999) (lf 1022435873809694758) (lf 53332690001999) (lf 53332690001999)) (node (lf 14093884496544365527102) (lf 8191048005539336503318) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 29139004497941) (lf 5772001285) (lf 29139004497941) (lf 29139004497941)) (node (lf 12550758555) (lf 17046683724) (lf 12550758555) (lf 12550758555)) (node (lf 57731273252903) (lf 8559955859918876213260) (lf 57731273252903) (lf 57731273252903)) (node (lf 3350935) (lf 8191246166121964421146) (lf 3350935) (lf 3350935))) (node (node (lf 4228128791) (lf 1144046255673950320) (lf 4228128791) (lf 4228128791)) (node (lf 5973286983) (lf 136347495546956) (lf 5973286983) (lf 5973286983)) (node (lf 7584194637) (lf 8559955861018387841038) (lf 7584194637) (lf 7584194637)) (node (lf 3359091) (lf 108862657576996) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1204363) (lf 1116987273641295877) (lf 127556637229126) (lf 1204363)) (node (lf 12550774955) (lf 1144050653250650140) (lf 12550774955) (lf 12550774955)) (node (lf 134155184144532) (lf 1022439171136667668) (lf 134155184144532) (lf 134155184144532)) (node (lf 2072821) (lf 6493947549655459119124) (lf 2072821) (lf 2072821))) (node (node (lf 80999653353768227677749252) (lf 16107044871) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11879686313) (lf 8412724199592309817390) (lf 11879686313) (lf 11879686313)) (node (lf 53332690018385) (lf 15235219512) (lf 53332690018385) (lf 53332690018385)) (node (lf 3227913) (lf 8191147084731138834454) (lf 3227913) (lf 3227913))) (node (node (lf 10201784454) (lf 139646903238734) (lf 10201784454) (lf 10201784454)) (node (lf 69823216705583) (lf 131956428636256) (lf 69823216705583) (lf 69823216705583)) (node (lf 66528037642343) (lf 84671790792716) (lf 66528037642343) (lf 66528037642343)) (node (lf 3539277) (lf 7674593220167616217120) (lf 3539277) (lf 3539277))) (node (node (lf 1318945) (lf 1144008871808172060) (lf 1318945) (lf 1318945)) (node (lf 15638077641) (lf 126450683002958) (lf 15638077641) (lf 15638077641)) (node (lf 7584211047) (lf 7010456380421731205134) (lf 7584211047) (lf 7584211047)) (node (lf 3359103) (lf 114360350015526) (lf 3359103) (lf 3359103)))) (node (node (node (lf 122887) (lf 1026916381478387758) (lf 122887) (lf 122887)) (node (lf 11068532857727317475340) (lf 136350985551916) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 66526963769369) (lf 1022425977399590938) (lf 66526963769369) (lf 66526963769369)) (node (lf 66527500640313) (lf 8191075026037589147668) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1140973581) (lf 1008908577555300357) (lf 1140973581) (lf 1140973581)) (node (lf 1482805) (lf 8486340042399976734772) (lf 1482805) (lf 1482805)) (node (lf 123710025179297) (lf 1044959922079203408) (lf 123710025179297) (lf 123710025179297)) (node (lf 3490077) (lf 8560280124589605617686) (lf 3490077) (lf 3490077))) (node (node (lf 14563877015) (lf 139646903238742) (lf 14563877015) (lf 14563877015)) (node (lf 12416589985) (lf 138555109113976) (lf 12416589985) (lf 12416589985)) (node (lf 136904835899561) (lf 7010555458514021908492) (lf 136904835899561) (lf 136904835899561)) (node (lf 3342681) (lf 7674728328156437577760) (lf 3342681) (lf 3342681))) (node (node (lf 55528357437477) (lf 15435874332) (lf 55528357437477) (lf 55528357437477)) (node (lf 100344827885064449117683724) (lf 8855473106447699329120) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1144046262788341934) (lf 7674584203072756809742) (lf 1144046262788341934) (lf 1144046262788341934)) (node (lf 98965106622492) (lf 122057602613296) (lf 98965106622492) (lf 98965106622492)))) (node (node (node (lf 1187975) (lf 1008905279020367877) (lf 1187975) (lf 1187975)) (node (lf 26941189316623) (lf 810743595673223214) (lf 26941189316623) (lf 26941189316623)) (node (lf 14966939803) (lf 1044959918857977888) (lf 14966939803) (lf 14966939803)) (node (lf 1121530463204868280) (lf 104463537258516) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 14026940557) (lf 123151745384455) (lf 14026940557) (lf 14026940557)) (node (lf 1515577) (lf 12482871354) (lf 1515577) (lf 1515577)) (node (lf 1859747) (lf 6493893502061884063756) (lf 1859747) (lf 1859747)) (node (lf 3309873) (lf 7010555466210603302938) (lf 3309873) (lf 3309873))) (node (node (lf 15944730714125) (lf 1117018060839911524) (lf 15944730714125) (lf 15944730714125)) (node (lf 15369576645) (lf 1080966172667199546) (lf 15369576645) (lf 15369576645)) (node (lf 614443) (lf 8117504218126684389388) (lf 614443) (lf 614443)) (node (lf 3424615) (lf 8191345248612301635616) (lf 3424615) (lf 3424615))) (node (node (lf 8486285992611741450374) (lf 131948912148508) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 44535523155985) (lf 1022418279878557708) (lf 44535523155985) (lf 44535523155985)) (node (lf 8892402629997261095088) (lf 7674701296663068655630) (lf 8892402629997261095088) (lf 8892402629997261095088)) (node (lf 125353386082332) (lf 8117504245614475083838) (lf 125353386082332) (lf 125353386082332))))) (node (node (node (node (lf 548875) (lf 837764097616855084) (lf 127556503011396) (lf 548875)) (node (lf 12416524453) (lf 1117015860944044060) (lf 12416524453) (lf 12416524453)) (node (lf 16443482329) (lf 9530269710) (lf 16443482329) (lf 16443482329)) (node (lf 2007157) (lf 122055320911886) (lf 2007157) (lf 2007157))) (node (node (lf 9597722763) (lf 1105998) (lf 9597722763) (lf 9597722763)) (node (lf 8781505959783715651726) (lf 1116988373153185838) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 6510338127) (lf 936845486160740400) (lf 6510338127) (lf 6510338127)) (node (lf 140203773386943) (lf 6789122477532624715798) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10182836931263069331460) (lf 125351037091845) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 855786745484361882) (lf 16643981390) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 131407277777063) (lf 7010438364923710062604) (lf 131407277777063) (lf 131407277777063)) (node (lf 3227973) (lf 114359544709146) (lf 3227973) (lf 3227973))) (node (node (lf 6375858209) (lf 1144050653720461432) (lf 6375858209) (lf 6375858209)) (node (lf 7047028805) (lf 1026943867054456908) (lf 7047028805) (lf 7047028805)) (node (lf 7315693613) (lf 6051207674188580175886) (lf 7315693613) (lf 7315693613)) (node (lf 3408249) (lf 127554355527716) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1597587) (lf 1144008871808172037) (lf 8191345275000580702288) (lf 1597587)) (node (lf 11745452171) (lf 783720898934194220) (lf 11745452171) (lf 11745452171)) (node (lf 52232775720983) (lf 1022405086409916438) (lf 52232775720983) (lf 52232775720983)) (node (lf 2023543) (lf 7969687075554907602964) (lf 2023543) (lf 2023543))) (node (node (lf 774698310208405636) (lf 16912523388) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 132503030833297) (lf 9371972905825460846638) (lf 132503030833297) (lf 132503030833297)) (node (lf 53332555800609) (lf 1044959921273897028) (lf 53332555800609) (lf 53332555800609)) (node (lf 3195149) (lf 7674701301061115166742) (lf 3195149) (lf 3195149))) (node (node (lf 2214797335) (lf 125351037157381) (lf 2214797335) (lf 2214797335)) (node (lf 17114325179) (lf 126459138850916) (lf 17114325179) (lf 17114325179)) (node (lf 108807751456828358694338600) (lf 7010483400919983849484) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3457359) (lf 8117360113933724549152) (lf 3457359) (lf 3457359))) (node (node (lf 10625756950164750401552) (lf 1008901980485435420) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 1663115) (lf 1080987063388209230) (lf 1663115) (lf 1663115)) (node (lf 8523735143) (lf 84671925010446) (lf 8523735143) (lf 8523735143)) (node (lf 3473791) (lf 8560118009296671146032) (lf 3473791) (lf 3473791)))) (node (node (node (lf 1171591) (lf 1135002772535476270) (lf 1171591) (lf 1171591)) (node (lf 11611234445) (lf 9150422824656682041388) (lf 11611234445) (lf 11611234445)) (node (lf 12691900407449987383320) (lf 1022439171539320858) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 136905775456473) (lf 7010510426915794632724) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 2214731789) (lf 1035930177802911802) (lf 2214731789) (lf 2214731789)) (node (lf 11363716797751741530148) (lf 1144013269854945332) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 123709890896033) (lf 1022439175700070488) (lf 123709890896033) (lf 123709890896033)) (node (lf 3244321) (lf 6493974574551758274586) (lf 3244321) (lf 3244321))) (node (node (lf 12416458905) (lf 1035951066443415557) (lf 12416458905) (lf 12416458905)) (node (lf 97322144410151951708749891) (lf 1008908577555447866) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 9150666052579048063144) (lf 7010591487311040937996) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3440993) (lf 7674737335355692335136) (lf 3440993) (lf 3440993))) (node (node (lf 125905692598437) (lf 17046683676) (lf 125905692598437) (lf 125905692598437)) (node (lf 52232238784583) (lf 9298240002412830916708) (lf 52232238784583) (lf 52232238784583)) (node (lf 13577312605488510992432) (lf 8191102044336818536462) (lf 13577312605488510992432) (lf 13577312605488510992432)) (node (lf 102258473926661) (lf 104465953177656) (lf 102258473926661) (lf 102258473926661)))) (node (node (node (lf 1187973) (lf 1035926877187244037) (lf 1187973) (lf 1187973)) (node (lf 91277957943850287122169870) (lf 9371756733043346669614) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14765605018) (lf 1022418281489170468) (lf 14765605018) (lf 14765605018)) (node (lf 2072701) (lf 114359142055956) (lf 2072701) (lf 2072701))) (node (node (lf 7674638256168252850316) (lf 126450682920965) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 11511308765289616048152) (lf 125356808634426) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 107598678076773038304280612) (lf 8190993956846249820172) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3522869) (lf 7010591495007622332442) (lf 3522869) (lf 3522869))) (node (node (lf 51129505521685) (lf 1144039658604183652) (lf 51129505521685) (lf 51129505521685)) (node (lf 56630687899719) (lf 8855446063959214129210) (lf 56630687899719) (lf 56630687899719)) (node (lf 1941707) (lf 120955675049996) (lf 1941707) (lf 1941707)) (node (lf 3359083) (lf 127554087092256) (lf 3359083) (lf 3359083))) (node (node (lf 1384489) (lf 5772001308) (lf 1384489) (lf 1384489)) (node (lf 62128917192781) (lf 1022435872064864268) (lf 62128917192781) (lf 62128917192781)) (node (lf 974965) (lf 8560145012202737745934) (lf 974965) (lf 974965)) (node (lf 136347495137285) (lf 8191327250706466537534) (lf 136347495137285) (lf 136347495137285))))) (node (node (node (node (lf 1138821) (lf 94566926106668) (lf 114362497499206) (lf 1138821)) (node (lf 15637881001) (lf 1080989262411497500) (lf 15637881001) (lf 15637881001)) (node (lf 16443449493) (lf 1022401787740766228) (lf 16443449493) (lf 16443449493)) (node (lf 8389566565) (lf 6789077440436839301140) (lf 8389566565) (lf 8389566565))) (node (node (lf 10403045515) (lf 15033171973) (lf 10403045515) (lf 10403045515)) (node (lf 62125695672361) (lf 1026916379263615022) (lf 62125695672361) (lf 62125695672361)) (node (lf 8523604055) (lf 15235153968) (lf 8523604055) (lf 8523604055)) (node (lf 140203706269886) (lf 7969714098252183502870) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 12147957909) (lf 131948912164869) (lf 12147957909) (lf 12147957909)) (node (lf 16980074677) (lf 15301640278) (lf 16980074677) (lf 16980074677)) (node (lf 9076870068535266394310) (lf 6493947545257412608012) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3260743) (lf 122056126218266) (lf 3260743) (lf 3260743))) (node (node (lf 4228079631) (lf 11543085084) (lf 4228079631) (lf 4228079631)) (node (lf 13490512069) (lf 1035953265466703948) (lf 13490512069) (lf 13490512069)) (node (lf 16175177957) (lf 7305586271203111387150) (lf 16175177957) (lf 16175177957)) (node (lf 3219847) (lf 96768163708966) (lf 3219847) (lf 3219847)))) (node (node (node (lf 106501) (lf 11678031918) (lf 127557308317776) (lf 106501)) (node (lf 1417261) (lf 98967589650476) (lf 1417261) (lf 1417261)) (node (lf 65426780905495) (lf 1022431474689376278) (lf 65426780905495) (lf 65426780905495)) (node (lf 8523800679) (lf 84672327663636) (lf 8523800679) (lf 8523800679))) (node (node (lf 1171471) (lf 17046683655) (lf 1171471) (lf 1171471)) (node (lf 1466419) (lf 12080234548) (lf 1466419) (lf 1466419)) (node (lf 106389051217826615441096736) (lf 1022438074980466758) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3195157) (lf 104463671476246) (lf 3195157) (lf 3195157))) (node (node (lf 3825410069) (lf 126452897726550) (lf 3825410069) (lf 3825410069)) (node (lf 1564857) (lf 139653278580836) (lf 1564857) (lf 1564857)) (node (lf 132506789404873) (lf 8117288045344570212364) (lf 132506789404873) (lf 132506789404873)) (node (lf 3260753) (lf 7969822190140798730272) (lf 3260753) (lf 3260753))) (node (node (lf 2886000675) (lf 1008905279020367900) (lf 2886000675) (lf 2886000675)) (node (lf 42336231399437) (lf 1144046255204073550) (lf 42336231399437) (lf 42336231399437)) (node (lf 8523735087) (lf 7674566188674247294990) (lf 8523735087) (lf 8523735087)) (node (lf 1089543) (lf 8191210149419573297200) (lf 1089543) (lf 1089543)))) (node (node (node (lf 204807) (lf 12080021509) (lf 204807) (lf 204807)) (node (lf 11611185293) (lf 1035922479140929580) (lf 11611185293) (lf 11611185293)) (node (lf 16711885001) (lf 1022408385615937568) (lf 16711885001) (lf 16711885001)) (node (lf 136905641238713) (lf 96766955749396) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 5436088337) (lf 1135009369000722437) (lf 5436088337) (lf 5436088337)) (node (lf 12148170917) (lf 9298167918430513791028) (lf 12148170917) (lf 12148170917)) (node (lf 1013431976714698912) (lf 15235514460) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3375405) (lf 7969714100451206758426) (lf 3375405) (lf 3375405))) (node (node (lf 1269787) (lf 1135030259721961479) (lf 1269787) (lf 1269787)) (node (lf 1017924579749298371) (lf 1008908577555464250) (lf 1017924579749298371) (lf 1017924579749298371)) (node (lf 9150666052578913616040) (lf 7969849200743446724620) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3375461) (lf 108862389141536) (lf 3375461) (lf 3375461))) (node (node (lf 8412490009117514285188) (lf 1035930175722176540) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 100949364644900102929465414) (lf 9298276037806919712880) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 132507192074417) (lf 7674638246268285353998) (lf 132507192074417) (lf 132507192074417)) (node (lf 9060335644) (lf 118759604551736) (lf 9060335644) (lf 9060335644)))) (node (node (node (lf 1253521) (lf 1116991671687872517) (lf 1253521) (lf 1253521)) (node (lf 97318524477583) (lf 11677646894) (lf 97318524477583) (lf 97318524477583)) (node (lf 53332555702301) (lf 1022435873675477028) (lf 53332555702301) (lf 53332555702301)) (node (lf 1711436586065690716) (lf 122055723565076) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 10134659219) (lf 131950321729612) (lf 10134659219) (lf 10134659219)) (node (lf 1116994424494424216) (lf 139650460008506) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 130307766132901) (lf 6493920523659648335884) (lf 130307766132901) (lf 130307766132901)) (node (lf 3309881) (lf 7305766421785276301338) (lf 3309881) (lf 3309881))) (node (node (lf 10478164982626875817996) (lf 1117019159478976517) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 109964519030918) (lf 9298185936127558189114) (lf 109964519030918) (lf 109964519030918)) (node (lf 1958059) (lf 5682263785514463297550) (lf 1958059) (lf 1958059)) (node (lf 3506539) (lf 8117360116132747804708) (lf 3506539) (lf 3506539))) (node (node (lf 7046766631) (lf 131948912164892) (lf 7046766631) (lf 7046766631)) (node (lf 101553310987325458780586000) (lf 15234859020) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 974947) (lf 8191237152325639897102) (lf 974947) (lf 974947)) (node (lf 138546786828293) (lf 120959030493246) (lf 138546786828293) (lf 138546786828293))))) (node (node (node (node (lf 1138823) (lf 1026915281966759980) (lf 118760544075846) (lf 1138823)) (node (lf 3959791659) (lf 1117019159478976540) (lf 3959791659) (lf 3959791659)) (node (lf 134155184308420) (lf 1022425976996937748) (lf 134155184308420) (lf 134155184308420)) (node (lf 16712114405) (lf 8117243013746342936596) (lf 16712114405) (lf 16712114405))) (node (node (lf 13624369291) (lf 15436128358) (lf 13624369291) (lf 13624369291)) (node (lf 11216124826914660876304) (lf 1026916379263680558) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1843297) (lf 1022431476971077688) (lf 1843297) (lf 1843297)) (node (lf 3514795) (lf 6125057705276382412822) (lf 3514795) (lf 3514795))) (node (node (lf 5838659603) (lf 138546787237893) (lf 5838659603) (lf 5838659603)) (node (lf 16980025517) (lf 16912449622) (lf 16980025517) (lf 16980025517)) (node (lf 9076870067985174806694) (lf 7969687071156861091852) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3391821) (lf 6789140497428692369440) (lf 3391821) (lf 3391821))) (node (node (lf 6375530511) (lf 1008900880973791260) (lf 6375530511) (lf 6375530511)) (node (lf 14027399365) (lf 1117019159478976588) (lf 14027399365) (lf 14027399365)) (node (lf 15906676909) (lf 82472901722126) (lf 15906676909) (lf 15906676909)) (node (lf 3441021) (lf 8117423167627042734118) (lf 3441021) (lf 3441021)))) (node (node (node (lf 1155205) (lf 95666437734446) (lf 122060555403356) (lf 1155205)) (node (lf 11068262641749675245580) (lf 11543429164) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 53332287348809) (lf 1044959918186889238) (lf 53332287348809) (lf 53332287348809)) (node (lf 16712130791) (lf 7010483405318030360596) (lf 16712130791) (lf 16712130791))) (node (node (lf 79174434898054) (lf 102259816349701) (lf 79174434898054) (lf 79174434898054)) (node (lf 12148170899) (lf 131953475846196) (lf 12148170899) (lf 12148170899)) (node (lf 123710025212121) (lf 15235334214) (lf 123710025212121) (lf 123710025212121)) (node (lf 3277079) (lf 8117504223624242528278) (lf 3277079) (lf 3277079))) (node (node (lf 5973155865) (lf 136348368306262) (lf 5973155865) (lf 5973155865)) (node (lf 12819243169) (lf 139653412798566) (lf 12819243169) (lf 12819243169)) (node (lf 136905372803301) (lf 7231862344203410636812) (lf 136905372803301) (lf 136905372803301)) (node (lf 3211609) (lf 8117423164328507850784) (lf 3211609) (lf 3211609))) (node (node (lf 11476983971) (lf 639004) (lf 11476983971) (lf 11476983971)) (node (lf 51132727140365) (lf 1144046255204073558) (lf 51132727140365) (lf 51132727140365)) (node (lf 16175194287) (lf 6125057700878335901710) (lf 16175194287) (lf 16175194287)) (node (lf 95666437472284) (lf 108863462883376) (lf 95666437472284) (lf 95666437472284)))) (node (node (node (lf 335889) (lf 837768495663366196) (lf 335889) (lf 335889)) (node (lf 1433647) (lf 1144008871808450604) (lf 1433647) (lf 1433647)) (node (lf 1117015867454455960) (lf 1022431475360464928) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 1121531563521933496) (lf 7674701299961603538964) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 11879456911) (lf 9060335692) (lf 11879456911) (lf 11879456911)) (node (lf 12416622741) (lf 9150611980239078457396) (lf 12416622741) (lf 12416622741)) (node (lf 843875) (lf 5460875833932270125068) (lf 843875) (lf 843875)) (node (lf 3506477) (lf 7010501423015074758682) (lf 3506477) (lf 3506477))) (node (node (lf 102264984453258) (lf 1035953267547095140) (lf 102264984453258) (lf 102264984453258)) (node (lf 11953940559313576148996) (lf 1135009369000886330) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 892971) (lf 107761535320076) (lf 892971) (lf 892971)) (node (lf 3506533) (lf 8560226086891635212320) (lf 3506533) (lf 3506533))) (node (node (lf 1368103) (lf 5235114012) (lf 1368103) (lf 1368103)) (node (lf 100949364644899552838074382) (lf 1022401787203895308) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 132507057660081) (lf 7010591488410552565774) (lf 132507057660081) (lf 132507057660081)) (node (lf 123154228576284) (lf 8117450202418946539582) (lf 123154228576284) (lf 123154228576284)))) (node (node (node (lf 1646745) (lf 1144013269854748677) (lf 1646745) (lf 1646745)) (node (lf 131403519221903) (lf 131953073193006) (lf 131403519221903) (lf 131403519221903)) (node (lf 16980386013) (lf 1022424878693253158) (lf 16980386013) (lf 16980386013)) (node (lf 2089087) (lf 7010456384819777716246) (lf 2089087) (lf 2089087))) (node (node (lf 12013723795) (lf 138547391594572) (lf 12013723795) (lf 12013723795)) (node (lf 11585104749883086422042) (lf 15301640268) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 8707908163813707907236) (lf 7674512144379207122956) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3440955) (lf 8191210137324945391642) (lf 3440955) (lf 3440955))) (node (node (lf 2214813711) (lf 1144040758115811430) (lf 2214813711) (lf 2214813711)) (node (lf 126457193447558) (lf 9298239979323086733370) (lf 126457193447558) (lf 126457193447558)) (node (lf 1071986468854513834) (lf 7010429358823966933006) (lf 1071986468854513834) (lf 1071986468854513834)) (node (lf 3408241) (lf 8560118002699601379364) (lf 3408241) (lf 3408241))) (node (node (lf 3825606697) (lf 126450683002908) (lf 3825606697) (lf 3825606697)) (node (lf 132506252353681) (lf 1022405085873045518) (lf 132506252353681) (lf 132506252353681)) (node (lf 111830139851395718072385586) (lf 108861181181966) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 139647037456412) (lf 8191246189211708604484) (lf 139647037456412) (lf 139647037456412)))))) (node (node (node (node (node (lf 155655) (lf 11543814188) (lf 114362363281476) (lf 155655)) (node (lf 12416524455) (lf 1026943867054456860) (lf 12416524455) (lf 12416524455)) (node (lf 1080987069898621072) (lf 1022431474152505358) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 2023603) (lf 118756785979406) (lf 2023603) (lf 2023603))) (node (node (lf 1812045835) (lf 1089612) (lf 1812045835) (lf 1812045835)) (node (lf 7010555477762724118670) (lf 95663283601454) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 69825498701911) (lf 1044959919260631078) (lf 69825498701911) (lf 69825498701911)) (node (lf 115457101795695841518534718) (lf 84672461881366) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 83417800140907063963435012) (lf 9060401230) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 105015911276715) (lf 15033172046) (lf 105015911276715) (lf 105015911276715)) (node (lf 108203214782563847118798918) (lf 81373255860236) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3547567) (lf 108861986488346) (lf 3547567) (lf 3547567))) (node (node (lf 6375612439) (lf 1135043453861691397) (lf 6375612439) (lf 6375612439)) (node (lf 7047028807) (lf 138546787237964) (lf 7047028807) (lf 7047028807)) (node (lf 7584194605) (lf 81373390077966) (lf 7584194605) (lf 7584194605)) (node (lf 3424627) (lf 8191291207615796346916) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1335435) (lf 1116987274514333740) (lf 8191327260602071187536) (lf 1335435)) (node (lf 11611234443) (lf 1144052852273938460) (lf 11611234443) (lf 11611234443)) (node (lf 48934106587207) (lf 1044959918052671508) (lf 48934106587207) (lf 48934106587207)) (node (lf 2007269) (lf 6789095454835348815892) (lf 2007269) (lf 2007269))) (node (node (lf 81000833945388945089052676) (lf 16107233392) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 132503030833321) (lf 8486511175887282241582) (lf 132503030833321) (lf 132503030833321)) (node (lf 53332690018337) (lf 15235268670) (lf 53332690018337) (lf 53332690018337)) (node (lf 3260681) (lf 96767089967126) (lf 3260681) (lf 3260681))) (node (node (lf 10134634630) (lf 139647037456462) (lf 10134634630) (lf 10134634630)) (node (lf 8523341883) (lf 136354475212896) (lf 8523341883) (lf 8523341883)) (node (lf 66527500755017) (lf 6051252709085342334988) (lf 66527500755017) (lf 66527500755017)) (node (lf 3359055) (lf 6789194540624220913696) (lf 3359055) (lf 3359055))) (node (node (lf 2214830105) (lf 11677319196) (lf 2214830105) (lf 2214830105)) (node (lf 15638143177) (lf 138546787303502) (lf 15638143177) (lf 15638143177)) (node (lf 8523751535) (lf 7674539167076483022862) (lf 8523751535) (lf 8523751535)) (node (lf 3383707) (lf 118758396592166) (lf 3383707) (lf 3383707)))) (node (node (node (lf 188423) (lf 1035923580733145134) (lf 188423) (lf 188423)) (node (lf 11068532859376786243596) (lf 138550008840236) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 12691792317210438467608) (lf 1022431474957811738) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 13872496543863466164312) (lf 8560009907512451268628) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 2214731791) (lf 1008908580038639674) (lf 2214731791) (lf 2214731791)) (node (lf 31339638579221) (lf 98961281613876) (lf 31339638579221) (lf 31339638579221)) (node (lf 123710025113761) (lf 13959454800) (lf 123710025113761) (lf 123710025113761)) (node (lf 3522845) (lf 120956346138646) (lf 3522845) (lf 3522845))) (node (node (lf 10805780629) (lf 139647037456470) (lf 10805780629) (lf 10805780629)) (node (lf 104465954111648) (lf 139654620758136) (lf 104465954111648) (lf 104465954111648)) (node (lf 136905372803273) (lf 7674638245168773726220) (lf 136905372803273) (lf 136905372803273)) (node (lf 3318163) (lf 7969876233336327274528) (lf 3318163) (lf 3318163))) (node (node (lf 55528894308389) (lf 16107044892) (lf 55528894308389) (lf 55528894308389)) (node (lf 100344827939109294114947084) (lf 9298240000213807661152) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1974385) (lf 8560027918612425900046) (lf 1974385) (lf 1974385)) (node (lf 229381) (lf 127555160834096) (lf 229381) (lf 229381)))) (node (node (node (lf 1253511) (lf 1026919677798285317) (lf 1253511) (lf 1253511)) (node (lf 34637904994319) (lf 8264952088618760306734) (lf 34637904994319) (lf 34637904994319)) (node (lf 14899970250) (lf 15235022880) (lf 14899970250) (lf 14899970250)) (node (lf 1024123) (lf 8117459186528457113620) (lf 1024123) (lf 1024123))) (node (node (lf 11879587985) (lf 125351037075461) (lf 11879587985) (lf 11879587985)) (node (lf 1405154423310975000) (lf 12482887738) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 1876069) (lf 7010402336126691033100) (lf 1876069) (lf 1876069)) (node (lf 3375413) (lf 7674638252865355120666) (lf 3375413) (lf 3375413))) (node (node (lf 51129237069845) (lf 1117018059967332359) (lf 51129237069845) (lf 51129237069845)) (node (lf 1026930679425286276) (lf 1116994970223034426) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 109412288176133264657432618) (lf 114358605185036) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3457383) (lf 8560280130087163756576) (lf 3457383) (lf 3457383))) (node (node (lf 1035920284480454790) (lf 136347495530524) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 62128917192783) (lf 1022421578413490188) (lf 62128917192783) (lf 62128917192783)) (node (lf 1085498367919390896) (lf 7969849201842958352398) (lf 1085498367919390896) (lf 1085498367919390896)) (node (lf 126450682527749) (lf 8191291221909447508030) (lf 126450682527749) (lf 126450682527749))))) (node (node (node (node (lf 286739) (lf 94563100622853) (lf 7969930297422576746566) (lf 286739)) (node (lf 15637749925) (lf 1135030259721961500) (lf 15637749925) (lf 15637749925)) (node (lf 14832836757) (lf 15234875406) (lf 14832836757) (lf 14832836757)) (node (lf 8389599349) (lf 127552879132686) (lf 8389599349) (lf 8389599349))) (node (node (lf 10403029131) (lf 704517) (lf 10403029131) (lf 10403029131)) (node (lf 8781505959783715618958) (lf 1135002771931103278) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8523620447) (lf 1022431476434206768) (lf 8523620447) (lf 8523620447)) (node (lf 140204243271902) (lf 7010483406417541988374) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 99516071190675) (lf 125353251864654) (lf 99516071190675) (lf 99516071190675)) (node (lf 1532085) (lf 16912449614) (lf 1532085) (lf 1532085)) (node (lf 135805324288167) (lf 8117243009348296425484) (lf 135805324288167) (lf 135805324288167)) (node (lf 3342661) (lf 8191327230915257237530) (lf 3342661) (lf 3342661))) (node (node (lf 1812127759) (lf 1144052852743716988) (lf 1812127759) (lf 1812127759)) (node (lf 5973352521) (lf 1080987063388209228) (lf 5973352521) (lf 5973352521)) (node (lf 8389501005) (lf 6124994650483552600078) (lf 8389501005) (lf 8389501005)) (node (lf 3424633) (lf 6789194543922755797030) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1597603) (lf 1144008872278605868) (lf 8560280156475442823248) (lf 1597603)) (node (lf 12550758563) (lf 8264925065921484406828) (lf 12550758563) (lf 12550758563)) (node (lf 48934106488855) (lf 1022408384944848918) (lf 48934106488855) (lf 48934106488855)) (node (lf 8523817079) (lf 8117261028144852451348) (lf 8523817079) (lf 8523817079))) (node (node (lf 79174300680324) (lf 16912539772) (lf 79174300680324) (lf 79174300680324)) (node (lf 16174686377) (lf 9298194936729743179822) (lf 16174686377) (lf 16174686377)) (node (lf 53332555735073) (lf 15235317828) (lf 53332555735073) (lf 53332555735073)) (node (lf 3244301) (lf 7969849206241004863510) (lf 3244301) (lf 3244301))) (node (node (lf 3825410071) (lf 125353251864662) (lf 3825410071) (lf 3825410071)) (node (lf 17114325167) (lf 131956697071716) (lf 17114325167) (lf 17114325167)) (node (lf 132506789404901) (lf 7305631306099873546252) (lf 132506789404901) (lf 132506789404901)) (node (lf 3490127) (lf 96767761055776) (lf 3490127) (lf 3490127))) (node (node (lf 15100813465) (lf 1035923578652311580) (lf 15100813465) (lf 15100813465)) (node (lf 44535388921925) (lf 1135030259721961550) (lf 44535388921925) (lf 44535388921925)) (node (lf 7449927759) (lf 6051252710184853962766) (lf 7449927759) (lf 7449927759)) (node (lf 3506559) (lf 101166881374256) (lf 3506559) (lf 3506559)))) (node (node (node (lf 1237127) (lf 1144009971319816197) (lf 1237127) (lf 1237127)) (node (lf 11879686309) (lf 94563235102764) (lf 11879686309) (lf 11879686309)) (node (lf 15101272265) (lf 1044959918455324698) (lf 15101272265) (lf 15101272265)) (node (lf 136905775456441) (lf 7010555462912068419604) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 3288473613) (lf 1080966172666970117) (lf 3288473613) (lf 3288473613)) (node (lf 11363716796102272647188) (lf 1008905279020580916) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 123709622460577) (lf 1044959922616074328) (lf 123709622460577) (lf 123709622460577)) (node (lf 3277089) (lf 6789122479731647971354) (lf 3277089) (lf 3277089))) (node (node (lf 14563942553) (lf 1080987064797626464) (lf 14563942553) (lf 14563942553)) (node (lf 13356277955) (lf 1035930175722324026) (lf 13356277955) (lf 13356277955)) (node (lf 8855486620552901755048) (lf 101164465455116) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3473761) (lf 8117459193125526880288) (lf 3473761) (lf 3473761))) (node (node (lf 125906229469349) (lf 102260353220636) (lf 125906229469349) (lf 125906229469349)) (node (lf 44535523106831) (lf 9298276031209849946212) (lf 44535523106831) (lf 44535523106831)) (node (lf 111225344864161882050265136) (lf 8560036925811680657422) (lf 111225344864161882050265136) (lf 111225344864161882050265136)) (node (lf 102263507337244) (lf 108863999754296) (lf 102263507337244) (lf 102263507337244)))) (node (node (node (lf 1253509) (lf 1035926879268028468) (lf 1253509) (lf 1253509)) (node (lf 105015240155307) (lf 102266258800686) (lf 105015240155307) (lf 105015240155307)) (node (lf 14899822746) (lf 1022424878559035428) (lf 14899822746) (lf 14899822746)) (node (lf 14020088513050675347548) (lf 118757188632596) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1204243) (lf 126452763508812) (lf 1204243) (lf 1204243)) (node (lf 16711622837) (lf 131953878499386) (lf 16711622837) (lf 16711622837)) (node (lf 107598382910851810972958756) (lf 78074720927756) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3211577) (lf 8191183115727181119514) (lf 3211577) (lf 3211577))) (node (node (lf 51129505521677) (lf 1144039658738401380) (lf 51129505521677) (lf 51129505521677)) (node (lf 56630687948871) (lf 9298167921729048674362) (lf 56630687948871) (lf 56630687948871)) (node (lf 1941675) (lf 122055186694156) (lf 1941675) (lf 1941675)) (node (lf 3391851) (lf 7674593222366639472676) (lf 3391851) (lf 3391851))) (node (node (lf 2751782949) (lf 123151745400860) (lf 2751782949) (lf 2751782949)) (node (lf 53331750395921) (lf 1022438071088152588) (lf 53331750395921) (lf 53331750395921)) (node (lf 958563) (lf 104463134605326) (lf 958563) (lf 958563)) (node (lf 136348368306204) (lf 118760007204926) (lf 136348368306204) (lf 136348368306204))))) (node (node (node (node (lf 1204357) (lf 94566926172204) (lf 8117540278809540624454) (lf 1204357)) (node (lf 8560118009301034123428) (lf 1117018059967332380) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14832672917) (lf 1022405086275698708) (lf 14832672917) (lf 14832672917)) (node (lf 8389566517) (lf 7010438369321756573716) (lf 8389566517) (lf 8389566517))) (node (node (lf 11476787339) (lf 15033475168) (lf 11476787339) (lf 11476787339)) (node (lf 62125695672337) (lf 1035923578652573742) (lf 62125695672337) (lf 62125695672337)) (node (lf 8523604047) (lf 11812167728) (lf 8523604047) (lf 8523604047)) (node (lf 1148553160883421374) (lf 8117288050842128351254) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 810731505810817156) (lf 131950321729614) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1482925) (lf 15435874390) (lf 1482925) (lf 1482925)) (node (lf 9076870068535266394278) (lf 6789095450437302304780) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3293511) (lf 127553684439066) (lf 3293511) (lf 3293511))) (node (node (lf 6375563279) (lf 837764092583575580) (lf 6375563279) (lf 6375563279)) (node (lf 14027399367) (lf 1080989262411497548) (lf 14027399367) (lf 14027399367)) (node (lf 16980517101) (lf 7969669057857863204878) (lf 16980517101) (lf 16980517101)) (node (lf 3375485) (lf 7674674288259443916838) (lf 3375485) (lf 3375485)))) (node (node (node (lf 172037) (lf 11678048302) (lf 120960775323736) (lf 172037)) (node (lf 24741897609229) (lf 102266124582956) (lf 24741897609229) (lf 24741897609229)) (node (lf 103367511432038939215151174) (lf 1022435872735952918) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8523800663) (lf 6051252713483388846100) (lf 8523800663) (lf 8523800663))) (node (node (lf 5301723147) (lf 17046757502) (lf 5301723147) (lf 5301723147)) (node (lf 3959857203) (lf 123157382692916) (lf 3959857203) (lf 3959857203)) (node (lf 12986944728738600517664) (lf 1022439174492110918) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3227925) (lf 7674737329858134196246) (lf 3227925) (lf 3227925))) (node (node (lf 5972893717) (lf 131948912230405) (lf 5972893717) (lf 5972893717)) (node (lf 1564849) (lf 131956831289446) (lf 1564849) (lf 1564849)) (node (lf 132506789404841) (lf 8191075021639542636556) (lf 132506789404841) (lf 132506789404841)) (node (lf 3342673) (lf 101165807632416) (lf 3342673) (lf 3342673))) (node (node (lf 11208532131) (lf 1144013269854748700) (lf 11208532131) (lf 11208532131)) (node (lf 51132458688525) (lf 1135030259721961558) (lf 51132458688525) (lf 51132458688525)) (node (lf 7449731119) (lf 8117288046444081840142) (lf 7449731119) (lf 7449731119)) (node (lf 123154228576263) (lf 104465416306736) (lf 123154228576263) (lf 123154228576263)))) (node (node (node (lf 335879) (lf 12080685108) (lf 335879) (lf 335879)) (node (lf 15906218149) (lf 1135001672419475500) (lf 15906218149) (lf 15906218149)) (node (lf 16711884953) (lf 1022413883174158368) (lf 16711884953) (lf 16711884953)) (node (lf 136905641107641) (lf 7010591491709087449108) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 5436219409) (lf 1135009369605242938) (lf 5436219409) (lf 5436219409)) (node (lf 12148170901) (lf 9371954894725486215220) (lf 12148170901) (lf 12148170901)) (node (lf 1013431976446263456) (lf 1044959923018727518) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3391789) (lf 8191075029336124031002) (lf 3391789) (lf 3391789))) (node (node (lf 3959660571) (lf 1144037459580928096) (lf 3959660571) (lf 3959660571)) (node (lf 1613893) (lf 1035930175722340410) (lf 1613893) (lf 1613893)) (node (lf 909421) (lf 8117423153333391573004) (lf 909421) (lf 909421)) (node (lf 3391845) (lf 7969930276531855818784) (lf 3391845) (lf 3391845))) (node (node (lf 8412526037914533249156) (lf 1080966172666970140) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 100949364581849158054887438) (lf 1022395190134030348) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 132507191877809) (lf 8191147080333092323342) (lf 132507191877809) (lf 132507191877809)) (node (lf 5771591685) (lf 120958627840056) (lf 5771591685) (lf 5771591685)))) (node (node (node (lf 1384593) (lf 1116991671687872519) (lf 1384593) (lf 1384593)) (node (lf 131403519221927) (lf 123156980039726) (lf 131403519221927) (lf 131403519221927)) (node (lf 68725987057693) (lf 1022439172210409508) (lf 68725987057693) (lf 68725987057693)) (node (lf 14020088513050675347548) (lf 127553281785876) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 10403094675) (lf 136347495530501) (lf 10403094675) (lf 10403094675)) (node (lf 11585104751532957909034) (lf 639052) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 128108474179749) (lf 6789068428839538032652) (lf 128108474179749) (lf 128108474179749)) (node (lf 3326265) (lf 7674701303260138422298) (lf 3326265) (lf 3326265))) (node (node (lf 10478164980977407000588) (lf 1117019159478976519) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1035937878814244998) (lf 8855473085556978401338) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1859787) (lf 5903624714399380570126) (lf 1859787) (lf 1859787)) (node (lf 3539307) (lf 8560081973902582349860) (lf 3539307) (lf 3539307))) (node (node (lf 3288670245) (lf 138546787237916) (lf 3288670245) (lf 3288670245)) (node (lf 101553901350691461298454544) (lf 1022398488803180558) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 974899) (lf 107761669537806) (lf 974899) (lf 974899)) (node (lf 138547391594524) (lf 122058542137406) (lf 138547391594524) (lf 138547391594524))))) (node (node (node (node (lf 1204359) (lf 1035922479140667397) (lf 8191345269503022563398) (lf 1204359)) (node (lf 3959808043) (lf 1135033558256893980) (lf 3959808043) (lf 3959808043)) (node (lf 120960776175764) (lf 1022431474555158548) (lf 120960776175764) (lf 120960776175764)) (node (lf 2040053) (lf 8191029990041315360788) (lf 2040053) (lf 2040053))) (node (node (lf 7453250302387237781643) (lf 15436144742) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11879702701) (lf 1035923578652639278) (lf 11879702701) (lf 11879702701)) (node (lf 53332690051161) (lf 1022435875017654328) (lf 53332690051161) (lf 53332690051161)) (node (lf 3383707) (lf 91269531746326) (lf 3383707) (lf 3383707))) (node (node (lf 10256777027746147745798) (lf 138547391594574) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 138550948823212) (lf 17046683734) (lf 138550948823212) (lf 138550948823212)) (node (lf 1908841) (lf 8117261023746805940236) (lf 1908841) (lf 1908841)) (node (lf 3440973) (lf 7674584212968361459744) (lf 3440973) (lf 3440973))) (node (node (lf 6375858199) (lf 1035922479140667420) (lf 6375858199) (lf 6375858199)) (node (lf 14564270277) (lf 1144046255204073548) (lf 14564270277) (lf 14564270277)) (node (lf 16980484269) (lf 5903651735997144842254) (lf 16980484269) (lf 16980484269)) (node (lf 3473789) (lf 8191210143922015158310) (lf 3473789) (lf 3473789)))) (node (node (node (lf 1220741) (lf 95666571952174) (lf 127558113624156) (lf 1220741)) (node (lf 11068532859376786292772) (lf 123156845821996) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 66526963769431) (lf 15234940950) (lf 66526963769431) (lf 66526963769431)) (node (lf 17114783975) (lf 7305631310497920057364) (lf 17114783975) (lf 17114783975))) (node (node (lf 95667176464518) (lf 102263507501114) (lf 95667176464518) (lf 95667176464518)) (node (lf 12550824099) (lf 136351522422836) (lf 12550824099) (lf 12550824099)) (node (lf 123710025212113) (lf 1022435876628267088) (lf 123710025212113) (lf 123710025212113)) (node (lf 3293463) (lf 8191291199919214952470) (lf 3293463) (lf 3293463))) (node (node (lf 10268893333) (lf 136348502523990) (lf 10268893333) (lf 10268893333)) (node (lf 1515697) (lf 136355548954736) (lf 1515697) (lf 1515697)) (node (lf 132506789388489) (lf 8117306059743079727116) (lf 132506789388489) (lf 132506789388489)) (node (lf 3227993) (lf 8191210140623480274976) (lf 3227993) (lf 3227993))) (node (node (lf 12013854883) (lf 704540) (lf 12013854883) (lf 12013854883)) (node (lf 51132458639373) (lf 8486529217773582450784) (lf 51132458639373) (lf 51132458639373)) (node (lf 17114718439) (lf 6789140487533087719438) (lf 17114718439) (lf 17114718439)) (node (lf 95666571690012) (lf 114361021104176) (lf 95666571690012) (lf 95666571690012)))) (node (node (node (lf 598033) (lf 98961147199493) (lf 598033) (lf 598033)) (node (lf 26941189349415) (lf 9298167914032467279916) (lf 26941189349415) (lf 26941189349415)) (node (lf 14967087307) (lf 1022435873407041568) (lf 14967087307) (lf 14967087307)) (node (lf 1121531563521802424) (lf 7969849205141493235732) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 14026940559) (lf 8926183500) (lf 14026940559) (lf 14026940559)) (node (lf 101716973625493) (lf 8855473082258443518004) (lf 101716973625493) (lf 101716973625493)) (node (lf 1876195) (lf 5903597691702104670220) (lf 1876195) (lf 1876195)) (node (lf 3522861) (lf 90170288537626) (lf 3522861) (lf 3522861))) (node (node (lf 18143888236565) (lf 1080989262411497477) (lf 18143888236565) (lf 18143888236565)) (node (lf 11953940561512800755716) (lf 1144016568389845050) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 909411) (lf 8117459182130410602508) (lf 909411) (lf 909411)) (node (lf 3539301) (lf 114359947362336) (lf 3539301) (lf 3539301))) (node (node (lf 56628003282983) (lf 123151745384476) (lf 56628003282983) (lf 56628003282983)) (node (lf 1712209) (lf 1022405085738827788) (lf 1712209) (lf 1712209)) (node (lf 132506789224625) (lf 8560117990604973473806) (lf 132506789224625) (lf 132506789224625)) (node (lf 123151744991239) (lf 8191237178713918963774) (lf 123151744991239) (lf 123151744991239)))) (node (node (node (lf 1646761) (lf 1144013270325116980) (lf 1646761) (lf 1646761)) (node (lf 105015105904783) (lf 136351119769646) (lf 105015105904783) (lf 105015105904783)) (node (lf 2072797) (lf 1022425978204897318) (lf 2072797) (lf 2072797)) (node (lf 14093884496544902529118) (lf 7305604289999667413014) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 12013756563) (lf 139646433067013) (lf 12013756563) (lf 12013756563)) (node (lf 12819325107) (lf 16107044940) (lf 12819325107) (lf 12819325107)) (node (lf 9003056068993060733092) (lf 7969660049559096819724) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3473723) (lf 8560145018799807512602) (lf 3473723) (lf 3473723))) (node (node (lf 4228128795) (lf 1135039056419192944) (lf 4228128795) (lf 4228128795)) (node (lf 1646665) (lf 9298276008120105762874) (lf 1646665) (lf 1646665)) (node (lf 1941613) (lf 7674512145478718750734) (lf 1941613) (lf 1941613)) (node (lf 3441009) (lf 8117423166527531106340) (lf 3441009) (lf 3441009))) (node (node (lf 7046832169) (lf 131948912230428) (lf 7046832169) (lf 7046832169)) (node (lf 131956429430984) (lf 1022413881966198798) (lf 131956429430984) (lf 131956429430984)) (node (lf 2023669) (lf 8117504219226196017166) (lf 2023669) (lf 2023669)) (node (lf 783720902088310828) (lf 108864805060676) (lf 783720902088310828) (lf 783720902088310828)))))) (node (node (node (node (node (lf 548871) (lf 11543830572) (lf 8560262135479863541828) (lf 548871)) (node (lf 15637749927) (lf 1035951066443415580) (lf 15637749927) (lf 15637749927)) (node (lf 1080987069898621072) (lf 1022435872199081998) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 1859763) (lf 8191345238716696985614) (lf 1859763) (lf 1859763))) (node (node (lf 2885787659) (lf 638981) (lf 2885787659) (lf 2885787659)) (node (lf 8781505959783715651750) (lf 1008901980485681198) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6510338135) (lf 15235072038) (lf 6510338135) (lf 6510338135)) (node (lf 140204310388959) (lf 6051252714582900473878) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 10182728842672787832836) (lf 123154228576334) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 105015911276699) (lf 15301640270) (lf 105015911276699) (lf 105015911276699)) (node (lf 108203214782563297027211302) (lf 5682272791614206427148) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3490115) (lf 8117504225823265783834) (lf 3490115) (lf 3490115))) (node (node (lf 4228128783) (lf 1135043454465704056) (lf 4228128783) (lf 4228128783)) (node (lf 5436416069) (lf 139646433083468) (lf 5436416069) (lf 5436416069)) (node (lf 8389501029) (lf 5682272792713718054926) (lf 8389501029) (lf 8389501029)) (node (lf 3252619) (lf 114360215797796) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1597579) (lf 1135001672419213317) (lf 8560262142076933308496) (lf 1597579)) (node (lf 11745452195) (lf 95669054717996) (lf 11745452195) (lf 11745452195)) (node (lf 48934106587159) (lf 15234924564) (lf 48934106587159) (lf 48934106587159)) (node (lf 16443547829) (lf 7010456383720266088468) (lf 16443547829) (lf 16443547829))) (node (node (lf 81000834017446539126980612) (lf 16644087928) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879686289) (lf 8855446057362144362542) (lf 11879686289) (lf 11879686289)) (node (lf 53332689952801) (lf 1022425980218163268) (lf 53332689952801) (lf 53332689952801)) (node (lf 3293449) (lf 7969822184643240591382) (lf 3293449) (lf 3293449))) (node (node (lf 1253401) (lf 123154228576342) (lf 1253401) (lf 1253401)) (node (lf 8523341871) (lf 138553498501216) (lf 8523341871) (lf 8523341871)) (node (lf 66528037642341) (lf 6493974566855176880140) (lf 66528037642341) (lf 66528037642341)) (node (lf 3408207) (lf 7010555469509138186272) (lf 3408207) (lf 3408207))) (node (node (lf 2214830097) (lf 95662612267036) (lf 2214830097) (lf 2214830097)) (node (lf 5302231115) (lf 139646433149006) (lf 5302231115) (lf 5302231115)) (node (lf 7584211023) (lf 7969687072256372719630) (lf 7584211023) (lf 7584211023)) (node (lf 3408255) (lf 127554489745446) (lf 3408255) (lf 3408255)))) (node (node (node (lf 319495) (lf 1080959575597105157) (lf 319495) (lf 319495)) (node (lf 97318390292645) (lf 139649520484396) (lf 97318390292645) (lf 97318390292645)) (node (lf 12691900403601495359512) (lf 1022435873004388378) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 13872496543863466164280) (lf 87970862596116) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 3288473615) (lf 1026922976333217797) (lf 3288473615) (lf 3288473615)) (node (lf 31339638464533) (lf 1008905279020564532) (lf 31339638464533) (lf 31339638464533)) (node (lf 123709890961617) (lf 15235416144) (lf 123709890961617) (lf 123709890961617)) (node (lf 3490079) (lf 122055857782806) (lf 3490079) (lf 3490079))) (node (node (lf 12416393365) (lf 1026943869269082208) (lf 12416393365) (lf 12416393365)) (node (lf 1597507) (lf 139654889193596) (lf 1597507) (lf 1597507)) (node (lf 136905372803241) (lf 8117360102938608271372) (lf 136905372803241) (lf 136905372803241)) (node (lf 3375457) (lf 8117450185926272122912) (lf 3375457) (lf 3375457))) (node (node (lf 55528894341157) (lf 16643981340) (lf 55528894341157) (lf 55528894341157)) (node (lf 100344827939107644646129676) (lf 9372081019704308629600) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 62129454063665) (lf 90169483231246) (lf 62129454063665) (lf 62129454063665)) (node (lf 1089564) (lf 8117423177522647384120) (lf 1089564) (lf 1089564)))) (node (node (node (lf 1384583) (lf 1026919680013271092) (lf 1384583) (lf 1384583)) (node (lf 34637770711055) (lf 8412526041208705155118) (lf 34637770711055) (lf 34637770711055)) (node (lf 14899970202) (lf 1022408385884373028) (lf 14899970202) (lf 14899970202)) (node (lf 1040507) (lf 108861583835156) (lf 1040507) (lf 1040507))) (node (node (lf 14027071633) (lf 125353251864652) (lf 14027071633) (lf 14027071633)) (node (lf 11511308765289616048152) (lf 12482953274) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 57731139018789) (lf 7305550241306580729868) (lf 57731139018789) (lf 57731139018789)) (node (lf 3424565) (lf 8191147086930162090010) (lf 3424565) (lf 3424565))) (node (node (lf 51129237069837) (lf 1135032458745249797) (lf 51129237069837) (lf 51129237069837)) (node (lf 1630279) (lf 1135009369000951866) (lf 1630279) (lf 1630279)) (node (lf 1958125) (lf 118756651761676) (lf 1958125) (lf 1958125)) (node (lf 3506535) (lf 120957017227296) (lf 3506535) (lf 3506535))) (node (node (lf 1035923583082487942) (lf 138546787221532) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 53331750412305) (lf 1022425976460066828) (lf 53331750412305) (lf 53331750412305)) (node (lf 1085498367650955440) (lf 8117423154432903200782) (lf 1085498367650955440) (lf 1085498367650955440)) (node (lf 126452897726492) (lf 114361960628286) (lf 126452897726492) (lf 126452897726492))))) (node (node (node (node (lf 548883) (lf 94566926090284) (lf 8117504250012521594950) (lf 548883)) (node (lf 12416589993) (lf 1144037459110920220) (lf 12416589993) (lf 12416589993)) (node (lf 16443449541) (lf 9530466318) (lf 16443449541) (lf 16443449541)) (node (lf 8121131109) (lf 5682272796012252938260) (lf 8121131109) (lf 8121131109))) (node (node (lf 11476770955) (lf 1089622) (lf 11476770955) (lf 11476770955)) (node (lf 1450033) (lf 95663283617838) (lf 1450033) (lf 1450033)) (node (lf 69825364418639) (lf 1022435874480783408) (lf 69825364418639) (lf 69825364418639)) (node (lf 140204243271870) (lf 7305631311597431685142) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 10268876947) (lf 126450682937349) (lf 10268876947) (lf 10268876947)) (node (lf 1532077) (lf 17046683726) (lf 1532077) (lf 1532077)) (node (lf 128108608413863) (lf 8191029985643268849676) (lf 128108608413863) (lf 128108608413863)) (node (lf 3211591) (lf 118757591285786) (lf 3211591) (lf 3211591))) (node (node (lf 4228079639) (lf 1144052852877934716) (lf 4228079639) (lf 4228079639)) (node (lf 7047094345) (lf 1135030259721961548) (lf 7047094345) (lf 7047094345)) (node (lf 8389500973) (lf 6493929531958414721038) (lf 8389500973) (lf 8389500973)) (node (lf 3449251) (lf 8191147093527231856678) (lf 3449251) (lf 3449251)))) (node (node (node (lf 7158066364012550996100) (lf 810743599364210734) (lf 120960238452816) (lf 7158066364012550996100)) (node (lf 12550758539) (lf 9297942734051098345516) (lf 12550758539) (lf 12550758539)) (node (lf 47834326425623) (lf 1022418280549646358) (lf 47834326425623) (lf 47834326425623)) (node (lf 8121147495) (lf 8191048004439824875540) (lf 8121147495) (lf 8121147495))) (node (node (lf 94567463469188) (lf 17046683653) (lf 94567463469188) (lf 94567463469188)) (node (lf 16174686353) (lf 9371981913024715604014) (lf 16174686353) (lf 16174686353)) (node (lf 53332287299617) (lf 1022431477910601798) (lf 53332287299617) (lf 53332287299617)) (node (lf 3260685) (lf 8117423158830949711894) (lf 3260685) (lf 3260685))) (node (node (lf 5972893719) (lf 125353386082390) (lf 5972893719) (lf 5972893719)) (node (lf 140200551866543) (lf 136354743648356) (lf 140200551866543) (lf 140200551866543)) (node (lf 136904835916005) (lf 7674566187574735667212) (lf 136904835916005) (lf 136904835916005)) (node (lf 3211601) (lf 7010591498306157215776) (lf 3211601) (lf 3211601))) (node (node (lf 15100813457) (lf 12080021532) (lf 15100813457) (lf 15100813457)) (node (lf 51132727140427) (lf 1144037459110920270) (lf 51132727140427) (lf 51132727140427)) (node (lf 7449927727) (lf 6493974567954688507918) (lf 7449927727) (lf 7449927727)) (node (lf 95666437472263) (lf 7674701315354766327856) (lf 95666437472263) (lf 95666437472263)))) (node (node (node (lf 1368199) (lf 1144009971790233646) (lf 1368199) (lf 1368199)) (node (lf 130304007577765) (lf 94563771973676) (lf 130304007577765) (lf 130304007577765)) (node (lf 16711950553) (lf 15234973722) (lf 16711950553) (lf 16711950553)) (node (lf 136905775325369) (lf 7674638249566820237332) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 5435957261) (lf 1080966174076698682) (lf 5435957261) (lf 5435957261)) (node (lf 12416622771) (lf 1080962874132250676) (lf 12416622771) (lf 12416622771)) (node (lf 1013431976714764496) (lf 15235481688) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3195173) (lf 7010483408616565243930) (lf 3195173) (lf 3195173))) (node (node (lf 14564139161) (lf 1135030259721961477) (lf 14564139161) (lf 14564139161)) (node (lf 13624713411) (lf 1080966172667117626) (lf 13624713411) (lf 13624713411)) (node (lf 9150634525732254580904) (lf 7231979437793722482700) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3490145) (lf 8191246169420499304480) (lf 3490145) (lf 3490145))) (node (node (lf 125906229502117) (lf 1008908577555300380) (lf 125906229502117) (lf 125906229502117)) (node (lf 52232238784527) (lf 9298240003512342544486) (lf 52232238784527) (lf 52232238784527)) (node (lf 13577312605488510795824) (lf 91268994875406) (lf 13577312605488510795824) (lf 13577312605488510795824)) (node (lf 9060319260) (lf 8191291218610912624696) (lf 9060319260) (lf 9060319260)))) (node (node (node (lf 1384581) (lf 1080962874132037637) (lf 1384581) (lf 1384581)) (node (lf 97318524510351) (lf 11677564974) (lf 97318524510351) (lf 97318524510351)) (node (lf 1810525) (lf 1022425978070679588) (lf 1810525) (lf 1810525)) (node (lf 1711436586065756268) (lf 8191345242015231868948) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1543675923) (lf 126452897726540) (lf 1543675923) (lf 1543675923)) (node (lf 16711622825) (lf 136351925076026) (lf 16711622825) (lf 16711622825)) (node (lf 107598678076771388835266596) (lf 5903624713299868942348) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3227961) (lf 101165404979226) (lf 3227961) (lf 3227961))) (node (node (lf 51129237020685) (lf 1080990361923141637) (lf 51129237020685) (lf 51129237020685)) (node (lf 98530627489893313900199942) (lf 9371954898024021098554) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1958115) (lf 127552744914956) (lf 1958115) (lf 1958115)) (node (lf 3441003) (lf 91270471270436) (lf 3441003) (lf 3441003))) (node (node (lf 3288670247) (lf 125351037091868) (lf 3288670247) (lf 3288670247)) (node (lf 62128917192777) (lf 1022439170599796748) (lf 62128917192777) (lf 62128917192777)) (node (lf 958547) (lf 7305793436785970806798) (lf 958547) (lf 958547)) (node (lf 136347495137287) (lf 8191345265104976052286) (lf 136347495137287) (lf 136347495137287))))) (node (node (node (node (lf 1335429) (lf 1008900883457245228) (lf 8191327255104513048646) (lf 1335429)) (node (lf 1400875) (lf 1144039658134208540) (lf 1400875) (lf 1400875)) (node (lf 16443482261) (lf 1022407285298987028) (lf 16443482261) (lf 16443482261)) (node (lf 7852564533) (lf 7305586274501646270484) (lf 7852564533) (lf 7852564533))) (node (node (lf 13624270987) (lf 15033491552) (lf 13624270987) (lf 13624270987)) (node (lf 11215841098488869093392) (lf 1135002771931119662) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 17114603743) (lf 1022421581366280248) (lf 17114603743) (lf 17114603743)) (node (lf 3162371) (lf 8191075027137100775446) (lf 3162371) (lf 3162371))) (node (node (lf 1237015) (lf 136347495546885) (lf 1237015) (lf 1237015)) (node (lf 2072757) (lf 16107044950) (lf 2072757) (lf 2072757)) (node (lf 8781695141208057757862) (lf 7010456379322219577356) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3342663) (lf 6125057710773940551712) (lf 3342663) (lf 3342663))) (node (node (lf 6375858203) (lf 94563100622876) (lf 6375858203) (lf 6375858203)) (node (lf 14564270279) (lf 1117018059967332428) (lf 14564270279) (lf 14564270279)) (node (lf 16175177901) (lf 8117243010447808053262) (lf 16175177901) (lf 16175177901)) (node (lf 3391869) (lf 8560118003799113007142) (lf 3391869) (lf 3391869)))) (node (node (node (lf 303109) (lf 837765197128482862) (lf 122060286967896) (lf 303109)) (node (lf 26941055082509) (lf 11543347244) (lf 26941055082509) (lf 26941055082509)) (node (lf 103367511432038939215052822) (lf 1022438071759241238) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 7986798679) (lf 6493974571253223391252) (lf 7986798679) (lf 7986798679))) (node (node (lf 5301985295) (lf 102259682131973) (lf 5301985295) (lf 5301985295)) (node (lf 12550840499) (lf 125356405981236) (lf 12550840499) (lf 12550840499)) (node (lf 12986944728738600452128) (lf 1044959921408114758) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3277077) (lf 8191246163922941165590) (lf 3277077) (lf 3277077))) (node (node (lf 3825475609) (lf 131950455947350) (lf 3825475609) (lf 3825475609)) (node (lf 1564833) (lf 136354877866086) (lf 1564833) (lf 1564833)) (node (lf 136904835915977) (lf 8560009903114404757516) (lf 136904835915977) (lf 136904835915977)) (node (lf 3424599) (lf 7674701306558673305632) (lf 3424599) (lf 3424599))) (node (node (lf 11476967587) (lf 12482723868) (lf 11476967587) (lf 11476967587)) (node (lf 51132727140421) (lf 1144037459110920278) (lf 51132727140421) (lf 51132727140421)) (node (lf 16175194343) (lf 8191075022739054264334) (lf 16175194343) (lf 16175194343)) (node (lf 139647037456389) (lf 7674728336952530599984) (lf 139647037456389) (lf 139647037456389)))) (node (node (node (lf 598023) (lf 12080701492) (lf 598023) (lf 598023)) (node (lf 15906218125) (lf 1144008871808434220) (lf 15906218125) (lf 15906218125)) (node (lf 136904298930377) (lf 1022418281220735008) (lf 136904298930377) (lf 136904298930377)) (node (lf 136904835801273) (lf 7969822183543728963604) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 9731956877) (lf 1144016568860000314) (lf 9731956877) (lf 9731956877)) (node (lf 99517816152213) (lf 8486529193584326639668) (lf 99517816152213) (lf 99517816152213)) (node (lf 1013430876934635680) (lf 15235530846) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3440941) (lf 8560009910810986151962) (lf 3440941) (lf 3440941))) (node (node (lf 12550627475) (lf 1144037459715145824) (lf 12550627475) (lf 12550627475)) (node (lf 55530505183301) (lf 1080966172667134010) (lf 55530505183301) (lf 55530505183301)) (node (lf 893027) (lf 8191210129628363997196) (lf 893027) (lf 893027)) (node (lf 3424613) (lf 8117504229121800667168) (lf 3424613) (lf 3424613))) (node (node (lf 8412526040113556504708) (lf 1116994970222805020) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 100949364644900102929465358) (lf 1022398488668962828) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507057856721) (lf 8560081961807954444302) (lf 132507057856721) (lf 132507057856721)) (node (lf 9060401180) (lf 122058139484216) (lf 9060401180) (lf 9060401180)))) (node (node (node (lf 1646737) (lf 1135006070465789957) (lf 1646737) (lf 1646737)) (node (lf 105015240155279) (lf 125356003328046) (lf 105015240155279) (lf 105015240155279)) (node (lf 68725718491165) (lf 1044959919126413348) (lf 68725718491165) (lf 68725718491165)) (node (lf 16980484317) (lf 5903651740395191353366) (lf 16980484317) (lf 16980484317))) (node (node (lf 12013707411) (lf 136348368306252) (lf 12013707411) (lf 12013707411)) (node (lf 11585104751532957909018) (lf 704588) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 9003074085041039229124) (lf 7010429357724455305228) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3359035) (lf 7969849208440028119066) (lf 3359035) (lf 3359035))) (node (node (lf 10478164982626875768844) (lf 1135033558256893957) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 1035937878814244998) (lf 9298194943326812946490) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1859755) (lf 6051198666989325418510) (lf 1859755) (lf 1859755)) (node (lf 3285391) (lf 96768029491236) (lf 3285391) (lf 3285391))) (node (node (lf 3825541157) (lf 139646433083420) (lf 3825541157) (lf 3825541157)) (node (lf 101553901350691461164236816) (lf 1022399588314824718) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 811091) (lf 8117459183229922230286) (lf 811091) (lf 811091)) (node (lf 138547525812252) (lf 127556100358206) (lf 138547525812252) (lf 138547525812252))))) (node (node (node (node (lf 1335431) (lf 1035922481221517356) (lf 120959567364166) (lf 1335431)) (node (lf 11745468587) (lf 1144040757645852700) (lf 11745468587) (lf 11745468587)) (node (lf 134155184308372) (lf 1022435872601735188) (lf 134155184308372) (lf 134155184308372)) (node (lf 16712114357) (lf 82473304375316) (lf 16712114357) (lf 16712114357))) (node (node (lf 1155085) (lf 16107044869) (lf 1155085) (lf 1155085)) (node (lf 132503030849709) (lf 1116988373153267758) (lf 132503030849709) (lf 132503030849709)) (node (lf 53332690051153) (lf 1022438074040942648) (lf 53332690051153) (lf 53332690051153)) (node (lf 3178761) (lf 7010555464011580047382) (lf 3178761) (lf 3178761))) (node (node (lf 83573018345606) (lf 138547525812302) (lf 83573018345606) (lf 83573018345606)) (node (lf 1564735) (lf 125359358771296) (lf 1564735) (lf 1564735)) (node (lf 62129454243941) (lf 8191048000041778364428) (lf 62129454243941) (lf 62129454243941)) (node (lf 3457357) (lf 90170691190816) (lf 3457357) (lf 3457357))) (node (node (lf 6375858191) (lf 1080958476085461020) (lf 6375858191) (lf 6375858191)) (node (lf 15638012101) (lf 123151745466446) (lf 15638012101) (lf 15638012101)) (node (lf 1135039063399366828) (lf 6125012664882062114830) (lf 1135039063399366828) (lf 1135039063399366828)) (node (lf 3506557) (lf 104464745218086) (lf 3506557) (lf 3506557)))) (node (node (node (lf 1351813) (lf 95666572017710) (lf 127558247841886) (lf 1351813)) (node (lf 90673421184014633310388236) (lf 125355869110316) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 53332287348761) (lf 1022405086678351898) (lf 53332287348761) (lf 53332287348761)) (node (lf 139654621749478) (lf 7674566191972782178324) (lf 139654621749478) (lf 139654621749478))) (node (node (lf 95667109314694) (lf 102260353220613) (lf 95667109314694) (lf 95667109314694)) (node (lf 12550824083) (lf 139650057355316) (lf 12550824083) (lf 12550824083)) (node (lf 123710025212065) (lf 1022438075651555408) (lf 123710025212065) (lf 123710025212065)) (node (lf 3326231) (lf 114359276273686) (lf 3326231) (lf 3326231))) (node (node (lf 10805780631) (lf 138547525812310) (lf 10805780631) (lf 10805780631)) (node (lf 1515681) (lf 138554572243056) (lf 1515681) (lf 1515681)) (node (lf 132506789388457) (lf 90169349013516) (lf 132506789388457) (lf 132506789388457)) (node (lf 3277145) (lf 104464342564896) (lf 3277145) (lf 3277145))) (node (node (lf 8338730055520019054755) (lf 15033171996) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 100344827939109294114947140) (lf 8855464099248444571744) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040911023) (lf 7231862345302922264590) (lf 16040911023) (lf 16040911023)) (node (lf 98959536390149) (lf 118759067680816) (lf 98959536390149) (lf 98959536390149)))) (node (node (node (lf 79791760605869320014184452) (lf 98964972601396) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 26941189349391) (lf 98967723868206) (lf 26941189349391) (lf 26941189349391)) (node (lf 14967087259) (lf 1022438072430329888) (lf 14967087259) (lf 14967087259)) (node (lf 9187586568371679461560) (lf 8117423157731438084116) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 10805715085) (lf 9060401228) (lf 10805715085) (lf 10805715085)) (node (lf 12148056213) (lf 9150620987438333214772) (lf 12148056213) (lf 12148056213)) (node (lf 1892579) (lf 6051171644292049518604) (lf 1892579) (lf 1892579)) (node (lf 3457327) (lf 7010510430214329516058) (lf 3457327) (lf 3457327))) (node (node (lf 18143888236557) (lf 1080989263820882020) (lf 18143888236557) (lf 18143888236557)) (node (lf 125907571876035) (lf 1008908577555529786) (lf 125907571876035) (lf 125907571876035)) (node (lf 909355) (lf 8191246158425383026700) (lf 909355) (lf 909355)) (node (lf 3359079) (lf 8191327234213792120864) (lf 3359079) (lf 3359079))) (node (node (lf 10847144904496058220550) (lf 125351037075484) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 53331750412365) (lf 1022407284762116108) (lf 53331750412365) (lf 53331750412365)) (node (lf 1085498367919587536) (lf 101164599672846) (lf 1085498367919587536) (lf 1085498367919587536)) (node (lf 125351036682245) (lf 8191246185913173721150) (lf 125351036682245) (lf 125351036682245)))) (node (node (node (lf 7379454317793767374980) (lf 12483338298) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 105015105872015) (lf 138550143057966) (lf 105015105872015) (lf 105015105872015)) (node (lf 16980386013) (lf 936839988602601510) (lf 16980386013) (lf 16980386013)) (node (lf 14093884496544902529086) (lf 7674539171474529533974) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 801725406134829203) (lf 139646903238732) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 12819325083) (lf 16643981388) (lf 12819325083) (lf 12819325083)) (node (lf 9003074083391570215076) (lf 8117234002149041668108) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3506491) (lf 104463939911706) (lf 3506491) (lf 3506491))) (node (node (lf 6375612443) (lf 1135039056553410672) (lf 6375612443) (lf 6375612443)) (node (lf 4899528773) (lf 123151745400908) (lf 4899528773) (lf 4899528773)) (node (lf 7584194661) (lf 8117234003248553295886) (lf 7584194661) (lf 7584194661)) (node (lf 3457393) (lf 104464611000356) (lf 3457393) (lf 3457393))) (node (node (lf 7046897705) (lf 136347495612444) (lf 7046897705) (lf 7046897705)) (node (lf 123159329702032) (lf 1022425976594284558) (lf 123159329702032) (lf 123159329702032)) (node (lf 2007267) (lf 8191291195521168441358) (lf 2007267) (lf 2007267)) (node (lf 810742494416699397) (lf 7969930296323065118788) (lf 810742494416699397) (lf 810742494416699397)))))))
set_option maxRecDepth 524288 in
private def p28038 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18430f82b722a90186020876303ba01826bbc61d0845018601f803b0446226442a8833100a161c0e382191b1608f4419806100de005c0f0803f1aee09847b74d8b8cca1b7438287a120bd35de01f8f7e83bb0184037801703c23a6c02087630c820772165c4d90ea61b9427582cb0a3a0b8c32d4cdf8c261ece2c390aa83bb00fc01d8223002a01b4030811f002601ac05c806f002e078401e80310032010403888990f66215441988051136071c6dd81dd11120dd405b8dbf1b1637046bb8337066604a41bf8cdf05d236f274dc4df22b136ee74d8dbb066e060478b42238552088c12c517d8c72458a8bdc4d90ea61b4c275823d0a3a0a3c2f051798c72436a36cc7810db145de227841ca2eb058c61f51739d9638dc0b18d26a2e31f1c23a88948ce319943385051843a41428acc5310c7645628b7d10d03b60a3c134516d9c8e34e40b18ed8a21b14c42db85e0a147071c7bb466f8cde428c886472b8f021caa859c58709b2185433288d72166213c10e82b505ea1bdc3d287530f2a13a433a83b111fd42de85b86f6a167235c427821d056a0bd42d790b2a2ab00f401f9154a2d713340d8475985821822374c7590f021ba28b4c03b007e0a7c10f8258a2cf08f48b2c7570f1e1b5a8aec5730bc936b60f68c8499bf457401d803f19be032c6d6515d807600fc8ae51638b721a3a8b0c7a50dee0bd28afc03b007e17842b98258a2bb03140618d24a2b70aa412c51598b6e14528abc5bb054217823b1c4dd22ad1ca63b1878f0e51455e30d853b09ed455617682e0a2a71e043ac5151889e10828a7c5ab0a0945363c386a300bd0fd61fa912da25a017a8a5c7570f1e1e6a8a4c14100fd451e22c807ea28b0f348a1c42d1209450689f81070e761ace3c986b2a27f0e24225513d8d9606aa89dc45922730fec03f47858f1e1e142fd473d8f0e1cf2355c7930d5544de0a680e500fd44d61d08658a267039c03f4949928e252403f51318896427602f909d0e7d44b689686a2a25f1cf4896c7870e6144ae19e85e092db25ac4b6807ea2530cf432d512781ba01fa892c14f00fd448e1508344a2430abc156807ea23f0a7c88ec5bb0515446e23a81a9096d436e2e090daa23318f42de868ea22f1e3c39b51158ad64102396c7510e59444e0a7820f222303a403f47018e0a1c02887c7810ec942ce2b290b30df944363d186f70cff199c33f85f505e9442e8398794a2130cdc34751078f321d22882c7950e4b1e9439251038c6616ac33e510181b602ea87fc57508d543f61b68504a1f711cc2c880a120dd43e61cf807ea1ef427402f50f58af211aa377c7870ddd1db63b687990e4d1d063a086f38e8a1bca879c5a50cf943c62dd85e48ee31dc42b250ef8b721a32876c5bb050d43ae1b69020a19f0af415f90cf08d91a6634c8796a1d30f842e746838cce1a0a873c07700f606c23a7c5b90d25100e20187248d371a6c3a750e581f2049286ec58f21ba19f2871c6670cda42e4870c6670c6616ac33f50df89b6141a86ed0b90ce5436e197868ea1b3081c10084f88ed7137c27181e28d3b1a743b58564a1af19d486ac5650f2a1e943b550d38756433a868c09b02ae433e1d4802ea19b11e423350cb89c2138c01750c98c6a123c33e471f8f021c7a863c5cb218b1e5c3cc877aa18741143bc50c18b4a42fe333867ea17b3cfc73181691ab142ee114828aa173428c3d150b78d3a1e5433750b58f1e1d8a824d0490ac942ce3c08770a163156c2b185cf04be0f5a857c143023d42b62c090ab8cca19ba854c623214f11f433c467d8cce19f2852c47f0c4619e2851c7a50f291b7e3c086de824302fc05e802300e60482850c1e10b7e079284fc04f03c216fc83d42e985d2017c378909d8eee1a9284dc34d06e909d6027850b04ea078a84cc03f040206d40ea40ab8076094405540f781ee18227adc391071a3d6a84bc03d028e01fa84ac1b503a53d4626e84e106c93d067a0838106fe3d0a7a0cf4b070e3d027a4d0951ea20dfc7a45095870a0e2c7a0435186a20dca000c00b00020d62845c04f2115424e0fe81f91e31424607a81148613056c184908f88c615ea846c0f5028e0452845c1e5005a0dda844c3950809421e028839900fd42167b585c71eb9420e26f863d0c114206129907ca0ff0bfc0ad507d807602aa367c7930d9d41e60279078a0f7080402781b503c941e60f2801700fd41de31c90758b820cb434742ef85de0bc403f46fb874601fa2abc5570cea1e5434e86f70f060bd42b085fa8aaf155c2ad85fb05ea1e143c786faa0d3199c192906920b21a12839c7a50ded41c683184b088071e943a343fd87fa01dc201506f87be0e9c1e2506d8af211b2829c59120a5413e26c86170b16413a835c4dd09ed41a6333832502aa419e10d82f8a0cb0e7432c5063a08a1d1a830c46f08d5417e30a858f0cdd4176333905ea0ab199c82a869d0f2a417437c86990f4e417e34086830bd61554337505d85ee17c4826505b891a199c0aa847520aa1a743ca86710bd617c434082f720b31e9c82bc7990df1415633386f70f460bdc2fa8680a0a702841215051856a0bd2827c1c709dd413617c855b0cdd412e33385b3043219fc2b287a720931e643b650478c1a163433750458f4a1e8a821c0a102e5410623e84648a97120c1d3836d07a515262a4807d0a95) (q (ReplayFast.packedGroup 6 0x19a417d46758cca19d2339c6650ce5411e33290468d0b199c34244eb89b213aa276c4d909d913be26c84eea143012c8bb509f809a42ba84dc61f22a942560259100a123087c88f4275840609d2846c201213d417e02790a081570384055504d89ba43627a8c051213536ee02690e48f4716c4864476d840242523b5c03d21191d9601e90908ec7023484041e1809e07820f1c04f03c5079602781e483d3013c0f4437b80a20dea1bac05106e90dce028837286f301441bc41e7809e079a0e9c03f03a502be01d80ae815b00ec05641bf89c606fa1a9c4e106a5045601e8114817f012c05f451b89be146a092c04d0249048e0268122817b012c05e40b9809602e205dc04b017502c601d80b0823f013408f44f989ba13e227ec4dd09f9146626f85188a2f137c28b451589be1452289c4df0a25074601f81d083b300fc0ec41d5807e07520ebc03f03ad0d9602083648e6f199482f44fb89ba13ea27fc4dd09fd1be6025917e8cdb00fc6dd45258b261d8a283c59722d10d46027876a842b01047a841cd82462cfc59a8b1714f608540e683510a3a1a9459e8379161210dc1b680751f76079c2928fa086a30734283843700ea0d442a88fc48a0f29ec58b8b350d4a0de45848437016e0db403a8fbb1bf6153406b859b09e6358452082371f050ebe3b6856486a301d437c41cd8afa2cd458b863709b6199453d88a102462d0419386f70f461e943ca87370a3a141c0ed8351167a1834290866d165a166c0e68afd148201fc8258525075e3ef21a8cb350a060d42283c7ab0f021d9431b85af09b6141c3cbc36d16111cde3328b3509b629ec5a086370b5e1bdc3d587810eca413210ac2150e6d170e22784d6842b43842e141cd8cca08540e681cb0f2d438653d8b17166a0de4584843709220db403a8fbb2042079c3458fa104c23f82826d0fd16111e5e520905f15751cde53d8b17166a0de458480b706da37ec65d918b017d1bde193849322a11a5e2c68afc886f29ec58b8b3506f22c2405e80b707eb0db46fd40118d2e00421bbc0d507e90d461a883791f750d4628e86610872190459a850303e62c5c31b8a7b0cca098c13086a51682124c8a887a30f521eb43d2878f0ea21d1c39b86c7086e113c59183770f2e068c06c81a1096a37ec0a9846f06a211aa1bbcb23162e0464451889f06ee1bdc3cbc797035227123cbc3791ea51bde0d184b9071e035417446a58c721a8e30e865a86ef377c7e680b9004e0dda292cb350a4a2c5c0fe80c10a06098c1308797209a1a8c09b81191d311a8e451889f00be1a8c35287870eee1b8437886f6a09b03641bc8dfa8def199414d82e5068a417c3ca87a50dee1e8c82890e115da0cac5a0479786f23f3237ccb3d024619940f385510c1a2cd458b8a7b0c5e3b247d3826304c238348c38ff701b210e47b5864502f21e2c78a879905fe1e5c37c904d15d90fd61c083f4a31b02e48c5c0952313025c2bd4fa39f4e171c7d151879d9240e42168379204546167e28fbf0c863eb28c1c60901fe46062bb9180a28304d401c9140a30315d404e90ca897b12f41ff517f81ba45da8bdc5ff0c0619628bbc097017545ae025804f0511458630d853b0cb145662c581c7047945462d786330d09451e271857703aa0962883c3a707be0f5a832c61d08aa19727cfcded04c63e7a27bc61b20ca13da85bce5902ba3bba859c45f2165198e30e91508cc319842fe8662a16741e426b4e5f9aaa397c0b48f3aa0f3115c8a34d1d82ba05a468e4f6f8286050432e4e6f8c3a18226b4cd6902d605b46804d699cde05a46b44dbb80ce007c0ea48cb9a5638ec0b78f3a918b115c26b845f09a921b66f48fe5079a3f7a0eec61d08a61962030c061054216ec2f291570a6245a445580410ec621b430f82ed22aa0acc302865d100a22642c790770cca184c0ee821b1162231419282f4918b184c33290b690fb00f402088ca83bb163c038806f00d601b40ee90770542235c43e916b068921f601e8041063e4544462486d80c222ac02087631b762264035806f00da455c298807120f20a842dd81dd0a3a21b414382170af221fc42a861309b2163c33281c7056a13ac8bd87570f4a1e3c37b879b05f619d40a9906090db184c2c791570a6216ec83b8665063e21fc10d8f6f10fa21b42d5866e9edf086c0e382b522c245ea6ddc06122d220120eec2a10b7608a41949079050d018645580410ec601840ee861f22aa0acc18a8dbb063e45f443f8d8b106536ee33288050b1e21fc10d82f50dee1e943ca88990cca00f402086130cea232e237842283bb22ac03080410ec6232c8be81dd105e219c42d887d0b0e184c10e8dc083bb232c8be88ab00c201043b1861503ba163c6dd8843119225ac10c8dc1864637026ddc8ab00c2232c0ee883322fa36ec01f81c71efd07760208763113207744194f17a20e1e5a0eed17d00c207746ddc87f1b170c8c45841dd8b0e18548be8061007600fc0ee8dbb0b660aa412c82170cde018443f48cb9b1622aa462c8cb118a1f3423a90e29b8316cc337c6650cdd36fe09982e89b7b00f402091769b1701846c54dbb8c2a199402087630ffa202c40d90510b0e42da6c5c855063e199402087630c2a21fc44c883320a2161c37b87a50f2a1f1c33a847711090776020876312d620b4154915f221a1474859897a80c3) (ReplayFast.packedGroup 6 0x41ac787818d1a39464e1cb83a12325468e03e807b00ee421c1d2901aa3430bb4330519f9ec23d4c2168e98a3232cd45918b17023601f403d807711422c2424c836d0c7207741d19087232513de2a084f6a1bb0e4c2cc90dca31b024c05c41cd8d321e2a08dc11b0399447e07c8a7b8282047a151cafd16462c241fe83df2061046e08d82e3166a120453d82a3167a18bc24b8b4122061ea43d387450d32465459690b1167e43f63068afd0b1a463433a42a394f6120408d8b3509b62c5c31b8497168216ac88187ab0f4e1cac887869916120de41b6877721be07cc1518b3f0c32229623d911e8547229444f88a311420bb417882ef21fa2aec09180c11ea61cdc75c812b1482060415183d91f760e3c14d50fd835e0bba872c2130a9929ee240811b166a2c8c53d8b410b5618cc88187a70d3243f48728b3f0c3211f488fc6790b3a447a87ecb3522061e9c34c86330b562cf487e9190a32b183c2908646a1cb0bb455d861521c929ee5918b35162e29ec59e843d16120de48ca836d00e6116c80d4a7b962e046c59a8b0906f20db45848639114a228483a82f105de29ec09180b71d7237ec06c90eb1ea605e4782519d8c2a19c288fd11f1481089e145828d044e07928cdc6e30d4d46660a38114a32f0ad417b517f858200940ad50eb812602fa859c0f702290a6635386e30531046e08d81cd839a43aa3c8c791207d1bde759842d1fd9046e08d807300f22cd458486f7167a154458b837906da3f348118643203605340a18f531d7206040bc917e8def2cd48cb811b08b201e4330854d0c36197431c8b410b56181428e8b170c6e120403984db114a22845848777216a1ea437b868514f60c7c1928aed04520c2c0d684012165465e08d8073232b2c5c5918b3516120de4202836d2327404c1ef8afca3231e3c59f50dd8c4241aa21bc661086e197208dc11b21ba453c5a08b17092643aa8c7d03b15fa463623b89c48d2f11bc34b8674a1bb437459a84db0902125c0918b1716822c241bc85ab22060db43d58eb91f9a1cac88787770a3a445c59e86432036130c7a98afd03020e9c1ed518ba1621dd28c3c47b0cf11dd659e8b35165a152430785210ee942560499094a2ff37ec7829177812602ea8b4c0f902b545562e091518c721a3288bc44f0cc11da631b87ab0f52443c88b8769086a147421c8660a1bb437459190c921d72c2459a8b1706f243aa8a7c32d228f170434950a78c421664853513b967a2cd459685490a4240e2821c1a92085447e18889c520d22bb286ed0dd093144063d3869921fb1834872cafd21c711c4870c58d0ce943765848b23166a2c5c1bc836d21ba2cf422d843d2035437683b811a8a970f7c2a543f5843a0fd286cc491162d43262458b08a163166485243f58cea442c17c411b823629ec59a8b09016e42bc58b837907e942be06e80bca0cf039c0d850518d3612c2825c69b22362712816c47908c934762be867515fa1e743959106997336e40c18d9a980307ec17442a784221532151c2a7054601fa3d2c49516111e6607c811e85371a9c371829a8f2f163423890e2886f186c2a641cd839a2c5a08dc11b166a29ec452879706f22c2421b80b701b637ea3cbc797162d1e4e21e86448eeb18dc2828645085a3b2234fc47513890eb606d80bc839b1244584411b914a073408d869f167a2cd453d85af0eea15f42cc859d0a922cb457e8a410a42086458b8b3509b60de4584836d0eee0e9c65c83ac8f233f5c32190368eeb229485481cc8d3f186431c865b0a3a2c5c59a8a7b0b5e136c853857d0b3216742a68afd148201d410c8379161202f41b680b70eee0e9c60083ada0921d8208dc8a5039a2cd458b8a7b1682199c24983270eea1eac08d90a9167a454c59a85af09b615f42cc859d0a922cb457e8a410c1e148410c84e90ede0ec41d6847d2059046e53d8b41064e2c5c59a88a5039a18dc26d8619214e15f42ce8afd1482412c1d38b08823304dc17440118232046c008869e8f1f0c4418c89c515da41a452042cb8c2e0b2a1bbc04906ed1e362da90b08f0f199486e45578cca155a3c1c04b23191e0626e91468eff0fe489d44f789ba13da3bbc63721f9152e2d6854a8def199c37b47758cce45423b9c16b1a391dc633490508ed3136c8a742238b2e088a3afc66920cd0486026812085f319a417c44e989b213a2082c0350209141626d8504839300dc0e4435980720d621adc03906b5029e01980a6814700cc05140a580660292054c03301510476022811c821300d408441df808e077a085c03502150d7601c835c820f00d4083437180920dc21b7c04906dd1a0633386808dab1e6436a471b8f321c6a3aac7990ea917ee3d285fa8ea31e943af46af8eee1aba399c7770ed11c4e3bb87328e231ddc389470b8f0e1c2a35ac7870d691c163c387108dd71c1437546dd8e0a1b72362c7050d890d2e3a8834a8e731d4439c47218ea21c82363c7510d8d1b0e3a886c28edf1e043b847578f021dfa3a2c78f0f191b9e3c786e68e1b1e3c3ab47038e061c323a1c7030e851cd638187348e2f1c0c38b46e38e8a1b8a368c7450da11c263c9870880231e4400845fb8f0617ea2b2c7750ac91c1e3b985648d531dbc2b2434b8e0e0d2a02fc6a900bd1a9e353805e8d431a8402f469f8d3e017a17ac66905e90bde33482f685f7))) (q (q (ReplayFast.packedGroup 6 0x430c2e442d18a720b4428d523fa13e03ec91ec6510c96182291dc1410caa193c91cc11f246f03ec304523580524372919c0ef021146f62a691bd0aa51ae637986b8a463050410282f2a45f032c019804501de1a84359922c8ba3175c2e8857aa45b05a408340a78d561c24053835d046613940ec522b81e205740835229873e13c2913c5930a9d489631384fe8d7f1c5c35f522386920d6234ac5bd0d2948862579036a43f0d6438186b0a43b154490dc07908b54866039845aa42f0e641bc5215829a116a909c5c7207d484607c909ea18f1604863520f870a4532906c45b0c3a18ec304520b881e1822278c4f106c948260cd8e8ca40f03f4304520581de041a0dcc1b903a90b5e16b8114a40708040f052018cae0bca357c6af020d47fe04680aca3fb022c06b80ba8cff4114839867ea3f717cc2fc91f9a17e47de82c82f4a3eb038c05651f384120752863d0c70ce943e602090f8a3e317d417a51ef818e031479451ed81a603246d751eb871a330a8f4ccb11906140c6664f5187263d42831c68320c612da8f3c58f0ce5479685c8672a3c7037c05851e1827e048a8efc0d90179477606b80b0a3b706346d851d983f243da8ebc32f0452436c302830aa3ab183433846af8d5e1ada8e9c22906154746316868096af1634339426b843209aa5a7cb5707be2d3a8e7c1c106aa13fa8e4c62d239147360e3861709d5472e19385b30d0546463178784959f087c1454ac98c724642377cac907be2b3a370c6e10dde0baa8e4c67521721a028e3c62720d50c4e30d8312a38b18548df4b8d8b1a2e328e1c6390d214706045802ea37f163c33a51bd8c76146a8ddc63b236946e630a8674a36f18e48dac61f05da19728d9c13d023d073e0e784f8a3630a3c135c0b70b6a09aa8d7c17902fa3ab22fdc5fb0f29441e05b85b5220d46b630690e2a357050c09151a9840a079a8d3c07500f206c28d1c14b036201d4179519380ee0d928c7c39306c9462e20f841d222b18941b2510180e6101a87ec15505ed095612a857aa1bb04fc08f50c9839e416e2cd84fea0a3108c0a6839d08b54136192905aa0830adc3044b3f9e2e12d217ec5870c2619d2151c095017d004600882fd114a2d043d28b3f05460bf482090dc967f004417e88a516821e9415182fd209a2cfc23d91150cf1413617e82a3208311e48c743138c760c4a584c79f02e71b0c0b942a39646432417e82a295fb41042b590a8914b18f42de868c8f671474289478f85da196a3a3c43d09691c1638287308aab1d243a38699208a19d42aa867c8d2f147432c45198a3a0d9c28943138a5e146217ecb0905fa2d0418990dd0c162c5c3d187a70d3218943d9431396120bf45a085b109020c4c59e862d0d2e1e3c4528b3e8f1f0c4c59e8b0905fa2d042d8862d090219f43d386990f1d1ece3d98b2c8f1f43f459e45198a2614642b385bf209a41440f0469796120bf45a085b109020c4c59e8b230d2e1e3c59f4aed88fa106a3c7c62d0f1d1a5e2d8862d220219f2189cb0905fa2d042d886670022137c31d918b162e1e8c3d590450d2e2cfc23d90b115fa19e459683a70b12167426c876f1482086c1898aec8d2f2c2417e8b4123162c5c3d187a70d321eac8a98011232614742978b2d0b0e184c274869706aa113c20d5193a316004431d9191889e19628c5c2fd09312aee85c90aa86270c4c55d81c705960acc737513b8b7e144a86fc1b903a141460da84f885fb0bf482890dd8c462cfa828cb17092e2c8c24082fd0c3a2cf421e860b20a22c2217ec49716462c5c0088b0905fa2cf421e90dd167e2bf41fe83df20523474854847d08b616640a488a308460d361a68372a1bb2c5c24b8b23167a10f4240860d20a32bf4825c47121c60f7c44fd0510f3d0bf624b8b230022446431e8b090902137c44f8b2d05fa2cfc3098afd21c60f7c825879ea1b342ac88582f685fb0c7c57e90a91cde16741598a4105fa2bb410d82f50dfa1c7c87d89c4913f18f4297889f0cb234762de863d072e0e9428948a38b7a18f428d8513040e154a44fc5bd0c7a14bc32d85130a2a08141b9802d20ee07823bac1791d651a7e39683da884f0d9420d43e3865a44621b1cf5d1ea60f346dc434b840e0782168c1bd03c1046e07b82d10229004658490d916120d2c008811b166a2c5c1b69021072e0e5423c84ce86972c8c8648011023601ec03b89c5036206a47b440b586b21c0c02f4011816a046c03d8123162e004459f8481166a2c242d6834b092e2d0488187ab0f52443c3a2918a86972cd458485ad016a2c5c31b8011167e120424b8619114a2d020d9c5990c4219e205acb23162e004459f811b166a2c2424c836d016a2cf421e91931142468c80d90dd227502d65848b230c3218e457e83fd07be404c1cb83990cb1004608d807b0d3e2c5c09180111612120459a85ad089a125c23c8b4122061eac3d4910f0e8a1dd43128363083500462408b35162e1a7c24b8b4122061eac887872b0f5a16ac08d84570c6e01ec091866506fa136c44f88a316120db43bb90df03e611e430e841b15fa0d541cd83930b1a0e9c80d90131d721dbc1ed83e3084e06cc05a834b00211a7e8c88b3d16462c5c21e811b00f6048c59a8b0906da1a7c68e51a58ea21e2268ec8a123462cd42d68b3d0c1a12048c98ec1227640d41b1862508be) (ReplayFast.packedGroup 6 0x33c1dc80a4a5e3084c03f52ef817a0cb424c46bd8de61af2976c53b0b261782975c39706e54ba61db8358a10f083484352e78742133422d520f8092483a972c015003a01fa35cc6b902154b8e1de80a4a5c3045430e80f6a5bf18ec1ba52dd80920d2405a52db8426153a915c13124554b6616d876a811f023c048857a800b00d40d586c90d961acc8a68005020d1d06225874105d54b5e27a8364a503080494052bb806a4aea96ac035026a0e3495d52d38076037c03f52d186fe0d241b783590e1f1c24387426f84de09ec2bd410581e20b1c08252cf80e601ec1ff424580f201ec2878550847708ec2ad8244a59b12fc0d852cb808e1b4635386f305c9077e36881dea5930de41bd8077004e02e2963c61d08410d361c9834c8df703a437d52c384e6078c01280b8987710b461d4cd5999a129466a4dad8126432a655cc47095e3112388d2c10e212e6e0628c0495b7171c62d4ad98a3e2e6a56bc4dd09be2b5c56d852315b132a66548cab070e330a63bd2c31b5a31da962c1390262307a95dd0f70d6e041a06bc0d7257547ce26e84e323e52b8606a80c718092b7e5708adea58707e40f98c6699530e3c1c58ca89417032c0698be893c34ac450549df93c214844ef52c18036018c05652bf85ba30e295eccc3095e333295dc08b01714a761cb929ca573332c62e8c610946316a665cccb197a12946604ccb895e129c66552b7983e12bc60e52b598b6057462252b38bba4392608cc1b085a30428a0c15d01e24502952ca2119b12a162bf8a849443137426f8a21254a148c2938a1095c3147c57052898eca0194399413d827a4a2261cc4dd09c630e2958c4dd09be281c2908a04a55f327c3218cc897874abc5de852717854abe2908523177d1b9683986e4a55b008c05652ab8092011461852a9815a008c08a52a799b2333c3218ca2a54b137426f8a190a42284a65fccbf095e12b46644cbf997e12ac65e52a389ba138c10681d4a543083412c529f80d601d407180e90f014a7626f84e106e91f0e3e087c300fd4a6e3dd87bd00fd4a666678cc7095e3192948c39b06c91cce01e87329443137426f8a151442147c50d470380be1c0c1ae52858f4e415c17b528389ba137c03480670a9930869418bed02d23082941c16b02da2f5a91dd23b18be2fb40b4815f184249ec624523ba4762f740b0816b17b649ec5eb523b82da059c0b78c3f24f63052434ccd102c221a291bc1e5050d466e8cd8296a26b038c1ff509d8c0617fc1d19134a11712545cf4c398416075243accb5199610b461c4377879a0dda434cc4d19a205ac0b68c2517e21cce07a8711811a432a382c4dd09be01ec03c854c8a570e8c2ee80e90809073e31381ce80a701140298d9a8a23427422245018e0a0fca02bc5670ada0a2a02ac7110e7d014e6068049008e37ec6e7908b0a1e144443480530cb248ec32d4053981a011c6e780491bf6422c2888869246e014c84f8e0480a721d42728053008e373c9188ddf181a01246fd908b0a2221a491b850f1c1a140402b80550c8614ac399873f250a047a43ac053008e373c9188ddf181a01246fd908b0a2221a491b850f1c1a42646e392911c0a190c43a9283252f0b1c94ac1151b094a4e0de82c0a523011c6e78c0d009237ec845851110d24a3691b909e90d301246fd80471b9e422c2878e0d0a22014c60686010c3a189491890991bbe371c9468e052416104c6fa88691b094a2e2cd906aa117011c6e780491bf64a2c0f280292116047a946c6250c3a4a343218df510ea10641638d84a51701246fd807d00f20dd4015811ea51303cc08a4053808e373c0248dfb00a64a240a081432116377c702850f0c863832029c2c3000a014c9448113250a361439d86b302114a269448629008e373c0248dfb181a4a2a942c05300ae04fc0a18db91c0a4a14225528f81e6047a944c07d00f618a4944528d8c86139c4b24869858e139c434528b823e00ac91b851106e94a260238dcf25120794014811ea513011c6e780491bf630342889238a11701ec03c908aa50f08140f251b381e646ca942c0491bf6126c2578e01072a0dcc015811f00e60ffa941c13d028236141638ddea50306d40e84a678c2a184c533527f8a360d2c289527d89fe08348354a8387d60f94541527b82921d9292cc63924b149e606c918ca4ef0cac3a752758bce0d0c330527385de01fc2a38660a08318a482052718b6e14c42ef526f8b72496222cd26f0cc2115c22c85e9a242179e2f485670bcd49be1fd84c107f20bbc330477789b61dda936c595215149ae2c790aaa4d3073432252678282048a932c79d0eae1722931c073023d498619591c2a19f11b41d590cea27b453489e525f8ad6119292ecabb0cf9496e2938644a4b30cac3475105a20a19d28d2c645234a141292bc7450ef949560a9846aa4a71c843ad5251892e1a32927c39f06c949161b687a3091e1eac39583d2a483164c29d84f905ba1982545c21b05e92a2634c86729323086c4c84a858b4a18b42939241217d29861d483648ed349142c08673215611dc2f7860d0c2a29845438a8b089e0bb454191bb150a2a243d1836d091e1da2926c4f50841468622791a08eab1d543bd5245a48a1604925c4710ce5492623a8672a48f185485550c3a18619f2922d24308ea269a921c5810ce5073e2cd81cea483)) (q (ReplayFast.packedGroup 6 0xdc96553cd95422ab41b68a969ec7453c24b93cc9ad335a47b18e4302de34d292fc49708f6497c33c84650bfa15c4928525f892e497a9e6c5b920ea0cb41509157279a18f49f083a32649503e2b88464a81b0e841ff4991843a2642289c63d0a25502603d9408a817125c8a745998b324e7a52dc0a114b5495e2bf852724b6495ca03540980e61002a03c5a707ca1722a02c21d05e92f4e2c18bd2a6fb169c1f2937ca517189494554038b4a172252ac58314a94dc62d89370a803107c211844d06c94ffe1b28422a39f473c829525b8c1e496a5c0c3e507d62e02562c3eb15894ff61aa8422a7f7148c3bb53f98b62123c34253f7843e0a220b9c1730dfd093e03a807305e5091e123824f0af5145e2db8516a7eb0a84198426b852209aa9f9c21905224dda9f8c21d27d54fbe0aa90d881f703ec09253ed8b2e17829f5c2f5221619d29f4c5810ce94f9e03982b0a7cb052c0d853e38052056a28cc3a70b9214641e950b9a1c242e43d153e1850a081c11353df87460ffa9eec66904364dc61d39370a7b7081c0f353d98c5a43ca9ebc58b0e0d4f5626f854919b145962bf8291239a45948ac52f7811a4bda9e9c2b505994f460e391cd0dd31ba416646e5856a086c0e382fb0dca0b329e7c32515154d4e1ee9352a79b0a8487853cb856a18b48fcc3230b6608748fc53c9a65a056a942c155064a4a1485f53c785f64f168398752a78716d41d3869ca7830a8414253bf8b2641aa9dec59704b14d3e9a6934f08c94eee2d884950cf94dfe26d937ea77314848e64dc18436163c6e04bbd8a4e2ef22fdc2b50bf6491a9dbc57f0edd4b0e10192c2a76b0c849224b8f81b202ea568cb8f175a0f845e24acd958e2b441f08acca76702bc9ad809108d54ec62ca867885a70b4c30453af846215ea845c493211515862d28581157515762b0855c8ce319c43b853478b764d1a0abc15902ae432a9c1d32d27054eb631084fea7573d8470281811d814ea67b38e7102d235aa9d3c1551db14e96181857a9e77379c75781811e75144e2de8512a7471d5c3a653a18c42166427f539f808200fc27f539d81b21e0a8c8c4db23211bae37587a0a737023c05753998aea1822869c2b921a54e5e9938608a72b186c93e53938c76144a9c8c6010c0a197a9c7c04f00a2146a9c6c57904b14e2e421859b09f54e262d385caa70f01cc9564759805600b43ac538587c20efa9c1d20702b54e0626d85ad0edd4dfe2d6869ca6f7169c9bd537d8afe149c2e4537b87c217223aac7550b911aa638686a88a2b16f431e8514a6f3009c015815aa6ef02842c88240a6eb0e9c1e353739c9a3b8c0b18d42a6e316443b7536f9b6a3a540cd8f62a3a73844721819b1ae943a669a8cdd033634225e9c5a721d12f2e5e98bcb0a422f3a5e8c52717a10cbe19791d2a6db023c056536b81c202c29b4c5a90b95397e02f873507e5232e72f88cb02d605b467b5367840a078a9b2c57108d94d8e0719314a6c345dc142535f8b7e18fa9aec30108d541b683690cf061549f627f927d03a14d6e04680aea6b31a743bc53578b2e17929aac51d0b954d4e14785e6a6a3161c30984eaa1a70aec869846ca69f0eac017534d875211929a5c02f00a24ce29a4c6390d1d45be8b78e9aa68f087c2cb857aa68b0e641b941a18b66125405b81a10d094d0e2b385fd0d1d4b7636e87a095772aec85f513987f244e2922d24722161dc287ec2b521f92a2e15a8a8a800b04c4002474182761d02906c4df2419471e03b91c6a4830dfc96e42d18c0a0b42821c4732085405e31690168c3f187c920522f825648ba90ec5b1248947ee1d2921c8abb15748fd47818ad21e0299cc5bd26854cd61c89334a65f04cc9975133809a44ca082c1330209142e103850aa6330ea498c471180761c42961c0db258548b6098922ca32b18bc8ca51078916441a973c20d26714b5e0a692e6a403084c900529f873e4b5a8f7c569253d1dde2d68776a3db03248f750c981aa47b2029c04300a51a5631e86948c4f189c864508d836a42323b6c03f0ed94d0e31e927ea64f0aec99346718e021e8433851258c7243ba107c20f22494d0607180b0a67f189427e533d872a0de28e3c5fd25be0a3420d44198832182202ac055088946260e891c703a513e630d84f8850308ac1409188a67703748bb533989ea075299bc5970bc54cd609d86430895001e01c870b229a001c1ac533381c24c52998c0db23194cbe163810a9147228c2a446fb84221bea996c09b013215ea995c625261d4ca60738406a64f0ae40175203836a480a992c0dd07fd4c8e2368157005d44ce09f9132877f0e9c1df5321872a0dd298fc41d083618a43b252198b2a4292146c07724310a16146857305091b1e2e0832d04520d0414541a18d8e068298ec13f0f314c6e06c91768f5b1e6423546c78d8e1eb288ec2a122394c66013802b02b611aa98bc0df262b023483e5313816e3802988c581248d405e306925c9c07380c81283cd202d48160949204889343dc39f8448a61f164c27c41d78466075a986c3bb02de4c2e04180c301494c2601c838721ed4c1e024913ca60b17141fe530381ba02ea980c08525e54bfe16382ea8d7f047435f8370a5fb0534969450b8a16078c2dd8550a403053c90052fb872a0dca97cc1d12516075297bc0df01594bd606f907ca5e7) (ReplayFast.packedGroup 6 0x337c3ce915309d20e2496581c70535527e26e949f16651e2e26f8b3b0c5e1374599860f0a4210e463c86450f161a6466f8b47293f0c6418b8a47038e2afaa3dc4df16761374599947b168951e619a8ca4a567180c26e84df0bfe51e432d51ef89be138c10181e4a3d730ac0c68bfa956300f427184e1012603d40174aab89be138c535c20703c915162a28cd9118a29ac199833d0a8a44ac5558aaf990e47bc6524aab89ba137c5578ab10a3e2aaa535c56f0aee0cf45354ca7994e32ba637cc6f18b145068a08391071e32f28a0d1eb1999425e26e84e12521329e6618503190131be629850318c51e063c08cd8918b137c2719286889310b42244851994e139c6374781990e140c65d470599b232b42738c788a8b0cf426f8213293e195c26e854521ca0e8c428833f05da01c494194830e0a43e44628781212e4ab48cc509789aa135c24d864108be333c6568c65184e450462748c5a93e137426f854521ca0e8c428833f06660bb42bb8607212e0c74462830aa12f2144518c569214915162a28a312329151645a949f09ba13842a288510ade0d942b485e507f6084c84b866294d70ccc1434851866615bc428857709be138c10981e5067a0a1a518c4dd09be0e8c9594851a93e195c26f84dd06660bb417892a3165228c41d190e514d62144a508ca490a31374555884f10a231e2a50c4dd09be0e8c87285dd23df09846494a6b89be138c10981e5190d28c6a4f8657067e4a62428ca6b10a2071c93991ef1461527e26f84dd0a92084ca379194a93b1b7412153c5a39a4f14545549b874a52528bad175293305a40af8c12a92f084ca375495842242fa636cc7117be0ee463641cd839a19d28cac56f0ad20cf42f2512b8ade15a489541cd839a4652a49cbdd18aa08dc6284bf998522fe40c08c3ea2eb45d460a5491874a42faa47c07700ea42faa46cc8918d608dc5f14c6983ee07ec634548b8ade15a42f04c7b8c0617fc32e4c6798ce139c63d5489887210828dec5770ad2096414f82a506a1072610681c9074a46f2a43cc79192608dc5f9548598f2328c1638c26a907137426f948180ee01d42a6547f8b8e324aa3ec4dd09c6093410481d295b7318c56d8c54a8f714849ea54798cba0e941534dad81f236b2a3bc60309ba137c2ff8549040e51d632e9473874a1532a38c3a10809459610c9164a8df0e8c85f546d8ada15cc2f0546ba8d63b640b38d38a8d705840b68d22a8cf519c723816d1a09519e0b59466a24f0e8489354699e3e34e411b8f2ca8cf05bc69c54659ece40d4257902ea8c73ef47c382371ac9518601e803b007e392469f81691e3d517e25684ab205151762a587290eed4d3e2c6860d0a464994870502b8a8a151c03f501d82b600949a74e07a056381c1e6901ca8b73804a2cc3d12025515e8189021079a382a90ec3a724394e3e6b28f0b02c639aa561c5b11585421e2de863d271d2eee0c08f4d079a3d5a5d9c53127251b3e8ce86eb05991a0e2c78682839300fc843410982660bac37686b30d9e042400681c88f4b1e945dd84911765515614e8258a8a740b42b8869283430c9c0d05451885210b4763544f815a02c42cb808ea89b0c9c53e544b864e3fd20b9c0a102e61d7aa24c5b30cdd511e192815520a950b60bd8de8a76f47841a25123865a448a9ccc2b50c2a4faa9cbc63509261a128fbc5f121554356314857507564e5a2fcd39908d917de26c93b68be713642c390d519bd155e2fb85ed0be617e42ab43c9843a50b21e0c3c90ab20f0285fc4df09ba153a337c66f217e17c48fb50bfa17e17ac33753d789b219a410d93d6a88b084c1795443841a074aa20c2bd045a0c2aa1fc08f01553cbe6a5815f1e5d2c2658491c4a87b11dc2c691b8a877023401754398c5200fc01e82e0a86f49fc2a754359bbe3aa40c08f3487eb055423b83f4a867125c348542b914a50aa8d2c63106da16b48d247938c621e4a3a3c1a90e8d469629091a4a86311dc17e542fa06213347b451cb891a472aa16c32105f147c623684bf08d51a0e10c90488d031a0c340855f23e143663d591ca8beb055455d85f521b150ae2a4903ea853169434154278a3e1ddaa12c0e90801508e2ec857aa83f16e492852ed8bfa461e2e0868ea2d304b43684bcd8a46147c5e64b77889e2dd630e865c89ef186c27b4b6985522d8629d85e689ef16e431c84f696ab18648c34b4d812645a2524c5a5092618d433e49d3872e0dd23a4cb4d16c22da45aa848b16c22da41ef8b7516ee16344e9911b14921d228b0c0f52227024c0ad4b75a4da2dd423e8b6116d2274c0d48b4d08e60fac7b3902f16f3439c9944b71853207ec0fe864689ef164c29d92ed22c213dc2ef91130cb52d865b8941f16ee125c5b08b7916aa1e8c3d3869913a62d342c684770ce52dc623c942316e14bc61d192f0a8472d542488b6096e32d34a0f8b7116ed508670581811d8d507e852847f036615ac3118317263211aca00876500f61144213541d890a18d48794b7193a611dc81d4ac38c5a19f2524c4710e361a641df90fb233a0bf41aa8a4916e2189c561541b84a24cca940c24d2501506630c8678a82f05143b25415857e0c2aa08d4112629504e011941180e604529fcc79b2155452e9a8914b05f94ee62c593b8a7ab13749ea53e18c6a4fe28e6c58b23992b2630e8ac8a597)))) (q (q (q (ReplayFast.packedGroup 6 0xfcc89784449eb72e6c5f88beb17da2f7c09c84ab03f21442668c139025630d263ec17917b531d62168510987701240238c7c98630eec9854c1782722f0e09b8c9c973700dc0198bde95bf034c5cd4ad7806a00dc60b4a31999a30ec65b49f5988e31343218c408bf3137c56b8adf1166149c56e4083810617e4632499985be4a8a2fcccad13ea32b42fc899917862b6c65684bf09ba13841b283931976331c6678cd7079628c25e1c4dd09c230c460691fd0bfe137427094011562334c5f98167189d2b7e26f8adf15ad2e7e5e18b248bf332b484b85f915b7104420490928bf315bc2b48215073e17e24f7c5df2549020e56d8083195a1374270899906ca137c7a8839f13de2e7c5d2cc9714412e7e30181dc93eb13742708c3093df330c1e68cb69333425c656408395b6020c65684dd09c24a446568999228a32b24ccccb5196e15bc26e856909be27c47ad89ee8bf3177c8bd92a4810732b40419097198d13a626e84df0bba0a9a041cadb07ba020c656836709ba138492784df13e213744f7856f0ad2318c637851f13e647bc2f1408395b632b40418575232645144ed91f107ba27b464b83eb13e5020e6568adb01060d9c1ee84e90bf2102422f931d10ea27aa2fcc4df13e213744f7856f0ad213841b2839f1eb63342274c0b3195a1f4c020918113ea424c65680b30fa601048c089f50c0617fc303918309d2266407680c9008610245cf8beb0bf204fc26e84e3259a12fc8d380e503a6323c11b8c72973f04fc4cc84dd09c62e7c96684bf234e03940e99486973f266426e89ef09c627ac2148c2325aa07ac0e181d318e927d620880f313d61054664842d186d13a626e89ef063227d4309858709be27c42bb85690cea1e748a984e909de147c0e0915b13e5020e1c08adb195a2e7c5d28082a127137427085ff06ca0e7420f4ba58ade0f7465684dd0ad2137c27089ef13e22e941b289db073e0eec5f88f5b8a3e177c4f94ba588de15d423587d30e6632b42378575278a1192041c4dd09c230fc04187d30e662e941ce8364982b17142a64ba588de17fc20f4083819213742708bdd06ca020c1dd80a5073a1ac462e873509520fca5cfc46f0aea495256dccad0aea2e7c5d292cb08d6425c62d80c9008613742708409082a31748a28c1506ca3d6c09a8c63006a01dc058823304a6094462a909315b60a6a965cc3f17ba45d40b3841518bd4ae666c947f198d4426301856f221132d626f8f50946310a42518a30992f15bc2b485de974b2e7c5d28cad09ba138487f84bf1863439c1b24ba58c06181c2ff85f8974315bc26e856909be1524a4a85e4973f325c95c857508ca32b426f90971ea22e7c9658cc1079a32d25cfccad0812137c7a8931d10ea425c5188cc719ae128c6674a31995a425c204846f173e28c45d0487590ea2e8e5d18429085630c25d1ccb1086230d25d0c56f09ba15a426f8ba117462e942c386130cea1e748a984e90a3a147c29085df22f62cf295ccc97195a137c630909718b63d441e78c592772102462e92b9085213545cf519389ba1384046919301590d4602680f906a151ee60a8c5f02de2f72a3cc0e728ef05340d84c97992e32b463293c589ba13849e28364a89b037c0d853c58bfe01dc03d839d259a107a8a2c4dd09c2493a64bccad0c06137427085ff0822105484b93c5192e317462f8c5b228a1ccc5ee836507760e7c1c98c6318b24b641e68c570cbe190c5c1514598b6317402680511856451462c4c9789ba138464b8364a8770c340ad4c97882201f41be839f21ce126c24b81e9016605143b28ccf09be138c0f28603236a0b0c2b792d905be0d0419b92a718ee089c3a0944d192d4f1620a93b98aea1192990c14503614b2e1e783d1195d470602591c0a3d70e8422d5167828a419a5e1c4dd09be2f0a5a0c5691681277e26e84df13bd3296256816d13b92d161768764968317fc33c4ab180962ac259dc4df09c24c8258ec0d903610d4627184e1007650ea101c20304e60d42587c4dd09c6510c18a92a28157022c0554aab8c0617fca3b865a9167148428f8b3c8f1747ac0bc817b17ed151628e865a850f172c86290ac83d3137459982870632291c2c588b303d20a3c18b8311293e2afc57991cd0436459a143c287157e0c34579878b161e0c845404287961e2a040f48b4715560aa45238219051e137c59d84dd1666151430185ff038e456436b870d26a24ee428e8286961f07a41508aab83d21514959947a9167137c59d84dd1666151430185ff0a3a1484143c65b168907a63c5831f09be138c14381e9155e2a02143c5450f160c7c301856f0aee15a42ff82871556196c2f0947a8f17137459985450c0617fc3c5865b0a3a22cc18c83170622291c55f93c515e522cea3c878b168e22cc58186030bfe151432d85470cba22c445a856f0ad217943bf8b290a3a137c59d8b1d28ba2c3a459c4dd28f21e2c30185ff0a8a196c32e83a50c82137c45788b3168215340f58ca52596522c5bb8b28a917324c6518c65198e034409b83ef05d14b2e26f8b3b0b46137459985870a3a0f749328cde994b0cdc652478b89be2cec26e8b33168a14849ea8ca5066e2d14a3c856f0ad21714a4585e5155651bc0f5820d0f161374599860f09be2cec29088af116615146498ca318f2321c6328ccf01a204dca4f8b470b0e) (ReplayFast.packedGroup 6 0x33c663405597e60334061808b000a0d542ff80a301560e4c02a836f18550e4e00284df18ba301c64784c50996042c1018875199247a41de8b8880ab126c06680c30116016402e800507262fec62a8c590216080c1a4842d18de01541b84393800a0d542ff836f8996106a055cbf30186033c0458c5b186630141a884bf015633021a8c00506aa17fc20d40ab818206448bb8c448147137c270837a8117032c062808b14162f540518bd9267631f2051c0cb0116028c505810b17e203145ea820317c22cec5f3850306a2012c6d680aa86a3001426e84df007e256c2738bde8157032c04580a3018a2f545058bdb02fa2f9413b90ae8117028c04580ab15bd022e062808b1819075e002835510a2140c633408b811647d2085c3a309d103c61a4836e814703446494083895a331a002ccad15b6001202fcc05030230ca007c38121ed00261c290f6800b32b426e84e1249e0024002800f05b230e2007c8c518ed00266568741082a002460f8083258a00140eb8965195a425c65e80d3228203c4623800f23262faa007c009010632b484b9141258a307c65e80d3000a075c4b280350d421acc917922d014630d2004ccad212e020c1a88083001212bc0028cad0e82425c8a081d712ca04e426e84e1072600d4350805f0d661c5c3a1836500ee1fbc07884471956190400791ff17d1003e6578169245a48bc085800f18660b0c1b89231194d0e4e0418009195a1d0484b8415256d00260028cad0e82425c8a081d712ca0024041813905c613742708365082a0e4c4fa89750a221e649338c108f33259409c82e312ea44c4288807b01e2313c56b816917ce10b43cc8bd895af19045d249f58e8232b484b9141000a075c27084dd082a0e4c1b2807b00ee25940418139232647f4056802313ea00d40788511188610b408f8c2893eb304c0bd8bf492eb00d401b803313ea2f5a4b2c8c518751fbe0418139195a425c6578049085a30cc0a08799188a03c420a8c1c81e305740784393995a425c041835181822b7c505808b0159075e65a8cac801332b426f8f51010604e46568741212e4af40048bf11986034c8a08cb7009200cc35086b3000a10542888c25146248b4051c14101da047a004ccb70092020c6568741212e330c06992bd0272450420a8c25006a075a002ccad0e82425c8a0808309ba138460b8009000a028c6668cc317e24af40698415184a0d9401a8393196e01240ebc5110d4228c4359835124563132051ccad0e8200240028083182e425c8a084dd09c210540518c9d19362f8c60c84af01a600d41b283931932012428886a1085a1acc617922b06a23102051ccad0e82425c20a87ef001200140418c172282075c3a08cad082a425c0418965197a307c5f580d32326028c3508cab0d6648aa4b2c741195a105484b80830346259425792b717d2464c8fe92b519562b7c078c0f1257525963a08cad082a425c04180a301a62b7c8fe8be88fdf180c2ff865f0ade13742b484df006a2b5c60f947d0c86178c5fb41d7995a002400286030bfe197c84b856f09ba15a426f804303ae190c4b289750bbe22ca0ebcbeb23fa301a051c083195a1a8402f86b30e864cd460f8beb2456464c6234009801207f40ff81f9191251f4635400983d6137c2718ca103e2079464240058146020c0658cad0e82425c8a0800903ae10540028c2483af020c6568169082a3092004c741010632b400481d702d2105460c41d7995a425c00480a30106032c0198c17228232d49838c988013028c0418c17195a1d0484b91410012075c20a8c1e83af020c0658033195a13742708643231e10548988049183500260518083019600cc30185ff0cbe305c6569097228205a465a80090c861fbc89e4009801232c2051c083182e32b484b914109be4af461892b7186e32740048f51196100260ff808302d2032c01984dd09c6012490786a10d5a1acc916810b265e00241618c7303ae028a61bc083195a1d0484b92bd18624adc6658c17228212bc64d81ff08be020c0b48cad212e032c26f8cab186e3d446574c3781e2012495d4c31995a10543a04bf792e622cc4b04741995a425c3a04b9b87061442558c21321f11d068bd8083034631c43a08cc917d60eec26b8ca48e83020c63880d3195a1374270917b06ca0e4c1cf837d00f6424c65f81390e82111439f873d0d962ac45cd8bf702da05845f38bdb00921d9416f8f5a97ef2fb4659803302be012462490f725b207fc64f4b9b81a606aa558c08301a632b426e84e106ca0e7c034804110d206aa3a0c08318e232b426e84e122f60d941c9839f06fa01f403d90930e8246cc51847418c0617fc3a081ff03f227d4558865f193e05b41dd89df13c92ac626f84e3257e079463b49f597be4afc5f14741956232fc26e84e313ea00cc5cd92bf03aa2f8c16186430e812ac694792aa93eb04e40698cbf21ee1a8439f86ab08962ac45fb842d186227d416d813d187930c665f81a309ae4ac25fbccb317ce05b41dd89de95632ac45fb8cb317ce30c45ff4bf7885a1e645ec8c3717ee30c60b68c3098e332b426e84e122f60d941c9839f06fa424c0418cbf197a2fa46618caf027200cc065804918e24a8c2884c7183fe07e464d92bf18e14a8e21691b3186545ee2ff841f22b743fc960873293eb27d40b092aea28b185c9e8512f871a)) (q (ReplayFast.packedGroup 6 0x8ec01885c500da01ac037807106ae101c1d88be10c4a154c32383b505322c921dac47107d640ba1d8c03d008235da1abc03d008235dc11d88e1007a010420e843900622f8447b86250c5a239c92b88d88533149c4a4423b8f52189430e8031007a010423c841d08720d5c3ca823b208a0a621abc60b21590a6649d87a3123108ee3ca90450f361d14018867b00da01ac03780710c5a4f6492d8598806300c445041038b1a13640e38103209e08ec8e2879d0db21f6c3b7423b87620ef4a4e8564820716343a9875d0e1a1a7436e879b04860ed48e2403197aa19bc3cc8885046a17cc41787fd10861cdc0e3879d22a6413c8e68357046a1ff441787370f3a1b6438f87af0b1a00f401d8031007e1eec050847720a62e94678823b0ac611e408181fd078a21041f682988be71e64402866f113208642d988850cce01b4035806f00e2337c2f9879d22a6205c05083b3209e1f0a40bccdf0f3a1b6444282190b1a090c0e388548fb70ecc121466f846a20cc3cc888517aa0c342c685b30fb6206c46482190cdd1f6e18687db0c26370443f479984661f6c3cc88210b66205c442858d157618d444747998c2618543cc4821902e221411a882f0c2a165c2c6803b007e088c154883704b20ad410b87bb08ee4faa40bc32510fe00ec01f8222902b16dc5d947db862a20123dac21d289119be191866e8f332f5443347158c521e3a283c59528310a5601f80410f3108d628382350c3a010456f803f11321c54447933f0a4a147444288a1166e169414a87ab0eae1ea42e483eb1129076e0ed8e9a8b33166449645078a0e08d401e80410c3a108c23782fd05251ece0af815d1a091e2630990e28a0f1e548228adf111e1e8c4444295a83a1ea444a4235846a0a4e5c488aa846b2b7c3ed82350c161e2414985910c5a42ac3ca90452776222211ac7a904690a4e5c48adf0fb618b411a803d0032010403882930b76141c5ea88291036183423c8813083a259421c881506e61e8c8d282950f66207a149c2350f6a2b7c3ed862d046a205c410881b0a4e0a4c40987a31029205e01d803f043e0c3c14e82590ad60054009815b101f11e423547db846a11e401e80410fb6258c31284228fb71f6c5c489868fb71e242c48adf0c2624ec31a89190b62123c92e478991ee08d43c488e70f6b18943d4c47917c11e2611a860f15be18b43d484390f6a1e243ca925b11e6141c90c880f11f6162c33a873708de25d442f47b591ba2b7c82287a311b11ea601e804108f2107211ac8851712229c11a88ab15be46b43ca904517e22222323c03b008235bc80583b920650fa60e3914a85270a545c48293105108d611a88a71712254448386470f4e1a641f4464795be18b49dd43e9a8621f6a14ac60f007a01043d487a70e8a1a6432282fd087211bc20e42938f561ea48a987450c1e00f402091cd0c8a10e421086290c4621e211acbf515be199c035803b007e01040388293164a258c47b862509fe2f542be859b167a101c11a882485272fd456f806b007600c401f804100e218b45ef87b5128e2384274862509fe2f544a88be10b362534203860d08de205c2d290c7237e0a3c14982950f361e54a318745208a0fa4322864727b204ec249851097bf2b7c3168bf500d600ec01f804100e22264274862509fe2f545f0857d0b36101c2378bdf11f6203c479860d237e1694863879b0f2a0a3c3a2904528c6191425193d897bf199c01d803f00822fdc5ef897d046b16941f58d651f0e401466285c9076608d49ac4bdf8c5a00f4020860d235a1e6c3a28bde97ef20a441091ad0b4a0fac9324bf5807e010428e933f11312fc62448ac297d712242d8925c97cb148c4ad4be1807a01042114bdfa91219125ecc06d00d600fc020806f00e21474293933f12d92f5601f80410c4a164c27f4ba5807600fc23b80a11a792e2601e80410c462e2256fcadf11612b5e036803d008201c42fe8ad6971311f42114b378afa161c2c0939f12bd2b7e196907715be126c036803d008201c422d92ed08412b867208d3102c63b4a56fc895007a010483a914f0bfa2b6e4b284bb08412b5e22d8420941706540c68e9693eb36dc0c88d8892eb00f402086290845259601e804110a317f421147ef9d9e476c74647998c36416a3a0c1371cad1c5e46484e911a91c5644c84e911551afe2c3858f1035197e26c869d0da645622ccc96d091e2432274c6210b31111e249849512090e4e209860886df17f40efc479092e503c92841d788f2134202ec05d20020f347fd405d87a20f3c7fc400d8aea0dbc006805d098a132c23240ab803a045202ec36f018251dc00685ff06de00141aa91670841016e0a68055899206c2006c36f001a0304956805506822b845fe80c91919015601d84e309c24702006cbf300aa0e4c00680cd01163154060932100b300141aa85ff084100360eb8bf30186022c006820306862fea006c1d70156042c1c98b3b0116016402e805b000a111c1a18c5d18a631bc62c8349085a0dc435f8715001a077a223c1d701160d0c61541d781560e4c8f78603021617fc32f8b3b28fa4a9c26e84df165e2cdc58c81d7146102ae0558bf287270154060947706df022c632405597e60334061808b000a137c02a80ab099a2cec26384c118562fec62a8c5918be3184085820308620ef46378b888157) (ReplayFast.packedGroup 6 0xc4036806b00de01c42e285a90522172c0ed851d12da258c28a82ca84bb0a4c34c90ab0c1a229a11cc46f12e901761498019007e01042be92250d7d00f6186801880770a5470640198032149411a805d0472097401d803d1071097601f804109fa4d0c27d403d8472005c03782350a4a017488c81e3052a00f211cc52500ba446411c8017008201bc038854d0aa209749a4856727290a567fb82671f4d00ee292805d223200ec00c88ed0a3e239a01ec05d002601ac11a80b91bd6005c03782350a4a017488c81e3002601ac05c8855007a00fc6e68dc51b0609841638dd7067a377212fc61527e10176292832b007621545c48235115620cc1da887e8077006411c88f28033006411c891500760fac483806b00e21004292806f04d2244402e825f12321544291864684bf08e4292826904ba005c0208639272a159c928425d807e01040378071052a166c2a884fa80bb00644888239122a01ac038840100de1534486851f0c8d00ee5c48019123a163442a8615047208d441d806b00e2100429280130172005c037803b1026017418788bd0fa20ad410e847727d60c7c1328261223217ca02ec0191712247442a805d0ef61a6412f405d803208d441d8239122a16a45c4891d0b1a173a01dc235003220ec11c89150b522e2448e858d10aa1854332806b00e2100401d804100de08cc10c8291056235147db8c8b077a0ecc86b401980d601c411c8401046a00ec01f806f00ba21241f080190562518c3fe4019846a08e402e884907c2169c5c4884b0b1a0e9c03580710802149442a8017007e01bc00c848107aa097c3ce872b0eae0f4c2e483670a3a097428981e3108a140c7b643d58082401212fc58d248d097611a803f00821474273938a803308d411c805d10920f8403580710802149400c88a506ea0974a2c903084bb08d4009806b0172380202ec5250472097412f83df129a0f5418f80b7092e01ac0388239080214940098235017200ec00c80410d2a0dd402e83b919d60f2c67343d584ba08e412f8b8912fa163442a9245119e02dc292801300d608d405c832b007601046f083b919c9097e11c806b00e21004009823501724c4a12ec06b00e208e42008013046a02e401f83e104ba097c05b8dc284bf00f47358855058e3f445c4803b067e1fd46b281691eb909762c188550cca185485583e10b0616d41d3806b00e208e42008525002608d405c801700de1e743ca872b0eae173c2e4851d04be0f5460183672786144c12e85f383c6372212fc3e10b0608d400b806f04be098c9e181e118fd149642a8239171200c411a806d00d601bc038884f131a260c49185a90cca18542c085f312aa0f9447f83a721c61e743ab94070b9e19bc1488525131620b446b8295043a17dc4b645f3806208e44c188550be61e6c3a2865e8cdf00c411a884f007e010428e852712d613ec47f859b17a60a44416465f971200c44c6861508f200c401e80411b7a10744c5894308722f6431886448be700c411c89831712263498888548acb18549f44525806208d44278291061e20b21dac581276908e611c8b8900c2165c2b380410a4a2154018823500da01ac00b806f00e2078474d831d24b2213c4c6882d12da23fc1da897a8473159411c4599892e49da2b2c03d0082159493b926f0bfa2b6c56b4565806222c211cc23917aa226211ccb89047213a442a803111ae08745c48031131a161c3fc856506424e622b2cb890062263423b88fe89d308d44194239863a16e42728235002e006403780710b2e0aa48af82390a9d0ed633282190b5e040a1d8c16902ba344a165c2cb17c90d5e11a821d04361ff218dc59516a9017602e8df11be60f2c6f742cb8a4e14844b842998b2a16e42f04269846a005c00c80710b7a08e631e837324fd00c618d8319100a0a64018835705960ec418d82390432162c0e38268876321c4148880085970c6c1ab82cb10020c441d8885e8597201414c803106360d5c11c806b046a01bc158803f214508e6035823500de0ac4274803d007600fc4af881b10ce0a447bb8e531a920b1c7d6833f0fc205a4796422382c63ba20edc03f00824e7c27e857d26a900c618d81db04460a64018803d00760c5c11c82371a0a0c4442a81c7058e1c5c6a683230666356211cc22303b60c5c14c8219007600fc69f8239062209a43e0885b28c20c8c19b8f7e84d30c4427482990b6615943f087cd076a0c8c15a867f04d2186431582ca8acb00ec01f8d3f007a39240b781631f123b7422f8afc876b0a643e693cb0fd9076e0ed831a84d30ad48fc41db853216cc111821906ae13a40188311076a219c38b832315160ad437e91f90dbe18b4319826912c6076c4ad43b58cce0a642d9822304320d5c188803b007e01042c583b50762071c32f8d3f07663e021d8c299043216cc3e0885b07624dda1dac299043216cc42f88b922b20ec6191867f0da50d5e18b831b806222aa111c031063620a42cb822300c2261a111c031007600fc1ab822311a90d5e3168299006247e415a831510f10c6e18c831b0b2a0a642d988010622202c191821d056a1dc48fc86fd0c5a18cc36f882522de207a18dc31b10090a6611a80311712212a11dc3230f6900c611d8031053211bc1ab941d111d0d5e2c091e484770a6423780310b02479411d89270c6a00c424990f28533))) (q (q (ReplayFast.packedGroup 6 0x22a2338c1cb0ab6206c47c4667806e00d49e9458b84360c34468455b806600dc01c855b2162258418b831910e60c44411904f11a2162c3ae821b2939156e18c803508f6497c0d983170a0e50642be83110c2e156c45b885d11ca19c44784617806e00d43ff88191012185c15a86e90599156e01a86c10dae199c2ad887b130219c44b446d7806a22fc49588610ce224d2360c0350fd21f2c3df87df0ce3147c15a86708ccf16ac33384db006e156c10d90530dae1b4c386869d074e242c166886f09db00dc01c851f09d9156e42c88c7119a0b3428f87530ea21ddc45d41cb839625dc18c881d039625dc360894b08f61f9401a8317062221ac3a481b312b205542ad46c18fca1b0423988ea8d8323ac40b86c1103d205e0e58977006600e438f83c107d6205a40fc7e5006600d40bb47238e461b140bbc1a902ed205e936896e89df0fac1e042cd806e00e430b84ee83970b3440e858f102e42ac3ce871f121e072c40988ea902f0b3440e87e50b1e00cc01b881f0e92086c12186d90f3a205a40fc61510d618344b982cd103a1f942c7890f0072001415b89311cde18e44bc87a30f4e1a6440bc67308ee23aa166c817006e00d418a886b0c2a0ad416686e70f36491c2c688ea9037161c309880b0e1a4fe2367c615056a1b3a0efc63903bd205e1878748902700cc01c9374839723ac23b87e480630aa4018853b0396179c3bf87e105e21982405c0370072201630984ee8027004c8934801802640aa3fec01321a91fee009906c8ff3004c80e44f7802613da2f4c0130bd11fd600990d28fdb004c9a547e1802644e23edc01322651f4600993268f9b004c99146fb80261bea3e3c01324e51f0e009886888b3004c22c47c18026433a3ddc01323051ed600991808f5f004c83c477f80261dfa3d4c01322411e6600990d08f2f004c865402f802600ba03fc01300fd1dee0978c748e53184c3cb471783de07ec7ca46e5a7fa001236ec1e72352081c33045bd8b8216f40f146d580260e8488846bf997206640c38e988d0704bc21683cd225d144e07a8512801f01240074269829a09a2081c6650205097e15a825e8cff1994341460f8c1e4692338c58b228901ae1f0806a8cdf04fc0d840f186fe03c232fc14702921982184d32d0611191e2e0935e8be7199c9b8455b8c2e1b922a2c6150ce1149601c92408a33160c9c2401580260e941089136800f0b7c94040038772001c35680a50006002c00a4513828a50ec3b2400f81a6003a281c5031e7e3da40cf8db88a07140c7fa81871c15140e0c581891bd913ee34c9057056a491c2ad82f482af004c0ab90fe89f305541e444e99d8a38240c08f6686b70d6c480835b124a255c1ef84e908e61fea1eac06500c606c21adc3d506b613e4244806500c606c43e781a909320bba1eac35b09f20f54010806906ca0f7c27492c11aca0ef480244e9809613a227cc3d506b60084034836511b6019403181b10fa64b040d484731a663d5c1dc8f4689d337f4028902f079a407a1eac35b07aa01940318051009613a446d81b10f9e11d40d484f91e9a0f346da44e989d2222a27cc06500c6012c0268ebb1bfa06040d88f5689d30f541ad847100ca018c028804b009a0f7c75d8dfd03622eea1eac3d5062e22b21eac35b07aa13a40d9898909f613e44bf44fb803e019c29d80310bce09340e844f9809601341f28ebf1c0206040cc8f5d066e3f9a274c1b3123d0f56445835b091206cc320806500a2012c0348499127e116c21e8e0286b7242424c835a876b11dc87043b38602056a1adc49500a2012ca2b43579d6e0f3475e42fb830e060c6cc42ef80a2012c7ac8db7079a3d3a170c0f924c64632165c62905c10a5600982ee8527004c97840a9819605b40544269a1ce116a12ec57f0b022cc211cc34906fe0d6a11ac3870072034c09b86a0841f01dc03a855083b718c42d3836d0a460736282872907a501c630e841e80df00d40198cee80db169c3ab872b07c21462035c3a70b4e0f4a030c061178e11cc512406188e211dc507405d818e03346744041806e476201fc3eb07c22d4a01ec01300fe083c108865a8063164c29d84f88033004c0269148802f3f8c6aa83b91fb5005601c83b9070e02d2009c03111620064314829300261ea48b84013807e004c00c88a7002a0acca1c83332232226c17182930c26161c0e64015852600fc3098587046a010400a8833043a0c849f5401584720062009c04100320a4c01f86130b0e18a4018823521360acc18a835700260054427401380820064176831506ae426c30282b300261714149803f0c26161c272862900de01c432d854d22320c7c11c93ea8027010400c8031046a005c4278849062a0d5c009401780de08d400b801903c218a401882ed2136181432d803d1d3609a44c1403d807e139403780710a9a006484d82b300820874149803f0c26161c3148013002b362c43e93ea80272e24030856b0032426c1598041052600fc3098587007a0054009917d063e056c83093ea808300f443f403f807a21fc00c8315003200fc020805d244a226202ec80500ba13a410e8293003201ac84d82b300da16a414881db0ef6415c34c86d505f619cc12081670f8d076e00c909b0c0a0bb431485450b9501ae2748235002e01bc0f0825d0ef601ac036c8990b262282035c0190c52) (ReplayFast.packedGroup 6 0x3ea40fa8f7890cb07dc0fd8f7290c7218c43281fd03de3e5a432c8631f1a07cc7d5486383e207fc0fd8f9090c33e640f78fac8d7b07dc97f42e58d7a0b9242fc32714dd217659e83eb07ca2e0a42dce7b1d9e06046d1485990b2064c0be818f1b1121663f7817b02f2364242ac35300c60b4c3e884ff013a52042b9822b05a120ae429882b02f205fc6cc485390a620ac4fa48539b3a39dc0cd8ed4909f35f4714818d1c312136426884f1ad60edc6ad484f87720eec804484da00a35941de902e9097515c1e783cb1bf521267008fe703263c2a423c1f703f63dda422c3870005088e1118d48908718644e3483b90762722420c77d280d20ee4dd89c7137a26fc41cc60d087a120c82589b88f1f1814300878e906f0e6c203483388de107a15bc2b7136d20c67b381651c8d1dfe10d858f23ee0bd238ec71d07f20fec3bf8295055a0d120a5c4d1099e052c07382928dcf168c29186e685a718a416940138096004a417c3ad093209ec13b868e80030edc1c380cf07e61cc4397870b0d560004971476d836e074227ac34925d109d609a8139027638e2123c1b504ea0e7c27a876d14c2091a416c0f5028a1d9418684ec8bf719942fd482b82f6282a414c07927cd09ae50c899d135a09ac4f848279b423b2c0c08e78904b43f482c9396902f18d424990689017389c76781691a2d1c8e012880a8c9f06f40f24619862e0c4430c847d10361c8c0d993190c9e208c33088170835208e22a84530eca4ffa327c76b0c9e107a410cdb31e46098c794481f9f0a0b1c7e7481d80fa101a391d0a90ad211f40d98317062218647378723103a205c0ee8364903b106c211845525c1206e23e90a90ad611aa40cc4af1e15205e853924f062211f498c47e587d61f92409c16302be38ea225c38d0895204679a8fd3095e3f42084c1f7058e04220b9c47302aa06a40b9480d81b2036c1a2480b80460b02404d05928512016027820700fd200e34b94028b5316a42d385a315291ffe91090308fe72a9c1f08a908fd70fac1ef89f28fd328244ee83e113d91f961f08a588fbf0c9459447d980ee01f415847d5807e2d3c5b5403f807e2d2c1f28b488f973ba478585c71e291f1e5738ae515d2517457147c5832e067474244a7894e129481447bf864e297a3dbc039006e00cc69d432396522ba41918a748ebb0c841938af28eb729345298777149d1d4e2458487174d1d46246908a8e4700ac01682c084fb09f437c857a8e430ea41d5802e8bd306bc0d687211002115c26685e88e4306bc0d687c710020fe493a471d87f60fe414a86610bba0d1238cc07503c11bae1d487fc8dd312dc78b86728dcf18c485a87452322141421286448db7078410282070cb51b5e31c9163223251d432d46d380f64402367c20d04260b2a360c2db02791a7601980cd21ed08fe2d383e5047d199e97983b9243d185e26e861b0c1116461148329051515f631d852f0c36196a283c395264913be09d86d0884316542f243c1811e41f21a1c62308410b361d184068487028438f86d9239e0f0211fc4b1274617220e5c29126d105de195917c82eb072c0188175047e0c3c18688a902ee163c40141779126214c3e28033006a46e40bb879e847f072c0ba8033006e08fc18a824311f2203445b858f0599090e019803700720d0c2c686730f3a1c7c36c8813078e158c1218810868700cc01b8035129e1fcc46988270436164412186db02ef1b0c0bb42cd84360d0c339423f839605d418e8033007208fc28382cd0fe613bc1e083df123513be01980350e450b362c68673006600e43ce879b22a61c7c37382cd078213bc2be83dd16d2233443786150ccd141e4a788631186141c3ec457d8fbe15f446342cd8d3a162416688768afb259c43285078c2a50f43758666847f00dc01a88f910ba1b3c45b4175806600dc01a8319062e0c4423e8507283206cc2b5857d0c2e1b0411f821b04861b6c361925502e908fe45b88c3119a231c11f925309df00cc01c84ee8d3b00dc01c8587100919c630e844f0b1718e432e455b9a22359c2168d6089db02340ad43c3873610021a1d2dd048508fe2bf84ec83bf00cc01c83a70b060f841e140318396156c454858b0ce20d0c0188ac9115d00c6018823f03be25a211fc23f124214740e5869d0eee250234ec7670e5a25041b6849100d623f211fc54103960de424b861b089e470c31c90770cba0ce426a90af1062221c05b888d06da12446fc40318396136c01890770c722b2411f85410a76244c42380b71226072c0198379126a0db424884971abe47f46fc423fa83e2572018c665006600dc01c89690f6e260429d85930062455c4158921109a23f42c78219074e4f0c3698719047e4d4c1e14343910e072c2d586330b1600cc01c888d06da123c3d187ab0e3e1cac88785050a3a113c441858d074e0f1c03583c308de11dc1ee83428b1724e433889610396245c47a85ad0ab6261433284db0b1a0e9c36b871d0e321c7c85a869d0f3a1ddc28e87eb287a21cc0e7858b10451b5e2c686e88ce3072c33886d70b12156c4c2880b0eb61c8448b86e9902611dc3f546d78ce216240e586d710161d6c39086e91206204c23b87d48dd31624405875b0e421d4c3a881cb006600e444383a71026509c3bb83c308de11dc28e83dd089e0d0e33084d70686179c3f446d78ab6)) (q (ReplayFast.packedGroup 6 0xc34176851d2672203418f88950b531fcc01f9405069f1bf4887875703960ada168c639089e17141fe881b20ea0c7419583450cae250c49387e9134a264c14888f0856f1f943ad426b889e206c2e283fd042a114c13584df09ba181c2b792b90a9a4964367831c84d718e410a844f0b8a206c83a86e111fe39bc8d582b30e2e0c743c782ed0a3a0d1418f868b069e11bc3b980af004e4bac16885a90ffe0adc3f489910cd20bd437e86df0eae09ac2e684db0ede264c14889a9074e269a3ffc5c507fa25244984773889e17141fe87730f731fa445547738b8a0ff44a488e0869f46ac31c844f1cde17141fe845508a611ac98c834f0ad60f0403380630ee61fa494d87b90522234a3b9c5c507fa25244708773109d1c5e19587ee8dc308542e2844f08aa187431c91e3234e06c48848337067e39bc34791190dae196c2b3857104aa11ac20484ff10aa437a327ce530b8e39d230bc7ff1dd1085630b91ab0c7218741998337066a1a2c92c9075062a113c2e283fd0eb24bac10a82c18fd2225210ac21523fa02fc48887231cdd085622785c507fa187432d823312920854211846f08ba238412b824b0af64ad460e4215928e18743ac87eb08aa114c3208409042a482c483929f05a2150c32782c101821b8449d816b02c238a2370c7171e62208447b86e0929300fc0aa8dab1d0a060476c49319eba39ac0ae8f0a925b24b47b3434f8c3a0d3c21146178c721a3c2b785c11cde0c5418786170e4602fa30bc44f0c2d21263e5894302ba39aa30bc30f0b8a18e434783fd0b8221243f487f3007e05541908efe8413082427f42c180fe4b942a6801f0582185a29cc53900fd1dce3b98930928f3b94727815d1e51250e8428f2c92833a540cc8db492773c1c0bc8eba92733cdc748818f1da109fe402827f01d524d6850846c924f0ec447085c7123d2436486893502da05ac679491f923e24e471843b1924e0ec40af8cf2927305a469048e191c224e467d815f1c5124e60ae81691a3123867688d2f02c6238243bc18302fa341c0b48876921f243c6bf49359a8e05a472840ff8c0e03fa498c1651da122260b487e88b7b011444441b5836a16f246ac8d51ead24b63b98e2d02be33fa495c14f05e5249e1d88e22924734540b48e24924301f490d491f82ba057c681491d8ace15cc2b782d304b124468ba8bdd29322f5c0ae8bda87270e4c16a8910923734340b48e1a923333ec0b68e68922f05a40b58d5c921b3cac4868e3690cf219c97049158c4a137420882d709fd244e5c08ba917020f845c542d7829203dc16b83929193006c0ad48b18a4e148c5c947eb916223223f4c5c50fd21fac1f289da872f391469b81631dad09561cb83788493092412a4911829242ca487c16902d633a2486c16f1a4d02560128095246d242e2b5938c920f1d641b241d5a5f218940ea48f791ee38fa481cf591b660f447a548ff8b02161452a48fd8b02499498848fb979a2f445e448f79e620b1c78e48f19f5e3ca40be8ee4841347cc104824d21be182246ed2f903722372102c2050c9d22ee45d88f09113012444448c9919238440968e38816b23dc7a08f4b1e863d5c6978f311d220d241de81fb025a02d247cc8f902fa05e474f48f99dc6060c73c48f78092011475a48f5a14211aa479c5c5159a0f9456241e783d6079c43148bb81a222ea478c8bb01aa033469748ed806a00dc0198cf091d70b1c519485b860e1822372c5ff0dc91fbe42d87ee8f2f180421140ff81fe1e5a3acc4e10eb11f663ec882908b5235679585c71ec922a602288d490b3034445442278b82089a3f7c7ef10b236740cc8e7691af235c71f4893912622a2473c1790306061477d48b1826222c2472c1f503f63c6a449c0d51125238671f840d1ead1ab601c914d0d5a0ef4971800b01692376271860891b307dc0ff8f7491af38dc2e38e448e0700dc273838b0e05235602380431b19233602288cc91a73ca477281791d4123466ec8ee9031a3a92467cf2d1bb2060475247ff9e5a05e475245298d7e37b479f81811d65129e25387fe80070ee497980030d5a14a4385835c919b010c6c44135826604d47e9474184ea1d0245bce8103063bda455c8b71eb921762e2885d10fb21f459240d381a622aa333c3870ccd2326099813102523a2a463cc930c11230e0f88f2090b7216442d81870306361a45ec8bd20660e1480948bd871e0e0481148bb9176032c0698d449177349c0678f28914f229c6d780c31a4d22e676c8db9031a3a6245bce0103023afa458c1370256384a457c43125a122ae0628e00915347b48648dd290fb148c5de485d90ba149c5c0487390fa21cc6b848a78196031467148a1874a116a44dc4ad1f790a1e2c0860d050d1ff60c88fc2869f11ac1a787fc87830f0404780630fa122660968e1e8d7307ec35c48959e163d740bc8ebe8d7304cc35c82ea8dc31b8414b47f38b8a2a0c3f98a869127031c6d9488f87024062446cec303063fc2444c0431b25221e06380cd19b90476077811c8ef701143bd48859d92060470648838312060470e487f8302343a43ec181030e385243dc4e30ad2181c8c482ca80130124004483781ba20da43cc27f240521de707817d1c2921ce0c18d7a90e309841328d78846b1acc11a486f8c3641aa435c14308b521a6216893290cf0b541c9486590ca) (ReplayFast.packedGroup 6 0x453c45291fb0fb210243d942d1820e171407687e9007e09dc26987b8820f03b40a680e500aa00fc076833b104103b601f88a5012e171441380ed074a47ec107840108f2134a076c827007e453c04b85c501da16a416840ed904e00fc8a780970b8a20ac19582d107421e3c20090af0936018c060841310a60f4408382d301da1fe2429ce991ed2066c6dc410783561b24359810711063612168c2d121d6032a415c03f1041209e01f809704d2132419b8821a81e1a4a3f4c3a1284909de13b914707591ece945885c8f1f0e8441046d7819a033c7de45a98742131c410459fa2da1ecc42c8e328a9b34440b48e1e89fb034445344139ad2104c9b781851235104e2098189030a05ac6b84413a1d205bc8e943d1826204ac70f42d787a237f2169c85310560ade74281851e250726491815f02ba33d2084cf111ce2058c6b54097889e187401f91510ade159c45291c322aa18e402f9211021243ac05a84090c120acc3c7851d012d055e0cd8ebe812f410418f8337062a0b4c91285c507fa025c4554109807e017c31c861d22a215bc90391c30c120c1c8bf40b5a81e454204bc9130afe16a202fc03f26ca454201fc03f012e017c442917680bf04242e2803f104e025c0a49211092e116c4508d1d04d2017c26e885c80bf017c34480b480bf025c084803f092e09a40a4845b1a3a228420984110b8a209c908805f09fa217205ac03f012e4844470852880bf104c16b403f812e042407a8639007e1c44433403f812e042401f809301ea43ac8bc815a807f17140e48097021218e402f88f10b3e221c34580f5007e137c184405f881a50642b48866807f025c084840d0c72104c443844f11e21b5c22985c50a9a019c0ab820d04aa0a9c1fe851d03921044908833710ce41dc01f805f016900fe01f87e90fe613e437e910f290e0ada0abc15710b523c6084863909ba219a443c1090c721a3c2b788668daf042420986390cb60bb4084927b012d07260848149012e171444386570dae1a2c47888ff0ad215dca4192b31556072412c48ff821218e4433c14910cd06e610681b891e31a2c04b810901ea13742cd83088daf221c32b8453082618e488c868f0ace15cc48a86d7054e4a82443c4130c724b6432d4885892e0a32343c6870c11042624b8109110d217647f888510ba22aa443c097051a47fc24b8109051a025c47085c5104e484422f8887065a46343dc4887812e042414688e1242223c23dcc88728ce1ee247fcf6b10ba3d72478d1770a51238626182689127211c7ec48779d4a060c7da44e5a8ce40f2084c4970211032e4a18885119e171c45540c5818a032c6764109a60a025c22f863910ee194404b86e5240e04242728e6f09e30c1c27644e588aa513432b88b887930c548bf410982120cac34588770ca20e9431c809708be4de4372938309e2108a1a7c0cf01aa032467141098c72025c908868f0b82224c43b86570ca2115431c80970d1e159c2e0856f247a117ca0c92070846446432088e10a3a054c2e281b126f2056c0729481253e1c8c48e84e511fe0d3c7358f8702123f421a7c7f3007e0d3c1e448e188c6117c9ae48d3857a00ba45cd41b068921de31c80970c3a196c176845f08461b94905920710ee0cac8bf4877812e21dc83b9211112743ac29443b3811a0eca444cf5d1aca05a473548879ece35ac81788891ce121de31c861d067e196a113d119044d20c643b88311ce2058471941bb83760782424c12902663aa21d8c3b122e5193e4a187cb1092057432747bb8bfe181c3dd478b8f162fe2068c0d1110d21de418815d02d63c42418c8311db121660b48d228a4b3f647e290332046402c764812d01aa149242acec91d4a171c75f484f8b8e3fda41dc85911251b867008f0b031a3afa13bc277075900f6070803c85a3250c3e58179112a185c2e38ec8812f125c04b42c185a23b6474c818f1e7d025e16080970292116c873828d23661034370833511ea1fba370c4970dc10e4e20983928eeb35246b785c71ac91b8616085c5012e209c49086e1082624840a4839304d21a241a282db05e50b0640d82c085a30b4477f81831d090b460be87748583025c16884bb051a213c160834108de17144138717017a475c13b91ab1076238401f81551db221dc405484f85820d0419a91ab0fdd20be034806508b520364068e5285830b4404b84bb08de1714413826923560ac48fe882f1286249c160482f851a47ec9779118904f0e8426088218da6116a406ce750b8e39aa3ffc17b1bd90b4624b80970b8a0a34a38846b04d223d41d580ad04121fa47ae82d11e151dce0568257011d025e04b840d0ee51f9631482db0cb51dce04b81490c7243fc433475ba05e3f042e3903c816b22ec4a18f291a5e195c01980b48e2f09449b542d182f63802158c8b905620b42370c5c509be1374a3992b88b9b083486f42d19b56060474242b182f605e46cd426b904e09ac0bd81791b1d09ae6d7818d1d11085606d803c8413519c4964097842a171404b8639089e20bc229861d26d641d419a833d0d1e446432d92b30ace15c412a82a7042248f423582b1081221541044097889e17141fe863904d6025c83a84df09ba4ae4a4080bc812f18e42278e6f056646ac13591fd042a206c47f85c507fa41d405e80bf01b2009c012809725d611ac23782d10f1e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18343224141828248e256fc2590639186e30d865895b718949df4ad98c0a197256bc62315d92b1629391cc95572be41f08b04954f18ec2df806d8b0601b2545c36d03992a0e30e86588f97337c855858f147d0a1e29182868bf718542fd41c983921f2a530d32d275d297e2928f4c94b3183493491d482c33cfc0b0816b02da3bfc7318d5925b222e252ac5bb053e4d5a529d3dd147d204e6308c2302d22fba405c80b102634ac0ae8cf68f9738e469481631d9908b63e5894302be1dd20dfc22d057a06fa048d1ff015a02442364a4f84ca099c7c74a4d8ad615c42ef4a0b8b8e408a442c05721e1218e44288631ef607d47d5484f909e3ed23b9c7730161238640688e10ee91ee63dc9372930715ac2b8936c92e725cc4c18f3c93eb10ac2148e8e93db261c767819d1ced26b60f881fb1f25030e06280c31b7126a615493ec848b0e64122880490c707f44314939845e02720c1c183127122de45b8ed31e72063c749453f935a14fc756818d1bc914fe0c781931b29128e251853e903326a44d3818f1b31129e40c8ed88947129c251453f894e3d8229ec53f0a7a01fa13cc2791ed126b66d38ef703323a024d4c193134d25ce4c18972934f37a477d818d1d61267620e839b23150e7e1cf880483df09840f7919a931b26340be942c931b3bec0c38da89307260c4c6499185424cc24c6c8e71d06062c73d498b8b022e324c4c6530c9a18222f1c56d0ae6178a251cf6909463d724c3c191032e3a324c2ced91b72064c79f4183830605f40bc8eaa83073bd40c18e7e930705f40bc8eb0916f46bc45b49819fea060c763497f9106360243fcd3510fe33aa4becde91d62060479e497b883e03d406549418ea22edc2488bae9237246c4a08f3a8fbf1f7c5744979825e04ec7454977826e04ac7534975a06a3b14216901e92e73b540c78e9692e30c944db496f8c52107a4b6d11f0a5125ae4d28327139525a631a89bc92cf038c8ff4965870a40324b1c12d1d252076369824f103a0bca4b0c2290652447248ac58f1229257e30691c8859b520416644ab856a0bda252c4ab28c9127624e84a492bb187420d477fa0ae1a643bf495b844200ba252cf67206a129481d495981ea4f22255d45f1ec212a47ae449d893a3da42559036893b12742508f6092ab2d6c1ef8b5092a336dc0cc8e96929b15ac2b885e49297312c630817b1811252677d8e6102c6355a4a3ce731ada05a47b4493b9e2635b40b18e72921f243c6da48719276390c69a81631da91ee643887b904c2099467047b98f723392438c87102c6251c13082651b3d251e6d182631dbd21c64388e4b04c635ea49dc93b1c5e057c680493b82d2057468f492d800a0ef41db8be8924f15bc2b48ba10bbd248e2468325151641648e849218b724d5a48ec3a50742178a48dc91b030606046f3491b9d5e061c6cb4545874a0e842f342ab86421512009c21500261792152c2a5055601fa48cc58d08e20f7c37449178ae20eac48591f50bc91af637986bc922b161c51f4913804a4f8a137d0a104dd0856025821484f709ec1d6427982fa3fd2136c26d04f215ea486c1951b61241e7cf826104ca373a47fc19d033e366a478ce631ab2058c77f42238446394a472cef51aa2058c72d46db8db623940c781931b3523966d581991d091b6e6f68eb3031a3bfa0dec1bd0db523860b187ca90c707e40ff886321323dc246ccd6502de39aa429d177016b02d442948d7861a1d9246ad1b301d923266918d11031e3562458ce631c66063c70f40b5816a5082457cff31d8a0664704487382d621ca422c0cf10891d0609887408d7b04cc35e48ab891a1d4a0bac64102e9072e2c281ca914f04fc58e48938b02501a443c12924650ece07e83b2823b04a408e488583f62362100c145289906d610081b490cf087ca2a45f5864a17d20e6c5ad039921762d1934e846f348c11b8edc90b70bfc1a242f7864a0bda42cc327064a29b2427c84f1fcd212e0b0815f17d9202603f87d10d9d0bde40482f69057093c98a482787a229c23fccd0902de38423f4ccdd02de35d23eccd09046e3a1a3dcc2631a811ece1c082e88f1f4c6c8664755a062484c7e147218eb620340b787748b9f39cc0b78d6c89d71d5427545a991ca3c640fb8f248a4b245c29242d791620b5a2cec72108d5149667c816d1cc9139648684e50b8e149448c816902d6358a292c90d09ca171c46a88d702de34ba278c0351b7d11a686185ce856f0adc76c8e9903223da2209c0dd23190ade15b817902fe3b1a205d46b1ece35ac0af8f1085af2b645cb42d1a05e3b1481d901f20120f2c457405f9126149201fc03f00be10340a4846704ef03d43b2830d019723243fc409785ae403a02fd1ab012e017c07091ff082600fc13b82d2816b06240c28d9a80bf104c04b85c500be02d42d491fd007e22942e282b10196023410780ac816b02d401f809700be104c45285c509a647ec8fe80ca816b0e8401f809700be104c16885c50801017e01f80970c7245442b791c3016a017c205920709e2182205ac03f0169104e01f8469012e037c8ff80ad04d202442094469807e025c8e183390c72037c0a68b770361104e264846887a3212ca2d94568677032406a8dd885a30a3407184d2820f167485240eda8ce4ea204bd1ab012e03b408382d108f217143f4803f04ee) (ReplayFast.packedGroup 6 0xb5416d8629068a092424c451b825a04dc74c416180fa017c186916105aa18a422f860909321a248d986bf02c1061e8d98528815f0c84574407d830e01f428d91dd08be02ba28dd35b106112a62c992292522179a1ccd33d06f20e642f144a7972e3ec2213c5730ada2562124c6890c11088e0118124830f0c5402f417d8d0e4f2205fc9ad10c102c64c2818702fa36aa02fc0bf0446017c8fe830f23c602be05880af00e6008c08f82b08447017c05f8223061e4c5a11bce1f03023612111c0bf00be088c187882b1171088e17f805e83b32fcc632815f189d02fe111813d03b202fc99080d914bd02fe111813d03b20b040ec813d0562017c19480be8447017c1878249234e076419b944103a20cfc1a08b6b0446109c114830b057e437445888c902c608dc4758edc884f076419b91e123be1b6a210ca7d14e610f453a43c98b2649f21a7cf2f1dd50bce48e886a84d702fc158424983b2167a122cc2128f5079e85f85e083b3117c122931b04d6091419f8341234e439ca0b805f05fe0c3c24c91190d8e15441348b7905e610747a8841f263a18940f385bd03b223b45e688bd17da2364254889904920d3c28842f38eb62cf45e68bed0c8640f2135c45f048a439ca0b805f093249bc2fe9215083d09262ad816f1cce10b470f424580be0bfc5dd813d0ed60d1484a852884430884465818703321fe448d4221921e2e943f440f7894e3c3a02fc22112ee017c14e83ad00be03dc1a08221027a0cd43f7422180be03dc8b08341066a04f429440f781ee0d0402f40f780be1c5c03ecbbb0b3d017e02f807d177e017c93380f700f906de79f8e6302ba3bfa07bc05f23fa023e199852880fb017c8d1807d011e017c2cf80f7171208b400840f780be207403ec05f2346017c07b8147049e2e24179807d179103de2cf808f80be0cfc02f876b1775017e04781b701be19bc8fe805f01ee1b6a0dbc499011e06dc02f833721ce44648d38551265247845ea8bf7264106de24c808f12f2088207bc337011f0d1424c842101ee47f422e805f0d16023c09e8b510f161d02047c4990d1606dc21080f723fa117402f83c9063a02c4057867700e6023c091878a81ef108422e81b700be12641a2868b065a1a241fe859f12ee02fc2068415082e03da05fc0bf282602f207bc13d0f1608cc09e88bb049242cc30480f70f6e416c03d8079024e4a4c2a98863115208b4122829b04d5108602f8419a1fe102c8fe846b130601cc09182b0836f12642dc81b705324fb418e41b7893208841a28689065a16e402f83a30832117489a81b6883343fc20c80e3289d08862dc892108420c720dbc5d70b3e17e40db81bb80ea4f7a0dbc59f082a0e8c1b990bf0af606ec213851b044206dc2a793ad063917e620b8758884f0e8c85f859f06e6105493f854f084e2f4418e44278492105c27f4419a63243fc104846b129a4b3c85981150c4a00a41d1837307fe01d4a1b43098bce489c2f2405fa6f2017ca0b845f17e9017e23184990612017c5ec808d068a1a2c05783c984a617e43a0405f88be4de402f80ed24f61d9403d842680bf118c530845f063a0c24489937909320d14345832d0d1236ec076927b0eca03d41a884a500f64f241e4824906e6166c20c93391146004443e884d00bd2986184845f0da61d9407643099226117c23184990b720d141968a61063a0c245ec86e50e8129862ca831916822982184c499068a16e422f831d0b2e2eec93d80f506a20c225fcc0df0cde47f436d4bf781b21b6a254c4a911b12fd6873826923152fb681a8d6702de39b252fc3370db525e607390e707fd149652f85251c7a05bc696497790360c72447c38f071a223a213c6230366109a4b1c97912ee258c7994be5827a0ac25f0c13d23fa0ac25efc07500f24aa25ecc0f509d92f5e072932097ab23840084bbf81be4f925c6c02323322e32273c4e7177d2f4e73081691e7909d613a902886874f7c1a14bd183a24eb244cc84911312f367ea8e5902de35325e5d0b71e6917e69ea94850bf12e0e06280c31a71171e7878d6702c639b213ac5c72071015e02b827495c32e0c570491f82d63b121cbc91f072d2f261ff85e6977b241c7da8f9304ce37625ddc45f01d90d0e2f3940d07fe0e6c1a14bb78ada45725d9ce1702ba39f25d7c13d0b3d1c0e0fc8702974f1acc4434ba582da05ac66d4b979a8605b47934b9381c64db25c6c059011d2e260a394448e83092c12b857a84eb087c13a82588a1f0e341c09014812f143c04b4539806a00dc71a450f87960f3c6fb438b81ba4222122c7410a72409c1c58ffe841f0914287820e97072e0c67e815f1c552e0e0b4815d1a352dde5bb8f5507123d0a5bbc38d070e3d123a0c38d16ed09d6567908d050904ce3a08275026525e609c8978970301ec08a41339e6604cc09b8e4096ef0e1c1c79006959b480c84690ba8a730e241c890028a6f14dc29c48f3871a1442377cacd093623cc3774b6b9cb23bbc0b18d4c961705148594aff95fe0f7c5854b6988ea11cc5804841a16a15644204af587ca2bd25aac21b0cd24dfa449c52327d24314449457f8c3a1a5a275c57f09d52d46057941301612d3e10482ff11952c7631a8b1c969307b489845bf8b7e0a2a59bc0ed24f6102a58ec62d163105860b08ff295db35647f9816f1cc523ee47d8bca8c8b)) (q (ReplayFast.packedGroup 6 0x2ae1db8cc6802700344258013099a039c05593210dc902ae055884b00260e84006814d01ce01fc30185ff0682196c10680e88027180c2ff80130156196a009c84b001a15bc2b48657002a1794009948301d200340a681b1001a130c9dc40e9881a0b62055c33f0019006603280aa8027180c2b784dd0ad2137c2ff85e50e22196a006c013001a180c2ff84e300320e8408580e9080a44ac32d40198026180c2ff912909be003400c8013046a1c5c0a4803d09ba0e941538cd3125a1f3c3d44083800a0dfc1c38cae8027006430185ff040608d44cc800d0292195c2b480830742138c26f84e113a60014301856f09ba17fc16685c50a8e004c3638cbb06fe00648ad81cd0fd2003432084dd09c217fc87f882324220b0c254882a846b006437240838106006430185ff0407196c37292d921fd020e00c84e309be00342b784dd0ad21794a399283041a1b946698105125a080c0418c64840715dc2b48259290e2942082c73321fd0066006840d0c0617fc1018019102615bc082823522a104160f486030bfe080c32d8b0f0c0617fc101865b001a006426381050a8e0e842b785770c0e15a41658619068a08d422a8013226a096418e82ff0ea2252a11ac2030c0617fc32d800d003204142a383a10ade15a422f8455002646ac3c541058c0617fc32d800d09ba137ca39820d05b1006610186030bfe196c00683a5020a006411a800d0c0617fc22f8455042a178a271c44f001908d6006820305b204162b784dd0ad2137ca3e820d0bca51ca00cc03d0406003427184df09c2274c00c800518ca331c63c8c27189e328c0fb82350209178e6328cd703123032271c20305b300f432086030c0e17fc4638c271946521435c42938aee15a412c800506aa1374343420389be138400689d30cae0b6401e800506aa137446287810e0a2842006c00d18f5006636382031875003602c8147168a01640068019257e180c2bb85690bfe196408582590c320b6c2bb86070bc500668fa802305da4662006c05925b24a64002835505261afc02c92bf003200f426e82db0d8226cc4ee8a050fba00343db8c6d038a198a16cc00506aa180c26e85ff04160b6446e421380d2018c1ff41cd811631540668bdc803331ec27182f107ba00f430184dd09be17fc32c909d0a3a084c87283fb0fc22cec00c87e70fae1f4c3e7863717460db41d381cc89c717fc30184e30cb9198e00280390d4244f43558c5b187e4c045ee41ed98f207b464344e38cc61afc24d82ed257e1904002803909be138c09e800d0f6e4a1c3ac86cb18ba31445a48c528d9700f43208005007206ac89e86cb0e7a44fc63981ed19051fa63f48c6903ea31aa3dbccd10f6d1fe63fc8bc318b91b1e024804317fd1afe0028387071232f22f1c6bf063900f62f1803d10962074a3c45e3807a0d042b785690bca00f4425881d0c06137426f85ff234e0cfca39865a807b212c36381490bc62184088811f00791f963508709047100f6363884b0bc6218416d84a909be138440e89d325560034002803d081a21ac1bf82df0586190430184dd0fca042c16685c5105616a44328c6902da2f8a435cc5917ce05b4659482b800a00e435386f305d63224a46829a9027042c32d46c78dca178c36388130ade45440f4881d0ea11b1e36385e39096207401e83a1226900f601e881d0ade4544122c24503d100f630185ff007a196c40e86030ade20ac24c403d8ade00f48a881e9103a09163a88cd6807b212c01e824510c215a40a483a5103a180c2b7840d0222178c24c868f10d6179417f815b00361ea2435c84b10c700fc0084861881a48ea388c20d28e50916122884b0aea1034088871108d50916425857525121034235403d848a212c22a884b074a180c2b785690bfe4b048fe803d0bca520c8ff80ad0046427c3c5484b8c0617fc32e805910960bb43b5484b98f6016495f85770c0e15a414982db0c320ccc19e830b15bd0a4e02c86030bfe19642b7856905da2e340a38293232a520c056429381c64b04149482b86661a3a40ec44f08f20d423fcc13b0272315a3f4cc691911198e00283550cc51ede62e812f18551d6602380451859091612286c788be244235fc3330615178e2f18bdd18be059c61f467781f213b2210c1fb118505f60198d2480fb108433b820100fa108402f867705be05f426e84df0a9200141aa831506821a1e3829487147d19de03e84dd09be05f42a4842100be469c0028355062a0cfc43d466fa0ce17920f3c56f0ad20d0487391a703cd0bce2b7856905e5190e12893408bf301a403390be82bb3194613815d02d2313ca0d8bf28bc7212c624816d17b512a62548c57025a30aa254c12b026e30ba0ecc45f03b1108603e817d18ca4f540d48b9e82fb01f4301817d22c612620ddc56f0ad217841a294970bc905f603e85690ade0cd42f085e5037651ba04ac45f15d901f603e8341066e126488c817d234e477c5c785c1012905f603e833702fa089e8f086da83c716e4184417d80fa126419b8341234e089c13490e722320cfc02f830d062e18a422f931d12264de40f185e305aa051407a817d263e12a42a888af16d217e45929185120e10822fccec11c0a06647f645e3a0a2107a2ebd1b30b3d09267f384af1fd90586306889280fb058403e8249066a46cc160455b8ba6508a124c05f00fa) (ReplayFast.packedGroup 6 0x21c42158429176627d22b7d18d01690a0e31b8a8a84fb42bc141827c8ad3447c42d42cf859e09c2002c0050ba1156e002855a8abf00145c94547800a4e72213c005084d138e00293a489c300143a044df800a2c2a0a0c0050281137600290b2898f00143b944ad800a2622254c005279109b6002826c872700141c944a1800a4e6a24fc00524710f06002908e877b00141e0427d800a09f2123c005048d0ede002943e874300149964371800a4d1a140c00505010d4600290408687001497042f3800a4a32173c005240d0b66002923e85af001491e42cd800a482a153c0050f050a4e0028e6e84ff00142bd4271800a1822137c5812805091622f8ed884830d241b8400d8b4a003211ac0730175079e8fe81e684070ea423641ed8bea17ac2f8928483d336ec29441e781861fba08dc005028e046c4c441d992fe474a0e6d0db1349070e1d6800501b609ba0ddc1fd2335057632787170b3d020e4b9808313da239c73d4143831627b209bc1370286065c0c5819f1b39050e09b898d1daa064c6db4137826e050c4868ece828705fc0c48da2826f263479e410b8c2a431a082c495092627aa07fcbd31aad03a62d285b113e503863008ad88187048c9c3812481630c7c05840ab82a62062051c5e90e39022e1718898810705fc4c34079813e030a009c12d0025000e1c3800280b309c413f405581921a0a01ec3830ef5004e0f882e6800305bc000400d864a2092002c055001a01640a6800520cd0036006803d192d00360098b41007a01e4002800d09ba137c66c8a21173e11d447d403d800a015402c803d28ed001603c8059000a15bc2b48055099a020c2ef80ab01fd020e00684df09ba152402c84cd074a249a02cc059001a028c009882f06a1016600980a300f2020c372800d000a15d4045805917ba0ef4070810a80b3004c051807901061b94045800500b21284074810b077a2fca074c00d02da01f45f740598146004c006857500b2038603e84648107020c66c408b80260412041c0a3010600f49ef408380aa01e4051808318c601540a1820d001a001403c8c5b076e526c05185770ad20384a498259132e294424f807d18c1020e009800501061f0c66183b7095a2772041c143041a07ac26e800d09be0e9496d85490b8a004c3728149007a2014a4d808b000a038407484ad1902326c5f4929d008e04dc0b680830d5903a62bb856904b224b404580050072238c4ee8a5102da52345f48137070e44b407440e1801a137c26e80e10a91050e00694908217277c00689e481ff00340a193d48147028c02a84c10aea004c23240a3814603fc03c80050ade15a40858c6318b60edc2ef8143801a137c26e82d7172a22cc5cc410b811603fc03c80050156126c2b785690bbe00141aa8ca9001a137426f8cd9198e0b5c006800509ba137c1db80e9172a2e6439888b30e16488c65b40ff801a01542b784dd0ad2137ca4d81ec81d30edc1fb40e1802643fc2b793b323fe038401e933680f3004c669405586a2004e009806500f2018c02a80fe80f311f4009847900f203a207fc013001a17e4028804f009a137c6678c3d0f0221a465d40e9801a17e4028804f009a137426f882f10ea24f4494892f1266148466a8c6e80f303a4009801b00f247d40ec40e9802611bc00684dd09be1fdc3f887e30fce03a430682fd0c5e148421c926881d300342fc8051009a137426f87d70fe21f8c3f38521146101e623c800d002617e403e80e88027004c23c86030ade1a341224059801a278201ec00d291d004e03c834100f211e4006807d002600f419e840d28fa0034002835509ba4a9c3828a14807b117c009803d00f2190c301815d055a0a8402c86d5028642bc3dd403d88f2003403e803d002701e4006810b09ba526c23c800506aa01f41a0947d2532281400983190e2e266c4ee8c6d038e0c5c4d9401380f211e40068341293601f408584dd25320cf43fc8a050a3a0a3c240846f000a117c506858705fa1e748a986d926a2004c4cd81c301fe09044228cc681ff13745028587001a2c942af82190436405c4d589cf23ae07a2009c00d28fa042c26f84dd0a9209448de801280f311e411a81cd01fe11e426e800d09be15240f3800d0ade137c26e85490ad21794a378079062e1d942b7800d09be13742a485690bca51bc03a81bb062e04f4977878a839b03fc0e6814508f2419c10180ff039a11e420685690ade178400692b9167a4a9c95f82010525080e07f81cd08f200340a2856f09ba15a426f866f0a91073623c80ff039a003403e856f0ad2080c2f2899928de01d403c81bb08be0a9c9a082cd0ade15a42f2800d040606eca37807525de04443da42cd827a0c7408a8329004602e43c542a78aee15a418a8bdf04b10736006807d054d03fe07f8479001a01642b78569039a24742f08927217e01d41a141cd801a01f40e640ff81fe11e4006807d03ce0034153c4dd09be152410140ff81fe11e411ac00d00fa080e006856f0ad2178495240ff801a01641d290bf041a181c367847909be13742a482f30aea2e840dd845f01fe080c18e9341065242bc49c420388f215dc2b4913504b10576006815d254907b62f28548839b137426f8549254903a6006803d8ade15a44f74013800a331c5f981ed108900360068013009e00f42b78577068245ac19b8aaf0f79))) (q (q (ReplayFast.packedGroup 6 0x145205dc0bb0c4d071631487d104e106ae2d383a707c20f5a0bdc4950b6202dc331414384aa485c32c4131966e135a095c6fd0f561a0208ecefb066e3b5208bc15505ed03be42c814281a7092479f40c59e7e1ffc77f40bb86c20892054c0d92641029e109835a814b1864043408f89c612a2044c2d3236617c2043c31915fa01f4043926d1411021e2408b2500fa266c3038a0f27b21e9c82b8317062226cc9e789ce810b01f48a740198b72496493b830d00bd004e312802f06c20f22007d199041600a40ea4009801e00246ef804d011d003e004833f1bbd002600480131b0a01346cd800f009e04740968dcf03e20b92009d2c10012013c0268dcf03e2366c0288dfb00a633b40198013003245a406680798682000200cc0330012013c0268dcf03e2366c096805300f21b42009c37f070637d42088e048013007c03382c30026371c0e8825300ce0b0c00f80131b8e0744007804f009a373c0f88d9b025a01446fd805319da00cc00c8d85023a1aec1268001019a1a74004837f1c1a4b9c6fa401385860212007c065003a004c161929500ca003c0268d9b00a237ec2168e050862382c26091eb0c82225c1ee87b100260b0c2178433025a0b8c00f80671816303c02982c705920b146e387850cda07443a5857d049a094c25c889d000203141b58c00801f003c35b80511bf638041c08013009a366c2188e0b009e373c0f8806500c6006c0438d85058e48146e3908119da05bc9178e09259a36e2043c01300330b0c00c4013809a366c0288dfb0862382c2168e05009e373c0f8812d00ca01a402987b1010e38041c0800f0de21adc009864108b612ec26188871b72361406984110d421c2427a400f80a237ec7008381009e01343d88d9b0862382c2168e051b9e07c40968053001e43dc6dc84c3112e0f9c4454087809e01346cd80511bf610c4705842d1c0a373c03284c123d6225c32080130dda1acc38488871b0a10442068df51c121f241bf834908e60d62042c065003a4a5a040c38d02761a9a000c0871e5a000475280851dd2063c0404085810e3cb4042931b1bb102160438f2d00023a940cc8081866e3ed201cc0231701002e284921680070b541384001827e00040d883371f6a4c7477480d903263762000c089000247847524001811200047748003097e1ff2001c0a91f7a000c19d86d70e21000e24d80a900023f040058fbf00063ef40978ee9022e234401c83bb0e2100e61c684450e761aac8fe8b8f1a9202040b380a480073ef41c6812f1dd210b47dd80391a921b5c0b38085077602943588735069a0fdc7dc866700060d1c9a28fc48073045c8fe88d08017000477484c30ff900060548fbd263637640058fc10002394c09480ef02f602ea000c00b1f824c6c6ec80011f7202a47de849b08223efc3678d49077601541a68fba80174c6c6ec84bf0dc900060988e5301de04a40548fbd0256126c0f9800b23fa352436b80011f8212fc2648fc30d8e3efa005c0a91f7a04c4729812901de07cc09583870072011424d8dd906760fcc72f87310e5e07ac35a870b110e0d741ac82c3038a002c7bb80a7033635240d58fc283e74c6c6ec83cf1f8612fc7e0817b1a9206ae36584ee82f705bc357930c82630d54a0b862902623f0c25f84c3083504c6240878f03363762095c3b901774bdc6a440a9898a3f0c0cd81911bb24c6c77440899e5a021e0d180bb1d4a185c46781851f86021c8fe8d4902da05ea043c1a30176185c46787171d4a4cec7de8707012604c402288770256325464881f91f82226c89e871d035607cc6a486c90d9a0eec3558713015202941f983f70b0a022404393890b4e4d620fcc0bb1d4a068c30b818508be3f0a0f9c1f903e63ddc43c8f928e3b02ec0d191fd119d1c5e0198711a3fa3522383c381070e3eec1a68fb88e0b216c0ad417b88be3f0205dc12501f23ba40bd8dd9004602ec03981228263030405d412b825604c475291b31ca51b960cd8fc28d9704fc36544ef8d9e394c01a80df0676014c0d884c31f7e0e3419f8fad0ec63ddc42382c709dd1b3e8d991fd0d974bdc46846c7885644ba27ace091bea38041c384f486af0d5c6cc46c1835e06b403f46bf8bba135a35cc04d05611ab631c833522c51a1e2b8845d22a11a0e228844d0f51140631c85008cf3125c01f81d68a0300fc5ba449f9ede127a078c38107721404078466f901e01f4236423d8b1e49ac96e823c884b10bc2128ec08cc70f5c39590d88b4700fc8db42878b460a1a32ec47909ad1586306862d0ac11826245911a8c0f181c31e90750622188c40d908326f2244c17383170e461fb2303c60713e218643038a1b24da286401f89fb24be281c1f286088c0f49b44e289bb0c8616142d188430c0e086c26d8669137a4fec3b09049074e26e2321c319132518be18c899e8c130ff421e90288c0f0c444db46038c3a162a2ffc497219a0dbc23c897a8b8711e42e145f988fe188c33c856b2162114418883170c4611fc40793190eca50022fac13b1cbd0896112895a8be317c47218d75032a38822f8c5f11b0205ec71745f1831205fc6b945e3976e0a2213cc2791e2517867eb8f35030a3aa22efc30d065248041a2456f8ade0ada2e8cff51e7e061475941438eba2a02041c9730286020a2bdca5506e21be4848457789b616bc383457595c2) (ReplayFast.packedGroup 6 0x453c303831724be017a202cb590862101459282e316fa275c38d90fb0632292a218c405164a0fb4393854b0e92229403e89d6880b0b8c92f8b7c85c72bbc202940b07da0b8c5a9440587da0fdca058085139d0fde306843d07ed0fb61f68b67080a2734217c07d15f910161f6925f16cd0fb6a058b650c1a41d48a78b5f0c56120423891ad0f361e7c3a2869b07da06a44e643ed918222fc12d84b5096e110c22083eb07da2dc45b182a1000110068d991ab024a048c20f841d005601ec88a43f38c1e076c5b98b7b0b263d8a171d1ad0f3e1a6c3cd87450c1a11c4318843d0c920b8c1f943f78906412a1f9c49b090e12d425881a322461f521f3c05f15f90f6617780a30cb90f5631c9432814f05640534117856a045a090ce0123be04848758894879f02dc2d7849306da1ddc1ec83db0a3a0f742b191b10bcd0f2619482a10146179a11ec21b04790f0e4a684648773279c30389e8870f0e341c8901086ff0c2c1a08bb686b70abc14a4357889e075c0d7844f08f225741e184ce81374d34233846504e2026c00440fd823601c2004c00901f902ee00480ba838b00240e2434980121a0a1a3c0090d81004e00480128677002429b4339801214f2152c00905490c86004859c860f0024404414b8012052a051c00901450bbe00485e885cb002455842c980121b52162c00925f900560048014852b0024400428980121baa126c0090ff5092600484f6844b00243fa41e380121f820c6c0090fa1029e00487cc812f0024969407f80121bea034c00908b1019e00487c080cb002487c406380121eba02ac0090f5101460048798805f0024017404d801201fa025c009052900767608e99095e3afa00dc4750dd100260328063001206c400d40098012006e00e801b00960134158907f0a51008622f84e88013002425f84c300a2019400e801b02b60084034918b061a0452028c3370591002604b800900ca018c0348055036210140288067094624a2033c491090e2422028c06300d2002402a840500ca1f240d88097044a06a44948051121101560338055014d014604b8051003a006c025804d1c060d5c2168df9016e06340cc8f030692056c194883480cf0154034800900c61004028804d003a006c02588df120a24dc1ab83e11bfe02dc0c68199107e3c24436832902b50156034800900c6100404b87c900ce0154843925f03c62bdc4828937049a24fc1f0847710ba24f48e1863909aa0ce421b41e38922222a053c35b012f078c03280630362132400e801b08ce056c04b832b28a5025e0f180650f92018c0d884cd0992029c00d80ad003a056c1888097109a104422381d18b9e40ea053c04d009602d4032806300a2012c0d884cd07a2236a04bc04b00a21f244c7892508ee025a02ac447124a12444a2401f83323a0a004c0090492007c032801d004201a4237844f00e20a244ae40098492012c00480a7009a015426284cb2076066c76240558492074405380510096015426184c907a240ec492849312090156053824903a20b1425f8054858b0d1c448401f803e0cdc053405580a2012c1e88925120a111c1ad401f858a092405382ef098a12fc26182e5064e092424d801f0f920144025804d001222bc7f68fe71d663f8423b8054858b0b1441a42ef85ca029c16280510096111ca25883d107e0d6c96b83d085cb074445a424987aa029a112c051009a3d3c74b8f5f05de450a053c0a703c7012c02680b4814f089422f81e3044a117c2408249014d0a6631f8350814f1f2400f8477003a089400d815b014e01940318051015a2bdc46d86350b6219f43d3869905ca23bc14c836d06a2045429242e58f92007c23b833b19be23a214cc1d10c7d09263e4801f08ee0074112801b0492117c032806300a200840348815015a23bc57b88db06da113c30e852508360a2608a861f06c909260e8849883c7012c02684e8814f08940e881e3014e07440f189570f92018c03481a912020144025892507fe09220f1c1d100961f2400f890108ee01340f184791235090e0c28db083c7089400e801b20fd07460328063009601340f181b105621f240f181d100fa45f431c801d0036056c183829283c7125c0e8d27703a2012c00e801b009a056c16941d183a21d3c89285b9210e007400d806700d249dc19a815b0612132c23341d180ca018c0d8804b009a0b4c00e801b24ee056a027c5b904fd007e00f83111159007e17288ad06320a24403831700ca1f2400e801b02b60454031804f00960134119907d110220d442b8321056a007c3f783410f71007e18b87c900c6006c119907d1102086c00f806703a200740ad8065022a1654028804d00d20c7c19a833105ea421c14c86fd0a9e078c0d9862127420f7423784bd066e1024121857515ed0a2617280650f92018c14481b10096007400d815b009a01f4169428980960a8402785bb051215e400e801b02b622b423d846a86d71694234435d9d3a3e842168fa486b70144026903728a240821acd0710cf90d26028804d1fbe3ac42168fea86770144027833a868f01440268974867714b428b42e58c3222b2164c04b009a1b6a163c5bb0bc50b16027804b27810936843893284930f7c48140a788be029a112c04b0d71084e2eb82b68417227c33940fd81fa234c0ad4097812e381a0fccf3f1dfe05fc7fa41f38a5a)) (q (ReplayFast.packedGroup 6 0x6144be8feb25b23f24093811903f607c47d98f9d04e64cc2093c38d26763f9208cc0450231025e00b80072366002c04189bf012e05b40c28fee812f002c79f4017800e46cc0058083008a26fc231845f1e7e027c01981a7034a05b448d933b22c23f8c9ae809724f6104416b82df1fb6005c44687031ef9025e96c8fc71fd20e347f481a5034e19044ae913103f607c40ff81f7094e3e6c44682471ef9020e4df8e8d02da3abc22f80f51d6206246c8809302b645dc03988d6801746cc3208007282e08049908bd705860bb406080e701b2020c019800b2386025c4a08eb0812f049c096812903f6025c7f2819b1bc504a66e8819b1f65049e7e4819b1bb5025e02282eb0de21bcc9848081012e10447ee819b1bc1025e6f2819b1fd5020e6858d431a963544022812d03f60bac37886f526121d0c6a7844b0822354a005c0070016003e31c84988017505c314814502c60a4a003c097000e002c041800f093218748db863909bd003e24c86390725002e093800f1cf6001c87391a7012e04a48fe82c50a7e002c779842d1621002e06f90e7234e0b145df86610016131a094c127001e39ec7138129006a011400380970c82345c19f83411dd63b8c0fd80cd028e0364a3b8ef702be3bcc174838d0a0e3bd20afc129006a01141c18448828f1b6c007d1e1000f049c04b89bf000e46cc0db4007937e3b3c0d281a70c821fbc73d91fd1a2e202c019816d1df2003c1a7800700820df4992840d03060e3445b400783f607dc0f888f91db6001c76f4041808a0ba2007ce7b008a190420b8147081a0b6c20a8163116e12b4778800f1dfa0e2489f8edb00821cfa093c127137e076c40591b31e7e05e40af8d0a82c7181416a84dc824f076c04b91e121ce19044df86db01b24c840d893e528ee049c99288e503be01140b18cf71a96354c1c683411a8607ec06a84f082c701140198163019e397472a8341071a300472641df9c2a058c68541db97f2079a04bc9bf00fa26fc04181db03be04dc8d390e7027e025c4a48eff032a35ec0b18ce483bf020c4df91fd114e202a0edc1c723fa23c2041d1b301064c8406c81c7934e05ee0bd8195032236420bdcda3033639ea0a5ca75064e2ca209cc59f137d02ce06b859e80db05640044061887246d2018c12b1392018401889c680c301844dd85a70b06041480b406180da272a024c4950922280a018c06d13960184227861d025626ec11e8583020a00c450087a3243a1eac50e87570c76200a018c9bb00c2113c24d8641074e169c11e85830b8a02cc315863b21e60dac01887ab0e561d5c1e983d704de0124063838503fa11e4038814b236644c401e813906ae3afc2628e98829708f44dd8061016618ac1d385a721e61eac39583d7089e171423c807123660d5c8148ec1098a06047b040b3937a113c30e87a30f561d5c34b826e80c301b409589bb074e169c11e80b3029610e403081c713f2123c3d1921d02f61eac5038aa71349071e244847106b217ac82540618cca0e9c2d38583141e0184501848307da076c82584b1047e287c1b385ed0e9a147431d913b0ede1cac3ab8430829702cc036812b137608f40a58a0f091601840ed81c71405076e1d385a70b060f4c5448726838f283c1b3836d143e071c3ce87890626285a0e3c63b0c3a169c2c187570d2e17220a5c0b313760e9c2d3823d137a123c3d1921d0f561cac3ab83d304de0d9c28e814b140e05ec31d913b1349052e2c1848f0c6a0dac3d187ab0eae09bc0fe83a70b4e1cac1eb80c707a60da4024871f03be1e9c34c847106b21e2428c843f0fc902ce09589c880db01b401f89bb047a1714059814b07fa187431c8659114a40c428e83a7038e120c202414b8ce22b2423c814a8167125c240806d007e187431c89bb074e169c11e85830b8a0ff432c851d26f61de439283d7016618e430e865916ea046c24f807108be1b820e3c9f9140e1244141406d938e071c2e2806d092e0ff2036c1c7025626ec11e8437134a01b424083a707c628740ed8a0080db12044dd83a70b4e08f42c1860d00da0fdc23891ad209605843ce84410e3e1cac3ab83bf07a64df4120870f047101b611e89bb092e170424083a713f2076c503863d00da1e748234437937608f412d80b70241071e2e281c707fa26ec1d3823d007e10dc4528443080a27e2221c49103b6409421e8a06886f17140e383fd137608f44ff8b25090640c20e3c9bb007e453c4d280b703ae477c7058491137904ae23e861913760e9c2d3823d0c0e0c4418c8317036610dc09589951362071c4e8412b874e169c2c184430b4e12541928a850aba294c09544438cd2268c4da8a17043613643548ac4886f275c4d08abd14462854334821b0bee1bf49e744318f1a26921f0c795208a292211ec3e11375082e6888ced030234e20e0c9bd0382271c4df86310b7226a428e843d14b211c44dc41c1938e18340e0904724d6265a0e0c9bf0f361d14306843d0f2614744c9858f0382179c1ee89b908e2121c10541c18a3a18341478335047a458c88c81c10bfa270c98785211381071e3088527038e13aa202c9fd07ca122c8184403853e087c9de43f3857e09c2171d07705c50fb61ef854b080612c2171c431080a0b8c1f6832d229e446424084970e922db45ad8955087a0e9c1f94433a0723b24215903e8863) (ReplayFast.packedGroup 6 0x78482f859080ab1e443aa8b3c8057474c4418d71030a076200bc02b002e043400b81b9055a06f40a4805505920e945268464837b06f40dc834101d906f6154936a821b0d2403e4017855a0d04015801700fa06e426b81e30552176c9a085d503b606f4086830d0952102a0edc34104120cf40a8c15101f2076a0dec3410056005c03e81b909ae0ab40f185d50552176c90c810f037a076e1e08303095106f6190833528820c7200bc1b905420abc1a081bd09a212740488017128235a409e856e802f06e423282af0c52106c20f811300aa005c1cd8a4c837b0cd43a741b9837a0a8401581b92662075619a83410a0506f61a0802b037206f419a8136837b0a841d641b988f201f20d9c02b0689033e06787b2813706e404d88510f2e0a4c211862900bd026e0de81b921ce10748d382c5068221443cb846508ce026c14986290c4a154c0d9830f1216244c0ea41bd883a05340dc906706820f0a0dcc41d0986214404d836f08ce4bdc81685710af21e3c1a08337051606cc576830f01dd06ce0de841d10a2130c0d981b90c52026a0d9c41d099a130c42881b323c6213457b809b269a1e3c1b792eb07a2124c5c341b9883a130c0dc903b063a478c08482ff263a2bb40ce8ec4837b10743cb8851052609a20dcc623084506ce73985cf02ca4c5c789404b85de19741fd83f90095068617f82b082ef2d1c58681a114fd058e6728d0b030234aa06ac0d5019a35920afc6390c35028e0d681af06820ce42f3408f8622023c0d48619010d023e05184730c320c44043c0870bf20c5c0d9881b15ae4c6404740a390363d9c18b94170366188c30c831126f22bf4a00807c811f0d94311807b073a1d9420f406984b60bb4186802b00d2179c330802b00c60cc41a280a328f101a618a830d05da00ac031861904b614ec198834505de01a4047815f0e021e845a38b2902c62cca047c30d04b600ac176806306620d14177808f0b660c5429d80690c3205dc58d8817148901a6031861900d2272c4e48177922a08ea0b1c47505f9057e27c808e82073e747d982631bd1023e047806304b60cc4077810300c61262081cff500c62dbc2458b5c811f01a40478ae90b66096c03180ef005606a424684752396418c3d383dd0d322d8417e8aea811f1864578407f87ba14c42f340699372096c031802b00fe179c04782ef07f2028c1fd8331215e012c034866110b646ac169408f84b618644df808f020627242c691cb0f4e1a64925410380c6287c31d8e9b02c60a4a047c063137e096c4b5861909b6023c4ec8a2513ee0c3c0af89a2811f16bc24686330d0a1eac3959107137501fe12d806312d6186429d853100fe040c04789be8207096c08182ef00c600ac198834502e7195c1ec4103861e264a03fc53b0c32086403f85b3136e27244e0830d020626ba03fc2190a6214ec0318619143e27645128a170b5e040c03f408f939627244e08729138501fe18689b480c741dc0318a6f011e0874031863922fa0c7c124861916022bec309858700fe018c31c90ef092e2be430c8b691371018e31c90ef092e05dc5828177011e41dc31c90ef090245f418f802b02e628e4490831507ba29c410e80630dfe1a6c4dd847303520ccc259843916e905ce8be831f011e05cc4dd817782ee162426c83a7037a023c83b863921de125c240917d063e00ac0dc81db0a3a0a4c15981df043a086c54c8aa5145a0a0c1ee892083bf19a417a86fd27021dbc2da8aa483b718e48be861d0666196a0ded0770c7243bc24b85b9005614c49c98e9b0bce0e541b983ff005a1c620dcc08f02ee162426c81bd07be0e9c83b863921de12042dc802b0c3206e45508aad050616b42a5851d0e5a4fb49eb8a2e8373023c0bb858909b206f41d3866920ee16e412486390056184c23886750f3a1e5438f872b20de027c0ed8b552702152c10b8a2b277a4fb418a81b90525076e83b8a7882ef023c83b863921de125c8be831f0b7209240158619166205dc2c68a3f0b2e4fb4886851d163e11c42ab81bd1536517455441bd874e19a410e91070b6a0eba0bbc63921de125c1248b1f011e186483b8249166245f418f817308e2155c4d2815f874e441c2da867f0e4d023e0bb90770c7243bc24b917d0526058c74d8749011e0ccc352408f8a3a1f1a03fd3eb05660a4a031c2f505f20ad40aa89ae80571ab415782ad067a01fc03d806306820abc156833d02be4b1c33081510a760d94015812480c7018c15782ad067a0a848d9815f0cc217641ad85d3021e0a9c0de8461011d06f61a082b080ff057c03f41638c0206f2078c0cf01e1029e300816280a3014405341b787060e1a023c04703dd05e62b5891680c70abc156806302bf114c22a804c80c70d0415782ad067a018c1508661066a174c2ee85d9094a057c19183b7137e002c465415f86820cf433085dd094a17642e982af055a018c19a82a1076e26fc0a5800b169d018e03184790d7e198203fc35b0cc1005600a807f099d051e0ca8dec825b115c2a0866082530e9440241198996419a04bd32b2521020e2799442802f0844032400b80163cfc00391b3002e020c0c0809701ea056408c830d024f08d408a411981ea3394186830f2821025e07a8bd902b6024c67240839a162f64187935a802f002c8d980070c8226fc0418017012e103479f8033034e)))) (q (q (q (ReplayFast.packedGroup 6 0x90a151c229054505de8509177101d01a6034817685eb01a458042e980d22b42171c06927990b6e0348bc085ab01a459c42cf80d22c6a164c06915590b160348bc4856701a44a942a780d22722152c069164d0a860348ad2853f01a45e3429380d229fa145c069161909e60348b4684e701a45b6426f80d22ed2131c0691685097e0348bac84bb01a454b424d80d22f3a123c069063909060348b84842301a4546420980d22972017d0f5288211ac18583a907560afc01741f9871e0e444b2410583f209e40c581971db103266f680c91fcd0126024810513ed080699d84d2837b053409440a7a3fa02f487582a3041201cc053830a82df42bc8ef84d682cb4cec98d84d6825b0594719816f1a45023e034808f148a264c23b8a36811f0804034812d07ba29140478a47037a29042d28581047e28f43d587a70eae1a642e493e90aca14743068a332342290a096c069148a06f4520823f147a090452182010f4e1a6417e8565147e28cc17691170b8604b41084201811e291c1008a3a848301a40478a47147606f45208a450c1a0f849f44201837a292452041bd946e01a451d81bd011e291c52290b9147106f6034823f147a2914309860d147e06f4521408f932608fc51e808f048208045204241847e166451e408f811e290411f82011479023e0348a35047e28f4522808f0c1a28dc2c686750f2a41cc24b84f9229e289a11fc23b148e12340348a451472264c0d48919146d08ee11f823b148108fe04780691476291451b8471235a1e7c34d84870e8e264a11ed1e716ae28da11dc06914720f94522823b0f3e1a6c3048992847701a452285812492264a11cc9db006227ca03fc04522d101a6034807e8437473400d417382e62d2a10cd2091b6102be4558940811f018c521400b80c6004433d808f00160864593400b80c600442d1800b04322ad2005c0630022160401f9077043229d4574821b015e097c30e800b106508d629490eb0581086e31c803f06662dd210cc679066e0f5200ac4d3099e2534526814d002906f629d844f0379085e04987048423150c1a34201892e11e401f85ff06de433420f84d1061a505a0ffd1b311e107be06c931b1269079e0f389811ed1079e0ce818b1d310786129935a83bf0cdc12641c7a63a48440eb417385c629b2095c97b219904862b981b525860962081c0f5059502ae0ef8102803f02ac0e3801f1b51041e0a78657114103ce079909e800718a400140878c520b3a03fc07f010d03a61928ae2810f26e4311831101d242c43218317135e26fc0478087124626da074c311020e26fc936808f0256021c07489f3142627545f884d90f564f7431741078622023c095808708f60c649d8899f13e6284c4ea821b09b217cc4de87ab091e2b0a047c08f0242272a047c10708fa023a090c10708fa023c3034107820e429c00d410786222b8c08386070c32497c2174107820e4864335807f0771041e043866b07722e7418b8acb02aa041c18c8a56820f0ad4562821b278d021e1888619010e181c51189d724da2bf440d8b3d0902054c18b84ab135d021e034807f8c3210ba034c61909360c4423f808680372c4c0838b3100d2048459989c108ea121431a801b165e18342aa87468037041c598806902422ccc4e0801b209a2baa00dc01b165a01a40838b3102422ccc4e0801708ea121431a830f061a28fc55b87870c2a16ac2aa8b2b00fe446a090c01b165a018c5978107166201a457d83f7160d041e30c89c1062e01a424d83e680d32c7c00d8b2d00d22ccc083925f1661041e00d8b2d00d22ccc0838063165d041e306801b165a01a459985b915f6163424b8693063e0cb41958a7715d60fd44e0401b82e62c7c0838b330242453c53b8b13007e121c00d9037065610f457581e1165d04860838b33007e12040838b3300360cb41958a7715d604840f0c619236e0782090cb2f02422c1a0f0cb3104ba4ed455b4121820e2ccc240801b065a29dc0b98b1f07ca02dc5898121087a42bc702401b82e62c7c0838b330b8a4464595801b165e15242919039087a2c4a00dc173163e1864598825d160e0f944e081a9003505ce0838b330b8a125c4528b2b02e6470c5978b13160e148c248942a82e7041c599925f1662125c8a78a7704ba0cac19a8aeb00024ed41488ab7062a28fa083c173156e041c57582b5138205540f382f682e716944e08317166209740f6830d15d5041e55b81070f4e1a6418893111661041e5248b1280d3041c5978b1309262bec18d8b3100d207fc18f8325064e2bac53b82ef036605cc1e4410783de07840838b3083c307bc5988b070b6212544e0862d147e41a41888aea80d32c1c57d89c108ee2c4c0348b2f0c1a42e2034c59715f6270423b8b130b1a08049f081e10f4e027c34c943d156e01a453b85bb06e2295414f84030df24fdc886907a84030c7c193857b14ed07861d3859727c21eac38f86df0e56443c1e283dd14aa49c40f08a7683ff270423b858d12be2cbc5898a3f01422c1c9f083a70f561c7c1e3835508f2113c4ae41ef8c1a079c57d89c1076a1e548228ac3160d079e24a8b0683c30f3c59541df949e372c1308dd483b70a145de89a4818b02c406240a5814a253a0ecc2a526ad06f6025866082cf296c5c3416582ce0594682417b82f606740cf81971b0d06e622f8070821b) (ReplayFast.packedGroup 6 0x441403540fb8a3a2eac01f851f02be2ea2070c639238612048c39119047e042401f80e1154a2a441b680fb0eee1d9c396806b150d03ee28e851f02be2a8a070c109007e18e434785a1238612048c3911901c2047c0a6857f01f505361f282c914d215fc47e411f8b46042207dc3e5050621043bb40e18c72461c0708a6d02121a3c2d09119152a03ec2d18a62821b1bdc7f040fb807e03ec31b84db04ba160431c93110bf61e7488785050c3a127c21240fb8a3a147c0af8a9281c3042431c868f0ae6461c8e1911901f60b8c12e83e501c2117c4d2810d08e6084207dc1090c72461c11f811f0fe6042431c91c3007e1a3c2b88573230e45f488c823f029a117c070c30b01f603820a6d02f0da64cf43d68974823f11d40e640e1810a477c070410da03e4cf48174109a2fa0042082d267276d038685790eb0305037e3ec8e8881b703048d982b681831e3c05440558bce198402a406d81b2437401180b880cf0d1400a80e080c709147b34019803212640314019866a019c036833500ce0eb403180190c8201f41a0808b018226fa067c341075a07a2033c0630032190403e8335019e461a00cc063066a019c14e918720ee2c6400c807d0439019e19a806700db0abc1a081e9132202e411182c080cf01b40338b3d007e0302067c01902590306031833506820eb429480c501f2047c22f86d30949019e19e8066811714a490880c480db0cf4592806790c6180a031c33503aa036c1a09177020901260c78ec6802b0cdc024812d00c6005430e91ab029a06c406f80d90182439c8338641015a0d0419f8067005a0af416b827125be22f42de81db00f20584566808b11da3002033c049002a05340d880d9025a469c1a0810d0682076a031c01504d1012600a826900921264031886280930054024814d21ce019c1d4934d040610241a9825506024832033c01504d2012493080af029a419c1a0806705ae1d54067406780da019a067c34105ae02ae2f38010809300541348049066e470a024c015015e012498e814d002a06c406c937920ce4bac2de82690c82037c056833f0156055c7eb8e731ada408404581fb006a033a055c3411d4637540cc83371f6501467fa8e0b03323b1a024c01504d205340d880df015a119c2368687015e24ea00ac341029a133426484c3035e012422680ad025a0d1c00a805108ce4d34065809108ca008c390856b0af20c1c1068259048d0146024812d015a06bc26184c900a202440e840518f4a0cdc11f404980a20cdc1a081f1035e130c26484cd005e012408481bd26c249e405589a48213179c3aa801080a3130c2648341099a02b417c8109269a0bf40df805085fb179c3908010837f06bc0a683a5100a0d1c10681be85f30cdc18781af262a47f404242f78c5211e426b841b01460d0498c924f0bcd0b4629681f324064caa115c22b038905fea1784c109863d720abd03102ae3d740c28ebf02fe48447854157a8ee036470091ab02ad079e0f385d0854715041af886e8107179c04185e482fb00dc0be412d937a04b44e582a712e208744db849304ee0c544d7421d936e0874153899305461e9c192877e854708743d189ba847300c44cb421d939604b609681c1806226e2096c2a7043a2694196823f137e41dc0e08b3d025a278a0e0c32d047e41dc0e089b6843b26dc334821d047226fc24b88a5137226ec4e1858d092216d405b83a706da1a7c2bb423984720a1e03180108097113c02541cd847a073213bc4fb0f4e1a04885905c83e30cac11f407f83e201fa131c3350001090611e926e847f11e424b882083f3447ca0a8a7a836f223c0fc81b7204d08f6195823c83d307a4062423d8032514c24b801882c33f2c6ef81991d5103ce23c80ec810b089c06240198c7208f44df807d065603cc00c84390c7208f459280850c7a1d3c0b091a721ce15442198b210a462c8a0b0d14f0656140c302816081e708f431c860523c2048c0928dbb01e601cc011832f017204da00cc23d054a08f44df830f011e18f411e8b210c722c94306862b24d61e6c3a286450a460064591423d8c7202141878287047a08fc13b863d0c56121c1868263054e270c4d787370f361d14322852304822712131c07d206d08f64e3826308ea121c0d48b3f04790a1e18780850c7210f44e3826308ea08f43cf869b090e2bfc88d42778c7200fc008827724ee01f41534277807e0044120c0850c7249dc186805f0473271c41c89ba810b02141878a3a82c30a8c875830a810b0584a058161010a18e4079914e82c3021458885990c7a18e458c82cf162a29cc58b8291050d03ce03e89be810b0c3c04782cf01e618f44de847523ce1e7436c81611772021411c8a9c82c3090416789bd08ea479c3ce8757010a09dc291816103962a3a13bc0f3162d02164de849b0c720212120c2cf137a11d431c80f323ce1e7436c849b167a08e40428a9e84734fcc57b40f38c720c3424d927700be26f2073c5bb0b2e29542af840281cb10ec21f86d0815b02b403b814501ca06bc22d40e5872602b432580f3089e103420886390932039407385e701be03649a691c707a22134120823916fe11d41684015899a1324261801508c904b61fb89f2815b016ca3b84c3015a051413b40ada8ee130c02d8466804b042441880df015a00940118320821304b408442438336)) (q (ReplayFast.packedGroup 6 0x10848cd80008047008c08a807325dd00e69928039260500960128047066e010c6d581971bd9010e0ca819f1dfd009602380b7004a0cfc0d180bd1dda36a4123804304660d0400a811d1dce3c340cc826503f6031c7418297027a04fc3718e2f023200d40408f08817b011c012833700b73fd40c98e0a808f011c06c8247066e098405e4047825a0cfc05b80d900b603848fe8661004a091c19b823300f2030449d88f116d6171c0cb819d027638cc6918e85006a033409f811906764e3c1c680471dc2081c91a81e481c347f419b80d9004a04b407081b1015204fc49d87c511e1038603c8341048e08cc19b80b701b2016c012812d067e126c26581ad0182035449d88f116d64e3c2e388e1032e04ec1c68e331a4600d40238ee1041e0e7c7828f01079610a407840b788ce009605b8337035e11e401288f50db5009609680b708f204f401240b7825a017c19b802d093102460058272811311b41d58571219a04b4123801901c247f4048825323ea0224169813700ee01cc080833303b202dc0058203054209cc47b881f02aa06246d240e1842604b205bc253093611b4048817901c6057425182d90519002e096800b02aa038405b8639050e00b401f831f01fa2ad205bcb2501f604b402f800b01c2199405b8695043a42b43cd8ab516222c8415a86e6816f0c7c19680b7158e29942c683f4816f0ad49f7858d15f1002e0708283025a2b045af86150016017c571817308ee43843ce872b16a60e9c2da80b707b606ac1b687490c7a06d2005c00b01c103f62c08615232e1c043d0867508de187407e8b7481c304b4141828b0c2a2ba415a80e10fbe4fbc2c68b9085172b04a238ad48507250455a8283025a0a2c5af849116a50a2e8ce879520e6120415590fd063e451c53a4283825a11dc57b849116fd086e2d28581157618d457340618436023a018c5c500610046030801084f70bdc008427785a20042041c0830021039e07380108097012c008404f809e00420d9c1b3002107660ec80108147028c0084097812e0042134c37f002107ce0f980108027004c00842678b8a5022130c57b0021097e876801084bb0b1c0084017802e004212acadb0021093652a801084930e640084005800a0042122c55b0021090e184801084834fd4008423b976e004211bc5c50715088e4428010843b1d3c008420f8b8a083a10ac5c5106d08464b08010840b253400842038b8a0ba20bcc179002107c62a2801083c7248400841db8b8a4ca20eac5c5105107461778010839b51b400841cb852a00420dfc249002106f61b880108373458c00841b5a1de00420c1c52d0021058629d801082bf14d400841578a6600420a8c5bb0021053e2dc8010829b16dc00841438b2e00420a0c593002104862e28406823f0fec00840fb8c1a185455e40cf9416404a042c241006101ae53389150f9649743ce85b122a628a453191cd152500c60358031134a021419581f1047a1a441a8805e8063021418780fb03e2004412d823d06561a4402f8031019e00041488996819f0cac067411ba69a462a083c653020d018622680608213067412141078c9a046a07dc23d06a103861928276810b0cac016406b847a436a00bc2a9055a0d0419e8019069219742ed85d503c6005c23c84d102a211e42688113048e0c0c1e04017802e006423c8335005e04b2030c3f90cb900ee11b8e46805b45f4016803b007e2c5a01dc639230e00ec8da91c3020a08d48ef8085282e06e201dc63906821a3c13d81e8805b01ac016836d01f618e48c391190dba042401d80e1047e0a2c8da8ab30c2a42b400c879500022ef4839829100c21dc411d830f15c9018631c918723be00b41b380fb22321b7408480e1047e042c083800104c201848578fa2820f08fc00c402d81f618e48c391190dba03843478567005a3f847d0826104ce00040e18dfa805b00b407dc639047e0054085865505e600548c3823480d708fc035801501f6041c085c019068903ee0358639223245f401f8bb1049a10e401d91c309021c5456e861520962e62035c6390c3a196428e8b75005a00ec070868f0b42461c8be9119047e46d40308141021a0984000852b068212942378b3505aa042c55c40618ca6050436e835c805b038431c9187223208fc964837b242e00b4330936700322ef201dc23f22322c8407086390d1e16848e18481230e45f488c823f00c20b1412f803f06da00ec7f0806b0a3a1ddc3b390b50e5a1df40e5820901f6172c2ac83db04ce047a07dc56704c209947d08dfb01ae0482035d02302be147c16d403ba2fa08fc162803f0c721a3c2b3918722324b241bd8379242e00b4151866126ce0b6c28f803a80c318e488c8061242e01aa030c06108de03ec30186390c3a03f607e865881f703ec0708639230e45f488c823f007e2eac1b68fe12046194408383a520ca050c08fd3db1f4103ee07086390d1e45f488c823f0a3a03ec1b6806b1fc2047c351803f0c72147403585670caa053c0ee81431f4208140da82cd09fe3e0c2738ffc828709841338001042a37ea08fc51d0c722a0a035c1dd06f1018631c91c3090245f488c823f131601ac30e8143160a0ff431b836d0eee404c3b087670d321ce433a85ef0c2a10d403086ee80d708fc8be898b0c72470c240851d01f60db4084803f0a3e057c32c8b8b0c16) (ReplayFast.packedGroup 6 0x1a2402490eb1b760cdc05a4027802608f4096823f0c7201f410e40138372009c31282710282053c009800b05120ae415d804f00b602ec03681c504620d84136824906a501b60138141029e06fc009800b0512013c312827124a20264112807d0259004e312827102820d4401183f3057a0c1400983ab04fd01162b581c30089009e01380850015009e0a792510512009c2368351025a00c403e4027804e18a4037806d028a06d422f80ad263d01be043862904e20aec144835100de044c0da814f24a204b488984ed084e01f435181cb048a0014075406f804e18a4036c42308be06d2013c28906a2053c928802708d611b4204812d00da0bb403e406d8c52162c337402786a2009c9bc924e804f0d440a792510d1a01b40138365025a077403e406d8c5209c415d835102b5016e31e814f03e605040c182770c4a095413883610016073c1de81c5051208ac1d082810139015e3168af280ab0c2c2b685730452151a024c047066e015402b8049032e064402d91fd1d6646cc478812c80b7015c0248197028d01560ef80468093015402491b300da016c8fe893a80b7016c02b406d808e012402b812d00da016a024c057009201547fa406d80da08a401a405780aa011c77f8f13033e07bc6d54055866e011e00f805503ad007e236804707562e3c8f08337003d01568d582b6808f0adc01191ab2366011c8f0856b0ae212842518138808f1be4967906702460b4a022c6f9040900c614385a30062002a00ec01d021236440c48e8c803f05ec00f403b80e6048c5fb4025804a25f201ad31d282a4372016c76b282e216a014c7bf157d008e18a8022804b0bec4a84023861e002e00583370045002e01284790046002c012845f002a091ca0b833f26f2244c97b8029005a1984963922925ce4c744339279015e0142014c00b0046009497b90e7234e117c00a82470682505c19f9379122600a401a9279008a1a540f28373177a209a01ad0e704664de4489825b04c2087c00080d526360a1456785bf00a6142c1ba8055101a00ec0db819f006a04d40dd8e0c808b0094005845f01de010e0578ff4805325e40114025804600540059417025a00a487380248053008c00a800b282e00a42679379133900a600589130046505c123931b263a13141a0937900524bdc02b4029847e0d04077803b069600a201dc84f015500a6454823f01de126c00a8341067e4d147318fed021a02fc7f380c9006a2124479402580e201f408d40238076008c05a8dbb0015008e01d80290046002c0968b4d004a00ae4a381850a9900960058023004a00a4015804306662d343f58247046601bc1318e991a720334022807b082608dc10a804704b63d240dd8f6a80f700ec0128f69005601ec01f80ae80f704b4014802300862224131800b169a00ec19985e103f63a640228d39019a3da403787eb1ec2128c21588f2808f0e8c06e8120808700ec281803b00162d340f3403b805204b40118bbb001500ae014802301e604b2014c00b24f600a432e800b0eca099c0124029801600a4096805f24f6117c4ae80190eca01ec2138023048e4de41b2859b04b24a7c32f4029801603d4889813d0169009601280170016091c0a180f90952447c1a2814f02a20cc2012c2470046002c09680250ed60ccc13090eb0442117c015802902d2058c00e887e805300a400e89508053086407f4025802e002c1238345004a02d40148023002e002c1238345004a13f40a1823326f204b422f8053166e082c076943509d2258c019876501ea07ec0b6807b09520a6c7b0814d07060dd47a94029802e0002012c14304fa093487540238016506c000800b26f2091c33b91fd0496095c01180b507821a2c012849925f64bac32e40258016091c33b91fd0496095c01180b507821a2c24c80290016091c33b91fd0496506c12b84ed17b2008c19987eb004a094c2d48539016a0f0434588cd076608cc198825b007620ec32e908523360b5c7a08647081e0b9a01dc967001500a600582470cee47f412582570046094c05a83c10d16039c1984025801647f433b80b5004a0604096800b0cee117c48f800b17b219dc8fe803a804b04b40058bd90cee47f4012816b0075009600591fd0cee02d422f8e088047002c8fe86770a510076084818b033e3622006d2010155002e0128089001a47f4096800b08f200945f28830801700340128be1025a01f4006824704ae002c24c802d0d16157a005c00d048e094400581e30931002e240812d00fa1904123800d04a2094c012864f106211748fe84e110760ac493382d9068a04cc34580011796014c498800b03f60fbc0d48e470a723c7c35e86a6801704b4048800b0542045c14f400d825a00942cf813d004a0ac4012813d001a120415b400d804a04b400680db10e10036012812d08160094096800d175e0072006c479003204b403e8247004a06a4048800b0542008c01480430b3e041c280829f001a09ba021c287049a1f7c1988006805308b40554023825a06a400582b3014a069c0d28019048e08cc01290af264a00e412d837d07460ec40dd8396803b11e40968025003a4e9c048401d804a04b42cf8479003204b403e846f048e08cc012840d007203dc45d801d008a063c069833312c620443308023024e00a4087861d068610542c5863b16ee0cc40ba8a6b04b6))) (q (q (ReplayFast.packedGroup 6 0x64003802910b60034002807d000e01c4014c007263a0034186931b000a017c028400d801a11e400380051b7600a400b83412662008c0ea933311ae0882014c023000e001423c801b061a00a403981af0eca4d6c5a74029861a001c0028dbb001a11e48c69315005200b41104029800e4c5400284790036505c576400d801a11e402d800708f20c340028dbb003600a40398765169e47f448d88731e7d00a6003800508f20c34014802300364c5401688ca8053008c043400d801a0244003400d8f1e01a4003c00708f200ba003c005061a012402f8035002e001c19f91a721ce019c02a82690fb61b6a003c049061a001401a801700be006c003830f005206cc00680d2806b0064186830f003600d401490e703b500d6002801b000e06a4186804900be0c3c01a833f00ce0c2c02a822f0db64bd40ff40358216034c9008942805300149a0880b236600e43f7401b803600d403d802901ae02c2014c079010a01bc01a814b009a00140d484750046023c2c7830d005246e43cf869b003601ec0238481096e0fc41f784b50872017c18f86c3003201d415f80610c8200149c885cd008204048d98171031e037a020c5a902fa072409983b1008204943ec4075810a01bc01a814b000a006c03d8023011e0c340d48019063e0c2c11780b1017201d43b6946880f7021401a804d00de052c011808f0b1e0c34014800508ea46e43cf86c30352006c0a98b0902e2027c0808bbb006a006c18f807b05c2079a03dc31f0a0501e60428035009a008c047858f061a00a4002806f029611d48dc879f0d8601e40a99043010101e60378035000a0064186801b063e011c03e810b00c20afc18584ad03990186002919914f602cc3f7401b867e006c03d848100de00d40428023061a0054002805f0cc201e4014804d011e147414893110f2a4114540910300c214bc53c401b80f601bc01a8085067e008c1868015000a017c33081610052052c026808f0a3a11d41f4801a80f700d418f804924f2014403bd31d009101be027806f00f600d418f807703d101be18f807b00dd0186047806100361c348b2879b0ed22a0203dc4bf063e00bc98e803524f20014042807b115e11dc040c85f160500d601a829d061a0c7c0408479005e021e00283412666021c0228130810f0d040484081803200d6114831f012e0cfc04080350132019c185931b010e014204cc30d000a0c7c02f8088812f02040428499010208a418f810b03f2079a040c479012e008c186831f068a0414040824f000a0c340179177005a4c541104081863e0d14186804b05e200bc180876502b212b4040896c812f0c7c027847900b7008c017931b00b60842048c1c703cd01be23c806f005d02260f78050810f08a419f834100ce0c2c0ac830f010a2e3c108805b0931020600291fd2606139203dc085009b013413c4077a3be001403e8479014d01c688f81e680b711e4017805b02b200140d68341035e4c5c2898721050a0e7c04d4005854e01dc00289bf00e2163c096830d135e25a430a8beb137500160e08005025901de011808e80e3070400989ca80df016c2e1406ba63601a698e805080b70114096805b051e4cec26280230022216c11c8291134a0ca4933852880b74cec262826303d101162628479008a016c076808d01c64204004c2ff26f2002c00483330595016e02282ff26f24bec005933b0982131423c91b325b22f6416f826300b6082c068828f12c616f424d803302da16a49d5919f17363d4a02dc4c509d1011699d84c508f2008c9b18025830e03b2008c04f0022130c262800504f6002a008c479004a00140278481025a4c6420c801100464eca008c00b00a62e0c07688d525b20b7c29484e9041650d4019816d0a3636e478f81f70936005c008826328d20dcc14d8f5307060ddc0bf8f60804b00148fe804500da11e4037880e800b0014036830d008a005c23c8177101e01d408f816510b6170c4954005802e001402784810026084423c805b0346131426181ad03a2028c0d782050156009458e802323e2147414c8153263e0e7c19b8bbd00d601a202dc4790422005c02d84010341016e02d834480b30684045400580b211e4002807709ae01c408f91770a52447c00b834480ef001402c804f08f2004c262806d00ee06b41a081af263e088c0558001073e241c540407780da089c002c337000901b606c8176800b0164027847909ae001409682ff00da0ca40b7406d88020ac2002c41908c6259c07682ff2632002c213862905be001404b841a80b3113c02784c1098611e4036815100b2022c8fe807122ee425403b8075047602ac12f82430a1a01ec59b800301d901ee2ef812c80e300bc20c812c80b3013c03684c308f20164022880f23fa0ca4037c12d0016444c08880ec80b3005c02784c100da093426180ab04ba07c48d582b126b6114402c406d809e130400b820500da43ac407406d809e130400984c3002e02ac23c806d263204b4005934508320c548d5935b09d2082c0b6836302cd01b618691ab2402216c158405b846a447c062404f809e01248f0931b00a2016c17f804880b7013c00a805a80a3014447f8ded03363aca02dc00b0c5211e4095404f88f2013c1008048809f02d46dd8048809b0c9c149402795ea2be2012c15f02ae013200ec01d0049004e013832d0026) (ReplayFast.packedGroup 5 0x3c000865d003a104400c8479092e36ec8ff884d001a05dc02c400d82a61204571802b05ea415458140018006006400e8dbb08f2003c24d84c3003e014c0108145282e0d041618629000200340d78bd9083603541a68027005200b475f8ec11d7221546888d9b071a0eec1728033079a17d4754402d80020354016902904ea359c80d839f05ca00cc1c08fa500fe3f4a016c00101aa00b4032839f05ca08340188037006634fa018c03d20263f347d0838d00fd00b600080d50eea033c019803c805307ac0fe81f503f601947c582dd1fb1009e00080d509363b143ad902f206a35ac4ba812f00ca143c01981eb0a21008600c8003098611e44b78026803f4c6c00ec00308f210648f0806d14bd00660278002801f000c00784c5009d003e0018479001e075c0228418801f000c260804e8007000c007807d066e01ac024400f800601f4007804905fe000c014800f80060074982801f0945000e00c800321ce469c19f833706820054013806723761984314803b182a4c8492682ca800700640108049005a002c0078002805b006401091b3061a00b413540218032167c8fe80c3056100660a98035066e00c400c8279165206a423a80630ea63da200cc021006a0cdc19982ff001636ec3f5802305860c7c00c86410b4a00fc02081a91d323cd4723800103f60bac5d386ec808309bc1398817041100fe2d2858103da086c2f590c10f4e1a64921935b28cd00d6003800b05da18a44898023003200840338345059600548d381d3249a1982010c021005f0bfc0034021806a0084237800b236e00ba010d1b300320084054810102a6002c00c91b325b200d401081a302e21b143d09243066e20b48dd817500020b7c1618053007e219481a8fd500ba0b3c07282a4807f46cc01cc45f00a1008607a92d9042e008405a4035a4f60c34206803f005f03d424c80ca805703a4581402780460034123401d803a009c03e8076804f01f400e91b300922d3433b894700462be451e80a11a720624676401d804e01f419b8049016a444c8fe809301ea00ac98180ed003a3d72013c02700fa0222013c07d03cd007e013801f24220a3400a8852803b009c024801d05fe00a200ec46102a60074002846f164a1f7c57c82a50b1a183433a8795208a41cc01780350ac22ca2017c057005d00d627c875f14ea06f451e402f96de4eec5a9402d8652001a013c07d0009007600e8aab0025007600983eb004d003619b8007800e003400e800500464c5c1868341005a006c04280950085007601780070ad2003404280350932007201ac007005e0c3401691fd000a006c85e402f801a0cf40854029801a)) (q (ReplayFast.packedGroup 3 0x3c05a800d002e008c000833102a209040018913012600249818082802f079c007cdbb000500360178002800f11e4001800d01ea003c0038bd922260092003c007001f000c00680f5002e003c8894017801a000c000800f17b2013c1988241008a097405580eb0cba0524094400f85fe000a006c00d0006000400b801b10b60c345a7804b049e47fa006c00b062a03b49ad80038002012400180130931000e00880018006003c23c801d0002197400680ed011a47f404581e100110036001800f0002197400e8dbb001a2f648fe8058801b0034001800f0002197400e927b08f203d41869113004a0cd4075400d8006) (ReplayFast.packedGroup 2 0x140068001000e00240118015066e0cfc000800326f24c7433081d102c2493c005809300722572004c00326360cdc98e800900a1002e005800312264de48d3815b031a074c08140098002004403e40078026000c006800901ea46cc88980b5000e1262004c0070932))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28038 : (runProg 6 (evenMask 217) (s28038,get4 s28038 0) p28038).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [1, 2] 1 0 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3989 := (m.poolC true [13, 26] [1] 0 0 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4145 := (m.poolC true [21, 38] [1] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4193 := (m.poolC true [22, 26] [1] 0 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [1] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 37] [1] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4325 := (m.poolC true [26, 38] [1] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4341 := (m.poolC true [26, 47] [1] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6075 := (m.poolC false [6, 34] [60] 0 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6097 := (m.poolC false [6, 63] [48] 0 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6099 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h27 h64 h78 h79 h91 h94 h96 h102 h103 h106 h107 h109 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u105 := (R u121 (R u109 (R u106 Z2115 106) 109) 121)
  have good : Claims4 f s28038 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4126,Z7805,(R u1 Z4 1)⟩,⟨(R u68 Z999 68),(R (R Z4874 u78 78) u107 107),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R (R Z2079 u102 102) u103 103),Z6075,(R (R Z2079 u102 102) u103 103),(R (R Z2079 u102 102) u103 103)⟩,⟨(R u121 Z2934 121),(R (R Z7026 u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z175,(R (R Z4316 u27 27) u91 91),Z175,Z175⟩,⟨Z1174,(R (R Z5221 u27 27) u91 91),Z1174,Z1174⟩,⟨Z2401,Z6426,Z2401,Z2401⟩,⟨(R Z3234 u64 64),Z7183,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z440,(R Z4512 u102 102),Z440,Z440⟩,⟨(R u94 Z1479 94),(R (R (R Z5452 u27 27) u91 91) u102 102),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2613,Z6745,Z2613,Z2613⟩,⟨Z3596,(R (R Z7376 u64 64) u128 128),Z3596,Z3596⟩⟩,⟨⟨(R u15 Z710 15),Z4717,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u4 Z1825 4),(R (R Z5657 u102 102) u103 103),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2755 53),Z6898,(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3830,(R (R Z7545 u64 64) u128 128),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4174,(R (R Z7831 u64 64) u128 128),(R u65 Z27 65)⟩,⟨(R u117 Z1056 117),(R Z4898 u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u106 (R Z2186 u105 105) 106),Z6154,(R u106 (R Z2186 u105 105) 106),(R u106 (R Z2186 u105 105) 106)⟩,⟨(R u121 Z2977 121),Z7053,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z248,(R (R Z4354 u27 27) u91 91),Z248,Z248⟩,⟨(R u96 Z1217 96),(R Z5283 u107 107),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2458,Z6526,Z2458,Z2458⟩,⟨Z3352,Z7232,Z3352,Z3352⟩⟩,⟨⟨(R (R Z541 u79 79) u107 107),(R Z4549 u103 103),(R (R Z541 u79 79) u107 107),(R (R Z541 u79 79) u107 107)⟩,⟨(R u15 Z1567 15),(R (R Z5489 u27 27) u91 91),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2668,Z6777,Z2668,Z2668⟩,⟨Z3677,Z7411,Z3677,Z3677⟩⟩,⟨⟨(R u15 Z729 15),(R Z4765 u78 78),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R u68 Z1862 68),(R (R Z5719 u103 103) u107 107),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2806,Z6920,Z2806,Z2806⟩,⟨Z3879,(R (R Z7617 u64 64) u128 128),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4226,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z1100 u30 30),(R (R Z5098 u27 27) u91 91),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2259,Z6250,Z2259,Z2259⟩,⟨Z3052,Z7077,Z3052,Z3052⟩⟩,⟨⟨Z334,(R Z4387 u107 107),Z334,Z334⟩,⟨(R Z1282 u91 91),Z5333,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2485,Z6662,Z2485,Z2485⟩,⟨Z3455,(R (R Z7286 u64 64) u128 128),Z3455,Z3455⟩⟩,⟨⟨(R u68 Z580 68),(R Z4617 u107 107),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u96 (R u94 Z1646 94) 96),(R (R Z5505 u27 27) u91 91),(R u96 (R u94 Z1646 94) 96),(R u96 (R u94 Z1646 94) 96)⟩,⟨Z2706,Z6809,Z2706,Z2706⟩,⟨Z3730,Z7461,Z3730,Z3730⟩⟩,⟨⟨Z864,(R (R (R Z4807 u27 27) u78 78) u91 91),Z864,Z864⟩,⟨Z1946,Z5841,Z1946,Z1946⟩,⟨(R u117 Z2847 117),Z6952,(R u117 Z2847 117),(R u117 Z2847 117)⟩,⟨(R Z3986 u78 78),(R (R Z7684 u64 64) u128 128),(R Z3986 u78 78),(R Z3986 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z4277 u107 107),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1134,(R Z5196 u102 102),Z1134,Z1134⟩,⟨(R u109 Z2330 109),Z6338,(R u109 Z2330 109),(R u109 Z2330 109)⟩,⟨(R Z3103 u128 128),Z7142,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4486 u102 102),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1338,Z5412,Z1338,Z1338⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6718,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3547,(R (R Z7331 u64 64) u128 128),Z3547,Z3547⟩⟩,⟨⟨Z656,Z4681,Z656,Z656⟩,⟨(R u106 Z1746 106),(R Z5554 u107 107),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u53 Z2732 53),(R (R Z6868 u64 64) u128 128),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3786,(R (R Z7482 u64 64) u128 128),Z3786,Z3786⟩⟩,⟨⟨(R Z964 u91 91),(R (R Z4844 u78 78) u102 102),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z2033,Z5978,Z2033,Z2033⟩,⟨(R Z2907 u128 128),Z7001,(R Z2907 u128 128),(R Z2907 u128 128)⟩,⟨(R Z4026 u78 78),(R (R Z7781 u64 64) u128 128),(R Z4026 u78 78),(R Z4026 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4133,(R (R Z7814 u64 64) u128 128),(R u1 Z12 1)⟩,⟨(R u68 Z1008 68),(R Z4885 u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u106 Z2173 106),Z6090,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R (R u121 (R Z2945 u105 105) 121) u125 125),(R (R Z7033 u64 64) u128 128),(R (R u121 (R Z2945 u105 105) 121) u125 125),(R (R u121 (R Z2945 u105 105) 121) u125 125)⟩⟩,⟨⟨(R u1 Z182 1),(R (R (R Z4326 u27 27) u91 91) u103 103),(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1178,(R Z5253 u102 102),Z1178,Z1178⟩,⟨Z2409,Z6450,Z2409,Z2409⟩,⟨Z3256,Z7190,Z3256,Z3256⟩⟩,⟨⟨(R Z464 u42 42),(R Z4528 u103 103),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1487,(R (R (R Z5460 u27 27) u91 91) u103 103),Z1487,Z1487⟩,⟨Z2645,Z6749,Z2645,Z2645⟩,⟨Z3633,Z7385,Z3633,Z3633⟩⟩,⟨⟨(R u15 Z714 15),Z4724,(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R u4 Z1833 4),(R (R Z5675 u102 102) u107 107),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2759 53),Z6902,(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3858,(R (R Z7563 u64 64) u128 128),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4182,(R (R Z7836 u64 64) u128 128),(R u65 Z31 65)⟩,⟨(R u117 Z1064 117),(R Z5062 u103 103),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2194,Z6170,Z2194,Z2194⟩,⟨(R u121 (R u106 Z2982 106) 121),Z7062,(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨Z254,(R (R Z4361 u27 27) u91 91),Z254,Z254⟩,⟨(R u96 Z1223 96),Z5298,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2465,Z6606,Z2465,Z2465⟩,⟨Z3359,(R (R Z7247 u64 64) u128 128),Z3359,Z3359⟩⟩,⟨⟨(R u4 Z548 4),(R Z4596 u107 107),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u96 Z1581 96),(R (R Z5493 u27 27) u91 91),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2679,Z6782,Z2679,Z2679⟩,⟨Z3683,Z7428,Z3683,Z3683⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4773 u78 78) u103 103),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u117 (R u109 Z1914 109) 117),(R Z5732 u103 103),(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨(R u53 Z2810 53),Z6929,(R u53 Z2810 53),(R u53 Z2810 53)⟩,⟨Z3883,Z7639,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4238,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u94 Z1107 94),Z5110,(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨Z2267,Z6278,Z2267,Z2267⟩,⟨(R Z3075 u64 64),(R (R Z7094 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u4 Z341 4),Z4398,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1304,(R Z5359 u102 102),Z1304,Z1304⟩,⟨Z2493,Z6674,Z2493,Z2493⟩,⟨Z3470,(R (R Z7292 u64 64) u128 128),Z3470,Z3470⟩⟩,⟨⟨(R u68 Z587 68),Z4652,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u1 Z1663 1),(R (R Z5521 u102 102) u103 103),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2713,(R (R Z6828 u64 64) u128 128),Z2713,Z2713⟩,⟨Z3759,Z7466,Z3759,Z3759⟩⟩,⟨⟨Z888,(R (R (R Z4811 u27 27) u78 78) u91 91),Z888,Z888⟩,⟨Z1950,Z5855,Z1950,Z1950⟩,⟨(R Z2880 u64 64),Z6965,(R Z2880 u64 64),(R Z2880 u64 64)⟩,⟨(R (R (R Z3992 u27 27) u78 78) u91 91),Z7702,(R (R (R Z3992 u27 27) u78 78) u91 91),(R (R (R Z3992 u27 27) u78 78) u91 91)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4291,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1151,Z5203,Z1151,Z1151⟩,⟨(R (R u109 Z2345 109) u125 125),Z6354,(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7159,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4492 u102 102),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R (R Z1419 u27 27) u32 32),(R (R Z5424 u27 27) u91 91),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨Z2581,Z6727,Z2581,Z2581⟩,⟨Z3568,(R (R Z7342 u64 64) u128 128),Z3568,Z3568⟩⟩,⟨⟨Z663,Z4689,Z663,Z663⟩,⟨Z1770,Z5567,Z1770,Z1770⟩,⟨(R u117 Z2738 117),Z6878,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3797,(R (R Z7487 u64 64) u128 128),Z3797,Z3797⟩⟩,⟨⟨(R Z969 u91 91),(R (R Z4848 u78 78) u102 102),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z2042,Z6006,Z2042,Z2042⟩,⟨(R Z2911 u128 128),Z7006,(R Z2911 u128 128),(R Z2911 u128 128)⟩,⟨(R Z4033 u78 78),Z7787,(R Z4033 u78 78),(R Z4033 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4145 u103 103),Z7821,(R u1 Z18 1)⟩,⟨(R u68 Z1015 68),(R Z4889 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u106 Z2177 106),Z6102,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u57 Z2950 57),Z7038,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u65 Z208 65),(R (R (R Z4336 u27 27) u91 91) u107 107),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1186,(R Z5261 u103 103),Z1186,Z1186⟩,⟨(R u15 Z2419 15),(R (R Z6489 u64 64) u128 128),(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨(R (R Z3260 u125 125) u128 128),Z7196,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u106 Z476 106),(R Z4534 u103 103),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u96 (R u94 Z1530 94) 96),(R (R (R Z5474 u27 27) u91 91) u107 107),(R u96 (R u94 Z1530 94) 96),(R u96 (R u94 Z1530 94) 96)⟩,⟨Z2659,(R (R Z6763 u64 64) u128 128),Z2659,Z2659⟩,⟨Z3645,(R (R Z7394 u64 64) u128 128),Z3645,Z3645⟩⟩,⟨⟨(R u15 Z718 15),(R Z4751 u78 78),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R u4 Z1838 4),(R Z5692 u102 102),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2763 53),Z6908,(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3866,Z7576,Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4193 u27 27) u91 91),(R (R Z7841 u64 64) u128 128),Z35⟩,⟨Z1070,Z5072,Z1070,Z1070⟩,⟨Z2207,Z6206,Z2207,Z2207⟩,⟨(R u57 Z3002 57),Z7066,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R (R Z280 u78 78) u102 102),(R (R Z4366 u27 27) u91 91),(R (R Z280 u78 78) u102 102),(R (R Z280 u78 78) u102 102)⟩,⟨Z1231,Z5309,Z1231,Z1231⟩,⟨(R Z2475 u64 64),Z6634,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3380,Z7262,Z3380,Z3380⟩⟩,⟨⟨(R u4 Z557 4),(R Z4601 u107 107),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R (R Z1605 u79 79) u91 91),(R (R Z5497 u27 27) u91 91),(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨Z2697,Z6788,Z2697,Z2697⟩,⟨Z3691,Z7438,Z3691,Z3691⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R Z4785 u78 78),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨Z1929,(R Z5743 u103 103),Z1929,Z1929⟩,⟨(R u53 Z2820 53),Z6937,(R u53 Z2820 53),(R u53 Z2820 53)⟩,⟨(R (R Z3914 u27 27) u91 91),Z7656,(R (R Z3914 u27 27) u91 91),(R (R Z3914 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4252,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u94 Z1116 94),(R Z5131 u102 102),(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨(R u106 Z2281 106),Z6294,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨Z3092,Z7114,Z3092,Z3092⟩⟩,⟨⟨(R u4 Z351 4),Z4409,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1317,Z5399,Z1317,Z1317⟩,⟨(R Z2503 u128 128),Z6694,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3505,Z7301,Z3505,Z3505⟩⟩,⟨⟨Z595,Z4666,Z595,Z595⟩,⟨(R u65 Z1698 65),(R Z5530 u102 102),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2717,Z6850,Z2717,Z2717⟩,⟨Z3763,Z7472,Z3763,Z3763⟩⟩,⟨⟨Z911,(R Z4820 u78 78),Z911,Z911⟩,⟨Z1995,Z5866,Z1995,Z1995⟩,⟨Z2891,Z6973,Z2891,Z2891⟩,⟨(R (R Z4006 u78 78) u103 103),(R (R Z7722 u64 64) u128 128),(R (R Z4006 u78 78) u103 103),(R (R Z4006 u78 78) u103 103)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4298,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1160,(R (R (R Z5211 u27 27) u91 91) u103 103),Z1160,Z1160⟩,⟨Z2362,Z6378,Z2362,Z2362⟩,⟨(R (R Z3181 u30 30) u64 64),(R (R Z7169 u64 64) u128 128),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4497 u102 102),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u96 Z1439 96),(R (R Z5429 u27 27) u91 91),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2598,Z6734,Z2598,Z2598⟩,⟨Z3585,Z7362,Z3585,Z3585⟩⟩,⟨⟨(R Z675 u30 30),Z4694,(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1789,Z5572,Z1789,Z1789⟩,⟨(R u117 Z2744 117),Z6884,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3806,Z7501,Z3806,Z3806⟩⟩,⟨⟨(R u4 Z978 4),(R (R Z4854 u78 78) u103 103),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2050,Z6022,Z2050,Z2050⟩,⟨(R u57 Z2918 57),Z7010,(R u57 Z2918 57),(R u57 Z2918 57)⟩,⟨(R Z4040 u78 78),Z7792,(R Z4040 u78 78),(R Z4040 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4165,Z7825,(R u65 Z23 65)⟩,⟨(R u53 Z1027 53),(R Z4894 u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u106 Z2182 106),Z6126,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u121 Z2973 121),Z7047,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z4346 u27 27) u91 91),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R Z1207 u32 32),(R Z5278 u107 107),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R (R (R Z2452 u79 79) u103 103) u107 107),Z6506,(R (R (R Z2452 u79 79) u103 103) u107 107),(R (R (R Z2452 u79 79) u103 103) u107 107)⟩,⟨Z3331,(R (R Z7201 u64 64) u128 128),Z3331,Z3331⟩⟩,⟨⟨(R u15 Z500 15),(R Z4542 u103 103),(R u15 Z500 15),(R u15 Z500 15)⟩,⟨(R u96 (R u94 Z1541 94) 96),(R (R (R Z5478 u27 27) u91 91) u107 107),(R u96 (R u94 Z1541 94) 96),(R u96 (R u94 Z1541 94) 96)⟩,⟨Z2663,Z6773,Z2663,Z2663⟩,⟨Z3671,Z7399,Z3671,Z3671⟩⟩,⟨⟨(R u15 Z722 15),(R (R Z4757 u78 78) u103 103),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u68 Z1854 68),(R Z5698 u102 102),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2784 117),Z6914,(R u117 Z2784 117),(R u117 Z2784 117)⟩,⟨Z3875,(R (R Z7587 u64 64) u128 128),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4206 u102 102),(R (R Z7848 u64 64) u128 128),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1092,(R (R (R Z5091 u27 27) u91 91) u103 103),Z1092,Z1092⟩,⟨Z2242,Z6222,Z2242,Z2242⟩,⟨(R u121 Z3026 121),Z7071,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R Z328 u79 79),(R Z4374 u102 102),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u121 Z1270 121),(R (R Z5322 u27 27) u91 91),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2479 u64 64),Z6647,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3418,(R (R Z7277 u64 64) u128 128),Z3418,Z3418⟩⟩,⟨⟨(R u4 Z564 4),(R Z4609 u107 107),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u96 Z1638 96),(R (R Z5501 u27 27) u91 91),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2701,(R (R Z6792 u64 64) u128 128),Z2701,Z2701⟩,⟨Z3722,Z7456,Z3722,Z3722⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R (R Z4801 u27 27) u78 78) u91 91) u102 102),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1937,(R Z5807 u107 107),Z1937,Z1937⟩,⟨(R u117 Z2834 117),(R (R Z6945 u64 64) u128 128),(R u117 Z2834 117),(R u117 Z2834 117)⟩,⟨(R Z3980 u78 78),(R (R Z7666 u64 64) u128 128),(R Z3980 u78 78),(R Z3980 u78 78)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4257,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1125,(R Z5141 u103 103),Z1125,Z1125⟩,⟨Z2287,Z6322,Z2287,Z2287⟩,⟨(R Z3099 u128 128),(R (R Z7127 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4470 u102 102) u103 103),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u94 Z1325 94),Z5404,(R u94 Z1325 94),(R u94 Z1325 94)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z6710 u64 64) u128 128),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3531,(R (R Z7306 u64 64) u128 128),Z3531,Z3531⟩⟩,⟨⟨(R u109 Z645 109),Z4673,(R u109 Z645 109),(R u109 Z645 109)⟩,⟨(R Z1734 u42 42),(R Z5539 u103 103),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u53 Z2724 53),(R (R Z6855 u64 64) u128 128),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3780,Z7476,Z3780,Z3780⟩⟩,⟨⟨Z916,(R Z4825 u78 78),Z916,Z916⟩,⟨Z2002,Z5962,Z2002,Z2002⟩,⟨Z2898,(R (R Z6981 u64 64) u128 128),Z2898,Z2898⟩,⟨(R Z4021 u78 78),(R (R Z7732 u64 64) u128 128),(R Z4021 u78 78),(R Z4021 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4306,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1164,(R (R Z5217 u27 27) u91 91),Z1164,Z1164⟩,⟨(R u109 (R u106 Z2375 106) 109),(R (R Z6398 u64 64) u128 128),(R u109 (R u106 Z2375 106) 109),(R u109 (R u106 Z2375 106) 109)⟩,⟨(R (R Z3205 u125 125) u128 128),Z7176,(R (R Z3205 u125 125) u128 128),(R (R Z3205 u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4505 u102 102),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1471 u30 30),(R (R (R Z5447 u27 27) u91 91) u102 102),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2608,Z6741,Z2608,Z2608⟩,⟨Z3591,Z7366,Z3591,Z3591⟩⟩,⟨⟨(R u15 Z706 15),Z4705,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R (R Z1816 u103 103) u107 107),Z5580,(R (R Z1816 u103 103) u107 107),(R (R Z1816 u103 103) u107 107)⟩,⟨(R u117 Z2751 117),Z6888,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3826,Z7518,Z3826,Z3826⟩⟩,⟨⟨(R u4 Z986 4),(R (R Z4869 u78 78) u107 107),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2073,Z6038,Z2073,Z2073⟩,⟨(R u57 Z2927 57),Z7019,(R u57 Z2927 57),(R u57 Z2927 57)⟩,⟨(R Z4046 u78 78),Z7797,(R Z4046 u78 78),(R Z4046 u78 78)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4129 u27 27) u91 91),Z7806,(R u1 Z8 1)⟩,⟨(R u68 Z1002 68),(R (R Z4875 u78 78) u107 107),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R (R Z2080 u102 102) u103 103),Z6077,(R (R Z2080 u102 102) u103 103),(R (R Z2080 u102 102) u103 103)⟩,⟨(R u121 Z2936 121),Z7028,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u1 Z176 1),(R (R (R Z4321 u27 27) u91 91) u102 102),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1175,(R (R Z5247 u102 102) u103 103),Z1175,Z1175⟩,⟨Z2406,Z6430,Z2406,Z2406⟩,⟨(R Z3235 u64 64),Z7185,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z452,(R (R Z4517 u103 103) u107 107),Z452,Z452⟩,⟨(R u94 Z1481 94),(R (R (R Z5453 u27 27) u91 91) u102 102),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2623,Z6746,Z2623,Z2623⟩,⟨Z3613,Z7380,Z3613,Z3613⟩⟩,⟨⟨(R u15 Z711 15),Z4718,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u4 Z1827 4),(R (R Z5660 u102 102) u103 103),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2756 53),Z6899,(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3833,(R (R Z7551 u64 64) u128 128),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4177,(R (R Z7832 u64 64) u128 128),(R u65 Z28 65)⟩,⟨(R u117 Z1058 117),(R Z4902 u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u106 (R Z2187 u105 105) 106),Z6158,(R u106 (R Z2187 u105 105) 106),(R u106 (R Z2187 u105 105) 106)⟩,⟨(R u121 (R u106 Z2978 106) 121),Z7056,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨Z249,(R (R Z4355 u27 27) u91 91),Z249,Z249⟩,⟨(R u96 Z1219 96),Z5292,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2459,(R (R Z6530 u64 64) u128 128),Z2459,Z2459⟩,⟨Z3353,Z7235,Z3353,Z3353⟩⟩,⟨⟨(R (R (R Z544 u79 79) u91 91) u107 107),(R Z4550 u103 103),(R (R (R Z544 u79 79) u91 91) u107 107),(R (R (R Z544 u79 79) u91 91) u107 107)⟩,⟨Z1568,(R (R Z5490 u27 27) u91 91),Z1568,Z1568⟩,⟨Z2671,(R (R Z6778 u64 64) u128 128),Z2671,Z2671⟩,⟨Z3679,Z7417,Z3679,Z3679⟩⟩,⟨⟨Z758,(R Z4767 u78 78),Z758,Z758⟩,⟨(R u68 Z1863 68),(R (R Z5720 u103 103) u107 107),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2807 53),Z6923,(R u53 Z2807 53),(R u53 Z2807 53)⟩,⟨Z3880,(R (R Z7622 u64 64) u128 128),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4230,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z1101 u30 30),(R (R Z5099 u27 27) u91 91),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2261,Z6266,Z2261,Z2261⟩,⟨Z3072,Z7079,Z3072,Z3072⟩⟩,⟨⟨(R u4 Z335 4),Z4393,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1288,Z5335,Z1288,Z1288⟩,⟨Z2487,Z6666,Z2487,Z2487⟩,⟨Z3456,Z7288,Z3456,Z3456⟩⟩,⟨⟨(R u68 Z581 68),(R Z4618 u107 107),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u96 Z1649 96),(R (R Z5506 u27 27) u91 91),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2707,Z6820,Z2707,Z2707⟩,⟨Z3732,Z7462,Z3732,Z3732⟩⟩,⟨⟨Z877,(R (R (R Z4808 u27 27) u78 78) u91 91),Z877,Z877⟩,⟨Z1947,Z5843,Z1947,Z1947⟩,⟨(R Z2857 u103 103),Z6953,(R Z2857 u103 103),(R Z2857 u103 103)⟩,⟨(R Z3988 u78 78),(R (R Z7686 u64 64) u128 128),(R Z3988 u78 78),(R Z3988 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4285,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1135,(R Z5197 u103 103),Z1135,Z1135⟩,⟨(R u109 Z2336 109),Z6342,(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨(R Z3104 u128 128),(R (R Z7144 u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4487 u102 102),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1394,(R (R (R Z5419 u27 27) u91 91) u102 102),Z1394,Z1394⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6719,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3550,Z7334,Z3550,Z3550⟩⟩,⟨⟨Z657,Z4682,Z657,Z657⟩,⟨(R u106 Z1752 106),(R Z5555 u107 107),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u53 Z2735 53),Z6870,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3787,Z7483,Z3787,Z3787⟩⟩,⟨⟨Z966,(R (R Z4845 u78 78) u102 102),Z966,Z966⟩,⟨Z2034,Z5986,Z2034,Z2034⟩,⟨Z2908,Z7003,Z2908,Z2908⟩,⟨(R Z4028 u78 78),Z7783,(R Z4028 u78 78),(R Z4028 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4134,(R (R Z7817 u64 64) u128 128),(R u1 Z14 1)⟩,⟨(R u68 Z1010 68),(R Z4886 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u106 Z2174 106),(R (R Z6097 u64 64) u128 128),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨Z2946,(R (R Z7035 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R u65 Z202 65),(R (R (R Z4328 u27 27) u91 91) u103 103),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1179,(R Z5255 u102 102),Z1179,Z1179⟩,⟨(R u15 Z2410 15),Z6469,(R u15 Z2410 15),(R u15 Z2410 15)⟩,⟨Z3257,Z7191,Z3257,Z3257⟩⟩,⟨⟨(R Z466 u42 42),(R Z4529 u103 103),(R Z466 u42 42),(R Z466 u42 42)⟩,⟨(R Z1499 u125 125),(R (R (R Z5461 u27 27) u91 91) u103 103),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2646,Z6755,Z2646,Z2646⟩,⟨Z3635,(R (R Z7387 u64 64) u128 128),Z3635,Z3635⟩⟩,⟨⟨(R u15 Z715 15),Z4726,(R u15 Z715 15),(R u15 Z715 15)⟩,⟨(R u4 Z1834 4),(R Z5687 u102 102),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2760 53),Z6903,(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3859,(R (R Z7566 u64 64) u128 128),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4185,Z7837,(R u65 Z32 65)⟩,⟨(R u117 Z1065 117),(R Z5064 u107 107),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2196,Z6174,Z2196,Z2196⟩,⟨Z2999,Z7063,Z2999,Z2999⟩⟩,⟨⟨(R Z275 u78 78),(R (R Z4362 u27 27) u91 91),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1224,Z5302,Z1224,Z1224⟩,⟨Z2467,Z6622,Z2467,Z2467⟩,⟨Z3373,Z7259,Z3373,Z3373⟩⟩,⟨⟨(R u4 Z551 4),(R Z4597 u107 107),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u96 Z1583 96),(R (R Z5494 u27 27) u91 91),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2690,Z6784,Z2690,Z2690⟩,⟨Z3684,Z7430,Z3684,Z3684⟩⟩,⟨⟨(R Z784 u32 32),(R Z4777 u78 78),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u117 (R u109 Z1917 109) 117),(R Z5734 u103 103),(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨(R u53 Z2817 53),(R (R Z6931 u64 64) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨Z3884,Z7641,Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4246,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u94 Z1110 94),Z5112,(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨(R Z2268 u42 42),Z6282,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z3086,Z7098,Z3086,Z3086⟩⟩,⟨⟨(R u4 Z345 4),Z4402,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1310 u30 30),(R Z5362 u102 102),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2495,Z6678,Z2495,Z2495⟩,⟨Z3471,Z7295,Z3471,Z3471⟩⟩,⟨⟨(R u68 Z589 68),Z4653,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1680,(R Z5525 u102 102),Z1680,Z1680⟩,⟨Z2714,Z6830,Z2714,Z2714⟩,⟨Z3760,Z7468,Z3760,Z3760⟩⟩,⟨⟨Z903,(R (R (R Z4812 u27 27) u78 78) u91 91),Z903,Z903⟩,⟨Z1982,Z5858,Z1982,Z1982⟩,⟨(R Z2881 u64 64),Z6968,(R Z2881 u64 64),(R Z2881 u64 64)⟩,⟨(R Z3993 u78 78),(R (R Z7704 u64 64) u128 128),(R Z3993 u78 78),(R Z3993 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4293,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1153,Z5207,Z1153,Z1153⟩,⟨(R (R u109 (R Z2346 u105 105) 109) u125 125),Z6358,(R (R u109 (R Z2346 u105 105) 109) u125 125),(R (R u109 (R Z2346 u105 105) 109) u125 125)⟩,⟨Z3158,(R (R Z7162 u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨Z384,(R Z4493 u102 102),Z384,Z384⟩,⟨(R Z1420 u32 32),(R (R Z5425 u27 27) u91 91),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2582,Z6728,Z2582,Z2582⟩,⟨Z3570,Z7344,Z3570,Z3570⟩⟩,⟨⟨Z665,Z4690,Z665,Z665⟩,⟨Z1773,Z5568,Z1773,Z1773⟩,⟨(R u117 Z2740 117),(R (R Z6880 u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3801,(R (R Z7488 u64 64) u128 128),Z3801,Z3801⟩⟩,⟨⟨Z970,(R (R (R Z4850 u78 78) u103 103) u107 107),Z970,Z970⟩,⟨Z2044,Z6010,Z2044,Z2044⟩,⟨(R u57 Z2914 57),Z7007,(R u57 Z2914 57),(R u57 Z2914 57)⟩,⟨(R Z4037 u78 78),Z7788,(R Z4037 u78 78),(R Z4037 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4146 u103 103),(R (R Z7822 u64 64) u128 128),(R u65 Z20 65)⟩,⟨(R u68 Z1016 68),(R Z4890 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u106 Z2178 106),Z6106,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u57 Z2951 57),Z7042,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z4341 u27 27) u91 91),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1195,(R Z5262 u103 103),Z1195,Z1195⟩,⟨(R u15 Z2420 15),(R (R Z6490 u64 64) u128 128),(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨(R (R Z3261 u125 125) u128 128),Z7197,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u106 Z482 106),(R Z4537 u103 103),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u94 Z1533 94),(R (R (R Z5475 u27 27) u91 91) u107 107),(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨Z2660,Z6767,Z2660,Z2660⟩,⟨Z3647,(R (R Z7396 u64 64) u128 128),Z3647,Z3647⟩⟩,⟨⟨(R u15 Z719 15),(R (R (R Z4753 u27 27) u78 78) u91 91),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u68 Z1848 68),(R Z5693 u102 102),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2780 117),Z6910,(R u117 Z2780 117),(R u117 Z2780 117)⟩,⟨Z3868,(R (R Z7577 u64 64) u128 128),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4194 u27 27) u91 91),(R (R Z7842 u64 64) u128 128),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1076,(R (R Z5073 u27 27) u91 91),Z1076,Z1076⟩,⟨Z2209,Z6210,Z2209,Z2209⟩,⟨(R u57 Z3010 57),(R (R Z7067 u64 64) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z281,(R (R Z4367 u27 27) u91 91),Z281,Z281⟩,⟨Z1235,(R (R (R Z5316 u27 27) u91 91) u103 103),Z1235,Z1235⟩,⟨Z2476,Z6638,Z2476,Z2476⟩,⟨Z3413,(R (R Z7264 u64 64) u128 128),Z3413,Z3413⟩⟩,⟨⟨(R u4 Z560 4),(R Z4604 u107 107),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u96 (R u94 Z1633 94) 96),(R (R Z5498 u27 27) u91 91),(R u96 (R u94 Z1633 94) 96),(R u96 (R u94 Z1633 94) 96)⟩,⟨Z2698,Z6789,Z2698,Z2698⟩,⟨Z3692,Z7439,Z3692,Z3692⟩⟩,⟨⟨(R u1 Z823 1),(R Z4792 u78 78),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1931,(R Z5749 u103 103),Z1931,Z1931⟩,⟨(R u53 Z2821 53),Z6940,(R u53 Z2821 53),(R u53 Z2821 53)⟩,⟨(R (R Z3915 u27 27) u91 91),Z7657,(R (R Z3915 u27 27) u91 91),(R (R Z3915 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),(R (R Z4253 u27 27) u91 91),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u94 Z1119 94),(R Z5133 u102 102),(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨(R u106 Z2282 106),Z6298,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3093,(R (R Z7117 u64 64) u128 128),Z3093,Z3093⟩⟩,⟨⟨(R u4 Z352 4),Z4413,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u94 Z1319 94),Z5401,(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨(R Z2504 u128 128),(R (R Z6698 u64 64) u128 128),(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3527,Z7302,Z3527,Z3527⟩⟩,⟨⟨Z599,Z4667,Z599,Z599⟩,⟨(R Z1706 u105 105),(R Z5535 u103 103),(R Z1706 u105 105),(R Z1706 u105 105)⟩,⟨Z2718,Z6851,Z2718,Z2718⟩,⟨Z3775,(R (R Z7473 u64 64) u128 128),Z3775,Z3775⟩⟩,⟨⟨Z913,(R Z4821 u78 78),Z913,Z913⟩,⟨Z1998,Z5869,Z1998,Z1998⟩,⟨Z2892,Z6976,Z2892,Z2892⟩,⟨(R (R Z4008 u78 78) u103 103),(R (R Z7726 u64 64) u128 128),(R (R Z4008 u78 78) u103 103),(R (R Z4008 u78 78) u103 103)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4301,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1161,(R (R (R Z5213 u27 27) u91 91) u107 107),Z1161,Z1161⟩,⟨Z2363,Z6382,Z2363,Z2363⟩,⟨(R (R Z3182 u30 30) u64 64),(R (R Z7171 u64 64) u128 128),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4498 u102 102),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1444 u91 91),(R (R Z5430 u27 27) u91 91),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2599,Z6736,Z2599,Z2599⟩,⟨Z3586,Z7363,Z3586,Z3586⟩⟩,⟨⟨(R Z676 u30 30),Z4697,(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R (R Z1813 u103 103) u107 107),Z5575,(R (R Z1813 u103 103) u107 107),(R (R Z1813 u103 103) u107 107)⟩,⟨(R u117 Z2745 117),Z6885,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3808,Z7508,Z3808,Z3808⟩⟩,⟨⟨(R u4 Z980 4),(R (R Z4855 u78 78) u103 103),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2052,(R (R Z6026 u64 64) u128 128),Z2052,Z2052⟩,⟨(R u57 Z2920 57),Z7013,(R u57 Z2920 57),(R u57 Z2920 57)⟩,⟨(R Z4041 u78 78),(R (R Z7793 u64 64) u128 128),(R Z4041 u78 78),(R Z4041 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4166,(R (R Z7826 u64 64) u128 128),(R u65 Z24 65)⟩,⟨(R u53 Z1032 53),(R Z4895 u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u106 (R Z2183 u105 105) 106),Z6142,(R u106 (R Z2183 u105 105) 106),(R u106 (R Z2183 u105 105) 106)⟩,⟨(R u121 Z2974 121),Z7049,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z4350 u27 27) u91 91),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R Z1208 u32 32),(R Z5279 u107 107),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2454,Z6510,Z2454,Z2454⟩,⟨Z3337,Z7202,Z3337,Z3337⟩⟩,⟨⟨(R u15 Z506 15),(R Z4545 u103 103),(R u15 Z506 15),(R u15 Z506 15)⟩,⟨(R u94 Z1544 94),(R (R (R Z5479 u27 27) u91 91) u107 107),(R u94 Z1544 94),(R u94 Z1544 94)⟩,⟨Z2665,Z6774,Z2665,Z2665⟩,⟨Z3672,Z7400,Z3672,Z3672⟩⟩,⟨⟨(R u15 Z723 15),(R Z4761 u78 78),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u68 Z1857 68),(R Z5699 u102 102),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2786 117),(R (R Z6916 u64 64) u128 128),(R u117 Z2786 117),(R u117 Z2786 117)⟩,⟨Z3876,Z7601,Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4210 u103 103),(R (R Z7850 u64 64) u128 128),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z1097 u30 30),(R (R (R Z5093 u27 27) u91 91) u107 107),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2247,Z6226,Z2247,Z2247⟩,⟨(R u121 Z3027 121),Z7073,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),(R Z4377 u103 103),(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨(R u121 Z1271 121),(R (R Z5323 u27 27) u91 91),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2481,(R (R Z6650 u64 64) u128 128),Z2481,Z2481⟩,⟨Z3427,Z7279,Z3427,Z3427⟩⟩,⟨⟨(R u4 Z566 4),(R Z4610 u107 107),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u96 Z1640 96),(R (R Z5502 u27 27) u91 91),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2703,Z6798,Z2703,Z2703⟩,⟨Z3726,Z7457,Z3726,Z3726⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R (R Z4802 u27 27) u78 78) u91 91) u103 103),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1939,(R Z5813 u107 107),Z1939,Z1939⟩,⟨(R u117 Z2836 117),Z6946,(R u117 Z2836 117),(R u117 Z2836 117)⟩,⟨(R Z3982 u78 78),(R (R Z7672 u64 64) u128 128),(R Z3982 u78 78),(R Z3982 u78 78)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4258,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1129,(R Z5147 u103 103),Z1129,Z1129⟩,⟨(R Z2293 u107 107),Z6326,(R Z2293 u107 107),(R Z2293 u107 107)⟩,⟨(R Z3100 u128 128),Z7139,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4472 u102 102) u103 103),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u94 Z1326 94),Z5405,(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6713,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3533,Z7311,Z3533,Z3533⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4674,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R Z1736 u42 42),(R Z5540 u103 103),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u53 Z2725 53),(R (R Z6862 u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3782,Z7477,Z3782,Z3782⟩⟩,⟨⟨Z917,(R (R (R Z4838 u78 78) u102 102) u103 103),Z917,Z917⟩,⟨Z2003,Z5966,Z2003,Z2003⟩,⟨Z2901,Z6983,Z2901,Z2901⟩,⟨(R Z4022 u78 78),Z7772,(R Z4022 u78 78),(R Z4022 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4309,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1165,(R (R Z5218 u27 27) u91 91),Z1165,Z1165⟩,⟨(R u109 Z2377 109),Z6418,(R u109 Z2377 109),(R u109 Z2377 109)⟩,⟨Z3211,Z7179,Z3211,Z3211⟩⟩,⟨⟨(R u65 Z427 65),(R Z4506 u102 102),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1472 u30 30),(R (R (R Z5448 u27 27) u91 91) u102 102),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2609,Z6742,Z2609,Z2609⟩,⟨Z3593,Z7367,Z3593,Z3593⟩⟩,⟨⟨(R u15 Z707 15),Z4706,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R (R Z1817 u103 103) u107 107),Z5582,(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨(R (R u117 Z2752 117) u125 125),Z6892,(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩,⟨Z3827,Z7520,Z3827,Z3827⟩⟩,⟨⟨(R u4 Z987 4),(R (R Z4871 u78 78) u107 107),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2076,Z6042,Z2076,Z2076⟩,⟨(R u57 Z2929 57),(R (R Z7021 u64 64) u128 128),(R u57 Z2929 57),(R u57 Z2929 57)⟩,⟨(R Z4048 u78 78),Z7800,(R Z4048 u78 78),(R Z4048 u78 78)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4130 u27 27) u91 91),(R (R Z7807 u64 64) u128 128),(R u1 Z9 1)⟩,⟨(R u68 Z1004 68),(R Z4883 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z2081 u103 103),Z6078,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R u121 Z2938 121),(R (R Z7030 u64 64) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u1 Z180 1),(R (R (R Z4322 u27 27) u91 91) u102 102),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1176,(R (R Z5249 u102 102) u107 107),Z1176,Z1176⟩,⟨Z2407,Z6442,Z2407,Z2407⟩,⟨Z3237,(R (R Z7187 u64 64) u128 128),Z3237,Z3237⟩⟩,⟨⟨Z461,(R (R Z4520 u103 103) u107 107),Z461,Z461⟩,⟨Z1484,(R (R (R Z5457 u27 27) u91 91) u103 103),Z1484,Z1484⟩,⟨Z2634,(R (R Z6747 u64 64) u128 128),Z2634,Z2634⟩,⟨Z3620,(R (R Z7382 u64 64) u128 128),Z3620,Z3620⟩⟩,⟨⟨(R u15 Z712 15),Z4721,(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R u4 Z1828 4),(R (R Z5661 u102 102) u103 103),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2757 53),(R (R Z6900 u64 64) u128 128),(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3837,Z7554,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4178,Z7834,(R u65 Z29 65)⟩,⟨(R u117 Z1059 117),(R Z4903 u78 78),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2191,Z6162,Z2191,Z2191⟩,⟨(R u121 (R u106 Z2980 106) 121),Z7057,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨Z250,(R (R Z4356 u27 27) u91 91),Z250,Z250⟩,⟨Z1221,Z5293,Z1221,Z1221⟩,⟨Z2461,(R (R Z6598 u64 64) u128 128),Z2461,Z2461⟩,⟨Z3355,(R (R Z7237 u64 64) u128 128),Z3355,Z3355⟩⟩,⟨⟨(R (R (R Z545 u79 79) u91 91) u107 107),(R Z4552 u103 103),(R (R (R Z545 u79 79) u91 91) u107 107),(R (R (R Z545 u79 79) u91 91) u107 107)⟩,⟨(R u15 Z1569 15),(R (R Z5491 u27 27) u91 91),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2674,Z6779,Z2674,Z2674⟩,⟨Z3680,Z7423,Z3680,Z3680⟩⟩,⟨⟨(R u15 Z759 15),(R (R (R Z4769 u27 27) u78 78) u91 91),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u68 Z1864 68),(R (R Z5723 u103 103) u107 107),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2808 53),Z6926,(R u53 Z2808 53),(R u53 Z2808 53)⟩,⟨Z3881,(R (R Z7626 u64 64) u128 128),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4234,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z1102 u30 30),(R (R Z5100 u27 27) u91 91),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z2264 u42 42),Z6270,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R Z3073 u64 64),Z7080,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u4 Z339 4),Z4394,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1291,(R (R Z5352 u102 102) u103 103),Z1291,Z1291⟩,⟨Z2489,(R (R Z6669 u64 64) u128 128),Z2489,Z2489⟩,⟨Z3458,(R (R Z7289 u64 64) u128 128),Z3458,Z3458⟩⟩,⟨⟨(R u68 Z583 68),(R Z4620 u107 107),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R (R u96 Z1657 96) u128 128),(R (R Z5507 u27 27) u91 91),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2709,Z6823,Z2709,Z2709⟩,⟨Z3756,Z7463,Z3756,Z3756⟩⟩,⟨⟨Z879,(R (R (R Z4809 u27 27) u78 78) u91 91),Z879,Z879⟩,⟨Z1948,Z5848,Z1948,Z1948⟩,⟨Z2859,Z6957,Z2859,Z2859⟩,⟨(R (R (R Z3989 u27 27) u78 78) u91 91),(R (R Z7687 u64 64) u128 128),(R (R (R Z3989 u27 27) u78 78) u91 91),(R (R (R Z3989 u27 27) u78 78) u91 91)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4289,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1137,Z5201,Z1137,Z1137⟩,⟨(R (R u109 (R Z2342 u105 105) 109) u125 125),(R (R Z6346 u64 64) u128 128),(R (R u109 (R Z2342 u105 105) 109) u125 125),(R (R u109 (R Z2342 u105 105) 109) u125 125)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7154,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4489 u102 102),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R (R Z1415 u27 27) u32 32),(R (R (R Z5420 u27 27) u91 91) u103 103),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨Z2560,Z6722,Z2560,Z2560⟩,⟨Z3563,Z7337,Z3563,Z3563⟩⟩,⟨⟨Z659,Z4683,Z659,Z659⟩,⟨(R Z1761 u102 102),(R Z5556 u107 107),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u53 Z2736 53),(R (R Z6873 u64 64) u128 128),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3789,Z7484,Z3789,Z3789⟩⟩,⟨⟨(R Z967 u91 91),(R (R Z4846 u78 78) u102 102),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z2038,Z5994,Z2038,Z2038⟩,⟨(R Z2909 u128 128),Z7004,(R Z2909 u128 128),(R Z2909 u128 128)⟩,⟨(R Z4029 u78 78),Z7784,(R Z4029 u78 78),(R Z4029 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4141 u102 102),Z7818,(R u1 Z15 1)⟩,⟨(R u68 Z1012 68),(R Z4887 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u106 Z2175 106),(R (R Z6098 u64 64) u128 128),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u57 Z2947 57),(R (R Z7036 u64 64) u128 128),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z206 65),(R (R (R Z4333 u27 27) u91 91) u107 107),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1180,(R Z5256 u102 102),Z1180,Z1180⟩,⟨(R u15 Z2411 15),Z6470,(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨(R (R Z3258 u125 125) u128 128),Z7193,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z469,(R Z4530 u103 103),Z469,Z469⟩,⟨(R u96 (R u94 Z1527 94) 96),(R (R (R Z5462 u27 27) u91 91) u103 103),(R u96 (R u94 Z1527 94) 96),(R u96 (R u94 Z1527 94) 96)⟩,⟨Z2648,Z6760,Z2648,Z2648⟩,⟨Z3641,Z7389,Z3641,Z3641⟩⟩,⟨⟨(R u15 Z716 15),Z4730,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u4 Z1836 4),(R Z5689 u102 102),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2761 53),Z6904,(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3860,Z7567,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4186,Z7838,(R u65 Z33 65)⟩,⟨(R u117 Z1067 117),Z5066,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2198,Z6182,Z2198,Z2198⟩,⟨(R u57 Z3000 57),Z7064,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R (R Z276 u78 78) u102 102),(R (R Z4364 u27 27) u91 91),(R (R Z276 u78 78) u102 102),(R (R Z276 u78 78) u102 102)⟩,⟨(R u96 Z1226 96),Z5305,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2469,(R (R Z6626 u64 64) u128 128),Z2469,Z2469⟩,⟨Z3375,Z7260,Z3375,Z3375⟩⟩,⟨⟨(R u4 Z554 4),(R Z4598 u107 107),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u96 Z1588 96),(R (R Z5495 u27 27) u91 91),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2693,Z6786,Z2693,Z2693⟩,⟨Z3686,(R (R Z7433 u64 64) u128 128),Z3686,Z3686⟩⟩,⟨⟨(R u96 Z803 96),(R Z4779 u78 78),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1925,(R Z5736 u103 103),Z1925,Z1925⟩,⟨(R u53 Z2818 53),Z6932,(R u53 Z2818 53),(R u53 Z2818 53)⟩,⟨Z3885,(R (R Z7642 u64 64) u128 128),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4249,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u94 Z1113 94),(R (R Z5127 u102 102) u103 103),(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨(R u106 Z2279 106),Z6286,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3087,Z7109,Z3087,Z3087⟩⟩,⟨⟨(R u4 Z346 4),Z4405,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1313 u30 30),(R Z5366 u103 103),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2498,Z6682,Z2498,Z2498⟩,⟨Z3472,Z7296,Z3472,Z3472⟩⟩,⟨⟨(R u68 Z590 68),Z4658,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u65 Z1689 65),(R Z5527 u102 102),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2715,(R (R Z6838 u64 64) u128 128),Z2715,Z2715⟩,⟨Z3761,Z7470,Z3761,Z3761⟩⟩,⟨⟨Z905,(R (R Z4817 u78 78) u107 107),Z905,Z905⟩,⟨Z1984,Z5860,Z1984,Z1984⟩,⟨Z2882,Z6969,Z2882,Z2882⟩,⟨(R Z3994 u78 78),(R (R Z7717 u64 64) u128 128),(R Z3994 u78 78),(R Z3994 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4294,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1157,(R (R Z5208 u27 27) u91 91),Z1157,Z1157⟩,⟨(R (R u109 (R Z2347 u105 105) 109) u125 125),Z6370,(R (R u109 (R Z2347 u105 105) 109) u125 125),(R (R u109 (R Z2347 u105 105) 109) u125 125)⟩,⟨(R Z3179 u64 64),(R (R Z7166 u64 64) u128 128),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z387,(R Z4494 u102 102),Z387,Z387⟩,⟨(R u96 Z1433 96),(R (R Z5427 u27 27) u91 91),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2583,(R (R Z6730 u64 64) u128 128),Z2583,Z2583⟩,⟨Z3582,Z7350,Z3582,Z3582⟩⟩,⟨⟨Z667,Z4692,Z667,Z667⟩,⟨Z1782,Z5570,Z1782,Z1782⟩,⟨(R u117 Z2741 117),(R (R Z6882 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3803,Z7495,Z3803,Z3803⟩⟩,⟨⟨(R u4 Z973 4),(R (R Z4852 u78 78) u103 103),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2045,Z6014,Z2045,Z2045⟩,⟨(R u57 Z2916 57),(R (R Z7008 u64 64) u128 128),(R u57 Z2916 57),(R u57 Z2916 57)⟩,⟨(R Z4038 u78 78),(R (R Z7790 u64 64) u128 128),(R Z4038 u78 78),(R Z4038 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4154 u107 107),Z7823,(R u65 Z21 65)⟩,⟨Z1018,(R Z4891 u78 78),Z1018,Z1018⟩,⟨(R u106 Z2180 106),Z6110,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u57 Z2953 57),Z7044,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4342 u27 27) u91 91),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1198,(R Z5263 u103 103),Z1198,Z1198⟩,⟨(R u15 Z2421 15),(R (R Z6491 u64 64) u128 128),(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨(R Z3263 u125 125),Z7198,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4538 u103 103),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u96 (R u94 Z1537 94) 96),(R (R (R Z5476 u27 27) u91 91) u107 107),(R u96 (R u94 Z1537 94) 96),(R u96 (R u94 Z1537 94) 96)⟩,⟨Z2661,Z6768,Z2661,Z2661⟩,⟨Z3649,(R (R Z7397 u64 64) u128 128),Z3649,Z3649⟩⟩,⟨⟨(R u15 Z720 15),(R Z4754 u78 78),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R u68 Z1851 68),(R Z5694 u102 102),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2781 117),Z6912,(R u117 Z2781 117),(R u117 Z2781 117)⟩,⟨Z3873,Z7582,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4196 u27 27) u91 91),(R (R Z7845 u64 64) u128 128),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1082,(R (R Z5088 u27 27) u91 91),Z1082,Z1082⟩,⟨Z2210,Z6214,Z2210,Z2210⟩,⟨(R u57 Z3011 57),Z7068,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u15 Z296 15),(R (R Z4368 u27 27) u91 91),(R u15 Z296 15),(R u15 Z296 15)⟩,⟨(R u57 Z1242 57),(R (R Z5320 u27 27) u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2477 u64 64),Z6642,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3415,Z7272,Z3415,Z3415⟩⟩,⟨⟨(R u4 Z561 4),(R Z4605 u107 107),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u96 (R u94 Z1634 94) 96),(R (R Z5499 u27 27) u91 91),(R u96 (R u94 Z1634 94) 96),(R u96 (R u94 Z1634 94) 96)⟩,⟨Z2699,Z6790,Z2699,Z2699⟩,⟨Z3696,(R (R Z7443 u64 64) u128 128),Z3696,Z3696⟩⟩,⟨⟨(R u65 Z840 65),(R Z4798 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1933,(R Z5800 u107 107),Z1933,Z1933⟩,⟨(R u53 Z2822 53),Z6942,(R u53 Z2822 53),(R u53 Z2822 53)⟩,⟨Z3947,(R (R Z7659 u64 64) u128 128),Z3947,Z3947⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),(R (R Z4254 u27 27) u91 91),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u94 Z1120 94),(R Z5136 u102 102),(R u94 Z1120 94),(R u94 Z1120 94)⟩,⟨(R u106 Z2284 106),Z6302,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3094,Z7119,Z3094,Z3094⟩⟩,⟨⟨(R u4 Z353 4),Z4414,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u94 Z1320 94),Z5402,(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨(R Z2505 u128 128),Z6702,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3528,Z7304,Z3528,Z3528⟩⟩,⟨⟨(R u15 Z602 15),Z4670,(R u15 Z602 15),(R u15 Z602 15)⟩,⟨Z1712,(R Z5537 u103 103),Z1712,Z1712⟩,⟨(R u53 Z2721 53),Z6852,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3776,Z7474,Z3776,Z3776⟩⟩,⟨⟨Z914,(R Z4822 u78 78),Z914,Z914⟩,⟨Z2000,Z5954,Z2000,Z2000⟩,⟨Z2895,Z6979,Z2895,Z2895⟩,⟨(R (R Z4013 u78 78) u107 107),(R (R Z7729 u64 64) u128 128),(R (R Z4013 u78 78) u107 107),(R (R Z4013 u78 78) u107 107)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4303,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1162,(R (R Z5215 u27 27) u91 91),Z1162,Z1162⟩,⟨Z2364,Z6390,Z2364,Z2364⟩,⟨(R Z3183 u30 30),(R (R Z7172 u64 64) u128 128),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4501 u102 102),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1469 u30 30),(R (R (R (R Z5443 u27 27) u91 91) u102 102) u103 103),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2602,Z6737,Z2602,Z2602⟩,⟨Z3587,Z7364,Z3587,Z3587⟩⟩,⟨⟨(R Z677 u30 30),Z4699,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R Z1814 u103 103),Z5577,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u117 Z2747 117),Z6886,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3809,Z7510,Z3809,Z3809⟩⟩,⟨⟨(R u4 Z982 4),(R (R Z4857 u78 78) u103 103),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2055,Z6030,Z2055,Z2055⟩,⟨(R u57 Z2922 57),(R (R Z7015 u64 64) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩,⟨(R Z4042 u78 78),(R (R Z7795 u64 64) u128 128),(R Z4042 u78 78),(R Z4042 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4169,Z7827,(R u65 Z25 65)⟩,⟨(R u53 Z1038 53),(R Z4896 u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u106 (R Z2184 u105 105) 106),Z6146,(R u106 (R Z2184 u105 105) 106),(R u106 (R Z2184 u105 105) 106)⟩,⟨(R u121 (R u106 Z2975 106) 121),Z7050,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨Z225,(R (R Z4352 u27 27) u91 91),Z225,Z225⟩,⟨(R u96 Z1210 96),(R Z5280 u107 107),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2455,Z6514,Z2455,Z2455⟩,⟨Z3341,(R (R Z7226 u64 64) u128 128),Z3341,Z3341⟩⟩,⟨⟨(R Z517 u27 27),(R Z4546 u103 103),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u94 (R Z1551 u78 78) 94),(R (R (R Z5480 u27 27) u91 91) u107 107),(R u94 (R Z1551 u78 78) 94),(R u94 (R Z1551 u78 78) 94)⟩,⟨Z2666,Z6775,Z2666,Z2666⟩,⟨Z3674,Z7405,Z3674,Z3674⟩⟩,⟨⟨(R u15 Z724 15),(R Z4763 u78 78),(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R u68 Z1859 68),(R Z5704 u102 102),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2788 117),Z6917,(R u117 Z2788 117),(R u117 Z2788 117)⟩,⟨Z3877,Z7602,Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4212 u103 103),(R (R Z7851 u64 64) u128 128),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z1098 u30 30),(R (R Z5095 u27 27) u91 91),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2248,(R (R Z6230 u64 64) u128 128),Z2248,Z2248⟩,⟨(R u121 Z3036 121),Z7075,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R (R Z332 u79 79) u103 103),(R Z4378 u103 103),(R (R Z332 u79 79) u103 103),(R (R Z332 u79 79) u103 103)⟩,⟨(R u121 Z1279 121),(R (R Z5324 u27 27) u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2482,Z6654,Z2482,Z2482⟩,⟨Z3428,Z7280,Z3428,Z3428⟩⟩,⟨⟨(R u68 Z574 68),(R Z4612 u107 107),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u96 (R u94 Z1643 94) 96),(R (R Z5503 u27 27) u91 91),(R u96 (R u94 Z1643 94) 96),(R u96 (R u94 Z1643 94) 96)⟩,⟨Z2704,Z6802,Z2704,Z2704⟩,⟨Z3727,Z7458,Z3727,Z3727⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R (R Z4804 u27 27) u78 78) u91 91) u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1942,Z5838,Z1942,Z1942⟩,⟨(R u117 Z2843 117),Z6948,(R u117 Z2843 117),(R u117 Z2843 117)⟩,⟨(R Z3984 u78 78),(R (R Z7677 u64 64) u128 128),(R Z3984 u78 78),(R Z3984 u78 78)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4265 u102 102),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1130,Z5176,Z1130,Z1130⟩,⟨(R u109 Z2323 109),Z6330,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3101 u128 128),Z7140,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4478 u102 102) u107 107),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1328,Z5408,Z1328,Z1328⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6716,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3534,(R (R Z7319 u64 64) u128 128),Z3534,Z3534⟩⟩,⟨⟨Z653,Z4677,Z653,Z653⟩,⟨(R Z1738 u42 42),(R Z5541 u103 103),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u53 Z2726 53),Z6865,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3783,(R (R Z7478 u64 64) u128 128),Z3783,Z3783⟩⟩,⟨⟨Z924,(R (R Z4842 u78 78) u102 102),Z924,Z924⟩,⟨Z2030,Z5970,Z2030,Z2030⟩,⟨Z2904,Z6990,Z2904,Z2904⟩,⟨(R Z4023 u78 78),Z7773,(R Z4023 u78 78),(R Z4023 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4310,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1169,(R (R Z5219 u27 27) u91 91),Z1169,Z1169⟩,⟨(R u109 (R u106 Z2380 106) 109),Z6422,(R u109 (R u106 Z2380 106) 109),(R u109 (R u106 Z2380 106) 109)⟩,⟨(R Z3232 u64 64),Z7181,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4509 u102 102),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u94 Z1474 94),(R (R (R Z5450 u27 27) u91 91) u102 102),(R u94 Z1474 94),(R u94 Z1474 94)⟩,⟨Z2610,Z6743,Z2610,Z2610⟩,⟨Z3594,Z7368,Z3594,Z3594⟩⟩,⟨⟨(R u15 Z708 15),Z4714,(R u15 Z708 15),(R u15 Z708 15)⟩,⟨Z1818,Z5584,Z1818,Z1818⟩,⟨Z2753,Z6895,Z2753,Z2753⟩,⟨Z3828,Z7535,Z3828,Z3828⟩⟩,⟨⟨(R u4 Z989 4),(R (R Z4872 u78 78) u107 107),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R (R Z2077 u102 102) u103 103),Z6054,(R (R Z2077 u102 102) u103 103),(R (R Z2077 u102 102) u103 103)⟩,⟨(R u121 Z2930 121),Z7023,(R u121 Z2930 121),(R u121 Z2930 121)⟩,⟨Z4122,(R (R Z7802 u64 64) u128 128),Z4122,Z4122⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4132 u27 27) u91 91),Z7810,(R u1 Z11 1)⟩,⟨(R u68 Z1006 68),(R Z4884 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z2082 u102 102),Z6082,(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R u121 Z2943 121),Z7031,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u1 Z181 1),(R (R (R Z4325 u27 27) u91 91) u103 103),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1177,(R Z5251 u102 102),Z1177,Z1177⟩,⟨(R u15 Z2408 15),(R (R Z6446 u64 64) u128 128),(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨Z3254,Z7188,Z3254,Z3254⟩⟩,⟨⟨(R Z462 u42 42),(R Z4526 u103 103),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1485,(R (R (R Z5458 u27 27) u91 91) u103 103),Z1485,Z1485⟩,⟨Z2639,Z6748,Z2639,Z2639⟩,⟨Z3629,Z7384,Z3629,Z3629⟩⟩,⟨⟨(R u15 Z713 15),Z4722,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u4 Z1831 4),(R (R Z5662 u102 102) u103 103),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2758 53),Z6901,(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3854,(R (R Z7556 u64 64) u128 128),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4181,Z7835,(R u65 Z30 65)⟩,⟨(R u117 Z1062 117),(R (R Z5058 u27 27) u91 91),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2193,(R (R Z6166 u64 64) u128 128),Z2193,Z2193⟩,⟨(R u121 Z2981 121),Z7059,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z251,(R (R Z4358 u27 27) u91 91),Z251,Z251⟩,⟨(R u96 Z1222 96),Z5294,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2463,Z6602,Z2463,Z2463⟩,⟨Z3357,Z7243,Z3357,Z3357⟩⟩,⟨⟨Z546,(R Z4594 u107 107),Z546,Z546⟩,⟨(R u15 Z1573 15),(R (R Z5492 u27 27) u91 91),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2677,Z6781,Z2677,Z2677⟩,⟨Z3682,Z7425,Z3682,Z3682⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4772 u78 78) u102 102),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u53 Z1874 53),(R (R Z5724 u103 103) u107 107),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2809 53),Z6927,(R u53 Z2809 53),(R u53 Z2809 53)⟩,⟨Z3882,(R (R Z7632 u64 64) u128 128),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4237,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1103,(R (R Z5101 u27 27) u91 91),Z1103,Z1103⟩,⟨(R Z2266 u42 42),Z6274,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R Z3074 u64 64),(R (R Z7081 u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u4 Z340 4),Z4397,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1302,(R Z5356 u102 102),Z1302,Z1302⟩,⟨Z2491,(R (R Z6670 u64 64) u128 128),Z2491,Z2491⟩,⟨Z3465,(R (R Z7291 u64 64) u128 128),Z3465,Z3465⟩⟩,⟨⟨(R u68 Z586 68),Z4650,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1659,(R (R Z5508 u27 27) u91 91),Z1659,Z1659⟩,⟨Z2710,Z6825,Z2710,Z2710⟩,⟨Z3758,Z7464,Z3758,Z3758⟩⟩,⟨⟨Z882,(R (R (R Z4810 u27 27) u78 78) u91 91),Z882,Z882⟩,⟨Z1949,Z5852,Z1949,Z1949⟩,⟨Z2878,(R (R Z6958 u64 64) u128 128),Z2878,Z2878⟩,⟨(R (R (R Z3990 u27 27) u78 78) u91 91),Z7701,(R (R (R Z3990 u27 27) u78 78) u91 91),(R (R (R Z3990 u27 27) u78 78) u91 91)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4290,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1146,Z5202,Z1146,Z1146⟩,⟨(R (R u109 (R Z2344 u105 105) 109) u125 125),Z6350,(R (R u109 (R Z2344 u105 105) 109) u125 125),(R (R u109 (R Z2344 u105 105) 109) u125 125)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7157 u64 64) u128 128),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4490 u102 102),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R Z1418 u27 27),(R (R (R Z5422 u27 27) u91 91) u107 107),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2576,Z6724,Z2576,Z2576⟩,⟨Z3566,Z7340,Z3566,Z3566⟩⟩,⟨⟨Z661,Z4685,Z661,Z661⟩,⟨Z1765,(R Z5557 u107 107),Z1765,Z1765⟩,⟨(R u117 Z2737 117),(R (R Z6877 u64 64) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3791,(R (R Z7485 u64 64) u128 128),Z3791,Z3791⟩⟩,⟨⟨(R Z968 u91 91),(R (R Z4847 u78 78) u102 102),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z2039,Z6002,Z2039,Z2039⟩,⟨(R Z2910 u128 128),Z7005,(R Z2910 u128 128),(R Z2910 u128 128)⟩,⟨(R Z4032 u78 78),(R (R Z7786 u64 64) u128 128),(R Z4032 u78 78),(R Z4032 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4142 u102 102),Z7819,(R u1 Z16 1)⟩,⟨(R u68 Z1013 68),(R Z4888 u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u106 Z2176 106),(R (R Z6099 u64 64) u128 128),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u57 Z2948 57),Z7037,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u65 Z207 65),(R (R (R Z4334 u27 27) u91 91) u107 107),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1182,(R (R Z5259 u103 103) u107 107),Z1182,Z1182⟩,⟨Z2418,Z6474,Z2418,Z2418⟩,⟨(R (R Z3259 u125 125) u128 128),Z7195,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u106 Z470 106),(R Z4533 u103 103),(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R u96 (R u94 Z1528 94) 96),(R (R (R Z5463 u27 27) u91 91) u103 103),(R u96 (R u94 Z1528 94) 96),(R u96 (R u94 Z1528 94) 96)⟩,⟨Z2649,Z6761,Z2649,Z2649⟩,⟨Z3644,(R (R Z7391 u64 64) u128 128),Z3644,Z3644⟩⟩,⟨⟨(R u15 Z717 15),Z4732,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u4 Z1837 4),(R Z5691 u102 102),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2762 53),Z6905,(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3861,Z7575,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4190,(R (R Z7839 u64 64) u128 128),(R u65 Z34 65)⟩,⟨(R u117 Z1069 117),Z5071,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2204,Z6190,Z2204,Z2204⟩,⟨(R u57 Z3001 57),Z7065,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R (R Z279 u78 78) u102 102),(R (R Z4365 u27 27) u91 91),(R (R Z279 u78 78) u102 102),(R (R Z279 u78 78) u102 102)⟩,⟨(R u96 Z1228 96),Z5306,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2472,Z6630,Z2472,Z2472⟩,⟨Z3376,Z7261,Z3376,Z3376⟩⟩,⟨⟨(R u4 Z555 4),(R Z4600 u107 107),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1594,(R (R Z5496 u27 27) u91 91),Z1594,Z1594⟩,⟨Z2694,Z6787,Z2694,Z2694⟩,⟨Z3690,Z7435,Z3690,Z3690⟩⟩,⟨⟨(R u96 Z804 96),(R (R (R Z4784 u27 27) u78 78) u91 91),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1926,(R Z5737 u103 103),Z1926,Z1926⟩,⟨(R u53 Z2819 53),Z6934,(R u53 Z2819 53),(R u53 Z2819 53)⟩,⟨Z3907,Z7654,Z3907,Z3907⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4250,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1115,(R (R Z5129 u102 102) u107 107),Z1115,Z1115⟩,⟨(R u106 Z2280 106),(R (R Z6290 u64 64) u128 128),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3088,Z7112,Z3088,Z3088⟩⟩,⟨⟨(R u4 Z347 4),Z4406,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u94 Z1315 94),(R Z5369 u103 103),(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨(R Z2501 u128 128),(R (R Z6686 u64 64) u128 128),(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3489,Z7298,Z3489,Z3489⟩⟩,⟨⟨(R u68 Z592 68),Z4665,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u65 Z1692 65),(R Z5528 u102 102),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2716,Z6848,Z2716,Z2716⟩,⟨Z3762,Z7471,Z3762,Z3762⟩⟩,⟨⟨Z908,(R Z4819 u78 78),Z908,Z908⟩,⟨Z1986,Z5864,Z1986,Z1986⟩,⟨(R Z2883 u64 64),(R (R Z6970 u64 64) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩,⟨(R (R Z4004 u78 78) u102 102),Z7720,(R (R Z4004 u78 78) u102 102),(R (R Z4004 u78 78) u102 102)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4297,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1158,(R (R (R Z5210 u27 27) u91 91) u102 102),Z1158,Z1158⟩,⟨Z2348,Z6374,Z2348,Z2348⟩,⟨(R (R Z3180 u30 30) u64 64),Z7167,(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4496 u102 102),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u96 Z1438 96),(R (R Z5428 u27 27) u91 91),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2585,Z6733,Z2585,Z2585⟩,⟨Z3583,(R (R Z7352 u64 64) u128 128),Z3583,Z3583⟩⟩,⟨⟨Z670,Z4693,Z670,Z670⟩,⟨Z1787,Z5571,Z1787,Z1787⟩,⟨(R u117 Z2742 117),(R (R Z6883 u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3805,(R (R Z7500 u64 64) u128 128),Z3805,Z3805⟩⟩,⟨⟨(R u4 Z976 4),(R (R Z4853 u78 78) u103 103),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2047,Z6018,Z2047,Z2047⟩,⟨(R u57 Z2917 57),Z7009,(R u57 Z2917 57),(R u57 Z2917 57)⟩,⟨(R Z4039 u78 78),Z7791,(R Z4039 u78 78),(R Z4039 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4162,Z7824,(R u65 Z22 65)⟩,⟨Z1023,(R Z4893 u78 78),Z1023,Z1023⟩,⟨(R u106 Z2181 106),Z6114,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u57 Z2955 57),Z7046,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4344 u27 27) u91 91),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R Z1203 u32 32),(R Z5266 u103 103),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u109 Z2430 109),Z6498,(R u109 Z2430 109),(R u109 Z2430 109)⟩,⟨Z3317,Z7199,Z3317,Z3317⟩⟩,⟨⟨Z493,(R Z4541 u103 103),Z493,Z493⟩,⟨(R u96 (R u94 Z1539 94) 96),(R (R (R Z5477 u27 27) u91 91) u107 107),(R u96 (R u94 Z1539 94) 96),(R u96 (R u94 Z1539 94) 96)⟩,⟨Z2662,Z6770,Z2662,Z2662⟩,⟨Z3651,Z7398,Z3651,Z3651⟩⟩,⟨⟨(R u15 Z721 15),(R (R Z4756 u78 78) u102 102),(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R u68 Z1853 68),(R Z5695 u102 102),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2783 117),Z6913,(R u117 Z2783 117),(R u117 Z2783 117)⟩,⟨Z3874,Z7586,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4198,(R (R Z7847 u64 64) u128 128),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1088,(R (R (R Z5090 u27 27) u91 91) u102 102),Z1088,Z1088⟩,⟨Z2214,Z6218,Z2214,Z2214⟩,⟨(R u57 Z3013 57),Z7070,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u15 Z301 15),(R Z4373 u102 102),(R u15 Z301 15),(R u15 Z301 15)⟩,⟨(R u121 Z1268 121),(R (R Z5321 u27 27) u91 91),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2478 u64 64),Z6646,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3417,Z7275,Z3417,Z3417⟩⟩,⟨⟨(R u4 Z563 4),(R Z4608 u107 107),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u96 (R u94 Z1635 94) 96),(R (R Z5500 u27 27) u91 91),(R u96 (R u94 Z1635 94) 96),(R u96 (R u94 Z1635 94) 96)⟩,⟨Z2700,Z6791,Z2700,Z2700⟩,⟨Z3719,Z7455,Z3719,Z3719⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4799 u27 27) u78 78) u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1935,(R Z5801 u107 107),Z1935,Z1935⟩,⟨(R u117 Z2833 117),Z6943,(R u117 Z2833 117),(R u117 Z2833 117)⟩,⟨Z3970,Z7661,Z3970,Z3970⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),(R (R Z4256 u27 27) u91 91),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u94 Z1122 94),(R Z5137 u102 102),(R u94 Z1122 94),(R u94 Z1122 94)⟩,⟨Z2285,Z6306,Z2285,Z2285⟩,⟨Z3098,Z7123,Z3098,Z3098⟩⟩,⟨⟨(R u68 Z361 68),Z4418,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1322,Z5403,Z1322,Z1322⟩,⟨(R Z2506 u128 128),(R (R Z6706 u64 64) u128 128),(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3530,Z7305,Z3530,Z3530⟩⟩,⟨⟨(R u109 Z644 109),Z4672,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1724,(R Z5538 u103 103),Z1724,Z1724⟩,⟨(R u53 Z2722 53),Z6853,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3778,Z7475,Z3778,Z3778⟩⟩,⟨⟨Z915,(R Z4823 u78 78),Z915,Z915⟩,⟨Z2001,Z5958,Z2001,Z2001⟩,⟨Z2897,Z6980,Z2897,Z2897⟩,⟨(R (R Z4016 u78 78) u107 107),(R (R Z7731 u64 64) u128 128),(R (R Z4016 u78 78) u107 107),(R (R Z4016 u78 78) u107 107)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4305,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1163,(R (R Z5216 u27 27) u91 91),Z1163,Z1163⟩,⟨Z2368,Z6394,Z2368,Z2368⟩,⟨(R u94 Z3204 94),Z7173,(R u94 Z3204 94),(R u94 Z3204 94)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4502 u102 102),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1470 u30 30),(R (R (R (R Z5445 u27 27) u91 91) u102 102) u107 107),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2607,Z6739,Z2607,Z2607⟩,⟨Z3589,Z7365,Z3589,Z3589⟩⟩,⟨⟨(R Z678 u30 30),Z4701,(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R Z1815 u107 107),Z5579,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u117 Z2748 117),Z6887,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3823,(R (R Z7511 u64 64) u128 128),Z3823,Z3823⟩⟩,⟨⟨(R u4 Z984 4),(R (R Z4858 u78 78) u103 103),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2056,Z6034,Z2056,Z2056⟩,⟨(R u57 Z2926 57),Z7018,(R u57 Z2926 57),(R u57 Z2926 57)⟩,⟨(R Z4044 u78 78),(R (R Z7796 u64 64) u128 128),(R Z4044 u78 78),(R Z4044 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4170,(R (R Z7829 u64 64) u128 128),(R u65 Z26 65)⟩,⟨(R u117 Z1053 117),(R Z4897 u78 78),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u106 (R Z2185 u105 105) 106),Z6150,(R u106 (R Z2185 u105 105) 106),(R u106 (R Z2185 u105 105) 106)⟩,⟨(R u121 Z2976 121),(R (R Z7052 u64 64) u128 128),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z228,(R (R Z4353 u27 27) u91 91),Z228,Z228⟩,⟨Z1212,(R Z5282 u107 107),Z1212,Z1212⟩,⟨Z2456,Z6518,Z2456,Z2456⟩,⟨Z3351,Z7229,Z3351,Z3351⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R Z4548 u103 103),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1553,(R (R Z5488 u27 27) u91 91),Z1553,Z1553⟩,⟨Z2667,Z6776,Z2667,Z2667⟩,⟨Z3675,(R (R Z7410 u64 64) u128 128),Z3675,Z3675⟩⟩,⟨⟨(R u15 Z725 15),(R Z4764 u78 78),(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R u68 Z1860 68),(R (R Z5718 u103 103) u107 107),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R Z2805 u102 102),Z6919,(R Z2805 u102 102),(R Z2805 u102 102)⟩,⟨Z3878,(R (R Z7604 u64 64) u128 128),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4220 u107 107),(R (R Z7852 u64 64) u128 128),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1099,(R (R Z5096 u27 27) u91 91),Z1099,Z1099⟩,⟨Z2249,Z6234,Z2249,Z2249⟩,⟨(R (R Z3050 u91 91) u107 107),Z7076,(R (R Z3050 u91 91) u107 107),(R (R Z3050 u91 91) u107 107)⟩⟩,⟨⟨(R (R Z333 u79 79) u103 103),(R Z4385 u107 107),(R (R Z333 u79 79) u103 103),(R (R Z333 u79 79) u103 103)⟩,⟨(R u121 Z1280 121),(R (R Z5326 u27 27) u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2484,Z6658,Z2484,Z2484⟩,⟨Z3430,(R (R Z7282 u64 64) u128 128),Z3430,Z3430⟩⟩,⟨⟨(R u68 Z577 68),(R Z4616 u107 107),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u96 (R u94 Z1644 94) 96),(R (R Z5504 u27 27) u91 91),(R u96 (R u94 Z1644 94) 96),(R u96 (R u94 Z1644 94) 96)⟩,⟨Z2705,(R (R Z6805 u64 64) u128 128),Z2705,Z2705⟩,⟨Z3729,(R (R Z7460 u64 64) u128 128),Z3729,Z3729⟩⟩,⟨⟨Z859,(R (R (R Z4806 u27 27) u78 78) u91 91),Z859,Z859⟩,⟨Z1945,Z5839,Z1945,Z1945⟩,⟨(R u117 Z2845 117),Z6951,(R u117 Z2845 117),(R u117 Z2845 117)⟩,⟨(R Z3985 u78 78),(R (R Z7681 u64 64) u128 128),(R Z3985 u78 78),(R Z3985 u78 78)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4266 u102 102),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1132,(R (R Z5193 u27 27) u91 91),Z1132,Z1132⟩,⟨(R u109 Z2325 109),Z6334,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3102,Z7141,Z3102,Z3102⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4480 u102 102) u107 107),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u94 Z1331 94),Z5409,(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6717,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3540,Z7323,Z3540,Z3540⟩⟩,⟨⟨Z654,Z4678,Z654,Z654⟩,⟨Z1741,(R Z5552 u107 107),Z1741,Z1741⟩,⟨(R u53 Z2729 53),Z6866,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3784,Z7480,Z3784,Z3784⟩⟩,⟨⟨(R Z941 u27 27),(R (R Z4843 u78 78) u102 102),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z2032,Z5974,Z2032,Z2032⟩,⟨(R Z2906 u128 128),(R (R Z6991 u64 64) u128 128),(R Z2906 u128 128),(R Z2906 u128 128)⟩,⟨(R Z4025 u78 78),Z7779,(R Z4025 u78 78),(R Z4025 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z4314 u27 27) u91 91),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1172,(R (R Z5220 u27 27) u91 91),Z1172,Z1172⟩,⟨(R u106 Z2386 106),Z6425,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R Z3233 u64 64),Z7182,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z436 u105 105),(R Z4510 u102 102),(R Z436 u105 105),(R Z436 u105 105)⟩,⟨(R u94 Z1476 94),(R (R (R Z5451 u27 27) u91 91) u102 102),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2611,Z6744,Z2611,Z2611⟩,⟨Z3595,(R (R Z7369 u64 64) u128 128),Z3595,Z3595⟩⟩,⟨⟨(R u15 Z709 15),Z4716,(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R u4 Z1822 4),(R (R Z5656 u102 102) u103 103),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2754 53),Z6897,(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3829,(R (R Z7538 u64 64) u128 128),Z3829,Z3829⟩⟩,⟨⟨(R u4 Z990 4),(R (R Z4873 u78 78) u107 107),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R (R Z2078 u102 102) u103 103),Z6074,(R (R Z2078 u102 102) u103 103),(R (R Z2078 u102 102) u103 103)⟩,⟨(R u121 Z2932 121),Z7024,(R u121 Z2932 121),(R u121 Z2932 121)⟩,⟨Z4125,Z7803,Z4125,Z4125⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28038 ok28038)
