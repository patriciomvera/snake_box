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
private def s38758 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3391845) (lf 8191029990041315360788) (lf 90119)) (node (lf 127005338427555) (lf 139647037456462) (lf 7674728336952530599984) (lf 127005338427555)) (node (lf 15638012101) (lf 8855446057362144362542) (lf 15638012101) (lf 15638012101)) (node (lf 7315693645) (lf 1044959918455324698) (lf 7315693645) (lf 7315693645))) (node (node (lf 1646761) (lf 95666437472284) (lf 6125039690877872898070) (lf 1646761)) (node (lf 1433647) (lf 1135043454599921784) (lf 118761215164496) (lf 1433647)) (node (lf 14832672917) (lf 102260353384506) (lf 14832672917) (lf 14832672917)) (node (lf 135256306630834) (lf 1022438076188426328) (lf 135256306630834) (lf 135256306630834))) (node (node (lf 12013707411) (lf 1116987274514333740) (lf 7010555466210603302938) (lf 12013707411)) (node (lf 12416622771) (lf 136347495546908) (lf 12416622771) (lf 12416622771)) (node (lf 69825364418639) (lf 136347495612494) (lf 69825364418639) (lf 69825364418639)) (node (lf 14093884496544902529086) (lf 7231862344203410636812) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10478164980977407000588) (lf 102260353220613) (lf 8117504229121800667168) (lf 10478164980977407000588)) (node (lf 8523341871) (lf 1080958476085739564) (lf 8523341871) (lf 8523341871)) (node (lf 108203214782563297027211302) (lf 1022398488668962828) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3375413) (lf 7674539167076483022862) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1204363) (lf 3457387) (lf 7305631310497920057364) (lf 1204363)) (node (lf 7046897705) (lf 138547391594582) (lf 8191291218610912624696) (lf 7046897705)) (node (lf 100344827939109294114947140) (lf 8264979113515059462196) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7584210991) (lf 1022413883442593828) (lf 7584210991) (lf 7584210991))) (node (node (lf 7453250302387237781643) (lf 5771591687) (lf 8117315072439892623382) (lf 7453250302387237781643)) (node (lf 105015240155279) (lf 1144008871808172060) (lf 105015240155279) (lf 105015240155279)) (node (lf 103367511432038939215151174) (lf 9298167921729048674362) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2007221) (lf 8117206980551277395980) (lf 2007221) (lf 2007221))) (node (node (lf 1237015) (lf 95666571952174) (lf 107762474844186) (lf 1237015)) (node (lf 11437512784544570687510) (lf 1035953265466703900) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 53332287299617) (lf 1035951066443415638) (lf 53332287299617) (lf 53332287299617)) (node (lf 3449251) (lf 101164465455116) (lf 3449251) (lf 3449251))) (node (node (lf 6375563279) (lf 1144016568860000314) (lf 8560036937906308562980) (lf 6375563279)) (node (lf 1450145) (lf 9150611975841031946284) (lf 1450145) (lf 1450145)) (node (lf 66528037642281) (lf 1022399588314824718) (lf 66528037642281) (lf 66528037642281)) (node (lf 3359035) (lf 8560027918612425900046) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1105927) (lf 3408249) (lf 7969822183543728963604) (lf 1105927)) (node (lf 3959775243) (lf 1135030260460388448) (lf 8191327250706466537534) (lf 3959775243)) (node (lf 100949364644899552838074382) (lf 1116991671688085556) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 13577312605488510992432) (lf 15235072038) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 79174434898054) (lf 136348502523932) (lf 8117423158830949711894) (lf 79174434898054)) (node (lf 62125695672361) (lf 98961818288156) (lf 62125695672361) (lf 62125695672361)) (node (lf 16711950553) (lf 125351037091916) (lf 16711950553) (lf 16711950553)) (node (lf 2039929) (lf 5682272791614206427148) (lf 2039929) (lf 2039929))) (node (node (lf 3825475609) (lf 837768490630152197) (lf 90170691190816) (lf 3825475609)) (node (lf 1531963) (lf 783720898397323308) (lf 1531963) (lf 1531963)) (node (lf 1013431976714764496) (lf 8486529217773582450784) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3277077) (lf 8191345237617185357836) (lf 3277077) (lf 3277077))) (node (node (lf 6509830161) (lf 126452897726540) (lf 120957285662756) (lf 6509830161)) (node (lf 15369543875) (lf 837765193303277614) (lf 15369543875) (lf 15369543875)) (node (lf 9150666052579048063144) (lf 1022421578950361108) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3375437) (lf 101164599672846) (lf 3375437) (lf 3375437)))) (node (node (node (lf 598033) (lf 3408255) (lf 8191345242015231868948) (lf 598033)) (node (lf 11068532859376786292772) (lf 1080990361923141637) (lf 127556503011396) (lf 11068532859376786292772)) (node (lf 132506252353737) (lf 9371981916323250487348) (lf 132506252353737) (lf 132506252353737)) (node (lf 974965) (lf 15235268670) (lf 974965) (lf 974965))) (node (node (lf 10805715087) (lf 94566926090284) (lf 122055857782806) (lf 10805715087)) (node (lf 1466419) (lf 1135009369000722460) (lf 1466419) (lf 1466419)) (node (lf 1810525) (lf 1135030259721961548) (lf 1810525) (lf 1810525)) (node (lf 9187586568371679461560) (lf 8191048000041778364428) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 3959644171) (lf 1080962874132037637) (lf 7674701306558673305632) (lf 3959644171)) (node (lf 2072763) (lf 8486340038001930223660) (lf 2072763) (lf 2072763)) (node (lf 107598678076773038304280644) (lf 9371981942711529554020) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3309863) (lf 6051207674188580175886) (lf 3309863) (lf 3309863))) (node (node (lf 55528894308389) (lf 125351037091845) (lf 8117423167627042734118) (lf 55528894308389)) (node (lf 4899528773) (lf 1144009971320061998) (lf 4899528773) (lf 4899528773)) (node (lf 1941731) (lf 1022435872735952918) (lf 1941731) (lf 1941731)) (node (lf 3473751) (lf 8191291195521168441358) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 548875) (lf 3539301) (lf 6789095454835348815892) (lf 548875)) (node (lf 1035923583082487942) (lf 125353251864662) (lf 114361021104176) (lf 1035923583082487942)) (node (lf 1663051) (lf 9298185929530488422446) (lf 1663051) (lf 1663051)) (node (lf 7315497005) (lf 1022413883174158368) (lf 7315497005) (lf 7315497005))) (node (node (lf 2885787659) (lf 98965106622492) (lf 7305631311597431685142) (lf 2885787659)) (node (lf 26941189316623) (lf 1144052852877934716) (lf 127557308317776) (lf 26941189316623)) (node (lf 120960776175764) (lf 1116994970222968890) (lf 120960776175764) (lf 120960776175764)) (node (lf 8121131061) (lf 1044959922884509788) (lf 8121131061) (lf 8121131061))) (node (node (lf 801725406134829203) (lf 1135001673158066220) (lf 7010591495007622332442) (lf 801725406134829203)) (node (lf 99517816152213) (lf 125351037157404) (lf 99517816152213) (lf 99517816152213)) (node (lf 17114603743) (lf 1035951066443415630) (lf 17114603743) (lf 17114603743)) (node (lf 140204310388959) (lf 7010510422517748121612) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 4228128795) (lf 1026922976333217797) (lf 8117540257918819696672) (lf 4228128795)) (node (lf 17114325179) (lf 1026915279752052780) (lf 17114325179) (lf 17114325179)) (node (lf 128108608413863) (lf 1022407284762116108) (lf 128108608413863) (lf 128108608413863)) (node (lf 3359031) (lf 84671925010446) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1597587) (lf 3375473) (lf 8560009907512451268628) (lf 1597587)) (node (lf 15637749927) (lf 139647037456470) (lf 122058139484216) (lf 15637749927)) (node (lf 100344827939107644646129676) (lf 9297996781644673400884) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8523735119) (lf 1022431475628900388) (lf 8523735119) (lf 8523735119))) (node (node (lf 81000833945388945089052676) (lf 123151744991239) (lf 7010555464011580047382) (lf 81000833945388945089052676)) (node (lf 105015105872015) (lf 95662746484764) (lf 105015105872015) (lf 105015105872015)) (node (lf 1777753) (lf 9371972912422530613306) (lf 1777753) (lf 1777753)) (node (lf 8121147479) (lf 5903624713299868942348) (lf 8121147479) (lf 8121147479))) (node (node (lf 83573018345606) (lf 1008901982968873006) (lf 114359544709146) (lf 83573018345606)) (node (lf 1515577) (lf 1144039658134208540) (lf 1515577) (lf 1515577)) (node (lf 12986944728738600452128) (lf 1144037459110920278) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3383707) (lf 8117423153333391573004) (lf 3383707) (lf 3383707))) (node (node (lf 6375858199) (lf 5771984901) (lf 8560081973902582349860) (lf 6375858199)) (node (lf 5033746499) (lf 9150666019036560490540) (lf 5033746499) (lf 5033746499)) (node (lf 136904835916005) (lf 1022413881966198798) (lf 136904835916005) (lf 136904835916005)) (node (lf 3506491) (lf 8117315068041846112270) (lf 3506491) (lf 3506491)))) (node (node (node (lf 581639) (lf 3506553) (lf 7969849205141493235732) (lf 581639)) (node (lf 11611234443) (lf 1035953267547095140) (lf 120959030493246) (lf 11611234443)) (node (lf 62127843434573) (lf 1116991671688151092) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507192074417) (lf 1022435874480783408) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1187857) (lf 138547525812252) (lf 8117459187627968741398) (lf 1187857)) (node (lf 11216124826914660876304) (lf 1080962874132037660) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 136904298930377) (lf 138546787237964) (lf 136904298930377) (lf 136904298930377)) (node (lf 13872496543863466033208) (lf 7010438364923710062604) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 10805780631) (lf 98964972601396) (lf 7674593220167616217120) (lf 10805780631)) (node (lf 11585104749883086422042) (lf 9297942734051098345516) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1013431976446263456) (lf 9371972933313251541088) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3522845) (lf 5534689832924518449166) (lf 3522845) (lf 3522845))) (node (node (lf 123156108083344) (lf 136348368306252) (lf 8117360117232259432486) (lf 123156108083344)) (node (lf 56630151028807) (lf 8412553062806469427246) (lf 56630151028807) (lf 56630151028807)) (node (lf 9150666052578913616040) (lf 1022438071625023508) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3490125) (lf 8117423154432903200782) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1253511) (lf 3539327) (lf 5903651740395191353366) (lf 1253511)) (node (lf 11068532859376786243596) (lf 1135033558861054054) (lf 114362497499206) (lf 11068532859376786243596)) (node (lf 131955422724240) (lf 9298276004821570879540) (lf 131955422724240) (lf 131955422724240)) (node (lf 974947) (lf 1022431477910601798) (lf 974947) (lf 974947))) (node (node (lf 11879456909) (lf 94566926172204) (lf 6789122479731647971354) (lf 11879456909)) (node (lf 12550840499) (lf 123151745384476) (lf 12550840499) (lf 12550840499)) (node (lf 68725718491165) (lf 1117018059967332428) (lf 68725718491165) (lf 68725718491165)) (node (lf 1040507) (lf 6493974566855176880140) (lf 1040507) (lf 1040507))) (node (node (lf 18143888236565) (lf 1116991671687872519) (lf 104464342564896) (lf 18143888236565)) (node (lf 2072757) (lf 94563235102764) (lf 2072757) (lf 2072757)) (node (lf 130307766132933) (lf 9372063007504822370404) (lf 130307766132933) (lf 130307766132933)) (node (lf 3506477) (lf 7010438366023221690382) (lf 3506477) (lf 3506477))) (node (node (lf 125905692598437) (lf 126452897726542) (lf 107763280150566) (lf 125905692598437)) (node (lf 5436416069) (lf 1035923578652573742) (lf 5436416069) (lf 5436416069)) (node (lf 1958091) (lf 15234940950) (lf 1958091) (lf 1958091)) (node (lf 3227993) (lf 8191345238716696985614) (lf 3227993) (lf 3227993))))) (node (node (node (node (lf 1138821) (lf 3457383) (lf 8117261028144852451348) (lf 1138821)) (node (lf 3288670247) (lf 126452897726550) (lf 127555160834096) (lf 3288670247)) (node (lf 51132727140427) (lf 9371981913024715604014) (lf 51132727140427) (lf 51132727140427)) (node (lf 16980484325) (lf 1022425977802244128) (lf 16980484325) (lf 16980484325))) (node (node (lf 10403029131) (lf 102263641554972) (lf 8191075027137100775446) (lf 10403029131)) (node (lf 91277957943850287122169894) (lf 94563234840604) (lf 127557845188696) (lf 91277957943850287122169894)) (node (lf 48934106587207) (lf 1035930175722405946) (lf 48934106587207) (lf 48934106587207)) (node (lf 16980582645) (lf 15571116136) (lf 16980582645) (lf 16980582645))) (node (node (lf 10182728842672787832836) (lf 810743593928343557) (lf 7231979445490303877146) (lf 10182728842672787832836)) (node (lf 12148056213) (lf 138546787303452) (lf 12148056213) (lf 12148056213)) (node (lf 53332690051153) (lf 1144037459110920270) (lf 53332690051153) (lf 53332690051153)) (node (lf 140204243271870) (lf 6789194529629104635916) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 6375612439) (lf 1080966174076698682) (lf 8560280130087163756576) (lf 6375612439)) (node (lf 1564857) (lf 1135001672419557420) (lf 1564857) (lf 1564857)) (node (lf 8781695141208057757862) (lf 1022425976460066828) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3506487) (lf 7010483402019495477262) (lf 3506487) (lf 3506487)))) (node (node (node (lf 106501) (lf 3482023) (lf 7010510426915794632724) (lf 106501)) (node (lf 12416589993) (lf 1035951066443415557) (lf 7674737351848366751806) (lf 12416589993)) (node (lf 44535523106831) (lf 1008905279020564532) (lf 44535523106831) (lf 44535523106831)) (node (lf 17114734831) (lf 15235055652) (lf 17114734831) (lf 17114734831))) (node (node (lf 94567463469188) (lf 125353386082332) (lf 7010591492808599076886) (lf 94567463469188)) (node (lf 8781505959783715651750) (lf 1035923578652311580) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 66526426882073) (lf 9150666026733141884986) (lf 66526426882073) (lf 66526426882073)) (node (lf 1040503) (lf 7010429357724455305228) (lf 1040503) (lf 1040503))) (node (node (lf 1253401) (lf 1080959577006932014) (lf 120956614574106) (lf 1253401)) (node (lf 8120639513) (lf 1144040757645852700) (lf 8120639513) (lf 8120639513)) (node (lf 123710025212065) (lf 1080990361923141718) (lf 123710025212065) (lf 123710025212065)) (node (lf 3260681) (lf 8117459182130410602508) (lf 3260681) (lf 3260681))) (node (node (lf 10551960982613844508686) (lf 123151745384453) (lf 8560118002699601379364) (lf 10551960982613844508686)) (node (lf 13624729795) (lf 9372080991117006307372) (lf 13624729795) (lf 13624729795)) (node (lf 136905372803301) (lf 1022435872199081998) (lf 136905372803301) (lf 136905372803301)) (node (lf 3457347) (lf 7010555459613533536270) (lf 3457347) (lf 3457347)))) (node (node (node (lf 1630343) (lf 3391869) (lf 7305793440084505690132) (lf 1630343)) (node (lf 12550758563) (lf 1117018060839911524) (lf 8191246189211708604484) (lf 12550758563)) (node (lf 62127843418185) (lf 9298167918430513791028) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507057660081) (lf 1022421581366280248) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 5435957263) (lf 783720902222528556) (lf 8191291199919214952470) (lf 5435957263)) (node (lf 11879702697) (lf 102259682131996) (lf 11879702697) (lf 11879702697)) (node (lf 14967087259) (lf 126450683002956) (lf 14967087259) (lf 14967087259)) (node (lf 136905775325369) (lf 5903651734897633214476) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 12416393365) (lf 98961818288133) (lf 7674638256163890004000) (lf 12416393365)) (node (lf 12550824091) (lf 8264952087519248678956) (lf 12550824091) (lf 12550824091)) (node (lf 811075) (lf 9371981940512506298464) (lf 811075) (lf 811075)) (node (lf 3490079) (lf 7010429358823966933006) (lf 3490079) (lf 3490079))) (node (node (lf 11208532131) (lf 139646433067013) (lf 7010591501604692099110) (lf 11208532131)) (node (lf 98530627489893313900199942) (lf 9371783754641110941742) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 892971) (lf 1022401787874983958) (lf 892971) (lf 892971)) (node (lf 3440975) (lf 7305793436785970806798) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1253509) (lf 9060335621) (lf 7010456384819777716246) (lf 1253509)) (node (lf 11879686309) (lf 1144040758250029158) (lf 118760544075846) (lf 11879686309)) (node (lf 5839151171) (lf 102260353368122) (lf 5839151171) (lf 5839151171)) (node (lf 679987) (lf 1044959921408114758) (lf 679987) (lf 679987))) (node (node (lf 14027202705) (lf 1026915281966759980) (lf 8117288053041151606810) (lf 14027202705)) (node (lf 12550824083) (lf 136347495530524) (lf 12550824083) (lf 12550824083)) (node (lf 16980386013) (lf 1135033558256894028) (lf 16980386013) (lf 16980386013)) (node (lf 1711436586065756268) (lf 7674566187574735667212) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 51129237069845) (lf 1135006071204577332) (lf 8117450185926272122912) (lf 51129237069845)) (node (lf 1564735) (lf 1035922479140929580) (lf 1564735) (lf 1564735)) (node (lf 9003074085041039229092) (lf 9372026979807314968678) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3440943) (lf 8191029986742780477454) (lf 3440943) (lf 3440943))) (node (node (lf 8412526037914533249156) (lf 136347495546885) (lf 127554489745446) (lf 8412526037914533249156)) (node (lf 7047094345) (lf 1026916379263680558) (lf 7047094345) (lf 7047094345)) (node (lf 1663147) (lf 1022413882771505178) (lf 1663147) (lf 1663147)) (node (lf 3318163) (lf 5682272796012252938260) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1138823) (lf 3309929) (lf 6051252713483388846100) (lf 1138823)) (node (lf 3825541157) (lf 136347495612421) (lf 104465953177656) (lf 3825541157)) (node (lf 51132727140421) (lf 9298276001523035996206) (lf 51132727140421) (lf 51132727140421)) (node (lf 1957999) (lf 1022439171941974048) (lf 1957999) (lf 1957999))) (node (node (lf 11476787339) (lf 5234720773) (lf 7010501420816051503126) (lf 11476787339)) (node (lf 97318524510351) (lf 1035922479140667420) (lf 97318524510351) (lf 97318524510351)) (node (lf 48934106488855) (lf 1144016568389910586) (lf 48934106488855) (lf 48934106488855)) (node (lf 16980549861) (lf 6124958620587021942796) (lf 16980549861) (lf 16980549861))) (node (node (lf 10268876947) (lf 95662612267013) (lf 8117423161029972967450) (lf 10268876947)) (node (lf 4228325399) (lf 1080987063388209180) (lf 4228325399) (lf 4228325399)) (node (lf 53332689952801) (lf 1117024657037197390) (lf 53332689952801) (lf 53332689952801)) (node (lf 3162371) (lf 96766418878476) (lf 3162371) (lf 3162371))) (node (node (lf 1812127759) (lf 1135009369000722437) (lf 6789149506826970382372) (lf 1812127759)) (node (lf 12819308705) (lf 9298167914032467279916) (lf 12819308705) (lf 12819308705)) (node (lf 62129454243941) (lf 1022439170599796748) (lf 62129454243941) (lf 62129454243941)) (node (lf 3227961) (lf 8191075022739054264334) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1155205) (lf 3424627) (lf 7674638249566820237332) (lf 1155205)) (node (lf 3154485291) (lf 1117015861950873696) (lf 8117504245614475083838) (lf 3154485291)) (node (lf 100949364644900102929465414) (lf 1144013269854945332) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 17114718383) (lf 936839988602601510) (lf 17114718383) (lf 17114718383))) (node (node (lf 5301723147) (lf 131950455947292) (lf 101165136543766) (lf 5301723147)) (node (lf 8781505959233624260750) (lf 1144009971319816220) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12691900403601495359512) (lf 9372062984415078187066) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 17114800375) (lf 8117234002149041668108) (lf 17114800375) (lf 17114800375))) (node (node (lf 5972893719) (lf 1135002772669693998) (lf 6493992592248802672672) (lf 5972893719)) (node (lf 136901614280857) (lf 1135043453861691420) (lf 136901614280857) (lf 136901614280857)) (node (lf 123709890961617) (lf 1144046255204073558) (lf 123709890961617) (lf 123709890961617)) (node (lf 3244301) (lf 8191291194421656813580) (lf 3244301) (lf 3244301))) (node (node (lf 2214830105) (lf 125353251864652) (lf 107763145932836) (lf 2214830105)) (node (lf 11953832472922519257092) (lf 8264952088618760306734) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 136904835899561) (lf 1022401787740766228) (lf 136904835899561) (lf 136904835899561)) (node (lf 3211591) (lf 8560081961807954444302) (lf 3211591) (lf 3211591)))) (node (node (node (lf 204805) (lf 3506557) (lf 108861583835156) (lf 204805)) (node (lf 24741897609229) (lf 1135032459483644004) (lf 8560226106682844512324) (lf 24741897609229)) (node (lf 101553310987325458780586000) (lf 9150611980239078457396) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8892402629997261095088) (lf 1022438074040942648) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 3288604689) (lf 837764092583575557) (lf 8191345243114743496726) (lf 3288604689)) (node (lf 132503030833297) (lf 1026922976333217820) (lf 132503030833297) (lf 132503030833297)) (node (lf 14899970202) (lf 139646433149004) (lf 14899970202) (lf 14899970202)) (node (lf 136904835801273) (lf 7010456379322219577356) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 14564139161) (lf 1026919680013271092) (lf 7305739403486046912544) (lf 14564139161)) (node (lf 105015911211163) (lf 9371756731943835041836) (lf 105015911211163) (lf 105015911211163)) (node (lf 1859779) (lf 9298276029010826690656) (lf 1859779) (lf 1859779)) (node (lf 3277089) (lf 8559955861018387841038) (lf 3277089) (lf 3277089))) (node (node (lf 12013854883) (lf 9060401230) (lf 8560118003799113007142) (lf 12013854883)) (node (lf 1035937878814244998) (lf 1035923578652557358) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 811051) (lf 1022418280549646358) (lf 811051) (lf 811051)) (node (lf 3260753) (lf 8117459183229922230286) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1384593) (lf 139647037456389) (lf 8117261029244364079126) (lf 1384593)) (node (lf 11611185293) (lf 1144046255204073477) (lf 127556637229126) (lf 11611185293)) (node (lf 14832836757) (lf 1080966172667117626) (lf 14832836757) (lf 14832836757)) (node (lf 2007219) (lf 1022439175163199568) (lf 2007219) (lf 2007219))) (node (node (lf 1812111379) (lf 1035922481355735084) (lf 7010501423015074758682) (lf 1812111379)) (node (lf 11363716797751741530148) (lf 123151745400860) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 6510338135) (lf 123151745466446) (lf 6510338135) (lf 6510338135)) (node (lf 16980484317) (lf 8560009903114404757516) (lf 16980484317) (lf 16980484317))) (node (node (lf 51129505521677) (lf 102259682131973) (lf 8191246169420499304480) (lf 51129505521677)) (node (lf 4228341807) (lf 94563771990060) (lf 4228341807) (lf 4228341807)) (node (lf 1892455) (lf 9298276037806919712880) (lf 1892455) (lf 1892455)) (node (lf 3211569) (lf 6125012664882062114830) (lf 3211569) (lf 3211569))) (node (node (lf 3154452519) (lf 138547391594574) (lf 7674701315354766327856) (lf 3154452519)) (node (lf 14564270279) (lf 1135002771931185198) (lf 14564270279) (lf 14564270279)) (node (lf 8389533805) (lf 1022431474957811738) (lf 8389533805) (lf 8389533805)) (node (lf 3473761) (lf 7010438369321756573716) (lf 3473761) (lf 3473761)))))) (node (node (node (node (node (lf 155655) (lf 3424613) (lf 82473304375316) (lf 155655)) (node (lf 783718705347707014) (lf 123154228576342) (lf 107763951239216) (lf 783718705347707014)) (node (lf 14564335817) (lf 9150593962542034059310) (lf 14564335817) (lf 14564335817)) (node (lf 7315693613) (lf 15234973722) (lf 7315693613) (lf 7315693613))) (node (node (lf 7379454317793767374980) (lf 95666571690012) (lf 6493974572352735019030) (lf 7379454317793767374980)) (node (lf 26941189349415) (lf 1144050653720461432) (lf 8191345275000580702288) (lf 26941189349415)) (node (lf 16443482261) (lf 1008908577555464250) (lf 16443482261) (lf 16443482261)) (node (lf 2007157) (lf 1022439175700070488) (lf 2007157) (lf 2007157))) (node (node (lf 10403111059) (lf 1116987274648551468) (lf 7674638252865355120666) (lf 10403111059)) (node (lf 101716973740181) (lf 138546787237916) (lf 101716973740181) (lf 101716973740181)) (node (lf 6376054863) (lf 138546787303502) (lf 6376054863) (lf 6376054863)) (node (lf 14093884496544902398014) (lf 8117306059743079727116) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10478164982626875768844) (lf 102260353220615) (lf 8191291205416773091360) (lf 10478164982626875768844)) (node (lf 1040447) (lf 1135001672419491884) (lf 1040447) (lf 1040447)) (node (lf 131407277777095) (lf 1022399588180606988) (lf 131407277777095) (lf 131407277777095)) (node (lf 3424565) (lf 7969687072256372719630) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1335435) (lf 3506539) (lf 7674566191972782178324) (lf 1335435)) (node (lf 11342766245) (lf 138547525812310) (lf 114361557975096) (lf 11342766245)) (node (lf 100344237589254090412032012) (lf 8486340042399976734772) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 8523735143) (lf 1022418281489170468) (lf 8523735143) (lf 8523735143))) (node (node (lf 1155085) (lf 9060401180) (lf 8191102048734865047574) (lf 1155085)) (node (lf 131404458762415) (lf 810743593928343580) (lf 131404458762415) (lf 131404458762415)) (node (lf 103367511432038939215151126) (lf 9371954898024021098554) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2023543) (lf 8190993956846249820172) (lf 2023543) (lf 2023543))) (node (node (lf 5838675991) (lf 95663283355653) (lf 108861986488346) (lf 5838675991)) (node (lf 11437512781245633052694) (lf 1080989262411497500) (lf 11437512781245633052694) (lf 11437512781245633052694)) (node (lf 12986944728738600517712) (lf 1080987063388209238) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3482023) (lf 7231979437793722482700) (lf 3482023) (lf 3482023))) (node (node (lf 6375858203) (lf 5235113989) (lf 91270471270436) (lf 6375858203)) (node (lf 12416589985) (lf 9298185928430976794668) (lf 12416589985) (lf 12416589985)) (node (lf 108807751456828358694338600) (lf 1022401787338113038) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3391803) (lf 90169483231246) (lf 3391803) (lf 3391803)))) (node (node (node (lf 122887) (lf 3424633) (lf 8117396136133673811988) (lf 122887)) (node (lf 11745468587) (lf 1144037459580928096) (lf 118760007204926) (lf 11745468587)) (node (lf 1712209) (lf 1135006070466002996) (lf 1712209) (lf 1712209)) (node (lf 111225344864161882050265136) (lf 1022418282294476848) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 783705509597364358) (lf 138546786828293) (lf 8191210135125922136086) (lf 783705509597364358)) (node (lf 62125695672337) (lf 1008905279020367900) (lf 62125695672337) (lf 62125695672337)) (node (lf 15101272217) (lf 126450682937420) (lf 15101272217) (lf 15101272217)) (node (lf 66527500640313) (lf 5903633720499123699724) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 5972959257) (lf 837768495663366196) (lf 6494001599448057430048) (lf 5972959257)) (node (lf 11585104751532957909034) (lf 783720898934194220) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 8302034753247350751392) (lf 8855464099248444571744) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3293461) (lf 120955675049996) (lf 3293461) (lf 3293461))) (node (node (lf 10625756950164750401552) (lf 131948912148485) (lf 127554355527716) (lf 10625756950164750401552)) (node (lf 1026930679425286276) (lf 837765193437495342) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 8855486620552901755048) (lf 1022425976996937748) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3391821) (lf 7231979438893234110478) (lf 3391821) (lf 3391821)))) (node (node (node (lf 79791760605869320014184452) (lf 3441023) (lf 120956211920916) (lf 79791760605869320014184452)) (node (lf 90673421184014633310388236) (lf 1117019159478976517) (lf 7969930297422576746566) (lf 90673421184014633310388236)) (node (lf 132506252353681) (lf 9150666023434607001652) (lf 132506252353681) (lf 132506252353681)) (node (lf 958563) (lf 1022431477776384068) (lf 958563) (lf 958563))) (node (node (lf 11879456911) (lf 94563234840581) (lf 127553416003606) (lf 11879456911)) (node (lf 434227) (lf 1144016568389681180) (lf 434227) (lf 434227)) (node (lf 68725987057741) (lf 1144037459110920268) (lf 68725987057741) (lf 68725987057741)) (node (lf 1121531562716496056) (lf 8559982881516640485388) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 12550627475) (lf 1080962875541815348) (lf 7969849211738563002400) (lf 12550627475)) (node (lf 12550840493) (lf 8855274919476792344620) (lf 12550840493) (lf 12550840493)) (node (lf 107598678076773038304280612) (lf 9298240002412830916708) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3375405) (lf 6124994650483552600078) (lf 3375405) (lf 3375405))) (node (node (lf 55528894341157) (lf 125353251864654) (lf 8191210143922015158310) (lf 55528894341157)) (node (lf 5436416071) (lf 95663283617838) (lf 5436416071) (lf 5436416071)) (node (lf 1941707) (lf 1022438071759241238) (lf 1941707) (lf 1941707)) (node (lf 3490135) (lf 114358739402766) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 286739) (lf 3359079) (lf 7010456383720266088468) (lf 286739)) (node (lf 1035923583015338118) (lf 125353386082390) (lf 118759067680816) (lf 1035923583015338118)) (node (lf 5302231115) (lf 9371972905825460846638) (lf 5302231115) (lf 5302231115)) (node (lf 16175177957) (lf 1022418281220735008) (lf 16175177957) (lf 16175177957))) (node (node (lf 5033271307) (lf 102258473926661) (lf 7674566193072293806102) (lf 5033271307)) (node (lf 34637904994319) (lf 783720896249823260) (lf 8191345279398627213400) (lf 34637904994319)) (node (lf 134155184308372) (lf 1135009369000886330) (lf 134155184308372) (lf 134155184308372)) (node (lf 8389566565) (lf 15235514460) (lf 8389566565) (lf 8389566565))) (node (node (lf 1220629) (lf 1144008871808172037) (lf 8117396139432208695322) (lf 1220629)) (node (lf 12416622757) (lf 126450683002908) (lf 12416622757) (lf 12416622757)) (node (lf 17047486687) (lf 1080987063388209230) (lf 17047486687) (lf 17047486687)) (node (lf 140204310257855) (lf 7231871351402665394188) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 6375612443) (lf 1026922978548154426) (lf 8191327234213792120864) (lf 6375612443)) (node (lf 17114325167) (lf 1035922479141011500) (lf 17114325167) (lf 17114325167)) (node (lf 135805189808295) (lf 1022408384273760268) (lf 135805189808295) (lf 135805189808295)) (node (lf 3408183) (lf 6125039686479826386958) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1597603) (lf 3408241) (lf 87970862596116) (lf 1597603)) (node (lf 11879653541) (lf 1026943867054456837) (lf 127555697705016) (lf 11879653541)) (node (lf 100344827939109294114897932) (lf 9371783757939645825076) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 8523735087) (lf 1022435873675477028) (lf 8523735087) (lf 8523735087))) (node (node (lf 81000834017453136398098436) (lf 123154362794012) (lf 7674638250666331865110) (lf 81000834017453136398098436)) (node (lf 131403384938639) (lf 95663283355676) (lf 131403384938639) (lf 131403384938639)) (node (lf 66526963769431) (lf 8855473085556978401338) (lf 66526963769431) (lf 66526963769431)) (node (lf 991351) (lf 6051198665889813790732) (lf 991351) (lf 991351))) (node (node (lf 83573018345606) (lf 1026916381478387758) (lf 8191327230915257237530) (lf 83573018345606)) (node (lf 3825639465) (lf 1080990361923141660) (lf 3825639465) (lf 3825639465)) (node (lf 12986944728738332016672) (lf 1035953265466703958) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3178761) (lf 8191210129628363997196) (lf 3178761) (lf 3178761))) (node (node (lf 6375858191) (lf 8926183500) (lf 96768029491236) (lf 6375858191)) (node (lf 97322144410151951708749891) (lf 9298239971626505338924) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 136905372803303) (lf 1022425976594284558) (lf 136905372803303) (lf 136905372803303)) (node (lf 3522875) (lf 8191102044336818536462) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1171591) (lf 3187075) (lf 8117423157731438084116) (lf 1171591)) (node (lf 11745452195) (lf 1080989262411497477) (lf 122058542137406) (lf 11745452195)) (node (lf 44535523155985) (lf 1135006070466068532) (lf 44535523155985) (lf 44535523155985)) (node (lf 132507191877809) (lf 11811971120) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1140973581) (lf 139646903238684) (lf 8191246163922941165590) (lf 1140973581)) (node (lf 11879702701) (lf 1116991671687872540) (lf 11879702701) (lf 11879702701)) (node (lf 136904298930329) (lf 139646433083468) (lf 136904298930329) (lf 136904298930329)) (node (lf 113643491687329514818043960) (lf 8117243009348296425484) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 12416393367) (lf 98961281417221) (lf 91270202834976) (lf 12416393367)) (node (lf 94905178124557991190806554) (lf 9371729710346070769708) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1013430876934635680) (lf 8855473106447699329120) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3408159) (lf 5682263785514463297550) (lf 3408159) (lf 3408159))) (node (node (lf 2617548835) (lf 138546787221509) (lf 8191147093527231856678) (lf 2617548835)) (node (lf 56630687899719) (lf 8855274920576303972398) (lf 56630687899719) (lf 56630687899719)) (node (lf 909421) (lf 1022439171136667668) (lf 909421) (lf 909421)) (node (lf 3539277) (lf 8191210130727875624974) (lf 3539277) (lf 3539277)))) (node (node (node (lf 1384583) (lf 9059926021) (lf 6125012669280108625942) (lf 1384583)) (node (lf 97318390292645) (lf 1135033558995271782) (lf 8117540278809540624454) (lf 97318390292645)) (node (lf 131956429430928) (lf 9372062981116543303732) (lf 131956429430928) (lf 131956429430928)) (node (lf 974899) (lf 1022435875957178438) (lf 974899) (lf 974899))) (node (node (lf 14026940557) (lf 1008900880973791237) (lf 7010483408616565243930) (lf 14026940557)) (node (lf 12148170915) (lf 125351037075484) (lf 12148170915) (lf 12148170915)) (node (lf 1843421) (lf 1144039658134208588) (lf 1843421) (lf 1843421)) (node (lf 1007675) (lf 6789122472035066576908) (lf 1007675) (lf 1007675))) (node (node (lf 18143888236557) (lf 1116991672695062580) (lf 7305793446681575456800) (lf 18143888236557)) (node (lf 2072749) (lf 94563771973676) (lf 2072749) (lf 2072749)) (node (lf 130307766132901) (lf 9372081021903331885156) (lf 130307766132901) (lf 130307766132901)) (node (lf 3522861) (lf 7305586271203111387150) (lf 3522861) (lf 3522861))) (node (node (lf 125906229502117) (lf 131948912164869) (lf 108862791794726) (lf 125906229502117)) (node (lf 5973286981) (lf 1080959575597367342) (lf 5973286981) (lf 5973286981)) (node (lf 1958059) (lf 1022405086678351898) (lf 1958059) (lf 1958059)) (node (lf 3277145) (lf 120955809267726) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 1204357) (lf 3506535) (lf 8191048004439824875540) (lf 1204357)) (node (lf 3825541159) (lf 131948912230405) (lf 7674701319752812838968) (lf 3825541159)) (node (lf 51132458688581) (lf 9150666020136072118318) (lf 51132458688581) (lf 51132458688581)) (node (lf 15906676909) (lf 1022431475360464928) (lf 15906676909) (lf 15906676909))) (node (node (lf 11476770955) (lf 5100503045) (lf 87970996813846) (lf 11476770955)) (node (lf 91277957943850287122169870) (lf 94563771711516) (lf 122060555403356) (lf 91277957943850287122169870)) (node (lf 48934106587159) (lf 1080966172667199546) (lf 48934106587159) (lf 48934106587159)) (node (lf 16712114405) (lf 5460875833932270125068) (lf 16712114405) (lf 16712114405))) (node (node (lf 10182836929063844724740) (lf 810743599364210734) (lf 7305766421785276301338) (lf 10182836929063844724740)) (node (lf 9002839869819446395028) (lf 139646433148956) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53332690051105) (lf 1035953265466703950) (lf 53332690051105) (lf 53332690051105)) (node (lf 140204243140798) (lf 7010555458514021908492) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 4228128783) (lf 1116994970222804997) (lf 120957017227296) (lf 4228128783)) (node (lf 1564849) (lf 8412724198492798189612) (lf 1564849) (lf 1564849)) (node (lf 9076843046387410583718) (lf 1022431474018287628) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3522871) (lf 7674566188674247294990) (lf 3522871) (lf 3522871)))) (node (node (node (lf 172037) (lf 3506545) (lf 7231871355800711905300) (lf 172037)) (node (lf 15637815465) (lf 1080987063388209157) (lf 8191246185913173721150) (lf 15637815465)) (node (lf 52232238784527) (lf 1026919677798481972) (lf 52232238784527) (lf 52232238784527)) (node (lf 16175194287) (lf 1022418281623388198) (lf 16175194287) (lf 16175194287))) (node (node (lf 94567664820356) (lf 126450682527749) (lf 7674674279463350894614) (lf 94567664820356)) (node (lf 8781442908838841073806) (lf 1080959575597105180) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 66526963769417) (lf 9298239979323086733370) (lf 66526963769417) (lf 66526963769417)) (node (lf 7986798679) (lf 7305577262904345001996) (lf 7986798679) (lf 7986798679))) (node (node (lf 1677910037) (lf 1116988374025961518) (lf 122056126218266) (lf 1677910037)) (node (lf 11511308765289616048152) (lf 1117024657037197340) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 123710025179345) (lf 1135033558256894038) (lf 123710025179345) (lf 123710025179345)) (node (lf 3293449) (lf 8191246158425383026700) (lf 3293449) (lf 3293449))) (node (node (lf 10551960982613844475918) (lf 123154228576332) (lf 101166076067876) (lf 10551960982613844475918)) (node (lf 1017924579749298371) (lf 6862999539014284247086) (lf 1017924579749298371) (lf 1017924579749298371)) (node (lf 132506789388489) (lf 1022439170734014478) (lf 132506789388489) (lf 132506789388489)) (node (lf 3195205) (lf 7674638246268285353998) (lf 3195205) (lf 3195205)))) (node (node (node (lf 204807) (lf 3416479) (lf 8560172037099036901396) (lf 204807)) (node (lf 12550758539) (lf 1117018059967332359) (lf 108864805060676) (lf 12550758539)) (node (lf 62128917192781) (lf 9371954894725486215220) (lf 62128917192781) (lf 62128917192781)) (node (lf 132506789224625) (lf 1022425979412856888) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 2214731789) (lf 810742494416699397) (lf 114359276273686) (lf 2214731789)) (node (lf 16174686383) (lf 102259816349724) (lf 16174686383) (lf 16174686383)) (node (lf 14832722075) (lf 131948912230476) (lf 14832722075) (lf 14832722075)) (node (lf 136905641238745) (lf 6051225687487578062860) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 14563877013) (lf 1008905279020367877) (lf 8117360113933724549152) (lf 14563877013)) (node (lf 12550758555) (lf 8412526040109193527340) (lf 12550758555) (lf 12550758555)) (node (lf 811043) (lf 9150666047623862812768) (lf 811043) (lf 811043)) (node (lf 3522847) (lf 7674512145478718750734) (lf 3522847) (lf 3522847))) (node (node (lf 11476967587) (lf 139646903238732) (lf 7231952430489609371686) (lf 11476967587)) (node (lf 98531217821732469624815622) (lf 95662746730542) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 909411) (lf 1022405086409916438) (lf 909411) (lf 909411)) (node (lf 3457359) (lf 7674728318260832927758) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1384581) (lf 9060401157) (lf 7305604289999667413014) (lf 1384581)) (node (lf 97318390243469) (lf 1135039055815114757) (lf 8191345269503022563398) (lf 97318390243469)) (node (lf 5839151123) (lf 1008908577555447866) (lf 5839151123) (lf 5839151123)) (node (lf 111830139851395718072385586) (lf 15235334214) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 7674638256168252850316) (lf 1026915282100977708) (lf 8191075029336124031002) (lf 7674638256168252850316)) (node (lf 837768498751226002) (lf 138546787221532) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1826911) (lf 1117024657037197388) (lf 1826911) (lf 1826911)) (node (lf 1711436586065756252) (lf 7969714092754625363980) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 51129237069837) (lf 1144013269854748677) (lf 8560172043696106668064) (lf 51129237069837)) (node (lf 4228341807) (lf 1080958476085723180) (lf 4228341807) (lf 4228341807)) (node (lf 8707908163813707907236) (lf 9298276032309361573990) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3457327) (lf 82472901722126) (lf 3457327) (lf 3457327))) (node (node (lf 8412526040113556504708) (lf 136348368306254) (lf 8117396151526836600880) (lf 8412526040113556504708)) (node (lf 7047159881) (lf 1035923578652639278) (lf 7047159881) (lf 7047159881)) (node (lf 1071986468854513834) (lf 1022418280818081818) (lf 1071986468854513834) (lf 1071986468854513834)) (node (lf 3375457) (lf 5903633724897170210836) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1204359) (lf 3359083) (lf 6493974571253223391252) (lf 1204359)) (node (lf 7046766629) (lf 136348368306262) (lf 107764488110136) (lf 7046766629)) (node (lf 44535388872717) (lf 9372062977818008420398) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584211047) (lf 1044959918857977888) (lf 7584211047) (lf 7584211047))) (node (node (lf 13624270987) (lf 8926117916) (lf 90170020102166) (lf 13624270987)) (node (lf 105015240155303) (lf 1080958476085461020) (lf 105015240155303) (lf 105015240155303)) (node (lf 52232641470487) (lf 8486511182484352008250) (lf 52232641470487) (lf 52232641470487)) (node (lf 2072821) (lf 6493893502061884063756) (lf 2072821) (lf 2072821))) (node (node (lf 12147925139) (lf 95666437718062) (lf 8191210137324945391642) (lf 12147925139)) (node (lf 3825524759) (lf 1117015860944044060) (lf 3825524759) (lf 3825524759)) (node (lf 53332555800657) (lf 1135039055815114830) (lf 53332555800657) (lf 53332555800657)) (node (lf 3195139) (lf 7010591487311040937996) (lf 3195139) (lf 3195139))) (node (node (lf 4228079639) (lf 1135009369605242938) (lf 7010510435711887654948) (lf 4228079639)) (node (lf 12819243169) (lf 9371954890327439704108) (lf 12819243169) (lf 12819243169)) (node (lf 66527500755045) (lf 1044959917515800588) (lf 66527500755045) (lf 66527500755045)) (node (lf 3277113) (lf 87970459942926) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1220741) (lf 3539315) (lf 8117360107336654782484) (lf 1220741)) (node (lf 3959791659) (lf 1135030259721961477) (lf 8191291221909447508030) (lf 3959791659)) (node (lf 100949364581849158054887438) (lf 1008905279020580916) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 1974385) (lf 1022431475763118118) (lf 1974385) (lf 1974385))) (node (node (lf 5301985295) (lf 136347495137285) (lf 7305766419586253045782) (lf 5301985295)) (node (lf 1450033) (lf 837768490630152220) (lf 1450033) (lf 1450033)) (node (lf 103972048137830297584074776) (lf 9372080998813587701818) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 16712130791) (lf 8191020978444014092300) (lf 16712130791) (lf 16712130791))) (node (node (lf 2214797333) (lf 1144009971319816197) (lf 6789140497428692369440) (lf 2214797333)) (node (lf 16711622825) (lf 1144050653250650140) (lf 16711622825) (lf 16711622825)) (node (lf 123709890961569) (lf 1135043453861691478) (lf 123709890961569) (lf 123709890961569)) (node (lf 3326221) (lf 8560226075896518934540) (lf 3326221) (lf 3326221))) (node (node (lf 2214830097) (lf 125353386082380) (lf 108862657576996) (lf 2214830097)) (node (lf 11953940559313576148996) (lf 8486313017503677579310) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 136905372803273) (lf 1022405086275698708) (lf 136905372803273) (lf 136905372803273)) (node (lf 3227975) (lf 96766553096206) (lf 3227975) (lf 3227975)))) (node (node (node (lf 335877) (lf 3539325) (lf 8117504222524730900500) (lf 335877)) (node (lf 26941055082509) (lf 1144039658134208517) (lf 114362363281476) (lf 26941055082509)) (node (lf 101553901283135817486237712) (lf 9371972909123995729972) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1085498367919390896) (lf 1044959920468590648) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 5436088337) (lf 837764097616855084) (lf 8560280124589605617686) (lf 5436088337)) (node (lf 16174686377) (lf 1035930175722176540) (lf 16174686377) (lf 16174686377)) (node (lf 122060556288154) (lf 1026943867054456908) (lf 122060556288154) (lf 122060556288154)) (node (lf 1121531563521933528) (lf 7674539165976971395084) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 7969822190145161576596) (lf 1026919677798285319) (lf 7674674284960909033504) (lf 7969822190145161576596)) (node (lf 855786745484361882) (lf 837764093791649836) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1859747) (lf 9372063005305799114848) (lf 1859747) (lf 1859747)) (node (lf 3424547) (lf 81373390077966) (lf 3424547) (lf 3424547))) (node (node (lf 8338730055520019054755) (lf 123151745400837) (lf 101166210285606) (lf 8338730055520019054755)) (node (lf 126457260597382) (lf 1080959575597350958) (lf 126457260597382) (lf 126457260597382)) (node (lf 614443) (lf 1022421579084578838) (lf 614443) (lf 614443)) (node (lf 3342673) (lf 8191246159524894654478) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1646737) (lf 94566925828124) (lf 8191048005539336503318) (lf 1646737)) (node (lf 15906218149) (lf 1144046255673950320) (lf 8117540284307098763344) (lf 15906218149)) (node (lf 16443449541) (lf 1116994970222952506) (lf 16443449541) (lf 16443449541)) (node (lf 2023651) (lf 1044959922079203408) (lf 2023651) (lf 2023651))) (node (node (lf 5570224147) (lf 1080958476085460997) (lf 90170288537626) (lf 5570224147)) (node (lf 11363716797751741530132) (lf 125351037091868) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 69825498701903) (lf 125351037157454) (lf 69825498701903) (lf 69825498701903)) (node (lf 139104597410012) (lf 87970325725196) (lf 139104597410012) (lf 139104597410012))) (node (node (lf 51129237020685) (lf 102263507484730) (lf 8560181050895361425440) (lf 51129237020685)) (node (lf 69823216705583) (lf 1008900880974069804) (lf 69823216705583) (lf 69823216705583)) (node (lf 57731273252903) (lf 9372063014101892137072) (lf 57731273252903) (lf 57731273252903)) (node (lf 3244337) (lf 6493947546356924235790) (lf 3244337) (lf 3244337))) (node (node (lf 6912598055) (lf 138547525812302) (lf 8117423173124600873008) (lf 6912598055)) (node (lf 15638012103) (lf 1144009971320143918) (lf 15638012103) (lf 15638012103)) (node (lf 7584194637) (lf 1022435873004388378) (lf 7584194637) (lf 7584194637)) (node (lf 3490145) (lf 7305586274501646270484) (lf 3490145) (lf 3490145)))))) (node (node (node (node (node (lf 548871) (lf 3457381) (lf 5903651739295679725588) (lf 548871)) (node (lf 8486285992611741450374) (lf 123154362794070) (lf 8117459201921619902512) (lf 8486285992611741450374)) (node (lf 15638077641) (lf 9371954891426951331886) (lf 15638077641) (lf 15638077641)) (node (lf 8389501005) (lf 1022407286104293408) (lf 8389501005) (lf 8389501005))) (node (node (lf 1006739467) (lf 98959536390149) (lf 6789122477532624715798) (lf 1006739467)) (node (lf 26941189349391) (lf 1144052852273938437) (lf 120960238452816) (lf 26941189349391)) (node (lf 16443285653) (lf 1035930175722340410) (lf 16443285653) (lf 16443285653)) (node (lf 8389599349) (lf 1044959922616074328) (lf 8389599349) (lf 8389599349))) (node (node (lf 12013723795) (lf 1135001672419213317) (lf 8191147086930162090010) (lf 12013723795)) (node (lf 12148170917) (lf 139646433083420) (lf 12148170917) (lf 12148170917)) (node (lf 8523604055) (lf 139646433149006) (lf 8523604055) (lf 8523604055)) (node (lf 14093884496544365527102) (lf 90169349013516) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 2214813719) (lf 1008908577555300357) (lf 8560226086891635212320) (lf 2214813719)) (node (lf 8523341871) (lf 1144008871808450604) (lf 8523341871) (lf 8523341871)) (node (lf 131407277777063) (lf 1022401787203895308) (lf 131407277777063) (lf 131407277777063)) (node (lf 3473717) (lf 8117261024846317568014) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1597579) (lf 3539307) (lf 7969714097152671875092) (lf 1597579)) (node (lf 11879653543) (lf 139646433148933) (lf 118759604551736) (lf 11879653543)) (node (lf 100344827885064449117683724) (lf 8855274923874838855732) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7449927759) (lf 1022421580024102948) (lf 7449927759) (lf 7449927759))) (node (node (lf 42334217805837) (lf 123151744991237) (lf 8560036930209727168534) (lf 42334217805837)) (node (lf 131403519221903) (lf 837765192095219740) (lf 131403519221903) (lf 131403519221903)) (node (lf 103367511432038939215052822) (lf 8486529196882861523002) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8523817079) (lf 78074720927756) (lf 8523817079) (lf 8523817079))) (node (node (lf 5838659603) (lf 95666437799982) (lf 8117504225823265783834) (lf 5838659603)) (node (lf 11437512784544570589206) (lf 1117018059967332380) (lf 11437512784544570589206) (lf 11437512784544570589206)) (node (lf 106389051217826615441096736) (lf 1117015860944044118) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3514795) (lf 7674701295563557027852) (lf 3514795) (lf 3514795))) (node (node (lf 4228046863) (lf 8926117964) (lf 6789194542823244169252) (lf 4228046863)) (node (lf 104465954111648) (lf 9371972904725949218860) (lf 104465954111648) (lf 104465954111648)) (node (lf 108807751488355205353373736) (lf 1022405085873045518) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3440955) (lf 7010510423617259749390) (lf 3440955) (lf 3440955)))) (node (node (node (lf 188423) (lf 3449251) (lf 101165002326036) (lf 188423)) (node (lf 11611234467) (lf 1144037459715145824) (lf 8191345265104976052286) (lf 11611234467)) (node (lf 44535523156041) (lf 1008905279020646452) (lf 44535523156041) (lf 44535523156041)) (node (lf 13577312605488510795824) (lf 936845486160740400) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 95667176464518) (lf 138547391594524) (lf 104463671476246) (lf 95667176464518)) (node (lf 11215841098488869093392) (lf 1026919677798285340) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 16711885001) (lf 131948912164940) (lf 16711885001) (lf 16711885001)) (node (lf 13872496543863466164312) (lf 6051207673089068548108) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 5973155865) (lf 837768495797583924) (lf 6789149504627947126816) (lf 5973155865)) (node (lf 11585104751532957909018) (lf 8264925065921484406828) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1013431976714764448) (lf 9150612004428334268512) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3473693) (lf 122055186694156) (lf 3473693) (lf 3473693))) (node (node (lf 15100813465) (lf 131950321729612) (lf 6789194543922755797030) (lf 15100813465)) (node (lf 1630279) (lf 837765193974366254) (lf 1630279) (lf 1630279)) (node (lf 9150634525732254580904) (lf 1022431474555158548) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3440973) (lf 7674701296663068655630) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1106053) (lf 3473791) (lf 122055723565076) (lf 1106053)) (node (lf 11068532859376786292748) (lf 1117019159478976519) (lf 8117504250012521594950) (lf 11068532859376786292748)) (node (lf 131956429430984) (lf 9298239976024551850036) (lf 131956429430984) (lf 131956429430984)) (node (lf 958547) (lf 1044959921273897028) (lf 958547) (lf 958547))) (node (node (lf 14026940559) (lf 94566926106668) (lf 6125039693076896153626) (lf 14026940559)) (node (lf 3959857203) (lf 5235114012) (lf 3959857203) (lf 3959857203)) (node (lf 53332555702301) (lf 1035953265466703948) (lf 53332555702301) (lf 53332555702301)) (node (lf 1121530463204868280) (lf 84671790792716) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 12550627467) (lf 1116991671687872517) (lf 8117423164328507850784) (lf 12550627467)) (node (lf 16980074677) (lf 9150422824656682041388) (lf 16980074677) (lf 16980074677)) (node (lf 107598382910851810972958756) (lf 9372026978707803340900) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3440941) (lf 6493929531958414721038) (lf 3440941) (lf 3440941))) (node (node (lf 88255274378863047984037892) (lf 126450682937349) (lf 8560145025396877279270) (lf 88255274378863047984037892)) (node (lf 5973286983) (lf 1008901980485697582) (lf 5973286983) (lf 5973286983)) (node (lf 1941675) (lf 1022439171270885398) (lf 1941675) (lf 1941675)) (node (lf 3539287) (lf 8191327224318187470862) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 548883) (lf 3408231) (lf 7674539170375017906196) (lf 548883)) (node (lf 1384489) (lf 126450683002885) (lf 120958090969136) (lf 1384489)) (node (lf 1663171) (lf 8855473078959908634670) (lf 1663171) (lf 1663171)) (node (lf 16980517101) (lf 1022421579755667488) (lf 16980517101) (lf 16980517101))) (node (node (lf 5033287691) (lf 102263507337244) (lf 7969714098252183502870) (lf 5033287691)) (node (lf 25841409253391) (lf 837764092583575580) (lf 120960775323736) (lf 25841409253391)) (node (lf 134154915709076) (lf 1144016568389845050) (lf 134154915709076) (lf 134154915709076)) (node (lf 8389566517) (lf 1044959923018727518) (lf 8389566517) (lf 8389566517))) (node (node (lf 29139004497941) (lf 1144008872278605868) (lf 8191183115727181119514) (lf 29139004497941)) (node (lf 12416622741) (lf 131948912230428) (lf 12416622741) (lf 12416622741)) (node (lf 1843297) (lf 1117015860944044110) (lf 1843297) (lf 1843297)) (node (lf 140203773386943) (lf 8560036924712169029644) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 2214780943) (lf 1035930177802911802) (lf 118757993938976) (lf 2214780943)) (node (lf 140200551866543) (lf 1080958476085805100) (lf 140200551866543) (lf 140200551866543)) (node (lf 9076870068535266394310) (lf 1022418279878557708) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3424567) (lf 6493974567954688507918) (lf 3424567) (lf 3424567)))) (node (node (node (lf 7158066364012550996100) (lf 3441009) (lf 6125057704176870785044) (lf 7158066364012550996100)) (node (lf 12416524453) (lf 1026943869269082208) (lf 8117450202418946539582) (lf 12416524453)) (node (lf 44535523139655) (lf 98961281613876) (lf 44535523139655) (lf 44535523139655)) (node (lf 7449731119) (lf 1022439172210409508) (lf 7449731119) (lf 7449731119))) (node (node (lf 774698310208405636) (lf 125351036682245) (lf 8191147084731138834454) (lf 774698310208405636)) (node (lf 131404458745999) (lf 1008901980485435420) (lf 131404458745999) (lf 131404458745999)) (node (lf 53332287348761) (lf 9298194943326812946490) (lf 53332287348761) (lf 53332287348761)) (node (lf 8523800679) (lf 6493920523659648335884) (lf 8523800679) (lf 8523800679))) (node (node (lf 10201784454) (lf 1035923580733145134) (lf 118757591285786) (lf 10201784454)) (node (lf 8120639541) (lf 1117019159478976540) (lf 8120639541) (lf 8120639541)) (node (lf 123710025212121) (lf 1080989262411497558) (lf 123710025212121) (lf 123710025212121)) (node (lf 3211529) (lf 104463000387596) (lf 3211529) (lf 3211529))) (node (node (lf 10551816850932691550222) (lf 5771984903) (lf 7674674287159932289060) (lf 10551816850932691550222)) (node (lf 13356277955) (lf 9372026947921477763116) (lf 13356277955) (lf 13356277955)) (node (lf 136904835915977) (lf 936826794463068174) (lf 136904835915977) (lf 136904835915977)) (node (lf 3350935) (lf 8560036925811680657422) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1237127) (lf 3219847) (lf 8191210134026410508308) (lf 1237127)) (node (lf 12550791339) (lf 1080989263820882020) (lf 127556100358206) (lf 12550791339)) (node (lf 62128917192783) (lf 8855446060660679245876) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507057856721) (lf 15235153968) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 2214731791) (lf 139647037456412) (lf 108861718052886) (lf 2214731791)) (node (lf 97318524526737) (lf 1135006070465789980) (lf 97318524526737) (lf 97318524526737)) (node (lf 1117015867454455960) (lf 123151745466444) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 136905775456473) (lf 8191029985643268849676) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 14563877015) (lf 98964972617780) (lf 6789194540624220913696) (lf 14563877015)) (node (lf 12819325099) (lf 810742496027377708) (lf 12819325099) (lf 12819325099)) (node (lf 827491) (lf 9150621011627589025888) (lf 827491) (lf 827491)) (node (lf 3440927) (lf 5903624714399380570126) (lf 3440927) (lf 3440927))) (node (node (lf 2886000675) (lf 138547391594572) (lf 8560081975002093977638) (lf 2886000675)) (node (lf 47834057990211) (lf 9150422825756193669166) (lf 47834057990211) (lf 47834057990211)) (node (lf 893027) (lf 1044959918052671508) (lf 893027) (lf 893027)) (node (lf 3359055) (lf 8560145012202737745934) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1646727) (lf 95666437472263) (lf 6493947550754970746902) (lf 1646727)) (node (lf 11611234469) (lf 1144040757645852677) (lf 8191327255104513048646) (lf 11611234469)) (node (lf 1080987069898621072) (lf 9372080995515052818484) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 811091) (lf 1022438074980466758) (lf 811091) (lf 811091))) (node (node (lf 11879587985) (lf 1008900883457245228) (lf 7674566195271317061658) (lf 11879587985)) (node (lf 12148170899) (lf 126450682920988) (lf 12148170899) (lf 12148170899)) (node (lf 16980386013) (lf 1080990361923141708) (lf 16980386013) (lf 16980386013)) (node (lf 2072701) (lf 7010483400919983849484) (lf 2072701) (lf 2072701))) (node (node (lf 51129505521691) (lf 1135006070465789957) (lf 7674728328156437577760) (lf 51129505521691)) (node (lf 16980025517) (lf 1008900880974053420) (lf 16980025517) (lf 16980025517)) (node (lf 128108474179749) (lf 9150666050922397696102) (lf 128108474179749) (lf 128108474179749)) (node (lf 3359023) (lf 7969669057857863204878) (lf 3359023) (lf 3359023))) (node (node (lf 6641602578041397330052) (lf 131950321729614) (lf 118758396592166) (lf 6641602578041397330052)) (node (lf 7047028805) (lf 1135002771931119662) (lf 7047028805) (lf 7047028805)) (node (lf 1859787) (lf 1022407285701640218) (lf 1859787) (lf 1859787)) (node (lf 3293529) (lf 122055320911886) (lf 3293529) (lf 3293529))))) (node (node (node (node (lf 1335429) (lf 3539303) (lf 8559982885914686996500) (lf 1335429)) (node (lf 7046766631) (lf 131950321729622) (lf 8117423177522647384120) (lf 7046766631)) (node (lf 42336231399437) (lf 9298239972726016966702) (lf 42336231399437) (lf 42336231399437)) (node (lf 16980484269) (lf 1022435873407041568) (lf 16980484269) (lf 16980484269))) (node (node (lf 13624254603) (lf 8926101532) (lf 6125057705276382412822) (lf 13624254603)) (node (lf 91277957943849737030778894) (lf 1008900880973791260) (lf 127558113624156) (lf 91277957943849737030778894)) (node (lf 52232775721031) (lf 1116994970223034426) (lf 52232775721031) (lf 52232775721031)) (node (lf 2040053) (lf 5682236762817187397644) (lf 2040053) (lf 2040053))) (node (node (lf 10182836931263069331460) (lf 837765197128482862) (lf 7674701303260138422298) (lf 10182836931263069331460)) (node (lf 3825623079) (lf 1026943867054456860) (lf 3825623079) (lf 3825623079)) (node (lf 53332690018385) (lf 1080990361923141710) (lf 53332690018385) (lf 53332690018385)) (node (lf 140203706269886) (lf 7674638245168773726220) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 6375612431) (lf 1116994971095728186) (lf 122056528871456) (lf 6375612431)) (node (lf 1564833) (lf 8855446056262632734764) (lf 1564833) (lf 1564833)) (node (lf 9076870067985174806694) (lf 1022435872064864268) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3178809) (lf 7969714093854136991758) (lf 3178809) (lf 3178809)))) (node (node (node (lf 303109) (lf 3359091) (lf 91269397528596) (lf 303109)) (node (lf 15637881001) (lf 1080987064797626464) (lf 108864402407486) (lf 15637881001)) (node (lf 43435743043599) (lf 1080962874132234292) (lf 43435743043599) (lf 43435743043599)) (node (lf 17114718439) (lf 1022421580158320678) (lf 17114718439) (lf 17114718439))) (node (node (lf 1171471) (lf 126452897726492) (lf 7969822184643240591382) (lf 1171471)) (node (lf 8781505959783715651726) (lf 1116988373152940060) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 66526963769369) (lf 9372026955618059157562) (lf 66526963769369) (lf 66526963769369)) (node (lf 974951) (lf 7674512144379207122956) (lf 974951) (lf 974951))) (node (node (lf 2214797335) (lf 1135002771930857477) (lf 127553684439066) (lf 2214797335)) (node (lf 16711622837) (lf 1135039055815114780) (lf 16711622837) (lf 16711622837)) (node (lf 123710025179297) (lf 1117024657037197398) (lf 123710025179297) (lf 123710025179297)) (node (lf 3326217) (lf 108861046964236) (lf 3326217) (lf 3326217))) (node (node (lf 10551960982613441822734) (lf 123151745384455) (lf 8117423166527531106340) (lf 10551960982613441822734)) (node (lf 1613893) (lf 810743595539005486) (lf 1613893) (lf 1613893)) (node (lf 132506789388457) (lf 15234875406) (lf 132506789388457) (lf 132506789388457)) (node (lf 3227973) (lf 8117360104038119899150) (lf 3227973) (lf 3227973)))) (node (node (node (lf 335879) (lf 3441021) (lf 107762072190996) (lf 335879)) (node (lf 6862972516324592599178) (lf 1135032458745249797) (lf 7969930296323065118788) (lf 6862972516324592599178)) (node (lf 53331750395921) (lf 8486529193584326639668) (lf 53331750395921) (lf 53331750395921)) (node (lf 1085498367919587536) (lf 1022431476971077688) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 3288473613) (lf 810742499852582956) (lf 8191327228716233981974) (lf 3288473613)) (node (lf 132503030833321) (lf 102260353220636) (lf 132503030833321) (lf 132503030833321)) (node (lf 14966939803) (lf 136347495612492) (lf 14966939803) (lf 14966939803)) (node (lf 136905641238713) (lf 6493947545257412608012) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 12416458905) (lf 1008905281503756340) (lf 96767761055776) (lf 12416458905)) (node (lf 105015911276715) (lf 8855247897879028072492) (lf 105015911276715) (lf 105015911276715)) (node (lf 1876195) (lf 9298240000213807661152) (lf 1876195) (lf 1876195)) (node (lf 3211553) (lf 8117234003248553295886) (lf 3211553) (lf 3211553))) (node (node (lf 12013838499) (lf 139647037456460) (lf 7674674288259443916838) (lf 12013838499)) (node (lf 109964519030918) (lf 95663283601454) (lf 109964519030918) (lf 109964519030918)) (node (lf 909387) (lf 1022407285433204758) (lf 909387) (lf 909387)) (node (lf 3490127) (lf 8191237152325639897102) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1646725) (lf 123154228576263) (lf 7674539171474529533974) (lf 1646725)) (node (lf 130304007577765) (lf 1135039056419192944) (lf 120959567364166) (lf 130304007577765)) (node (lf 14832836805) (lf 1026922976333365306) (lf 14832836805) (lf 14832836805)) (node (lf 2023669) (lf 1022435876628267088) (lf 2023669) (lf 2023669))) (node (node (lf 1204243) (lf 1035922479140667397) (lf 8560009910810986151962) (lf 1204243)) (node (lf 1482805) (lf 139646433067036) (lf 1482805) (lf 1482805)) (node (lf 53332690001999) (lf 1135039055815114828) (lf 53332690001999) (lf 53332690001999)) (node (lf 1711436586065690716) (lf 8117288045344570212364) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 18143888187405) (lf 1144013270325116980) (lf 7674737335355692335136) (lf 18143888187405)) (node (lf 516155) (lf 1135001672419475500) (lf 516155) (lf 516155)) (node (lf 9003056068993060733092) (lf 9372063008604333998182) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3506479) (lf 5903651735997144842254) (lf 3506479) (lf 3506479))) (node (node (lf 8412526040113757855876) (lf 136348502523982) (lf 8560118009296671146032) (lf 8412526040113757855876)) (node (lf 13490512069) (lf 1080959575597432878) (lf 13490512069) (lf 13490512069)) (node (lf 1941613) (lf 1022421579353014298) (lf 1941613) (lf 1941613)) (node (lf 3408225) (lf 6051207677487115059220) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1335431) (lf 3391851) (lf 6789122476433113088020) (lf 1335431)) (node (lf 3825606697) (lf 136348502523990) (lf 8117459206319666413624) (lf 3825606697)) (node (lf 51132727140365) (lf 9372080992216517935150) (lf 51132727140365) (lf 51132727140365)) (node (lf 8523751535) (lf 15235022880) (lf 8523751535) (lf 8523751535))) (node (node (lf 11476885643) (lf 9060335644) (lf 7010510428015306260502) (lf 11476885643)) (node (lf 97318524477583) (lf 1116987273641295900) (lf 97318524477583) (lf 97318524477583)) (node (lf 47834326425623) (lf 8855446063959214129210) (lf 47834326425623) (lf 47834326425623)) (node (lf 2007269) (lf 7010402336126691033100) (lf 2007269) (lf 2007269))) (node (node (lf 12147957909) (lf 95662746484741) (lf 8560145018799807512602) (lf 12147957909)) (node (lf 4228177943) (lf 1135030259721961500) (lf 4228177943) (lf 4228177943)) (node (lf 53332555800609) (lf 1144046255204073550) (lf 53332555800609) (lf 53332555800609)) (node (lf 3293443) (lf 8117396131735627300876) (lf 3293443) (lf 3293443))) (node (node (lf 6375563287) (lf 1135009369739460666) (lf 7305658340891777351716) (lf 6375563287)) (node (lf 1515697) (lf 8486529189186280128556) (lf 1515697) (lf 1515697)) (node (lf 66528037642343) (lf 15234859020) (lf 66528037642343) (lf 66528037642343)) (node (lf 3309881) (lf 6125057700878335901710) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1351813) (lf 3252619) (lf 96766955749396) (lf 1351813)) (node (lf 3959808043) (lf 1135030260326170720) (lf 114361960628286) (lf 3959808043)) (node (lf 100949364644900102929465358) (lf 1026919677798498356) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129454063665) (lf 1022435873809694758) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 81605370723237347941498886) (lf 136348368306204) (lf 7674701301061115166742) (lf 81605370723237347941498886)) (node (lf 26941189365777) (lf 98961147199516) (lf 26941189365777) (lf 26941189365777)) (node (lf 12691900407449987383320) (lf 5772001356) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 17114783975) (lf 8559955859918876213260) (lf 17114783975) (lf 17114783975))) (node (node (lf 3825410069) (lf 1144009971790233646) (lf 7674584212968361459744) (lf 3825410069)) (node (lf 16711622809) (lf 1144052852273938460) (lf 16711622809) (lf 16711622809)) (node (lf 123709890896033) (lf 1144050653250650198) (lf 123709890896033) (lf 123709890896033)) (node (lf 3162383) (lf 114358605185036) (lf 3162383) (lf 3162383))) (node (node (lf 6509830173) (lf 126450682920965) (lf 8191291207615796346916) (lf 6509830173)) (node (lf 11953940561512800755716) (lf 9150395804158429397038) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 136905372803241) (lf 1022407285298987028) (lf 136905372803241) (lf 136905372803241)) (node (lf 3260743) (lf 7010591488410552565774) (lf 3260743) (lf 3260743)))) (node (node (node (lf 598021) (lf 3359103) (lf 114359142055956) (lf 598021)) (node (lf 59926672416781) (lf 1144039658604183652) (lf 8560262135479863541828) (lf 59926672416781)) (node (lf 101553901350691461298454544) (lf 8855473082258443518004) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1085498367650955440) (lf 15235219512) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 5436219409) (lf 837764097751072812) (lf 120956346138646) (lf 5436219409)) (node (lf 16174686353) (lf 1080966172666970140) (lf 16174686353) (lf 16174686353)) (node (lf 14765605018) (lf 1080987063388209228) (lf 14765605018) (lf 14765605018)) (node (lf 1121531563521933496) (lf 7969687071156861091852) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1269787) (lf 1035926877187244037) (lf 7969822190140798730272) (lf 1269787)) (node (lf 1532085) (lf 8264979109117012951084) (lf 1532085) (lf 1532085)) (node (lf 1876069) (lf 9372081019704308629600) (lf 1876069) (lf 1876069)) (node (lf 3195173) (lf 5682272792713718054926) (lf 3195173) (lf 3195173))) (node (node (lf 1351717) (lf 123154228576334) (lf 7231979452087373643814) (lf 1351717)) (node (lf 126457193447558) (lf 1116988373153185838) (lf 126457193447558) (lf 126457193447558)) (node (lf 109412288176133264657432618) (lf 1022425977131155478) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3408215) (lf 108861181181966) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1384601) (lf 94567060045852) (lf 84672461881366) (lf 1384601)) (node (lf 15906218125) (lf 1135043453861691397) (lf 8191327260602071187536) (lf 15906218125)) (node (lf 14564237461) (lf 1135009369000869946) (lf 14564237461) (lf 14564237461)) (node (lf 2023603) (lf 13959454800) (lf 2023603) (lf 2023603))) (node (node (lf 10134659219) (lf 1080958477495304236) (lf 7010510430214329516058) (lf 10134659219)) (node (lf 93091568007182266614972436) (lf 126450682937372) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 6510338127) (lf 126450683002958) (lf 6510338127) (lf 6510338127)) (node (lf 2089087) (lf 6125057699778824273932) (lf 2089087) (lf 2089087))) (node (node (lf 10478164982626875818004) (lf 102259816349701) (lf 108862389141536) (lf 10478164982626875818004)) (node (lf 8523341883) (lf 1026915279751987244) (lf 8523341883) (lf 8523341883)) (node (lf 108203214782563847118798918) (lf 9372081028500401651824) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3260721) (lf 6789095451536813932558) (lf 3260721) (lf 3260721))) (node (node (lf 88859811084653856798556166) (lf 139646433083397) (lf 8191210149419573297200) (lf 88859811084653856798556166)) (node (lf 14027399365) (lf 8412724199592309817390) (lf 14027399365) (lf 14027399365)) (node (lf 7584194605) (lf 1022438072027676698) (lf 7584194605) (lf 7584194605)) (node (lf 3514795) (lf 7674521155976508391444) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 155659) (lf 3506533) (lf 6493947549655459119124) (lf 155659)) (node (lf 1035920284480454790) (lf 125351037157381) (lf 108863462883376) (lf 1035920284480454790)) (node (lf 15638143177) (lf 8486529190285791756334) (lf 15638143177) (lf 15638143177)) (node (lf 8389500973) (lf 1022408385615937568) (lf 8389500973) (lf 8389500973))) (node (node (lf 1812045835) (lf 98964972404764) (lf 7010483406417541988374) (lf 1812045835)) (node (lf 34637904994343) (lf 1144052852743716988) (lf 122059750096976) (lf 34637904994343)) (node (lf 134155184308420) (lf 1080966172667134010) (lf 134155184308420) (lf 134155184308420)) (node (lf 8121131109) (lf 15235481688) (lf 8121131109) (lf 8121131109))) (node (node (lf 12013756563) (lf 1135001673023848492) (lf 96767358402586) (lf 12013756563)) (node (lf 12148170901) (lf 123151745466396) (lf 12148170901) (lf 12148170901)) (node (lf 8523604047) (lf 1026943867054456910) (lf 8523604047) (lf 8523604047)) (node (lf 115457101795695841518534718) (lf 6494001588452941152268) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 2214813711) (lf 1008908580038639674) (lf 114359947362336) (lf 2214813711)) (node (lf 12819325103) (lf 1008900880974135340) (lf 12819325103) (lf 12819325103)) (node (lf 135805324288167) (lf 1022405085738827788) (lf 135805324288167) (lf 135805324288167)) (node (lf 3522869) (lf 8191048001141289992206) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1335443) (lf 3285391) (lf 8191075026037589147668) (lf 1335443)) (node (lf 12416524455) (lf 139646903238742) (lf 120958627840056) (lf 12416524455)) (node (lf 100344827939109294114947084) (lf 9150422829054728552500) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449927727) (lf 1022424878559035428) (lf 7449927727) (lf 7449927727))) (node (node (lf 80999653353768227677749252) (lf 123154228576284) (lf 91269531746326) (lf 80999653353768227677749252)) (node (lf 105015105904783) (lf 95662612267036) (lf 105015105904783) (lf 105015105904783)) (node (lf 103367511432038389123694614) (lf 9298185936127558189114) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8121147495) (lf 5682263784414951669772) (lf 8121147495) (lf 8121147495))) (node (node (lf 712727) (lf 95666572017710) (lf 8191291202118238208026) (lf 712727)) (node (lf 11437512784544167936022) (lf 1135032458745249820) (lf 11437512784544167936022) (lf 11437512784544167936022)) (node (lf 12986944728738600517664) (lf 1135030259721961558) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3547567) (lf 7969849200743446724620) (lf 3547567) (lf 3547567))) (node (node (lf 6375530511) (lf 9060335692) (lf 8117360116132747804708) (lf 6375530511)) (node (lf 4765294659) (lf 9371981911925203976236) (lf 4765294659) (lf 4765294659)) (node (lf 132506789404901) (lf 1022407284896333838) (lf 132506789404901) (lf 132506789404901)) (node (lf 3473723) (lf 7674593210272011567118) (lf 3473723) (lf 3473723)))) (node (node (node (lf 319495) (lf 3473785) (lf 7674701299961603538964) (lf 319495)) (node (lf 12550774955) (lf 1035953265466703877) (lf 8560280146579838173246) (lf 12550774955)) (node (lf 53331750412365) (lf 1080962874132316212) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507192074449) (lf 1022431476434206768) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 95667109314694) (lf 138546786828295) (lf 7674737329858134196246) (lf 95667109314694)) (node (lf 11216124826914795094032) (lf 1035926877187244060) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 16711884953) (lf 136347495546956) (lf 16711884953) (lf 16711884953)) (node (lf 13872496543863466164280) (lf 6124994649384040972300) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10268893333) (lf 98961147199493) (lf 7010510433512864399392) (lf 10268893333)) (node (lf 11585104751532957843482) (lf 8412499018511429255212) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1013431976714698912) (lf 9298185957018279116896) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3490077) (lf 127552744914956) (lf 3490077) (lf 3490077))) (node (node (lf 15100813457) (lf 136347495530501) (lf 7010555472807673069606) (lf 15100813457)) (node (lf 47834058006599) (lf 8264979110216524578862) (lf 47834058006599) (lf 47834058006599)) (node (lf 9150666052579047833768) (lf 1022435872601735188) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3457357) (lf 7969849201842958352398) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1187975) (lf 3506559) (lf 127553281785876) (lf 1187975)) (node (lf 11068532857727317475340) (lf 1135033558256893957) (lf 8560226107782356140102) (lf 11068532857727317475340)) (node (lf 123159329702032) (lf 9372026952319524274228) (lf 123159329702032) (lf 123159329702032)) (node (lf 958515) (lf 15235317828) (lf 958515) (lf 958515))) (node (node (lf 10805715085) (lf 94563771711493) (lf 6493974574551758274586) (lf 10805715085)) (node (lf 483379) (lf 5771984924) (lf 483379) (lf 483379)) (node (lf 68725987057693) (lf 1080989262411497548) (lf 68725987057693) (lf 68725987057693)) (node (lf 1024123) (lf 6051252709085342334988) (lf 1024123) (lf 1024123))) (node (node (lf 102264984453258) (lf 1116991672560844852) (lf 8191210140623480274976) (lf 102264984453258)) (node (lf 1482925) (lf 9371783753541599313964) (lf 1482925) (lf 1482925)) (node (lf 107598678076771388835266596) (lf 9298276031209849946212) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3457325) (lf 6789077437138304417806) (lf 3457325) (lf 3457325))) (node (node (lf 88255274414891845003001860) (lf 126452763508814) (lf 104464745218086) (lf 88255274414891845003001860)) (node (lf 7047028807) (lf 1026916379263615022) (lf 7047028807) (lf 7047028807)) (node (lf 1958115) (lf 1044959918186889238) (lf 1958115) (lf 1958115)) (node (lf 3211609) (lf 118756785979406) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424615) (lf 7969687075554907602964) (lf 77978150488493595035746308)) (node (lf 2751782949) (lf 126452763508822) (lf 122057602613296) (lf 2751782949)) (node (lf 1663115) (lf 9298194936729743179822) (lf 1663115) (lf 1663115)) (node (lf 16175177901) (lf 1022424878290599968) (lf 16175177901) (lf 16175177901))) (node (node (lf 9597722763) (lf 102258473926663) (lf 8117288050842128351254) (lf 9597722763)) (node (lf 34637770711055) (lf 94563100622876) (lf 122060286967896) (lf 34637770711055)) (node (lf 134155184144532) (lf 1008908577555529786) (lf 134155184144532) (lf 134155184144532)) (node (lf 7852564533) (lf 15235530846) (lf 7852564533) (lf 7852564533))) (node (node (lf 83417800140907063963435012) (lf 1144008872412823596) (lf 101165404979226) (lf 83417800140907063963435012)) (node (lf 101716973625493) (lf 136347495612444) (lf 101716973625493) (lf 101716973625493)) (node (lf 53332690051161) (lf 1135030259721961550) (lf 53332690051161) (lf 53332690051161)) (node (lf 140204243271902) (lf 91268860657676) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 4228128791) (lf 1080966172666970117) (lf 8191345248612301635616) (lf 4228128791)) (node (lf 139650796044462) (lf 1116987273641639980) (lf 139650796044462) (lf 139650796044462)) (node (lf 9076870068535266394278) (lf 1022421578413490188) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3473719) (lf 6789122473134578204686) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1089541) (lf 3457393) (lf 90169885884436) (lf 1089541)) (node (lf 15637749925) (lf 1026943869403299936) (lf 8191237178713918963774) (lf 15637749925)) (node (lf 52232238784583) (lf 98961818484788) (lf 52232238784583) (lf 52232238784583)) (node (lf 16175194343) (lf 1044959919126413348) (lf 16175194343) (lf 16175194343))) (node (node (lf 79174300680324) (lf 125353251864604) (lf 96767089967126) (lf 79174300680324)) (node (lf 7010555477762724118670) (lf 1026916379263352860) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 66526426882121) (lf 9371981919621785370682) (lf 66526426882121) (lf 66526426882121)) (node (lf 8523800663) (lf 6789068428839538032652) (lf 8523800663) (lf 8523800663))) (node (node (lf 10134634630) (lf 1080959575597105157) (lf 8191345245313766752282) (lf 10134634630)) (node (lf 8120639529) (lf 1135033558256893980) (lf 8120639529) (lf 8120639529)) (node (lf 123710025212113) (lf 1117018059967332438) (lf 123710025212113) (lf 123710025212113)) (node (lf 3227913) (lf 107761535320076) (lf 3227913) (lf 3227913))) (node (node (lf 10551960982613844508694) (lf 9060401228) (lf 8117396144929766834212) (lf 10551960982613844508694)) (node (lf 13624713411) (lf 9372062976718496792620) (lf 13624713411) (lf 13624713411)) (node (lf 136904835915945) (lf 1022431474152505358) (lf 136904835915945) (lf 136904835915945)) (node (lf 3547567) (lf 91268994875406) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1368199) (lf 3375485) (lf 104463537258516) (lf 1368199)) (node (lf 11745452171) (lf 1117018059967332357) (lf 7674737355146901635140) (lf 11745452171)) (node (lf 62127843434513) (lf 9150593965840568942644) (lf 62127843434513) (lf 62127843434513)) (node (lf 132507057856689) (lf 11812167728) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 3288473615) (lf 783720902088310828) (lf 8117504223624242528278) (lf 3288473615)) (node (lf 132503030849709) (lf 1144013269854748700) (lf 132503030849709) (lf 132503030849709)) (node (lf 14967087307) (lf 125351037157452) (lf 14967087307) (lf 14967087307)) (node (lf 136905775456441) (lf 82472767504396) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10805780629) (lf 98965106835508) (lf 7010555469509138186272) (lf 10805780629)) (node (lf 12819325083) (lf 810742496698466348) (lf 12819325083) (lf 12819325083)) (node (lf 843875) (lf 9298194964217533874272) (lf 843875) (lf 843875)) (node (lf 3473695) (lf 6124985643284297842702) (lf 3473695) (lf 3473695))) (node (node (lf 87650737709102135901454371) (lf 138547525812300) (lf 96768163708966) (lf 87650737709102135901454371)) (node (lf 56630687948871) (lf 9297996778346138517550) (lf 56630687948871) (lf 56630687948871)) (node (lf 893003) (lf 15234924564) (lf 893003) (lf 893003)) (node (lf 3408207) (lf 104463134605326) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1187973) (lf 98965106622469) (lf 6789095455934860443670) (lf 1187973)) (node (lf 11611234445) (lf 1144040758115811430) (lf 8560262136579375169606) (lf 11611234445)) (node (lf 1080987069898621072) (lf 102259816497210) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 811059) (lf 1022439174492110918) (lf 811059) (lf 811059))) (node (node (lf 14027071633) (lf 1026915279751708677) (lf 7969714100451206758426) (lf 14027071633)) (node (lf 12550824099) (lf 131948912148508) (lf 12550824099) (lf 12550824099)) (node (lf 2072797) (lf 1117019159478976588) (lf 2072797) (lf 2072797)) (node (lf 14020088513050675347548) (lf 7305631306099873546252) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 15944730714125) (lf 1135006071070359604) (lf 7969876233336327274528) (lf 15944730714125)) (node (lf 138550948823212) (lf 1026915279751970860) (lf 138550948823212) (lf 138550948823212)) (node (lf 9003074085041039229124) (lf 9298240003512342544486) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3408175) (lf 8117243010447808053262) (lf 3408175) (lf 3408175))) (node (node (lf 8412490009117514285188) (lf 131950455947342) (lf 120957419880486) (lf 8412490009117514285188)) (node (lf 5973352521) (lf 1008901980485763118) (lf 5973352521) (lf 5973352521)) (node (lf 1859755) (lf 1022408385213284378) (lf 1859755) (lf 1859755)) (node (lf 3342681) (lf 127552879132686) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 1597573) (lf 3260777) (lf 84672327663636) (lf 1597573)) (node (lf 3288670245) (lf 131950455947350) (lf 8191210153817619808312) (lf 3288670245)) (node (lf 51132458688525) (lf 9372026949020989390894) (lf 51132458688525) (lf 51132458688525)) (node (lf 1135039063399366828) (lf 1022438072430329888) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 10403045515) (lf 9060319260) (lf 6493992586751244533782) (lf 10403045515)) (node (lf 105015240155307) (lf 1026915279751708700) (lf 127558247841886) (lf 105015240155307)) (node (lf 52232775720983) (lf 1135009369000951866) (lf 52232775720983) (lf 52232775720983)) (node (lf 16712114357) (lf 5903597691702104670220) (lf 16712114357) (lf 16712114357))) (node (node (lf 99516071190675) (lf 837765197262700590) (lf 7969849208440028119066) (lf 99516071190675)) (node (lf 4228325415) (lf 1035951066443415580) (lf 4228325415) (lf 4228325415)) (node (lf 53332690018337) (lf 1135033558256894030) (lf 53332690018337) (lf 53332690018337)) (node (lf 1148553160883421374) (lf 8117360102938608271372) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 6375858209) (lf 1116994971229945914) (lf 127554087092256) (lf 6375858209)) (node (lf 12819308721) (lf 9150593961442522431532) (lf 12819308721) (lf 12819308721)) (node (lf 1908841) (lf 1022438071088152588) (lf 1908841) (lf 1908841)) (node (lf 3211577) (lf 8117288046444081840142) (lf 3211577) (lf 3211577)))) (node (node (node (lf 565253) (lf 3391859) (lf 7010555462912068419604) (lf 565253)) (node (lf 1400875) (lf 1117015861816655968) (lf 7969930293024530235454) (lf 1400875)) (node (lf 52232104501263) (lf 1116991671688069172) (lf 52232104501263) (lf 52232104501263)) (node (lf 16040911023) (lf 1022425978204897318) (lf 16040911023) (lf 16040911023))) (node (node (lf 5301739535) (lf 131948911755269) (lf 8117396137233185439766) (lf 5301739535)) (node (lf 8781505959783715618958) (lf 1135002771930857500) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12691792317210438467608) (lf 9298276008120105762874) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 974935) (lf 7969660049559096819724) (lf 974935) (lf 974935))) (node (node (lf 3825410071) (lf 1135002772535476270) (lf 6125057710773940551712) (lf 3825410071)) (node (lf 136901614280873) (lf 1144046255204073500) (lf 136901614280873) (lf 136901614280873)) (node (lf 123710025113761) (lf 1135039055815114838) (lf 123710025113761) (lf 123710025113761)) (node (lf 3195149) (lf 8117504218126684389388) (lf 3195149) (lf 3195149))) (node (node (lf 1318945) (lf 125351037075461) (lf 104464611000356) (lf 1318945)) (node (lf 55530505183301) (lf 810743595673223214) (lf 55530505183301) (lf 55530505183301)) (node (lf 136904835899593) (lf 1022399588717477908) (lf 136904835899593) (lf 136904835899593)) (node (lf 3342661) (lf 8191147080333092323342) (lf 3342661) (lf 3342661)))) (node (node (node (lf 598023) (lf 3473789) (lf 8117459186528457113620) (lf 598023)) (node (lf 1417261) (lf 1135032459349426276) (lf 8191291225207982391364) (lf 1417261)) (node (lf 62128917192777) (lf 8855464075059188760628) (lf 62128917192777) (lf 62128917192777)) (node (lf 1085498367919587504) (lf 1022435875017654328) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 5435957261) (lf 810742499986800684) (lf 118757322850326) (lf 5435957261)) (node (lf 16174686381) (lf 1008908577555300380) (lf 16174686381) (lf 16174686381)) (node (lf 14899970250) (lf 138546787303500) (lf 14899970250) (lf 14899970250)) (node (lf 136905641107641) (lf 6789095450437302304780) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 14563942553) (lf 1026919677798285317) (lf 7010591498306157215776) (lf 14563942553)) (node (lf 105015911276699) (lf 9150395803058917769260) (lf 105015911276699) (lf 105015911276699)) (node (lf 1892579) (lf 9372026976508780085344) (lf 1892579) (lf 1892579)) (node (lf 3244321) (lf 8191020979543525720078) (lf 3244321) (lf 3244321))) (node (node (lf 11476983971) (lf 5772001285) (lf 8117396146029278461990) (lf 11476983971)) (node (lf 1035937878814244998) (lf 1008901980485681198) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 909355) (lf 1022408384944848918) (lf 909355) (lf 909355)) (node (lf 3244369) (lf 107761669537806) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1253521) (lf 138547525812229) (lf 7969687076654419230742) (lf 1253521)) (node (lf 11879686285) (lf 1135039056553410672) (lf 122059079008326) (lf 11879686285)) (node (lf 16443482329) (lf 1035930175722324026) (lf 16443482329) (lf 16443482329)) (node (lf 2007267) (lf 1022438075651555408) (lf 2007267) (lf 2007267))) (node (node (lf 1543675923) (lf 1035922481221517356) (lf 87971265249306) (lf 1543675923)) (node (lf 31339638464533) (lf 5772001308) (lf 31339638464533) (lf 31339638464533)) (node (lf 69825498701911) (lf 1144046255204073548) (lf 69825498701911) (lf 69825498701911)) (node (lf 14020088513050675347548) (lf 8191075021639542636556) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 51129505521685) (lf 1144013270459334708) (lf 8117459193125526880288) (lf 51129505521685)) (node (lf 8523341883) (lf 1144008871808434220) (lf 8523341883) (lf 8523341883)) (node (lf 9003074083391570215076) (lf 9372081023002843512934) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3522863) (lf 6051225688587089690638) (lf 3522863) (lf 3522863))) (node (node (lf 1368103) (lf 138546787237893) (lf 101166881374256) (lf 1368103)) (node (lf 14027399367) (lf 1116988373153267758) (lf 14027399367) (lf 14027399367)) (node (lf 7584194661) (lf 1022425977399590938) (lf 7584194661) (lf 7584194661)) (node (lf 3440993) (lf 6789077440436839301140) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1597575) (lf 3441003) (lf 7010483405318030360596) (lf 1597575)) (node (lf 7046832169) (lf 138546787303429) (lf 108863999754296) (lf 7046832169)) (node (lf 51132458639373) (lf 837768491838160948) (lf 51132458639373) (lf 51132458639373)) (node (lf 7584211023) (lf 1022408385884373028) (lf 7584211023) (lf 7584211023))) (node (node (lf 13624369291) (lf 5771591685) (lf 7674593214670058078230) (lf 13624369291)) (node (lf 131403519221927) (lf 1135001672419213340) (lf 131403519221927) (lf 131403519221927)) (node (lf 52232641372183) (lf 9150593969139103825978) (lf 52232641372183) (lf 52232641372183)) (node (lf 16443547829) (lf 7305550241306580729868) (lf 16443547829) (lf 16443547829))) (node (node (lf 810731505810817156) (lf 95666437734446) (lf 104463939911706) (lf 810731505810817156)) (node (lf 11437512784544570687526) (lf 1144037459110920220) (lf 11437512784544570687526) (lf 11437512784544570687526)) (node (lf 53332555735073) (lf 1026943867054456918) (lf 53332555735073) (lf 53332555735073)) (node (lf 3416479) (lf 8191183108030599725068) (lf 3416479) (lf 3416479))) (node (node (lf 4228079631) (lf 1144016568389681157) (lf 7674593222366639472676) (lf 4228079631)) (node (lf 1515681) (lf 8855464070661142249516) (lf 1515681) (lf 1515681)) (node (lf 66528037642341) (lf 1022398488803180558) (lf 66528037642341) (lf 66528037642341)) (node (lf 3326265) (lf 7674584203072756809742) (lf 3326265) (lf 3326265)))) (node (node (node (lf 1613957) (lf 3375481) (lf 7010591491709087449108) (lf 1613957)) (node (lf 3959775267) (lf 1135030259721961479) (lf 8117540274411494113342) (lf 3959775267)) (node (lf 100949364644900102929432590) (lf 1080962874132250676) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13577312605488510992464) (lf 1044959919260631078) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 783705509597364358) (lf 136347495137287) (lf 7969849206241004863510) (lf 783705509597364358)) (node (lf 62125695688749) (lf 98961281417244) (lf 62125695688749) (lf 62125695688749)) (node (lf 15101272265) (lf 123151745400908) (lf 15101272265) (lf 15101272265)) (node (lf 139654621749478) (lf 81373255860236) (lf 139654621749478) (lf 139654621749478))) (node (node (lf 5972893717) (lf 1144009971924451374) (lf 8117306070738196004896) (lf 5972893717)) (node (lf 1116994424494424216) (lf 6862972516317008347180) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 123709622460577) (lf 1144052852273938518) (lf 123709622460577) (lf 123709622460577)) (node (lf 3195157) (lf 118756651761676) (lf 3195157) (lf 3195157))) (node (node (lf 6509830169) (lf 126452763508812) (lf 114360215797796) (lf 6509830169)) (node (lf 125907571876035) (lf 9371756733043346669614) (lf 125907571876035) (lf 125907571876035)) (node (lf 9150666052579048063176) (lf 1022418280415428628) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3342663) (lf 8560117990604973473806) (lf 3342663) (lf 3342663)))) (node (node (node (lf 204817) (lf 3383707) (lf 118757188632596) (lf 204817)) (node (lf 11068262641749675245580) (lf 1144039658738401380) (lf 120959433146436) (lf 11068262641749675245580)) (node (lf 101553901350691461164236816) (lf 9150620987438333214772) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1085497268139327664) (lf 1044959920871243838) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 9731956877) (lf 94563100622853) (lf 8560289131788860375062) (lf 9731956877)) (node (lf 8855234388183685070992) (lf 1116994970222805020) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14899822746) (lf 1117015860944044108) (lf 14899822746) (lf 14899822746)) (node (lf 1121531563521802424) (lf 8117261023746805940236) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 3959660571) (lf 1035926879268028468) (lf 101165807632416) (lf 3959660571)) (node (lf 1532077) (lf 8412553061706957799468) (lf 1532077) (lf 1532077)) (node (lf 57731139018789) (lf 9298194966416557129828) (lf 57731139018789) (lf 57731139018789)) (node (lf 3309861) (lf 5903633721598635327502) (lf 3309861) (lf 3309861))) (node (node (lf 55528357437477) (lf 123154362794062) (lf 7674701309857208188966) (lf 55528357437477)) (node (lf 1646665) (lf 1135002771931103278) (lf 1646665) (lf 1646665)) (node (lf 1958125) (lf 1022431474689376278) (lf 1958125) (lf 1958125)) (node (lf 3424599) (lf 8117504219226196017166) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1646745) (lf 95660598853637) (lf 6051252714582900473878) (lf 1646745)) (node (lf 8707655931444491223180) (lf 1135043454465704056) (lf 8560262142076933308496) (lf 8707655931444491223180)) (node (lf 16443449493) (lf 1144016568389828666) (lf 16443449493) (lf 16443449493)) (node (lf 1859763) (lf 15235416144) (lf 1859763) (lf 1859763))) (node (node (lf 10403094675) (lf 1116987273641295877) (lf 91269800181786) (lf 10403094675)) (node (lf 11363716796102272647188) (lf 131948912164892) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 8523620447) (lf 131948912230478) (lf 8523620447) (lf 8523620447)) (node (lf 14093884496544902529118) (lf 6789140486433576091660) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10478164982626875817996) (lf 102263507501114) (lf 7969930276531855818784) (lf 10478164982626875817996)) (node (lf 516143) (lf 1035922479140945964) (lf 516143) (lf 516143)) (node (lf 108203214782563847118798886) (lf 1022395190134030348) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3309873) (lf 7010456380421731205134) (lf 3309873) (lf 3309873))) (node (node (lf 127005338443943) (lf 139646903238734) (lf 104465416306736) (lf 127005338443943)) (node (lf 14564270277) (lf 8486511175887282241582) (lf 14564270277) (lf 14564270277)) (node (lf 8389501029) (lf 1022439171539320858) (lf 8389501029) (lf 8389501029)) (node (lf 3375461) (lf 8117243013746342936596) (lf 3375461) (lf 3375461)))))))
set_option maxRecDepth 524288 in
private def p38758 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bbc1b08c688e3f214c3fa46efa77231ac9ca8509189e4f444b5935f27124ee463593950a12313c62093d30bea177c3908c63186e4ee46359395189231042848c4f2706102c38f87290f9a10e42e083c518be1af4377471fa72a4ee46358509189e4e0c3f9931d0a511bbe37385950b1a07dc2cb863f105220ac41787290e3e1c8c3c487cd10a21fe421e86ef0a52063433087c78cce064c1934721a77231ac9ca8509189e31049e985f50bbe1b9c62493830c1e182c5ab8c3718b2102c2a6868b0dde213c42a88570e521c8439187cd1036200c3e384390b82177421383c518be096435e85630b2e16329e9c447186d25ae6248c4112d6155c2ac8c5f07ba0f3c739535fa7a24ee46359395189231042848c4f270625ac4b3935f177a02ec9e985f30c6218d46318c5f089a153c1e786b3087e1f44390880f03f616029e9c6e7272a4ee46358c410a12313c9c18409271230dc30284470dea4f3c21e535f871a18e49af53d1a77231ac62086190c5a18945de8c5f071a1af4388535f8be61354207840d26be0d6a9e7c84f279b217c3e653378a9e4cda9e5c72910ba4f261c193c2a78f1ab431186fea7871ba43fd53c181c603029dcd36127714d7e177935ea7730d8463486e927824f0c42e8729109e4ee29e2c5ed09b94f0e9c192daa78318a462053bf824e0c9a9dec3cf0af94d861b0936118d14b3e2728609014a4b3a9ddc40101054ee637a8605186d4ede3988062a76b17c426e4799907a1e629d9c81d10a61f3a9d8c7ed0f3b1fc43ce53af871a1c529d6c61d0dfd4eae319865aa75320842ee53a78c621c3a9d2c63305614e564b3939506be2d5c0b28acb270630dc05880a51e894e8e09390e0a72b4e549c1896b12ce4d94966835b188230dc1af838715962d5c0588bbd018e029405d8ea2a7430f3c93b536585de0bc49b284dea73f13a461b539d8e3e21429cdc4490c894e6612685f2a72f12a4245539582ca103c26f47058dd21c129c9c07b00fe07229c8c6290e094e3e2728c36a71b18c438a446b88d61f329c5c12721851fee35887028e4b1c943fd538989c630da9c3c103025d4e1630e92daa6eb181c9ba86fea70731242818c40a7030e243895361a6c230da9bfc62b0dd21ac41c08700a6fb1ba4377937ba67e4de637486ad0c461c029bbc54f0b014dd699f86f4a6e70e3438853718452088c2b8536f8aae156c102536d8e52206c2ee536b8dee1774427885f10354da62079364a6cf027c0b19365881a00b29b1c4eb09b14d862748acaa6bf0bc4016535d8b3215fa9add33b10c54d662ac855b00594d5e35785010dfd4d5642b935390621f1a9a8c641269f2144429882aa69b4a7c414476d8bfa4ce4320876d10be20a29a5c61d26931ba438053478aaa1a643088570a68b45a482781751e594d0e12682b4a6830afc322533fa62e21723b7c54f0bba207438f876f101a218414a8581086e1c1a99ec85d0f471ca442786f08eef153c3d187a70e3e1c8c3b7880d10420a542c084350bb91c9e39387768ee31dc499dc845101d4ce611c82bf05214a9695285dca66f0f3c2c05335902220c43f0533390622082998c2e706854cbe2e885db0c8a0a1421e532d852a176c21e532b847a0b9c1a55329829a04a2993c5f9264b1b9c37853238d364c8627786faa63f31ac37fc6e90dfd4c760de8acaa63713c498cc69b0df54c5e42f884ea62b20c43b953138ee620c4432412b818e0314010807702554c461018637040d4c3e02782030c6e4bb2398c8270e614c361d683d6853f013c2c2829f04094c2e01e822303a207c2056c03904ee02b2080c1010d014c2629b865aa30b0fcc1f79184a60f00ec0a88082a60b07440f7517b8aaa15641e1516ba2d60f8c1f0916ca2d745d41f4916aa2e74c148bd83e122e54c161f383ed22d50f6602783d8a607087c10d9138a60303fc08f435982ce0d6497fc4d50be54bf607f8151023d0f66103802b07b14bee1fb846ca5f301441fd8082a5ef465c31e9186a5eb155c35e8680a5e709e497752f1869e059a977c03901591d76426875ca5d7013c97552ed8446013c0e88206a5d7081c00a8082a5d3013c1128208a5cf1ae497052e5869606d4971c7a310a61d2a970c63907161c4296fc379017606c296ec33b067a020a96dc6e90d620e0c38352d9880a020a2e6c5cd0dee213c39487a1106a0d0c2ec86728b9b17342e88673068620e442287a4a5af13ac2608544a5931ba41be92c925721c1a96ac40d07ad4b4e42f87a0a5a34b0c291446b90be1fca232c46500f611aa967c4470816109a966c5f109bd4ace30492b2a55f15343478603255d4b2e2aa856ea5931ba41be815f258f08ec1a352c587fe1b6a961d29f0fe54b0609381aea57f138426e52bd8d1a181c37852b58dd24af2955c6e9256a1ca442792ab0f461c7c43092bd8e061c1433085cb0de14aae1a2866725554aee27f86e902be139c95a8729109e1bcc33086670e060d1495cc861256f214c3d152b58dd21e8442e83450cd61c0a959c0a504cd4ac61728342a55f078c2b352ad888e148a295c1b70a554aae1a385d10de14aa60de8526a54f1ba431582390e02177443092a590a62072951c6850c0a1bc2950c2e706914a7e42f885ca53b1c94433529b814a05fa1d8c3b107b94a6627784d68b8313d420583cf087116fe2df80810b81) (ReplayFast.packedGroup 6 0x1ae498f476790621d9a8d9c1e32365512e2608488a89305bc6f55443a1ce406c0b78ee88de71b9c37952b1847a4ac2a1ec5ab0d765072a18d42b03ee0aec148542da0563bec0b790f6a85716ac3178656a6bf078c8d5533382ea220298bc6f1262e4d7a3e9c8310fa547a62ff854d0d1a1b9c4d091e9127a08f417283430f42217c3ff884f0ac21bdc20989d28f471e8c3d051e9934224f411e82e50686189c9994805a3d215ec9294397807e506c52b854d072e165c2d58a69100a19dc33f85ef0bce50644b7868f286250d416992e7120e2a1c30181e30d5a188c2b187ff10be1e84405943d0afe07dc1585419807600f4a0c4805872e16ac5348597007e506c52b807100de00ec01e942b285a18cca1a890705a64b9c32d8a872896512431186ad0dd2180c2a6868f0ac61ffc401880510be211441887a110161d943c2943d0afe07dc1588237049a266c1729442a89701c4037803b007a078ca24c96f0d2e0cd4189867d0dbe511e29f81c8a85b50ac1cb85ab14d2165c01f941b14ae153401d8065002a00f40398937040a189ca1686b503f615fc405885f0ffe511c34b833506260ba41ca899b06e6466aa23c597007e506c52b854d007600e40098015007a25bc34785630c06241c16b827f0d2a123412386cd288b0bcc34054438692099c17f816f118950b61cb85ab285a29a2a20c6eb047a0dcc1a1543f90d24de2a15c3970b5629a42cb803f2836295c2a694310c6650d4483860305a64b9c54386ad0c4650ac4b7868f03c6158c3ff880510be20c43d0880b0f0a15fc0fb943d074a0ac4194824d05f20b9c4cd543d870e266ca1dc23b266150ae9738a8706ba266c462942b259150e617c9437900a20c43c25435807200f4167824304fd50c6a18807300ca0e5c2d58015040a24dc534803d286707ec8d15431872e16ac5348937285b189c2cb803f2836295c2a6803b007a50c44b78697066a0c4c1b3835d05c21ad40fd8907133615fc11c86eb06e650b2a18c3970b5629a43138597007e506c52b854d007200f40f1890705ae09fc11b824713361bac17286b503f60dcca17c57f285b4fdc1a1542b8a0e27e2a14c5eb0cb5509e98a87a6872f0e5c01e8e31072e00fca0d8a571cce157c7485053841e38fa828c6310e2140ce01d803f206641442bd9052a84b217c3d08342a84700e401e86570bd609fa8e9c2d704fd10d611c860303c610d21cbc695072d466601e803f233247642af91d2a83b18bc2c74397a83a2a1c35c86310dba195c1cb8710a83b50744fc5421807600fc246848f09521384291541da83a1404510541da83a507e31982d30cad50763148937283e1ac416b941ca83f00fca0d8a5700ca00540398907283e29a435d862f0406163aa0fc07300ca00542bc820500ea005c1eb86ad0c0624dc11c801100de030c31486e9007a0e040fd84350eee078c998896f06ba266a21ac6ad0c521ba41c081fb1f3a467421a876ea8371554a0d541d807200f41b3896f04fe1ba411b824713360dec38382e510c24adc1a1480f901e21143e8541b8d2616c42b75419866a0c4aa0bc83110095056260848ca827188c2be472f907a1cbc031445d88ba4fa69f48062a823200c4228854a81f052c041540d8996020a41bc853106e19caa05c431281312644ec5407a8060444a02c7e70e7f213439f540387d612f2a00c75703854ffe26593fd88c6020a9fdc32110c64fe6422878c9073211441c86728fd320f43f4473d90961cf29fbd3b90f4d4cd635984a1266a15f239bc84d0e6d4fd60ab80ed01054fce20186daa7e303bc0414a2f945a28bc04153efa56e1e2a9f6c4bd0e63018c39887eaa7d34fa439753eb8fd24fa641e87d6a7cf0e7432b4a5f94ba297c04153e5873a1b729f1c0e501054f860ac8082a7bf0b4c1d253dd85ba0b6c04153db859e4f6631982b4a77f139c0de8528a6e70eb4243531f8c724dca410c6bd0c6a1c423fdc6eb06ee1fea3efc6b7277d1c0642287de8ddf1c0461385e50ddd206e0528eca8e0330dc380840b18811c063808c690bc6206c279929890371c04634860d18c6184462c8c371882112430f85f50a9a18545ab823b0dd6177440d885f105218fc2cc8c5f0b2e208441888650bc2177c9e983c50b1a1a8c35e931ea7a7187c22485dd276610e29cac7fd0fa94cf60ac823112d703c404147238f5e1eaa380c96b0e022d5c61b860f267a31ac9ca872310ae214441888530fa61fd42798c3718c6142462784651882111c294840b0c3e4a1421e84d1030e44a29cac4e30a12313a99ec96b09e61c045ab861318b21a2c3078c630dd617d430e86b1267a1bfa4b5c70116ae4f4c63593950e46213c42f885d0d6225aa9ebc2cb056125ae3078c630c3a25aa9eac2cb05694f4e3808b570c2631642a6860f18c6177c38a870f06e21a8c35e8c4918be186c173838b177a049c0fd832726ba4f463c793b9906220429cac5e309c2135a380c5e3272a217c427870118d61c8c2708c3709c6313c28484d68e030ddc9ca885f109e08ec37585f50de21984333868b068631643d5860b0f5e318c434861d0e014cce2ee93330f4d4e563d09388a6631bac1bb9330a71308ec9c1c6eb05ce0dd41a1535f90ba1e8498ec6e90e0219ac1a1496b8dd20ddc38047cd82be2b2a394d2d3109d1c8e37585f50de91c861ca87108ddf)) (q (ReplayFast.packedGroup 6 0x1bc0388065283e16ac06192e7072e00fca0d86f10c0e1dbc4c589591492297411d868d06ee20723b7c06f00e601c4a0f85ab00ea4bac16986330186165c9738773056208dc2f8887b131a0ddc3b7498d8d16153430386e712ea078c2b1944f1006217c42287a110aa4a8437b815d257d1dce3458607283e16ac2cb863325ce1b9c1b8877310f71a2c2a68607128626344d081e30c46158c4bf87ff0a0e217642f885d25b5214694f87fe8edf181c373868b0ede1dce11d877312ea257c40ec6231ec11dce11d81e305ca5094a27476f807a1dbc4a146f180ea01cc037807100ca507c2d580c325ce50d41cb88d511ee236c486868d0b030ddc9bd803f2836515c47840c385a618cc126838725d60ac2032c397007e506c032801500e61bc40618697066a5064170867d04060d9c36e943d0b2e16041b8945110221dcc1b9837712792046467837311b51606373803b007e1604303877304760d0c3d087a710be20c4427881110a22074495485190a229243bbc54f0eed2146373803b007e207634586f70f1b138424747778c4e1ad481947738c0e1b9c4c58915131a1534345823903f6189c35a857f1016203442f88530ffe213c40e878d0ac1160647b88cf11b6153c31386b503f608f4a1740c3872e1bc401f941b018651442c0891312b2250c4ba85ff0e3f1a2c11e87728b03030ca2883970de200fca0d868d0b02181c38f892b1316297411c877386f63fd238fc3970de2030c2c0945103c61c7c48a893d06ee1dca38fc71f0eed1e3637b85dd082625ea3bbc03d0edf078c8db4581a8a21bc4373803f28361604495898b11e2297416b942306f618aca158597256229243d3854f0d5a20c440890328b031a34a2886f10072019400a803d00e617fc101943d0b02233c48a893d125a0b5c13f83770c4608dc7b045818de2160438fc373070226822c0c06500e60054101943d0bfe1a3437886e7007200f43b744358e3e2142061c3970de21b9c01f941b00ca00540398371040650f4061891312b2250c4af85ff047a0b9c1a181fb0d6a189c3bb894c818701940398015072e1bc4101943d06e21b9c01f941b0b02181c061892b1316292411c92b103f61ad4313877713c5030e1cb86f10b02181c171868d06e21b9c01d803f0186245411d83430f42217c4278ec481870e5c378858103c6153400a80110c0e1a340328073040650f41b886e700de005c01e807504721e3495887a110be1ffc3b1884f289e159c13386f70c62107c06183d7137e269421a89d28f1b078ca1e803d286626322c0c06500e60054101943d06e21bc4373803f28361604495898b11e2292495882d70a9e07ec35a86270f4e508c4188597102215fa2c0c2e30d1a0dc437886e7007200f42ff8581119e245416b827f046e22041a187a110be213c37b84e9123516062ff868d00ca01cc00a8203287a0dc437886e7007200f42c0876f8f1a21ec16b827f046e425c3b792b10f42217c42786f723471384785476f8c561ac44c6897b12fe07ec205876ea12f18ac2ff868d1ec23e72819c1fb0afd3e764c68987111a139c9be458180ca01cc00a8203287a1bc403780110d724e9c05f85090bfe0dc43738581047a4ac47ce88f703f61ad4313877711c93e76318806f00ea0b5c233865a8b03004c0388065025217fc34683710dce00f44c6898703f61ad43138f9d0b02223427386f69feb18ac7b0c6e7262d3c2e01d803f289521ee34686e7007e506c46788db11e24ac42ff87a28f1b00fca0d8a5d121a0b5ca11942b0b2e47a453746f18de21a5c17494188de301940398015040650f401e8039048e00fca0d86f128a201940398015040600e401e803f0f1a21ec3588f0b122625644af862b04720e042a681fb23ba466c784855f04b615fc3b882909e1701940398015040600ec01c803d1e1624ac524838103f6466c784903104b60bdc8e3839d23a13c2e30381e305c61a340328073002a080c01e87731e160be418b91a29e171b9c01d803f0f0e1ebc42d8ec58dee1384507c695091d21ee01e893d12ea297453781e303f60dfc8cd478d8dce00ec01c803d119e243446a88f111ee18ac1c086b10d1a17fc0fd919b1e1240c42c086f702f621ea3b9c03d236d1bc601f941b00e60054032803d0072091c101943d0712514c1b886e70de224ac4ac88f1149208e417181fb257a18ac358885710aa213c418884510be1dcc3c6885d052a515419346f1807e506c039801500ca01c401e8039048e080ca1e838928a61ac40098129002201bc05f83710dce17fc3459033141e244c4af862b03f63e74762883110ae1bc2762c2390a9a00e401f877310220a442bf825b0abe3c2a507c01100de019405f803d03c63e74762892d141e049c7b083930512425a762c03b007200f40fd8925024e3b147fa8395266641faa2dc54d0ffe1e042b182f90b2e0ca436e50338d1617fc358801100de019405f8371287a1b9c01e88cf11aa23dc31581fb1f3a1bc42c0c2e30a9a215c42a8831108a20443c685810afe0c7c1e285970abe0bdc81954598d16515e2ff9324a8ab069c3835453802601c40328129002201bc05f8073002a080c01e893d12ea29744868a6f03c607ec7ce543d8aae50f27ced0951f3a0e540c69136848f0b5c123827ea8a31ae4828544f8a9a1ffc3b1856304c2165c15d8656a89b) (q (ReplayFast.packedGroup 6 0x424a2b7c5b70add52369dc883aa917025c05f54898d2a131436f5487a73a2102a42c1032907052c0945481888610e2a3fc2350b8551f6343859b0d8d51ee34686f2a8f313c42455477856a0adc1258206a8eb1dfc396547382a2047aa38c2e5068951be179802302cd51b604b80c6a8d7040408f42c78e5a1dfc16352b1a5624a5aa34d0c50932490a41ac221042620d2995c6e326561b7aa33c4ed0df5519604b93c0a8c7025c06054618206059aa2fc63928bb1ae4387545b89821b8a250c6b310ca218c9dc8701104e12842cb84a90dc5515e1c594558c721c52990c6990c224c8294dc1bd2535511e271943f8c0a1bdaa09c4470b814f4e11e93d2a7ff184498d53d38dee1ca41a353bd81ca03129d4c0ef03914df63928522a6f713ac26b53759f36063c7b953398466170a99ac10302510b26396877f05914cbe30284e326f94cae34985c2a5cb12ac36252c7847a0d2a962c0e301894ac691486c3251d0496952880c8247048c09287190e39126e357849aa5431a3ca2d529d8092511a8e3c40b27a53b16316932e90bf1b9c9ba48538dd64b922e6c6e70b992136025943e859b0b349bd484b8aaa471a422c54f2669210e23093fe8edb0afc3b6483d86fe4b122b7c5550add20ee35993bc8b8318942e048358a9e4a72418c1771d8920be37592b0904f153ca0942478c1e091a412c6eb258d208e310933882570134095481f86e64caa40bc09125e10d1e37583468ac315342b0410f8066043a2bec54f0af9079601a81e483cf00d40f343b9806e0ee21ddc0370775029e01880a6815300c405440ab806202aa089c033022502f602180bc83fb011c0fe4115806604521dec03707790446019811090171bac95043d380920f4a1e8c04907a11c0e37487028aff153c2bf47c390a61f0a400c85310011d6e42f875a8ffb217c40547d9904e205a3bec8270ef91ef641387d88f77209c3de47b5907a1ed23d7c83d0f751e4e3d787928f0f1ebc3c3476b8f5e1daa3a9c7af0ea51d263d787488fc71ff43f147c98ffa1f223a8c7fd0ea11d1e3fe8746903320c49d443ab90620eaa401c831105d073e42281ce8fe321144214783908a1e0a3dbc84510051eb63d687b68fdf1eb43f747db8f5a1f6a3dfc7ad0f7d1ece3f888188eff1fc43bf47618fe21d823afc7f10ebd1c6e426871a8f6321343d9471990961c62339c83b0ce51d6e41a86728bbb20942ee473590461772399c81f0bb90eae3d883aa839f1d6c0e740638e6a018a396c73300c51cae39680628e3b1cac031400f8e3a003a38dc71b001d1eae3d587af10d21c1a9aec61b0a9e4d729c8c6e927210d0e375834286971bac1a543458dd60d121a4c6eb06911bde37386f68deb1b9c37a52a38dce4a8a383c6e90e0d158e2a685628acb15342b245678a9a159a96ac05125a94c5e0259316a653013499454198d2e50629e0c04b278150762ab941ca7b7090c9ed53af8c724eba14fc225053d4c3e111930ea623013c98840ad81d202b29b8c55526e14c36028930ca70f01349c353578c524d5a982c22326094bf601d92fca60300ec9804203809e080a102c04f0409081e02782068417013c10543dd80a20f721ebc05107ad0f5602883d487b701441ed43b180a20ec2104c04f041107be01e81ee816300e405840af807202ba0edc55b03b50ece2ac83b2823f00ec08f40c78096031a2cac5570b2904be026812e825b013409640c58096031205fc04b017d030602580c0816700e40594129809a04a22b8c5550ae115d62aa85748b27155c2c945918aae16422c7c5570b1d16362ab858c83db00f40f641f5807a07d20f8c03d03e107ce01e81f2878700fc1e152bd8dce4af22b9c5550ae515de2aa8576a81b012ca06541b8c16506aa1ac60f28694dbe027936ea2f700fc8bd53b3a7661772a29c4c10a951c6638c800ea88f0374a23544f8d72512e34a86dca88f0f8c22e543f817e0264a19c09b0be5482e908920b0d8647daa17cec31fe605bc83454258d020424a0ac5ef2829501e09f8037280d50562f680a126b114be2978466a53b188c2bf47d58dd218a421e8707253a1f52a06c0e5262d4dee12180e501d60acc976827ea66719dc33d86daa62f026c06047898096013c159449b85c61ba434781e305f21e1c3c087af10be21a441d87890e0e19cc24d8320a58b18ac28380bb25b64c4c14a51e98a0e141468151dd8d2616c436d51d18c06078c13051c78ab617bc0f8827ea12f102c223843ca0971a5426386dea0673f3c14491e6900b2014930456f8d264b142b74ff5a08a05a488746e58d2a5052371c6e30cea1b927cecf29209605d48b24edf89925032762c16902ea3b7a4c6c14d02961b7a43dc6950d01207640e817702f23aea40ed06102ea3d023b7ceed203e05ec8b246f18992152c26885488b033f2c91d843124650e5e878908f03323e5a061c695098a1b6a032c07500e601bc038806505a618cc32d941f0b56030c9739435072e00fca0d86f10d2e0cd4a0c867d0dbe16043b7898b1492297411d837726621eac3d7943e8edf181c345876f047620723d1c6e70f45207637387730dee1e86427885f0f424e0a3b9c03b007e1e323b7c60700ea01cc037807101864b9c16989a10ede511c1d2476f807600fc1b894151f39160601f941b11ee236c478890d0d161602378c07500e6) (ReplayFast.packedGroup 6 0x58169908ab6ac0718742fd84530c7d580611d8342a9632a9c2718605175a52c2affd39d0de952c63458aaf0d0a2ad4330868309fe4f1c9d68ab1156616a430594b1287957f611d8a8aabb71874352859f2bb64d22960c40d07852f761c192c0976b57842fc86f5264a13a433286850d1a2f745da55fb86fa4aaa5eecbd717ba130419a8bd32a422f545ec9357079e140425055e9abd22192afcc751035d57de2b6848cabeb200441555f38b3e1582af8c6850d1a2ef2af7c80110815786af085f92bdb138c37a55eb89ce1bd2af4c8030c81579e94f86feabcb1a3499255e3a69a1bfaaf0d5df09ce2a9aaefc5f90de9577627086f48a57110c29541eb8c2607aaaedd34d0c7d57663bb81fb102a1e4c193549b8b5e526c2ca55d5abaa4ca2aebc46d0b560f6aaeac1052ba71b4c3668680aba3052c36b86d12b9f04a4125c1050d01080612582010c6e0ac2ae6c02729c1572e07b8112aa47170ca9185c8ab931e743a155c78c2615c2ae2c14b044e0cfaae1c0d30062011407b872b0e7e5702323c64d0c8e17caae0c175022156fe07c8169022156f62008568ab77182c2e255b98d3e15daadbc3a707711c5e31a8716ab6b148494755b38b8e56c603e84ccab5f01dc26655ad81d611b2ad5c3fb07b556a633a848aab4f055c26652978c7a4a5aad2c10326514d462fc9350ab470f9c39755a1824e319c86b559f88f61a022b4c569078556760d39086ab37041c340559981ee04420eac1d503e10c26184811eab2f088c10155958db20cfaac9c091015d564604780df01814c7694f92d32639563e334866f2b1b4d24ac5d2b90685562607580aeab0f08ac0f85351a6a21bda9ddc03f277556163f18848ab0719ac1a15581819e03348a8557f81b603447c6557d87de39eaabdce6b1c7a15ec74247b38e5a1ecc2d2530d87ea4c32abcc7f110c54b7e1bc823d25be4b8c1a355778e0a4b0c294556d83f620f2aa1c6070de9170627784eb0b812eb699f86f48b832eb42e084e106ba0d7caa18d55189a2e54a97884f253e55b2aa1c35f09c2550c59a8d1b19ea2eac96787c1253e5472aa1d5432aeb4f2c427556b81ce02ca633c14902592eb62e08d571afa13841ae835f18ce2eb4a97885726a655aaab9c0e1018955c606f80b2aad318ac38345c186c21702ab2c1991f2154ae3c182fa8b8314242e05355888e334a2e0c4d109c254acab49355037a2bfc586838906be049c35b882115362cac1ae83cf159254bc42b88550fa61c0425285210b822bbaa95cd551a16348c1c4835f0d6e20845ca8d4b06ba181c1e78625189a547c42b93b926ee07ecab28c00a6ab1344270956926aa049c1af95150dea215c42c87d30e4a149c29484a9095654ac35c8cf3088e3462a95c389263e1c442f5861906b654ac33c82f10dbe04bc1cf9092aad3346c69b8b3507120d7c4108bab1ade33d422392cf0b824f343e0535599a60d7c1ae86052ad2311c9aa951eaadf086c9db556d9aae5474685556b966e33dc68e92cf175955a65868b8d19fe4b3c6695567871a55961269563a63e19f41ad55618d0a1bcaaafc24d06b5556e9db955aaabb1a94381555b8fd612e2aacc6050de9555e1718320aaab08e41495553990e111c63c55518bd60d6aaa7c1dd076a15daaa6c6a52a69552e0f1868f0ac555261c28702aa8b0e14aa255478cd61c1aaa2c62b0e09550ea8a86f4aa831a9c41c553f8ba21bdaa9ec243056954563029514a9731ae4a5c553b8c720e3438b553986a21a02a9bc1fb0fbd1e6605d840b052a1c9c2ee477b8ef61e6419955358dee4cfc381553381761102a98c69f2595164e3498592aa5f1a34a92552d8c0a3372a95cc131a3233cc05d9096aa531ae43895527811e00b2a92c6070ded548e35d8594aa431aeca8c551f8d1a1bdaa8ec62925b5546e35c9518a9ff0b9ca7f55198d2e0cd436f5517828e04a20f5c1eb0ae154563038b72aa274d6c3bb55118d6a07ec3bb950fa7a20c7aa86c54f0d6a20e2a85c37519690a4e05d862d052554260c28189217d1d6e3ad884eaa0f0b9c3ef550583f6479aa81c0bb0c5a425aa80c685288d53fe1718c24a9fb0b9c1a254fb829a04b2a7cc37f06ea2f2aa7bc227041153d603c807d039153ce2cb8570a9e30554a77c1c900f20cfaa76c07b078553ae1fa83c2a9d3122c24494e78d3a0f0aa72c07708dd538e0af834484f709ec2f954e1829204a2a6bc4ff0c524e4422394d7212d537e0f594dd8c2615daa6dd2c30a4d5366247815707fe133295dc37d2575535e0c98528a9ab0ba4340445ba7d2116aa69d39d0ded53462ff868b0ded533e04c80c68b271aec2c954cd90b205fe3a3817ea5334a642f19322a9971af431a870ea993165c2c654c7866a1b72a62c4ab0a4d1ebe3d787d6a987165c36d54c18b2e52fe1e2858c8b2716a42c685930bbe18dca58d3712962080aa5ec4ef090d52ee35d94b989821b6aa5bd33f264952d631b858ca96707540f654b183a215c2a57c3ad07a94df62719447088e4df442c54ada64a1ca41a254ab81763f02a54c6350d7a0fe4203858ca94f18d435e85950b1a08a42e454a5830a4312a51c3c3090d52861c58820a93f461c8be84311f3552761148202a9370764101549982020c0c08f549787721eb403154958c221a6437d549390761b14a48c7fd107d523e8c6917d0932)))) (q (q (ReplayFast.packedGroup 6 0x56b61fe95acace32184b37d2b706891de62aa855700da01ac2e1471b8e361de26e4d66f1b2e05d46e4566f82ee05e46c0566dacda385c6cb817502d63724b158dfcacdb59b46c3816d02ee3614b158d80acdb05e40b9817b1bd658ac6dd55d19d1205b4ae8566b840e0ac2a3ad475058959a60758466a7e719ec33b840527e5599e2838cf8acc308b40f856598d1e157c17c56579c16381417b8dba9bcb39bc74184991bc94a76218929caba33804744817702f237346cd895b81fe1eee04893588f5f15542ab807f00fa170a398c4050ca603c423645a38c3a1a949a441eb8d3e07aa029c04500a63dca2c5c731096d0f663d7845880af177c2f282b480ab1eec3f540539b6a01240238fdd1f5e0f642c4858b12b6014c36d95d10db9014e6da80471f5e01247ee83d90b16256c125805326523f9a029d6570aba014c0238faf2b8a3f046da80491fba0f642c5895b049616247f7857900ae015436185a30fb21facb2c8128acaf014c0238faf2b8a3f046da80491fba0f642c5895b049616247f7930b1f4659847f386c312d2595c17b811f1eb559960ec82f2acc3011c7d78db500923f741ec858b12b63f5e125932892b701247ee80471f5e0f642c48fef0b16014c6da86790d2a1a74ae2930b1f823e8cb308fe72b3e11fc7eb895b1eb5597e30992ca87b3011c7d780491fba597c103802707b204a2b30c69d0d2a59843618fd712d2121417b8f5aacbf01247ee808100fa0f5c0148128acbb03f408f47e782ba4d8a029c0471f5e01247ee80532cba052c0a683d91f823f9c2c486c31fdd014e17a800300a6597408e96591eb61f9c39f8112acbb597435080471f5e01247ee8db52cbd59660298057029205347cd8fe72cb212f2b31c0fd02515976040807f0d425972b30c6c30abe294a4adc2f70abe256ab2fc1290052092c2c583d6acbb011c7d7965d040e009c094565d808e3ebc0248fdd1b6a162cae743d980fe01f41ec565b844e081aa8bc0fd2a2d59660248fdd0a1a14847f183f707aa00a4094807708cd595e0a3814b1eb60bdc7e0565583a207b2b29c0e925dd59462ca949d0b19593e2bb822f25955936229844d17a558ae0a99300abe71a1caf9548d8d7258aaa33c0e129152a8ea468ab328ce2aacb258ab90a0a2a8ab25c3892719592632e83a30dc5591e96e80830b7a1b8ab22c507278d590e3589348954755d41ae8aa32c86591455b55e7abce20faa6ac6a129a9591695e835f1515519ea338aaaabc318c4b1544cbabc21b8c26484cb0cbf4f7432ec65f0bbe1972af0c4630a66118496e86e2a8cf5784a338ab70942142455c8aa926ae21849ce8aa70c0a4c9241dc54f10755786af0850aac875234b20cab32c6b183499156278c0e4c92af0caad2bc204b40a5814d291a2acc1c4945106ba2ad455184ab065a4892af0d48d1566049c5548aad071251444108ab5156212ac1e7962721ae0fe486654bfa90e1b12a46d48d0d6e2aaaa46d48d0bf62a9aa46d5e11572523455696412c6a590c55584f31552187c22696450c7e165caf08ab90d722ab4554844d0c3e1284553840b06c22adca2388570fa6504c21c94bf1561591635c84a1105620a49ce93cd154e102ca09944708722ac455b83c50aae1a442c6949b0d01590e5568aa91556128455a84ab29262ac4af08ab907122082b20d5e115722aa4a468aad1556128431a8ab12c822ad42559492ac83578455c948d2c6a2ab4554844d15561c242f3863b10f60bc40978465024e434ab1ad48d155a2aac31d8aa9089a13d4b1a563f824e4242a49c61f0a9e1674a49548d9556578455c8509291a2a9ab1ec14b025958ee3fe884ea91b519c55b95e115720e24a9488210e2a2ad45588619254616742a78aa9291a215ab1cc857100618fab1bc077025158d62329286ac670e24a94536589be103c9b253a38a0a4e8aa00c72f280158c62f184d6abc357842838aa8abc357845569467156e17e430e84a10d6258bea5b86feac5b167c36255e18d62187427f86ff10c24e74af08361156d58ae1c48710ac534f3c37b562795622aac55483db2c4b0f3c866562390c61fc436256218e4621a49a4561fa8ce2adab0ec0d5058a029c39b8778ac371b14a48857ca8cf1a6ca335619a692175c1a156178d8e52c63f8882ca8cf52c4559860d28cd52c655385fb29622ad425094670bc6185430886f915162abc2cf8361154a08ec1b48aa305ca078c2b187ff25a60d24b0ac15d09b9584e3e48806ac1314243875605845e07d2a58c4f109824c6c2fa86150c222a2c55783691546078c2438aaf09420ed42b3848b1012042c3c382e305fd12862508aaf0d161a3cb048ab6a74310041e144a1ac0a4e8455684eb155252c425056118b521b82b05c3cf26ae140443287d3087112869d08aad0d0a2ad426086650d061b8c36f85a915561ae455883cf157214042509356a9631a0c9d08aad0d0a2ad4260848b0d1a0c3455154898c1616c42b8830f0dc54e86b058ab70d162abca588ab90d0a2ad435c868d1546199434183352a321b74a4484a90b2e16c42d48aab15662ac430d93a109e62114b07c3cf15514e865588aab15520f6c27a93a0ac1b111c2329284ac174c8c308960a8947199c33086650d064fe4380832109460ca4b03c4a90dbd52c6a588ab72c0e582e557868f2c130da45515607a962) (q (ReplayFast.packedGroup 6 0x5dae1fd83d4aaeb55d499257698d1e167cba557198c56141c05d97190e0d5d862ef86750e21585eb0b8640ad7f17dc2cc96bf2ec155e61c0974b2af2168abb3c76b10b552dea5b9348a7fb11849fe57658d6a07eca879760aec75794394882eaec316643bb575185ca538ab00c2e52c015d2e19686ab0d8d1e6631687988937153424d4123808a048a001c13b00054ec60a293b0ae4f17e4baf56d980f65d42aebc5332bad58861f096d8a93719f4a4d54938d66524a94dc4e52535471e2fd91c6ac171ac4b10526d8d4a49b2a44c5052e4d1a5e34b948897bb14145ee55c3826a570aaecc6292c1556ce20395b2ab1f1ad4aec45d38ba6563a425c5e110951db6310876cae8718d4bb056438c3a590a1dcc3f307715c5e09e9742a7e301349f8410f827a043a2c2c2290b095b0620697168f7700e43dd55c181c65b02a81c13b2b81170627985c0a8fb13fc9e445538d4e51f22a8c4fd2a05073e2a981ce875715441d556f9845e5d2ab71c1572dc5565611a9594ada71004b69568184525be2af9c5e12d0156062fb95f29077189441d557f81a25602a8ec0dd2afd20d63568834aa2b17e4a8a54df8a0e5472413c6ad104d207e375881e954b2a8c55240538086014a38bc6bd0e2d1a7e34f94dea61f07449875305807a4c12b10c3772c424cc2bb0c6bd2ca15cee176973aaebf52dcb215313a6260a4a379c72310b61bcabaec6b9274d172e2e585d12b194f8614a85db088108c611893e0aeb718dc2c85759845607b2babc0eb01655d5634e8574aea70fdc1ed57518cea5b6c15b8486890b1214340405580aa12daa98c1ed2a6207baba7c6930ae10aae12782ab28655d360729462ae9715b40f857498c1e19621dcc1450d8612f2002c0370f6a1cbc00283b8ae8f03a4b89574581c6522aba1c2f70229575eaeb84cca94f529c2df477d8efa1d6296cc23325b15d0604f809d0be55cfe34e970aae7b03bc237573b85d600b2b9cc02b03dd565e0e89596ae6f0394233573589be058c01653f182924fc29f7c2e7064e4fbc1a157338532038c426442188161082b98d34f0c895cbe1fb83d6ae5b122424386a1260156be306931a856f01ecad742af856e17ac157572b90c24adca7e57298c720e2c12683a105695c9e5ee875310d24b6ab8dc5052e355c9642b94170acd5c66b8c81b0ae47052499a572181c2518ab8fc1492e3b4cd426e571ba7922f74b8cc75110cd4f6616993d8ae2f0094014816709b95c56073971381224bbab88c0bb1fc55c3e795817b20995c362fc95e4a4db1a14b174fe59fca49f4218926cab3304ccacc44bba76e1fac25d570b8c1615c2b84c25703e55c1e04280cb01515c1601b83e9276d5c0e0249400ae0318ec23256ef81ca0302043c0872ddd5bfe17b8332adfb1e7419956fb82ae5b3a2c2c585040a18cc2e3559582b25652b7cc589040d5bde1fb83d4adeb07b4b2f81f0ade7039c05756f181ce4bbab77c0d7083602a2b76c23501055bae062838b0a155ba6973850aadcf16c43058656adcb0fe41ea52f9845e4be2b71c4030a7e1332ad1c0492b455b86009801b01055726ae48114adbf107c05456dd823e1a5408056db8d760f5ab6cc049074e525ab6bc2350b8956fe09d95beadab0c3497e4093812602542f940038066070c3aa87570e7e1cbc0018110a76312f49d88332ada715b41e15655844659523a0c0330e815b46019813f07de1d02b41c60f2d055b3e01c80e701055b361f083a707a20ee43dcc7b10f710a6614c82a50be5043e07c82f7021d5b2e03b807f08cd09a603e807f0b12171a12fc25f0ba209a296ac3fb0b124b52b64c5310391501609f8111280a12dab63c3db07ba01ec01280bead8b08d41168570ad871a5424654af87ea52ba96cc0f125b15b0614e8205004602fa6f3c4991bcd5afe2b1880110193a3674285171d195af604b9358ad7337ec2908df88f775ac43dd5053819a36ba732c63d1c2533be2cc8cee98ab15542ab8c5518b2167462b4e639cc639941f48e7a9c5f5ae48298e2ead57050c09d8dc68e834edc3a0811081bf037cb5555878aaa156cac356bb81ba033c6d7569fad3e317ab5cc21b042a387a731c3f107da398ab5bc0d301b6364ab5ad69d16355ace576859b15d55ac600c8067015d5abe1879660ad5b39ec2908e84ad57023c05f567f87f259fab54ce831c2a386428a8e129d073a0c73a85171cf13a0e29085191d055a9e6e385211b895a9670981691bf15a8e329947e9b6f370c24c8db6a80f05a407c9406ad431eb474855db8bee576a3d6c5550aae1eb2b44c11f09151eb63d696890b3a167c590569f8b32318ab2ed30100d2256a0a3c1472cb959862aa855b2cc15a762aa8557162e166c58a569b9cb21b0c7405699ad3235042cf8d4aad33166c2ce8d428f034b4c3c05697804202bab4acdf31bda0bdc6dc4e0f8abe383ab49c049008a3772b48c0af0042047ab47ce912d1b3a1c3618e5cad17101c2e256898aaa155c595859b164539de73b85210a3e3a0273bce770a3a39d2b43c5550ab608bc0f85685845e09fab41c2d90cb55a06037807901d603c4425567f8aae15641eb567d910e2224041567b9102220c04156799d0e39fc2908e1cacef0ff41e156758636374a4adc03b12b559ce7178dcd05ee396a3d6c5550aae2c94599859916590ef603187ad0779) (ReplayFast.packedGroup 6 0x79407b86730b462d441b38b5483cb0ddc17386ab01ee17643f893f90f06563419686892e960bec17c8321063e08540f287432b321d7cba84b5586ee0b9c566815f09fe62341a24b5186ee13fc3fd8861256e53f40af8a9e83cb072c0f24b4d8956148a3b0c0f728761d7e391886909fe1fea07bc6ab0ce603dc2d18b4d0ec20b9c3af8acc969b1aac2d180f70ce61d84173875f18851d86a1d872310d247a43fd475f86ce2e0c54f46738d561a142e540f78d1203da0f2c7610ebe07f42a981e48b470ddc2e986ab06d60da433986830d0e1a242778b4d2b5e525462b85a3187a30cc5a9861d30e919ce355837705ce17643f887830ce613bc34d8b4d065a0bec364810b272d2d361b4836b09de0ddc3559323292a178c306984d04762d545a88b53169a114caed46738d560ddc17383690a1a13b407b93232b5e178c2d1966f09b903de355837705ce19cc2ec87f127f21e0cac6832d2e960bec17c86c906420c7c10a80f702660fcc24981cb096e50143f6876103fa188cc1b4c57a92a1bec3068c56b11f169c58b588d8e4621a43fd566f90c20574b3752ad89f64ab261fc60f283d168e2d193490c5230fac44c60d283d620611d9888a66318a42808706988759c46214b83ace22e0a2e5c2e706ee172c99293313101622e12182b2b1131874b05417f82fe1ea213ac07900ee0cfa135c26b04ea17ca2c8c62f0b21621ea578590b10b0b4c1c75555857e5552c41c239057e5ee2aabc32d2aad62062e594b6a663213c2eb92d326611db62ce81fb0ed961fe11e9876b0fb057ca56587ba8da3fac2688feca9570cb4a554105820a04bac3cc60f0cad61dec388342b0eb613c4325873a71261c639486f6b06318bcc1857278c3a5c9ac37c78305f161b605d843ea7ab18e49ea586b8bf21bdac28c37f0a9e6142c34c07705bd619e0aa81c8aa5754ac42a584d86ee0b9c26b84dd09e60574c268702b0cb08ecb05586383f61e949fc831eb0c3009c0b354c1881618fca608438b0bf215c42a93b90fe2617a166c2cd30a55e46bc887e0b0bf5f3c18b857eb0bb564413f585b8b3a616640f93f70eed615ea0f9855855e08a4a3b556d847255b2c18c60b3061614e2028466b0a307ec3cc584f8dd608ecbd9c40b2f65613695c834ab09708a4104584983f615fac23c6a527591cd63018734b08b155c2df8e90ade70244b79584385ca0bfac20c1e32a9650dea1b82feace318a40af837d0a0e59c4383478185ca08ec0f183490f020bfac1fc37d2c015dfe221977ea7570b4c9d5583d8c464b22c1dc2e50d4a56361bd862b047a5632c1cd74102cd60de0af837d2ce24d22c1ac34930674b4c3ff58318b4e195ac17c62d08164db2c16c2d3055d60ae30592cab053183c13f577baef25dec26b58278c52141c37f58258c464ddac11c59f1a811d6e172875b2bc960862fb8818ab830894ae0581f86f25d8ac0ec0e1018133866708d0f08923552c0cd8191861606e34c8570b03331342248c3ab02f02c4bc7809509b96056bab97a70cb5604e30686fab0231e4c3f24305860a1a02c07c2550be560363f897ceb01707ec9bb46738dd219cac04c62b2691599e2829666ac3318742fc94b68bb31e942ec46738ba619cc41c87230bb3218cb0c45d38bb2174a9ccc63327315db6319976cb00f18e49cc580582ca058c9ac57c7ae825f1ac01c6990aed60068c68fe7031a435abffd19320c605d47a157fd82be4b7abfdc15f21ed5fe61a985f2a2cb3f24860818d22c95fde3028cdaafeb077434c94f28b1b18d42c657f389e61c5abf8c8030ff15fbe34c86110aed5fb601f803d0aed5fae070884cafd3103c05855418a9e5502bf3c78710b55f9604980b0afc717b4340536985d64da2bf0d73b0d015f7e2ec866f06855f76126835b05de0bc4bc985e9081e10349e0804f00595f6e349964eafb31aec2c657d78cf219f437057d5809e01442ca57d38be209fabe8d7d11255208e0fd88228aff186c2ce86a70afd5f4630985728bab175421357cf8b3a1a9c36357cd8c3e1902be5c0772d2d003e3b0800ea88b00a40159444af93112421057c7ab36059abe2c54f0c4a2062be1c61f2f7d5f062fb859f0c7d5efe224863eabeb57d431f47338f6e1ccabdec6350d7a163abddc0250052059abdcc0a50c120992bdbc40b08515ed681b910102de3c4abd9c60910315ec67cb908f034e463abd7cff3204e069c7a657ad9dee3a5c0d38ec2a737187c9cd555f83f652426b1cd791ac6166c6b74d738b3e35ca1c6c38d2abd5eae3c58320af53024c05757a781d202cabd2c6210c815e8e2d4910b8d76163a7cec0630fb611623b7cf9d0ede05dc0bc8eb0a087165c0ee85709e3b410c885816f1e395e861138204af3f17a426f579d81d65c4abcdc7fd10515e66a3182aeaf2f16746b057958c6e1afabc9c35109b94f0615893c105715246353861b0b3a15fca4886c6a59b4b349b2835aac9f15dcb2781ecaf234ee49bb578f812202c2bc6d36d10515e2e16b97898c1e196abc3c1fb063e0a44bc2d3150f1d5e0e2cb8640af03165c0ee977caeff0aec32e577d8bfe1a2c2b1536985da4da426f577b881e00b2bbcc40d09ad5dde01680512e855dd63d09324aee74adc1a555e98c3a17dc2d1859f2bd15dc635c8710aa1f07eca87976f8b361ddaa18d43128795db6121860f0be5))) (q (ReplayFast.packedGroup 6 0x543440d9809193d313e1b48c4eb01308ec1a1881b06ea327aa86c81b05ce327a39ac54d0dd608ec39a542790b2337c1b583671ab2313cc8e8b1aa7af0dcca2081fb284e0a429bbc24327ad426611a833e947308bc0f74a3785de09441ad481b86ba313c1b08d5906be2e5c95e884f253e206c1c4838731e2356a40dc35d189e0d846ac835f172e4af4427929f10aa4fe442b93b90d1a1b9c84c881b146e19f4351835b049a300cc048d5b0d7a34946a682e303f6189c9bb950d093a0c9a51bc35d189e0d846ac835f172e4af4427929f10ae28dc601931510360d7c5cb937f1ab657844108d531046353251bc35d189e0d846ac835f172e4af4427929f2132206c51c8a37049a0d6cab38d5b278613cc9b25923812602b2c8fcf1b02d6455a84cc34f21315336a66952ea13342646ad881b1a4a4e1c28290bb824e142c86150999636206c84c8d25270e049c1b0964b1ab2134486084e919bd42661af8b972132354c60182bf103634949c3812721525d147b480bb1a1942661ae8639049a0d7c85d82b5056255c4b2a8d2510360d7c5cb9387024e3b24854825b213142ee6928639049a059440d82d11042353468693c1270e0f3c1038127217600ac1ee556383c6389299bc625266d206e40d835d189d206ec8f8d0d06c235641b8835f172e648cab190512c9619f458d835b1a4a4e1c268812719be5e3c274881aaac7648c1b8837f180618e4c9282b92782025cab1592583ee0d846ac8d5306fe300c30f8b1b263e1a8c35e8d251a9a4cdc406939d323a337ac91c24d06fe300ac90c4f32c5d647e1c18d5ab23b13a4302951ea7af18e49eb591b812200b2c8cc6a1007a00ec18959178e525662c8ad6510b894f8631680bb09fa4f82c89cfc1217206348af59118b3620ea9e9c15f09d24f4ac87c72928b164362848712acbf1534300965f212d586e35483cf0c4a586a972c6a925c95efe30f97beb2170fec1eb434982be0d22c84d2030abe46aaa62c1bd2989641e1bf8be0b20b0d74569590389ee325ab0dc59b2c35640694f937eb1ff0e04a5b58fd89d25342bdfc59f2f7d63ee943853f232963e607b8cb2aa8b13fcaa258f78d5e2c3ac7ad33f0e0963ce11d880ab1e34dfc60158ef89be14c426e58ed84724a92ac1c7050e06175cac158eb90ca5512aa3c6e90c52102c40c87a710ca551c1a15791af22129a335c15f296e19aca5658e98c3a1c12c73c23b2ee963962cc883ab1c7049c42958e181e211a2a9fc4fd089a4efa1a3d2b7273a54fc1a358df8d62172a3bac621017655542268774b1bb193c2f958db8c625822c6cc67531af18e438858d58c1e2dbab1dc5f90afe58ec37b4d678b3a16646b358d38982634634a86de8adf1a4c2b7546185ae16c432e4cad85c61e0c17f456f8c621ae42b74cab83263faa64dc09728c1324630e8c858a0a1abc37f4c7787f20f5a5b0c3832a692b6e63b8c911936321427e8c911936111c6558cad0c0a2b6c9df8b610fe9633e07f98cd812e059a655d635195613bc6488c9b15b606f463b84e508a6464c94298cba7265cf2c64c3b5090d4cf6163821d043e1b1a2b7c60b0b625b9c8ee856f0caa4cf436e58c5824e4372c5dc507272132be260951a992362ecc628cad0a1232446578c8526ae21849ce8adb18ee181427486f4b17713acc6498baaddb1014b7658c9990a140c64858bb98ee6314c5d8cacb18f3fb40c690e0b18b4c6c27894950bc61a6c1b496c109ba30f4980807f0986528ac61c4f731831abc9d658bf889a17e429198bd886a1bdac5dcadb317313a49494ca58d4a1bfa611c69d0ae12d8627187c3273a1084967947b29a20ed45b08ca50d3e308ac5bc7d3088162d613b9746b16709c4b2a58b18d221beac57c14f260162b6178835ab14f629cb8958aba5da15c2092c1250eed62a601098a780ee047a786c59b03f63c32c52c855264961bea9781e330de21522eac5d50c7d628e2ed8426b1435df4a0894d081f703ecaa0589fb0ba0acac22c4930d9560962aa9844a6631abc99855ef8d5a6092aa5c6032a9552e634a94b8a873180caa581e32871154e301859b2a9657bc2a94d658b363592c38d87129c562765fc8c0f079e2fb2c2ad4570a126152bfac7830fe20be4bfa86ca903b20748c7902702f63bdac4dd44127ee6122c31c2e730c65102c4cc50909da58c437d84d70cea17a4b0456318a1258c2c2ac63125c20e2c169941f27561af4c2a84052e6d625e2f484d6b12b15449ca87a8b127100c23355fd847a57f22c6c6bd0b194b7e0de815f09fa4b7ac39c60730e55f0603f97c0a46f0dd491b58918a12515ac46c6112fd92e160528b84b0eb169c2b9584d888e1082a58c5f70b3e1d0ca58974aaf8301dc23454e385ce0dd4a71574b8c3e113431f566f8b3e2ca2b2fc40b276558b631a858f0b1a07dc1e282950eeb10fc9ca8774a8830b9ca205599847a0d0a9cdc5fb2735553e30f844d2f8150161679748875b0eb41e153978d3a597a9a0c597187d47a622993409983187431f4b758bf62dd262bc6292f65310e270842695d718142ff8aea987b122c24784bf078530b62a6860116a92e0e1e1848e96ab1bac315823d10312d4634382e7065a078cb00986f0f491d86344974a8ebf553c95947438d0e58b2339c44d08a633022ecc4531859168e1ff848e83cb0ed424740f78ec2) (q (ReplayFast.packedGroup 6 0x118c11a93070dc965ce2f385570ab608d410385ef2d470e441584e358722179c71a85ef0aae156c11a8207073a0ac2af9c5550aae1014b514e35b2e21b642ab855b046a081c2aa8391066a0cf4b438e3532e61014a3f99752be665e473055f38aaa302c49e95f31c6165e62aa8557080a51fc3299977850e3932cbac5570ab608d41038e409c6b15542ab8d511a92301462981fb1c6a387c1b981e319460d7c5cd5973b2e21b641cf9678abe72efc49f81e32c8e57cc5a559718aae15542df823532426582cb7c1bd09da2e6acb6c76b04cd65aeaa598332c0165a62039962a8935124cb3c17502d636e2cb2c2353241658e11998f0b29715542ab994b174964ee2aa855b3275389e7148d890836389acb0c5e70bc20e7432d53e78bce17849f3595fa86a2432caecd871c12096c702595b851206ca6d1cdd11b4606346f55959845208126f8cded1be2096c6c25449a89236eacabc40731e1655603d807931e1654e7218e2304b63632712c219043a38826e0ce251ca20bdc6e059518bce178432b594f8cf619dc36f594d8c0a57b2ca5cbaf0b362e9aca4c4a90919383e7078e04aa4717bc2f0827f059e0b549b741e7845e079c2039522b1931384c6459479c62393412d8d9cb28b38c472e82f71b9d650e2aa8557328301ec03c85c2b217155c2ac990aaf2f155cbcb859f0b3235d2bcbc5550aae5e5c6b4593f8c7a3932c9ec5550ab609c4c9dc22b03dd399670d8e651c1164e636f840726715af608196bcb26f19ec2aa85570cee16fc11499358dbe64ce20385c2b263155c2ac80bb079e0f746d5592f880611b2c90c40531e151e634d9478b1db31ac62d859b18c1638ec7190f702e63beac71c16d02f23b92c0dd81b205605e475f581b82ee606a9f1c40327c544fe89f915304b63bd2c5cd1411df6096c8aa581b82f63beabf4d193251a148494257d5a41246fc12d8f3caf6700ec01c803d205e3c140ba9140af0b147c28e9280ae3354ac37b560da826203c41d55d98c0a1a142ce9639287d541e2dd85bd0105509e0b380232ef54f5e41d8adaa4e74a0c7f4843124e54de67f192f9886e49a2971d28724ee10c47f652ab8816576284bcf3d225205bc82e4ca58c5232926bdc3cf15b535e631a86bd2fa935b60c69177086246026adc5ab2fb13566a3d97e705fd1d7630398ec83cf00f497c400b827a0ccc3cb873f0eba044c00581e693df27bc4f6802c998b33146a9cd530a0a141c67f4d539a72140c68e4d358eee2b6a692c2cb04fd3436bd186130b52565cba74cc59a1a0e2468684f3198a13f42818d231a334dec2f48714998b13cc4f789ed19fe2bfc966945717d64e1c1af837f024e5e3c5c08ec9014a3312686cc930a06321a679c3852e3132c624a849921c1304e05780b30c1e024a5d4c38524952cce67982b9857232c46318ba90b8234645994ba99a1a2ea46928c13014a2cca692cd0d2f1e5fa426f4c1398263d1268cc1bd1a1a2ea459980a518c613942868d1908ca111c79b956b2301343615c835f1961304e63184fd1a3105fe052817f10490ae615c8c63166633cc27284ef19e6318c286960d1a310ae615c8d7b18c635e495d8b3290a71f7cbc282948e9f0b9cc71434ba5c606ba15ccd3505ce0dd468c82b903ee1f7c3c793b9266e35b44298820857334643a780b51a4a3434609863905ce0dd4375885310420ae46b682370486153c312834b17521e9cbd98cf290a734341c58c128e9f34646318d3509f2049c1ba88530bae34940da874f0fa6425c679485398c634d427c812705ce0dd469288529a1b346463192df1665318e631881a99bf189c9eb4c9f8c563d82631c4eb193e35ec1c18d0d18c635e464f8d7b09e634d43578d190c522ccc9988861256e337c1b08cb099bf4b24ba88cde98c7327c6bd8d0d09e6318c6588b331a9b0df46a2c15f2555318e1af8d450d1a0d746314d459752181c64f8d7b1a1a34643148d350d5e6482692c15f1665343694c8d79193e35ec6868b33317233ca686c5071a31337e5d4836d18c5327e64f8d190a12532c69a8d6d076213641e793870a06049c8654c9f8a124dea627c3752a0d300e0c38fca9637319c1d2481b9036327c1ba8b1a972f206c64f8377163760246ac836b301235646278b1b1036327c5cb823b301235646868d530c1a337c6018d5b2c021e9c391876710d24acc9bc81dd03c635346a285a730353436c048d59326a300c6ad861d1036619464f4c03b01235646278d0d180664c46a98d25172e0afc40d8c9f047a20bc3d39315325d3496c04836b1ab13436c9b881b193e2c6c0af99330f4a4fe43d38767284e1d4469282e70d6e049c3ef832103ee0ca4c9c81af0a063432c9ccb1b036e0e2c9bb83a5172e0aecbdc8cdeb26f60246ac881b193e08ecc9ac36b172d64ce58d881b29c6327a9efc38b27bd64c6c0496351ab164be1498d0cb25b1abc2828706b257165c41d59298cce4c92c93c12727dd4cde3599336b0132c6c40d8c9f3012337c27486f5324b213c96994e2afc31a842f6840f2fc15f8ebf184deb1cf1ab438358218c0e639a337c6b530c519a62a698208b9b0334a00442b8cda198c334866f0b99108e21585cf084563c62ab85550b8960263028cdeab1764044274f619ec26024333958ab0134d243308f60aa1b0ddcb215427aa1a509c5cb550d8f52) (ReplayFast.packedGroup 6 0x374ca058e109beb15542ac8df50785387e1ae81669beb11f404083df08024e4c28685090de2053c9808e870aae156c10382f52daa0c441ca968f1c5e4ec41c18e509be312046f7c5ed09ad37b60a781c89bb710cc21b8e689bab012ca934dc1ae4a28aa6d3cadb192a0f3c6444d75829e4ea26b5c5550aae5a62654c5e1195135a62aa85572d65359628f817915d1352619a9300995319dc37d4c6180963182636c5570ab25cba62dc0e1039130ae2ad85590072646a112c225053a4dba60dc5550ab628e41b39686815b023c0564c118d1e1a345d14bfb8cf619dcc9b86dc94e3166c2cc8b328f4732a40c281871b411bc63788e5d0f460c5c2ab855b14e235d25d7c641269e4c9a538c7a306e21bc45388e910bce17bc2aa85571ad20ac41698b670b7d2e9e18e8dd88f471e8c1c98e6096cf19ec2aa85570cee64e436e4b598aae156c112820690972e9c70547a38bde179c3d18baf0f462fec3d1884b183631b41c383951856306c2f785e70f461e245ac86f10cfe155433b836f2ae20c4ca8b8c6118222d9c5718b2915421a2cc3984e127892d9e0af8b6732ba06140b58d8298571e8c1c3884b183615541b38c2b18b62b3c17385ff0d1661f2636c5e70bde15542ab81dd25da0ac41c38a7118da0d9c6158c5b159e5df4c1994e298db1bc433d85e70aaa17842ad867714721b7432b98249837212c3d18b590aae35dc63686b506ba0d9c65d8b3d17620b9c11d83430f4e4ee46a495711836057c6fa8df11b0a0e54188944898372d643d185571aee1ad44258c6d06ba32ec1738367176208ec1a187a72772306c6a4c5551ad6155c6bb85e70bde178415981f71ad2195c9ae8d7c98372d644258c6d0f460d9c2f785e70f121bc433f85550ab619dc63083131472306a654cdd303323692425c7a30bce17bc4258baf856635a45388e9090972d643d18d4910962ebc17a815d0bde15542f0838714e232ec654836f0d1a17fc9e284e10dee215ca0b856303ba61726a4c7a317f729c45fd484b85ea17bc2f387a30f121bc42ab855b1096051c60882b3040e35a403e930114e23802608cc611bea0aa46084c618076156c2ac809701fe00b2425c2f50f461bc42aa855b18c2212c03e807703e2518cb4a4c618de2179c2f7855705664bb46b48a712ce5212e2f785e70f461e245ac86f11096155c0948c61007a4bb49ac8097182131866e09695069e6332425d59105ea179c2f785550aae156c0098021018201e410381f110960ac4b4a834f06dd306e3d18a7118352ebe17a85ef0bce1e8c5ac85e106820dbc5d78c1b2d0e35a4c4f4c1b8de219ec33b99510dba60925fdc5e70bde0ac46b48e5e975f1e8c538c6f10cf6178433b8597283e1b746b247a396b229c42aa8c0b183a1a2c2ff8baf06ce0d7c5df8bd115721e8cba84be1847661da5d7cbe10aae156c1058a710de219ec2aa867717f62efc5d78e231c3e0cb418d8c1b0dbe53ec6ea4bfb97c229c4378867f0cee0d74189838f2a2e2fec0938dda97c329c45a58b59183a155460585ff0d16156c0f9835d17a22ae4173823b30ee13a45f04b5986d22d625d7cc0b03c62d2a5accb590de239725acce610bc219dc37d836116b20b8c1968393072a156c1b5855503e61bc433d85e70bde19dc1c78c610b2e35a415995711a922ebc55086df08f265bcb2b4d498aaa65746a48ca915c61a3c30181e3308205d46c44d498aaa65ac59481bd09da35226b4c5570ab632e6114820698c31bc433d85550bc219dc36e941f197235a45d78d6532d52d661b58a710bce17bc2ab855b177e0e4c1ca8b592ae20acc103807901652d66567836b16b2156c2aa81f332ba06f42768c52982337bc6e8831b1be52e9eb3a8e0694e3155c2ad8281041639046088a710aaa155c2ad81fb1ac2558c1a7835d06be0e546308b3103e62e9c0f18e211c0a37b4144816b1b4e55c46c44c1194e20a0460881fb0726558a608c5570ab635d2538ca710aae156c140820b18223902ab1c5570aaa35842ad835d06be31845d381f32ac529c653882e70aae1554acc87a70e464ee442d87771ac25a341b583690aaa155c6b08ba732d63182b46d4591aed35d61058e4094e3155c2ad82810416390433d86770de2165c36e8d650bc2179c32b82d7329664ec32a82810cfe15542ab8a7103f635d46b08a6f2d1a2d4420198ed27ba04741894c1195b607ec5e846f18de23a44af996a307220e7437893e71822305e72099771cc130462aa85571822305c2cc8c0a9aeb35d40fd8c1aad47179c2f7839d2d4565c6cb98e68af2f65c47084d65af2e15542ab8b331aca35c2abed57d07e60fc473a557daafa3a12cbac5550ab259dacb9ce7b0af638eacb8ce070af6386a71ace351d215c962ff868b2e4a5342af9c5570ab6596aa03c499097538d6720857b1ce529c653881fb127d1ebe7488e670abe38c2378c39d0aae08d4cb886d90aaa57cca3f84051c6a0e7c19a80750ef2650c3d793bb0de2212ca03969728e5501e2a4854b0a1a1b042688e871cce38746e794071c051bc6cb885550aae57cca3f84051c6a0e7c1c883350bde19fccb9836f0de20d6acb9ce353217178498d55f3b21657cccb0590bb2e21b642ab855b046a081cc85997332ea155c0268a71127e07ec5148e3d1bae126471b5975b2e215542ac85bb1c6a179c1e185e10cb6))))) (q (q (q (ReplayFast.packedGroup 6 0x1b0ca75848127da01246e140a79c42021406980310cf619dc3708e6f1cce65d4abe81752a4e029c36188bf2801029e0538e6a9c4302147378e6732ea55f42ab96ad1c425a9c7148e57014e4c3473540a7844202140ba80d3006215542ad80492b461cac39c873f2a060454b8b800705ea38acb8480a69c53021473384b732ea5ab471096a71d0639bcabe85211caa0884268808502ea399ccba80d30aae5ae4714930d1cd138a607c80490e8138867338481096d378e5318a71149d12de7339975096d35961f2858a98c708d49dd44b7ad1a02140db8e29096e3a046ca841d0a96359225bc0851c52036c73385550ab25a341e183f508020f7c03f8e211cee050c63184b70fd61fa43ab8de31c6639640bc816d1b22361402493010622595a72ccd971cda00c40b580491bfa4edcb6a82211cb138ce06d81c29bc7021406d8e670aaa15641e1840100da00fcae881c298c702147148e670aaa1564b4683c307ea10041ef808100fe388463195171bcd318e33d867718c6088410d8da11bc61b8472c8179083a35a45784de38aae156cb5782071c5d36866c496af1b19318e6d08e770aaa156c63180311c665abc0f88d8d05ea1b0c9d84da1acc65a4a631c14301b639dc9db872b0fd61cdc25e8da11bc612648298c63061a051c6f450539cee06dc2a5969c9bc739b46c88179083a35a26d0cc611b4239b46c890531b55368624c93351b06378c6d0905382f2414a714ce670aaa1564b4683c307ea10041ef8e21010a39dc73a8d931cf639a40a1803101a6012471496950b1538a6110821b1caa5abc71456958932545c6ef568d8cee122cb43d3c52d62256ab3ac499096d318e631816d2d3559ce3479840a7d70fbc22c93eb096d1df60e1877d0589595e7198d9b1b2a365c6c481430a3a086c2c55333828604d46f051d3830a36128c2c4990b1538de02480471c6d414e20e97069cdf050c728c1411cad38ce01a80311b1137d606d90529b7b00cc01a8dbc9bcf3a146f38e70974f38cc5d38e5098c737ec70086c31be5317607b8ad498ab155c62a91d314e2167c62e4085810a318c70e4ddb86225a1a631ce67230a399c6ed8df51cde3a2473385310aaa15641e183f51ce639fc7438e8f085e318a737c5550ab239bc6da95910cee15542ac8c3d18c23a2c6ce81731c05474e2ab969f18a935ae6b5881a9bb7399ccba8ddb1d1311f423a8e209bb7179c2f0917b0802376a6ddc6552d4102166dd80851cce15542ac8df50786155c98684011d12474c981d4ed0f59474e33d80c2a30b15542ac8e6e9d1339ec2188e709ccb03dc55d4e2d912203dc460471f8c061c7a6fad9751ccd37c629b8d74810b36ec0428e670aaa1564b3b8e671be237d47334df1aa4e39c42f385550bc2155c57e8df115f5376e32a93332d410216733808532ea39fa39dc5550aae194c99c40859b76110c0428e67078a15542ac93a10aae2bf42aa8afb0bce178470d97970b322bfc5ac8658810b36ec73380850bda502c6fa8ae531de110c57c94ed08a62bfa042ce671b7602141e284430e76376c23a84d12e46377457b4ddb8aae2bf42aa8afb0bce17842ac83c3080237c4744473b816a399c44e803f282a376c7108e67016a227401f94151bb619ec33b867f284a1cec54880f501a2010c23a8e2d1b2a5f8c0a485550ab65b2429894f501da07bc724825b1c5538b60a48a910aaa156c71696c90a6253d407681ef328d38b6548855515f6156c57b84951b965b4410681df03de38b26edc47d01fa2bdc2408e810932378a39dc55515f60dac581868b0bfe155c57e85ef0bc21bdc42b94170ac2159c2cc81dd23a62bfa042c3e31b76399c6ed873b010938862aa85590cee0f0c1ff848a8e77179c2218e670aaa17842ab855915f62bf439d83c315ca100420e8d9b1be3166432a8afe8e7713842f684dd113a256c73384e10bda388426b40858aaa15646f58085113a256c39d83ff07851f6e31d85c28e77138433b848a810b03442aa85591b0e0f0c042841d01520ffc39d8e150fb6146c22c4ddb89c217b4b0a4dbb9cce17b46ed8df12cae1374cba8e1301a2010c2aa855908ea120470a8df51b760f0c8c2813f1c3600cc03d80b304ae09e413b8e092606399416456579bd6361ca2481730902385aab1ce91327e39fa390c67b0bce1c82a93c5572619318e24a851518c553b62f385e10ca937c66ed8df11cce15542ac93c50a6239be9c983c29be319ec33f86772fc537962f385550bc2155c2df99630cb5376e6f894ed0bda135c733855732ea4c346f28ddb1cf210c47374de59cce11d42ab930d2e463774cba8c631cfe3a3c28a8e8698c7399ccba847509c233e4c858c629bbb379467eccfd092a125c6ee4cfd9cd6127c6f04c638bce15542f0855719f633f468185ff0d161bdc42b94170ac2165c2cc859b0caa4ccc63154ed9be2399c2ab8e1932ea384c98684331c2237bc23a8e152d5212542a48cf8a81715542ac809129da02ba615c04d020630aa9b7cdbb1c2e05ec6c3535d81de39860ab81c89be337c47338e1d1c4315542ac8e210785397e07381c89c4319dc03d807f07fe5b242454df58aaa15649d04df19cce19ec2aa85590cee11f424099751be237d470a8e171c2638844ad8d870786107420083f51c363844b6a84311c161b843618cc69c43384c70a804d00a2) (ReplayFast.packedGroup 6 0x35d66ba95671aea4ebc6e192e700e200ec01f807509a213342444d759aea01bc1c586ed002236f41b7824301824f526decdc3130e0d9c47686a11aea370c97398090d0a00ec01f848f09c261ca6bacd751b8636f451e4dc3807600fc97094570cea36fe6d4852d091935d6038806f002601d428681c925ce0e2c6de88c514fe06f42668129144212ac8b1908d034a35d47ca4dbda5ce01c401d803f00ea1a6c6dcc4cd091936de0d08199212136c67cc819d1ebd36be01d803f0d42123a6d4c03b007e369633a848e9b4343acab290869b3f13e4b1f4d9b8d2653726cac1412081363ec48881a9b17262c532899a9b1317fc30388f09b0727cc196894c9aff25bc1968a7e9aeb01bc00880c097c3181c5f04d2b814a3bfa615c54d26da1d8c8e84b5996b223a25d3ca5f0a02278a5acc90d09ee23b2532c69931190fd6282850713b10eb61fa83ac94a711fc34047bf81ee2ce23a0cadf0d4a0e0c381473ba73a516225cc675096f13ac28498972c110f46275854480c3018492b843124a1018621b8433249d01562f6806100aa0f4429b853d09ad0f4603080c91cc2015433b806100060ed46ba848c815b055c02fc53b03910156030805501925a5c02f83a12d7636a40688e4680bf00e42ad85591ba901566ce8055015a017c06a80851c1203246f683b980060ed433b848c80bf017c0568c6d1b3a032c04280c900060ed42aa855701f20ee45ac83a31ba6369470a8e1b1c0e5e5c708831d0932383469582a11c1e522cb57944916150ee60428b5910960ee46f4831b1c810ee65ac839b174d017e02f8d9c815b01540648e6100c3021470e40559b3a035406580850006155c02a805f0a7e31b429c85331ba636947048e111c2e386407c8225093e107cbcb8cd080bf035c73f40559b3a0354065808500060ed433b808f015a017c02a83b91ba5017e00185571c2a36c472485370a7a03e41128ddd1d0255ec20f8cd080ab143406a80cb010a017c030800307a236947048e1101f208941d384992f2e01541e943d180060ed433b83b98a7a121a056cd9d0196035c0428e131bbe36bc08a8531015a39e208ac003076a19dc24340ad81920674a318df8811f155c2ac83dc810b034c066808f2d6e35fc0428d832e9a474a042c0d3011e0214b5b80f91b3603346bf82251b1631b46c8857b022a012cb5e80ac822b000c2aa8557007a29242af8d88815b034c0478085019a35fcb5b8d850312363c15093bc811f021404780ad1be9023e0668db5011e562207cc4050e75029e1d383d0810b036472640638a3e39fa001ce671d12000a006cdaf031a377a001ce670aaa15649d0800d0006018c185966080c757cc717400d9cce12dc240800d1b8e0214b5580030e8236f473399751cea036cabe80f91bf6018ca058d9480c700340428e6732ea55f4b558dc71cea036c00187411b7a00cc395873f2b86540c1dc8de0801b399ccba808514a6021405385210006399c25b99752afa1d046de81430aaa156453280330e56018c39f87bf0fde0f0c03d8c2b01f212e4b5c86c1001a564c6c9400d9cd205d4a8195c3022a00346ef82f507a65714cb84a65810a029c73384b732ea1204b5340a78006399c25b99752afa1d046de80a7010a050c19485550ab20f0c2408a651b3e36842c58db92c7a36da6dccdbd02860ca46d093ed0b1601fc07c8e031b7205d46c88499266a360a6dcc6c12605367e25b8e6732ea55f400187410ab215542408a65078601fc03d8dbd010a050ca059591015e00846cf803301f2162c6fb8499025237426cfcdb9030e367a6d0c033006a00c46d08d809b7b57cc71b4c2b810a050c73399751cd2012424c8ddf02964cd46fc80f90902371207cc16901f129967339975010a294e0648df52d6e023c0574741aa4e399a053ce670aae4c3404281431cce12dccba96ad014e366c73d80db2afa39c402480310e561cfc00184810b1637346f395030773052c07a8128814f39c402480851cce12dccba8e7b01b65ab40a1957d0902373401987408007399c25b99752afa02142aa85591cde029c00183b91d0a39ec6cd96ad01b612046e683c300660fd473880490e83162c3958de70e7e30acadf8e008773399c25b80a70006021473799752afa15542ac84810772395c72a8d8d1b7e148406d803307860fd472980490b161cac24c873f1bb256fc6158df28773399c25b9975090229940538003010a39bcabe8a53096e399c2409975010a1d0473a8dc71b2a036ca0583b90e565ae439f95be8e8312dc733848132ea02140db8dbd0a425a9c6c9940b2b225a94b5c8df501f303e43a04dbd896e399c2409975010a0ee406d8df52b22364a532c67b0cee1b842f385550bc2155c0198dbd1b8e64f436186591bc5294e73380a7000619ec33b86e132ea179c2aa85e10aae010c6e186c314a6299432a8a709b873654ac88db087730214733872b00c61cfc3f783b91b8e3654adf940b1bf5029e053821f0442086c721993d1c45029e10685570ab6396c10982071c7d000e710808501a6399c25b99752afa029c6e18481000637326e1c0851cce05d42408dcc814f12dc0428e67014e370c0ba84811b7d370e7339975014e388404280d3006239bcabe95272e06394a053ce21010a39bc73384b732ea55f40538dc30902371a6e1c08501a600c473385550ab2)) (q (ReplayFast.packedGroup 6 0x1c94a1042c184b200f401f82c1283615dc30988fc907f22544c3883f10c200fc12c803b0dca21d241fc2590baa00fc95b939d28764af46c1941b107d261e44a8a2d130d2e9e3208829253e0b0c43a49878baa187430382590d2a01c4037803d007e01cc03a9865107e5d542d485770b2e4bac2ef85e5174e18fc32082bb05620e1c4bd894308a6506419a89870cfa634a5d3c259105620a49ce929f0dea468c43a4a2d8baa1a341c1972694132e9c5044895945a225251ec6bb0b561b6a44ac8951b52374427094d11b9a28f26e8c03f04b200ec5074da98baa096434a84ff10ea219c3928da91b9a37426efc16b02d23afa6e8c2590d2a00ec01f848f091a138425492a9118936a601d803f0f1a53426c1c99114ea0d7495e8962972f1a2ca234a2d9baa096244ac2590d2a0b0c427929f10eb17546ef850509fe280a41fc95906ba262a160cdd111e1096641f8a2d04b221d434e8dcd14ae078c35082c1118a02940388039007a01cc19f8d7f1dfd09662ea8895145a1a8434182c1107e18243528259007600fc9928855109e1fc494f84eb091212a436498271b0528b6161825891d3140416186830c521814b17483f9b9a175444a86a504b200ec00b803f00ea20fc31994351bc6241c478868509d623942448da9095223a41ea93572c3637d4a6488f6907f096441f85d5112a1a9412c8b9711fa23c42cf8a2d11ca4d5c4744b97807200f4121835f059609fc2f180130022059c453c4eb09b9225612c84eb007600fc44a8a510d3a123a44ac8951b9a29fa44ac2c10c0217543458a1b0d5e27cc31485012c5d0b064e48259058226e441fc69d058713ac6cf42c184b21a1c2ea86a5058212a4161883f109e1d0c4e294352b5e23844e686030dee4af42708daf12910b0e4d585d5253e4d5c4d242c1807600fc275848884b30b0c4d982c104b2175407b897b06ba25246e689cd114e139c44a48a78bfe0b8c196868730de1bdc4708855286a1fc4bb489c4858737341614451865a0b8c17c42c384b20b046fd859f114e1754037807508ce2e5c7068e0f058650d42284b978582229c2ea86a11b3e13845cb9501109e4a7c6ba835d01ee25fa5cbc03b007e27e427d9949172d383e2ea8071007a01cc70682c3120e27e40f18447067e35fc8d642c38b3e1754a80885710aa213ca0b8783253e35d416192af1b060b8cb2c4e0d929a25bc6ba933f2a0137ee45385d505821a9412c855d1c1a28b46ba88e51b9a27e42718dfb31421a840f1894c9c1b01bc0398075286a17242378e01807200fc7a3926108364a226fbc1e3314128b66fa8dcd145a241a453c2590582373451e89dd1bee21849ce88a69bef17543529826914f63f44534df58d0e00ec01f886310c21fc49ce86c529a212a46f9c4e109112e5e95692c3194928b64328863282e1fc4343803b007e552c36284a9091a21d6350869b12dd11461b58a74858727b4a1a88e4858327242ea8b9704b2373453f84e329a20ae6427929f28f909666fa85d50dd201bc01c803d007e01d41608b9714a2272434e85771bc617d430982b908de096448042c19bea17540378039005e00f401f80750d4a37cc43a8a2d1366299434e85771bc628f46cf8613146a11bc34284e111da18749a8952505760b041618855109e5f543f8929f08a21b143639847028a14142c54df38baa1a946fa806f007200f401f80751be6299434e85771bc6367c2fa861308de13846fb89cd11c2271434295250c3a4d4442a884f05761fc494f97d50d8a1454c234df78dd200e401e803f1bee37ec53a82598c3a114c79e91bf24b639f431f841504b25e326fdc6a5007600fc342950110aa1fc46fd4df7920e23f4a80861d08a658e26f9c9b91be6373452b4df58baa01c4037803d007e01cc03a85972eaa26e45168a511bea2934237845301ee262c1ae8959067e0cb49114df5807e00f4baa8a2d14a226e46f9988914ad37cea80884f253e175427f8ddfa79217526bac4fb194917566ba85d513a5367e01d803f091d17566ba8ddf14f601cc6cf80750baa29942e48a831bf237cc17a8a8300e201cc19f832d245537ce2ea8d7506d225d22eacd751bbe29ec2fd8d9f150637e401d803f150e1a146fb89750d4237cc6fa848f30d61a7c2758857121a290c46593531006114c05285d49bf765243624df980e201bc01e803f00e601d42cb859f2eaa297a6fbcd751bbe29ec6cf8a83150e1a1401e803f1be661ac42a87f11bea5d542cb87609beb2a0c543868514f637ccc358857100617ec52e97bf13fd37ce53d8a8300de00ec01c803f00e601d4270848f0d3a29742e489ff08d2167c2249259083e3cea6efcd7513a635d46f18ddf14b9378e01e803f0d3a182c2bb4ddf9aea3734543995f007600fc6ef84eb091e1a844ba81e31196378601c803d09d202947814dcd807600fc34d8dcc9bbf35d4521995f1b3e2a0c038806f007200f4a8088590e8e232c0e481bd014a4a6c773815f03c626841ae89749b3f367c6eac4eb1e15367e6ba8a43002601c401f803b0252289c34a806f0072123c46581c9037a367c2688127285d367e6ba8a271486004c03881291b3d36e6038803b007e01d433a8db89ba350d45264dcd89de123a6e3c6750919370e2cb97549aeb0e2c9738d750a1a01c401d803f00ea1334c6c848c9b7b4094779816f21dd) (q (ReplayFast.packedGroup 6 0xb0c15f890706570d7c195899a858300bc12e8a7505860b0415f890706be0d9c4cd896f065722043578a2085830b0c315802f058225bc1ae832b13350b0601782c3082e241c1b2823d05810d96017825d14ea0db420b89070baa295c2fb803b007e1d0c1b2882910ea157c82a82f7073a486a3a1c02f04ba29d41b68417120e175452b85f7058618ac01e803f32120d7c320899b10520dec98e441786da00bc12e8a75058618ac374825900de00e401f807304ae08e42fe81e305be295c9018f191c961a4c20b882b139a1054952436d805e097453a82c30c5600ec01e803f14fe1a943b5903d0e860db44838239082625bc34482f703c6585c6e18a568827104c161436d805e0db453f476b805e097453a82c30ed6295c1c095e88ed701bc12e825900e60b7c0178a75058600f401f86130d3e15dc2b9896f0d06165cabc4743805e097453a85fd120e0db61af836d1335105e01e803f2fda15d42fa978286cb640416142c186be266a12ec02f06ca097420b896f0582078c6f18a568583097401788c506ca00e401e8f05014a273212ec2c106ca0b0c017803b00720da412e825b1d7e0d843a181e305ee362c790837b07223cb23a1c2c30c5661944a1425d86ca0b041b482c3047200e401e8f0504ba0d84213888712865ecc1bd8395236d109e1b08a65058618ac3a188af111a109c1bd82e5263a220434886a325411d0e01c803d1e0a00ec817817b02de470487d84d12531109e161888d307622f2160c2c306ca08e431d802f084e1d0c3b582c114ae2e9c4368a6891030b94ac6486d805e29fc352896f0c5635fc1c082e32f0d1dae0178743084e25bc1618365007a078c8d58393070a46da3a1c2c30c560d9411c842714ca00bc1b0874312b2362c1bd960105ca1e9cac693150d4a1ab41488a510b9629223a1c6e9058618ac1b28239084e0d8401c803d007e180c3a1871f03c630ac782841523711c7e16182390c56221c4a1871f2f711d0e16182390c5625244bd91d10e3f0dec98e8762884f0da420bc2c306ca08e4209c62b005e0d74b05899a86cb00bc1b289070c1e104c0328a7e882700bc01c803d06da091c4cd436d8d4a0b0c017958d05ca0d9c4b7436586d60d9430682c30c5623541b088db06f608f4172882f2b1a1e9c35286ad262a2404a1888f686cb0b0c315836d06ca0f2e46d832b847a582a161c259005e373449b425f86f623f2017c2c3005e0cac27083b73186096412f43b78bf22eb2161c32b09c200bc2fc8bad0586280c357802f0a0a4eb2195c2c3005e18ec038806f00e601d41db846f0796367c34e85c91c02104c19598088827138c2299284879700ec01f8a0e876f00ec01f8a0f058626cc01d803f091212a40178d9f13921a7435289b929622692195c59f145d0b0e161869d0d2a00bc01d803f09d6122425483cb109e0cac94f83b687971a0c99343b794364d5c4f9432b909e4a7c42a87f1005e1bf4038806f00e601d435298470e86282212fd37f124900be017825f12c61a3419583b7146a511c427929f04b24dfc49843b7805e2854017832b0d5e23a44f6425f8d42096401789310656181401d803f26fe21849ce95dd091d0436302854d03c60434957825f2a5e215c3b389ab1031097e209841f32da1772086c6050ffe20243db936d0ed6215413384172a5d00be6f1871f07960cac12c88e11226233c49592bd03c6215ca0b92af2a960edc12c88cf12264af442b876726a621b4302803b007200bc01e8881014a13a49598de11d56097c2ed84eb021a087c213892908aa0b1a470c3cb193e23844784c9f8e3e23846c1958b257926ae20a82668e3f09646f1835d0e3e0f2c1958de306ba181431588e111e2262c11c89aa91c3562ca2c43cb84ae0f2c01f869f193d0f2e6ad88e10c560f2c19586052ebd356e345868d1b0523861e5832b04b2244c346860f0c0a00e401e824705ae245413f82e5046e2204274987687970df412c8039007a0e0412389148657096401c803d06560f2c4e2891b129223846d4837b1ab536a66f189b90bfe096448d8039007a5d8c6adc24712f52d663178d5a87970cac01e803f07962d64adc8c9f84b20d741b38a2d1b12233c40888fd847a327a1e5c32b06ce23f2195c32b079627124d5c37b1ec10f2e6f1825906ba0f2c38fc92b122a126e34598de8797378c4dc871f12f50cae30382590d620cac4988963070218ac34694b6865701cc12c8015040601c401d80390026005c01e803f00ea36a4a1e941b123625244dc89bf070218ac0f181fb025226ac1eb8efd212a466c816849b233a0e5419583cb2b8644da6d4c259007a00fc6cd89c912924af4171832d10aa213c3c187f1253e0be43b0937f03c6165cbaa892a9b371a1434689669b07378c4ac4ba78c1600f401f987496b3183c4704a2d86ce0d7446d4987a75a4cfcc3548eda5a64a7c27f837d2b05225635094c690eb1874320483f8c1a62c22eac03d007e366a12ccdcd04b1172e0fb943c858300fc52b941b14e90966038803f04b21a5444a85d500de00f403980750582295cbaa941b0aee165c2d48a750bbe17942fa861325d61874483988113360e1c15882bb174d0b062ea86b104b21a5444a883f058221d4478835f06ce262c4ac868d0b9521d62ea82590d2a00fc37e803d0aee184c47082c310ea2d64476886708a6) (ReplayFast.packedGroup 6 0xa1419f842705c6004c094838906e20184008806f04b202fc6e68937126657c448a85f9065a52b47e0819921710a1621382e30ed601c4009812907120dc4030801100de096405f82471b9a01d46ea846d050a24dc48f8929122a1a342fc844d21a652b40cc8fe288771a34c3f42858ed60e240308017084e37344e6874312f5018600b82471389005e00b824713da018422989dd00de01d4234876b00e60b044f38285087627cc2e3859d1c0110ee123876b0582105400a803f0d725f6c2ef9608882b00f401f807300ea175430985c70ae50a1600b89e7048e27b4037807508d201cc2e189e30b323802030cdcd002e27e430284270d1a091c12c891f00de01d4234876b002202fc00a807300c22394142835f12fe226c172823d09d261dc1b8828b050e20844084285802e37344fc8427050a20ac9ce843a850b005c12c891f048e27b43108dcd13f21814322406184b2005c48f824713da18846e689f90c0a109c34686e700de01d42348039007e01cc12b8239057e0b7c78a92011c8a107c20a936a802f01bc03a824708d2096401c803d00e601844988449002e0b7cbea88ce802f096412380611262112430f8dcd126e1814205806f00ea11a43b58427002a00f4039801709e621b421d88570fa6200c21c863f078a165c142858d040a24b42bd919e90db00fc92d443b8c0a5792142c259007a00fc2cb855f2fa1005e12c824700c224c4224806f00ea11a43b5801729960f5c14292f9250d0a1612c801100de02fc7f140618ed6091c142843b088e28d44368371017614240378075048e11a43b5801104b202fc01c8017007e1c5c1eb806108363a8c2178e9e90db0a14123843b1b9a29d430284272ec6264405d886c90eb106c917486d8ed600440378259017e0e2401c803f1f86106c74e443b848e01bc03a84690022096405f9710850b01bc03a824708d2004412c80bf007a1124142843b01763e7a21dc03b20ba109c17b92231b9a00e41cf88c51e7a05d48c342858bf6109c373868d264a11242fd862d081601bc03a824708d21dac0088259017e00540398857109e1f4c40186450c7e165c142843b1b5a0f14c17858d050620461028fa6850b11242fd8259002a01cc1428289305e080c71c476b884e091c6e6802f04b201c4037807300ea24f45438a7b13fe1884373868d0bf22044521844d13a6102ca23885710065d2c3228875057e1dac541890d1342175411e866914bd2046017824714f6109c40888550fe221b243ac02f04b224f401e803f0b2e167c52e857313a6184c9cd82bf121921b66e6802f150e1a34275802f007600fc78584891506289c2548df90d521b12408c02f048e29ec6e68a872e1a109a3c6c68d30d51dae0178259127a0afc1af890c8e8717e4c0f442784b2244c017897500de004400a8073017e2534160820512be02ec0fd8fae882f521c3b0425dac02078c96992a0848f09746e680650c1e177c01f941b048e00bc12c807100de00540398075040650f41b7948d127a2a1c4868a5f13a6105c537425d848e01c4039825d06be0cfc213471f8a12592a213c03b007e109cb2595e10cea36fc6dc44279bc600bc038806f007200f40398075150624344658a5f065a078c69589d284bb09741238dcd04b2378c52b892b1316510445789b90e46216cc8e425d848e1a3c2ae8dcd005e0964038806f007600e400a803d007e01cc03a82e30406097449e8937122a24cc31885ff065a104ca1c88cf0c1e5e2c16b942304fe171411b88212e86532c1b895d71be661da209c02f04b224f42cb859b2f7a24b212ec07300e20cfc1238dcd005e104c541825d06dd104e6e6802f08262a1c4d085ff303d104e355832d1b9a096400a86310826266ca20837330c61e9c5a88a690fa6241c35e965129965e2c1e284f3088627e4316986c88270cb401e825d236617fc12c88112ec6236a12ec6310aba096400a801700e601d430782d7284609742e242479b9a096401c803d12de244c2138d9b082623541238943110e51043918d8310b617fc37b84e91291104e0398071005e25d4213833f1b9a25bc6cd896704b2005410189130026095c303823908261c7c4a183891042257c09481fb0e86256430597ec8e8701cc03a855d0b36171485291990632479238fcdcd12de0964489803b007e0b9c1b9878d30ed109e01789750c6237344b7803f28365d74a46806512b2250c307868b12922354284987309c6255220bc6e70472189c08644138d0619d46e6802f04b225d44b7891311aa578430382392eea250a1e5c17502d23b521b6c23d19bd0d9612c823d0476233a195c1fb266d01860308fd31faa10bc7e842c38c1a18c432b42c184b2005400b80750c6a097635e83d52ca100be017836b005e0b0c315825d06c20f2a12ec2c304ba0b041b2836d005e0cac11c860303c6109a1b6c963057e23521b2c02f05820d9446a83610e3e25221b2c06f04ba096403982df005e00ec01e8365235640f417b91f707220d8440891fe86cb0b0c12e802f05820cac037825900e60b7c01e935e865701bc12c807305be299401d8039007a29344788959057e46ac81e8f1905ee47dc1cf88af02ea4552160c369005f0b0c01782c106ba266c11e8412858300bc4b7802f00de097412c807305820b7c19582c285830d94160803d23550d96017825d14ea)))) (q (q (ReplayFast.packedGroup 6 0x3e6a478c8f12496064c7f648f1832e06547e748e9a73a4adc17295e50ba20d0a472c011300a4f12470c15f103d236e86e8feb031a464a46ac1871edd2146c2388512b01233e31993ab05a617943c446118c2227543088a01148a111c46784e511992236034806703911846308888d11aa13ec03480670392225c0de850b10d9184644688d50c22007c03683c3088e233cb588f3d083e496a467c04b119d2356308888d003e01b41e189a700d2019c0e4889d2d6206f42728ef52302106c8b848cf9fbe0144942843124e91846446861100d2019c028804b119e269c0e4889709ce06f446a917708623e5a467c88d0c22013427188cf09fe142c4ec812721b123560348067009601348678fdf031a07248c048cf8c222234271806900ce0144025804d088e433c7ef81c91ad91846308835d111a18441b489fb09f601444ce80f71502164c53589fb00a201342858a231197049c462c3cf219518464468611118a525454088cf119629da467c01d00d616c4017865d04e207b2465c04b009a11348698fe3031a06948c3839524792316a4a89fa8c232234034801b118a27ec4a786992d121a2430884ff0d4a12a49e4832d05c65fd443148c5911a13eca4a86c100d20144025806d0a16288c26684ab1fc922364ef850b111922f6274943e8897050c0a086c8816f102c22580b7087922be3529623304d226e1a88166911b141c028804b25c5221e865843121a122060c9818f1ee121b6028804b23063e6421891789023146c8c147a1820658dca4543138d420c4a3b9d39510651dae00892dc8d970044b7640ab81a605e405541fda7261332007c047001e07f22eacf211e8e1b0c79f43bb874e0f841dd442787d200dc06d81410e55105603d80790b8d104e354861f079e16741b2c57d101e10e2160d363315e122a142c6950915098601980311d51096630f88030fa61124a6042318816187c21c407585160a248f040739f6a3ea41438fc880e301c46ae84e5167901c627184e9163d01be2fe8239057e0982032c0352add00fe2298449190500f612682b080770044041823104661b7201cd15b1f1e10c48ac402f8c1616c4ba7401780220134a074015a4723ca420d922c802700dc20d83e9292d004601782850026004417389a08023005c00982e132320e741c8807304b20054101801100de15741428039007a01d441085c505ce24544ca8a2d15b6166c0fd8f0d2342096c8e64013807601bc0389459109e4b4c01f88550fe2004c194807304b20054101868b28821aac20986c6807f004412c9441126500ee032803b00e25344037403b802e0a1400889950d56096448a802f1342004c1948073002a080c038806f0d161a8401d803f10ae21549dc87f12ede2b6cbde859732921b2a009c01100e201bc34585ff050a00bc12c8013134224544ca80650dee215c9dc976f05822b6a032c427002d004e00b836700e201bc1b28013002e646433e807304b20054101801100e201bc345855d005e01d41b88379127a24cc82889310b925ef4a2c985f1259004ec8783428023105400b807100de1a2c2ff86a1005e0964a0c82e106ce0d9400880131279004620a8017066a0d9c1b294190cfa0b84008863b00e201bc34585ff0aba1a8403980750dba170c4108371084e61da008c415002e00bc12c8065127a24c41b38365002116363bb93f72881019600b941905c2105411e807100de1a2c2ff86a100270dcc3b998768023373403285e3002e5064170841500e201bc34585ff050a004c008945106e2059c95f9876882b01cc12c8015002e080c038806f0d1617fc14286a1005e268448a86b9066a1b744468597082a2644a1e8adb0eee25ec40684e929a51056142802f134201bc2ae807300ea18ec16085c280df0a1400b86a104b201bc01c8015007a00fc0398415122a262cadc85750d3e182c101897b11b60b7c4c882bf0b1a26542d4888d15b602940fd8f068b1b0a1412c8415122a00fc00b898b0d3e236c01e95b90c16264415f86210d4215d42cb80710d0a109c9a84415802e0d9c20a4573a8821ca49514415882a005c038857328821c8c42d84270de915ce00b8259007a00fc49595b90d3e17d448d83650f4201c412c802f127a005c37a92a309c624cc6578928884f13846d7441580e2005c01e803f0bea56e46c4428586ba005a038c01706ba37344e68259126e266c11e94410f4e1d9c142890700e25ee446240719b9a0a144838259126e266ca2087a7277200bc54382bf14ea378c52b80710d7a1ae4534976f14fd01c66e6828500e2241a142c367002d01c66e6899b00e2004c094801104b201bc05f89cd126e00bc5438039057e29d48288395118a059c052815f1da2091e760818d1d2901862c68fee802f005c3b58259050a091c2138061082a246a213c03d007e15d4bb08572882b091c00a807304b21dac1428821040a163421342478ed60a144108247002a00fc03980750b86171c20a97710bbe5f6a2c6d24d051e47c2030c76b050a20840308017137e16644dc4427850a00440378259017e3f3400a807304b21dac1428821040a004403780bf084e00ec01e8fad1f423d6414382f71f720e747df4285802e37344e6858d00e601c43b58285067e0e24008806f04b202fc21385d512fe52ac4ca45d580c217e42c6981f084d163603980710ed6) (q (ReplayFast.packedGroup 6 0x28922d2c813272a28941e785030462274217ec03500660ca419a89730d1a0bf2216c2e305ce24ca131c5b705fe0f6c28486930b2e17e4260952906e21ae4973951b0dbe0ca41cc85450a9213849de842d04c601744a5442d8066244434682e32e31098e05d8263079e140c7ed426392a20176171951080b70bfc2a7805b25ce1ae4a5c805d0b6e16c44f5892f017627ac17f803107b6284c1e785030a123cccac88fda80bb636c525405b8dce00c401a803714b621e453c85b10c1607a4a0f890b13fa24ec4e886070472102cc1787630f82098cbbf842480b3016402d850513ad016e17f83a30aca01644f086230d5a268c4388031006a181402d89eb0b62182c0f4941f11c624741c082390e0e21943b3826680b71a4c01a93ad10c24e7426084eb090e016c346894b066a1b8c44c856d09d2470202dc82730d501662b283a305fe016402d86230d5a537c4328863277215f42cb84c100ba1b8c346833512ad017631186ad006a00cc3c1933b0afa165c3718329066a25044ab405b879e281a02cc2ff0aca10b41e786230d5a4d5c43293b90afa165c43187010f061f4c28083a300b208c401a803309821b8c1948335128e1a344a040598a1a017402d85a50fb21fac093805900ba12f425245678702258a216c4c10c461ab43738567066a1b8c2cb85b1142617e4b2288652772200c2be863f085a0d741b397c5130208ec47345678c461ab44a887c50ace284a3e2c68d10e607a42d8860b11ce507c30398ff1245159e4a8964510c24e74b86456594320e8c52782ff13e2271c312874514fa1b9c2a78605081615943e287c126a64cec9b688571076165c45d991d12ca07ac45988fe8acb18142b243a385fe25f41d186010e8a29f450188070f9227c42b2ca0f09d222ea1d1c97d0c020bfc2b28a03100e1f241d189d7141e13a444f43a38c02280c40387c90ffe1ff417f8031006e159c2058a0f31ca20ec21284e109d2165c22184c10dc6152c1d1865d116d159e3008a03100e0bfc2b387c90ffe4a7c018803713fa188c40484090852209e274889890134dec27992da8acf180450187ff0ffa1a2c01a92e70d72159c48e96bf31b627aa2b3c83b0b2e52e22b2c6010e8a00d401b85670d1e25b419a84c10dc6287c2cb85650ffe1ff43c3c83b13ed159e2608601006e00d42b388090f0e264c3ff87fd0dc6165c3bb893525ce2a144ae8826932700d40198329066a25044b6497d85fe1d1451689ca92bb287c1e789f692830b8c17e493392e60d744cf48d9806a00ccc2148b384760d744c94745806200d401b874527fe293c1b4836b12ca0d8447f92af1326180c404823b32d91d161b5803309da6264a4a8369107e62c42fa83610f961d144bc8947136e22cc4e147cb806a00cc46988ef11b21a3c172943713c91d1601988f512661f2c3a2897314f222cc52d49338066260450389511166284a47ac033116e222c44288ad1167166417289328f97188c374854f006a1d1411d92b30eca1d8c3db936d081627844f289610f0300d401b85990ac91d164a08989131e27942cc87ff0ffa20ec4be42ff85fe299c1b588f505fe299c3a28a3109da22cc019836906c2257456d9495148e057c3c0474591661d1427289bc8e8b26f450687450f95283617f8a67006200dc9a9842308a628323e5c8b3006200cc0c147498f961d240c1c1bd03052836b1a8a609413114c21149e5806a00dc347856685ff0bfc47a8607141a4c9442b935313ca282450789bc941b0bfc47a88b30c0e00c401a8a0d15b608ec133876710ae28ba506c68d12ba1a1453182ff11ea22cc30389e5006e000c1748a0d10f61ae4536935710c24e74517c6f509d226f250ad41114050bfe50a803500660d9c4ae868d05ca0bfc3c188552bca18144de4a2d8bfe1a2c50187b73149289e34682e51ab12886a8093cf0aa1286e35c84b6942b0d7c56d4a0f806200dcbdb4a09937a13a445941e985ae00bc2d881e90cba210c4e2833d0dc5280e01a803713ff1a2c2b349f980560f5a008c01127c527ce008950693db0044bf049e780224b324f1c011284d15be008856e8cbf004432f49dd80225dea4e9c0112fb92736008936893930044bbb49c580224ff24dfc01127e126e6008973a93670044b9a49ab80224b624d2c0112c8d268600895d089970044265499b80224d924cac0112849264600894149317004476f48438022210a4bfc01127b925ee008936692eb00449ac402d802200b2041c011010525be09c918492d71a2c997496383f6258a4b3c211043a47520f2c1e50005258e99b935b2661257e10494f704521b8a4acc54d0d1e0b8c41b4955b1ea4c9a4a7c6390c6a08124a6c011080625aa4a4d375034a064c84949438272126421893ea8e9f0dd43a7477589fa1dd247bc0ff11ed24f61bf953683fb055c0fe410d8dce043221dc2e508751d76373875c926f1a1cb0d49338c0659ca118c449046124c60a481c8925b1a14b1d466f86e619ba053c3e1014d24ae1c593769253182cc6a48fd871623f2492c15102a61b8a48fc6bd2c590d66ba08358923718e4bca49158d6a543a489c6e918ad243634794388f031a3c3c04907806e5882480c5fb2f9123f612193d480270044203823327e9001618898b28003106c002873901520004004801291ef053c70f930091e323c48b491950356) (ReplayFast.packedGroup 6 0x2a4b1c56d2c0925861da93a1000651124aec4e502be06f40bf495781c2038c1d2495180420bca4a5d2b931d1251e027822901052506a618cc092774b44c74425d85ca097249ac6210c3e186c5f44933ab6a4a1a497cc0108922f92494c453088e2bfa491cb1915d2112457c491d88922dea47fc37d11fd246603d808105bd244601f9553193900fe01f8c73089a31ba485d107225218f489a4905834606a483e48ff86ea328a47dc5190a2e4a0247ac037006a00c478048f391e6328c1b98c0491e70ddc1c08bc691df0e0c5e842d1acaa07d416882b091d74c8463a48e78d620c7a471d32119d5237e1e79230869713e4093834a91b32da45b8883b16d5224e27e84f91a0921e627f966690e700a401582f290e30b8c60f42a7854e50342f9484590e2224c5af834f10f22e4c9b18b6f108a23644398ba2908b21145d2887106e213cc5be939110c24e744498b5f2ab20d845d1487990f223645d18845174a2dbc30286f5109e4a7c46f84fb16f9237e4388371108a4f0c5d2487990f22366449836116bd22ce34698de915b1034207802c90e321c45af889385ce21145d286b111262a5a438c871115a2e4a438c361174621c41b08ba3108a2e9435888f31166279c1ae84f316a62dbc608860516c122ce4228ba5070613fc92484d1249522b64228ba507060d845d184eb24922a5c2748b6e8cbf071c0e288ad13e6132429f865e915b071c0e289a513e61184b24489988c611843b586e30ca60e92449c845174a59c45be487990e22e8a422c8ad168e22642798b890a122e4c5be8879173e187c4498ba109564b8435e8b9d079e524c2ce86651089224e45692e7168d21e64568b4711262e2444c8b7d0a122e4c43c85972c1a2dba43ccb89115a2d1c43c889916fa0f3c093850917261adc4568b4709e612ac25287e10fa6504c494941e915b22b44598b9c91a7319c86248b383f61ad4313889909e62e245be8127266e0f3cbc888150ce21e4c49e48ad850220841c48b5f047a0b9c45988ad16fa2e240fb80bb024e5ef445bc3fb07aa009401480c7025e3dca459cb5f05ce08f431a86bd0b2a07dc456c37f16fa2e2431680bb10a5229603c82029133532c5ce9457168e189c0fd8899174254a41b8838916fa2d7c05d823d05ce214c5c44899a8ae2d1ca658b9d03f61ad444c964b271a2d7c5c48371047a649a44cd457168e532c5ce8b9f0b3a61249dc88470ec22d4c1ae989b16bd224ea508b9c90f34b9c5d04877881a27b2439c4e9152d21c62738a9690df5caca8648278d524cec3f895410afa124436248098c4e602a403c32d0d561b223ffc203044e08a436e47fda6e2080a3ecc6b920a22084c9a86dc8f9701fca7247c9845e08d4189443b86e610ea2d1c5a309151f1618681468f8304e41f296748f0f153c1e791c684c7187c22682628ed3155434986808ecb0decab44763849a0e1c15a475f8c46639a3a4c60d0cb51a3e04992ee884b1a6c2464423880a11ba17ec0a526a61d9c3af842284c7148cbf8863e83070afcbd2418187125142037c2ff00b2098c01a8033084a0d7c1ae8181147625b4482818305c601bc52a89e50d1e50da037c90505fa29cc01a8749150a4b9c49a806f03f627dc3b2933b266e287a3a4d47d10ca4d4c3e089ca85fb21dc01880350ade16c43058a85283e24d411c826732021d8a0c1c6091395060601a803305fa060430388d30d1a0b8c6ac41818302060c01a80330e921a3437b8cad10a91d2643789610ade16c43058973283e2444ac586f4830700c401988ef115a255c515952f030621620c0c63b0f0e1bd442c874710ae1d9c01880350066237c4a3889304ce01bc3468d59030208dc48c82e102ba0e1c1ad44298bf22eb4c61442585fe098c01880350e920d9c21489cb11be25e43038424885300c401a80370ed2181437a885726a61d9c50784290bb6099c4714769806200d40198a3b11862664482823b0c12099c3b481838e8e060a3c3c031006a00dc30286f510ae4d4c3b384290bb6099c47587c111f5109611d84250de91d2617f826306de00c401b87c50f921e1c46187490846111c4fb4749806200cc3a447878c0a1bd4018803710ae2154a0b93530f061e1c21187c10f96110ca30898f12c21a3446c47c99476254c4c287c911491f2e45687cb13111e1e3c3860113ca25b23e5ca5512ae1f26346991d2fce23623e2c0350066272c4a38a2712f1098e018803500660dac1b4836109de20fcc5894950bc617d43e588f504c608ec13387690e8e58540c0426392f226144c7898904c6584c3e0c031006e28223c3c035006e17fc4ff47858d2a13043c0c6b90dbd1d162d881ea8d5b0cdc98345a59d9e3cfc24c8f348acb02440b3442d87fa11a2160c4eb0a121a5426082c125ad1096bb3826687471ae4c6d42fd8bfe2854a6842638bee1e0202ec031006e102c2fd84490849016e41d935b26ad016617f87450746159402c8a550d26016c54292e70d7224d4260951b0db61b7c4b6859706520dfc02e405b8aca130417f874500b2159450f86230d5a098c02d86e284c7287c2cb8623190a21949dc878680b70ca419a896d05c60e0c09393fb190901662b283a300b2016c17f82632972289421684c10dc6274417e87850fa627f41e785030461098e02d82631436296a131c26313fa165c17f85a51076))) (q (ReplayFast.packedGroup 6 0x1ece3fe87b292eb19e42474109821225d25d0c5592889246648c89d709992e7e8a9863d23212dc60228b7094eb036453a4b9d8c7251da3d9cda10f663dd40d2906896f72dec8114b93862e420239cc73914e92e260c2818f0322446a3bec0d90ef929de09d8a7694c3085c10e913a8e730374530472fa04611e48c04009806e1cbc39c841f2dbe0024a4b4b818ab61a025bec219044246a25bdd01b0c7a40a21dec0350abe0fb41de4b71808e010c7b14b51808a2d425b7d151220606148554b6196c244040d2906c96c3067c0cc90a896bf45547dd818d215d2d4e8aa8185215d24ce4a48fcf22d2063486248fb91f624ca5a8c0431ebd04fe09e813f24492d1e4f88d94952f41dc0c7911694f329e48c3488f8c76223c526ca4d10352a1e09e813b02664212542ce4d0d012a0e10991428ffb1ecc3fe8193031e3d7253fca7d25120f9c9344a7d87e20f8c93c40db94fa034c06d8f1494fb3ba406b915094e729cc7c680cb1dd129ee87b8f9b0332424a53ccfe3031a434a53bc141026a3fda24fc49f2d9929d6abf951d1f6529362ce9822911f223c2cf8672946b293451a8f4894e7034c0668e9a94df101c2664a6d8a3e48224f6c5f90d0a2eba1d7c4dd075e27b2347c68f0126019c4dc4a69826e400a532c21d14c9299e8949187030a434a532c13d2b920cca531c24f28660aca3bdc77b058924be31d964d125e2f5a530c0cf1f25297e1f1926e94bb436c0c7924694b7010c7b54a57819e035474b496f808a25ba52ad0e3031a3fba528c195031a4002527c18d1d9929360c681931ff1292e2ad85e10cfe54c41894a1381ca284a524c2a92b2d291e7f881891ff1290e140838e946b063c7a84a31850e0a2c7a744278e7e109a517c693259528b60a684cc944f12645084a25860e294a50fc57b05fd27fe139965293c327848f98217235d278610c821d234d27764ee89e1043e08448ec49e193ba471410a91f493bb084c110821d239924ee8ed821123ed1efe3df8ae0916f0864b7f488f9666114c2268cc691174d34b0148358b3e65aa3fed07121d606347bf47b38f66067c0c4819b1ebd1ece6d08187030a3da239dc3b300ce0c144dc8577014265042f5824f29351c7638c89e1030a062c7b847198e3227846d847199eea41a40d390f288973424641866f17c911167a9900d03323ff21d4c3a9088a3d0c20c8f2e888b106c20e925e8753496c79e841f25090c7e9718433085e3f72174cfe3247a067c89442bd843208748d5400187d20002148c0f7166d082e57e877715510236174808d06d22b820e7c2e9011a1a44570408d85d2082c57186b1141a0234427929f269218a4569408d85d22b441748605011a2b5c1058ae30d62222c4478891141a0bac176867d05c203ec56f86850dee13844ee96c109e62b4c4f6870315aa18a4205812709ba2194431815d0fa64fe43f8971b016e1f7c190844b0426500422283c7087103ee19a98d2811b0ba41058ae3141a19f433c947d10ca2184401939d011a2b74568950109c6580c2298adf0b2e0cd437084a9127613dc56a408d811a0ba41058ae328fa21849ce80fb15b222dca6840fb8c16507c2d88adf2a022b42046c2e904162b8ca3e886510062a9439d8ad9143e2b7404685970b4e27fc56d408d85d21cec56c867905d6082c5718a0d28fa21944018aa5143e2b7430587fd0c56218c9fc93b9262a1ac4373888b111e19f4170941d03d65c2c56d8a8d03ba153c0fd87772bde181c11c81cf254e0c9c18f8291052a0f9c1d48835026e0af404687b30e3a1c6434280fa943f18ac2fc8a1f0b2e07ac56891e91519287eb018ad08e770ba41058ae328fa1cec43048b789c62b42105c2e915aa0bb4097812705d22b4c50f8ad709ea082c50682eb0cfa0b84870870d25c22a942ed8adb2e860f1445b4a1f85d22b4c1058a1f07162a9250fc50929960ba456d8a0d05c22b542edc1fb0a060f3c2ed4a0f824e4272105ca0f154a0ba450682eb143e18d456d820b2a09287e33e8710943320b4ba54a158cfa19e4a634a1387fa11ba506c3751419283e33e98d6941b0ba433e837f07062a949708ae29413464c0b8902a913308ec30399290685210e44c846108c6210c3b582db0749281e2a2854102aa03bc3654a0384763d82182c6a1060927fea89937e916f02ec09385db03ee5ef445b85948bb702ec31687df10a61e3c2ed98b68023012c00849fda58a142c15282a10e2127de0e981ec93e304fc0a18145203927ae2b697392da50a7e07583fd08cd09ae0e8829f080215b498292c104d51d6e373875a93cb0cb459949e1830e36da4ebc07d30d127465958a991562555457e49cb9ef6439c0c6906c938f5d4495c992c93871abc28292c892f3402c87581751db12546011895090e70764103469186d20d8434884ef130a21cca4a96c1136e26f43718979090d26f626384c526022e0a4dbd2fd0da2122a4d2c121072e06140c68f8493473e4c8a4828922a1267e8708319245126668de82f72441264e0b6816920c1263e2238b80931302042374873a6461784277949506d20d84348887b10e626244bc80c307852626243848f098e5b724c2c4ef2646178c26e497d8a4244a24bcd32127420d8427796c0923b114c48e436d857e0db24b9c16f02d6407a25ec3ef097925b68af92250a42488a005c21905ee) (q (ReplayFast.packedGroup 6 0x66c8b440758a5a01d40a984cd27260adca8b84790e760e4c61587b28e77142439d48d988fe294a3bdcf191e8e18f479e473b8a5a18ec03a8a7b1b42236423f8da102a6294c0fe870b074a0c3419f472f8e5e447c0c7907c8e5f0624a52452d80ea1cec29682b716de1dec1d084e10c7629ec49a80c52ace0a8414e94fb073a35fc397803f02be43dc523897896df1dec1d0839329f61eca5a9c06d00d213324e8c9d120791dee39d80750a5a138431d8a7b03fa53ec1d7959116a637e46e1877a96a70adcad996eb104129ee201853313fb1f2c26649d1a0ce18f482e49cb830e3f3a39dc50900ea18ec15b992f09ba07f4615840f015e08ac49191870e7644a24d1c0af04fa024a03ac07508f2268a4d2c6a1061a1b724d1c07502a61ae49e28a2492cf4a14906863d2529253e06d8df922a23bc436c803118ad24d613b97a68e77061c7f143af94f60ebc39d48d98c76155c2aa99332ac520c611794b28e773e240c6907c875f061c0c28f7285d3272c1748187030a3d92174cf8d0332420a16fc0e3007508aec0d883080eb0ba431d80750d7213044fe84c50d2a5e9c9708393073a1c4441086dd16ce177c2f4827b267208ccae984dd05be11d439d822a80eb130431d84650d7201d41d792e10aae1554ab1994101890ebe35c84c110f60b84a7d80752b220ba44c28b750c76119497080c5018e01e407080250046026cb7284dd09c211d41d78a1506ba0cd42cb974312ae0dc45338721925e00fcacc86438f4e4ee44018183039d0ebe35c84c10c7611944c292e105c21a541b794b3291a0e242ef8635074a15dc19486d91bf2242c6e1892315460ebc15f8cac875f211454c81892ec9073e48e88d880eb13044c2863b08ca0ba426280750aae155433f85e72ac6170ca4687c906dd01d635c82e9098218ec4c292e10e422dd443d94fb05c2259c1b78a15066a165c1d283710e1a01d427083af01620094b72949b126a253c0e789232bfa1bac1a187a7262a4ee440189d10c86153c40c89a3057e2aa42058aa693471ddc545494f8c7611944a788d4875f130431d8465075e11164918a78875f18ec232894f0e5d01d6a7d86b9098221ec31d8465098e131426e96c1075e178c347806b00ce01d4491967b10fa0afc5b740758c7611944a7872f00ea11124b3c3890f651c86174863b0982131c34a86b92ad653d40e48721072a0e7c43d871110421f6436e85df0bd209ec26e84750aee1ceca594873a07a18f483342f396a6441a174c2e929f61ae434a8391072a0e4c386948d25c20d9c260863b08ca2e84b7282f30ef7248c53342f385e656440638d7312a221ea179c4c10c76119434a86dd04ae253c179848f09c2133c397827d04de17ccb528dc485e737ec34a8ba114ee131c26286c108ea45ecacf8d592da6526c2dc887305e603243bd8df302ee05b4806477b92ce456c4d18cc70ef5253e01f815f1f1241f40c690f691ab461c82e816922510e5e4a789a511aa0e5a418cdb123250ebe34a83af091d0ba635c87110bce18e443d836706be0ba44a880c685d313041744769921637e40b4905c85d30d7c31d86b90e22119431c82e9124624bc01f815f06f2447a115c22b0aed0bce04196e10b86007417987688b5f16bc0414075906236e2039c07500e636fc8fd4dfba20640e40b491509bf34bdc8aa4df5a11e06947cb4df3a24a06148674de3a2c2422c0cd90ec9bc3186c30f8afc9bab251c15480f29ba34c5c26f4dc387961cbc31e8d9e9acf359c6e1817902ee3ab26d6cda11b5d367e6cf8dd120290f2e6d683cb02d63ab26e8c1751dc537362ca974303b24bd2397c72f1b9a3ad40b5900c9b9b05a40ba8eda8e5f43b4778816f0e5d291e0c781891d8205d45234d6d9ada3d526e1cf1702ea40ea6dfc28f2391042633f81089b7305c48764db782ea248a52dc04514b5253e4d2907883a307444a74b9f973e46026d8c831202205ac75c4daf82b20cfa6d6c3cb200d36a676b81752011368604095b09b3f05a40b58ebc9b03177c2f585e7060a09fa6b9d4491b0e659c6c081691b09294e52983071ae5366e76581751ffd01d603a80729b2b3ad40bc905a9b1705d40bb8f309acf454c6b3901a97075de45c14a25944a5b726c4c69d0aaa11f418485768ce719cc68386730892336a184c15302020c245294d838032059a6bfc92317492a1e2cf859d19c929de53b8a86924718ec4918929089a2b921fcd0291df205bc87a427b87f20f6a136c26d04f535ce0a9946a9adb05d40bb8ea09acf05ec77441f383a607ca6afc6390565026601180992cd5356e2f197d29ab32e841e14d2badea1a740f84cc7998e408a682d1831f2610dc8ba4b758bf217f45ba4ceb8bf258e4b864cdf9ace35cc6af4cc7a2b60bdc89e4cada3f245440c491028457561c115827129661a025c0d6f503aa2e025d7c22710e5036e06d8bae94b7012452d4a87950e3fcc09b901c98af315c8b5917522da4604778915b21160e9c20f821d026e525a64fcc9f031206148544c9fa202063c8364c57809201148634c2ba62e13722ecc63b303211342ec4c11841a08244ee40db81b2036a5d7c0db01ba03547784bad806600d40188eaa974f0d5c34041e58cee07925d2cba5242642f418d91de974b2e948598317213d2e9618c831d23a92e8e18c831d23ad1ff618c831d2289) (ReplayFast.packedGroup 6 0x2a1c24f488fab22223a158c5df0bca0ac2483c5f924d9223e447890702da05e47704907a1e605cc77b42f79d4e0bdc76b48ad915a241c8798171204d241e4c98177202522b6897906102d2463a447cf41225e05ac8c7472f915a1372339ceb302f2415a30bcd6716ea18f430b8d9502ea05dc79b46179ace2dd431e8b9f16f605ec7784615abc619122aec55d21ee424c0ce91948b870394a45455d8aba06140c590e0848f05e412344dbb1c6464c7a1816b2261127e6778ce8857b4a1486e929324ea497c217849e80eb0af4483400d801a01d423c815309b211de07f930106ba079e6c189e281eb170c9324075a9f603d403a80e92b26136c0068a250ae9034e0ca81911ee501d626d80f50c7601d40f38a152b220034a65863b075e034c0488415015d079e0f3800d01ea01d426d94cb0c76151cad9959101a5079e201800d01ea01d426d86150c7611a203ac00d01ea1ae4a2e85e72a52079c03a84772b36360434041e7801a079a21bc437231d136e006861701ea039cac980af03fa025426d4617801a03d4a9483990d72039c0ab98d30391136e29d84da863f0c7c9bc92e28c2b0adc0758546888b185498d41cfb0365ffa07ad4fb039e03d430b844509d618ec539800d144a515ca6595b3123211d444744458c2e18ec07a8a73001a28942a384448c2f03d40ab80ed00be003407a839b0e2903d600694cb039e18ec53c80f5080e56cc20a8469022313ac2a340f594f20034a2b81cf0c7603d450a872e81eb29e40069457039e18ec53d83890e5e100c4fe8469277a143403380c90ce62e9c30b81110aea03d44f14ba7a12646540d38f9a8223070c3aa873f022229447ad472f8e5e51b40694a7b801a1c5253cc00d039e07f429d83950e2b625c38a4a7388066382512c2a128aa4b12447d397111d27f620189fc8fb31f643894a15880614e44fe494fa85a377c62b901691cb00a41e147d98e2a19f4aa847219d9e05d4801471d82ea091a38cca5714e519ce40e86732f6206446cd46738ce606540c881771e9119cebd6817b2f5d10de8bb84371f2d185e09d81352005170e21b8fde8aeb1c6438e855da0fa0644899447f9b5205ac0b48eae861344c4831816f1e85073e2608695001a51742f385df299654a4a2f86b900ea5694184946d03ce11d434082e1142a165c0e74305834e434a0e7d4d506e20e541b383052b7218ec23281cf14f10c2600680750d721a54a2e85e72b3654a4340835728dd079ec4b945c839f19cc2fb872080eb0034bcf945c801b003403a81cf1afe518a0e7c55d0c76003453d807502a6569428484cd14de52a40fe81cf0aaa223a0e7c1cf0e16079a0e7c0750aba003428481fd02a61334a548a6f08fe11f431d8a7b2b4a073c2ba888e83cf003403a95a51b6224ca0e7c47f0611003603a855d01fe1ae400687bb1449003603a855d001a025c07f946d289a059a006c63b03ce01d42ae86b9039e370c30b8d890e1a03fc006855706b1073e23c98b10bc22892006c0750aba11e435c847f1b1213046e187d9098a18ec2e1806b11ca08bc13d933908ca165c0f3847d2b4a0e5451292e7039e00344a741cf807e248c49788e10f4e4ee4ca381ce91cb23945d34dc38aba1ae42aa8a249b13157435c87110bce28923ecc55d08fe1ae436e83350aba58ac03a41e78aba054c03a863b1b861b643ec870d1b1237142f085ef32862d9c5fd81e704fd37162ae86b9144b054c5124d898e1a01d42ae80ff0aaa184c1ac47d99b861b64262847f0d72208438885df0bd636243ec93392d09370e23f86b92daa1b726bfc509056d295638486808abb14242ae8d7e911f370c52a888f14f135fe03a82b72b2614242ae82b700ea36c431d8a7b2b4a13446bf838b291611126dfc17912cd35fe03a855d056e36c4ad28dbe888b35fcc0d84449b87465c44791869b7f518c4994db18a6a07f215ec2bd24553566857818f23fd2dd6c0d92948abb14242ae40d39bf229545af863d14f1033606680d31d491576b80807509a21ae46ac86d300ea0794acd855d16ea21ec6c0c3570ac92dd62638e5f0db236da2b4c36728dd15762ae83890e1a356436984070d7201d426897bb03ca5f1c2b4848e8c87035c06e80d11d35157635c80752b4a1c4431c8db11ab21b6436984c70d7201d438885df0c72179cae984d13162566c24788210d8236fc2cb815d0c760724bdd816701da6504b6989511b0215745ba864320ba46fc00592228c8724bc01f8643103d36fe26a84d12f2536e6177802c9b6f62d41d24d598d7201d434a86dd066a134424781e52b3e566c6ac838928dd356603a8d5925ce56946d8d46d1265176e1bf85da9137024444d4da3a30e3cf40ba905c9aff464c7a192851b6e418a6acc6b90d2a0e7c36e4cada2be424c18d914a973b20845ce4a09995a2824831816d202d075e0eb820290e704cc09e90b887970f2ca2147699bf2242c3b4816910e5265633b867f13291e8e3d18da285ef0bdc7694a5781b2295a656ca0902d205dc8984a09941243da62bc1751dc9241e9159211251249e493090e3026e03744834b6fa1c642bc31e90d294eb18f4926473994ea1ce2529c31d06364862523d0c5214e0c5c85c473b9fc644a40cc90d285430a84962403b81d200ea397cdf91216061453382f30c7a438a03ac50900e914b639790f72126)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a343ad4f858d761a4cb08490b8c7200f223fc47f12153e0eba0980e9efb19cc8bb4f7ba2d205b40bb8179223e413c79696d51b6d20e635b82e710713bae31982cf2f1120bec2788448ecb0dec3b2882e9b971c8c42d95de92f338646e581751b3125ce4bc89731dda05a4758490ba03a3bac0b790e883ab16f40ea4251921637e40b5877a83b7094417781da812b564c057809509bd3dbe145828f23953db62f185e90ca93dae33e86dc96fb18f493c49dd96fa27748d8821723e929d653a91fe9347268c0594e0f93a2383c3bd4cdd89d23372518ca312f693c562f185e92f513bce7798f1522cd3d9624b849521113d8679490eb035241a27acc213043a473a065c0cd01963e6a7a9c2d730f109a61fd8269128d277610f89dc9bc7094c050418f831e378a54bca9721de458c0cd908c8b6b3d642da90bf03323f1a2dac19b033e3db228ac5150b6925f67a98f4f03363dc247dc97d21ed145647d85148b6b23ec8c645b38b6a16cc04142a3854646527accf83222e069483b4f55a81a194432597329ea7067c7a74ef39e2a3bca7a7cfcb223606648614f4789120ff4a744f45a47a146c9244f418802251a79bc287042251d2601cf370312300a79bd11b03263e1a78acf151e6d3cee16997449e6f2e2483d819720e13cd62fc952c9e631b5436786808cb317942f586588a2b465428a91869e5306740d1908693ff27fc13980232eb13c5e87b8f9b033e45a20c7c18f0312061485e418fa22a063c83a4f15831206148614a97aa122a5a786d24b031e438277bca511ead293e77b8a4f1d453c2e7e590c3031a459a783c38327153c0e10e877c9cb7122c07f81e69a2321e469485031a2137d672d8df522c92e563459534923b2db448e8b949e0317fcbfb4eff98e603dc67148ff91fe0e0c6514efd827205148424ef9828204d485a4ef5a51a437424c92749de743cc0cd90909de31a842454ee386ea3b8a774d48512653b9e62e8b0e9dc70dfc5524ee186ee2a3276fc3832a153b6e2fc85fd153d3b5607595929da70f9c93148ef86ea23ba768c137211926263e5827513120cfa765c1f7189d3b06126838727b138e63038e389d2f2b8474b8b388d8f1a14aa645178d4a579c363450f8a1e145a211d94108453af617283449d67139466b481190225fa2754cea91d653ad634a84868a334adc9ce8898866f0ce419b45179d7a3ad428b851924f53af68c4918f0a2a4602356c9f30db5147635694728a1f143c28e4eb9848a00b275ad2830a424a2a759d193251a145c9494ead8a161362755c0ff30712046bc2918d0a36461a28ec51d1022462a754cea91d55143e28785130a2245fa28ec51d0a3e49f2755d1950a3a4a3a754c50f0a264632744ce8919413a9e645844718f93a867cc81a5212137fe2f185e90cb536ce6ff8e19030e36ca74fd11b209a05bc795429185222cca74dd0651e8a05d48ca4d9b9b36423a148c29115b90a8615093bd0cb53a668998f4502de41926b6cd6d1f2d3a5e07b8b3c9d1303dc6ae4e859aae03dc64e4e819d02409c77b816f21e529ce07b8ad6946328c4539828705163a62539ca731d3928c6518816f1d073a0c143828b1ef13a0e7bf828921f928c6518903105123d42740ce81202605ac75d4e8182ea05a47704e7d8006107c20c8d929cf3179c2f08de50ca939de27f837d2c024ae4aae4e6f8c625e22735c63330ad399e8378f7d031a43a272fc4070806196272dce5b031e06347e44e5ba182064c7b74e599ee60a248534e57880e100c32e42d985be004432d42d585aa0b640414e5389ce51ea21ac4e7086a149a726c3b5283510d621a947a9c9317a42078d5b2b12196a19bc3370105391e3ce88b68ecb4ae43b24be197c261dc71cc5ff1089180e011986084bb180c12e4299a62e0a6216fc04b05bd0a9615292c49b1738e46c5844d19950a8e0c4924a852f0a5c15185f29c8b17e4b9895de9c7f06847c84e3988a6362a719d033050e0a2c7d74e2f835206ac7b94e2da09e3cb40b7911e9c534454792816f208d36266c48e290336067c7b94e299f12069483e4d899f9e43140cc911e96c32d846c44e21960a2c0407b8ad28fff07643ff4e1f804a031a38ec1690e39383e0b7890a93bb086c11089dd26164692706cf3d02f64172700d463174f034c5d34dfb86ba4c026f9d517039d377e7728ecf03363cb26e2d04f202e066c80140d381a6631a6e1d24921ba06947f54a3582ee28d2000c0d70001255630e8954968f04ec5a348b7827a22da449c4ff112501be360806e830717f40c14db18292316a6d4c5f92e95365e09995ca9137041c44d4b7d843a2df24f5c14f1cbd088e11789ea83a3088c0e8491f8c5a247a692c2431a49214e1bf88528cd70df433543658c4a0d926cac61b2bb1362e688844919c536267d88f6503363dea6c1c34f074936068a590a7031a3eba1a2c37d068935fe1c2837d11dd29d653a923c9acf05b40b58d969297020c4dc87c8868b252c1a24cef84ea5c4a674ca9d01ee2a3262bc685264d2e7e8ff90af063247da5bdcec302f63fca5bace9702f63d32543cec304b641fa53dd0cb21be15ec8514a7986320c5c8504a7385123c22530d72126c528969439297241d28564b389d102f61dea4fed06502f63d124f1d5f50ac5264e530913904324532339cd8b0ce5246671688cc893f) (ReplayFast.packedGroup 6 0x12166b68e9316e90fb61f69156889723ec89643ed8636451a174c60f0c625ea407596828203479c52990c480730ba477e803905964b1401c810107420ba40a383930f650ba601c8101319e0e841c981471265040608083a10071040601c893500eb40b44a74039807201d482a80392c7a040403a424580fe020419f41d3a2d2413c0b4911e820300e4ac88093872224ca03ac03901260544a7780750072024c97e94730042009c4c28147072220841b7827520ad024e01c905b007253c48164075807253c404980750072253c1c881011dba094476f8e8522d1040601c8989012700e4a7880390126054413a8edd067e02048194093929e01d601c839f00724bf4816403980ea040407389312b2200e40498d888203142c03a810100720e549c9882129ea171cb9e8c671e3a417c6f641018a1601d4777824481270e5403ac3a50a16112c0809591099e00e43868075028e3ff43d18eae80eb142c38681d308960404ac884cf007201d41b780b301621be403b8093025a1e8a080c44b099e074c01c850b074a1c341c5870b08ca253c77e826d08f21204241810084db031cc5480c48203051c3d18257028e036c136946b0d02040447a94dd00fe01f409896650b9227745b8825107da0b24174444b80720d669e284db2b22137478a8077025a0eba0e9c50b0c62074c161987906dd074e2858245074a1c2c1c58631007210141ac84cf2cd2074a1acd3c506b203ac60942458c6239bc3a4836e83a719344a7848503a6075e03c985283a7253c240840507aa63c42f981d70896165412281d30b8a600c1b7448589062e82225c40531e2253c1ea84812ca21714225904706dd112e13684830aed0d66b6093c5045613746ff96cb28d6047c34e8027080a0f5423380793229033632e95bb0cb500e6bdd8039315e1344810403989aa142c1ac803920c602441d2870d016201d613c80cd1d5d00e626897bb0072073cb15930100fe3be201cc4d51f0613441b7825701b60d6430197bb0a160e94386838b0e164e1ca3681cf2c564c0407f8115102201fc09898390ad209b41ea8613090a23d452d9743294e30441f680751e22112c16480391b7e1dea03ac07513ca313203aca4d075201d27c1c35909a21f2c98081ce86b3180c26884d50a1618c41d2838b1f060dbc1ac906303ca3aba7c1c60d06d632a47c143598a160e9431884d106de183c816962b01fe04541ac507981ce24c4ac88d88a0bf03846c44f459e8a490a28dc51b1c1940869c981fd29d13cfe9468f3f02f6417a7bec3951b113bbe077939308cd19ce7be8673204205ec7775077a9d210042444efd930a0dba52fc3f107de297a77cc69b292a528a742cb33037a3a12768cefd1df23b448ae5075828e0eba839c14720df56441d7506d80f201f4b48506381fe1592830c0ed1bd9416ea78894ea0af596c49580bf0f653c76707901d1e3a38b282ac0e730cd3c764f283751849350e01094731e39157e2af8d42a09b41340ba9166a07340e49404425b0a61092829c2891f21411e0f6980294d321cc5345045806600dc82a5041863a476a7fad227208a05ec7904c559fea457a066d825328a3152065c0cd01963bea81dd12d1e7e05bc82f50398c7a4a4275bd8af130927c602b89f09b7b3adc6de4d9f82ee43721fccd9f07f140ce233865ca06338cc8ff91cf051e3eea816c4d1039d109632e989308ce0ff421250198bca50a27fdcffb02d241ca807c147129d2e8e2c49958877b086c1de4a79974629e485b4d978e7e365a749c17902ee3a4a804cf1302f2453a7ecc0eb2f513c761dc80929dbb054484c4ed78bda3c52757c26f04fa17ca5a3cf1d168e05cc0b88eae968f3b5c0bd900893e3090c4f8827e88670fbc1f1926a81eb10cc07a45af806600d480c4433885e10cc7ec441581ca4bea1f6cb470b5e49fc1f6925484d309a42c484149d6f3b7475b816b201d3b760ba81691db940a6814917f07d645b2814c3ef07d245ba5a3c3ef205127c6a9e930f055d04f65a389f102793bf60a18efca04b01fc08f413da2ba04f40a09024a0530fa41f8925ca047565c98793428b5f0fac1f992588b5b16b42d74b939726421280fc3ef0b154076822910f02de3c8280dc14f28d53ace2738eb294334cec2e78a18a02b405465e845319fd40562269354a0234d0402d500da4ca126486748078956201a6d4c59d30d64d3c6d450078d2a530a722c2bf1c89113e273844e9fbf09ec7ef50018d12201a4c3c6a50d0a261a22dc3e308b51b8625486e093c717dc4f14fffae1e49127fec0b1315202ca788cf11229a05e48f94ff784560d3c3b748278b3a209a7f8c32d1a753f96342868d18913f7e9b983dc9fb7182c32d4fd5841e4fb262cd83118b13f4e31b97d89fa318dc15a4fcd839e58ac26d4fc98b2e4f5a7bdcf7b2491358e796924902f6413a66fccdf1ac5052e0a595ce93db09fc1b7444f994a4cfcab043c98d261b6a108c5f90d0a1674353932713da215c42a93b910061fc42bf857d0c7e5f3c36282110792113c0a2858a9f7f13a42248d949f731aec07d4fb58d3a60aa413d8492f36060a18ad7cf062a209a7d9d79b0c7d3eb633e86de9f531a6ca5e4fa78b3e552a7d0c6bb0c6e09662fd82589f3f0f3c1b24f958c660b4cb734f938d2a1b6a7c6c59d13d920063458801273a1584c6486f68eb7)) (q (ReplayFast.packedGroup 6 0x3612043c5570ab2005c63b86d9061600ec00183b50aaa57cc71a87af1641005e00b994e80ab26941128e36802f0ee40a88d490772005c02a96af0cf617bc2f086770db603e413f8691061a17bc33f884a80ab5624010833528e5005e1dc96d52cf2000c1da86cb12f20ee4b5780170076155418687c515862ba458a88a900aa2e7471381e1010d0c2e00183b50cf6155433b822d06162e021b2c06d00ce119a11ac0851c1203546c34017b29e156c19e8443007619ec2aa85570cee1b6c9f98597046a51fc23189c518da005c45a88a3113a225c3598cfd079e102c1b2455b8cee19ec2ad86de810f000c01b872b28021cdc7098deb010e361a372ce31041e39022adc6e512f2143419a96af0d82000c01b85570ab6051c02a8b9d2cb635cc3ab8e151c0a3f54703475780761b040018037038650043ab87e9280638ac1078e3c97f736dc71282171c452e769998da893c336fc7288e14934b01240218daa92f3000c1f483eb1ce9212e5ce836e8077212c01d89ed1b8a4d72425c03b0742179c2f0865b007627b46e2867b0aaa155c33b94f5073e64cc36e403b93da25e40a9884b1a86046c094803a8f631cac3d883ba807725e44f6884b1a860c345d685570ab2371463b969300aa000c01d847917f60f8418882f50d8219ec2aa89a501f2108c31d8b671326278471281791b192fee7088d9102f239b25b3c003006e1cb43ce83331c86654c1644a8381f21b724bcc1e510962a0c4bc85e728ba1bc46e288789507304c425c9ed1b8a00ec2019668807700ec6e285e728ba15a62b486f0807719ec33b803b0dba371433d85e71b92142a01dc5e7007651743788dc50ad321e4747403b93da00ec2b48d430bc2054c2038dc50cf6179ca8b847902362a0c630850b0e22212c32d834f02ce00644bf484b93da003436c8dc50bde2d9c5fd8d5f1ba606f44254dd38aae348c6008d0b3262352a6a1c4792cd91eee11799328ad315a44f685ed08f2046c3dd84dc8ad327b42f6965d08f2137201dc56913da131c4f684070cf6179c2f086772d62564401d865b3286564c057802126521e8a4f6c67b0cee1b7c1dc89ed066a4bf24f6d94f07725abc2f7867f0bc21b2c186869107220e741ad89ec8d970ee433d86770db6179c2f083351a8605443659961328602ba365c0eb2d621b2a6e4c3910e21371626084eb022936fe0a281431c1536de7128e428dcb000c1da86e49b53385409c8dd29ae7011c0228dd68ad315a4609c4d11ae52e761c8835a9507304c6c38e1702e637aa525c1030ac9116e10e8a828327034422d4075973a292c4f58075173a00e45258311032615542ab85bf00060ed41b383a11b0b1ebcca38844949701d42aa8557032616fc5ce803929ea000c1da8367073e292a6b6d3a90cb5146e2f385e107424e4ca7a851a91f7179c2f088fa9acf09dcbab4cef80da01acc7841699c3a373c0b481751c0662d46ce4c139ace37f40bc8d84975b2eb470581371ba52eb609a81411bb10c5e2688316973b01d40c98e1d304a06f46b5419380ea19ec0c990510a15075e2f385e10cae0e94cb2865a832701d42f085e70726195c32d81d7324102662688d6280eb01d41d083950a1620840c994f52ae6607431c8098948f015c735419380ea0e540c9865998ce3622102c6310199064e03a850b072a0e84a7a8b9d03fa4e4c410839f00720d741b486a109a25c8c30197bb040a2eb41838df1029e03fc0c9972d0cb2171c6e18a471e8a139c272837518f9291e40d920b1c662fbc0938a4698233cb48db825b23fd2eb6a6c848a96f7545c4a7445b8862116a516d23d0a42490a4a4c6851b5101d64a48075145a0e4ca8b852c96eb1924c6e4a2d807201d4183830d0d420e94516850a94ff291c18c904094d30c6486e4a55826e0504849494980ea00e41ae98cf060e1a8426886810a161c2ca8b89491ef507d6a8b8932816318c47ed407583ea01d452a957109a202c252ad78f1411196630595bd2cee19721fdd75307b60fec32c4a53a01247ea526c5eb0bca3aaa516c70b0d0124ee010812e8c87059c07f81ce83eb0d9c01c419394aa60e20c4cf59127502ce78b819303123e2201cc1f50c8600e4ac8835f2ad602c605980b100ee008409483ae93cb55ac05997a704ea0e92321c03903ea190c1af97149313400c0c68f5a8c8707d401c864306be33bc6db4643869e00e218bcd9d1c3a05ac701426d84da0c6418b8ec720d605ac840426d93120c6c784914702d643f20fac643028e07d41368ded01c23df2136c26d0c85255e13a895684db051c0fa852d03ea051c1d78039070e09b2321c0390c8607d41ca839f203a38b44f2824d06b60bc4a708dc51bbe05bc18c907c93cb07d41ca8c672ae636224eec60b2c9d26268438ec902d641c2498d91f221123ee72f8a2c91eb09b41d746f99cce1be47c7819921091be60c381851ecd190e0fa894e8ad337249b7451bb1e2195a0fac4d10ad25c8447a8569073e0e84a7a9393315e00e41a7835f0a162084b9485c703fa632c47d8489261a122cb91869d1822296c0fa8bad1fea29fc79f8e0d0a3629a437c86430b1523ee4b38b331fea3cfc361929491eb13442b49393315e00e428595e10cea569c24546f98b4a05ec82c8499200515a601c834f205a051c97e83a528ca24ca242c4850ede064c0d28b7b1be9) (q (ReplayFast.packedGroup 6 0x2d4c08a40098002023c078800903ca005c00185ed010a01546c3841f010e053202ac001011e03c400481e5010a000c02a851301d2053420f8d9c81d3005c0bc80751b3101560478001002e17b402a808780ea135a004c0091d21021600080868013023c004803b30a5002602f80f1011e002470d805f02d208bc00b800301e2384c20c9969011e17bc2f080e932ba09fc5478b6d0a2201d470c40098002000c00489a11cf6106428f8ae8801305a4117820d0aaa005c2ab84072dae16fc31d800103ca054c01d894732d2021400180e901f2147c71d8e551b2659fc023814102f2043c00440f98bde178413f8e7d010a000c01b89b515d22db40bc99531b2605041f493e901f103a600b85570aaa03a42df4169802e655a0a6cd69002e2bc2084c01702d26092047c08f00be14cc2f6800109ad023e047810901e2000c2f385e1029a386c70984190caa05a600b85570aaa127c6738a7119d90536042810901e2000c031850d0bce178432a8003076a398c00b85550aae3a4473f849f002e000c2aa8557083203e46738ced0fae29c43da95b71ce1042600b805f0bce15542f0855732d208d207cc41908bd03a600093c50bce605cac980e900765d22078c0011d15017e08a8001800201a4078806700be0422078c4ef000213ac07880f88213000400b8cef00a2013c02685571d0e37a471a8a271ce503e600b8cef00a2013c02685550aae2d4c6ee8a1d140a282c508859b1d1a5e5a078c0f9000200640789589062d03e600084e1002e15542ab88c9118222c445a80f90d0a5344353859b095252fa07cc01719de014402685550aae228c46088b1116a166c6f340f189d6005c0008cef00ea03c2000c00109d619ec2f3870f0ad1015600b96b48077005ccaa400182120e8408484eb002e01d4000803b073a11e4c9e801700060ed42aa968f0f5e2c9201dc4d1000200ec0848d670cf605a416d82d3077225340a693bd132900ee275801700ea0154000c109002e03e42aa996909d6000c1da8075074264f4b3c8b1500020dac49a8a9515d2389c0f183691585000608484eb002e0e84cb4807501f21554b3c839d13c22c542cb82bb09e6138400184d1163a17fca688857282e1d9cbbe803b152a077c0eb8265000239fa0ebc555162a17fc00b881b0bae08e411d926d155a2b5cab386f08077005cc9e80f90aae15542df82772a4600ea084c4eb0616078408484eb0aaa005c2ab85bf0a36005c2f385570aaa16fc2f0865b324201f41b493010bce005c2ab85550b7e178432d992100f2075c1b481472dd61e8a0f0c109044a053c27593a905b2042411284eb08f217842f38657002e558c599968f2d5e27ac0f042d9821208942758017029e179c2aa85e10aae35b42df422589d60424112801700ea179c2f082d90cb6376cc90807900fa075c26883e12eae100c2f385e10cb6005c16c81d7324201e4b75811b1321100e0a3836f023e0e1c01080bf0f450f862f785e106ce41b413f4225802e01d41f04109821213ac00b83b90bce17841128e5f0cae39e4c7880790849089600b80750449042608484eb002e01d428d801707c315542ab85bf05b1042608484eb0617005c03a82d9802e179c2f086572d41042600b83b9080e63c4117867f0f9213ac2ab85550b7e23ec2f68de503ae134408482d906de5d5c1c393bd1bc50b6627585ef0bc259a413f4169802e05a4b5042358cb616fa112c5550aae16fcb5040f1802e01562f385e11b7500ee0018e7f1b3a1b940004017802e0154027803b0bce17bc1d08789072a305c4414063883239fa02ac01713da015429f80ef00c637b40f2406380c627b402a8403002e055c07780830cf619dc1d086dd045e03c202ac67b0cee015403186dc80ab27b400b85e70bc21b64009865b00aa650c078801702ae072400b85351bdd03c623c822480c70e7c00b40558cf6179c2aa85e10aae19dc32d87bb0db9005e03180170cf619dc2138055080603e4078846d27ce1b7202ac0630cf619dc9f28557002e0154031830b126a054c01d8555080e4ce47458e7d112e25fa087c00307c20fa4734406380aa19ec33b810f0616376c00b81530db217840318403084e155c2ac8c77000619ec2f385550cee108c31d85bd05b2269473983e100aa5a1c11a8bfb002e1b042aa85590cee4f144de95a505ea2eb45b3430b80aa0792031c06300aa19ec33b810f8dba0794b6a93c480c701542138557002e179c2aa85e10cb664cc3bc822f03ca3a2c0438e7d021e018c70e410f8bde178413f994716d9021e4ad93c480ab005c23c867b0cee021c02a8a830bce043c185945c821f1bc433d8677010e1b7460d867b0cee021c36e801700aa14e408785bd0806179c2f7867f0bc20c4c34883a50616131c16c966904fe0dbc1a788791b650c2e043867b0cee1b7400b8055021e16f420185e70bc2134426382d929f61e8a087c67b0cee1b7400b85550aae64cc117822480ab021c33d86770dba005c203810f00aa0c2c00b867b0cee134426382df0ab5109e26080168617005c0438225021f179c2aa85e10aae64f4117865b3265015601d8087002e0c2c2ab855918ee01540018e1d1cfe38c46e78e031cba0864213810e8ab7387474781951b690c2e043822580761b0433d867f0cee2a146e78e5d328a29920f0c5ef0bc209fc00183b50aaa) (ReplayFast.packedGroup 6 0x18241b6876d091a17742058afe891b0dcc17387270f261c8c14a83270332207a1b6c36d16650f860fd8aef15e215fc3b88822862f089c1c583172c6a1a44573989915de2bc45748465124600342559236862f4b8433a838b044e08ecb1a8691062e2c3400684ef130a122c1b498af07c10c5eb1a82270dd6515cc4c831725c219d41c5848d09de3f7c57f846512520dd446f448dac6a1baca2b9899062e13cc348800d08a61e1c580847188ca12ac940431789e62c64583878715f1089e1b08adb06c22b441b58a8d2c6a2b743488adf0b3a089c56b836927fe2aec56c832d062d089e1b0963515ba0dac54685fd0d222b7c2ce861b08a618fc41687f10ec20da455d420f847a1acc0fd992683b3003c55c8aa5149a003c55c8aa509421a44c6f8ab6801f231455684a1155613e40078ab5095607641078ab715524df4553420f801a59020ecc8c5155a2aac0078ab50956072e09390d72b424e1c095918d225a061c7f3400f9556049c55283750d2a003c55881cb0d721adc55282e70f021b6c55483290b2e0c849e8883a8397072c95b8aab154a003c55881270d6e231455684f909520034559863115520f3c25293890fc22a2c9dc992b1ea5072e555800f1562049c35b88c5155a13e43ee81cb0952583c25241cb824e2a9417386b706ea1e2c190832901d31a543c0400f95561a5435c81270d6e231455684f9154a0b9c37584a10c6a19b40748595078a003c41b87dd094d003e2508aa506ea2aac4628aad09f218d435b812712aa2abc34a80e9221650f4559800d0bee07642cb857905ce21fc2388473001e0c841948780801f1e3c3c59417256e158c10781cb001e09040b0880a83b3165c34a86b9189e1e3ca0b8561076a12341dc878081d318d435c81270d6e07dc62787910fc64bd40ec80e904062e8c1e282270dc212924aac635154a3434bd195fd03ee4fba336c1270d6e231455684f9154a15343368aaf0b265e8c1e281f7094e604462748c5954625544628ab314e30034532c50926c612e42758e5a918b2aac4aa8509024e532c55898db0cea4d8c2758fdf270e2aa428188c492ab2a8c552888315720e3c07b8ab512aa2acc32f80f114c713aca294955954a2ae4555850506fa587c2508954949b03dc55a4a278d1a54ac95e46fb89e21a6c37d85e327fe130c1b083690d3613c445396c1260230f2112c22516261aa459d432b865622b2505c1451f39280e43193c88493092475c49ed93da409c7a681a1200927b64f68f57030e404a4f6c19503163d2a4f0d01905650a8e1519132938f48a48af8191217126f61ae83872b2a0e924b7c96f0ab926d696988e0934b1a2cc3948efa49645a40c890c483cb0dfc477408f9de6079404749a39dd62686372940d27b526565b5952f185d2646355955692fb188472245578aae2b42174c63105d260524bccdbd12f23a023ecc3890fb125e624b84951ff63d924b7d48b174d256e3598f9e83e714140f9432baa2e15d2156cb13160a0cac59842a7a77a0ab41534957a90a360a4a1c3010bdd24d694f85108c8f170c5d341258a9e08f409240018002191a47dc00116e923660008fd885d3000417448a980025faa43dc001149921e600097f8909b0004757484b8002406a0a5c0010295210e000946a8fd300044d147d780023cc23e4c0011ea91f160009838852f000414b47bb800223623dac0012fc91ebe00095ce8f5b000497f468f80021a3a3d1c00114c50a9e00082a684d7000413547798002648a3abc00127311cae00097408de30004c0346e580025db2155c00105551b7e00094d48d970004b6e468180023f5a33fc0012b35092e000824a8cf70004aea46778002574a335c0012b3d195e000884c8cab000443d45f3800217ca2f7c0010d0117b62fc8cc08bcf2a84a978ace8bc302ec11e874e8b7f0dfca82459b89a243da1e9c1fb1b010e9e1d383d28ad31874001455b8c3a188c6b745598bf21814577455781ee2bc22aac07701811096ac884248a7318cca02451b881a137a289c66b0cc2199cc1b422384460c4a288c3832c85018e3388062893f4e443af8afc884f4e1c499442582121eca211c2e30bb5107e08e815a883303dc63c4403824e4e1c84843158d0a61ac42a87f10dce186c2ce831512590f869c3893312ae518a1dcc00102a25264798431785c62432185cef72f5d0b6698f8aa285334b1400080e305310b4637e8d7e8537087ca3a42658ed224d44a7408f9de6023c7b08b8920e108d620584491f3d089635298f683e7141c68041e5832e3d820f0c1e103ca068c0cb81ab1ee907960f08c0321e6067c7cc41e183c2079471f90ea83cb062c0ca8f7e83c3300c8b341df8a0e141457b41d7a09a3caa0b4c0012a7105361ba8ae2828318743148afe822b19e47d6410fab2215d4084c12d2f9604ba059c371016503e60ae897c81e3197c42140e9a9365f62047c18b1e51021e14d8dd4810b07cc16840638d665e4202fc0d1128500ee1f2896e802f050478140098c0e280a001c37d138d000602f80010012055c00193a88003000401d94ec80030004654803b01e2000c00b85550aae3a443d68d6b09ce337a01dc00300be002401d8e6080ab29cc40d400381e2002400185e70bc2017c29f80550caa018c0844055802e155c2aa85bf001214fc2038e788013002400b808f0002)))) (q (q (ReplayFast.packedGroup 6 0x592c5ab8c5f16663104624837f079e1dd2378cc691596206c27381bd007225944b48c6b09fe0e1431593cb232a492cabb87f307320e6c29392290112051410e80dd2dfa0482246c36118d22b2c1d8881b00721bbc9d78c6b09fe4f2c3f993bf09422ccc2298c3687632b2c377848d071220846208c4918be0f3c4118847177a559c37884eb07624e1c09390c8908f310405d82811892140c284987b0fb11236635848d18822ccc28393cb109e4d841b095df18d120de7e6854a891b31ac3778c410a0e12342508bbc891b31ac3158acb070a0d846348837108e05b41af8c4916ae64b42b3823910c2317c246939d0576534462c484781760e14a6f88670ea206d40938c48906f02ec635862b070a3124c96812710ce1d440d948278f4e2194ac14823904662649cf8c6890474e3c40d47bda2360e54879434582be0d123acca2d22d11d568b489cb223d09261e082488e6f03846f64611a21242c40cc8fbc86cb0d9430840558d22089c58f836100a91b8634883e88b0721e43e2432b911e0caa22fc5752a2e27b222cce8316c10fa61b5929900ea0fa4b1a8b1887d313cc40d8075152a089c58f984710c24adc1b48361158660fc56b42f3b22e4c92116c07528ad086e34e802d078227720e1d473045a009c69541358cea121a049c1c3026a3f040268092838704d41cf8fc082770e840444135809e0134370412187de051439640c180424092055c5832b5502a618385ee811302240548c67215d02a60448121104502260449154811733a45504089836e030485782f316be064490780892b223c640bc8826811306dc06082f316be20dc857974d24120fa404b813b008a356409a8e4f1c96221c9068a6d2802211c0e1821b1e321d543ac841d0e6e1ef405580a908b2117c2fe808b01125f3430f978c910f030485781b705e60644268920e90ff00acb7c421b843608548d58a49239d211e06081b72b222d7a41bc0312b223c621f4c3e307d2481ca579202906b360c0b3482789a24832060c12f0206441c0c38fbb0042030403b812c827703240604135826a04ec85795172079208e1cf8395173d207e4438f708fc70b8cac747e18c4216747d998488f5f071c0e280828f23194c2a54771809a0eba3b6c6b907264142379cb3d16222c0c2b38b2e8dc33ebc18d8f728d6b17a4267945c8d4f1af42ca466d824e26422eec4c3097e25fa20dc6b9001a63421ecc98d0f5d029e1f1841b07b2029a24ec8a700ea137a248c49d0922435a249d27109264332125c24b025d15861bf8a0e888b10f43e998ea87c30034a8d42cd8c66183c108cf53059a3baa042c3e1010a335c348836119aa31c41ba844527fe56bc1b48b6b199e334c41a8c2e810b150c63880850422158466a86852ee902162ee8cd3010a33642a18c71047608f43368b6a8bbb150c0428cd914e20f82108c2110c0e0d9c5b5456187c2021466c82112a3600341d18cd28423150c638808519b230bc2b08cd304223354973874317a908462b08cd3197a187c2fc854318e230bc0428cd907c214344d689a90422607c66894a117a915862a18c71185e1a342b0982116d51586617856119aa17740428cd90a8631c435e8cd1065a19bc336cbd50716268a2eec08519b2636c1f04561810a33641d183e08a87021466c83e10a861c7c66945438ac2021466c85f90712208465e8cd10c3e177466a866d065a150a336c59d0d4e557ca48961717aa17de0fb82bb121517760428cd9071200349738cbd17aa02ec0428cd9104233441f0895f06fe07ec7d2857fa77a55cc2b1c4eb0a951586346854386ba30ba18bc6850d4a5862042cae7010a31c417386b12ce232f2042c31719a60d7c5b5808505760b4c5ea8239197a12361c1931329bd02160428bd50c560c5c669848d0c16333c345835f16d6181c1c1975e810b0c5c669848d0c16177c1af8b6b07060d741c38ec1010a55c4608448d86be2dac18b8cd3091a2f54250cec1275650343ab448d862e334c65e86290a0e181c11c956d107a33440fb943d24da335218bc51110c24e7418b970d185d0c5e246851110c24adc18b447189d6150a1f0cae7199a11c47598cd707c230bc2508b6b132a213c94f92d3069231c42b0947d19b115862388cd715ce333475983890ac2335401c964b0e2e334c6688949197915865738ccd08e23acc66b92e703022f54669901512f90d26172823b069112861af8c71185e2b9c666847119ae649472943e195ce33342388cd707c2336495d848d86ba31c21f0cae7199a11c47598cd707c20d7463886f329c50f862388cd70d0a1a2c66a8ccf07c2546a238c69119aa33342388cd906d230bc1b0836b18e239dc5b5447188e258d4669447195ce1a4466a836b16d601d4a2b94cb17aa209c66843e1935e15bc0068cd2862f538c573423586f20e145714227844e1af497083610d36261497a97bb0c0619fc1b489511391089e1138afd0d22089c5969635165600345859899162e11342384227ac6a1a4435a8317044e0764a2b84f306d62a6c54e8a930b3a2a3c11a8a9086e74ee442388150f262034344832d1322611441b4227862e089c348837306d62a721b9c37303f608f431382e707c2616c2bf859d052b2054ac7872703320a521f0d63506db0dac54d43178d6a153c11386eb2c6a1a4411d831703b2189c0fd837307c2) (q (ReplayFast.packedGroup 6 0x3e42149c77100360064978426d80d2019c025804d052607241d78041052609b403a94510d72006c00c816706ae1952161d06b031a3de2149c50904db592c136804b0036006402681670ae909b6136938d2eba18c46bc801b003201ac036964b0726059c066853d09b109b603480670392012c026857500360064b258166840b18c42f941ed83da0d840f6835f009607b47608939009e01341028d79071217342b08a22840b2a2402581ed1d8224e41c2862b1212014402782050b2221ac2cb8a59144664b443294172a960d744b84205921224e4535956d13f507b60f6869104da0814484426d83da1a444ce804102be0b5c17b81ed0d2224e44ce82c31272006c00c8167071e0a4a0f6c2f70082006c00c81ed133a24e4136890905ae059c0af8293071e0b0e6bc863114d63d4c2cb98588527013c025804d08b109b60f6820585ee24e4102804100ce006412b92ef133a08f400d804b009a059c0af837911c21e9c98a89fb01760a4c74a8f7f04b60e547bb8f7506221c747a5420584ae0dba0f6c36b06d20bdc0f688d108ba237448188d71af20cb433788f883db0da4033801904ae4bbc308806b00d20cfc00d8167023e183417381ed040a4c6c0e442058082013c026826d08fd07b61b4804100ce006412b92ef0c2208ec00e806b03da006c0b38069023e1834028804d00da0dc41c9838f068635e416187a70b8a0814a4a86992fde110c270852f072a11d417e8979010918460358069067e010400d801902ce047c025804d122e265c4a2837f065a253c1ca861085ef010403480670036006403589690f120b4c31992ef02ce117417b899d0e921a441b48997023e0cfc4a2832d129e2d1c29e81c888bb243c484869111110bde020801b0032059c033878925de25a4034801d00d61174544869106d2057c08f897703da0cfc17b80a513a91176020805108ba228c3488b59148229ac35884ff3079228e034804100ce11740e4804b003600640b3804d00ea15d222ec04b05a6013c31982b30be2006c00c816708ba228c27684dc88bb0b4c025804f0c660acc11b836506e21a4422e89fa8c2b187430a48aba14e47ac24c91ec9147267407b8a80913b0144026928f196249da44bd2d10dfd124e248849291233e2c0cc90e49113237407b89028f13090c16786330f11220e373823930a121ae028804f10d521f6028804d1de921ae2d385908b9b24e40fd8a6a8b8f012c0268d888a2f249c0fd8a10895f138c4d2445d80a22d64535854f139e288c489886526610e6e31989e086cb013c025982c865f35e450840418082232419782270d222462197c04106c223220fcc4471a09010644e81f900820e1c0ec804b12c901060fc83710b8e233402088b90c3a2244004887d065e1c1443088e906ce2222197c5c7119a141c44e41f98b8e2334025804d03f206dc6c4815d2e36228a0fcc04b009a24ca020c051008222742e388cd0a0e01340fc8b59116a232c45141f98b8e233428380410096246476083651fd9010631d85c710d60144027804100960134197839b116a2d6448c88c11146145c28685370a6a024c09395a11d82433485390d3095e12c40ec81f90862034422e4517911a0cba1cdc8a3065e01a403381c9065e171c46680510096013429b889d079e016c04990cd0b2e069432e839b24690d9605d81d8865f012c02683af065e171c198c4d106c90cbe27985c7119a006c00c804b0a1a1dc40ae816709aa134444e88a30d5e0cbc45a83312a923b044414331879e171c466862910ca1f4c19888c1112e102c21c844328a50cc643293b90fa60f3c2e388cd0c526444458860b0eae225c0ec840b2a650cbe2e388cd0c5221ac028804f008216445ac859711821a146528517115e219c1c1812729120cc419784af0ea217340da477180961dc22e3c5c7117225a40ec88ab06e20e244488d79116a083c45148ab9af222d42e388b912d207640fd9451271a142445188c100d2013c03688ab099a12ac8f649698c6235e4025806b05a60e2ca3b45c792d223046bc88b50c36013c02585c711060e2c15782bb1f19171e4b488c11af222d42ce806b0c7601b42e3804f03f647c24b4c9691122003435c806900ce01ac03692e72a3207643a1967c92d3227435c804b05b2259605d809292ab181c12f81d892532dec2ae490ba4f60a1475a9517295e4032083c1071b72059a07ac0f524e5237e8b4911f0316492a462c5a72f791a7e35e8dcc8493092434f488f8d4226e42f748878476372c1a148799f6615f228dc51b07b9211e28484d8904762bc14247cd8c3e102c224843c888b141c31480bb08891dd639294d68ddf09ecad586da891b12341d88c690dde4c62246c3b109de31a21d8c48d0762309c3ba850928ae532c5de8c5f05ce31042ed8c488eeb31046358c49186e0ec4613837d2662218c9fc886510061f4c35785070c0a102c3ba8b330892330411892ab0faa165c1e28c5f01762ef4765975a8eeb18141d88c2706fa4cc443092b72fbe102c1d88c2706fa4cc443193f910ca18a4c278b5516ae2ef416b86e50c663baca068ecb31151bc6af589b5109d12362468c6b10360ec461392bb1595123640d83b1184e312427c86f1177a1f3424646f1a8ae00e4565448d8762309c11e874f017631021d8c48d177a2b2c1d8803910360d84378835f2996) (ReplayFast.packedGroup 6 0x11540de8ad488ab260c4c082810a4e14a425a84b308a6115499e8c9305a60222397d51729f604bc096848b091200a403f94e68d2f24dc2098ca71966182cc2a4435901e504a160d50110b21c9442a87f10d0a138c35484ab0d920ca416042d189ea4df2160c50d09f2149c29181b727be244207dc1d90e9210d407d8369179d03ee16082d1178e139c07d94c517890b061688bc709ce03ec3428435178a1fdc3fa87f1273a4b94a6895250b2e0b045e44435978a03ec1688bc709562ecc0ec84f9037a1a5c21a8bce8d2f0b440ec80fb0d8200e494c42d18e5e03ec34b82d1179d1cbe2848bc5024e13ac53288472b4a1d24870469786d203ec34b84f30a122f44275872f179e56bc37d869b27fe2f2c2438bc9076a2142397cbb30d2e13cc2848bd1178603ec6528861273a1cbc5e046978d2e1d265e2850317851a5e5e09299179e1a5c27592928e5f64740ec471d89fe611a168cbd10d4a1a145e081d9117a213c94f982717850b060f58b3e81f72f341688bc30d222f3c07d8bd109820e3c3568bcb0582537a356c36501e2158a160c861273a0b02168cbcd01f62f4416880fb071e03ec5e88bc709fe1a66285924a8d2f13a40ec42c1976a076207dc0fb17962f0c5e286b9024e1a5432a83d90ffe50f456d86ef2c4903ee34b86b9001a03ec1cc98d081f7003431d80fb0a122f1c5e286b9024e1a541ec8465003503ee5e286b90caa041434c8bc701f60b0234ccbc32eba2f2c5e084490a061434232812721a11a5ea288bcb001a2f1434b8bc70d722f0c226861f10421c4456d85df079e1acc9918695179e1b6c2fc859710f11a5e35c990c81eb059407a434585ca0d12339c6fb28f1197e7a984052f151846be0854a8c1b3f8cab9812b28da299a2eec8e90f1517369fc874c8b8f37fc26b45c595e6089c57a45b387de0fcc93345ad86b60e8480c458185ba0cba2b7c4c107a2071c26084eb1d6a10b42a0409faef2136426b85ef013e00622b0c2e7068515261dc8284820f0e4c32d40198032041a124c0190491150e00c888e8a5f00642ee452180321eba10dc0190435147600c85ac8a2f00642d944cb8032147222ec0190d590cde00c833685ab006416a445980321cba1fac01912950fb600c8a0681e3006407843658032197a0f4c01903d10d5e00c8c62867f00644a6433180325bea009c01900250cbe00c89f2862b006443b42fd8032279a149c0190add09b600c89cc83f300644e24199803226e207ac0191365024e00c96ce810700644d540738032132a036c019133501ae00c93ba80d300644c54067803225fa028c01912f5013e00c9306805b0064016404d8032020a025c0190ed5010602087fd07d901065c990868037435c849852121a5006603480670036072400c401d82ce0eba00dc01d0033006c00c804b009a0ebc9788932803f134446d401d803a14c429a804100d2006c00c8167003e01b4a74835d023d01061ca85c6803b024c027806900ce01b400e81c908da010402885151409014628184f913bd0106033806d009e007423680690082072404982fd037a281402889de803b01ac00e80f480a30144025804d024e207a035c01d00da013c033846900a2013400d8019009626bc4ec8a17103e11247f080bb0332069449391270b020e1c0b3401d80da013c03384690126010403580731af2626400e808513b2285c1978a23089213a46ca8a1d2a521ae42a483992655007603998990a0627ec0fc8041134e13a46bc89e9003e007400c801b009e27bc18a963313e907e600c801b02ce4d8a07ac89d01270a4c0348067039214ec00d801909b2059c04983891a31024e14980690082019c0e4853f0a7603d400c80af0036059c1b08093075211f41fa81ed93fa4a4a07ac04d00962e9c034806700a2012c0e4853f063e269a049c04b00a201045448a0109d203d2039c3f51402140c514405f834a41ea027c04f067e017c034801b003e01b427084c1050a0cc475a404f867e012c04981f9009a013c29b853d2526069c86e404f867e09b40fc80510096013c29a853b063e4a4c500850513b1013e0fc833f04da233c027853100e5013e02f805116b2013c8f7887d0a2d017e02f839503f101ce028804b063e28044ec83f51139017e1b2833f03f20d5c29b85310a6a01cc1c2833f0a1a07b40208051009601340498dc3248648f4862923509d2017a1b2c1f900e60d940db804b009a249c6c4815d2e350d5e03981f906ca014402583f517522484493889d2dc60c7a039c36504da012c026893f145201cc50080bb0a06049c7b8407384da07e41b2893f067e013c025853106ae0e840394357808209b40f684e913a90cfe44681f885fb014402691792122462c436940883f307e4149c04b009a2e9a0fcc77109a20a4c3b884d109e60bf402081ed09d2006c3b8801902ce07e4034806700a202bc2a189a70d5e18a437f8861273a0d5c4e0833f079e1b7c08f867286af01040f684e910d651644dd433f84da1afa17ec04103da13a400d877100320bf40b384d100d2019c028801f00da2d6405789c10a86269c1e784c10d2a19cc2438331823e1a5c1e142fd84da142a149c04b009a236a0fcc77104da0a4c198826d05262914020806700da06f44ea80510096280423381f8852709b4025804103da2754274804d052613ac6fa42f78322))) (q (ReplayFast.packedGroup 6 0x5540928b0f103613d4943432582aa049431d800d0649018e2ed81270a060f3c0314325a8ae076405d83d12ae6071c7f18fed0a7a10b42818135270215ca0f1c4ef0d220554205861f024a089c1b0836b06d252541928411151a2aec0f18ad88823102c30f85fb0822187c283837d2bb6174c417882688231bac5508acf165208ec2a687331f4d0c9656f8a9d091a2cec59286eb047619a43d3983e84033b140ec415582aa2c0c35486c1040238840aa8361160508060aa8227160505560aa8b01024a080457c950109c62164392832509e62d3457b432582aa2c04092820115f2138c6ca8afd064a532c582432582aa2c041008af92a02213c94f871c84030804279815516021a142848b050bf61aac19281d90c4258ba192c201064a142458243258502055458086ab040213ac279850d024a17ec37e984701ee1854710886510c62184c82838710061fc49ce8af713a62afc2f69001257a12c40ae85a10efa5c6a100c155064a2c14710841108d207641c3820088d324d44144201960a18740aa8b01024a17ec2f686450b3a0aec57e820126f601449b1441182aa2c0418bc381062d0c960aa8b01024a17eca2b94cb03b21f8457e4155864a1044582815509822bdc1e88c67274510460aa863b001a0c9427585410a8a03bc234840529710c9657b8155024a18ec2328af909f24a1a0aac3250a122be4271863b08ca2bdc00686b9024a1a5448584d10f020f64533815518b61cea192caf709e6049458298c110ca218c40193f90bda1a5428584eb0982121c14294af2a2e165c35786db0dc61aec1948afd0706049c866857b0649049649184490b4a2c142848471089219cc0928ad306ba0d7c55f92bd1521049622485a5160a515c0ec94cb1bc22bf43398743157e04941f08b00824b07ec37385fb0b3a24b4208812488e3110c49184490b4a2c1442b93b9001a14242388af729962bf4359945718ce0764093880921c2125486b45a5889219cc2d28af68d531a44580467388922c0c49184ed08861bec33983691d6e152a2d2c4490d5216949518b008d53213c94f8c908b4b1abc491861d0b4a141437f45a58886219c3a88695098213ac75a848b0ac652bca8b81b7038e049c5ee90dd02ba10744538ed70b491746572933715d9015602a8b1c8a573b3c752818d1df50dcec6984c109d60cf43658284859b18c4373843f0a56183c7a9865f2f161b2435486850ba20b9c1ba82cd162a17fc1b984e130ee615411e81d886e710fc09383752d825cdcbb588fd03b208f410793ef162e07dc35342cd8d8a1aa42cb83670b4e2b0c58b82cd06e61ddc0ec46c58a9a153cc478b148ba31a1435486311ea6165c25586c510824adc9ce93250ba24e0a364c43f0a561bd4364881a8deb1a341b3848c8d931b24a238af08d9318c4bc5884f25a65104007838b134114ae2958a9d1036181c364884f25a64e22364c6f509c62bc2295c6850a564a8cb138a8e8a57213c969852b27122a52295c8590e4a213c96988550fe21a1435484ab25ca1b242cb83290a5651040ec452b85a6515c9ef865d09e614aa21fcad509362c4c3b98b11087e2c342b98775161e1a143fa982115251fd65838b0f0c623d4c2cb836715821d84420939d2a0202123bacad509362c4c97381d9047a1dcc588843f161a0a4c58485ff0d1651441b88573160e0b9c3fb98768ae710fc58687731622126c5898ad507462c3cc4881d90ae6021221fc43f160e126c5388b12887f1dcc588877509362c4c21f800f07162bdc31c8b0f0fee25243fa97f316151fde27180848feb2c3c342894930d62c2c42b86bd04b2021221fc43f15ed1dd63b98b110bf2126c589800d15aa1dd40ec951b303e2b023bad2e71625126e3ba8ad51622126c1b388b31581126e5498ad516221ebc5868ee712aa3e5424d8b088f5f187456a87af06ce619454947af95821ebc5878ad50d2222cc58847af8f5e31723f9c0d9160d1ebe1b08b1106ba2b041af8a93257a1e2649a884e83c71a242cf81e313c510fe21f8b110ee7089c3c4443f95aa18b43d78b13001a17e405d837914e22c1c22684fd0e862b04350951b161e2b5411e862d05021f845858635123e1a7c2cb83c50c7e1dcc21f47af86f200243a18a9306ce2b0206cc0d90dfa1eba3e1c37d0011036658880d901091ebe1b0878996261dd662e8691161d036627f889f114224d4271898708a617ec30e87f31052148c29486450c7e0fcc0a180d9043e556a3b8c82910664a7c9e687748ed72c3422684fd250d0b3e167824330511d36348848c8d2f092c28dd4fb2a2e56a225ac2f10bdd11ae2a3881d1daa22b2160d2e705811156223941308d6148a160c51b096a0b0422a838b28ae2084279850915b632846458ea70956102c34b451ba8ae089c1b49899007112d6644851b096a206c1608cb715be1f0c967836b16c9146e25a881b08aa1f3ca098adb299601d456f44b58582626465b42c18582115464486b7096a206c27184f50716208456d8da72826049c3e887cf0e024e742538665287d12d664486392c12142435e81270a06369c8709277270e146a160c4b5312211541608c82896b11541689891045a2b5a168c68509560b4222ac455192e12d456a874980ea4a6225ac4553132325a22ad891192a1a149709457191e1a8c27984e32a02215442c87f10e4a) (q (ReplayFast.packedGroup 6 0xc34240816f152e1f5c88881c3223a0faca0190f900ca1faa098c13100aa08044b9951722d206140b58ec88483170464e416f8cfa0c1c42141318402024c63393930d8201546c480e11bda0724c338e6102625cdc714820f008a05bc7588f1b1e4e00cc1f783a11e26087406e823e82df0114018816f01ae412481f83a107de40dc10e823f824e12ea107cff902de3b22100d0790849024e02a807500aa023c100820f03c253d49c9814901263a7c88f81a11ea205bc74e420f811e0154ac88db112e508060e095911c59023ea8b808f1bda03840e0cf4f037f06fc0d0819d1ed106fe7bf81a720e105561c1837f1809026e4a78054811b037c4a7405986ee21ba02ac0551632002457440579fda51b4063809b09bd015602a8059163e023456b837502aa076411e8b070d6e049c166805727dd05560468ad700b22c7c02a92e7059904961ba820e811b0d7402c8b1f2bc22c1c35e8b17158602340ec842315f1023602c8b1f0302206c561832d05c60d7caf08b07024e015454a86070d7a1a8c33a83892ace093476082d3274a1284ba681f70c1619741918b150b2e08a4b4588010f1501661c1805915ae0234561812531762be2092c05510c24e7495e835f1529023602c835d15ad01661be8055160e1414357870310c24adc9ce88e911322b0c1b38a9480af07dc0fd943d162d012635d85ab289500260f1828300122cf40248155081604942fd8b390f7e1a9430f8445304e141c1c181d910ca1854aed87d5070e200c15d8b27016a18fc34e82af00ae408ca794009837e0a0c02481550c3e17ec0e0805900120ec434682252c5d00261ae81bf038201240048059050605540928adf153a22fc45d86e70816187c2fd8225161e1bfc30a886510c61f4c4018439087a17b41e680cf0b2e087c0f58b250a9a1a2c3348c2d1072090411f82c508e61c6a004c049038206fc0aa861f011a1a8400485ef0d46141c30f86ff10ca21849ce835d15be613c3319326811b07040df804902aa0ec495e884f253e4d5c5874009941a002404641c1837e055430f85fb00b249b20dfc283009205540928b3b0d0a07042cb859f16521a7495188550f0606fc0f595c7159e077422841bf9676167c59481bf2546213c96988550fe21e0c42b93530bf6187c322869d0d0a102c5508201159e0cb41719001144e0be4254810b04b6310c245420186ba4e2457141c18506012459d81550bf65f0c0dfc82b273a4a8a02ec5070a062c4a024c05d09d60a0c024805d098205541428eb52a2e52bc589814316620f3c09390cc828713040a1404980ba130434a81e302aa04942fd805900922c449ab92ab10ca2cbc40186bb1281050e35d952106e5016628381548093055402e84c10a1a1b04205861f024a17ec31d81bf0d461aec9d6861500b221943e98803087210f42f68049019e0f9c10f84eb050a0704a8b93ed0076050c2b790d30a6e424a0e0c12502aa01740df86a30816187c9d688650fa610f4260863b09d60a14a8b856f2502435c29b818d231906fe0df87af0dbe0dca0dfc4c10d2a4d5c4328803298617b202ec28303c60554205861f024a06fc02e84a903820804583850126ae4aac2228865162e3e840ec420189f6138c44b866126f90706373840b0c3e17ec58f8071162613d422a825926fa148c1318b31078a198c3fc85970d7652d440c87d31006080202ec1bf0506078c0aa812500ba2c7c27e807104b2070458942598816187c2fd84392bfe1f3a0e0cb1f078a0f3c59881c110ae2e5c2c98b2883831aec34a861f0bf6200ca61863e80bb06fc0aa840b0c3e04943f9850126ae4aac43287d3100610e42f683c50b2e017458b84450d7652d40ec405d8bf61404357861526ae219440185ed043e102c30f87d3087a033c21c83c700924d4c02e8861273a138c44b8b97120212b43d841bf824a05540f18283037e2cf402a84fb1622630c9558865165e1aec12c85e90a16135a0dfc4e1167a015427d88c3118e1b04205861f0bf61dc422296030c8a07642cb821f0d624e141c1889710ca55dc1f987d3038206fc21c955b078a4aac7e98b2e8507003c0068155024a18ec19283a708ca1a5435c86db29964a1c2cb840b050613d43b543a78f0a52e427583ec864b1424279800f001a1a5435c81550816187c09285fb0c76119436d85972f8620a49e6843d016a1ae434a86db31a20ee41ec828509a21cea141cb07162e140c4ad400f874e078c59c832502aa04942fd8283001e2c3c1dd87cf273a1424af6881a877718e4279840b0c3e10e421e83c5079e2cb435e82590b2a1e3c3fc885703ee1adc284881b09c6511c09387c70a510a0e58786e709e6102c30f85fb07762cb43c383cf08721f449e6933b10524cdc141864487771b9c279840b0c3e17ec35e863504b2215c284881b09c6511c2a8878d0d06198c3e783b125ea4a9411e808c874f0c9431d83a70a1211921d3c32503c60554092842d001e0e9c279840b29422cbc2098b10874f13cc0aa840b0c3e04942fd868508d20b44271950126fa252442b84b326a61f4c40184210872553c1d387b9077511a609281550a1218e4279840b160e104c58b86bd04b2215c951442d82aa0494140841181761832192c63b064a11940aa840b024a003420894cb085a1dac583442d8a06104c93e84ab162d104631d832508ca) (ReplayFast.packedGroup 6 0xd0e5678ac10ace2afa086c59704720d0c31583a70b5616c43488b21165e0434563835d15b50e9e31587772676218c0ef92da868708e42d585b103021a445988ae3167a2ca4313810d06ba2b3a0c0d451072a0602174c20b165d0a5605d932c84170b9c11e862703f61ddc14a985883031ae497383bb04160214174818117b2049c1e7869507b21bbc86641818302082c04283bb0d724e9c279945106e20a4c348823d2882049409387a519e2339425185ff2ee90ba6973820b010a0eec0c08bd3024a330a105c3bb03024b9c35c93a70a120d0c1058cf917ca0494684420b86860eec0c092e70d724e9c28484f328a218c400a869107620e9c3078e6f30f20d9c17484432d96165c365812d077a08f49c187a70f524ee4392820b09ca06f41c88525095263421decbe317da076409384e302be366c0de84d120d10ec61a183bb03020a4c9738691077a0ec45f684af17cd0ef668984af1a2d0ec60c0834305261a440928d03095e33ea1d3cb4116f204945bf4343874e18042a6840b0776060497386b9274e1424279945106e200541d883bd0b2e19541708343047a08ec5f78bff168a256c2218e6e86871bac1a187a72f8a20643168bfe877b1ae4a28869507221b721ddd2e70d724e9c2848631002a16acbec943d0cba0fdc1ea8467005622921d8c181074e18042a683bd088e102c97386b9274e13cc31880150d220ec45fc8c0f12b61894a098597272a61e439a8b48876306041d386010a9a0ef434584e30dee213c969818125ce538c0ec43a783024b9c35c93a70a1251441b886310526005434883a707621814422860f30f250ac2cb83bb09c610ac1de8bf12c1a301a1dec40b0dd608f42a8862d27650eee68f8bfd024a35021d8c1810dd64b9c35c93a70a1251441b88293047618241d88d1f17fa614409382330b9635021d8c1810d224b9c14986b9274e14241d3945106e22574271842b03b2102c2a8862d0eba1f3a1d3cd4718126254a204181874e060497380fb0d724e9c284945106e200546398c6f010a0ec42d5829d15b6204c40a81fb079e4e5439393e08763021409380fb18de02ec32e93bd2d9604b47b943a783024b9c07d86b9274e1424a2883710caa0b841b9943d15b60e9c1c8944e874f165c14e958f1026049c9ca8c8f0aa2320214ec5970b5634d200ac76d05ba0b6c1ce8015053901a633c8f6a802b01fc00a83a105ba0b6c1ce80692d861b8c0ad85b1078600a40974015802a0b7416d839d05a6545c03486e30c9e160432481190cae0e9c2698582874f0e841d7429d80d20a721b9c6790ffd035e31a869e814f035c053416f8cf205ba07ac68908a1014602880f4864b0f942d94047808e3cda191c5e31c910c1e34a89b6802b0b7416d801500d31314263804c802b0e8416e82db073a01a416986e307261924329864f10220c1c479877900aa00543b7430787420e7437186531022193c32482dd05b601a41c982d30ef201540aa80151fed01a603484eb0f221b8a17cd66f16750a762c086e284d7267c9254263a49229a4913410194fe0402110c37506fe03ea041ca790441004e00980830a81096e90c92430d86493212cc1a11f9d08fe26485b70dc508ce35b93ee83a756440e94221a3c229e4860831b2429074e18481d309b50806203894683a703846f69317114d05ae29e93a881575cfcb3b40938ad628e2032c23300d500560329169000a545c00a8093031a02ac07f816502d60d740e1c555023d05ae07f8e9d06ba0d7cc5340ab81fe418c0b380971d39024e764906306be5e3a00ac0652a2e0014360805501260054055847922d200c40dd81b903223c2c92096d5242e070c0b5821d042647f48f1829d2e89070e1f7974d247505ae022823e81570054002951700ca024c02a80ab02f2064492240ab80ca45a200ac0052a2e0194049804500aa13542689169014600c40dd81b902f237d4ba698cf24725e4c055962b08fa19dc188922d002a29741de91b481575b5490a923f07de48fc0dc81bb0d823ad49f6821d0426088410c8a5323c2297413591b48127015484381792182134407f90c3032a3da404b816728c601dc6fd4065aa2e1b0400298af13d637b483082f5066a032407780e1012600c403295290156344486140ab826204dc0b5821d015648ec0d38fc482d73ec40d391fc8263485c0d38fbc81570114199879b0f3a5c1409080ab08fa48bc0d38fc281573f1c0d3924081273b247898f1b1e4a011409b821d06661e6c3cf97050fde3c8c25e847d1e4d01960028065011f1ae42854065b15e1a840a7816f0ca90016049800500ca023c055850b0d2a546c35c884a8157142c35c87ba80cb04c40329071000a4e4ca7a80930d82402c0b5959120aa0cc40e091090b6a02ac88987c10fda1e7418d88b721fa43e4b7495968157039c9c994f50662415437180ab0fd105ae098806520e2402c002939301261b0476c839f07424424880821d01aa05ac0708e61222e1b8c0e1911303a60c6c87e41d3ad0216244fc41c3826600cc02283e5280d05ae6c4806598ce0016098809300aa0014a8b81d2800b015487581b903761b043d990712b223b644b9803102f244640328931000a05ac1ef973708f2063c1f78a96800b087410c8213193e43e400290fc82d7011409384bb08f22a5a032d071008a1b04241815108f2))))) (q (q (q (ReplayFast.packedGroup 6 0xd0e37185d50cba1dec599433f90fe5b4a15ac24f0f460aac15a4337970a332a185c17302e23afa0dfc1bf035206ac0d18f5c855b1344142429d84064c443b14117a56228945994067af5e29447a481910615019600a8065022e019414e82db055a054c033833f080e3db426b42ad855a0a741d081ce855b0b5cbd341178a5e01d2032c2db074200540328075053a152c0fc82d70ca25d5c3258337055a045c1ae87c509b50cde1d0822b073a056e0ad8103066d0ab61d0801500ca01d414e854b05b607e432582d70ca256bc08c82ad066f1eb41a987c4855b11641c98a3706dd019614e82d305ba0e8415685451d5202540328d11103a051c4b74065853a135c16e86a1090e122c08e806700ca0ff47b642ad87264e3214ec2ad05a6005414e974506630e4c1d088f0855b0e8400a829d055a0e4c0f042ad85a64b1214ec4eb00e9020e00a83a4808301045d2851f010505462ab8af4813f0a7404f8da512ea195424786a10071027e156829d27261224a7a8331074236944ba84d709b2027c32a86a10d3a17240a8835f1ab6180c69542ad8912055c14e93a90742171a14ec4890a6a369404f84b909b25bcc9bd85e90be229841d08395056a05446b1835f03c9054615684891b4a14d40a8829d0d42027a0a8c4890a7e14d46d281512ad60ea4042809f2ef2298425c96e5063e1414665429d891214d414e929306de55ac184834f2e46358c0d490dc855b12244ba8da50caa07f214ec69b091d054683289fd02e25c548994131826242c209ac3650ac6118c230804a809f0d9414e84c109c2152c2318461026a1a5430591dd2d8a013cad44135866e1a5424581510d96132c4728134853b1304270883f31a6516cad481350b7616f42d8951725820a740fc864d029e107c15686e50eae0dba156d8d309821384a2d829d0b7616c409a92c100021e14078834d071d0a761b28a62842b0d3c1d741cd9d3a3b240c68eec81bb037406a8f3c82470d7405b40b98e5e631205bc0b7159a1d3405b8acd06c20ab47328ace816f2b0414e8abf055a2b3c05b805526ae21944309353273a2af4168860509c62e5cc26848d1c9a2b1205bcabf053a0ab456785010c522af430280b724da123205bc2ad159e2afc9ab886527721f4c20584eb0a0218a437488850d2a130451e848709162b1c7ef83b5028e016c95583cf2f8a4cdc24983ab016e165c53e8441219a08540e680b902450ab614e82ad15790ba609390d72c7a4f7c0e542ad9582089c0c08acd091a0ab402a82d1157d0ab61138acd0c0a1b9cc6d85090d7a4e34a2b964b158e0dc40ec8abb0a9e07ec11e8799157d0a76564800915790a5657980091669097e35c83c8848f07140e383a10a2e197211ac5952ed6163a107c361041e06f4348820a82db06dc1cb816d048d083e10784e50d220d84105c3e90df60da4a4a89851f525b04105420f930a464c1b498af292a1a6c34883612f764a6461e807484170f0c34d807f07fe4c04245402f85020cd41ae8015005e1974371801503020e3c1d280f126b900be1b3835d066a00540c086910502165c2d885ab071e0e941b2802f046a079410782950e46216c1058d611aee0ab46a8423586ba0a0400a833503020e3c1d28365041e0d741b385970b6216ac1408015066a06041c783a506ca1a441bd825f053a0dec1058d4e805f0604348802f046a0d0c174825f9c72097a1a1cae30b1a2cc214ec5ab0d6218ac2cb83430eee0a74699944109ee1eaa1a1c62b101a4cec95b88632882640c38242ad89ce534214ac8e1041d0a268f191fd05123f2a107c20f03020a041c781e5052a06042854295a496060465184fd1919083e107802f052a0ab41a194df19050d0e432886127724e7414e86e3066a3084c8e8c72855b18ac140818103ca00540de84ff09ce5514abb886508864ee414e865c852b18ac107818105020e3c0f2802f002a1a4465081bd0762219443193b927f20a7432e86e306520cd419e8c2927520b8c8a788e7277a414a107c18105020e3c0f2802f002a1a4472b94fb041e0a546508c9709fe42ea14ac691030200bc14081e5071e005472b820f29f612a414a84e909ce31ca14ac295000a323c2828127218213448614295837a13fca6d9544841f53ec6518cbb193206f427384f9024e4304861908709a211e4a7a8331041e41c2086c35f154101ce1af8a8e805f00bc0c0808515ea2b4428286af070a18ac1ae8707157a218c09382e327f20c9c49e81f7287a2bb2017c28103020054086865d005e0d9423080f108c60e3c9de804b00e61b8c6c194fb0ae900be00a810d0cba110c1408ee30d22015401782ad09fe18ac1a18b2f076250f443281f7262a1f4c14a8b0286871814aa28861273a57b2156c18116621aeca1e83730ca900be00a810d0cba0a042bc82ad283600bc1fe92ed08ce5b2c9de80ef025a0f4a156c62700aa0054086865d08860a04771869103f60ab427f83b110ca4c543e98295160625ac57d42ad8af206041a1933b05590d0e0c080550fa21544582410d8502060477186910b2e16c42d5810d068601541d386270eee204c99d939510c6154458283b189fe4b6a1d3cb31165e2c8427f86b10c0a138c5ca43438b560a041d3834306be2a621d3c365030200541c783a50db21ab21a1c59705020604771835d06861f8c093835f1525) (q (ReplayFast.packedGroup 6 0x934a67458d9d9a06947514589a62e518c45341078c62041a1cbd517072d0f1e173847086071954181848a83c7078c1e3437b83c60dea14ac1e3052916060f186f28af7078c74b457983c663e22adc1e30ab515ce0f18ff08adf078c744456d83c633822b5c1e31db501c60f180708acf078cc4e455783c6351a2aac1e3181d15460f18bf88a9b078c59c454783c634ea294c1e31aa914960f18a3e8a47078c54f451f83c62c4228bc1e315c113f60f18b2e89eb078c58144f183c62bca277c1e3166913b60f18c6489a7078c62844cb83c63572264c1e31679131e0f18ca0898b078c69344bd83c6306225dc1e31a1d12ce0f18bec8963078c60e44af83c634ca256c1e31a7d128e0f18cba8943078c69b449383c6346a244c1e31829120e0f18d7c88e7078c5d8447183c632ca234c1e31add0dbe0f1836e88cf078c625445d83c6332222ac1e319e911460f18bde8893078c63e444783c62e42222c1e3173110f60f18baa87e7078c593402da76a28dc26e835b081a103c178802c87e30fc41f98ed280230394008845c8547237c1518197034643da0a8c1e300aa3a5c271815081a33f3c068923c80bb01740ef8b0488735d342a3433982ae0802115c789264905ce83481731d8505beac880c528da533c115807702de0d6a185d3bd2ae6152a180d74d2e42152a0bdc30b202e05ec772420b95ca002457f41e38416078a111c339098e047418086e304465b0a200c4f7080110b61b48c7286030c0408a4425960a2cc41e78b12884756747c843a7923a0e9c5b4844d16e510864498d10883f1ea409384f902be06f4afc4413926651b4296440186ee50ec95c93c287ff18d411a40138a8e15046ff8f6d02ae004a15ac7c9277a0ad4b7743f782a618421f6c4c106990fae3f887830ec2410c07a43e9812e20d21f3d5ab07b6118432e43d38a120f36275800d14ca12e49b1848b0a8a0d74c57407d825a04bc03e8029004e080c11a43c985062bc21e3d8f91af90ef6a8b8e2c87770384b908dd0875b0eb41d8cf0d23290eb60d4819721250eae13c978e86db0e5417e436bae4656941e84369858203ea1b0c5090693396c9b1433f91d21e2c4c842898bd60744ae0827e838303fc18940f9867e0a2202fc0f90382017c7c341d383a63e5a113c1590db229ba07ec0fd265102a635080a8841f1a844a141e38756078c107869106c2155a0f1c69b06c2078c9ff9635044e083c37e869106d6022a113c055041e13fc0f183ad06d202dc73b822715ba4d1cc2385971115089e0ee8055041e13fc1d68e7715ba611c431878301e9078e1b0822700aa58d410781e3075a050457f8b2315ba35d42a68865309e0db2113c361041e078c1d684ed06d6604c54d8aff16462b7411d854d1226126c43285011949083e9908361041e089c57183ad06d202dc1a4869107620dac55043b196520be4172832d12190d26b1a820f044e2cda107c34909de083a113c34909de083c113434986c20ec41dd822711d60da41d6836b264230cc42283490f4a4fe404283750cd90eee47183b186c20ec463f83693132089c60f83ad0d2200e443894cb28ae08841968adb122a03ea1d8c3b1044e1a44c4c874887630ec4ad786ed075617121d8c3ad0dda171467b83691872057c1d8836b16ed0ec61728fa7047660d21d6c3610d220eb41138b3b15be58d494c8985166613cc0ae83691d7a02da1d6c20b07571a443a4420b8d2214341b084f104150e9e229898e81ef03dc5cd42b58c660ad207bc81b01ee2d7219fcf6f1f560a1c7db42ff83f20a7e59b827380122bd2138c383029907c6157903103b102060598754806f00cc01a8081205e4114139856d006e00c475f89ff04e207c2139c037006600d4040902f208a4c2c81a833f03e20eb48338591143e416201bc03703e326c4019808100623afc8228a332b5a417422489da806f26c402a81f1006600d4040902f00623afc822803706d228ec13984e91b8109ce2b68271853e19720f8c0310066020475f8035205e09ccbd34081806200d41d38f05062200d401883a71e0a07c4040827105fd0d0e3708a3a85ff00d401883a71e0a00dc79781f112c611f437185d5103507c618681f125fa051c1cf906e83e300d40188f05061e00dc797848100aa0e7c97e84da810300c401b83a71e5e0bfc0f880810ada0eac0a7847d27520d0a1d5c3a7006207c40a38ecf0a563bec0c28ee51b06633a1d3c1f12b2227ac0a383af126603fc40b42ff83e200c401a8f05028e426c4f59591228206347d141f1806a00dc02a8311237212048e08369147613a44d8408180aa00c4985814701023c3c790831b1d9d020604089eb03e2206c01c82ff138d07c623e81f10dc50bfe1968952810300c401a80371e5e46e402a80810622051c01c959113d62e9a040c037006a46e41888037006a46e4040930b074e249408f86cb00525b6c35d880505fd0e9e01b8035237200c479781f184f25812040c1f1006e00d48dc8311010107c601a808907fa0ffc200865d146607c440d86e3074e470c31e91be874f0c3c04041f188020ff432e8a33145600dc34383a72b0202043db836910aa26c402a88bd147502060188033010201fc03d81f10046009c08f80af1d7d0e9e01b8035145646e48e183fd0b3e1974519437b953e138c54742d585aa5e221a6c1350dc5) (ReplayFast.packedGroup 6 0x238464a88590e4a4a7caa28d3d0a8e0e04599953f1a010e0607795e0865b03bc03a953a864b05743588cf2863f4e742a3994d01090c5ea3e8d3c856b151c273955901090ac61698a4705620ad49d5430995fe2cac586806303b10c0e27585090e290ba6a4298ad29050b3e52f83f1064a49fa122d193195649220b1c16309410776323855c81df0e2407741638912124c031846881eb109c04040ef801e3464284800e816313ac0e740418cb20202007c6b9001e015403a8389008203bca2b838911e219f40ee4041801e1ae433e8c67025a04bc9c380f500ee00841c680bf03c1003e1c486bd0d7219d4167800f271a02c49c384d706ba178c23280ef0a1e0914b1595b30b462e0cc55804081631f64007c2cf071200b438482cf071202c400786bd0d724e1c0b184d502ca0d7403a83530b0602dc2fa868d024e4c9486e90c510ae138c1bf93b903b24f040fb85d0859f0e2416784d1001e1ae433e838d00ea0764093837f03ba43146338080859f1f641ae8389270e03bc1229457059d09169c686b91b5a09d4122846d0a290b3e9c380ef07121af40fd8d8281df0e2435e94f5073e4ebc077425ba88e4af454741fba5d20402058c0b109e6003c35e86b90d460d7401c854d09fa13d405b84ab024e0f3c8009585094902c6b25800f0d7202c4277854d001a12ac27c928e81630e2400794570d7213e409381bd01620dfc24484bd001a12ac86a8c67231502c68618c6722cd003e058800f03f60d7c5c3420997ee02ec68041fb801e19f41c4835f16f262445a180bb06fe3f3c0eec58f28da0d6a007c00f3122003c05886b901ea515a007c0850c1202c435e800f098a34845f786e70472614467c400f8712095c35c835d13ca1c7c35e86b9001e02940ee8f2d06fe15445f98bf71f7e2f8a0eec60909422fd467f88831a61003e35c800f161903d603a805481630b3c35e86b906be02c407a8b8f17162e3434285f90b3a0d745a78417264903d616780b10d7a07ec273954310ae1d9c07a8d3105d208245f940f584b60b3c0fd84e72a86215c40182e901ea16744a4818317c503d617482cf04b607ec27380b12a8621643a388550f06215c9dc83890cfa19d45fa976f0eee34b42cb830303ba03d41ae8c46860715c42f2835b010a057494d42e983f6143435c822c84b70b3c0fd84e70d7202c4aa188570ece14345998209045a2fda104d883010907ee35c8b0f0d7a2c2c16780b10d0a0d74b1380b7161a2154196980c816319f41af850d0d7a1ae4b25835d007207ec1c68ec105a65d3405b8b0f16162a4c058832d0aa62c220fdc6b907120d74286964b00721af4587850d03b22c2c0fd837f23ce53dcc2582091b42096a167c50d0d72151c1c4835f088e0d7423386890ae60b3c250964b0072147a167c6bd095e1ae42a386a30b3a186c2fe955f2922585c2fb8550844310d499b420b8c66183c77588d9059d05463b08b3a81fb2b441058c7f18de0214280935710c61c049fc820b18fe1ac4637815115b603f463c822118e602141e7805b0b2e0e0c09384a7094a19c42548321069a1b0c63d4221841631fc314844909f6139c18193c710be31ec4308b5b273a51eca688c1f0e8a31d207ec0fd109e4a7c11040fd889217e4af5932518e6199434280fd18f50546637820b18fe1124568815118f20ba463984fb270a139c1db42e9889217e41108861273a5c3460f86a1264a51643428c7518f616a4a5d42218416144463f4151841631fc63786290d6211240a885a718ea1a2c2ff82212c5d05461058c7f18de11240a886290d620ba463d80850a024d5c93688630706049c2ff860727f2264463a8b5b03d6307a181c4fb089d0ba61058c7f15a231bc224862916b20f141f68c7309f6139c37f885f10ca2d6c3e986e50a721024a4042bd8d3a0faa110c501010905461058c7f01f60e040a88c79044231ec56886bb041631fc224964310c24e742fc970d183e1a54aef95eb28b213846398c7509820c0c7c2422181f6054463c820b18fe0c5c2244151841631fc07d83810d6231bc3148449057a31cc9a48861273a08842d385ab18ea534427381508443082c63f80fb07021ac4637862908920af4639934910c24e741748c7504425342174c62f0c161a74c158c232b2e621a15ec20b18fe03ec1c082bd010a13ac093872f21890af61c7820b841631cc04285092996515c56d80fb18de018e0fd862700c5082e637820b18f6021425584f908921a1409382bd21ae1cbc63384e105d262fc63c42bd810a049c27c850d29f64384105807515a1082e0c0820a8443139c568420b98f2082c50d8c72841731bc31d850d089a1194973841101f503f637380fd18fe4b9ca5c8caf0f0a03ec1108597183e21c4194951115b616a40428c750d6e049c4ac97aa81fb021463786fd09821a542758487091652bca8b8383024e433486283cf071e2b6c7e986bb1f72164c4b040ed861201ec0a780ed038e1332076c7bb06121b3407e84c108f211f407640ef84120402076c6b90a1603b4077865d01ce0384bbc96d9063e0ea422e820b197e139c15e40138a7e14ec29a801309ad11de2778aef161a0b461688afe88b3342c6a58c010bb6348a184c0ad1cc214d4184814f08ed0c267308535015a1362057c17b1412039c0578023004211620bdc17b06110bde0d382f68b1f))) (q (ReplayFast.packedGroup 6 0x5fc1b380b6805f016c09a814d011600bc430837d0a3100be0a08135005e008c9ab8e20811705040178023011505360a0802f004615ea0a0c14109e2050400484ee828304d402d81410f862a6c078c009151d00be01780f1026b008c264802f029a0dbc19a813528b22ca4a2d85b9047e148411182ff14c504d60118aa1109e4b4c02d823b026a15820a6c05b00462a842648b3b0d0a6082017c05b029a00bc01181cb0992620427741cb83960534c10805a8397008c0e584c9005e13bc02d98810299072e333805b029a0154200805b029a00bc0118125166e09c4443414d805e0154011852315362a841bd8428805f05340e5802f0a462a740ee868b03b23e54422402f8396053402a802300b6077c1b7802f03aa1a2c20084c883bf100459d402f805e3e540ec41d588022ca20e5c14d00aa008c02d81cb03b207740ea84010c0e08b459d41dd8046016c0f985228397053402a80230396148c54e8aa11dc21ac47ca84f71c720deca9a41cb80b608ec0a6805500461004264812516763e54173837517c1053602a802300b61b042bd808b0d0a589c42788ed024a61ca09ac023029904960388af481e3016c09a804f002a1aec078837106de00bc0ec8f9503be127c43092b7273a0494a1d8522824b5344a1d8844802b005432e813506ca1b342b140578d7604d2011c02300b60b9c1ba80570bf204940ec81cb0d0a0bca0e5c02300ae016c09281d906ea0f242fc83e12ec602da092c02325ce002457880230012015c093805b06ea1a1419f9821016e0d9c547405783ba008e01184ef00ae016c0ec823d05ce18c437584f50a0618b405d806310a613f40fb86bd118a58241f984f12cbe015202bc38b0606208402a84fd09ea0ac427881f70441008e01181d907160c0c02a92e700ae2ccc1688aee80af0e2c18192e7059a016a011c05b0046015428481250a06015a092c5092996016c0928afc80af08f405d87e70e9d008e011805b0a1a2bfc12d82cc804713e414080bb00ae016c05d83790502072c35c818100463f3c3868127061201f47b94023825651b406280c72ae614b403d8079004a008c38683d50406165418441cb80b614340e584ab059a2cca0e5c2810a1a02ec0e582b729f603140938f7284b71ae409a42098d1a096a0f9d4410e46216c434937f15ea01c4aac41d58992148c3159864826b04d402d81f3041210fc0c084c906ee015427b81d5016e22542cb85ab09fa1d7c43293b9107613d20eacf9507e60604264837705ea195434a825d0a4630fc0ea820a8413060426486b103b200bc05b805500b613fc3b241f3887e06040f98209165217fc02d822d03b20a0c44a9459030216ac598859710ae4ee441d8b04850717fc05b836f2bca50440e9422d805e607c05b42098302005402d86931f2a16c4c1881d90dba2cc4194866e83e704d402a805b09ee01543fd88b310c202dc95b939d112a50ec2d88367108a2e5c5474135898204d4c6941d384165e0461f405b83e60154104805b15c60e8c0e9405b841207cc02a822d00b61b4409a81d280b710fc104822d0d762b6c56981f300aa016c2cb945a845b07cc02a820915a2002456e822d0473130409a422d841207ccc6980548457049c469420995be082457186a515a6609c430939d0a2e4a8c568420995a607cc02a843f15a2140c1b482c10176142402b41f383e62b8c1048adf0456060456e422b83e62b8c14180fc84132b4c0f98ae30a2e2b44510836883e707cc56f851715a25404427929f09fe1d040f9cad30a2e2b4430281f309c6074c31484fb0dfe21944309353273a61345cb83b528362b620f9c6af087d074e0e98adc83bb18ec14a41d380122b420d8c0ef05b105fe47488612b061ca495a4161909e4b4c42b935302c24e0cb0e98a282e30dfc09384f932b61f7a088c3890605041e1c98088807b2c3c01e810703e634f2083c111166600f4279822d1036151c18193a70cea03bc64a94e30e46216ca2c8d2f0c16515c1ca810709d61a5c0ee4111807a13cc116881b03e60f3469e403d8a8e00f459985f91a02187c0888d3d0a263254115835d1fc9044601e8b33045a0f4c40d403d8a8e00f464a815f022257ec69e41118a8e08b440d84eb060618c415a85092c620a84104808509d23fa201ec03d036e08b440d84eb06ba04442a2832b2c5611aa088cd01045a206c1ae848d0a1234f431480850a8e647442e884e807b08b440d854702e218cc169808509d213ac0888c9506ba0e1c760803d005a268cab897212caa44fc5c74111845a206c08884eb062e34f40b88d01010a151c274860505a618cc0af837d085605fcaa38b8f046e183c3d6930921e1044618b8d3d02e23404116881b010a151c274860505a618cc0888c9502be0df4215817f0362551c5c780b5046e1b9432f8c3f05664b5427582290a4210da088c3871d820bf4ba69721022106c62a384e902be0df40bf81b1171e1d2c1b38fe5068d05c618b822d103613ac69e8bf71a020824bfe8c9502e20c940164171affa32541c285470d62537c679886310ce05743c1875103660d7c1ca835d171e074c2468fe5047205c4171883d06360bea18bc22d1036142415a8bf7274e03bc64a97fd1a010ad66c7822d8a8e143415a8bf7062e325495d822d1a790c5e15a8bf70a1a0cb418b831f10c10ad615a884f25a6) (q (ReplayFast.packedGroup 6 0x2ebc0e8866b0aee46ec2af9252830b0a1c147808905be3f720bdc5970d723e4a0b0c0c307b5054608286b931ae5144410830302a249240b0859702660f3c93a96c707ba09ec7f5802b0dc60a3cbd091ee82c34a54ad59275079e342c2fc816082a30414a2883031e6a05440b0c7772bfe20320a8c30328a23cd435c952909e6165c09983cf02a200342cc825f0db6336c34196290461054618194510d7204cc2cb81052a523e4c1e78821060609ec91a8379048104ce2cb8d0b001a166412f8d06820b1ae4a9484f331ae20841818151001a04145ff8be5079e04cc41d8813272a08c45eb41338b2e166412f8bfc820b054400686b90e221864a9484f331ae2084082816102f6401c099417b889a15545dd900719d505861f08150826711344ad8a191075041635c98d7020a03ec0a887110c3220845f4813307c22eda0abd469246904ce00681330d66153c25985f90d725c343ad8857277215f434a83d9092104ce2cb859904be2f9a082c1510d721c442f598d72a52208409985670966113408284d103b2055c27284508267054435c98d70606058449781510d7254a400687110bd217acc6b945110420c0c0bd84d1020b0d6c082813282f74a143e597532e3a3bd20b0c4e7036104ce02095730265055e93a97532509054635c98d72a5251441818c010912054407d85c1005a51b40ec84e7048a5c8c6e1415186821ae4c6b945117d6208460683cf0d2a1bbca7c9234826f58f458d4133a77a51b40c74131950e420a094c1172a2e157208bca610e6d04561c1837f1695039e32e86e3022d038e07094e1004202fa06bc3a500260452028c59b232500bec74955d1665003e007850b00a1003e1c9802f01ae0e4c01792c500a2003c360807507420324071805480b30e8496280f4805f014400786c100ea0e4c07398d6801f01441c980590596635c973803d001e01d401740598726016406bc2dd074203d479d80bf127614b202cc05901ae2ccc00680e281cf003c00b40e380a20e4c1d092c512660204081812909a21f2c40840d7872620841ce80e929f607ea064c9332b4a020202cc39310420e7440d80e9001a348c6008d4b00c6342a028c3930662038c1d09463054501260cd90e080270e54024801700a2004ca7d839f00b20bbc33b944f00ba142c13540598092004c0ab81c901c2005ca7a83a1053a0e840f84051802607f2024c013073e07f4024850b289e0604006867700a252342f485c12f25014600981fd0092142c35c92e7073e513c33b837305c20034a7d81572752016402840718176124a02cc18125ce53e41ca836710422e940b18911074e545422c86f112ba2f6a028c01303fa0124285818125ce0034a7c86b9073e513c33b83730b2e1a54a7d81570392039c07093a901da0e844a88ba12dca006406b8395000a2e94518901517d62f6cb068c0c8093004c0fe80492c66004c21094fb073e0e541354049802607f402483952a510126009842100a25c8c0ab801303920384bdd93a92dca05740fe80e701920124038803f00b2362a024c15114b603b41cf80491d763b3479c8f331e3e1634019813307c608747958a43058d012607683a1073e0e5402481311ffe13840b081372185012676f81e50092291a0b0c03114b604c491d924524663f2c10e847510ea064a0a8c3a1215a3edc0d2839523f903e69258fed034a4382028c01303fa055c0e480e701da136426f86b508423a62009c3a102ae14fc29d8535038e014425f80ed002e148400980f909b25de40f3809509ae008450a85e30be20fd4117827f06dd03e6028801701da071c29a853b01f202540f640f99aa60e54181405180a20e541d08111038e14d429d853f005a0174633815106725e64a3380f903b1054632e8a25166e3c1c58640518a7614d4076815103da14d429d83a10a7e03b40a8817b2ef20d040c2816100a1061632e8a15198905860e38157080e251c290822f03b505461ca835f038e5c4cac88040829b1a84275854b090e091c1d096c1274219720a0c5a7118a565cb9f4135849e150a049d8fb0a6614d48c3408b811622440c282c28117420483581871ec501c69438071230e0644869818b2b4a44a2038ce6101c23f8ca7d830480b70eb447740578b6e0efc517404f8cba024c32d4023a996058a00bc43f002b00bc1b38017009e022c011802f05ae2c1400a8b3b099230fc7758af50b2e110c205805d12b62cc4c188b2904e20d9c09380b713221e3ca0b81d2809f07640a080b70116008c02d84c9303e181457a40178116008c59b80151676132401780b72e1a215400b82f90c260af200bc0230116132405b970d10aa1fc40a88015802a022c0178023002e2cdc1b3808b0046015426485f9024e016c1ba86b705ce00bc12b80b70d1a23a4b8687430f160764a5687df06420b2c109808915ea01c42298160802f016c1ba8127009e005c00a802f0046183c02b8083071e18cc108404f8d6e016c17380230116132419483350642177405b401780b60dd41ca822a802b022c011801506ca0a7a00ac50d0046022c264802f04ae016c275813505ae015c02781e9002a0d9c21283e722ee4814575846108c602dc21d804b002e487209ac023053e022e0458295011604d4017802300ae13f42c084f5202207620a0c367005d04d6011857b01170e0c017805b0a0a) (ReplayFast.packedGroup 6 0x15401c93af0e2e1162038c07d06823314036801d1666000c1c186c702660152036c0030c0a021403e810500da01c407e406d8006181403e8105010a13e4a8a801d16661a141b18c35100e21240368558811703bc36f407d811601f408884eb000602d469c81270e5e33dc27490dc816b01f41a08cc5279200745998861273a000c342835f0169022e03e81110682331400e8b33161a049c59b83832792218c9fc8991024501f603e8d531dbe022c00e8b3300064f24430939d25461062045c003003a052a03ec50909d6211c25b851b28ae51b45d384b909d6004c1b0407186ea0582036c4e70e4a531200ec06d09d613041428071003a4c04c5783f6803b01b400e814309d6130414286950d2e00b426e838707220e542f185e9081e0d7c4af80c706121ed404583970df205b418d817280db00741a08cc5004601f475685c100da0bf426f836d021e19541c3840f018e1aec2ba83092a2e3a0203ec01d00e201f41a78151060e015c009882282a300741a793870b8200741a08cc507620e7c135407d803a1a540b4407186ba0076038802b07220072014c6950caa018c5d0837307fe2b6a00ec07125ce1ae403e8c93190e03ec34a865531a2018c125837300262b6c31a8235004a00a4063801c80fb01c4973802b06e21ae403e8bf5096e0584600407d85ce054403886b902b2049c015839301124b9c25b865508b20dcc03e4159896e348a0a8c15119fe4b7c00b415180e200ac1b8816080fb18d403e82351c3e3962038c1590982060c09386b702b23b7c34a84eb1d6a1a5ca578071196a34741738151064205c43c54151824e0ca4c6986bb2c4a35c2038cd530306049c35b81591dbe01c464394df10ca218c9dc93f90e020544190832931a6516c35d8fc882a31adc33894ff094e54846bd40719aa6060c09386b71dbe0b9c038832902a20c82038c18302b2634c35d807102fe32120c1cc931a7233fca6f817f90c205c695b94e3002d058e27c869882b3000c0ac8cc5196a32749e48861273a005c2738e532a8630941b38b6282b33b7c0ac8d391aae058600b815b883e538a0accedf0006056469185051a8a005a0acc0032576005a0a8c78b27f24adc431958282972ccc3428cf7196a1814173987d052104ce00184e719b9041679a8002816b000ca8a932480e318a43118d14805f0df40bf4023871200aa001c4a10006120c082852909f2008c09583891042058a011c1050a5211c401180711665000e001802f0942141435b835d08e20f1c277815f016a06f42948fb90ab64b241b3843c816b0e0c5ee94890e96175cbb94003805e0e0c250850509da0b8c0a584690ab61d7c431886727f21d443ef893d03ee122409980b508e2000c27740b58a520e0c2828127070e13bc0de81b3016a003c157414b894200bc27682e30706141409386b702961224aa4886510c6219c3b393f90ea21f7c099852909de06f40a881b302e210f414697b908a9054628286b72a92218495b83832ea20d7c238414b805e1aec25084ed0d2a0b8c1c18505024e1adc31b81510b2a0f140a58321065205643809607094905662828a02829714140a5415189da0b8c1c1850503ee1f7c0a5d3f9140504ce1718383024e1adc260849329be219443193b927f20c8419498d30d761b8cc958468805f0e0c2508505166604cc276866d27f2218c017413396660d742bc40718682128425581e300e2057c277407185ce049c35b8133094a052c244823d00e21d3a0a5c3c506ea18e40a5843d104a1e949fc8c4f092607dc1e786a708d1052e1ba812711fa24ac05a81f7036a1734627413389f20dd409387dd0fca4adc3a98793258e202c41281b5189e122411b843d016a07dc1658d5e825703bc98f41058606041435e838b02c504162849609299618e40b1402380560e2c238848909de124c01192df0a51008e284802281d3049c28f406585ae0b6c1d0839d001e14bc2b186510c9607e403284eb0a8a056c2758545023a0dbc1a987ac80cb019400784eb072600b400b406188c2158a020c989205500ae41094510d72635c0158041001a2fd469880e90b7d010635c98d700c25464a948137082655cc02098af0559018635c83a10e220a9407a402b80c200aa074d84b29ee512a030c6b90606004c02b86d70d02004cc6b841280af003c1d2402b8d721a5436d98d10056015c08298d710420c0c030814b02ae0a1c044873107420c7400d40618daa052c4af88aa8057041435c98d710420c0cb6383dd2b5600ac37197a1001e40c202bc6b9104204cc082805706fe48d202bc3031042514402b8d4b001a1ae4684810531ae02ec1bf92431f9e126409590c480af041435c87110c3254a427998d728a2208418180e90a5212ec00683cf00ae48d403085971076204c99d9395105a060c22281510c82173c220828f02b105462ef8287051647ac7ee80df0511018693c825f0b32155a02bd451060614a400686b90e22177cc6b88212d8e0f741ed95ab0056015c37197a10aae166403040e98d7220840748133ab560582074c15109c204cc07486b90d2a05ee2a486da826704cc08286b931ae51444108303001a342c1e7923524f21b4c1138407209606140acd84b23d504ce08286b90e22514441083030b2e04cc1e78161246a05eca25800d0d72165c0b085df0dae0564061818523d6)))) (q (q (ReplayFast.packedGroup 6 0xf941eb917c80830194044402f82660a9c0fc946c8053006cc5a808900365eec1b78a4b2b2209bc13e8029174e1eb4386802f0a165bdcb728562805f006c1b78a4b2b2209bc13e8029174e1eb4386850b0082006c1b78a4b2b2209bcc5a827d0aca418c014839114ee00bc13c89930b5e2e9c3d6870d16a2226c12b838f0502010c39c856325ee51d433b916b123611ec33f40439daa006a020c01b06de292cac8826f04fa00a413c8ba70f5a1c34105838e805f006cac88a4b174e00bc0c680170036292c2688d9f0036418c5259591008100be00b801b20c6292cac8802f02ee0102017c01b2b22292c5d384d11fd500a600d9591149624ca013c071032e06ac7af4021ab2a041200dc043005e006cac88017004213ac02190751411008600d804320e6005c03a801b06de09f4010850b00561c3446c402180360dbc13b80210326142a010c4f3002e01d4360836f003609dc13c80430ed228242679591109a1ce41d7963d0cf60e9409e870d0112315402988d50042087422b81bd205616bc8a08e470e59008600b80850052134c1a284ca8037005c021894f028e010c1d78043028e006c279855c803b142cb8081808037010c00b801b02523a0200dc043002e136c0218017003a403c00d401d89d6003c00b807506de010c0de80850052134c010802700de253c00e841b099615a4262406f830207e447f838f0009009e12881048043005c0de80290a4a0d0c0dd81b9001e0dbc12b8043277a5cdc023828107be10141e5829b07f1006e27580170086006cbfd80848037010c00b894f09d6003c00b807509c20dbc12b804308f2011c22580db003601140cd875907223b444b686e30042070c01381190d2a1b2c24087810d7640a41c7806f19720a0422d947501110086010811f00ee5baa023d73701825bba021c043008e0e5404a8f8903463f3a04ac1a10356447a021c047015e02541cf81b7015a44347c3836f0086095c1d080130f7a441489581a505160874067907b058a051c0a4877f202605ac0198121224d02b60238095072a029e925819f1fd9011e02380e106de0e5411080c4808f005c1cf80af01c202b405395910dc602541b7839504ae04ec08b8e991c5a407481d81a30352051480b8ee520fa00cc06a814902d6147484b83ef008e43fc11495cd040d029eac8839501c2025400b80a703921cdc0a48e99120a38b2053c13b07420dbc12b8395015e03840568095002e0e7c286853d038a045c06e8e991c5a407484b903b1c1e068c0a283ef202e3b94019804721fe07547a09123224210bc24a80a6815f136404ac095072a071c27580af18563622057c017012a13ac0a380ae812b005c01c83950056142a042c029098d00be26f840f0bd24d8c00b836f001e0214ac8809504f2562422f857503c201ec03b810b072208b40178029036a134c2638cc71332057c0ca8f80810b24a400b402f84f2143426f8095036603ac13285150cf60ada014c0170052057c017808501761ae40c0802b001a0dc40bd8c45046e30ea05dc81b018e005c01c8029005e02ec0ed9925264d02ee1b8838b017630c45dc860527a502ee0af82e528e261f43d285f5057a3c02014c02f010a005c6108c8f0d1a00a401c80fd085a13a4a1f88570fa6320c205862d017611043e683cf15b61af40b44029805e1ae46418c8f25ce00a407d4237a5ce17845dc417b8bf21a34a38872310b61bdc270869502f66342017c017010a08dc346823905ca00bc47f987d0c0a338a11ccca30d1a03f43029574846f30846a68c52810b021400b82371842538c391885b2ab230c211bc085002e08dc6478503190508dec92947a810b005c27480850a0632fa030c1d9057e148a011c63b0045000e0308002829b053400141418282000a027c04f0005082e10580028023004400142358472000a102c2050005020e041800284630d34001422d85aa000a0c0c181000502ae0558002845716b40014227918a000a10dc21b0005088e31d97c08443268c0014211a74a000a0fec39b00050196032800283f73ed400141f99dd6000a0f9c3fb00050006000800283e323ec00140cd819a000a0f6d885000507a680c800283c718ec20a41df8c7640520eecf6d0005076e9c6800283ab18ec13441d38c76284a0e8cec10005072e6ff8002836b18ec2b641b38646000a0d8ce570005064e7378002831f18ecb9e418b8c76275a0c3c36500050616197800283072d64001417f8526000a0b9d051000505c6a0d800282db50f40014169a74e000a0b0c5a7000505662d8800282a318cc001414b8c62000a0a1c62f000504ce30780028257182c00141118c7611ba087c4630005041632e8002818f1a14346848c816b2df493440598702008e095805903b2008c1c4811101de1c4c36f803881170dec02a405980460d7c045811100060a0407783890e2600e4004805901120afc54740598712016203ed77929d1007636a801c80c312fc030407183520bda00ac015093501b62f384c8803b1b3c1dc400380fa01c400b8133000601b400e8b330d0a02d437b88590e4a213c96994e3198a531464940b580fa01c400b813300da000c00e8b330d0a61c464e4071803a000c0388341198a01b459980b5003a11dc59940b58d0a139cc5e84e7298a40549df407180fa00740388d5701de1b7c62682e30712) (q (ReplayFast.packedGroup 6 0x1f6ba6853709d600acbce801583ea073a001c09b000614d429b8081029a006a001c4eb00fa0204000809b09e60054b608359000600acc0b40038036014c06581cf1be65b54188893311b614acc89803102f229547cd9141043214340328003020e62e41ea82c922fa0f9494e8093231901f604080012b2201f404384eb114e025c321801481030204043835d00fa01942758589114e01e408783011b06298c6d7408180ca026c27580810a6e14d40e281c7014e072c08298ef2e5a0e7c7a083950201020627581d100ca02043978214810302041d240a7ae3e545c206907703b9027610a80c880f7031c992400180f613ac000809d0a96029c08794631266521403283a4813b000403d809b09d614dc04e9723038a0e840e3972d020a0d5c7a08100813b021c32c8001872a0002043c0e10b11000603d809b09d6152c0008017069e021c1c3830a810f1cbc1d7400186b2135476a81cf069e5b0400d887b0d420c4400080ab090d01ee260809b0a6614d4275809d02a2021c0649591014e518ca32807b00f207a40828211019a161c0568fcd0152073a056c9bd002d029e0168359002d021e04d809d0a6a13ac043807d114e56441c380170036633408d81ce810f019404d8533013a07e429a810503fa06c4a7d83af2f1e130c043409d813614cc03281cb013a51b4453409d813614cc012853500ca0414275809d2d82005c00d976b06b20d9ca7d978f11b614ac0bc949f066d02761ae94fb2b2a360c1d7408188265214040409b813602146339721014202741a78084813b026c009809c814303e47178fcf034e431204ec01b0d4213ac1a4409b89d600bc21c8084805f2e9c9c38084804f009c017402581360e2c012870b010a51b49c38395174d026e01280ef002e0c0c35c807503b500960b980250d3a17bc095814b0142006c18a82eb05da081404d8249013a150c12a83c1052e07cc1d9409d804a04ac0a5817f0142006c18a82050d3a17bcb04809d04da01d400b40a18d3a17bc09586df005612d417783550436103c2f9407d8bc60a6403e4025804a016400d40258296582418a802509be1b7c00b807100e9009601286a1014e02840a7816909a203b4b9640a7841e1a842f782ed062a1b7c053811d02d2052cb048017319a159443d8075289606140f8800101e5029e01286a10143123c2688168804b0c5436f814b2c12009426e84df08ea005c050833500e9028635087810939009636f80252f764e82012c6df0296582438780a1004a0f0c00b80c300e9028635085ef05da1b7c0b3409b8d7a052c113812b02c2050434e81fb0bde0f0400d81eb0d1e150c18a81350e560aac050409586b617942f5824d1151021603f8395010a025402481a3033a026cac890c52a2e38b400b409b812a01240d18258810b0db403f4049810a0124a8b809b014e564474c40a7814e025204dc07f0092025400b809b014d012604a8049010a492a04dc0e3049a011204ac08500fe447c89981ab07763e22042c39500ff017c04283d080bf137c03f840f303a319c1ca805e810b53ec2ae407f8aba00aca7d951700fe319c2f185e90f6a145404d407fa81a5b2c9d4812d0ae901f6a0681ca80e306041f080230035009e01380711ed20654843405f837e017a037c077025a417a017c02f1e150116b9198ad29c1010697e98af1b0500f601e851f120e2c4a019c38306fe2efa015c367005500be4408ea080570d7c00d402986be082200dc01b072a00a200dc02f09d600a400d802f09a2004c1b798af073e5eec30196f3006600ac37196c32b7a5be4b918d2528ce108407c4033803600a401796f329ea1344009836f074262bc1cf8603008200cc0378717040e5c8c0804033a726095cbdd860305020884121808901ba5c84157953d1fa2014c2c283d701ce274402282cf035600cc09f829b1fdd01be017801b09a20794033c421249501067778028805f00a4009801b315e005c0209393005d01060148013003662bc02085412f763d1a020c01b0c0600a4c57836f2e425c8c29b83a12f760104b7989f080830c0c1d081e5008a5274020404594ea0412020cb7106060794286801307420e7cbb5904f2486055c0c4923d01a200cc439901e805f0a1403a807c8053019c0148ba7270e006a014c067008200a400d8017193600bc021ce9b03221c82017c01b005200bc020804300de0e4464d8a7706de095c130810721263bec06a8045010a170c0f181d300fe0a048b9829b232d0216033802f232a010c042800d0841021600b8041005201bc6d181070036326c0338391138e087484980451df603548ca826114ee463428a8497203d01fe20280e5022101be03388f100ce006c64d805a80cf010400b8029205a006a021c041005202c400b4041803658ac020856300364c04111802e8083006c0208017007258ac2688eb5001e4c0403f887b00520dbcbdd83c30c2609fcb6989248083006c07f98cd028e2e9a017c02f00ca006c1b7813302061f14a4283a5029605441c7402f86de00a400d8017005e4bf41c8822128da12142688067008205d40e68027149d010602080271d41010621181d6805f019400d836f074a00bc5d380410052019400d836f074a00bc38c813304ae5eec00b84d100a63f3429581cf3226236c7688031260203fc10e817900fe1f14164918d0286) (ReplayFast.packedGroup 6 0x80c044803721a64a0406a9269031200ea010c02100be569415b80131c01009e0108085004e0d3c00b402782ba0074270881b11fe3bfc2b786050d0a1bdc427929f25a653f43558ca3304e320a011c3870009008603a8000803b00840128023007e06d400e85d90002538c391885b18ae206c1f08024804300940ef8023007e00041ba815a803b009401182f5003500461ca8005800a004400e800100565c541ae83a10082002402c809900cd007600e800512ae004402c80210a16009a010c005003a0d740209591000200249a2401d80220e7402b40178022003c002801d1b0600440008075000a005c00ec0052e4600441ae9721000200e40504011802213ac0028001270e007403283a12e8a00ac0c597471bf6121200ec02b000a0004275800906ba007403b81c726025e3c7fb401d86ba00140009387002213aca459713003a0104242401d800a5c4c00084eb001262bc6b14011803a13ac008800509d60d7400093870012008403b93011fee56446fa8a3522d10086002800109d60d74010802b00125c4c020876e804300ac024401d803a0174002401d94c202ac002c00509d600b2002c00106ba021401c803300ca00141cf94f52726035c04a822b137e3622002c08506ba0004019806500720024002835f003a020c01087588067003c1ae835f001200cc00e9393031d00ce0008009000a06f41ae808500720d7c019839f01ae0d6c04a82531b125bc41de403380ae1d64aca8df8803b0004bab89732a2e011c3d94009808a00f4030800901be02ca004c059003a00f40aa8009000206f4273802b022a181c1ae80332a3e2164392804500c201fc2798527095200e41b88747001e018c178805500025f5c41880690216545c0be819b026101a623f83cb063204bc543406380b2007401e815500020114030802b022a0d740de800f06e20d6c12980b3017e01e44fb98b880c3016401e8009003a055401581150c0e0d74019800109ce547c42c8747037a01140ae94cd02fa028c085902d007a01141b880610f42016a030c37111e101560009473290602343d94045873e015402283a1003a00f41b8805900560d74009800100721b8c09d803302aa002408a8597057e139c6fb83830dc6302c2d4895f026e040202ac045003a00f402c839f00560d74009800100721b8c0ac803302aa002408a859709ce37dc1c1837f1815011601e8371010a519c0508029ae46021200ec09b008a00a401e8371003a03d2022c37100aa00a62988371005a5c8c01e9467000201640148dc309d20e0cc83403d807a0b2c1ae8371008a13ac016804980020e84ba3804900fa20da024c3a100b90116007803d849a0dc4030839f007a011403180d706b65c8402480a080c70d7400083710072012a030c03d00b2142c01e824d06e2015c174805a807b13ac030802b06ba0dc41d28137007a09d4000835d005a518c0209713090900f61b883a506ba08d419e802d06a24c040b287d7007a3ba2030c371013613ac008c02b005a5c8400881d080bb0dac02d405589d601cc016404b87760282024c24d073e0e8406b835b02ca0d7c02c981d03a20044285403d80025644b77861680530164004c38300110076ab9800100ea13ac0b74017a90a016a008c4eb005a024c0b28001038a0e840e3971511ee28541578f41013d00261bf84b08003000400884c90706000428f8011099200242a686a509ea141c314870710c64fe400b835d0cda02da004c0010022132401483f30a3e141435780170056148c004806506ba02dc07482e309ea4cc44328863282e4fe4aa583270642165c0fb8329020a05b4371945b003a13f4a7d827b14f500a600080110992147c0148055001205c427a94af2662060c43284fd0fa6504c2784029801205642608230802300240124001802e00240408017000201541ae80b7057200a2000c009004a002401e801706ba02dc00084e10022165c0ac8b291bee0432008cb1309d6004432a800900ca0414589801706ba02dc171805509c21aec59880490dc6004c041802b070e01b40ec885527f224f2024c4f9067a58f436893a900ba012c1fe8dc7003a4bf4024405d89f2039400e80d308060122008c009002e019408286790cfa0bbc034833b067a00440e8829d03b205b45828063166100f600084eb00aa2cec57a950110aa1fc400b8b13095640040914001800202e45894001824a0004004c0a70012015406c8017004600f41c18163070e0e4c044835f00c100f600b80a70012015406c8023007a0e0c0b183870726076404482bf06be022a01ec0a70012015421480d88013005c0118009044a00ac2b5805d015e02dc053861d0dfe00f4431886127f24e7403d854d070619b2053c0a7002d02be1ae80168013005c2608009070e0d7405784eb050a00b4c5780738126298a004c0090982005c0ec857f01620e8404482bf00e502c634a8a6325ae13ac0498697075d02be04283d1015b5c84055d7230141029e0118272812701f400b809305765d3429b802b0006360c07882bf03b20e1cb1e893281275d3429b810701e901f629b84eb00fa024c0e7809101d64bcc00cc34f2f76006c00c83910625024e03e834f2f765bdc00d974d0a6614dc27595172daa418c1888107012614ac52b82bb1da2296c286803102f2264cc00948f1aca45f2049c53711b5))) (q (ReplayFast.packedGroup 5 0x62006c007001600442b1800f270e00348319591013900360068007001600442b1800f2c5613ac07f835d319a00541c980f2801b001c00580110ac6003c25f962b02a600342758a6301fe14249c39593009a0c3405486bf002e162404e4017a70e633400a852b11b60e3c0bc81ff19590046003800d001e4e1c275800b0a1a14d400b8053003a053cc5783a10d42022400881c720c6121c06e94af0042008c01390d321ae43345b78ecf1ee60fbc20e8357006210c450590b8804f022401390391e820d5c8f6831b2449009e04480dd004e01ac7a08357045e00a401a80311e0900a601d921f063647aa013c08901ba1dec05a80310075008e106821f042e087403591c3061e48aa010c08901ba143486e8967250a4a347a18ef5027201ac2198031041a162a00ec00d000e14d42758ef1004d005eb90800f800e13ac1ac8c67010e3df2006c09b000d002e003800b0a6e026a005c00709d6002c1e8807d06b1002e00385330135001e003800b00ea0e5405680848017001c03a800b010a0d3c00380170017001c00e970100421452003c00700164e4ca7a839f072a0e84009802701ae548437186a100de1f6c6f695f70625002e003800b010a003400d808f01510036003800b2a2e0d7401188f48017001c4a7959102120eba003c00d02ba1b04007802b00520dc41ca8391069e006c17a8071270e0e3c53b8281005e00cc2fc80371a522e6c65186b7271208ec17381270f4e1e943d4872304661d9c9fc875110b60c8410983330f2a1e5c39e873f000e400c0bb817529a2002c13340079fe606b40d790830226033c2818007017900de1c781bd09ce01445d382a9195900ce26584ad08e6128c0de834b31e500be0068029072a0e441a7801b270e29dc01582f506e2003c360861d005e00cc0de909322be40ac044821d0666365c3cb4033898a131c4e18444805f5c9c330934b10c24e74aef978f303500a6002801b066a1a84301802b001e003406b83a50626004ca7a81ef2bee1b8a006c00d003f0d3c002400d801a007c270801b2a3600a200fd517001e007c39b800f2a2e5b5400f839504c6545c016c4d10141007e07f96d507d2007c5d3400dac560d7423c800d005303fc28581e6804f00ac008836e803b009c00e80750051007603a80272a2e007440d80851936292c74d802b1dfe03dc0528efb032a3a92013c02d00ea0e540428ba7319a564404b80ff00865bbc0e78027230d00b60168075009500b603a805a803b01d40428025003a5c0401697212b22633407f8da2805b02149c380a1010a0094b809387001a0074bdd8603005e5bcc9c994f507420e6479e945707aa) (q (ReplayFast.packedGroup 3 0x282006c01b0016180cbdd94f502ce06640f781c08007001c0018074800b00940058009001a03fca8b98cd174e0014285400d800a142c0068ba70012003c0158007071e05440f6800b0c06025c00c96ef009d003e02d800da70e002a004c01f00150016275800b001203fc006800520c6633400a4005800a0036005800901fe003c00698cc801f00240058007001a418c04d838f03da01f40fe810501e6158c0a98200801b0d3c0054009801a002c00380650012360c1ae8ff7046a09d4ac9400d80360d9c0e7978f0017001c042800b004a142a005c003000f001c00584eb001e00442b1800d039e0244ac880c90756) (ReplayFast.packedGroup 1 0x8009000e0014001802b00260e541cf800700165eecb9186e3030e05649d0800d012e00b475a400380165c841ca97230006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38758 : (runProg 6 (evenMask 217) (s38758,get4 s38758 0) p38758).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z726 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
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
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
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
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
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
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3894 := (m.poolC true [13] [1, 2] 0 1 (by decide))
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z3947 := (m.poolC true [47] [1, 2] 1 0 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3981 := (m.poolC true [13, 22] [1] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4145 := (m.poolC true [21, 38] [1] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4153 := (m.poolC true [21, 42] [1] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4189 := (m.poolC true [22, 25] [1] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4205 := (m.poolC true [22, 37] [1] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4209 := (m.poolC true [22, 38] [1] 0 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 38] [1] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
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
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4479 := (m.poolC true [37, 42] [2] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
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
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4525 := (m.poolC true [38, 47] [1] 0 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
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
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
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
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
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
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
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
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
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
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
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
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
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
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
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
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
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
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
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
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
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
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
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
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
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
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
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
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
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
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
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
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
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
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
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
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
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
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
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
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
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
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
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
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h27 h64 h78 h79 h91 h94 h96 h102 h103 h106 h107 h109 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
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
  have good : Claims4 f s38758 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3776,Z7050,(R u1 Z8 1)⟩,⟨Z956,(R Z4552 u103 103),Z7661,Z956⟩,⟨(R u68 Z1860 68),Z5294,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2759 53),Z6286,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z173 68),(R Z3982 u78 78),Z7189,(R u68 Z173 68)⟩,⟨Z1129,Z4724,(R (R Z7836 u64 64) u128 128),Z1129⟩,⟨(R u106 Z2180 106),(R (R Z5533 u103 103) u107 107),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R (R u121 (R Z2945 u105 105) 121) u125 125),Z6674,(R (R u121 (R Z2945 u105 105) 121) u125 125),(R (R u121 (R Z2945 u105 105) 121) u125 125)⟩⟩,⟨⟨(R u65 Z421 65),Z4178,Z7334,(R u65 Z421 65)⟩,⟨(R u94 Z1315 94),(R (R Z4856 u78 78) u103 103),(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨Z2418,(R (R Z5722 u103 103) u107 107),Z2418,Z2418⟩,⟨(R Z3233 u64 64),Z6798,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z677 u30 30),(R Z4385 u107 107),Z7475,(R Z677 u30 30)⟩,⟨(R u27 Z1571 27),(R Z5144 u103 103),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2639,Z5958,Z2639,Z2639⟩,⟨Z3563,Z6926,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3806,Z7075,(R u65 Z28 65)⟩,⟨(R u4 Z990 4),(R Z4614 u107 107),Z7720,(R u4 Z990 4)⟩,⟨Z1945,Z5333,Z1945,Z1945⟩,⟨(R u53 Z2810 53),Z6354,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z225,(R (R Z4015 u78 78) u107 107),Z7223,Z225⟩,⟨Z1163,(R Z4767 u78 78),Z1163,Z1163⟩,⟨Z2210,Z5570,Z2210,Z2210⟩,⟨(R u121 (R u106 Z2982 106) 121),Z6727,(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨Z493,(R Z4212 u103 103),(R (R Z7376 u64 64) u128 128),Z493⟩,⟨(R u27 Z1364 27),(R Z4889 u78 78),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2472,(R Z5797 u107 107),Z2472,Z2472⟩,⟨Z3333,(R (R Z6838 u64 64) u128 128),Z3333,Z3333⟩⟩,⟨⟨(R u15 Z720 15),Z4418,Z7499,(R u15 Z720 15)⟩,⟨(R u96 (R u94 Z1646 94) 96),Z5180,(R u96 (R u94 Z1646 94) 96),(R u96 (R u94 Z1646 94) 96)⟩,⟨Z2684,Z6034,Z2684,Z2684⟩,⟨Z3589,Z6957,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z88,Z3859,Z7123,Z88⟩,⟨(R u53 Z1043 53),Z4668,Z7788,(R u53 Z1043 53)⟩,⟨Z2003,(R Z5370 u103 103),Z2003,Z2003⟩,⟨(R Z2881 u64 64),(R (R Z6446 u64 64) u128 128),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),(R Z4040 u78 78),Z7261,(R (R Z329 u79 79) u103 103)⟩,⟨Z1195,(R (R Z4790 u78 78) u107 107),Z1195,Z1195⟩,⟨(R u106 Z2280 106),(R (R Z5657 u102 102) u103 103),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3052,Z6748,Z3052,Z3052⟩⟩,⟨⟨(R u4 Z563 4),Z4257,(R (R Z7410 u64 64) u128 128),(R u4 Z563 4)⟩,⟨Z1447,(R Z5062 u103 103),Z1447,Z1447⟩,⟨(R Z2501 u128 128),Z5838,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3417,Z6878,Z3417,Z3417⟩⟩,⟨⟨(R u15 Z767 15),(R Z4496 u102 102),(R (R Z7563 u64 64) u128 128),(R u15 Z767 15)⟩,⟨(R u106 Z1746 106),(R Z5223 u102 102),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2714,Z6134,Z2714,Z2714⟩,⟨Z3671,(R (R Z6991 u64 64) u128 128),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3882,Z7167,(R u4 Z154 4)⟩,⟨(R Z1098 u30 30),Z4693,(R (R Z7817 u64 64) u128 128),(R Z1098 u30 30)⟩,⟨Z2073,Z5411,Z2073,Z2073⟩,⟨(R u57 Z2914 57),(R (R Z6598 u64 64) u128 128),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4142 u102 102),(R (R Z7291 u64 64) u128 128),(R u68 Z365 68)⟩,⟨Z1235,(R Z4824 u78 78),Z1235,Z1235⟩,⟨Z2348,(R Z5691 u102 102),Z2348,Z2348⟩,⟨Z3102,Z6776,Z3102,Z3102⟩⟩,⟨⟨(R u15 Z613 15),Z4297,Z7455,(R u15 Z613 15)⟩,⟨(R u96 (R u94 Z1530 94) 96),Z5110,(R u96 (R u94 Z1530 94) 96),(R u96 (R u94 Z1530 94) 96)⟩,⟨Z2581,Z5856,Z2581,Z2581⟩,⟨Z3505,Z6903,Z3505,Z3505⟩⟩,⟨⟨Z879,(R Z4529 u103 103),Z7601,Z879⟩,⟨(R u4 Z1822 4),(R Z5257 u102 102),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2738 117),Z6214,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3721,Z7024,Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3783,Z7057,(R u1 Z14 1)⟩,⟨(R Z968 u91 91),(R Z4598 u107 107),(R (R Z7677 u64 64) u128 128),(R Z968 u91 91)⟩,⟨Z1871,Z5301,Z1871,Z1871⟩,⟨(R u53 Z2763 53),Z6302,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u1 Z181 1),(R Z3988 u78 78),Z7195,(R u1 Z181 1)⟩,⟨Z1135,Z4732,(R (R Z7842 u64 64) u128 128),Z1135⟩,⟨(R u106 (R Z2184 u105 105) 106),(R Z5539 u103 103),(R u106 (R Z2184 u105 105) 106),(R u106 (R Z2184 u105 105) 106)⟩,⟨(R u57 Z2950 57),Z6694,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z436 u105 105),Z4184,Z7344,(R Z436 u105 105)⟩,⟨Z1322,(R (R Z4870 u78 78) u107 107),Z1322,Z1322⟩,⟨(R u109 Z2430 109),(R Z5733 u103 103),(R u109 Z2430 109),(R u109 Z2430 109)⟩,⟨Z3254,Z6809,Z3254,Z3254⟩⟩,⟨⟨(R u15 Z708 15),Z4397,Z7479,(R u15 Z708 15)⟩,⟨(R u96 Z1583 96),(R Z5159 u107 107),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2649,Z5974,Z2649,Z2649⟩,⟨Z3572,(R (R Z6931 u64 64) u128 128),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3826,Z7080,(R u65 Z32 65)⟩,⟨(R u68 Z1006 68),(R Z4620 u107 107),(R (R Z7731 u64 64) u128 128),(R u68 Z1006 68)⟩,⟨Z1949,Z5338,Z1949,Z1949⟩,⟨(R u53 Z2820 53),Z6378,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z250,(R Z4023 u78 78),Z7229,Z250⟩,⟨Z1172,(R (R Z4773 u78 78) u103 103),Z1172,Z1172⟩,⟨Z2242,Z5576,Z2242,Z2242⟩,⟨(R u57 Z3002 57),Z6733,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z4226,(R (R Z7387 u64 64) u128 128),(R (R Z540 u79 79) u91 91)⟩,⟨Z1394,(R Z4893 u78 78),Z1394,Z1394⟩,⟨(R Z2478 u64 64),(R Z5801 u107 107),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3341,Z6852,Z3341,Z3341⟩⟩,⟨⟨(R u15 Z724 15),(R (R Z4477 u102 102) u107 107),Z7510,(R u15 Z724 15)⟩,⟨(R u1 Z1672 1),Z5187,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2694,Z6054,Z2694,Z2694⟩,⟨Z3595,Z6967,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3863,Z7140,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1059 117),Z4674,(R (R Z7793 u64 64) u128 128),(R u117 Z1059 117)⟩,⟨Z2033,(R Z5387 u107 107),Z2033,Z2033⟩,⟨Z2892,Z6474,Z2892,Z2892⟩⟩,⟨⟨Z334,(R Z4044 u78 78),Z7274,Z334⟩,⟨(R Z1208 u32 32),(R Z4795 u78 78),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2285,(R (R Z5661 u102 102) u103 103),Z2285,Z2285⟩,⟨(R Z3075 u64 64),Z6755,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4266 u102 102),Z7417,(R u68 Z577 68)⟩,⟨(R Z1472 u30 30),Z5071,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R Z2505 u128 128),Z5842,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3458,Z6884,Z3458,Z3458⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R Z4502 u102 102),Z7574,(R (R Z806 u78 78) u79 79)⟩,⟨Z1771,Z5229,Z1771,Z1771⟩,⟨Z2718,Z6154,Z2718,Z2718⟩,⟨Z3677,Z7005,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3886,Z7173,(R u68 Z161 68)⟩,⟨(R Z1102 u30 30),Z4702,(R (R Z7822 u64 64) u128 128),(R Z1102 u30 30)⟩,⟨(R (R Z2079 u102 102) u103 103),Z5415,(R (R Z2079 u102 102) u103 103),(R (R Z2079 u102 102) u103 103)⟩,⟨(R u57 Z2920 57),Z6630,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4154 u107 107),Z7296,(R u68 Z372 68)⟩,⟨(R u121 Z1268 121),(R (R Z4842 u78 78) u102 102),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2368,(R Z5695 u102 102),Z2368,Z2368⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6781,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z653,Z4303,(R (R Z7460 u64 64) u128 128),Z653⟩,⟨(R u96 (R u94 Z1539 94) 96),(R (R Z5127 u102 102) u103 103),(R u96 (R u94 Z1539 94) 96),(R u96 (R u94 Z1539 94) 96)⟩,⟨Z2598,Z5861,Z2598,Z2598⟩,⟨Z3533,Z6908,Z3533,Z3533⟩⟩,⟨⟨Z903,(R Z4536 u103 103),(R (R Z7611 u64 64) u128 128),Z903⟩,⟨(R u4 Z1831 4),(R Z5263 u103 103),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2744 117),(R (R Z6230 u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3727,Z7031,Z3727,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3789,Z7064,(R u65 Z20 65)⟩,⟨(R u4 Z976 4),(R Z4604 u107 107),(R (R Z7687 u64 64) u128 128),(R u4 Z976 4)⟩,⟨Z1926,Z5306,Z1926,Z1926⟩,⟨(R u117 Z2784 117),Z6322,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u65 Z206 65),(R Z3996 u78 78),Z7199,(R u65 Z206 65)⟩,⟨Z1151,(R (R Z4757 u78 78) u103 103),(R (R Z7848 u64 64) u128 128),Z1151⟩,⟨Z2191,(R Z5554 u107 107),Z2191,Z2191⟩,⟨(R u121 Z2973 121),(R (R Z6710 u64 64) u128 128),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z462 u42 42),Z4189,Z7362,(R Z462 u42 42)⟩,⟨(R u94 Z1331 94),(R (R Z4874 u78 78) u107 107),(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨Z2456,(R Z5737 u103 103),Z2456,Z2456⟩,⟨(R (R Z3259 u125 125) u128 128),Z6818,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u15 Z712 15),Z4406,Z7484,(R u15 Z712 15)⟩,⟨(R u96 (R u94 Z1633 94) 96),(R Z5163 u107 107),(R u96 (R u94 Z1633 94) 96),(R u96 (R u94 Z1633 94) 96)⟩,⟨Z2662,Z6002,Z2662,Z2662⟩,⟨Z3578,Z6937,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3830,Z7098,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1013 68),Z4653,Z7776,(R u68 Z1013 68)⟩,⟨Z1984,(R Z5356 u102 102),Z1984,Z1984⟩,⟨(R u117 Z2834 117),(R (R Z6398 u64 64) u128 128),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R (R Z279 u78 78) u102 102),(R Z4028 u78 78),Z7239,(R (R Z279 u78 78) u102 102)⟩,⟨Z1177,(R Z4779 u78 78),Z1177,Z1177⟩,⟨Z2252,Z5581,Z2252,Z2252⟩,⟨(R u57 (R u27 Z3012 27) 57),Z6739,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z546,Z4238,(R (R Z7394 u64 64) u128 128),Z546⟩,⟨(R u27 Z1404 27),(R Z4897 u78 78),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2484,(R Z5807 u107 107),Z2484,Z2484⟩,⟨Z3355,Z6865,Z3355,Z3355⟩⟩,⟨⟨(R u15 Z729 15),(R Z4485 u102 102),Z7520,(R u15 Z729 15)⟩,⟨(R u65 Z1698 65),Z5192,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2703,Z6082,Z2703,Z2703⟩,⟨Z3627,Z6973,Z3627,Z3627⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3874,Z7145,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1067 117),Z4682,Z7800,(R u117 Z1067 117)⟩,⟨Z2042,Z5401,Z2042,Z2042⟩,⟨Z2901,Z6498,Z2901,Z2901⟩⟩,⟨⟨(R u4 Z341 4),Z4124,Z7280,(R u4 Z341 4)⟩,⟨(R u96 Z1213 96),(R (R Z4814 u78 78) u102 102),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u109 Z2325 109),(R (R Z5675 u102 102) u107 107),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3088,Z6764,Z3088,Z3088⟩⟩,⟨⟨(R u68 Z586 68),(R Z4277 u107 107),Z7428,(R u68 Z586 68)⟩,⟨(R u94 Z1479 94),Z5081,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z5846,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3465,Z6892,Z3465,Z3465⟩⟩,⟨⟨(R u65 Z840 65),(R Z4509 u102 102),Z7579,(R u65 Z840 65)⟩,⟨Z1787,Z5234,Z1787,Z1787⟩,⟨(R u53 Z2725 53),Z6170,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3683,Z7009,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z3930 u103 103),Z7179,(R u68 Z165 68)⟩,⟨(R u94 Z1113 94),Z4708,(R (R Z7826 u64 64) u128 128),(R u94 Z1113 94)⟩,⟨(R u57 Z2097 57),(R (R Z5523 u102 102) u107 107),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z2928 57),Z6646,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z379 68),Z4166,Z7303,(R u68 Z379 68)⟩,⟨(R u121 Z1280 121),(R (R Z4846 u78 78) u102 102),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u106 Z2386 106),(R Z5700 u102 102),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R (R Z3180 u30 30) u64 64),Z6787,(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨Z659,Z4308,Z7464,Z659⟩,⟨Z1553,(R Z5133 u102 102),Z1553,Z1553⟩,⟨Z2608,Z5865,Z2608,Z2608⟩,⟨Z3539,Z6914,Z3539,Z3539⟩⟩,⟨⟨Z914,(R Z4541 u103 103),(R (R Z7632 u64 64) u128 128),Z914⟩,⟨(R u4 Z1837 4),(R Z5279 u107 107),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2751 117),Z6246,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3756,Z7037,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3799,Z7068,(R u65 Z24 65)⟩,⟨(R u4 Z984 4),(R Z4609 u107 107),(R (R Z7704 u64 64) u128 128),(R u4 Z984 4)⟩,⟨Z1935,Z5310,Z1935,Z1935⟩,⟨Z2806,Z6338,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4005 u78 78) u103 103),Z7206,(R u65 Z213 65)⟩,⟨Z1158,(R Z4763 u78 78),Z1158,Z1158⟩,⟨Z2198,(R Z5558 u107 107),Z2198,Z2198⟩,⟨(R u121 Z2977 121),Z6718,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u106 Z470 106),(R Z4205 u102 102),Z7366,(R u106 Z470 106)⟩,⟨(R u27 Z1347 27),(R Z4885 u78 78),(R u27 Z1347 27),(R u27 Z1347 27)⟩,⟨Z2463,(R Z5747 u103 103),Z2463,Z2463⟩,⟨Z3317,(R (R Z6828 u64 64) u128 128),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z716 15),Z4413,Z7490,(R u15 Z716 15)⟩,⟨(R u96 Z1638 96),Z5176,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2667,Z6018,Z2667,Z2667⟩,⟨Z3583,Z6943,Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3837,Z7112,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1027 53),Z4664,Z7783,(R u53 Z1027 53)⟩,⟨Z1998,(R Z5362 u102 102),Z1998,Z1998⟩,⟨(R u117 Z2847 117),Z6425,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u15 Z296 15),(R Z4036 u78 78),(R (R Z7247 u64 64) u128 128),(R u15 Z296 15)⟩,⟨Z1181,(R Z4783 u78 78),Z1181,Z1181⟩,⟨(R Z2266 u42 42),Z5585,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u121 Z3026 121),Z6744,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u4 Z555 4),Z4248,Z7399,(R u4 Z555 4)⟩,⟨Z1436,(R Z4901 u78 78),Z1436,Z1436⟩,⟨Z2491,(R Z5813 u107 107),Z2491,Z2491⟩,⟨Z3375,Z6871,Z3375,Z3375⟩⟩,⟨⟨(R u15 Z759 15),(R Z4490 u102 102),(R (R Z7545 u64 64) u128 128),(R u15 Z759 15)⟩,⟨(R Z1734 u42 42),Z5201,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2707,Z6106,Z2707,Z2707⟩,⟨Z3644,Z6980,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3878,(R (R Z7157 u64 64) u128 128),(R u4 Z149 4)⟩,⟨Z1082,Z4688,Z7806,Z1082⟩,⟨Z2052,Z5405,Z2052,Z2052⟩,⟨Z2908,Z6518,Z2908,Z2908⟩⟩,⟨⟨(R u4 Z351 4),Z4133,Z7287,(R u4 Z351 4)⟩,⟨Z1224,(R Z4820 u78 78),Z1224,Z1224⟩,⟨(R (R u109 (R Z2344 u105 105) 109) u125 125),(R (R Z5679 u102 102) u107 107),(R (R u109 (R Z2344 u105 105) 109) u125 125),(R (R u109 (R Z2344 u105 105) 109) u125 125)⟩,⟨Z3098,Z6770,Z3098,Z3098⟩⟩,⟨⟨(R u68 Z592 68),Z4290,Z7437,(R u68 Z592 68)⟩,⟨Z1487,Z5087,Z1487,Z1487⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5850,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3472,Z6899,Z3472,Z3472⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4520 u103 103) u107 107),Z7586,(R u65 Z851 65)⟩,⟨(R Z1815 u107 107),(R Z5253 u102 102),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u53 Z2732 53),Z6190,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3692,Z7018,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3970,Z7184,(R u68 Z169 68)⟩,⟨(R u94 Z1119 94),Z4717,(R (R Z7832 u64 64) u128 128),(R u94 Z1119 94)⟩,⟨(R u106 Z2175 106),(R Z5528 u102 102),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u121 Z2934 121),Z6662,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4172,Z7311,(R u1 Z392 1)⟩,⟨(R Z1310 u30 30),(R (R Z4852 u78 78) u103 103),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R u15 Z2408 15),(R (R Z5718 u103 103) u107 107),(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨(R u94 Z3204 94),Z6791,(R u94 Z3204 94),(R u94 Z3204 94)⟩⟩,⟨⟨Z667,(R Z4373 u102 102),Z7471,Z667⟩,⟨(R u15 Z1567 15),(R (R Z5139 u103 103) u107 107),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2613,Z5869,Z2613,Z2613⟩,⟨Z3546,Z6919,Z3546,Z3546⟩⟩,⟨⟨(R u27 Z922 27),(R Z4546 u103 103),Z7654,(R u27 Z922 27)⟩,⟨(R u68 Z1853 68),(R Z5283 u107 107),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2755 53),Z6270,(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3761,Z7044,Z3761,Z3761⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3778,(R (R Z7052 u64 64) u128 128),(R u1 Z9 1)⟩,⟨(R Z964 u91 91),(R Z4594 u107 107),(R (R Z7666 u64 64) u128 128),(R Z964 u91 91)⟩,⟨(R u68 Z1862 68),Z5295,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2760 53),(R (R Z6290 u64 64) u128 128),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z174 68),(R Z3984 u78 78),Z7190,(R u68 Z174 68)⟩,⟨Z1130,Z4726,Z7837,Z1130⟩,⟨(R u106 Z2181 106),(R Z5535 u103 103),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z2946,Z6678,Z2946,Z2946⟩⟩,⟨⟨(R u65 Z424 65),Z4180,Z7337,(R u65 Z424 65)⟩,⟨Z1317,(R (R Z4857 u78 78) u103 103),Z1317,Z1317⟩,⟨(R u15 Z2419 15),(R (R Z5723 u103 103) u107 107),(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨(R Z3234 u64 64),Z6802,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z678 u30 30),(R Z4387 u107 107),Z7476,(R Z678 u30 30)⟩,⟨(R u27 (R u15 Z1572 15) 27),(R Z5146 u103 103),(R u27 (R u15 Z1572 15) 27),(R u27 (R u15 Z1572 15) 27)⟩,⟨Z2645,Z5962,Z2645,Z2645⟩,⟨Z3566,Z6927,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3808,Z7076,(R u65 Z29 65)⟩,⟨(R u68 Z999 68),(R Z4616 u107 107),(R (R Z7722 u64 64) u128 128),(R u68 Z999 68)⟩,⟨Z1946,Z5335,Z1946,Z1946⟩,⟨(R u53 Z2817 53),Z6358,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z228,(R (R Z4016 u78 78) u107 107),Z7224,Z228⟩,⟨Z1164,(R Z4768 u78 78),Z1164,Z1164⟩,⟨Z2212,Z5571,Z2212,Z2212⟩,⟨Z2999,Z6728,Z2999,Z2999⟩⟩,⟨⟨(R u15 Z500 15),(R Z4217 u107 107),(R (R Z7382 u64 64) u128 128),(R u15 Z500 15)⟩,⟨(R u27 Z1365 27),(R Z4890 u78 78),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R Z2475 u64 64),(R Z5798 u107 107),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3335,Z6848,Z3335,Z3335⟩⟩,⟨⟨(R u15 Z721 15),(R (R Z4469 u102 102) u103 103),(R (R Z7500 u64 64) u128 128),(R u15 Z721 15)⟩,⟨(R u96 Z1649 96),Z5181,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2690,Z6038,Z2690,Z2690⟩,⟨Z3591,(R (R Z6958 u64 64) u128 128),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3860,Z7124,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1053 117),Z4670,(R (R Z7790 u64 64) u128 128),(R u117 Z1053 117)⟩,⟨Z2030,(R Z5371 u103 103),Z2030,Z2030⟩,⟨Z2882,Z6450,Z2882,Z2882⟩⟩,⟨⟨(R Z330 u103 103),(R Z4041 u78 78),Z7262,(R Z330 u103 103)⟩,⟨Z1198,(R Z4792 u78 78),Z1198,Z1198⟩,⟨(R u106 Z2281 106),(R (R Z5658 u102 102) u103 103),(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨Z3072,Z6749,Z3072,Z3072⟩⟩,⟨⟨(R u4 Z564 4),Z4258,Z7411,(R u4 Z564 4)⟩,⟨(R Z1469 u30 30),(R Z5064 u107 107),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2502,Z5839,Z2502,Z2502⟩,⟨Z3418,(R (R Z6880 u64 64) u128 128),Z3418,Z3418⟩⟩,⟨⟨(R Z784 u32 32),(R Z4497 u102 102),(R (R Z7566 u64 64) u128 128),(R Z784 u32 32)⟩,⟨(R Z1761 u102 102),(R Z5224 u103 103),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2715,Z6142,Z2715,Z2715⟩,⟨Z3672,Z7001,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3883,(R (R Z7169 u64 64) u128 128),(R u4 Z158 4)⟩,⟨Z1099,Z4697,Z7818,Z1099⟩,⟨Z2076,Z5412,Z2076,Z2076⟩,⟨(R u57 Z2916 57),Z6606,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4145 u103 103),(R (R Z7292 u64 64) u128 128),(R u68 Z366 68)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R Z4825 u78 78),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨Z2362,(R Z5692 u102 102),Z2362,Z2362⟩,⟨(R Z3103 u128 128),Z6777,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u109 Z644 109),Z4298,Z7456,(R u109 Z644 109)⟩,⟨(R u94 Z1531 94),Z5111,(R u94 Z1531 94),(R u94 Z1531 94)⟩,⟨Z2582,Z5858,Z2582,Z2582⟩,⟨Z3527,Z6904,Z3527,Z3527⟩⟩,⟨⟨Z882,(R Z4530 u103 103),Z7602,Z882⟩,⟨(R u4 Z1825 4),(R (R Z5259 u103 103) u107 107),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2740 117),Z6218,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3722,(R (R Z7026 u64 64) u128 128),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3784,Z7059,(R u1 Z15 1)⟩,⟨(R Z969 u91 91),(R Z4600 u107 107),(R (R Z7681 u64 64) u128 128),(R Z969 u91 91)⟩,⟨(R u53 Z1874 53),Z5302,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2780 117),Z6306,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u1 Z182 1),(R Z3993 u78 78),Z7196,(R u1 Z182 1)⟩,⟨Z1137,(R Z4751 u78 78),Z7843,Z1137⟩,⟨(R u106 (R Z2185 u105 105) 106),(R Z5540 u103 103),(R u106 (R Z2185 u105 105) 106),(R u106 (R Z2185 u105 105) 106)⟩,⟨(R u57 Z2951 57),(R (R Z6698 u64 64) u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z440,Z4185,Z7349,Z440⟩,⟨(R u94 Z1325 94),(R (R Z4871 u78 78) u107 107),(R u94 Z1325 94),(R u94 Z1325 94)⟩,⟨(R (R (R Z2452 u79 79) u103 103) u107 107),(R Z5734 u103 103),(R (R (R Z2452 u79 79) u103 103) u107 107),(R (R (R Z2452 u79 79) u103 103) u107 107)⟩,⟨Z3256,Z6810,Z3256,Z3256⟩⟩,⟨⟨(R u15 Z709 15),Z4398,Z7480,(R u15 Z709 15)⟩,⟨(R u96 Z1588 96),(R Z5160 u107 107),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2659,Z5978,Z2659,Z2659⟩,⟨Z3574,Z6933,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3827,(R (R Z7081 u64 64) u128 128),(R u65 Z33 65)⟩,⟨(R u68 Z1008 68),Z4649,(R (R Z7732 u64 64) u128 128),(R u68 Z1008 68)⟩,⟨Z1950,Z5339,Z1950,Z1950⟩,⟨(R u53 Z2821 53),Z6382,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z254,(R Z4024 u78 78),Z7232,Z254⟩,⟨Z1174,(R (R Z4775 u78 78) u107 107),Z1174,Z1174⟩,⟨Z2248,Z5577,Z2248,Z2248⟩,⟨(R u57 (R u27 Z3003 27) 57),Z6734,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R (R Z541 u79 79) u107 107),Z4230,Z7389,(R (R Z541 u79 79) u107 107)⟩,⟨(R u27 Z1396 27),(R Z4894 u78 78),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R Z2479 u64 64),(R Z5802 u107 107),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3351,Z6853,Z3351,Z3351⟩⟩,⟨⟨(R u15 Z725 15),(R (R Z4478 u102 102) u107 107),(R (R Z7511 u64 64) u128 128),(R u15 Z725 15)⟩,⟨Z1680,Z5188,Z1680,Z1680⟩,⟨Z2697,Z6074,Z2697,Z2697⟩,⟨Z3596,Z6968,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3866,Z7141,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1062 117),Z4677,(R (R Z7795 u64 64) u128 128),(R u117 Z1062 117)⟩,⟨Z2034,(R Z5388 u107 107),Z2034,Z2034⟩,⟨Z2895,(R (R Z6489 u64 64) u128 128),Z2895,Z2895⟩⟩,⟨⟨(R u4 Z335 4),(R Z4046 u78 78),Z7275,(R u4 Z335 4)⟩,⟨(R u96 Z1210 96),(R Z4796 u78 78),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2287,(R (R Z5662 u102 102) u103 103),Z2287,Z2287⟩,⟨Z3076,Z6760,Z3076,Z3076⟩⟩,⟨⟨(R u68 Z580 68),(R Z4269 u103 103),(R (R Z7422 u64 64) u128 128),(R u68 Z580 68)⟩,⟨Z1473,Z5072,Z1473,Z1473⟩,⟨(R Z2506 u128 128),Z5843,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3462,Z6885,Z3462,Z3462⟩⟩,⟨⟨(R u1 Z814 1),(R Z4505 u102 102),Z7575,(R u1 Z814 1)⟩,⟨Z1773,Z5231,Z1773,Z1773⟩,⟨(R u53 Z2721 53),Z6158,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3679,Z7006,Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z3894 u78 78),Z7175,(R u68 Z162 68)⟩,⟨Z1103,Z4704,Z7823,Z1103⟩,⟨(R (R Z2080 u102 102) u103 103),Z5416,(R (R Z2080 u102 102) u103 103),(R (R Z2080 u102 102) u103 103)⟩,⟨(R u57 Z2922 57),Z6634,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z373 68),Z4161,Z7298,(R u68 Z373 68)⟩,⟨(R u121 Z1270 121),(R (R Z4843 u78 78) u102 102),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u109 (R u106 Z2375 106) 109),(R Z5697 u102 102),(R u109 (R u106 Z2375 106) 109),(R u109 (R u106 Z2375 106) 109)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6782,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z654,Z4304,Z7461,Z654⟩,⟨(R u96 (R u94 Z1541 94) 96),(R (R Z5129 u102 102) u107 107),(R u96 (R u94 Z1541 94) 96),(R u96 (R u94 Z1541 94) 96)⟩,⟨Z2599,Z5862,Z2599,Z2599⟩,⟨Z3534,Z6910,Z3534,Z3534⟩⟩,⟨⟨Z908,(R Z4537 u103 103),(R (R Z7617 u64 64) u128 128),Z908⟩,⟨(R u4 Z1833 4),(R Z5264 u103 103),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2745 117),Z6234,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3729,(R (R Z7033 u64 64) u128 128),Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3791,Z7065,(R u65 Z21 65)⟩,⟨(R u4 Z978 4),(R Z4605 u107 107),Z7699,(R u4 Z978 4)⟩,⟨Z1929,Z5307,Z1929,Z1929⟩,⟨(R u117 Z2786 117),Z6326,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u65 Z207 65),(R (R Z4001 u78 78) u102 102),(R (R Z7201 u64 64) u128 128),(R u65 Z207 65)⟩,⟨Z1153,(R (R Z4759 u78 78) u107 107),(R (R Z7850 u64 64) u128 128),Z1153⟩,⟨Z2193,(R Z5555 u107 107),Z2193,Z2193⟩,⟨(R u121 Z2974 121),Z6713,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R Z464 u42 42),Z4190,Z7363,(R Z464 u42 42)⟩,⟨Z1338,(R (R Z4875 u78 78) u107 107),Z1338,Z1338⟩,⟨Z2458,(R Z5738 u103 103),Z2458,Z2458⟩,⟨(R (R Z3260 u125 125) u128 128),Z6820,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u15 Z713 15),Z4409,(R (R Z7485 u64 64) u128 128),(R u15 Z713 15)⟩,⟨(R u96 (R u94 Z1634 94) 96),Z5172,(R u96 (R u94 Z1634 94) 96),(R u96 (R u94 Z1634 94) 96)⟩,⟨Z2663,Z6006,Z2663,Z2663⟩,⟨Z3579,Z6940,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3831,Z7099,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1015 68),Z4657,Z7779,(R u68 Z1015 68)⟩,⟨Z1986,(R Z5357 u102 102),Z1986,Z1986⟩,⟨(R u117 Z2836 117),Z6406,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R (R Z280 u78 78) u102 102),(R Z4029 u78 78),Z7242,(R (R Z280 u78 78) u102 102)⟩,⟨Z1178,(R Z4780 u78 78),Z1178,Z1178⟩,⟨Z2259,Z5582,Z2259,Z2259⟩,⟨(R u57 Z3013 57),Z6741,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z548 4),Z4242,(R (R Z7396 u64 64) u128 128),(R u4 Z548 4)⟩,⟨(R Z1420 u32 32),(R Z4898 u78 78),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2485,(R Z5809 u107 107),Z2485,Z2485⟩,⟨Z3357,Z6866,Z3357,Z3357⟩⟩,⟨⟨(R u15 Z730 15),(R Z4486 u102 102),(R (R Z7521 u64 64) u128 128),(R u15 Z730 15)⟩,⟨(R Z1706 u105 105),Z5194,(R Z1706 u105 105),(R Z1706 u105 105)⟩,⟨Z2704,Z6090,Z2704,Z2704⟩,⟨Z3633,Z6976,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3875,Z7150,(R u4 Z145 4)⟩,⟨(R u117 Z1069 117),Z4683,(R (R Z7802 u64 64) u128 128),(R u117 Z1069 117)⟩,⟨Z2044,Z5402,Z2044,Z2044⟩,⟨Z2904,Z6506,Z2904,Z2904⟩⟩,⟨⟨(R u4 Z345 4),Z4125,(R (R Z7282 u64 64) u128 128),(R u4 Z345 4)⟩,⟨(R u96 Z1217 96),(R (R Z4815 u78 78) u103 103),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u109 Z2330 109),(R (R Z5676 u102 102) u107 107),(R u109 Z2330 109),(R u109 Z2330 109)⟩,⟨Z3092,Z6765,Z3092,Z3092⟩⟩,⟨⟨(R u68 Z587 68),Z4285,Z7430,(R u68 Z587 68)⟩,⟨(R u94 Z1481 94),Z5082,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z5847,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3467,Z6895,Z3467,Z3467⟩⟩,⟨⟨(R u65 Z843 65),(R Z4510 u102 102),Z7580,(R u65 Z843 65)⟩,⟨Z1789,(R (R Z5247 u102 102) u103 103),Z1789,Z1789⟩,⟨(R u53 Z2726 53),Z6174,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3684,Z7010,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z3938 u107 107),Z7181,(R u68 Z166 68)⟩,⟨Z1114,Z4713,Z7827,Z1114⟩,⟨(R u57 Z2099 57),(R Z5525 u102 102),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z2929 57),(R (R Z6650 u64 64) u128 128),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z384,Z4168,Z7304,Z384⟩,⟨(R Z1282 u91 91),(R (R Z4847 u78 78) u102 102),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2401,(R Z5702 u102 102),Z2401,Z2401⟩,⟨(R (R Z3181 u30 30) u64 64),Z6788,(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨Z661,Z4309,Z7466,Z661⟩,⟨(R u27 Z1564 27),(R Z5134 u102 102),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2609,Z5866,Z2609,Z2609⟩,⟨Z3540,(R (R Z6916 u64 64) u128 128),Z3540,Z3540⟩⟩,⟨⟨Z915,(R Z4542 u103 103),Z7639,Z915⟩,⟨(R u4 Z1838 4),(R Z5280 u107 107),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R (R u117 Z2752 117) u125 125),Z6250,(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩,⟨Z3758,Z7038,Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3801,Z7070,(R u65 Z25 65)⟩,⟨(R u4 Z986 4),(R Z4610 u107 107),(R (R Z7711 u64 64) u128 128),(R u4 Z986 4)⟩,⟨Z1937,Z5311,Z1937,Z1937⟩,⟨(R u53 Z2807 53),Z6342,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4006 u78 78) u103 103),(R (R Z7214 u64 64) u128 128),(R u65 Z214 65)⟩,⟨Z1160,(R Z4764 u78 78),Z1160,Z1160⟩,⟨Z2202,Z5567,Z2202,Z2202⟩,⟨(R u121 (R u106 Z2978 106) 121),Z6719,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u106 Z476 106),(R Z4206 u102 102),Z7367,(R u106 Z476 106)⟩,⟨(R u27 Z1349 27),(R Z4886 u78 78),(R u27 Z1349 27),(R u27 Z1349 27)⟩,⟨Z2465,(R Z5748 u103 103),Z2465,Z2465⟩,⟨Z3319,Z6830,Z3319,Z3319⟩⟩,⟨⟨(R u15 Z717 15),Z4414,Z7492,(R u15 Z717 15)⟩,⟨(R u96 Z1640 96),Z5177,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2668,Z6022,Z2668,Z2668⟩,⟨Z3585,(R (R Z6945 u64 64) u128 128),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3841,Z7114,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1032 53),Z4665,Z7784,(R u53 Z1032 53)⟩,⟨Z2000,(R Z5366 u103 103),Z2000,Z2000⟩,⟨Z2859,Z6426,Z2859,Z2859⟩⟩,⟨⟨(R u15 Z301 15),(R Z4037 u78 78),Z7258,(R u15 Z301 15)⟩,⟨Z1182,(R Z4785 u78 78),Z1182,Z1182⟩,⟨Z2267,Z5586,Z2267,Z2267⟩,⟨(R u121 Z3027 121),Z6745,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u4 Z557 4),Z4249,Z7400,(R u4 Z557 4)⟩,⟨(R u96 Z1438 96),(R Z4902 u78 78),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2493,(R Z5814 u107 107),Z2493,Z2493⟩,⟨Z3380,Z6872,Z3380,Z3380⟩⟩,⟨⟨(R u15 Z760 15),(R Z4492 u102 102),(R (R Z7551 u64 64) u128 128),(R u15 Z760 15)⟩,⟨(R Z1736 u42 42),Z5203,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2709,Z6110,Z2709,Z2709⟩,⟨Z3645,(R (R Z6981 u64 64) u128 128),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3879,Z7159,(R u4 Z150 4)⟩,⟨Z1088,Z4689,(R (R Z7807 u64 64) u128 128),Z1088⟩,⟨Z2053,Z5407,Z2053,Z2053⟩,⟨(R Z2909 u128 128),Z6526,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u4 Z352 4),Z4134,Z7288,(R u4 Z352 4)⟩,⟨(R u96 Z1226 96),(R Z4821 u78 78),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R (R u109 Z2345 109) u125 125),(R Z5687 u102 102),(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,⟨(R Z3099 u128 128),Z6773,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z595,Z4291,Z7438,Z595⟩,⟨(R Z1499 u125 125),(R Z5103 u102 102),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5851,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3481,(R (R Z6900 u64 64) u128 128),Z3481,Z3481⟩⟩,⟨⟨Z859,(R Z4525 u103 103),(R (R Z7587 u64 64) u128 128),Z859⟩,⟨(R (R Z1816 u103 103) u107 107),(R Z5254 u102 102),(R (R Z1816 u103 103) u107 107),(R (R Z1816 u103 103) u107 107)⟩,⟨(R u53 Z2735 53),Z6198,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3696,Z7019,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z3978 u78 78),Z7185,(R u68 Z170 68)⟩,⟨(R u94 Z1120 94),Z4718,Z7833,(R u94 Z1120 94)⟩,⟨(R u106 Z2176 106),(R Z5529 u102 102),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u121 Z2936 121),Z6666,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u1 Z402 1),Z4173,(R (R Z7319 u64 64) u128 128),(R u1 Z402 1)⟩,⟨(R Z1311 u30 30),(R (R Z4853 u78 78) u103 103),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2409,(R (R Z5719 u103 103) u107 107),Z2409,Z2409⟩,⟨(R (R Z3205 u125 125) u128 128),(R (R Z6792 u64 64) u128 128),(R (R Z3205 u125 125) u128 128),(R (R Z3205 u125 125) u128 128)⟩⟩,⟨⟨Z670,(R Z4374 u102 102),Z7472,Z670⟩,⟨Z1568,(R Z5141 u103 103),Z1568,Z1568⟩,⟨Z2623,Z5870,Z2623,Z2623⟩,⟨Z3547,Z6920,Z3547,Z3547⟩⟩,⟨⟨(R u27 Z935 27),(R Z4548 u103 103),Z7656,(R u27 Z935 27)⟩,⟨(R u68 Z1854 68),(R Z5284 u107 107),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2756 53),Z6274,(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3762,Z7046,Z3762,Z3762⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3780,Z7053,(R u1 Z11 1)⟩,⟨Z966,(R Z4596 u107 107),Z7669,Z966⟩,⟨(R u68 Z1863 68),Z5297,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2761 53),Z6294,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u1 Z176 1),(R Z3985 u78 78),Z7191,(R u1 Z176 1)⟩,⟨Z1132,Z4729,(R (R Z7839 u64 64) u128 128),Z1132⟩,⟨(R u106 Z2182 106),(R Z5537 u103 103),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u57 Z2947 57),Z6682,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4181,Z7340,(R u65 Z427 65)⟩,⟨(R u94 Z1319 94),(R (R Z4858 u78 78) u103 103),(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨(R u15 Z2420 15),(R (R Z5724 u103 103) u107 107),(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨(R Z3235 u64 64),(R (R Z6805 u64 64) u128 128),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u15 Z706 15),Z4393,Z7477,(R u15 Z706 15)⟩,⟨(R u15 Z1573 15),(R Z5147 u103 103),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2646,Z5966,Z2646,Z2646⟩,⟨Z3568,Z6928,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3809,Z7077,(R u65 Z30 65)⟩,⟨(R u68 Z1002 68),(R Z4617 u107 107),(R (R Z7726 u64 64) u128 128),(R u68 Z1002 68)⟩,⟨Z1947,Z5336,Z1947,Z1947⟩,⟨(R u53 Z2818 53),Z6366,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z248,(R Z4021 u78 78),Z7225,Z248⟩,⟨Z1165,(R Z4770 u78 78),Z1165,Z1165⟩,⟨Z2214,Z5572,Z2214,Z2214⟩,⟨(R u57 Z3000 57),(R (R Z6730 u64 64) u128 128),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u15 Z506 15),(R Z4218 u107 107),Z7384,(R u15 Z506 15)⟩,⟨(R u27 Z1366 27),(R Z4891 u78 78),(R u27 Z1366 27),(R u27 Z1366 27)⟩,⟨Z2476,(R Z5799 u107 107),Z2476,Z2476⟩,⟨Z3337,Z6850,Z3337,Z3337⟩⟩,⟨⟨(R u15 Z722 15),(R (R Z4470 u102 102) u103 103),Z7501,(R u15 Z722 15)⟩,⟨(R (R u96 Z1657 96) u128 128),Z5182,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2692,Z6042,Z2692,Z2692⟩,⟨Z3593,Z6962,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3861,(R (R Z7127 u64 64) u128 128),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1056 117),Z4672,Z7791,(R u117 Z1056 117)⟩,⟨Z2031,(R Z5383 u107 107),Z2031,Z2031⟩,⟨(R Z2883 u64 64),Z6469,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R (R Z332 u79 79) u103 103),(R Z4042 u78 78),(R (R Z7264 u64 64) u128 128),(R (R Z332 u79 79) u103 103)⟩,⟨(R Z1203 u32 32),(R Z4793 u78 78),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u106 Z2282 106),(R (R Z5659 u102 102) u103 103),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R Z3073 u64 64),Z6750,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u4 Z566 4),Z4260,Z7412,(R u4 Z566 4)⟩,⟨(R Z1470 u30 30),Z5066,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2503 u128 128),Z5840,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3455,(R (R Z6882 u64 64) u128 128),Z3455,Z3455⟩⟩,⟨⟨(R u96 Z803 96),(R Z4498 u102 102),Z7567,(R u96 Z803 96)⟩,⟨Z1765,(R Z5226 u107 107),Z1765,Z1765⟩,⟨Z2716,Z6146,Z2716,Z2716⟩,⟨Z3674,Z7003,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3884,(R (R Z7171 u64 64) u128 128),(R u68 Z159 68)⟩,⟨(R Z1100 u30 30),Z4699,Z7819,(R Z1100 u30 30)⟩,⟨(R (R Z2077 u102 102) u103 103),Z5413,(R (R Z2077 u102 102) u103 103),(R (R Z2077 u102 102) u103 103)⟩,⟨(R u57 Z2917 57),Z6622,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4146 u103 103),Z7294,(R u68 Z367 68)⟩,⟨(R u57 Z1242 57),(R (R (R Z4838 u78 78) u102 102) u103 103),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2363,(R Z5693 u102 102),Z2363,Z2363⟩,⟨(R Z3104 u128 128),(R (R Z6778 u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u109 Z645 109),Z4301,Z7457,(R u109 Z645 109)⟩,⟨(R u94 Z1533 94),Z5112,(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨Z2583,Z5859,Z2583,Z2583⟩,⟨Z3530,Z6905,Z3530,Z3530⟩⟩,⟨⟨Z887,(R Z4533 u103 103),Z7603,Z887⟩,⟨(R u4 Z1827 4),(R Z5261 u103 103),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2741 117),Z6222,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3724,Z7028,Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3786,Z7062,(R u1 Z16 1)⟩,⟨Z970,(R Z4601 u107 107),(R (R Z7684 u64 64) u128 128),Z970⟩,⟨(R u117 (R u109 Z1914 109) 117),Z5303,(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨(R u117 Z2781 117),Z6314,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u1 Z188 1),(R Z3994 u78 78),Z7197,(R u1 Z188 1)⟩,⟨Z1141,(R Z4754 u78 78),(R (R Z7845 u64 64) u128 128),Z1141⟩,⟨(R u106 (R Z2186 u105 105) 106),(R Z5541 u103 103),(R u106 (R Z2186 u105 105) 106),(R u106 (R Z2186 u105 105) 106)⟩,⟨(R u57 Z2953 57),Z6702,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z452,Z4186,Z7350,Z452⟩,⟨(R u94 Z1326 94),(R (R Z4872 u78 78) u107 107),(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨Z2454,(R Z5735 u103 103),Z2454,Z2454⟩,⟨Z3257,Z6816,Z3257,Z3257⟩⟩,⟨⟨(R u15 Z710 15),Z4402,(R (R Z7482 u64 64) u128 128),(R u15 Z710 15)⟩,⟨Z1594,(R Z5161 u107 107),Z1594,Z1594⟩,⟨Z2660,Z5986,Z2660,Z2660⟩,⟨Z3575,Z6934,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3828,Z7082,(R u65 Z34 65)⟩,⟨(R u68 Z1010 68),Z4650,Z7772,(R u68 Z1010 68)⟩,⟨Z1978,(R (R Z5352 u102 102) u103 103),Z1978,Z1978⟩,⟨(R u53 Z2822 53),Z6390,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R Z275 u78 78),(R Z4025 u78 78),Z7235,(R Z275 u78 78)⟩,⟨Z1175,(R Z4777 u78 78),Z1175,Z1175⟩,⟨Z2249,Z5579,Z2249,Z2249⟩,⟨(R u57 Z3010 57),Z6736,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R (R (R Z544 u79 79) u91 91) u107 107),Z4234,(R (R Z7391 u64 64) u128 128),(R (R (R Z544 u79 79) u91 91) u107 107)⟩,⟨(R u27 Z1398 27),(R Z4895 u78 78),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2481,(R Z5803 u107 107),Z2481,Z2481⟩,⟨Z3352,(R (R Z6855 u64 64) u128 128),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4479 u102 102) u107 107),Z7516,(R u15 Z726 15)⟩,⟨(R u65 Z1689 65),Z5189,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2700,Z6077,Z2700,Z2700⟩,⟨Z3613,Z6969,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3868,Z7142,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1064 117),Z4678,(R (R Z7796 u64 64) u128 128),(R u117 Z1064 117)⟩,⟨Z2038,Z5399,Z2038,Z2038⟩,⟨Z2897,(R (R Z6490 u64 64) u128 128),Z2897,Z2897⟩⟩,⟨⟨(R u4 Z339 4),(R Z4048 u78 78),(R (R Z7277 u64 64) u128 128),(R u4 Z339 4)⟩,⟨Z1211,(R Z4797 u78 78),Z1211,Z1211⟩,⟨(R Z2293 u107 107),(R (R Z5673 u102 102) u107 107),(R Z2293 u107 107),(R Z2293 u107 107)⟩,⟨Z3086,Z6761,Z3086,Z3086⟩⟩,⟨⟨(R u68 Z581 68),(R Z4270 u103 103),Z7423,(R u68 Z581 68)⟩,⟨(R u94 Z1475 94),(R Z5076 u102 102),(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5844,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3463,Z6886,Z3463,Z3463⟩⟩,⟨⟨(R u1 Z823 1),(R Z4506 u102 102),Z7576,(R u1 Z823 1)⟩,⟨Z1776,Z5232,Z1776,Z1776⟩,⟨(R u53 Z2722 53),Z6162,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3680,Z7007,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3907,Z7176,(R u68 Z163 68)⟩,⟨(R u94 Z1107 94),Z4705,Z7824,(R u94 Z1107 94)⟩,⟨(R Z2081 u103 103),Z5417,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R u57 Z2926 57),Z6638,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z377 68),Z4162,Z7301,(R u68 Z377 68)⟩,⟨(R u121 Z1271 121),(R (R Z4844 u78 78) u102 102),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u109 Z2377 109),(R Z5698 u102 102),(R u109 Z2377 109),(R u109 Z2377 109)⟩,⟨Z3158,Z6784,Z3158,Z3158⟩⟩,⟨⟨Z656,Z4305,Z7462,Z656⟩,⟨(R u94 Z1544 94),(R Z5131 u102 102),(R u94 Z1544 94),(R u94 Z1544 94)⟩,⟨Z2602,Z5863,Z2602,Z2602⟩,⟨Z3536,Z6912,Z3536,Z3536⟩⟩,⟨⟨Z911,(R Z4538 u103 103),(R (R Z7626 u64 64) u128 128),Z911⟩,⟨(R u4 Z1834 4),(R Z5266 u103 103),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2747 117),Z6238,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3730,(R (R Z7035 u64 64) u128 128),Z3730,Z3730⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3792,Z7066,(R u65 Z22 65)⟩,⟨(R u4 Z980 4),(R Z4606 u107 107),Z7701,(R u4 Z980 4)⟩,⟨Z1931,Z5308,Z1931,Z1931⟩,⟨(R u117 Z2788 117),Z6330,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u65 Z208 65),(R (R Z4002 u78 78) u102 102),Z7202,(R u65 Z208 65)⟩,⟨Z1155,(R Z4761 u78 78),(R (R Z7851 u64 64) u128 128),Z1155⟩,⟨Z2194,(R Z5556 u107 107),Z2194,Z2194⟩,⟨(R u121 (R u106 Z2975 106) 121),Z6715,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R Z466 u42 42),Z4198,Z7364,(R Z466 u42 42)⟩,⟨(R u27 Z1343 27),(R Z4883 u78 78),(R u27 Z1343 27),(R u27 Z1343 27)⟩,⟨Z2459,(R Z5743 u103 103),Z2459,Z2459⟩,⟨(R (R Z3261 u125 125) u128 128),Z6823,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u15 Z714 15),Z4410,(R (R Z7487 u64 64) u128 128),(R u15 Z714 15)⟩,⟨(R u96 (R u94 Z1635 94) 96),Z5174,(R u96 (R u94 Z1635 94) 96),(R u96 (R u94 Z1635 94) 96)⟩,⟨Z2665,Z6010,Z2665,Z2665⟩,⟨Z3581,Z6941,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3833,(R (R Z7106 u64 64) u128 128),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1016 68),Z4658,(R (R Z7781 u64 64) u128 128),(R u68 Z1016 68)⟩,⟨Z1990,(R Z5359 u102 102),Z1990,Z1990⟩,⟨(R u117 Z2843 117),Z6414,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z281,(R Z4032 u78 78),Z7243,Z281⟩,⟨Z1179,(R Z4781 u78 78),Z1179,Z1179⟩,⟨Z2261,Z5583,Z2261,Z2261⟩,⟨(R u57 (R u27 Z3014 27) 57),Z6742,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u4 Z551 4),Z4245,(R (R Z7397 u64 64) u128 128),(R u4 Z551 4)⟩,⟨(R u96 Z1433 96),(R Z4899 u78 78),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2487,(R Z5811 u107 107),Z2487,Z2487⟩,⟨Z3359,(R (R Z6868 u64 64) u128 128),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z731 15),(R Z4487 u102 102),Z7535,(R u15 Z731 15)⟩,⟨Z1712,(R Z5196 u102 102),Z1712,Z1712⟩,⟨Z2705,(R (R Z6098 u64 64) u128 128),Z2705,Z2705⟩,⟨Z3635,Z6978,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3876,(R (R Z7151 u64 64) u128 128),(R u4 Z146 4)⟩,⟨Z1070,Z4685,Z7803,Z1070⟩,⟨Z2045,Z5403,Z2045,Z2045⟩,⟨(R Z2906 u128 128),Z6510,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u4 Z346 4),Z4126,Z7284,(R u4 Z346 4)⟩,⟨Z1221,(R (R Z4817 u78 78) u107 107),Z1221,Z1221⟩,⟨(R u109 Z2336 109),(R (R Z5677 u102 102) u107 107),(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨Z3093,Z6767,Z3093,Z3093⟩⟩,⟨⟨(R u68 Z589 68),Z4286,(R (R Z7433 u64 64) u128 128),(R u68 Z589 68)⟩,⟨Z1484,Z5084,Z1484,Z1484⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5848,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3470,Z6897,Z3470,Z3470⟩⟩,⟨⟨(R u65 Z845 65),(R Z4512 u102 102),Z7582,(R u65 Z845 65)⟩,⟨(R (R Z1813 u103 103) u107 107),(R (R Z5249 u102 102) u107 107),(R (R Z1813 u103 103) u107 107),(R (R Z1813 u103 103) u107 107)⟩,⟨(R u53 Z2728 53),Z6178,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3686,Z7013,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3947,Z7182,(R u68 Z167 68)⟩,⟨Z1115,Z4714,(R (R Z7829 u64 64) u128 128),Z1115⟩,⟨(R u106 Z2173 106),(R Z5526 u102 102),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u121 Z2930 121),Z6654,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z387,Z4169,Z7305,Z387⟩,⟨Z1288,(R (R Z4848 u78 78) u102 102),Z1288,Z1288⟩,⟨Z2406,(R Z5703 u102 102),Z2406,Z2406⟩,⟨(R (R Z3182 u30 30) u64 64),Z6789,(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨Z663,Z4310,Z7468,Z663⟩,⟨(R u27 (R u15 Z1565 15) 27),(R Z5136 u102 102),(R u27 (R u15 Z1565 15) 27),(R u27 (R u15 Z1565 15) 27)⟩,⟨Z2610,Z5867,Z2610,Z2610⟩,⟨Z3542,Z6917,Z3542,Z3542⟩⟩,⟨⟨Z916,(R Z4544 u103 103),Z7641,Z916⟩,⟨(R u68 Z1848 68),(R Z5281 u107 107),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2753,Z6258,Z2753,Z2753⟩,⟨Z3759,Z7039,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3803,Z7071,(R u65 Z26 65)⟩,⟨(R u4 Z987 4),(R Z4612 u107 107),Z7714,(R u4 Z987 4)⟩,⟨Z1939,Z5312,Z1939,Z1939⟩,⟨(R u53 Z2808 53),(R (R Z6346 u64 64) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z4008 u78 78) u103 103),Z7218,(R u65 Z218 65)⟩,⟨Z1161,(R Z4765 u78 78),Z1161,Z1161⟩,⟨Z2204,Z5568,Z2204,Z2204⟩,⟨(R u121 (R u106 Z2980 106) 121),Z6722,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u106 Z482 106),(R Z4209 u103 103),Z7368,(R u106 Z482 106)⟩,⟨(R u27 Z1358 27),(R Z4887 u78 78),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨Z2467,(R Z5749 u103 103),Z2467,Z2467⟩,⟨Z3325,Z6835,Z3325,Z3325⟩⟩,⟨⟨(R u15 Z718 15),Z4416,Z7494,(R u15 Z718 15)⟩,⟨(R u96 (R u94 Z1643 94) 96),Z5178,(R u96 (R u94 Z1643 94) 96),(R u96 (R u94 Z1643 94) 96)⟩,⟨Z2671,(R (R Z6026 u64 64) u128 128),Z2671,Z2671⟩,⟨Z3586,Z6946,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3854,(R (R Z7117 u64 64) u128 128),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1038 53),Z4666,(R (R Z7786 u64 64) u128 128),(R u53 Z1038 53)⟩,⟨Z2001,(R Z5367 u103 103),Z2001,Z2001⟩,⟨Z2878,Z6430,Z2878,Z2878⟩⟩,⟨⟨Z304,(R Z4038 u78 78),Z7259,Z304⟩,⟨Z1185,(R (R Z4787 u78 78) u102 102),Z1185,Z1185⟩,⟨(R Z2268 u42 42),(R (R (R Z5654 u102 102) u103 103) u107 107),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u121 Z3036 121),Z6746,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u4 Z560 4),Z4250,Z7405,(R u4 Z560 4)⟩,⟨(R u96 Z1439 96),(R Z4903 u78 78),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2495,(R Z5815 u107 107),Z2495,Z2495⟩,⟨Z3382,(R (R Z6873 u64 64) u128 128),Z3382,Z3382⟩⟩,⟨⟨(R u15 Z762 15),(R Z4493 u102 102),Z7554,(R u15 Z762 15)⟩,⟨(R Z1738 u42 42),Z5205,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2710,Z6114,Z2710,Z2710⟩,⟨Z3647,Z6983,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3880,(R (R Z7162 u64 64) u128 128),(R u4 Z151 4)⟩,⟨Z1092,Z4690,Z7810,Z1092⟩,⟨Z2055,Z5408,Z2055,Z2055⟩,⟨(R Z2910 u128 128),(R (R Z6530 u64 64) u128 128),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u4 Z353 4),Z4136,(R (R Z7289 u64 64) u128 128),(R u4 Z353 4)⟩,⟨(R u96 Z1228 96),(R Z4822 u78 78),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R (R u109 (R Z2346 u105 105) 109) u125 125),(R Z5689 u102 102),(R (R u109 (R Z2346 u105 105) 109) u125 125),(R (R u109 (R Z2346 u105 105) 109) u125 125)⟩,⟨(R Z3100 u128 128),Z6774,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z599,Z4293,Z7439,Z599⟩,⟨(R u96 (R u94 Z1527 94) 96),Z5108,(R u96 (R u94 Z1527 94) 96),(R u96 (R u94 Z1527 94) 96)⟩,⟨Z2560,Z5852,Z2560,Z2560⟩,⟨Z3489,Z6901,Z3489,Z3489⟩⟩,⟨⟨Z864,(R Z4526 u103 103),Z7597,Z864⟩,⟨(R (R Z1817 u103 103) u107 107),(R Z5255 u102 102),(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨(R u53 Z2736 53),Z6206,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3718,(R (R Z7021 u64 64) u128 128),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z3980 u78 78),(R (R Z7187 u64 64) u128 128),(R u68 Z171 68)⟩,⟨(R u94 Z1122 94),Z4721,Z7834,(R u94 Z1122 94)⟩,⟨(R u106 Z2177 106),(R Z5530 u102 102),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u121 Z2938 121),(R (R Z6669 u64 64) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4174,Z7323,(R u65 Z415 65)⟩,⟨Z1312,(R (R Z4854 u78 78) u103 103),Z1312,Z1312⟩,⟨(R u15 Z2410 15),(R (R Z5720 u103 103) u107 107),(R u15 Z2410 15),(R u15 Z2410 15)⟩,⟨Z3211,Z6793,Z3211,Z3211⟩⟩,⟨⟨(R Z675 u30 30),(R Z4377 u103 103),(R (R Z7473 u64 64) u128 128),(R Z675 u30 30)⟩,⟨(R u15 Z1569 15),(R Z5142 u103 103),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2634,Z5871,Z2634,Z2634⟩,⟨Z3548,Z6921,Z3548,Z3548⟩⟩,⟨⟨Z940,(R Z4549 u103 103),Z7657,Z940⟩,⟨(R u68 Z1857 68),Z5292,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2757 53),Z6278,(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3763,Z7047,Z3763,Z3763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3782,Z7056,(R u1 Z12 1)⟩,⟨(R Z967 u91 91),(R Z4597 u107 107),(R (R Z7672 u64 64) u128 128),(R Z967 u91 91)⟩,⟨(R u68 Z1864 68),Z5298,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2762 53),Z6298,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u1 Z180 1),(R Z3986 u78 78),Z7193,(R u1 Z180 1)⟩,⟨Z1134,Z4730,(R (R Z7841 u64 64) u128 128),Z1134⟩,⟨(R u106 (R Z2183 u105 105) 106),(R Z5538 u103 103),(R u106 (R Z2183 u105 105) 106),(R u106 (R Z2183 u105 105) 106)⟩,⟨(R u57 Z2948 57),(R (R Z6686 u64 64) u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4182,(R (R Z7342 u64 64) u128 128),(R u65 Z430 65)⟩,⟨(R u94 Z1320 94),(R (R Z4869 u78 78) u107 107),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨(R u15 Z2421 15),(R Z5732 u103 103),(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨Z3237,Z6806,Z3237,Z3237⟩⟩,⟨⟨(R u15 Z707 15),Z4394,(R (R Z7478 u64 64) u128 128),(R u15 Z707 15)⟩,⟨(R u96 Z1581 96),(R Z5158 u107 107),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2648,Z5970,Z2648,Z2648⟩,⟨Z3570,Z6929,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3823,Z7079,(R u65 Z31 65)⟩,⟨(R u68 Z1004 68),(R Z4618 u107 107),(R (R Z7729 u64 64) u128 128),(R u68 Z1004 68)⟩,⟨Z1948,Z5337,Z1948,Z1948⟩,⟨(R u53 Z2819 53),Z6370,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z249,(R Z4022 u78 78),(R (R Z7226 u64 64) u128 128),Z249⟩,⟨Z1169,(R (R Z4772 u78 78) u102 102),Z1169,Z1169⟩,⟨Z2215,Z5575,Z2215,Z2215⟩,⟨(R u57 Z3001 57),Z6732,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u27 (R u15 Z512 15) 27),(R Z4220 u107 107),Z7385,(R u27 (R u15 Z512 15) 27)⟩,⟨(R u27 Z1367 27),(R Z4892 u78 78),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R Z2477 u64 64),(R Z5800 u107 107),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3339,Z6851,Z3339,Z3339⟩⟩,⟨⟨(R u15 Z723 15),(R (R Z4472 u102 102) u103 103),Z7508,(R u15 Z723 15)⟩,⟨(R u1 Z1663 1),Z5186,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2693,Z6046,Z2693,Z2693⟩,⟨Z3594,Z6965,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3862,Z7139,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1058 117),Z4673,Z7792,(R u117 Z1058 117)⟩,⟨Z2032,(R Z5386 u107 107),Z2032,Z2032⟩,⟨Z2891,Z6470,Z2891,Z2891⟩⟩,⟨⟨(R (R Z333 u79 79) u103 103),(R Z4043 u78 78),Z7272,(R (R Z333 u79 79) u103 103)⟩,⟨(R Z1207 u32 32),(R Z4794 u78 78),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u106 Z2284 106),(R (R Z5660 u102 102) u103 103),(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R Z3074 u64 64),Z6751,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4265 u102 102),Z7414,(R u68 Z574 68)⟩,⟨(R Z1471 u30 30),Z5067,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R Z2504 u128 128),Z5841,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3456,(R (R Z6883 u64 64) u128 128),Z3456,Z3456⟩⟩,⟨⟨(R u96 Z804 96),(R Z4501 u102 102),Z7569,(R u96 Z804 96)⟩,⟨Z1770,Z5228,Z1770,Z1770⟩,⟨Z2717,Z6150,Z2717,Z2717⟩,⟨Z3675,Z7004,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3885,(R (R Z7172 u64 64) u128 128),(R u68 Z160 68)⟩,⟨(R Z1101 u30 30),Z4701,Z7821,(R Z1101 u30 30)⟩,⟨(R (R Z2078 u102 102) u103 103),Z5414,(R (R Z2078 u102 102) u103 103),(R (R Z2078 u102 102) u103 103)⟩,⟨(R u57 Z2918 57),(R (R Z6626 u64 64) u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4153 u107 107),Z7295,(R u68 Z371 68)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R (R (R Z4840 u78 78) u102 102) u107 107),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z2364,(R Z5694 u102 102),Z2364,Z2364⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6779,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4302,Z7458,(R (R Z646 u78 78) u79 79)⟩,⟨(R u96 (R u94 Z1537 94) 96),Z5114,(R u96 (R u94 Z1537 94) 96),(R u96 (R u94 Z1537 94) 96)⟩,⟨Z2585,Z5860,Z2585,Z2585⟩,⟨Z3531,Z6906,Z3531,Z3531⟩⟩,⟨⟨Z888,(R Z4534 u103 103),(R (R Z7604 u64 64) u128 128),Z888⟩,⟨(R u4 Z1828 4),(R Z5262 u103 103),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2742 117),Z6226,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3726,(R (R Z7030 u64 64) u128 128),Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3787,Z7063,(R u1 Z18 1)⟩,⟨(R u4 Z973 4),(R Z4602 u107 107),(R (R Z7686 u64 64) u128 128),(R u4 Z973 4)⟩,⟨(R u117 (R u109 Z1917 109) 117),Z5305,(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨(R u117 Z2783 117),Z6318,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u65 Z202 65),(R Z3995 u78 78),Z7198,(R u65 Z202 65)⟩,⟨Z1146,(R (R Z4756 u78 78) u102 102),(R (R Z7847 u64 64) u128 128),Z1146⟩,⟨(R u106 (R Z2187 u105 105) 106),(R Z5552 u107 107),(R u106 (R Z2187 u105 105) 106),(R u106 (R Z2187 u105 105) 106)⟩,⟨(R u57 Z2955 57),(R (R Z6706 u64 64) u128 128),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z461,Z4188,(R (R Z7352 u64 64) u128 128),Z461⟩,⟨Z1328,(R (R Z4873 u78 78) u107 107),Z1328,Z1328⟩,⟨Z2455,(R Z5736 u103 103),Z2455,Z2455⟩,⟨(R (R Z3258 u125 125) u128 128),(R (R Z6817 u64 64) u128 128),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u15 Z711 15),Z4405,Z7483,(R u15 Z711 15)⟩,⟨(R (R Z1605 u79 79) u91 91),(R Z5162 u107 107),(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨Z2661,Z5994,Z2661,Z2661⟩,⟨Z3577,Z6935,Z3577,Z3577⟩⟩⟩,⟨⟨⟨Z35,Z3829,(R (R Z7094 u64 64) u128 128),Z35⟩,⟨(R u68 Z1012 68),Z4652,Z7773,(R u68 Z1012 68)⟩,⟨Z1982,(R (R Z5354 u102 102) u107 107),Z1982,Z1982⟩,⟨(R u117 Z2833 117),Z6394,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R (R Z276 u78 78) u102 102),(R Z4026 u78 78),(R (R Z7237 u64 64) u128 128),(R (R Z276 u78 78) u102 102)⟩,⟨Z1176,(R Z4778 u78 78),Z1176,Z1176⟩,⟨Z2250,Z5580,Z2250,Z2250⟩,⟨(R u57 Z3011 57),Z6737,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R (R (R Z545 u79 79) u91 91) u107 107),Z4237,Z7392,(R (R (R Z545 u79 79) u91 91) u107 107)⟩,⟨(R u27 Z1403 27),(R Z4896 u78 78),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2482,(R Z5804 u107 107),Z2482,Z2482⟩,⟨Z3353,(R (R Z6862 u64 64) u128 128),Z3353,Z3353⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4480 u102 102) u107 107),Z7518,(R u15 Z728 15)⟩,⟨(R u65 Z1692 65),Z5191,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2701,Z6078,Z2701,Z2701⟩,⟨Z3620,(R (R Z6970 u64 64) u128 128),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3873,(R (R Z7144 u64 64) u128 128),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1065 117),Z4681,Z7797,(R u117 Z1065 117)⟩,⟨Z2040,Z5400,Z2040,Z2040⟩,⟨Z2898,(R (R Z6491 u64 64) u128 128),Z2898,Z2898⟩⟩,⟨⟨(R u4 Z340 4),Z4122,Z7279,(R u4 Z340 4)⟩,⟨Z1212,(R Z4798 u78 78),Z1212,Z1212⟩,⟨(R u109 Z2323 109),(R (R Z5674 u102 102) u107 107),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3087,(R (R Z6763 u64 64) u128 128),Z3087,Z3087⟩⟩,⟨⟨(R u68 Z583 68),(R Z4272 u103 103),Z7425,(R u68 Z583 68)⟩,⟨(R u94 Z1476 94),(R Z5079 u107 107),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5845,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3464,Z6888,Z3464,Z3464⟩⟩,⟨⟨Z833,(R Z4508 u102 102),(R (R Z7577 u64 64) u128 128),Z833⟩,⟨Z1782,Z5233,Z1782,Z1782⟩,⟨(R u53 Z2724 53),(R (R Z6166 u64 64) u128 128),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3682,(R (R Z7008 u64 64) u128 128),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3910,Z7177,(R u68 Z164 68)⟩,⟨(R u94 Z1110 94),Z4706,Z7825,(R u94 Z1110 94)⟩,⟨(R Z2082 u102 102),(R (R Z5521 u102 102) u103 103),(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R u57 Z2927 57),Z6642,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z378 68),Z4165,Z7302,(R u68 Z378 68)⟩,⟨(R u121 Z1279 121),(R (R Z4845 u78 78) u102 102),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u109 (R u106 Z2380 106) 109),(R Z5699 u102 102),(R u109 (R u106 Z2380 106) 109),(R u109 (R u106 Z2380 106) 109)⟩,⟨(R Z3179 u64 64),Z6786,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z657,Z4306,Z7463,Z657⟩,⟨(R u94 (R Z1551 u78 78) 94),(R Z5132 u102 102),(R u94 (R Z1551 u78 78) 94),(R u94 (R Z1551 u78 78) 94)⟩,⟨Z2607,Z5864,Z2607,Z2607⟩,⟨Z3538,Z6913,Z3538,Z3538⟩⟩,⟨⟨Z913,(R Z4540 u103 103),(R (R Z7629 u64 64) u128 128),Z913⟩,⟨(R u4 Z1836 4),(R Z5278 u107 107),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2748 117),Z6242,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3732,(R (R Z7036 u64 64) u128 128),Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3797,(R (R Z7067 u64 64) u128 128),(R u65 Z23 65)⟩,⟨(R u4 Z982 4),(R Z4608 u107 107),Z7702,(R u4 Z982 4)⟩,⟨Z1933,Z5309,Z1933,Z1933⟩,⟨(R Z2805 u102 102),Z6334,(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z4004 u78 78) u102 102),Z7203,(R u65 Z212 65)⟩,⟨Z1157,(R Z4762 u78 78),(R (R Z7852 u64 64) u128 128),Z1157⟩,⟨Z2196,(R Z5557 u107 107),Z2196,Z2196⟩,⟨(R u121 Z2976 121),Z6716,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z469,Z4200,Z7365,Z469⟩,⟨(R u27 Z1346 27),(R Z4884 u78 78),(R u27 Z1346 27),(R u27 Z1346 27)⟩,⟨Z2461,(R Z5745 u103 103),Z2461,Z2461⟩,⟨(R Z3263 u125 125),Z6825,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u15 Z715 15),Z4412,(R (R Z7488 u64 64) u128 128),(R u15 Z715 15)⟩,⟨(R u96 Z1637 96),Z5175,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2666,Z6014,Z2666,Z2666⟩,⟨Z3582,Z6942,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3835,Z7109,(R u4 (R u1 Z39 1) 4)⟩,⟨Z1023,Z4662,Z7782,Z1023⟩,⟨Z1995,(R Z5360 u102 102),Z1995,Z1995⟩,⟨(R u117 Z2845 117),Z6422,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u15 Z290 15),(R Z4033 u78 78),Z7244,(R u15 Z290 15)⟩,⟨Z1180,(R Z4782 u78 78),Z1180,Z1180⟩,⟨(R Z2264 u42 42),Z5584,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z6743,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u4 Z554 4),Z4246,Z7398,(R u4 Z554 4)⟩,⟨Z1435,(R Z4900 u78 78),Z1435,Z1435⟩,⟨Z2489,(R Z5812 u107 107),Z2489,Z2489⟩,⟨Z3373,Z6870,Z3373,Z3373⟩⟩,⟨⟨Z758,(R Z4489 u102 102),(R (R Z7538 u64 64) u128 128),Z758⟩,⟨Z1724,(R Z5197 u103 103),Z1724,Z1724⟩,⟨Z2706,Z6102,Z2706,Z2706⟩,⟨Z3641,Z6979,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3877,Z7154,(R u4 Z147 4)⟩,⟨Z1076,Z4686,Z7805,Z1076⟩,⟨Z2047,Z5404,Z2047,Z2047⟩,⟨(R Z2907 u128 128),Z6514,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u4 Z347 4),Z4128,(R (R Z7286 u64 64) u128 128),(R u4 Z347 4)⟩,⟨(R u96 Z1223 96),(R Z4819 u78 78),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R (R u109 (R Z2342 u105 105) 109) u125 125),(R (R Z5678 u102 102) u107 107),(R (R u109 (R Z2342 u105 105) 109) u125 125),(R (R u109 (R Z2342 u105 105) 109) u125 125)⟩,⟨Z3094,Z6768,Z3094,Z3094⟩⟩,⟨⟨(R u68 Z590 68),Z4289,Z7435,(R u68 Z590 68)⟩,⟨Z1485,Z5085,Z1485,Z1485⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5849,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3471,Z6898,Z3471,Z3471⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4517 u103 103) u107 107),Z7584,(R u65 Z849 65)⟩,⟨(R Z1814 u103 103),(R Z5251 u102 102),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u53 Z2729 53),Z6182,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3691,(R (R Z7015 u64 64) u128 128),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3966,Z7183,(R u68 Z168 68)⟩,⟨(R u94 Z1116 94),Z4716,(R (R Z7831 u64 64) u128 128),(R u94 Z1116 94)⟩,⟨(R u106 Z2174 106),(R Z5527 u102 102),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u121 Z2932 121),Z6658,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4170,(R (R Z7306 u64 64) u128 128),(R u1 Z389 1)⟩,⟨Z1302,(R (R (R Z4850 u78 78) u103 103) u107 107),Z1302,Z1302⟩,⟨Z2407,(R Z5704 u102 102),Z2407,Z2407⟩,⟨(R Z3183 u30 30),Z6790,(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨Z665,Z4312,Z7470,Z665⟩,⟨(R u27 Z1566 27),(R Z5137 u102 102),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2611,Z5868,Z2611,Z2611⟩,⟨Z3543,Z6918,Z3543,Z3543⟩⟩,⟨⟨Z917,(R Z4545 u103 103),(R (R Z7642 u64 64) u128 128),Z917⟩,⟨(R u68 Z1851 68),(R Z5282 u107 107),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2754 53),Z6266,(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3760,Z7042,Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3805,Z7073,(R u65 Z27 65)⟩,⟨(R u4 Z989 4),(R Z4613 u107 107),(R (R Z7717 u64 64) u128 128),(R u4 Z989 4)⟩,⟨Z1942,(R Z5328 u102 102),Z1942,Z1942⟩,⟨(R u53 Z2809 53),Z6350,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z4013 u78 78) u107 107),Z7221,(R u65 Z219 65)⟩,⟨Z1162,(R Z4766 u78 78),Z1162,Z1162⟩,⟨Z2207,Z5569,Z2207,Z2207⟩,⟨(R u121 Z2981 121),Z6724,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4210 u103 103),(R (R Z7369 u64 64) u128 128),(R Z487 u78 78)⟩,⟨(R u27 Z1363 27),(R Z4888 u78 78),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2469,(R Z5796 u107 107),Z2469,Z2469⟩,⟨Z3331,Z6836,Z3331,Z3331⟩⟩,⟨⟨(R u15 Z719 15),Z4417,Z7495,(R u15 Z719 15)⟩,⟨(R u96 (R u94 Z1644 94) 96),Z5179,(R u96 (R u94 Z1644 94) 96),(R u96 (R u94 Z1644 94) 96)⟩,⟨Z2677,Z6030,Z2677,Z2677⟩,⟨Z3587,Z6953,Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3858,Z7119,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1041 53),Z4667,Z7787,(R u53 Z1041 53)⟩,⟨Z2002,(R Z5369 u103 103),Z2002,Z2002⟩,⟨(R Z2880 u64 64),Z6442,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R Z328 u79 79),(R Z4039 u78 78),Z7260,(R Z328 u79 79)⟩,⟨Z1186,(R (R Z4788 u78 78) u103 103),Z1186,Z1186⟩,⟨(R u106 Z2279 106),(R (R Z5656 u102 102) u103 103),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R (R Z3050 u91 91) u107 107),(R (R Z6747 u64 64) u128 128),(R (R Z3050 u91 91) u107 107),(R (R Z3050 u91 91) u107 107)⟩⟩,⟨⟨(R u4 Z561 4),Z4252,Z7407,(R u4 Z561 4)⟩,⟨(R Z1444 u91 91),Z5059,(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2498,(R Z5816 u107 107),Z2498,Z2498⟩,⟨Z3413,(R (R Z6877 u64 64) u128 128),Z3413,Z3413⟩⟩,⟨⟨(R u15 Z765 15),(R Z4494 u102 102),(R (R Z7556 u64 64) u128 128),(R u15 Z765 15)⟩,⟨Z1741,Z5207,Z1741,Z1741⟩,⟨Z2713,Z6126,Z2713,Z2713⟩,⟨Z3651,Z6990,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3881,(R (R Z7166 u64 64) u128 128),(R u4 Z152 4)⟩,⟨(R Z1097 u30 30),Z4692,(R (R Z7814 u64 64) u128 128),(R Z1097 u30 30)⟩,⟨Z2056,Z5409,Z2056,Z2056⟩,⟨(R Z2911 u128 128),Z6594,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4141 u102 102),Z7290,(R u68 Z361 68)⟩,⟨Z1231,(R Z4823 u78 78),Z1231,Z1231⟩,⟨(R (R u109 (R Z2347 u105 105) 109) u125 125),(R Z5690 u102 102),(R (R u109 (R Z2347 u105 105) 109) u125 125),(R (R u109 (R Z2347 u105 105) 109) u125 125)⟩,⟨(R Z3101 u128 128),Z6775,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u15 Z602 15),Z4294,(R (R Z7443 u64 64) u128 128),(R u15 Z602 15)⟩,⟨(R u96 (R u94 Z1528 94) 96),Z5109,(R u96 (R u94 Z1528 94) 96),(R u96 (R u94 Z1528 94) 96)⟩,⟨Z2576,Z5855,Z2576,Z2576⟩,⟨Z3495,Z6902,Z3495,Z3495⟩⟩,⟨⟨Z877,(R Z4528 u103 103),Z7599,Z877⟩,⟨Z1818,(R Z5256 u102 102),Z1818,Z1818⟩,⟨(R u117 Z2737 117),Z6210,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3719,Z7023,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z3981 u78 78),Z7188,(R u68 Z172 68)⟩,⟨Z1125,Z4722,Z7835,Z1125⟩,⟨(R u106 Z2178 106),(R Z5531 u102 102),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u121 Z2943 121),(R (R Z6670 u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4177,(R (R Z7331 u64 64) u128 128),(R u65 Z418 65)⟩,⟨(R Z1313 u30 30),(R (R Z4855 u78 78) u103 103),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R u15 Z2411 15),(R (R Z5721 u103 103) u107 107),(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨(R Z3232 u64 64),Z6795,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z676 u30 30),(R Z4378 u103 103),Z7474,(R Z676 u30 30)⟩,⟨(R u27 (R u15 Z1570 15) 27),(R Z5143 u103 103),(R u27 (R u15 Z1570 15) 27),(R u27 (R u15 Z1570 15) 27)⟩,⟨Z2635,Z5954,Z2635,Z2635⟩,⟨Z3550,Z6923,Z3550,Z3550⟩⟩,⟨⟨Z950,(R Z4550 u103 103),(R (R Z7659 u64 64) u128 128),Z950⟩,⟨(R u68 Z1859 68),Z5293,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2758 53),Z6282,(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3775,Z7049,Z3775,Z3775⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38758 ok38758)
