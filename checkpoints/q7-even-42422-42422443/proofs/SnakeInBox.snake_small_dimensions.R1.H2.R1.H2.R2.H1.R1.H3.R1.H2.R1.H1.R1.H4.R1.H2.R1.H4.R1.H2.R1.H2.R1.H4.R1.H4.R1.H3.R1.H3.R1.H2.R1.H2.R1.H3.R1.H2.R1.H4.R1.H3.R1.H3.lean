import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1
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
private def s37767 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3490139) (lf 7674692302657953431590) (lf 90117)) (node (lf 12550758563) (lf 1080959578684653614) (lf 12550758563) (lf 12550758563)) (node (lf 121510062301325) (lf 124807724097604) (lf 121510062301325) (lf 121510062301325)) (node (lf 7315693645) (lf 792711602964168718) (lf 7315693645) (lf 7315693645))) (node (node (lf 1138699) (lf 10603642887) (lf 8560136028093227171896) (lf 1138699)) (node (lf 3691421747) (lf 963865983540707374) (lf 3691421747) (lf 3691421747)) (node (lf 14497235140) (lf 1022420479841370138) (lf 14497235140) (lf 14497235140)) (node (lf 811091) (lf 846761396367736852) (lf 811091) (lf 811091))) (node (node (lf 118208171548823) (lf 1035926879268028468) (lf 1153035867104346182) (lf 118208171548823)) (node (lf 9224227824150619963546) (lf 9371909858729212428340) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 68725718605901) (lf 140754334187576) (lf 68725718605901) (lf 68725718605901)) (node (lf 1153060609606910172) (lf 6051225692985136201750) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 12013887651) (lf 1135019264605519879) (lf 12013887651) (lf 12013887651)) (node (lf 8412634141899923931268) (lf 9298140900131284402234) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 135805324288167) (lf 6124958620587021942796) (lf 135805324288167) (lf 135805324288167)) (node (lf 3244315) (lf 6493992588950267789338) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1335429) (lf 3539303) (lf 7231952435987167510576) (lf 1335429)) (node (lf 15906152589) (lf 119857371365430) (lf 15906152589) (lf 15906152589)) (node (lf 14966988943) (lf 140754333827084) (lf 14966988943) (lf 14966988943)) (node (lf 8523735143) (lf 6493992582353198022670) (lf 8523735143) (lf 8523735143))) (node (node (lf 147335430619140) (lf 125354929856612) (lf 8560280143281303289912) (lf 147335430619140)) (node (lf 29140480991253) (lf 8043699246124900122670) (lf 29140480991253) (lf 29140480991253)) (node (lf 135804250415303) (lf 1022420480512458788) (lf 135804250415303) (lf 135804250415303)) (node (lf 8389566517) (lf 846767993437601812) (lf 8389566517) (lf 8389566517))) (node (node (lf 10671579283) (lf 125353251864630) (lf 8560280160873489334360) (lf 10671579283)) (node (lf 1564735) (lf 963872580610506806) (lf 1564735) (lf 1564735)) (node (lf 1576329145188302934) (lf 1130522266477199422) (lf 1576329145188302934) (lf 1576329145188302934)) (node (lf 140203773386943) (lf 6789149499130388987926) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 30239724216359) (lf 1144031961552699397) (lf 30239724216359) (lf 30239724216359)) (node (lf 5436416071) (lf 9298122895628379537484) (lf 5436416071) (lf 5436416071)) (node (lf 13282160193960348811304) (lf 6493929530858903093260) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3309873) (lf 8560262112390119358490) (lf 3309873) (lf 3309873)))) (node (node (node (lf 565253) (lf 3359091) (lf 7231979457584931782704) (lf 565253)) (node (lf 91277957943849737030778894) (lf 1035940075085283404) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 5436448841) (lf 124806381305876) (lf 5436448841) (lf 5436448841)) (node (lf 13577312605488510992464) (lf 1153018271159943182) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 11745239183) (lf 95666437537838) (lf 8117504244514963456060) (lf 11745239183)) (node (lf 103366442524836) (lf 9298185929530488422446) (lf 103366442524836) (lf 103366442524836)) (node (lf 189121973370952) (lf 1022425978204897318) (lf 189121973370952) (lf 189121973370952)) (node (lf 17249001689) (lf 882806686598234132) (lf 17249001689) (lf 17249001689))) (node (node (lf 14832328845) (lf 963872583764852794) (lf 14832328845) (lf 14832328845)) (node (lf 139650796044462) (lf 1135024762163740726) (lf 139650796044462) (lf 139650796044462)) (node (lf 761945) (lf 1022438074980466758) (lf 761945) (lf 761945)) (node (lf 3449251) (lf 1153018271696814102) (lf 3449251) (lf 3449251))) (node (node (lf 3288670247) (lf 1035953267547095140) (lf 3288670247) (lf 3288670247)) (node (lf 14564335817) (lf 8486484176279750525014) (lf 14564335817) (lf 14564335817)) (node (lf 893027) (lf 7010555458514021908492) (lf 893027) (lf 893027)) (node (lf 3522875) (lf 8560118002699601379364) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1106053) (lf 3539325) (lf 7969930285327948841008) (lf 1106053)) (node (lf 8781505959783715651726) (lf 1144039660281905252) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 6107586579) (lf 17181925396) (lf 6107586579) (lf 6107586579)) (node (lf 141303419314353) (lf 8117504219226196017166) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1812127763) (lf 1135002772535476270) (lf 8117504245614475083838) (lf 1812127763)) (node (lf 101716906541208) (lf 8043618184630142189620) (lf 101716906541208) (lf 101716906541208)) (node (lf 104576584816600607743361050) (lf 1022438073504071728) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 1040507) (lf 936856480001851412) (lf 1040507) (lf 1040507))) (node (node (lf 122606218043535) (lf 1144016568389681159) (lf 122606218043535) (lf 122606218043535)) (node (lf 13624713411) (lf 7896125300132025040954) (lf 13624713411) (lf 13624713411)) (node (lf 107598678076773038304280612) (lf 1044959922616074328) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3162383) (lf 8191237156723686408214) (lf 3162383) (lf 3162383))) (node (node (lf 12416589993) (lf 1135039056553410672) (lf 12416589993) (lf 12416589993)) (node (lf 14698504331) (lf 9371972930014716657754) (lf 14698504331) (lf 14698504331)) (node (lf 1941675) (lf 7674692288364302270476) (lf 1941675) (lf 1941675)) (node (lf 3375437) (lf 1153035864822644772) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 155655) (lf 3375457) (lf 1153025969352065062) (lf 155655)) (node (lf 11879669901) (lf 837768497341087796) (lf 11879669901) (lf 11879669901)) (node (lf 8707854109071898132676) (lf 1022401787203895308) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16175177933) (lf 1044913185855012878) (lf 16175177933) (lf 16175177933))) (node (node (lf 2885902347) (lf 102265185058823) (lf 8117423177522647384120) (lf 2885902347)) (node (lf 3959873587) (lf 1080959575597170734) (lf 3959873587) (lf 3959873587)) (node (lf 52232775721031) (lf 1022431474957811738) (lf 52232775721031) (lf 52232775721031)) (node (lf 2056439) (lf 140747823333396) (lf 2056439) (lf 2056439))) (node (node (lf 963853893275631750) (lf 1135006071070359604) (lf 1153043563685855302) (lf 963853893275631750)) (node (lf 4094124085) (lf 9298140896832749518900) (lf 4094124085) (lf 4094124085)) (node (lf 1810651) (lf 1022425979681292348) (lf 1810651) (lf 1810651)) (node (lf 2089087) (lf 7674539171474529533974) (lf 2089087) (lf 2089087))) (node (node (lf 10773348921001831055364) (lf 1144026463994478599) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 12027736550504451858438) (lf 9298185936127558189114) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 9076870068535266394310) (lf 693631310173995020) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3227941) (lf 7674638252865355120666) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1597575) (lf 3309929) (lf 8191183127821809025072) (lf 1597575)) (node (lf 1062946280492531852) (lf 138549069316150) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 14966939791) (lf 1022413881966198798) (lf 14966939791) (lf 14966939791)) (node (lf 17114734831) (lf 6494001589552452780046) (lf 17114734831) (lf 17114734831))) (node (node (lf 1155211) (lf 131951999623280) (lf 7969849227131725791292) (lf 1155211)) (node (lf 33538661720085) (lf 9298077843139431333934) (lf 33538661720085) (lf 33538661720085)) (node (lf 135804653068487) (lf 1022431475628900388) (lf 135804653068487) (lf 135804653068487)) (node (lf 8523800663) (lf 828759092217905172) (lf 8523800663) (lf 8523800663))) (node (node (lf 12550627475) (lf 131948911968263) (lf 1153043565162250332) (lf 12550627475)) (node (lf 4228309039) (lf 1080966172666970166) (lf 4228309039) (lf 4228309039)) (node (lf 17114587355) (lf 140754334236734) (lf 17114587355) (lf 17114587355)) (node (lf 9445881521099197104318) (lf 8117315072439892623382) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 88859811120682653817520134) (lf 1026940570734198874) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5973286981) (lf 9298140910026889052236) (lf 5973286981) (lf 5973286981)) (node (lf 16175145191) (lf 8191029985643268849676) (lf 16175145191) (lf 16175145191)) (node (lf 3408183) (lf 6789149506826970382372) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1105927) (lf 3506547) (lf 8117423173124600873008) (lf 1105927)) (node (lf 97318524477583) (lf 981902377114878038) (lf 97318524477583) (lf 97318524477583)) (node (lf 1513271052884082760) (lf 107758783856660) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 13577312604388730732592) (lf 8560117990604973473806) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 11745353871) (lf 918829990421299246) (lf 8117540273311982485564) (lf 11745353871)) (node (lf 34638307581975) (lf 9371981913024715604014) (lf 34638307581975) (lf 34638307581975)) (node (lf 14564384969) (lf 1022439172344627238) (lf 14564384969) (lf 14564384969)) (node (lf 16577667257) (lf 1044936275599491092) (lf 16577667257) (lf 16577667257))) (node (node (lf 14765211788) (lf 1026922978682372154) (lf 14765211788) (lf 14765211788)) (node (lf 516157) (lf 1080983764853276726) (lf 516157) (lf 516157)) (node (lf 827491) (lf 140754334302278) (lf 827491) (lf 827491)) (node (lf 3178761) (lf 8117396137233185439766) (lf 3178761) (lf 3178761))) (node (node (lf 3825541157) (lf 1135032459349426276) (lf 3825541157) (lf 3825541157)) (node (lf 6107537483) (lf 8855464093750886432854) (lf 6107537483) (lf 6107537483)) (node (lf 909411) (lf 8117360102938608271372) (lf 909411) (lf 909411)) (node (lf 3473729) (lf 8117414159328276348964) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1646727) (lf 3441023) (lf 1153035865627951152) (lf 1646727)) (node (lf 7583703087) (lf 1144046257351671920) (lf 7583703087) (lf 7583703087)) (node (lf 1728659) (lf 1022420479572934678) (lf 1728659) (lf 1728659)) (node (lf 9445818464107210014896) (lf 8191345238716696985614) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 14161207443) (lf 98964972421172) (lf 8191345265104976052286) (lf 14161207443)) (node (lf 94905178124558541550665770) (lf 9297996781644673400884) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 121510733373595) (lf 140754334122032) (lf 121510733373595) (lf 121510733373595)) (node (lf 2089211) (lf 1044943972181000212) (lf 2089211) (lf 2089211))) (node (node (lf 999886538786652302) (lf 963882476215304199) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1613893) (lf 8855355991966666555450) (lf 1613893) (lf 1613893)) (node (lf 128108474179749) (lf 1130525567025397852) (lf 128108474179749) (lf 128108474179749)) (node (lf 3178773) (lf 8191246163922941165590) (lf 3178773) (lf 3178773))) (node (node (lf 3154468899) (lf 1144052852273938437) (lf 3154468899) (lf 3154468899)) (node (lf 51132727140365) (lf 9298239996915272777818) (lf 51132727140365) (lf 51132727140365)) (node (lf 1958059) (lf 7674728317161321299980) (lf 1958059) (lf 1958059)) (node (lf 3211601) (lf 6789194543922755797030) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 286731) (lf 3514795) (lf 8117504232420335550502) (lf 286731)) (node (lf 12685025445) (lf 1026919681690992692) (lf 12685025445) (lf 12685025445)) (node (lf 8707854107422429315212) (lf 1022425976460066828) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1941733) (lf 6493929531958414721038) (lf 1941733) (lf 1941733))) (node (node (lf 13624254603) (lf 112160790339660) (lf 7674737348549831868472) (lf 13624254603)) (node (lf 12148170915) (lf 7896044228741662457902) (lf 12148170915) (lf 12148170915)) (node (lf 52232641372183) (lf 1022439171539320858) (lf 52232641372183) (lf 52232641372183)) (node (lf 2056419) (lf 855774093314916372) (lf 2056419) (lf 2056419))) (node (node (lf 14563877015) (lf 1144013270459334708) (lf 8560262142076933308496) (lf 14563877015)) (node (lf 12685107381) (lf 9371972909123995729972) (lf 12685107381) (lf 12685107381)) (node (lf 1810637) (lf 1130524465366270012) (lf 1810637) (lf 1810637)) (node (lf 14093884496544365527102) (lf 6936714444521079078934) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 12148056227) (lf 1026938371710943318) (lf 12148056227) (lf 12148056227)) (node (lf 127008023060679) (lf 9371981919621785370682) (lf 127008023060679) (lf 127008023060679)) (node (lf 9076870067985174806694) (lf 846753699786293260) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3227943) (lf 7674674281662374150170) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1335443) (lf 3457387) (lf 7231970450385677025328) (lf 1335443)) (node (lf 1433647) (lf 981886983952089146) (lf 1433647) (lf 1433647)) (node (lf 16040845455) (lf 1022425976594284558) (lf 16040845455) (lf 16040845455)) (node (lf 1958119) (lf 7010555459613533536270) (lf 1958119) (lf 1958119))) (node (node (lf 13758505101) (lf 138549069316103) (lf 1153025970828460092) (lf 13758505101)) (node (lf 93091568025198314593222676) (lf 9298122879135705120814) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 9076798002144061571270) (lf 140754334023716) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7986667575) (lf 936845484885409812) (lf 7986667575) (lf 7986667575))) (node (node (lf 14698373275) (lf 138546787041287) (lf 14698373275) (lf 14698373275)) (node (lf 69823216705591) (lf 981896874993221686) (lf 69823216705591) (lf 69823216705591)) (node (lf 14967038111) (lf 1022438074846249028) (lf 14967038111) (lf 14967038111)) (node (lf 17249067249) (lf 6936768487716607623190) (lf 17249067249) (lf 17249067249))) (node (node (lf 127005338427555) (lf 1080983766396960858) (lf 127005338427555) (lf 127005338427555)) (node (lf 7047159881) (lf 9371972922318135263308) (lf 7047159881) (lf 7047159881)) (node (lf 16175145189) (lf 8117306059743079727116) (lf 16175145189) (lf 16175145189)) (node (lf 3211577) (lf 1153012775078117412) (lf 3211577) (lf 3211577)))) (node (node (node (lf 581639) (lf 3187075) (lf 7305793455477668479024) (lf 581639)) (node (lf 131403519221903) (lf 1026940572411920474) (lf 131403519221903) (lf 131403519221903)) (node (lf 16174948497) (lf 138002668584980) (lf 16174948497) (lf 16174948497)) (node (lf 141303419363505) (lf 8117414147233648443406) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 14026940559) (lf 981880385338818606) (lf 8191345264005464424508) (lf 14026940559)) (node (lf 93696104730988573316399126) (lf 918833285130797108) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1794139) (lf 1022418282294476848) (lf 1794139) (lf 1794139)) (node (lf 15638143161) (lf 936852081955274772) (lf 15638143161) (lf 15638143161))) (node (node (lf 14765490316) (lf 1035930177937129530) (lf 14765490316) (lf 14765490316)) (node (lf 499769) (lf 1135032458745249846) (lf 499769) (lf 499769)) (node (lf 1876195) (lf 1130524466708447312) (lf 1876195) (lf 1876195)) (node (lf 3293449) (lf 7010609507207108591638) (lf 3293449) (lf 3293449))) (node (node (lf 7046897705) (lf 1080990363466727526) (lf 7046897705) (lf 7046897705)) (node (lf 1679563) (lf 9298194958719975735382) (lf 1679563) (lf 1679563)) (node (lf 811083) (lf 6936804511016068513804) (lf 811083) (lf 811083)) (node (lf 3227973) (lf 1153025969217847332) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1646725) (lf 95668115906606) (lf 8191345257408394657840) (lf 1646725)) (node (lf 11879702673) (lf 7527082325669036064814) (lf 11879702673) (lf 11879702673)) (node (lf 14698569923) (lf 1022431474689376278) (lf 14698569923) (lf 14698569923)) (node (lf 9445818463007429755056) (lf 738672804676943892) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1243022085866012676) (lf 918833288956182580) (lf 8560181070686570725444) (lf 1243022085866012676)) (node (lf 94905178124557991190806554) (lf 8412634130898297126964) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 9224371956933029675210) (lf 1022425979412856888) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 68727329366109) (lf 999913472794427412) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 8191210140077751713934) (lf 1026932874152804428) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 11953940559313576148996) (lf 8412679170193105797178) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1062975421309026468) (lf 140754334482524) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3293461) (lf 8560226081394077073430) (lf 3293461) (lf 3293461))) (node (node (lf 3959775243) (lf 810743601041932334) (lf 3959775243) (lf 3959775243)) (node (lf 100344827939109294114947084) (lf 9371981942711529554020) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 2056363) (lf 1153035863212032012) (lf 2056363) (lf 2056363)) (node (lf 3424599) (lf 8560081975002093977638) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 548899) (lf 3359079) (lf 1153042462026727462) (lf 548899)) (node (lf 15906349233) (lf 1144013272002838580) (lf 15906349233) (lf 15906349233)) (node (lf 14027415695) (lf 1022439170599796748) (lf 14027415695) (lf 14027415695)) (node (lf 1957999) (lf 8117243010447808053262) (lf 1957999) (lf 1957999))) (node (node (lf 11476885643) (lf 119857371717722) (lf 8560226100085774745656) (lf 11476885643)) (node (lf 837768498751226002) (lf 8855274920576303972398) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 119311441748167) (lf 140754333941786) (lf 119311441748167) (lf 119311441748167)) (node (lf 1859763) (lf 1044925280483049492) (lf 1859763) (lf 1859763))) (node (node (lf 50031738707987) (lf 112159246352438) (lf 1153042464845299792) (lf 50031738707987)) (node (lf 1548469) (lf 9298239976024551850036) (lf 1548469) (lf 1548469)) (node (lf 6376087639) (lf 140752723607612) (lf 6376087639) (lf 6376087639)) (node (lf 141304358887647) (lf 8117306065240637866006) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 15369314469) (lf 1080981565829988359) (lf 15369314469) (lf 15369314469)) (node (lf 15503909063) (lf 8043744298613848326220) (lf 15503909063) (lf 15503909063)) (node (lf 62129454243913) (lf 990868890009632780) (lf 62129454243913) (lf 62129454243913)) (node (lf 3440943) (lf 1153024869035114522) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1089541) (lf 3441009) (lf 8117414165925346115632) (lf 1089541)) (node (lf 34637770711055) (lf 1135009371282964538) (lf 34637770711055) (lf 34637770711055)) (node (lf 1071978771065159822) (lf 1044959917650018318) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 1958063) (lf 7969786151448175050766) (lf 1958063) (lf 1958063))) (node (node (lf 1215997189164187654) (lf 139648580960263) (lf 8117459208518689669180) (lf 1215997189164187654)) (node (lf 846777897163571364) (lf 9298140893534214635566) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 9076798002144061472918) (lf 1130506871703568422) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 17114783975) (lf 1044931877552914452) (lf 17114783975) (lf 17114783975))) (node (node (lf 120407194820747) (lf 139646432886791) (lf 120407194820747) (lf 120407194820747)) (node (lf 140200551866543) (lf 1144026463994478646) (lf 140200551866543) (lf 140200551866543)) (node (lf 778333) (lf 140752723673156) (lf 778333) (lf 778333)) (node (lf 3260675) (lf 7674638250666331865110) (lf 3260675) (lf 3260675))) (node (node (lf 1035923583082487942) (lf 1135026961925505114) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 15638012103) (lf 9298239989218691383372) (lf 15638012103) (lf 15638012103)) (node (lf 16175145161) (lf 6789149493632830849036) (lf 16175145161) (lf 16175145161)) (node (lf 3391803) (lf 7969786163542802956324) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1630343) (lf 3416479) (lf 1153029268558086192) (lf 1630343)) (node (lf 105015105872015) (lf 1144034162723766362) (lf 105015105872015) (lf 105015105872015)) (node (lf 6107619411) (lf 124809468690452) (lf 6107619411) (lf 6107619411)) (node (lf 141303419347153) (lf 7674728318260832927758) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 936845489248256140) (lf 1080959577006932014) (lf 1153049060572987452) (lf 936845489248256140)) (node (lf 3825655849) (lf 1135006070465806388) (lf 3825655849) (lf 3825655849)) (node (lf 52232909840411) (lf 1130507971886301232) (lf 52232909840411) (lf 52232909840411)) (node (lf 135255501242552) (lf 1044938474622779412) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 105014032031887) (lf 1135009369605242938) (lf 105014032031887) (lf 105014032031887)) (node (lf 1597507) (lf 1144040757645852726) (lf 1597507) (lf 1597507)) (node (lf 1876069) (lf 140752723771472) (lf 1876069) (lf 1876069)) (node (lf 3244301) (lf 1153024868766679062) (lf 3244301) (lf 3244301))) (node (node (lf 15637749927) (lf 1144040758115811430) (lf 15637749927) (lf 15637749927)) (node (lf 1663171) (lf 9372081014206750490710) (lf 1663171) (lf 1663171)) (node (lf 1958125) (lf 8117396131735627300876) (lf 1958125) (lf 1958125)) (node (lf 3211591) (lf 1153030367264423972) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1384601) (lf 98966650126343) (lf 7010609525898806263864) (lf 1384601)) (node (lf 16174686377) (lf 9297969756748374245422) (lf 16174686377) (lf 16174686377)) (node (lf 14832787653) (lf 1022439171270885398) (lf 14832787653) (lf 14832787653)) (node (lf 958515) (lf 882787994900283412) (lf 958515) (lf 958515))) (node (node (lf 1237015) (lf 1026919677798285317) (lf 1153049061109858372) (lf 1237015)) (node (lf 105015911276699) (lf 8043744285419708792884) (lf 105015911276699) (lf 105015911276699)) (node (lf 9224371956382669815962) (lf 1022439173552586808) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 14020088513050675216444) (lf 140751984590868) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 11476967587) (lf 1080976069681348684) (lf 11476967587) (lf 11476967587)) (node (lf 125907840311491) (lf 9371909862027747311674) (lf 125907840311491) (lf 125907840311491)) (node (lf 108203214782563847118798886) (lf 140753059471464) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3227927) (lf 1153042460952985622) (lf 3227927) (lf 3227927))) (node (node (lf 1400971) (lf 963865988372807726) (lf 1400971) (lf 1400971)) (node (lf 112713566560397) (lf 9298240003512342544486) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584194661) (lf 1153043559793541132) (lf 7584194661) (lf 7584194661)) (node (lf 3359067) (lf 7231952430489609371686) (lf 3359067) (lf 3359067)))))) (node (node (node (node (node (lf 155653) (lf 3539291) (lf 8117414160427787976742) (lf 155653)) (node (lf 12550758539) (lf 1135002774213197870) (lf 12550758539) (lf 12550758539)) (node (lf 130306155323533) (lf 1022395190134030348) (lf 130306155323533) (lf 130306155323533)) (node (lf 8389501005) (lf 828740400520003598) (lf 8389501005) (lf 8389501005))) (node (node (lf 1006739467) (lf 10604306486) (lf 1153024871048380472) (lf 1006739467)) (node (lf 3959857203) (lf 981880382318624814) (lf 3959857203) (lf 3959857203)) (node (lf 14765670596) (lf 1022421579353014298) (lf 14765670596) (lf 14765670596)) (node (lf 811059) (lf 882790193923571732) (lf 811059) (lf 811059))) (node (node (lf 118208171532435) (lf 1035926879402246196) (lf 1153040265150922822) (lf 118208171532435)) (node (lf 9224218816401005428890) (lf 8412697181293080428596) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 8389369933) (lf 1022421581634715708) (lf 8389369933) (lf 8389369933)) (node (lf 1153060609606910140) (lf 6493947550754970746902) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 8338730055520019054755) (lf 1135019265344110668) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1630279) (lf 9371927876426256826426) (lf 1630279) (lf 1630279)) (node (lf 128108608413863) (lf 6493893502061884063756) (lf 128108608413863) (lf 128108608413863)) (node (lf 3277083) (lf 1153011674895384602) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1138823) (lf 3211625) (lf 7674674293757002055728) (lf 1138823)) (node (lf 15906349197) (lf 125354929586230) (lf 15906349197) (lf 15906349197)) (node (lf 16040730767) (lf 124804099375118) (lf 16040730767) (lf 16040730767)) (node (lf 7449927727) (lf 6789140487533087719438) (lf 7449927727) (lf 7449927727))) (node (node (lf 1207006482449645572) (lf 125354929586183) (lf 1153042463234687032) (lf 1207006482449645572)) (node (lf 33538930286629) (lf 8412634127599762243630) (lf 33538930286629) (lf 33538930286629)) (node (lf 119311441649815) (lf 1022421580024102948) (lf 119311441649815) (lf 119311441649815)) (node (lf 7852564533) (lf 855775192826560532) (lf 7852564533) (lf 7852564533))) (node (node (lf 10671579275) (lf 126452763508790) (lf 1153042465382170712) (lf 10671579275)) (node (lf 4228341815) (lf 981886979388424246) (lf 4228341815) (lf 4228341815)) (node (lf 14967070935) (lf 1130524465500487742) (lf 14967070935) (lf 14967070935)) (node (lf 9445881521099734106334) (lf 6936723451720333836310) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 56628540203047) (lf 1144031962022789206) (lf 56628540203047) (lf 56628540203047)) (node (lf 5973286983) (lf 9371909871923351961676) (lf 5973286983) (lf 5973286983)) (node (lf 13282160193960214593576) (lf 6789077436038792790028) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3375413) (lf 1153040262198132762) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1155205) (lf 3391859) (lf 7305766433879904206896) (lf 1155205)) (node (lf 105015240155307) (lf 1080976071359070284) (lf 105015240155307) (lf 105015240155307)) (node (lf 62127843418185) (lf 124806918242324) (lf 62127843418185) (lf 62127843418185)) (node (lf 13577312605488510992432) (lf 6936804512115580141582) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 96217938911371) (lf 95666571755566) (lf 8191291220809935880252) (lf 96217938911371)) (node (lf 34638441930791) (lf 9371972905825460846638) (lf 34638441930791) (lf 34638441930791)) (node (lf 14564384969) (lf 1022431475763118118) (lf 14564384969) (lf 14564384969)) (node (lf 17249001657) (lf 936849882931986452) (lf 17249001657) (lf 17249001657))) (node (node (lf 14832607387) (lf 963872583899070522) (lf 14832607387) (lf 14832607387)) (node (lf 139650796044446) (lf 1144031961552699446) (lf 139650796044446) (lf 139650796044446)) (node (lf 761937) (lf 1022439174492110918) (lf 761937) (lf 761937)) (node (lf 3514795) (lf 6936804516513626652694) (lf 3514795) (lf 3514795))) (node (node (lf 3825541159) (lf 1035953267681312868) (lf 3825541159) (lf 3825541159)) (node (lf 15638077641) (lf 8855419057754612645974) (lf 15638077641) (lf 15638077641)) (node (lf 1007725) (lf 7231916387398939181068) (lf 1007725) (lf 1007725)) (node (lf 3350935) (lf 7010609514903689986084) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1187975) (lf 3359103) (lf 8117504237917893689392) (lf 1187975)) (node (lf 8781505959783715618958) (lf 1080990365010231398) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1761491) (lf 1022407285433204758) (lf 1761491) (lf 1761491)) (node (lf 132506789224625) (lf 8560226076996030562318) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 5570256915) (lf 1135002772669693998) (lf 1153035866567475262) (lf 5570256915)) (node (lf 1531963) (lf 8412553066105004310580) (lf 1531963) (lf 1531963)) (node (lf 104576584825607806998102042) (lf 1022439173015715888) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1007707) (lf 1044942872669356052) (lf 1007707) (lf 1007707))) (node (node (lf 122608365592727) (lf 1144016568994218042) (lf 122608365592727) (lf 122608365592727)) (node (lf 13624729795) (lf 8043699252721969889338) (lf 13624729795) (lf 13624729795)) (node (lf 107598382910851810972958756) (lf 140752723837016) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3211535) (lf 8560172038198548529174) (lf 3211535) (lf 3211535))) (node (node (lf 15637815465) (lf 1144046255673950320) (lf 15637815465) (lf 15637815465)) (node (lf 1679437) (lf 8855473103149164445786) (lf 1679437) (lf 1679437)) (node (lf 1958115) (lf 1153024868095590412) (lf 1958115) (lf 1958115)) (node (lf 3391821) (lf 1153040262869221412) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 286727) (lf 3408225) (lf 7674728331454972461094) (lf 286727)) (node (lf 12684976293) (lf 918833290633904180) (lf 12684976293) (lf 12684976293)) (node (lf 8117504253868195217548) (lf 1022408384273760268) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1974509) (lf 140747017977870) (lf 1974509) (lf 1974509))) (node (node (lf 9597722763) (lf 102265185689658) (lf 1153025970560024632) (lf 9597722763)) (node (lf 3691405347) (lf 1135002771930923054) (lf 3691405347) (lf 3691405347)) (node (lf 52232775720983) (lf 1130517866014703642) (lf 52232775720983) (lf 52232775720983)) (node (lf 2023651) (lf 792723697592205332) (lf 2023651) (lf 2023651))) (node (node (lf 963857191877664902) (lf 1135006071204577332) (lf 1153049061244076102) (lf 963857191877664902)) (node (lf 8389107771) (lf 9371927873127721943092) (lf 8389107771) (lf 8389107771)) (node (lf 14832853197) (lf 1130512370738184252) (lf 14832853197) (lf 14832853197)) (node (lf 14093884496544902529118) (lf 1153006177068728342) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 88255274414891845003001860) (lf 1144026464598868044) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 127007083520195) (lf 9371972912422530613306) (lf 127007083520195) (lf 127007083520195)) (node (lf 9076870068535266394278) (lf 738667307118788620) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3260709) (lf 7969786158045244817434) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1204363) (lf 3342697) (lf 8560118009296671146032) (lf 1204363)) (node (lf 1062952877965000844) (lf 139648580960310) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 16040845511) (lf 1022418280012775438) (lf 16040845511) (lf 16040845511)) (node (lf 1974511) (lf 1153012773601722382) (lf 1974511) (lf 1974511))) (node (node (lf 13758472331) (lf 131951999639664) (lf 8117423179721670639676) (lf 13758472331)) (node (lf 93091568025198314593337380) (lf 9371864819434403758126) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 122609976533143) (lf 1022438072698765348) (lf 122609976533143) (lf 122609976533143)) (node (lf 8523800631) (lf 846773490995822612) (lf 8523800631) (lf 8523800631))) (node (node (lf 14698111123) (lf 131950455947318) (lf 1153049062720471132) (lf 14698111123)) (node (lf 8523341879) (lf 1135009369000722486) (lf 8523341879) (lf 8523341879)) (node (lf 14967070879) (lf 1022425980218163268) (lf 14967070879) (lf 14967070879)) (node (lf 9408965512754617893054) (lf 8191102048734865047574) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 96218610196643) (lf 1026940570868416602) (lf 96218610196643) (lf 96218610196643)) (node (lf 7047028805) (lf 9371927886321861476428) (lf 7047028805) (lf 7047028805)) (node (lf 132506789404873) (lf 8559964867118130970636) (lf 132506789404873) (lf 132506789404873)) (node (lf 3424567) (lf 6936723459416915230756) (lf 3424567) (lf 3424567)))) (node (node (node (lf 122887) (lf 3539315) (lf 8191210149419573297200) (lf 122887)) (node (lf 131403519221927) (lf 1080981568917209174) (lf 131403519221927) (lf 131403519221927)) (node (lf 16174948557) (lf 124807723646996) (lf 16174948557) (lf 16174948557)) (node (lf 141303419363561) (lf 1153022669206519822) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 6420178585566483398790) (lf 918829990555516974) (lf 8191327249606954909756) (lf 6420178585566483398790)) (node (lf 93694038668630720082395158) (lf 9298239972726016966702) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14564384921) (lf 1044959919260631078) (lf 14564384921) (lf 14564384921)) (node (lf 17248887001) (lf 140749836845076) (lf 17248887001) (lf 17248887001))) (node (node (lf 14765490330) (lf 1035930175722176517) (lf 14765490330) (lf 14765490330)) (node (lf 516153) (lf 1135026961187029046) (lf 516153) (lf 516153)) (node (lf 843875) (lf 1022435876628267088) (lf 843875) (lf 843875)) (node (lf 3211529) (lf 8191183113528157863958) (lf 3211529) (lf 3211529))) (node (node (lf 7046766629) (lf 1135032459483644004) (lf 7046766629) (lf 7046766629)) (node (lf 5167996939) (lf 9298185951520720978006) (lf 5167996939) (lf 5167996939)) (node (lf 1007727) (lf 8191147079233580695564) (lf 1007727) (lf 1007727)) (node (lf 3522881) (lf 8560136017098110894116) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1187973) (lf 3473791) (lf 8191327243009885143088) (lf 1187973)) (node (lf 7583703081) (lf 1144052854421438588) (lf 7583703081) (lf 7583703081)) (node (lf 14698602707) (lf 1022421579084578838) (lf 14698602707) (lf 14698602707)) (node (lf 8892402629997261095088) (lf 1153042460416114702) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 12013756563) (lf 98965106638900) (lf 1153042463637340222) (lf 12013756563)) (node (lf 94905178124558541550665754) (lf 9371783757939645825076) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 122610245066955) (lf 1022420481854636088) (lf 122610245066955) (lf 122610245066955)) (node (lf 2056411) (lf 140750776483860) (lf 2056411) (lf 2056411))) (node (node (lf 999903581552459926) (lf 963882479503720524) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 55530505150531) (lf 9298077849736501100602) (lf 55530505150531) (lf 55530505150531)) (node (lf 1062977070778040516) (lf 1044959922884509788) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3195157) (lf 1153030366324899862) (lf 3195157) (lf 3195157))) (node (node (lf 3959808043) (lf 1144052852743716988) (lf 3959808043) (lf 3959808043)) (node (lf 51132458639373) (lf 9372026973210245202010) (lf 51132458639373) (lf 51132458639373)) (node (lf 1859787) (lf 8560172032700990390284) (lf 1859787) (lf 1859787)) (node (lf 3244369) (lf 6936768496512700645414) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 548875) (lf 3391845) (lf 8560226090190170095654) (lf 548875)) (node (lf 11879620749) (lf 1035926880945750068) (lf 11879620749) (lf 11879620749)) (node (lf 8707854109071898083468) (lf 1130517865075179532) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16980484301) (lf 6789077437138304417806) (lf 16980484301) (lf 16980484301))) (node (node (lf 10403045515) (lf 117658348462166) (lf 7969930289725995352120) (lf 10403045515)) (node (lf 12148170899) (lf 8043618181331607306286) (lf 12148170899) (lf 12148170899)) (node (lf 103367511432038939215151174) (lf 1130525562596212762) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2056403) (lf 882795691481792532) (lf 2056403) (lf 2056403))) (node (node (lf 14564139161) (lf 102263507337270) (lf 1153040265822011472) (lf 14564139161)) (node (lf 12685107381) (lf 8855473082258443518004) (lf 12685107381) (lf 12685107381)) (node (lf 2072797) (lf 1130525564877914172) (lf 2072797) (lf 2072797)) (node (lf 115457101795695841518534718) (lf 7010501420816051503126) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 15369281699) (lf 1026938371845161046) (lf 15369281699) (lf 15369281699)) (node (lf 14430036163) (lf 9298239979323086733370) (lf 14430036163) (lf 14430036163)) (node (lf 1908841) (lf 882782497342128140) (lf 1908841) (lf 1908841)) (node (lf 3309863) (lf 1153022670011826202) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1597587) (lf 3285391) (lf 7305757426680649449520) (lf 1597587)) (node (lf 26941189349415) (lf 1026922980225876026) (lf 26941189349415) (lf 26941189349415)) (node (lf 1071978771065159878) (lf 1022431474152505358) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 16040911023) (lf 7231916388498450808846) (lf 16040911023) (lf 16040911023))) (node (node (lf 1679501) (lf 138549069406332) (lf 7674728343549600366652) (lf 1679501)) (node (lf 103916265447603) (lf 9371909855430677545006) (lf 103916265447603) (lf 103916265447603)) (node (lf 8191327264458147414166) (lf 1022413883576811558) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2089207) (lf 972874282441244692) (lf 2089207) (lf 2089207))) (node (node (lf 102815008776339) (lf 138547525812278) (lf 102815008776339) (lf 102815008776339)) (node (lf 69823216705583) (lf 1026932871938015286) (lf 69823216705583) (lf 69823216705583)) (node (lf 140202699579551) (lf 1022439174357893188) (lf 140202699579551) (lf 140202699579551)) (node (lf 17249050865) (lf 7010555464011580047382) (lf 17249050865) (lf 17249050865))) (node (node (lf 783718705347707014) (lf 1135026961187028997) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 13490512069) (lf 8855473095452583051340) (lf 13490512069) (lf 13490512069)) (node (lf 132506789388457) (lf 8560027917512914272268) (lf 132506789388457) (lf 132506789388457)) (node (lf 3277113) (lf 6789194542823244169252) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1171591) (lf 3219847) (lf 7674728336952530599984) (lf 1171591)) (node (lf 105015105904807) (lf 1035947771666677850) (lf 105015105904807) (lf 105015105904807)) (node (lf 132505178579089) (lf 118753900298260) (lf 132505178579089) (lf 132505178579089)) (node (lf 132507191877809) (lf 8560136005003482988558) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 11879456909) (lf 1026916381478387758) (lf 8560280145480326545468) (lf 11879456909)) (node (lf 1515577) (lf 981883680853508148) (lf 1515577) (lf 1515577)) (node (lf 52233044189211) (lf 1022420481317765168) (lf 52233044189211) (lf 52233044189211)) (node (lf 140753999036632) (lf 972880879511109652) (lf 140753999036632) (lf 140753999036632))) (node (node (lf 87421577519247) (lf 1080966174076698682) (lf 87421577519247) (lf 87421577519247)) (node (lf 499761) (lf 1144039658134208566) (lf 499761) (lf 499761)) (node (lf 1892579) (lf 1022439175163199568) (lf 1892579) (lf 1892579)) (node (lf 3326217) (lf 7674692293861860409366) (lf 3326217) (lf 3326217))) (node (node (lf 11342766245) (lf 1135033558861054054) (lf 11342766245) (lf 11342766245)) (node (lf 13758980291) (lf 9371981935014948159574) (lf 13758980291) (lf 13758980291)) (node (lf 811051) (lf 7010591487311040937996) (lf 811051) (lf 811051)) (node (lf 3260741) (lf 7674728330355460833316) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1253521) (lf 95668115922990) (lf 1153042462697816112) (lf 1253521)) (node (lf 16174686383) (lf 8043591159733843034158) (lf 16174686383) (lf 16174686383)) (node (lf 14698569875) (lf 1130517865746268182) (lf 14698569875) (lf 14698569875)) (node (lf 974965) (lf 792716001010696212) (lf 974965) (lf 974965))) (node (node (lf 151734014066692) (lf 918833289090400308) (lf 7969930296323065118788) (lf 151734014066692)) (node (lf 105016045559979) (lf 8855355988668131672116) (lf 105016045559979) (lf 105016045559979)) (node (lf 9224371956933029675162) (lf 1022431476971077688) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68727329366077) (lf 1044949469739221012) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1335331) (lf 1026932874287022156) (lf 1335331) (lf 1335331)) (node (lf 11953940561512800755716) (lf 8486466146488078221370) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1892455) (lf 1044959923018727518) (lf 1892455) (lf 1892455)) (node (lf 3326229) (lf 1153035863883120662) (lf 3326229) (lf 3326229))) (node (node (lf 1433771) (lf 95668115259438) (lf 1433771) (lf 1433771)) (node (lf 100344827939107644646129676) (lf 9298240002412830916708) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1663147) (lf 8560262104693537964044) (lf 1663147) (lf 1663147)) (node (lf 3211609) (lf 1153018272770555942) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408231) (lf 1153043561538371622) (lf 77978150488493595035746308)) (node (lf 15906250893) (lf 102265185058870) (lf 15906250893) (lf 15906250893)) (node (lf 14966988999) (lf 1130525561656688652) (lf 14966988999) (lf 14966988999)) (node (lf 7584211047) (lf 8191029986742780477454) (lf 7584211047) (lf 7584211047))) (node (node (lf 13624369291) (lf 119857371365383) (lf 1153035866164822072) (lf 13624369291)) (node (lf 1482805) (lf 9297996778346138517550) (lf 1482805) (lf 1482805)) (node (lf 122610110881991) (lf 1022408385884373028) (lf 122610110881991) (lf 122610110881991)) (node (lf 1728691) (lf 140748494503956) (lf 1728691) (lf 1728691))) (node (node (lf 50031738707979) (lf 117656670355510) (lf 1153043564356943952) (lf 50031738707979)) (node (lf 16980091061) (lf 9372026952319524274228) (lf 16980091061) (lf 16980091061)) (node (lf 8523604059) (lf 140754334220348) (lf 8523604059) (lf 8523604059)) (node (lf 141304358887615) (lf 8191093041535610290198) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 15369412773) (lf 1080981567373705302) (lf 15369412773) (lf 15369412773)) (node (lf 8486466154191170060422) (lf 8412679180088710447180) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 62129454227529) (lf 1044912086343385100) (lf 62129454227529) (lf 62129454227529)) (node (lf 3457327) (lf 1153025968546758682) (lf 3457327) (lf 3457327)))) (node (node (node (lf 106501) (lf 3457393) (lf 8191201142220318539824) (lf 106501)) (node (lf 91277957943850287122169894) (lf 1144016570537721914) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1071978771065127054) (lf 140752723230734) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 1974385) (lf 8117360104038119899150) (lf 1974385) (lf 1974385))) (node (node (lf 148437156880390) (lf 139648581034110) (lf 8560181066288524214332) (lf 148437156880390)) (node (lf 103366442524850) (lf 9371927869829187059758) (lf 103366442524850) (lf 103366442524850)) (node (lf 9076798001593970114710) (lf 1022421580158320678) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17114783959) (lf 140749299908628) (lf 17114783959) (lf 17114783959))) (node (node (lf 120409073901723) (lf 139647037456438) (lf 120409073901723) (lf 120409073901723)) (node (lf 140200551866527) (lf 981902372551442486) (lf 140200551866527) (lf 140200551866527)) (node (lf 6376071249) (lf 140754334285892) (lf 6376071249) (lf 6376071249)) (node (lf 3293443) (lf 8117360108436166410262) (lf 3293443) (lf 3293443))) (node (node (lf 1035923583015338118) (lf 1144034161046044762) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14027399365) (lf 9372026965513663807564) (lf 14027399365) (lf 14027399365)) (node (lf 16175145129) (lf 8560036924712169029644) (lf 16175145129) (lf 16175145129)) (node (lf 3440955) (lf 8560081973902582349860) (lf 3440955) (lf 3440955)))) (node (node (node (lf 335879) (lf 3441021) (lf 7674737344151785357360) (lf 335879)) (node (lf 7010555477762724118670) (lf 1035953269224816740) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 5839151171) (lf 138003608223764) (lf 5839151171) (lf 5839151171)) (node (lf 141303419347121) (lf 8560172033800502018062) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1204243) (lf 1080959575597105159) (lf 8117459209618201296958) (lf 1204243)) (node (lf 1405154423445291048) (lf 1144013269854765108) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 104576584825608357357961290) (lf 1022424879364341808) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 140753059381432) (lf 140750105313300) (lf 140753059381432) (lf 140753059381432))) (node (node (lf 122606218076303) (lf 1135009369739460666) (lf 122606218076303) (lf 122606218076303)) (node (lf 4765294659) (lf 1135039055815114806) (lf 4765294659) (lf 4765294659)) (node (lf 64328477483045) (lf 140754334384208) (lf 64328477483045) (lf 64328477483045)) (node (lf 3260685) (lf 8117423158830949711894) (lf 3260685) (lf 3260685))) (node (node (lf 11879653541) (lf 1144040757645852679) (lf 11879653541) (lf 11879653541)) (node (lf 1794251) (lf 8486529214475047567450) (lf 1794251) (lf 1794251)) (node (lf 1941731) (lf 8560117989505461846028) (lf 1941731) (lf 1941731)) (node (lf 3227975) (lf 7969930278730879074340) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1646745) (lf 98966650806324) (lf 7674692312553558081592) (lf 1646745)) (node (lf 16174686353) (lf 9371756733043346669614) (lf 16174686353) (lf 16174686353)) (node (lf 14832836805) (lf 1130525562327777302) (lf 14832836805) (lf 14832836805)) (node (lf 974947) (lf 936831191234035732) (lf 974947) (lf 974947))) (node (node (lf 1252030384766599174) (lf 1026919680013271092) (lf 7969930297422576746566) (lf 1252030384766599174)) (node (lf 105015911211163) (lf 8412679166894570913844) (lf 105015911211163) (lf 105015911211163)) (node (lf 1810525) (lf 1130525564609478712) (lf 1810525) (lf 1810525)) (node (lf 14020088513050138345532) (lf 140752253059092) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 12013838499) (lf 1080976068271767559) (lf 12013838499) (lf 12013838499)) (node (lf 15369543875) (lf 8412697184591615311930) (lf 15369543875) (lf 15369543875)) (node (lf 108203214782563297027211302) (lf 140754334580840) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3277079) (lf 8560289131788860375062) (lf 3277079) (lf 3277079))) (node (node (lf 11745452195) (lf 981880386882322478) (lf 11745452195) (lf 11745452195)) (node (lf 121510062301381) (lf 9372026979807314968678) (lf 121510062301381) (lf 121510062301381)) (node (lf 8389533805) (lf 1153049057351761932) (lf 8389533805) (lf 8389533805)) (node (lf 3391835) (lf 7674674288259443916838) (lf 3391835) (lf 3391835)))))) (node (node (node (node (node (lf 548869) (lf 3244383) (lf 1153024869840420902) (lf 548869)) (node (lf 11879669925) (lf 1144009973467955246) (lf 11879669925) (lf 11879669925)) (node (lf 121509793800333) (lf 124803965157388) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175177957) (lf 846754799297921038) (lf 16175177957) (lf 16175177957))) (node (node (lf 1812045835) (lf 102265185058821) (lf 7674701319752812838968) (lf 1812045835)) (node (lf 3557187619) (lf 1026916379263418414) (lf 3557187619) (lf 3557187619)) (node (lf 14765719748) (lf 1022424877887946778) (lf 14765719748) (lf 14765719748)) (node (lf 679987) (lf 936833390257324052) (lf 679987) (lf 679987))) (node (node (lf 711652314142883974) (lf 1080962875541815348) (lf 8191345269503022563398) (lf 711652314142883974)) (node (lf 9224227823600260169882) (lf 8486484157588052852788) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14832853197) (lf 1130507972691607612) (lf 14832853197) (lf 14832853197)) (node (lf 1153060609606779068) (lf 6789095455934860443670) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 1351717) (lf 1144026463994478597) (lf 1351717) (lf 1351717)) (node (lf 12027664485213765386246) (lf 8486529196882861523002) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 131407143297191) (lf 6789041407241773760524) (lf 131407143297191) (lf 131407143297191)) (node (lf 3178789) (lf 6789194537325686030362) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1204359) (lf 3228009) (lf 7969822198936891752496) (lf 1204359)) (node (lf 846773498378748044) (lf 126454441230390) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 14966939847) (lf 1022399588314824718) (lf 14966939847) (lf 14966939847)) (node (lf 8523735087) (lf 8560027918612425900046) (lf 8523735087) (lf 8523735087))) (node (node (lf 147339658502148) (lf 125354929872996) (lf 8560289150480558047288) (lf 147339658502148)) (node (lf 33538930286613) (lf 8486421103894734667822) (lf 33538930286613) (lf 33538930286613)) (node (lf 122609976631495) (lf 1022424878559035428) (lf 122609976631495) (lf 122609976631495)) (node (lf 2023543) (lf 936839987327189012) (lf 2023543) (lf 2023543))) (node (node (lf 12550660251) (lf 126452897726518) (lf 1153043564893814872) (lf 12550660251)) (node (lf 4228341807) (lf 1026922976333217846) (lf 4228341807) (lf 4228341807)) (node (lf 140202699612375) (lf 1044959920871243838) (lf 140202699612375) (lf 140202699612375)) (node (lf 9445881521099734106302) (lf 7231871356900223533078) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 88858040197222780681601030) (lf 1144031961552699399) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7047028807) (lf 8412697194487219961932) (lf 7047028807) (lf 7047028807)) (node (lf 132506789404901) (lf 7231799293808627335180) (lf 132506789404901) (lf 132506789404901)) (node (lf 3424565) (lf 1153042461221421082) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1351813) (lf 3424627) (lf 7674701315354766327856) (lf 1351813)) (node (lf 97318524510351) (lf 1135019266887614540) (lf 97318524510351) (lf 97318524510351)) (node (lf 7583965261) (lf 124807186710548) (lf 7583965261) (lf 7583965261)) (node (lf 13577312605488510795824) (lf 7231952417295469838350) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10671480971) (lf 837765197128482862) (lf 8560226102284798001212) (lf 10671480971)) (node (lf 34638441930775) (lf 8855473078959908634670) (lf 34638441930775) (lf 34638441930775)) (node (lf 1777879) (lf 1022435873809694758) (lf 1777879) (lf 1777879)) (node (lf 16577798361) (lf 972878680487821332) (lf 16577798361) (lf 16577798361))) (node (node (lf 14832607373) (lf 981886982408585274) (lf 14832607373) (lf 14832607373)) (node (lf 1144019321196232862) (lf 1026940568519524406) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 729169) (lf 1044959921408114758) (lf 729169) (lf 729169)) (node (lf 3547567) (lf 7231952421693516349462) (lf 3547567) (lf 3547567))) (node (node (lf 7046766631) (lf 1080989263820882020) (lf 7046766631) (lf 7046766631)) (node (lf 15638143177) (lf 9298140915524447191126) (lf 15638143177) (lf 15638143177)) (node (lf 893003) (lf 7674638245168773726220) (lf 893003) (lf 893003)) (node (lf 3375425) (lf 7231970443788607258660) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1253511) (lf 3383707) (lf 8191291214212866113584) (lf 1253511)) (node (lf 8781505959233624260750) (lf 1135033560538775654) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1794259) (lf 1022408384944848918) (lf 1794259) (lf 1794259)) (node (lf 141303419117745) (lf 1153035863346249742) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 10403111059) (lf 1144009971790233646) (lf 8117540274411494113342) (lf 10403111059)) (node (lf 34638710399003) (lf 8486340042399976734772) (lf 34638710399003) (lf 34638710399003)) (node (lf 122610379350171) (lf 1044959919931719728) (lf 122610379350171) (lf 122610379350171)) (node (lf 1007675) (lf 140750642249748) (lf 1007675) (lf 1007675))) (node (node (lf 122608365592719) (lf 963882476215304197) (lf 122608365592719) (lf 122608365592719)) (node (lf 14161600707) (lf 8412634134196832010298) (lf 14161600707) (lf 14161600707)) (node (lf 107598678076771388835266596) (lf 140754334449752) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3244303) (lf 1153029266813255702) (lf 3244303) (lf 3244303))) (node (node (lf 15637881001) (lf 1144046255204073479) (lf 15637881001) (lf 15637881001)) (node (lf 44535388921869) (lf 9298194960918998990938) (lf 44535388921869) (lf 44535388921869)) (node (lf 2056431) (lf 8117423153333391573004) (lf 2056431) (lf 2056431)) (node (lf 3457357) (lf 8560280132286187012132) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 548871) (lf 3473761) (lf 1153029267886997542) (lf 548871)) (node (lf 11476967565) (lf 963869286907691060) (lf 11476967565) (lf 11476967565)) (node (lf 8707800064226900869260) (lf 1022413881831981068) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16980484325) (lf 6051207674188580175886) (lf 16980484325) (lf 16980484325))) (node (node (lf 10403029131) (lf 112160790323276) (lf 7674728341350577111096) (lf 10403029131)) (node (lf 3691405331) (lf 1144009971319881774) (lf 3691405331) (lf 3691405331)) (node (lf 48934106488855) (lf 1022435873004388378) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023635) (lf 828752495148040212) (lf 2023635) (lf 2023635))) (node (node (lf 963857191810515078) (lf 1144013269854748677) (lf 8117540284307098763344) (lf 963857191810515078)) (node (lf 68723570860085) (lf 8855464075059188760628) (lf 68723570860085) (lf 68723570860085)) (node (lf 16980353243) (lf 1022431477239513148) (lf 16980353243) (lf 16980353243)) (node (lf 14093884496544902529086) (lf 6493992586751244533782) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10773348927598900822020) (lf 981902375437156438) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 14430052551) (lf 8855473085556978401338) (lf 14430052551) (lf 14430052551)) (node (lf 8781695141208057757862) (lf 792710503452540940) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3309861) (lf 8560081968405024210970) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1335435) (lf 3359083) (lf 1153022671488221232) (lf 1335435)) (node (lf 1062952877562298508) (lf 918836589168787514) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 14966907023) (lf 1022420479036063758) (lf 14966907023) (lf 14966907023)) (node (lf 16175194287) (lf 6789194530728616263694) (lf 16175194287) (lf 16175194287))) (node (node (lf 13758472331) (lf 138549069316101) (lf 8191210156016643063868) (lf 13758472331)) (node (lf 93091568025198314593337364) (lf 8043744282121173909550) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 135804653068439) (lf 1044959919126413348) (lf 135804653068439) (lf 135804653068439)) (node (lf 7986798679) (lf 855780690384781332) (lf 7986798679) (lf 7986798679))) (node (node (lf 12550627467) (lf 138546787041285) (lf 1153049062854688862) (lf 12550627467)) (node (lf 8523341871) (lf 1144016568389681206) (lf 8523341871) (lf 8523341871)) (node (lf 140202699612319) (lf 1022431477776384068) (lf 140202699612319) (lf 140202699612319)) (node (lf 17249067261) (lf 1153012774138593302) (lf 17249067261) (lf 17249067261))) (node (node (lf 127004935774371) (lf 1035947770123173978) (lf 127004935774371) (lf 127004935774371)) (node (lf 5973352521) (lf 8855464088253328293964) (lf 5973352521) (lf 5973352521)) (node (lf 15638257865) (lf 6493947545257412608012) (lf 15638257865) (lf 15638257865)) (node (lf 3473719) (lf 7010510435711887654948) (lf 3473719) (lf 3473719)))) (node (node (node (lf 188423) (lf 3252619) (lf 8560145030894435418160) (lf 188423)) (node (lf 105015240155279) (lf 1135024764445753430) (lf 105015240155279) (lf 105015240155279)) (node (lf 14027432081) (lf 124807857881108) (lf 14027432081) (lf 14027432081)) (node (lf 132507192074417) (lf 7010609502809062080526) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 9731956877) (lf 963865986695086126) (lf 8560262131081817030716) (lf 9731956877)) (node (lf 93696104730989123407855654) (lf 9372080992216517935150) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1777865) (lf 140752723427366) (lf 1777865) (lf 1777865)) (node (lf 17248886969) (lf 855787287454646292) (lf 17248886969) (lf 17248886969))) (node (node (lf 120958896783500) (lf 1035930177802911802) (lf 120958896783500) (lf 120958896783500)) (node (lf 516145) (lf 1144034160575987766) (lf 516145) (lf 516145)) (node (lf 811075) (lf 1130522267685158992) (lf 811075) (lf 811075)) (node (lf 3227913) (lf 8560117995003019984918) (lf 3227913) (lf 3227913))) (node (node (lf 3825606697) (lf 1144039658604183652) (lf 3825606697) (lf 3825606697)) (node (lf 6107521091) (lf 9371972927815693402198) (lf 6107521091) (lf 6107521091)) (node (lf 909387) (lf 8560081960708442816524) (lf 909387) (lf 909387)) (node (lf 3547567) (lf 1153024869706203172) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1253509) (lf 3506559) (lf 8560262124484747264048) (lf 1253509)) (node (lf 1369155862660497448) (lf 810743594062610478) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 14430134467) (lf 1022424877619511318) (lf 14430134467) (lf 14430134467)) (node (lf 9445818464107209818288) (lf 1153043559927758862) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 14161240211) (lf 837768495663366196) (lf 1153043563148984382) (lf 14161240211)) (node (lf 94905178124558541550600218) (lf 7896125296833490157620) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 122610245066907) (lf 1022421581366280248) (lf 122610245066907) (lf 122610245066907)) (node (lf 2056379) (lf 972891874627551252) (lf 2056379) (lf 2056379))) (node (node (lf 999903581552459918) (lf 981896877879017548) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 11953832472922519257092) (lf 9371864826031473524794) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1062977070778040484) (lf 140752253116508) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3227925) (lf 8117504223624242528278) (lf 3227925) (lf 3227925))) (node (node (lf 3154468875) (lf 1144052852273938439) (lf 3154468875) (lf 3154468875)) (node (lf 100344827939109294114947140) (lf 9372081016405773746266) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1859755) (lf 1153029266142167052) (lf 1859755) (lf 1859755)) (node (lf 3260753) (lf 7674638259462424887334) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 286739) (lf 3424613) (lf 1153040263003439142) (lf 286739)) (node (lf 15906250917) (lf 1080962877219536948) (lf 15906250917) (lf 15906250917)) (node (lf 14027415751) (lf 1022435872064864268) (lf 14027415751) (lf 14027415751)) (node (lf 2072813) (lf 7231799294908138962958) (lf 2072813) (lf 2072813))) (node (node (lf 11476787339) (lf 117658348478550) (lf 8117504242315940200504) (lf 11476787339)) (node (lf 12550824099) (lf 8412553062806469427246) (lf 12550824099) (lf 12550824099)) (node (lf 103367511432038389123694614) (lf 1044959918455324698) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2056371) (lf 936838887815544852) (lf 2056371) (lf 2056371))) (node (node (lf 118759605084310) (lf 102263641554998) (lf 8191345275000580702288) (lf 118759605084310)) (node (lf 1548475) (lf 9298194940028278063156) (lf 1548475) (lf 1548475)) (node (lf 16980353229) (lf 1044959920737026108) (lf 16980353229) (lf 16980353229)) (node (lf 141304358953183) (lf 7231862349700968775702) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 125906229436579) (lf 1035945571099918422) (lf 125906229436579) (lf 125906229436579)) (node (lf 15503777987) (lf 9372026955618059157562) (lf 15503777987) (lf 15503777987)) (node (lf 62129454243941) (lf 891789696731086860) (lf 62129454243941) (lf 62129454243941)) (node (lf 3326247) (lf 7010609509406131847194) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1597603) (lf 3375473) (lf 7674692308155511570480) (lf 1597603)) (node (lf 26941189316623) (lf 1035930179480633402) (lf 26941189316623) (lf 26941189316623)) (node (lf 999913480043151502) (lf 1022438071222370318) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 2089199) (lf 7305703364793423233038) (lf 2089199) (lf 2089199))) (node (node (lf 1171471) (lf 139648580960261) (lf 8560172059089269456956) (lf 1171471)) (node (lf 101716973740197) (lf 8486484154289517969454) (lf 101716973740197) (lf 101716973740197)) (node (lf 9076798002144061571222) (lf 1022418281623388198) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2023655) (lf 990888681219162132) (lf 2023655) (lf 2023655))) (node (node (lf 120407194820755) (lf 139646432886789) (lf 120407194820755) (lf 120407194820755)) (node (lf 69823216672815) (lf 1080976068271767606) (lf 69823216672815) (lf 69823216672815)) (node (lf 17114587295) (lf 1130525565414785092) (lf 17114587295) (lf 17114587295)) (node (lf 141304291885296) (lf 7231916392896497319958) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 8486285992611741450374) (lf 1135026961791287386) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14027399367) (lf 9298194953222417596492) (lf 14027399367) (lf 14027399367)) (node (lf 15638241481) (lf 1153011673955860492) (lf 15638241481) (lf 15638241481)) (node (lf 3309881) (lf 6936768495413189017636) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1237127) (lf 3375485) (lf 7969876242132420296752) (lf 1237127)) (node (lf 96218744414351) (lf 1080983767940464730) (lf 96218744414351) (lf 96218744414351)) (node (lf 1080978823225868432) (lf 124809065988116) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 141303419347177) (lf 1153024868229808142) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 14026940557) (lf 1035923580733145134) (lf 1153042463503122492) (lf 14026940557)) (node (lf 3825655861) (lf 1026919677798301748) (lf 3825655861) (lf 3825655861)) (node (lf 51133398278171) (lf 1130506872374657072) (lf 51133398278171) (lf 51133398278171)) (node (lf 140753999036600) (lf 990895278289027092) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 105014032031895) (lf 1080966172666970119) (lf 105014032031895) (lf 105014032031895)) (node (lf 466993) (lf 1080990361923141686) (lf 466993) (lf 466993)) (node (lf 1859779) (lf 1130525566220091472) (lf 1859779) (lf 1859779)) (node (lf 3178765) (lf 8117414151631694954518) (lf 3178765) (lf 3178765))) (node (node (lf 11879653543) (lf 1135033558995271782) (lf 11879653543) (lf 11879653543)) (node (lf 14698520779) (lf 9298239994716249522262) (lf 14698520779) (lf 14698520779)) (node (lf 614443) (lf 7231952416195958210572) (lf 614443) (lf 614443)) (node (lf 3342661) (lf 1153029267752779812) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1384593) (lf 98966650126341) (lf 1153043562209460272) (lf 1384593)) (node (lf 132503030849705) (lf 8412526041208705155118) (lf 132503030849705) (lf 132503030849705)) (node (lf 14832836819) (lf 1022435872735952918) (lf 14832836819) (lf 14832836819)) (node (lf 958563) (lf 828744798566531092) (lf 958563) (lf 958563))) (node (node (lf 1243022085866012676) (lf 981883683739484212) (lf 8560226106682844512324) (lf 1243022085866012676)) (node (lf 105016045559963) (lf 9298077846437966217268) (lf 105016045559963) (lf 105016045559963)) (node (lf 9224371956933029609626) (lf 1130517868027969592) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 14020088513050675347548) (lf 140751447654420) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 2617548835) (lf 1035940073407561804) (lf 2617548835) (lf 2617548835)) (node (lf 13490495683) (lf 8855401027962940342330) (lf 13490495683) (lf 13490495683)) (node (lf 57731273252903) (lf 140752723886174) (lf 57731273252903) (lf 57731273252903)) (node (lf 3162391) (lf 1153040261929697302) (lf 3162391) (lf 3162391))) (node (node (lf 1400995) (lf 837765198806204462) (lf 1400995) (lf 1400995)) (node (lf 114912724082885) (lf 9372026978707803340900) (lf 114912724082885) (lf 114912724082885)) (node (lf 9224444023323630321834) (lf 1153040261258608652) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3277145) (lf 6936804525309719674918) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 1138821) (lf 3424615) (lf 6936804530807277813808) (lf 1138821)) (node (lf 12684927117) (lf 112160789856310) (lf 12684927117) (lf 12684927117)) (node (lf 14027382927) (lf 1044959917515800588) (lf 14027382927) (lf 14027382927)) (node (lf 8523751535) (lf 1153003977508569102) (lf 8523751535) (lf 8523751535))) (node (node (lf 7453250302387237781643) (lf 119857371734106) (lf 8191327247407931654200) (lf 7453250302387237781643)) (node (lf 31339638579237) (lf 9371783754641110941742) (lf 31339638579237) (lf 31339638579237)) (node (lf 135804653084887) (lf 1022413883442593828) (lf 135804653084887) (lf 135804653084887)) (node (lf 1126035161941164210) (lf 792724797103849492) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 1270046982567772170) (lf 119855693643830) (lf 1153049061915164752) (lf 1270046982567772170)) (node (lf 16980091061) (lf 9372080995515052818484) (lf 16980091061) (lf 16980091061)) (node (lf 8523604055) (lf 1022424880303865918) (lf 8523604055) (lf 8523604055)) (node (lf 141304358756543) (lf 8560027923010472411158) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 8412526037914533249156) (lf 1135024762768031830) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1646665) (lf 8486466156383682871372) (lf 1646665) (lf 1646665)) (node (lf 62129454227497) (lf 140746883760140) (lf 62129454227497) (lf 62129454227497)) (node (lf 3244337) (lf 8560226083593100328986) (lf 3244337) (lf 3244337)))) (node (node (node (lf 172037) (lf 3482023) (lf 8560136023695180660784) (lf 172037)) (node (lf 91277957880799342247591950) (lf 963882481047224396) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 1071978770662473870) (lf 140754333843470) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 62129856913457) (lf 8191147080333092323342) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 96217938927759) (lf 810743599364210734) (lf 1153030368875036732) (lf 96217938927759)) (node (lf 101167217918116) (lf 8486529190285791756334) (lf 101167217918116) (lf 101167217918116)) (node (lf 1777753) (lf 1130507971215212582) (lf 1777753) (lf 1777753)) (node (lf 16577781975) (lf 846777889042399252) (lf 16577781975) (lf 16577781975))) (node (node (lf 8043618172539877081226) (lf 918836587491065914) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 140200551768223) (lf 1035945568885194806) (lf 140200551768223) (lf 140200551768223)) (node (lf 778329) (lf 1022431477910601798) (lf 778329) (lf 778329)) (node (lf 3326211) (lf 8191147084731138834454) (lf 3326211) (lf 3326211))) (node (node (lf 1384489) (lf 1144034160575987719) (lf 1384489) (lf 1384489)) (node (lf 14564270277) (lf 9372081008709192351820) (lf 14564270277) (lf 14564270277)) (node (lf 8855486620552901755048) (lf 6789194529629104635916) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3473723) (lf 1153018272636338212) (lf 3473723) (lf 3473723)))) (node (node (node (lf 598057) (lf 3473789) (lf 8560181059691454447664) (lf 598057)) (node (lf 8781505959783715651750) (lf 1080989265498603620) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5839151123) (lf 127558583386132) (lf 5839151123) (lf 5839151123)) (node (lf 132507057660081) (lf 1153029266276384782) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1543675923) (lf 1080959577141149742) (lf 1153030369009254462) (lf 1543675923)) (node (lf 12416622761) (lf 7527109350565335220276) (lf 12416622761) (lf 12416622761)) (node (lf 104576584825608357357961242) (lf 1022425978875985968) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2056315) (lf 990896377800671252) (lf 2056315) (lf 2056315))) (node (node (lf 122608365592731) (lf 1144016568389681157) (lf 122608365592731) (lf 122608365592731)) (node (lf 5570617411) (lf 1144046255204073526) (lf 5570617411) (lf 5570617411)) (node (lf 57731139018789) (lf 1022439175700070488) (lf 57731139018789) (lf 57731139018789)) (node (lf 3293453) (lf 1153025968278323222) (lf 3293453) (lf 3293453))) (node (node (lf 12416524453) (lf 1144040758250029158) (lf 12416524453) (lf 12416524453)) (node (lf 1663115) (lf 8855464095949909688410) (lf 1663115) (lf 1663115)) (node (lf 2056429) (lf 1153022669072302092) (lf 2056429) (lf 2056429)) (node (lf 3260743) (lf 8191291207615796346916) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1646761) (lf 10603642885) (lf 8117414170323392626744) (lf 1646761)) (node (lf 1080961229026295952) (lf 837765192095285294) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 120960776290500) (lf 1044959918186889238) (lf 120960776290500) (lf 120960776290500)) (node (lf 974931) (lf 990874387567788052) (lf 974931) (lf 974931))) (node (node (lf 1252047976952643590) (lf 1026919677798285319) (lf 8117504250012521594950) (lf 1252047976952643590)) (node (lf 9224227824150620029098) (lf 8855401024664405458996) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6241869901) (lf 1044959920468590648) (lf 6241869901) (lf 6241869901)) (node (lf 114852565098911132447113276) (lf 140752387293204) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 11476983971) (lf 1135019264605519877) (lf 11476983971) (lf 11476983971)) (node (lf 13758963909) (lf 8486484160886587736122) (lf 13758963909) (lf 13758963909)) (node (lf 131407277777063) (lf 639588114242846732) (lf 131407277777063) (lf 131407277777063)) (node (lf 3293463) (lf 1153043560464629782) (lf 3293463) (lf 3293463))) (node (node (lf 12550791339) (lf 1026916383156109358) (lf 12550791339) (lf 12550791339)) (node (lf 114912724033677) (lf 9372081023002843512934) (lf 114912724033677) (lf 114912724033677)) (node (lf 7584194637) (lf 675618010907705358) (lf 7584194637) (lf 7584194637)) (node (lf 3440987) (lf 8560118003799113007142) (lf 3440987) (lf 3440987)))))) (node (node (node (node (node (lf 90119) (lf 3318163) (lf 7231979452087373643814) (lf 90119)) (node (lf 12685025451) (lf 98966650142772) (lf 12685025451) (lf 12685025451)) (node (lf 130305886822541) (lf 1022399588180606988) (lf 130305886822541) (lf 130305886822541)) (node (lf 16980517101) (lf 990869989521260558) (lf 16980517101) (lf 16980517101))) (node (node (lf 1812062219) (lf 102265185673274) (lf 7969849224932702535736) (lf 1812062219)) (node (lf 3557187603) (lf 1035923578652377134) (lf 3557187603) (lf 3557187603)) (node (lf 1761367) (lf 1022425977399590938) (lf 1761367) (lf 1761367)) (node (lf 111830139851395718072385586) (lf 1044919782924828692) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 7895918115861830975622) (lf 1080962875676033076) (lf 1153042464174211142) (lf 7895918115861830975622)) (node (lf 1548349) (lf 8855419039062914973748) (lf 1548349) (lf 1548349)) (node (lf 16980353243) (lf 1022424880169648188) (lf 16980353243) (lf 16980353243)) (node (lf 1139548160517701820) (lf 7231817313704694988822) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 10773132748219717271556) (lf 1144026464464650316) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 12027736542807803314182) (lf 8855464078357723643962) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 135805189808295) (lf 675616911396077580) (lf 135805189808295) (lf 135805189808295)) (node (lf 3195173) (lf 6936768489915630878746) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1335431) (lf 3260777) (lf 8117396151526836600880) (lf 1335431)) (node (lf 1062952877965000868) (lf 131951999451190) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 13624729743) (lf 1022408384407977998) (lf 13624729743) (lf 13624729743)) (node (lf 16175194343) (lf 1153011674090078222) (lf 16175194343) (lf 16175194343))) (node (node (lf 9731940491) (lf 126454441500774) (lf 7674701321951836094524) (lf 9731940491)) (node (lf 31339638464533) (lf 8855355985369596788782) (lf 31339638464533) (lf 31339638464533)) (node (lf 118211661586583) (lf 1022425978070679588) (lf 118211661586583) (lf 118211661586583)) (node (lf 8523800679) (lf 140748628738068) (lf 8523800679) (lf 8523800679))) (node (node (lf 14698143899) (lf 131950321729590) (lf 1153049062452035672) (lf 14698143899)) (node (lf 8523341883) (lf 1035930175722176566) (lf 8523341883) (lf 8523341883)) (node (lf 122610245099679) (lf 140752723623998) (lf 122610245099679) (lf 122610245099679)) (node (lf 9445881521099733975230) (lf 7305658333195195957270) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 88859811084653856798556166) (lf 1144031962157006934) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5436416069) (lf 8855419052257054507084) (lf 5436416069) (lf 5436416069)) (node (lf 15638257893) (lf 7674521151578461880332) (lf 15638257893) (lf 15638257893)) (node (lf 3522869) (lf 1153049058291286042) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1613957) (lf 3473779) (lf 7969849220534656024624) (lf 1613957)) (node (lf 105015240155303) (lf 1144026466142371916) (lf 105015240155303) (lf 105015240155303)) (node (lf 7583965257) (lf 124807320944660) (lf 7583965257) (lf 7583965257)) (node (lf 13577312605488242360368) (lf 7674674275065304383502) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 11745222795) (lf 837765197262700590) (lf 1153035866433257532) (lf 11745222795)) (node (lf 31339772698647) (lf 9298194936729743179822) (lf 31339772698647) (lf 31339772698647)) (node (lf 14564384921) (lf 1022438072832983078) (lf 14564384921) (lf 14564384921)) (node (lf 16577798329) (lf 990893079265738772) (lf 16577798329) (lf 16577798329))) (node (node (lf 12617728140) (lf 1026922978548154426) (lf 12617728140) (lf 12617728140)) (node (lf 139650795946142) (lf 1035947767908483126) (lf 139650795946142) (lf 139650795946142)) (node (lf 1585318752055656528) (lf 140752723689542) (lf 1585318752055656528) (lf 1585318752055656528)) (node (lf 3383707) (lf 7674674279463350894614) (lf 3383707) (lf 3383707))) (node (node (lf 3288670245) (lf 1080989262411497479) (lf 3288670245) (lf 3288670245)) (node (lf 1663051) (lf 9371927891819419615318) (lf 1663051) (lf 1663051)) (node (lf 892971) (lf 7969786150348663422988) (lf 892971) (lf 892971)) (node (lf 3408193) (lf 7674692301558441803812) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1384583) (lf 3408255) (lf 8560226095687728234544) (lf 1384583)) (node (lf 1450033) (lf 1135039058096914544) (lf 1450033) (lf 1450033)) (node (lf 1728707) (lf 1022418280549646358) (lf 1728707) (lf 1728707)) (node (lf 9445818464107210014928) (lf 1153040261392826382) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 12013723795) (lf 1144009971924451374) (lf 1153040264614051902) (lf 12013723795)) (node (lf 33539064487979) (lf 8855274923874838855732) (lf 33539064487979) (lf 33539064487979)) (node (lf 121510733439131) (lf 140752723509296) (lf 121510733439131) (lf 121510733439131)) (node (lf 2072827) (lf 936857579513495572) (lf 2072827) (lf 2072827))) (node (node (lf 855771350710796430) (lf 963882479369502796) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 8338874188302428700867) (lf 8486421110491804434490) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 130307766132933) (lf 1022439175968505948) (lf 130307766132933) (lf 130307766132933)) (node (lf 3260687) (lf 7674737329858134196246) (lf 3260687) (lf 3260687))) (node (node (lf 1400875) (lf 1144046255808168048) (lf 1400875) (lf 1400875)) (node (lf 44535388872717) (lf 9371981937213971415130) (lf 44535388872717) (lf 44535388872717)) (node (lf 1958091) (lf 1153025967607234572) (lf 1958091) (lf 1958091)) (node (lf 3490125) (lf 1153049058962374692) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 155659) (lf 3490145) (lf 1153030367398641702) (lf 155659)) (node (lf 12684976269) (lf 981883685417205812) (lf 12684976269) (lf 12684976269)) (node (lf 8707854109071898132620) (lf 1022424876948422668) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906676941) (lf 6124994650483552600078) (lf 15906676941) (lf 15906676941))) (node (node (lf 11476770955) (lf 112160789856263) (lf 8560172056890246201400) (lf 11476770955)) (node (lf 12550840499) (lf 7527109347266800336942) (lf 12550840499) (lf 12550840499)) (node (lf 47834326425623) (lf 1022438072027676698) (lf 47834326425623) (lf 47834326425623)) (node (lf 2023603) (lf 846766893925957652) (lf 2023603) (lf 2023603))) (node (node (lf 12416393367) (lf 1144013270325116980) (lf 8191327260602071187536) (lf 12416393367)) (node (lf 8389107765) (lf 9298185932829023305780) (lf 8389107765) (lf 8389107765)) (node (lf 16980353229) (lf 1130517868296405052) (lf 16980353229) (lf 16980353229)) (node (lf 14093884496544902398014) (lf 6789140491931134230550) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10773348927599102173188) (lf 981902375571374166) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 15503794375) (lf 9298194943326812946490) (lf 15503794375) (lf 15503794375)) (node (lf 9076843046387410583718) (lf 828739301008375820) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3162407) (lf 1153018271965249562) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1597579) (lf 3391851) (lf 7010609521500759752752) (lf 1597579)) (node (lf 1062952877964951692) (lf 963872585442574394) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 16040648847) (lf 1022424877082640398) (lf 16040648847) (lf 16040648847)) (node (lf 17114718439) (lf 6936768483318561112078) (lf 17114718439) (lf 17114718439))) (node (node (lf 1187981) (lf 138549069389948) (lf 8560145037491505184828) (lf 1187981)) (node (lf 93091568025196665124454420) (lf 8855401021365870575662) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 135804116066455) (lf 140752723410980) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986798647) (lf 882802288551657492) (lf 7986798647) (lf 7986798647))) (node (node (lf 14698111115) (lf 138547391594550) (lf 14698111115) (lf 14698111115)) (node (lf 34638576148527) (lf 963882476215304246) (lf 34638576148527) (lf 34638576148527)) (node (lf 17114587351) (lf 1022435875822960708) (lf 17114587351) (lf 17114587351)) (node (lf 141304359002353) (lf 6789194535126662774806) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 127005338443943) (lf 1080983766262743130) (lf 127005338443943) (lf 127005338443943)) (node (lf 7047094345) (lf 9298185946023162839116) (lf 7047094345) (lf 7047094345)) (node (lf 15638257833) (lf 6789140486433576091660) (lf 15638257833) (lf 15638257833)) (node (lf 3522871) (lf 7674593222366639472676) (lf 3522871) (lf 3522871)))) (node (node (node (lf 319495) (lf 3449251) (lf 1153025970023153712) (lf 319495)) (node (lf 131404458762415) (lf 1144031963700510806) (lf 131404458762415) (lf 131404458762415)) (node (lf 16174948553) (lf 124808529051668) (lf 16174948553) (lf 16174948553)) (node (lf 141303419363537) (lf 7969840194643703595022) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 11879456911) (lf 981880385204600878) (lf 1153040264479834172) (lf 11879456911)) (node (lf 93696104730989123407855638) (lf 837768490630168628) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1777817) (lf 140754334040102) (lf 1777817) (lf 1777817)) (node (lf 17248755897) (lf 882808885621522452) (lf 17248755897) (lf 17248755897))) (node (node (lf 120958896783500) (lf 1035930175722176519) (lf 120958896783500) (lf 120958896783500)) (node (lf 4094107697) (lf 1080989262411497526) (lf 4094107697) (lf 4094107697)) (node (lf 811043) (lf 1022438075651555408) (lf 811043) (lf 811043)) (node (lf 3260681) (lf 1153022669743390742) (lf 3260681) (lf 3260681))) (node (node (lf 7046832169) (lf 1144039658738401380) (lf 7046832169) (lf 7046832169)) (node (lf 6107521035) (lf 8855473100950141190230) (lf 6107521035) (lf 6107521035)) (node (lf 909355) (lf 1153018271025725452) (lf 909355) (lf 909355)) (node (lf 3195205) (lf 8117423166527531106340) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1384581) (lf 3539327) (lf 1153040263674527792) (lf 1384581)) (node (lf 11879702697) (lf 6862999539014284247086) (lf 11879702697) (lf 11879702697)) (node (lf 14430134419) (lf 1022425977131155478) (lf 14430134419) (lf 14430134419)) (node (lf 9445818464106941382832) (lf 1153049057485979662) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 945853788618670227) (lf 837768495797583924) (lf 1153049060707205182) (lf 945853788618670227)) (node (lf 94905178115550791936065562) (lf 8043699249423435006004) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 122610245001371) (lf 1022424879901212728) (lf 122610245001371) (lf 122610245001371)) (node (lf 2072701) (lf 990906273405468692) (lf 2072701) (lf 2072701))) (node (node (lf 999903581552427150) (lf 981896878013235276) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 97926681079912863791333380) (lf 8043744288718243676218) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1044961022799544484) (lf 140752723869788) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3277077) (lf 8191291199919214952470) (lf 3277077) (lf 3277077))) (node (node (lf 3959775267) (lf 1144052852877934716) (lf 3959775267) (lf 3959775267)) (node (lf 100344827885064449117683724) (lf 8855473108646722584676) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 2056395) (lf 8560226075896518934540) (lf 2056395) (lf 2056395)) (node (lf 3408215) (lf 7969786164642314584102) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 548883) (lf 3457381) (lf 8191345251910836518950) (lf 548883)) (node (lf 12685025421) (lf 1135006072748081204) (lf 12685025421) (lf 12685025421)) (node (lf 14966989003) (lf 1022438071088152588) (lf 14966989003) (lf 14966989003)) (node (lf 1941709) (lf 7674521152677973508110) (lf 1941709) (lf 1941709))) (node (node (lf 13624270987) (lf 119857371365381) (lf 8191291218610912624696) (lf 13624270987)) (node (lf 12550824083) (lf 8486340039101441851438) (lf 12550824083) (lf 12550824083)) (node (lf 122610110882003) (lf 140752723329050) (lf 122610110882003) (lf 122610110882003)) (node (lf 1859795) (lf 990882084149297172) (lf 1859795) (lf 1859795))) (node (node (lf 1269787) (lf 112159112134710) (lf 8560280156475442823248) (lf 1269787)) (node (lf 16980091067) (lf 9371981916323250487348) (lf 16980091067) (lf 16980091067)) (node (lf 1826911) (lf 1130531062436134972) (lf 1826911) (lf 1826911)) (node (lf 141304358953151) (lf 7674584207470803320854) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 12148088997) (lf 1080981567239487574) (lf 12148088997) (lf 12148088997)) (node (lf 127008023044291) (lf 9372080998813587701818) (lf 127008023044291) (lf 127008023044291)) (node (lf 57731273498697) (lf 936825693675880460) (lf 57731273498697) (lf 57731273498697)) (node (lf 3359023) (lf 8117414153830718210074) (lf 3359023) (lf 3359023)))) (node (node (node (lf 7158066364012550996100) (lf 3408241) (lf 7969840213335401267248) (lf 7158066364012550996100)) (node (lf 61026184060967) (lf 1080966175754420282) (lf 61026184060967) (lf 61026184060967)) (node (lf 1071971074081079438) (lf 1022439170734014478) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 17114718383) (lf 7674638246268285353998) (lf 17114718383) (lf 17114718383))) (node (node (lf 148435076464646) (lf 139648581017726) (lf 1153029269363392572) (lf 148435076464646)) (node (lf 103916265447589) (lf 8855419035764380090414) (lf 103916265447589) (lf 103916265447589)) (node (lf 9076770979996205891734) (lf 1022420480646676518) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2023639) (lf 999895880608120852) (lf 2023639) (lf 2023639))) (node (node (lf 102815008776331) (lf 139646903238710) (lf 102815008776331) (lf 102815008776331)) (node (lf 105015911243935) (lf 1135019264605519926) (lf 105015911243935) (lf 105015911243935)) (node (lf 1144036915530088606) (lf 1044959921273897028) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 3162371) (lf 7305703369191469744150) (lf 3162371) (lf 3162371))) (node (node (lf 1035920284480454790) (lf 1135026961187028999) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14564270279) (lf 9371981929517390020684) (lf 14564270279) (lf 14564270279)) (node (lf 15638241449) (lf 6494001588452941152268) (lf 15638241449) (lf 15638241449)) (node (lf 3359035) (lf 7674638258362913259556) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1368199) (lf 3391869) (lf 8560172052492199690288) (lf 1368199)) (node (lf 105015105904783) (lf 1135026963469008986) (lf 105015105904783) (lf 105015105904783)) (node (lf 1728595) (lf 124809334456340) (lf 1728595) (lf 1728595)) (node (lf 132507057856689) (lf 8117423154432903200782) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 14027202705) (lf 1035923580867362862) (lf 1153043563014766652) (lf 14027202705)) (node (lf 31339772813353) (lf 1080962874132054068) (lf 31339772813353) (lf 31339772813353)) (node (lf 52232909905947) (lf 1022421580829409328) (lf 52232909905947) (lf 52232909905947)) (node (lf 140753998905528) (lf 999902477677985812) (lf 140753998905528) (lf 140753998905528))) (node (node (lf 122606218076311) (lf 1080966174210916410) (lf 122606218076311) (lf 122606218076311)) (node (lf 1441185969646010416) (lf 1135033558256894006) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 1859747) (lf 1044959922079203408) (lf 1859747) (lf 1859747)) (node (lf 3195149) (lf 8560136009401529499670) (lf 3195149) (lf 3195149))) (node (node (lf 12416524455) (lf 1144040757645852677) (lf 12416524455) (lf 12416524455)) (node (lf 13758980235) (lf 9372026971011221946454) (lf 13758980235) (lf 13758980235)) (node (lf 109412288176133264657432618) (lf 7674674273965792755724) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3162439) (lf 7674737337554715590692) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1646737) (lf 98966650789940) (lf 1153049059767681072) (lf 1646737)) (node (lf 132503030849681) (lf 8855247898978539700270) (lf 132503030849681) (lf 132503030849681)) (node (lf 14564352197) (lf 1022438071759241238) (lf 14564352197) (lf 14564352197)) (node (lf 958547) (lf 846759197344448532) (lf 958547) (lf 958547))) (node (node (lf 151736094466052) (lf 981883683873701940) (lf 1153035866970128452) (lf 151736094466052)) (node (lf 103916399648923) (lf 9371864822732938641460) (lf 103916399648923) (lf 103916399648923)) (node (lf 9224362949183415074970) (lf 1022438074040942648) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 14020088513050675347516) (lf 1044953867785797652) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 11208532131) (lf 1035940073541779532) (lf 11208532131) (lf 11208532131)) (node (lf 13758931139) (lf 9298122885732774887482) (lf 13758931139) (lf 13758931139)) (node (lf 108203214782563847118798918) (lf 140754334498910) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3211543) (lf 8191345243114743496726) (lf 3211543) (lf 3211543))) (node (node (lf 1532075) (lf 918829992099020846) (lf 1532075) (lf 1532075)) (node (lf 114912724082829) (lf 9372081021903331885156) (lf 114912724082829) (lf 114912724082829)) (node (lf 1941613) (lf 1153042460281896972) (lf 1941613) (lf 1941613)) (node (lf 3342681) (lf 7010591501604692099110) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 1204357) (lf 3457383) (lf 7010591507102250238000) (lf 1204357)) (node (lf 15906349221) (lf 117658348077110) (lf 15906349221) (lf 15906349221)) (node (lf 16040845521) (lf 140752723214348) (lf 16040845521) (lf 16040845521)) (node (lf 7584210991) (lf 6493947546356924235790) (lf 7584210991) (lf 7584210991))) (node (node (lf 1155085) (lf 125354929586181) (lf 8191345261806441168952) (lf 1155085)) (node (lf 33538661834789) (lf 7896125293534955274286) (lf 33538661834789) (lf 33538661834789)) (node (lf 122610110881943) (lf 1022418281489170468) (lf 122610110881943) (lf 122610110881943)) (node (lf 8389566565) (lf 828753594659684372) (lf 8389566565) (lf 8389566565))) (node (node (lf 1270064574753816586) (lf 119855827861558) (lf 8191345279398627213400) (lf 1270064574753816586)) (node (lf 2072765) (lf 918836583665713206) (lf 2072765) (lf 2072765)) (node (lf 69825364451415) (lf 1130517868430622782) (lf 69825364451415) (lf 69825364451415)) (node (lf 140204310257855) (lf 1153011674626949142) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1368103) (lf 1135024762902249558) (lf 1368103) (lf 1368103)) (node (lf 4899528773) (lf 8855401037858544992332) (lf 4899528773) (lf 4899528773)) (node (lf 13282128667113555558440) (lf 6051207673089068548108) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3260721) (lf 1153035864151556122) (lf 3260721) (lf 3260721)))) (node (node (node (lf 303109) (lf 3539313) (lf 1153024870511509552) (lf 303109)) (node (lf 91277957943850287122169870) (lf 981896879556739148) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1712209) (lf 124805575901204) (lf 1712209) (lf 1712209)) (node (lf 62129454063665) (lf 8560081961807954444302) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10671497359) (lf 810743599498428462) (lf 7969930291925018607676) (lf 10671497359)) (node (lf 103366241173668) (lf 8855464071760653877294) (lf 103366241173668) (lf 103366241173668)) (node (lf 5973401673) (lf 1022424878693253158) (lf 5973401673) (lf 5973401673)) (node (lf 17249001705) (lf 855785088431357972) (lf 17249001705) (lf 17249001705))) (node (node (lf 12684845197) (lf 918836587625283642) (lf 12684845197) (lf 12684845197)) (node (lf 105015844126878) (lf 1080981565829988406) (lf 105015844126878) (lf 105015844126878)) (node (lf 778321) (lf 1022435875957178438) (lf 778321) (lf 778321)) (node (lf 3416479) (lf 8560081966206000955414) (lf 3416479) (lf 3416479))) (node (node (lf 2751782949) (lf 1144034161180262490) (lf 2751782949) (lf 2751782949)) (node (lf 15638012101) (lf 8412697199984778100822) (lf 15638012101) (lf 15638012101)) (node (lf 909421) (lf 6936768482219049484300) (lf 909421) (lf 909421)) (node (lf 3506491) (lf 7674674287159932289060) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1188989886728814596) (lf 3506557) (lf 1153030368069730352) (lf 1188989886728814596)) (node (lf 8781442908838841073806) (lf 1135032461027147876) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 6107586627) (lf 17181728788) (lf 6107586627) (lf 6107586627)) (node (lf 141303419314385) (lf 1153030365788028942) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1812111379) (lf 1135002771930857477) (lf 7969930293024530235454) (lf 1812111379)) (node (lf 12416622745) (lf 7896044232040197341236) (lf 12416622745) (lf 12416622745)) (node (lf 104576584825608357357895706) (lf 1022431476434206768) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1024123) (lf 140750239547412) (lf 1024123) (lf 1024123))) (node (node (lf 105014031999119) (lf 1144016568860000314) (lf 105014031999119) (lf 105014031999119)) (node (lf 13356277955) (lf 1144052852273938486) (lf 13356277955) (lf 13356277955)) (node (lf 107598678076773038304280644) (lf 1130525566756962392) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3326221) (lf 7674728322658879438870) (lf 3326221) (lf 3326221))) (node (node (lf 15637749925) (lf 1135039056419192944) (lf 15637749925) (lf 15637749925)) (node (lf 14698504387) (lf 9298185953719744233562) (lf 14698504387) (lf 14698504387)) (node (lf 1941707) (lf 7010609501709550452748) (lf 1941707) (lf 1941707)) (node (lf 3342663) (lf 8560226089090658467876) (lf 3342663) (lf 3342663)))) (node (node (node (lf 7379454317793767374980) (lf 10604290102) (lf 8191201146618365050936) (lf 7379454317793767374980)) (node (lf 1466419) (lf 918829986595913774) (lf 1466419) (lf 1466419)) (node (lf 14765719762) (lf 140752723296278) (lf 14765719762) (lf 14765719762)) (node (lf 974899) (lf 140747554865172) (lf 974899) (lf 974899))) (node (node (lf 10256777044238822162438) (lf 1026919680147488820) (lf 8560226107782356140102) (lf 10256777044238822162438)) (node (lf 9224227824150620029082) (lf 9298122882434240004148) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8389369947) (lf 140752723574840) (lf 8389369947) (lf 8389369947)) (node (lf 141304224522429) (lf 140753058463764) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 12013854883) (lf 1135019265209892940) (lf 12013854883) (lf 12013854883)) (node (lf 15369609413) (lf 8855419042361449857082) (lf 15369609413) (lf 15369609413)) (node (lf 135805324288199) (lf 5534662810227242549260) (lf 135805324288199) (lf 135805324288199)) (node (lf 3162395) (lf 1153049058022850582) (lf 3162395) (lf 3162395))) (node (node (lf 11745452171) (lf 1035923582410866734) (lf 11745452171) (lf 11745452171)) (node (lf 130306960662733) (lf 9372081028500401651824) (lf 130306960662733) (lf 130306960662733)) (node (lf 8389501029) (lf 738668406630416398) (lf 8389501029) (lf 8389501029)) (node (lf 3473755) (lf 7010609516003201613862) (lf 3473755) (lf 3473755)))))))
set_option maxRecDepth 524288 in
private def p37767 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c42925c3990b11492643187b7248f1b84386867f05d149168a18854a4871b9419191b0a483116428c84daa47f1a9c310870aa47b17ac34b84f6a4770ddc01b52398b2a190a91bc44b086d48d61df807ea26b0f54232850509ed44ce3769133060644d414a829723d144f618b86ed0c2644f23bfc8510efd466e8cd805ea2671bb42f98201040644ca3dac8070f6948ce3048666a3cb18748f248318c3a1c2a2ebc8310bad48c63148722a45f182c916c3db240148ae316825ca4531aec39148578dbe1aa438743d78dda1a6c14a829707ae13e239fc73f10ad473637183c90c064732913c69f0e8f1d1c42a86f6a44b07f42fa521b819210e28f2c6e30ff6486c8f252238d3611fa910c6ed03fa0ce431b82fd0d1e1caa90ec6172439487e0fb8315243b02cc115521b8ff21c2c3a3867310aa1bd290cc8650ff1479637184df09ba17348f252178dc21c4290ac5130e09484e42b88590f8d48463159188901f1aac38747fb8dbe218c43387470e7e21543fd92108e871d0c407521189be13742e286770de9483e072810ca41b1874355870aa417119c2348036a4131bb419d872a8f2f468c3cb5207816a10e2902c8350c8912e60d58264896712e434684b2a407189437086ab066a1c32900c62b0be947fe1ee83d9006d47f637086f523f746d48fcc6e10d4e1884386457b8a9615ea8fbc5530c620e6435e8590a3eb0f448e851f386721c928f8c1d903a615b28f7c5530aae06d2416c747105a175a8f6c5d710aa219441648018e8620028f5c8590ff547a61f083d787be00da1e9c3d707a600da5fdcbfb0ff5479e8de8868a3cb19f438551e38aaa155c01b51e188d6149c27c51df90ba1f9641e87e4a3bb10fc21c51db826604dc01b51d98c86475e42b8859106d475689f8834a3a7118c25b51d18c2e46228e7c3c90dc24736433873f0ff6218c3a388550a021bd433b84daa39718748e4c6e10e19469e37691a6a38f03240fe833704c147162a886112311470e0598228a36b468c43147418dc21c4c43487410f56219c39f87b903d60a248da82e923830d3c16651bf8f3246f6427881ca37707ac11d482f905e175a8dcc22d236f034c13e51b58e26468411d51b3816608b28d8c28905d146be0f5828905e11c2e370870aa35b136c1f891ab8ff221943f051a983d609a411d51a7824a0c128d2c7f92347219442a479b907a1e6a8d0c79b107a21aa8cfc1b30c6606da8cec057036618cc8bc519b90661d3a125c0570afa092c0da5199808a074c0bb819ca32f015c0ea82470365465623584f2a3270a3c17e51918d1e1a6c2584497892e127434e518f8b060ee425445858aa616142fa518da31217d4375813ca31707540e98226a3131bb40fb85f4a30707cc8c14001802600041b644a980ae12a28c3c05703ae01fa8c2c3d50be912a60db80350735129625484a50d39460e319825ea30301641dc807ea2ff0afc170517d8c2e089a8bdc8530f0d45e60e9805702ee06da8bbc05703aa06e23ebc8510fad45ce36f87b70f7e1d1c3a188551002137426f86770b8a1bf28b7c3c300fd45b642a87470f6e210417485d30d0d17062e085c70d0e0ba4422884f0f7545a631c843ca2bb04d409c8036a28721943db51378dc20a2435582f122ae1c32898d16f0a8d2fee39f886697df44c427c4be3872600da589c0c904c11f2e5318bfb0dc245cc8ba8bf9162621543a387b70ff2218c5d98be3226e19f48a187ca97671bac284915c962745d45fc8bfb0dc245e45898bb322f60c648b48bef0bfe1bd427d850322da45da8b4c19b057e0a3c8b4517b86321a7c5f7830b03362e348adc28f057d2ece8ad869f17de1544308819b0ae20dfc5d986030a061bea8bcc6a1061e456e37c915b09fe2f8a8bbc31902a145a68b48b8ca29b1b9c8a651758c2a1b9c18f914ca2e7145c8ba515d824e14ac1ed84f4979f15442b547cb8f9645d437089d122ba2f3c354870b226e18643128be3158a1bac1ed80c909f210e421e8471076a0e6a8aec7cb22ba45cc5f1515d8f9645d48ae9136a2eb146c28e8be3179e1bac8a3c127228d450e08b812717c613fc26e51378dc21c2c2e6870f064213fc26d913722862e323e5c6e10a2e14ac5f184ff0a622f3c35484590f9545ce37591468f971c2c2e684da8e8b1d143e55171877a1b4a8b7d13f101144e63739138a2db02cc5d9516b8df6171c1745169a2d20c2c37c516989fe2f8c185915aa2cf1bac235852307b613c28b2c6eb08d6148c1ed84f8a2c7066c8b0c55106fe15c28afc6ed03ee0c0a8aec6ab16a9456e37c86f709f6140c2fb85ff17662fbc059837f07aa10428acc6e122b1454e37091530e8e21548a587b90e7e219c8acc70f0e2219cc2df86f6a2970bac33c914aa2af219c8aac8590f71454e37087b710c60bac33f870ea2a30a0c174514f8a261c028a6c5130e0d452e17685c70ded452637087f90ff61d1c39f885510ce1bd42df870aa26f1bb4370870b226e173431284df158a045c0fe8304a28f0f6c23584f8a28b175c433882f90b220ba8a1c6850b9e172c8a1830b05d1450e1988b54a2831f1489fc86510c544f62878706a27707dc18051398c2a1c1a89bcb550d560a544e8870f0e160c8419a861914c62b140fe80c904ca09840ea81b6a26b13dc34d8302a26713dc898c47108e600da897c50709e1) (ReplayFast.packedGroup 6 0x4ab2411c043008a208a40ec0450ff30a3c18982be8f73010c022827303e608a23ccc7f90b52274c47086230b26011c4ba89c90a921b7494e892f0d5e068c2bc881b103a207c42c884f107a1ee43cc87ad255a242495288e100860114133823b03ce07ac116831112b14ab614082d505994aae2f4866ca5531a6c24052a78f361ef294ec32d253a1acc4f552a580860114114822f03ce07dc1838959248624ba951c1bf19954a06940805ea543017c94080a4a53f0c544ac482383ee208a94ec321065a27ac7fcc6290e493ea602280471f523ff42ae8ff8a537189c2c547f98dba1fe44f586b3246214d4457500da2861f123fcc62b0cce10fc3fc868d0d4a1ad435b89d3133a188428e870b10c6219440480470902120c25e84fb0a8d34ee2a48045008e3ec42bc855d20191fe636e80470c56199c21f844b0da613144ce8d3b097a25fc3fc89b5936a46ae232850909051fe637083c908b213f426d87f910ca20242a35147a3560fb269dc5170a36147445789b5228e26724bac5510b6215aa411c31504591e1e28884108dbb17c441186dd008a010c3c3929b0086011c2f7840d1a7625fa3c3c6dd0086011c41185a90f0e17bc2ff869f253a103402180470dd225d469d898692eb010c02386eb0dda34ec4ba893d12da0c9c27f91fca53b1b740218045104617c494dc663045149be26284b0902f20f440b4d3b9ab634ec1f38c209a0318842bb474d909a1d3402f47eb8fd6017a36ec8230dba49bc36885e50cda09cc680527580be49d40c352998d3e17fc2a482bd0576061418385610dee34a640a884f10b5340668086e90dda0d041a58d28a52b043c03f5213848e06d23bac8510ee932e602c84369087216442186868dbb1e1c65c88230b26484c34f85ff0a921b74349848108fe0da427d855f102a213c42d86f48e9f1d3c02f476b90a61daa943c05f01424a063ab874aa4271b4433192811a0132f606e80fc9973208c2d485bb0b261e1c94386eb0dd21b7434485f10bca32f43368cb90dae4a549098451099e01fa94bc1110209484e2a4805300ae26e44f789d504be188435388e31266068c28d92130af132e694a8cb8999f333c5cb832d1535333e1938ccea52b1ba43769269172e4a4e1918b5ea5231a9c3578b5ea51b0a0c1448ad8a4fb0b3c4348d17909e1eaa65cc8230da2179465e866d0b5216ec3c39287252232e40328d1724fa06dc01a85590d26112c94652918bca32f4947c4510cd94a361c0848099731ba42f885e500fe461c02989ef04be32e2945c6a3108b213c42286868ec321443b0527d8dd217c42f286ed24e7097c12e926d81920d0a68bc6e90dda49b265ec8230b5216ec37486ed1a2e49a465e526d868234a2934c32706562caa6bdc6a70c4212dc6bd84b4a427479c3894d7b8a2e0e0c38991e70aed32e637486ed068227544718933065a32e26a4d24d0f79345e13986e90dda2e5c566832517fa27bc9398b5e999f0c94566475790a61d5a65ecd29196309cc1a048238f0e4a1c34886890bca19a433386d51046078406b8ccf196201fc8c380590b1632f44ea4ccf999e32c602280471af632c42ae8d3a999f035c34486d503c2099c411807f230e179434886890b16016434f85ff0daa0b4c37486dd0dda32f44a889dd06160c9c1ab92130ded32f66bd8ccf0aea352265cc1a319791e1e94386910d1217943c3926924da16c433486670ad61b542b681e101ae011c03f918719721bb468d8d0b861e0c2c0cd88ee9973179434886890b16016437689d512b632e4184819b121532e668b8cb90aea342a936d2870bca49f4936928983c216ec33452878d1217942dc8667250b0f04369526d8f0e49b468d835319d149b693487870dda4a1468d830b1292251c9365285a4d227244e5926ca4fb1e1c93e8d1aa50702bc11552698f0e1bb44118d1b24d249f61a88d00a4d316c416f926917120c24587526985be16c4187830b15c5208e34486d302261b523c3c6890f0e1b5493485e51a0249f4941866d10461a2436a85b90b7617bc2f2827b00fe46040298436a507198c940c35519d149fe28d8bbea4fb1a243c3927b899e1b5a93cc9ab135201fa939c1a30dd21bb41a09272a4ef017c0c49275a2f61d2a939c1b9197949c68aa87a88f0f1e1c2d4926924e249cc6748273042232c40df9177199d49ce0e081c7199e32c415b9198a4e31e1c36885b924d249c42f2866d24e6318401e8d650d26120402383fb07020d7c6a4814300a20e8c64c805f01be1d3e3a780f310661dba939c69308fd49c63c386630da249be6b285451ab51fae3a6884d0fd549b613d807e9047356c2f780470086103469d8c2107ce25c23c3c6890bca18ec33486670da6078406b83c1022635ec10b8211184232c401d81cb24da168c41188530f0e063c14d82e0a4db0e941d58d491a760164023807e8f1321343c4526b939a273c03f52698d2217942d88669042215b2933c0d100fd45068a08356a4cb044c03f526384e649863168260a4bf049489dc3152275497614b829507a547ce374863723e51f063e087cd1005496e37486b90c5e1c9292cc6e50662203a92bc6eb0a0e1c0292ac1ef030d453e373914e8e231b8c28d87108fe3213c3f8512f88ca44ba929c11303c2035c03f52518f9a1f02927c7ad249b20f440f51b18dca0cc48d84711864e)) (q (ReplayFast.packedGroup 6 0x2ea0d3c04f034d06a602781a8834b013c0d240f7807a03da1b9c04106e5063e01f818e81eb00f407a40f3807a03ca1c3c051070d0e160288384871301441c4470f8dc21c3a2bcc54b0af11f8e42c87e290272164409475190ca1d4240cc86510311ce641987388fa720cc3e9478b90661e2a3adc8330eb5204641988268f3f20cc3cf476790661d9a3f6c8330fd91f7641987dc8fb7213441247d1909a1f423c8c84d0f211de642687788edb21343b647cd909a1f6a3d7c7cd0f5d1e9e3e687a68fcf20443f345d7907a175a40ac83d10751e9642787a48fab213c40a47c38f861f52414c7c310551fde3e187f68fbf1f0c3ef4807900e20a23d0c8070f411e4e40387928f1b201c3c647cf90a61f3a04bc851012d1e3e428878e8d0f212c343484190921a1a3a9c8470d0d1d46420868680bf1d4c02f474b8ea2017a3a4c74b00bd1cf63a4805e80371cf400d47398e72006a39dc73b00350ba637282e885e31b9417842eb8dca0baa177c6e505dd1bd636f86f48dfb1b7c37e46fb8dbe1bea389c6e10e25137e37184de89c71b8c27144db8dc6136a26ec6e309b9138637184e08ac315242b045638a92158a2b2c5490ac945c63059170a52f015494b4d498dd235227fcc6e91ff14a6e2a9929aa5a3112c96852c78c124b1a90fc617243d1b7637386dca2771bb489d525f8dda497a931c1f324c548c63749230a4531ba4914424b83aa092a8cec1d32339467e02b919ea42b1b9c90a51f18aa247c28e3c639238d483e02a920ea3c31bac8f051958dd646528c9c6ed2325463e0ec918e8367015c0d941b580ae06d20dbc057036d06ee02b81ba873701641cd47278dd21c9a392c6e90e491ca637487288e471ba4391472b8dd21caa0dcc057037113d637584f489e71bac27943058dda0c1227cc6eb09f113c637584f089ef1bac27b512f8dd644ba382c6e70e09060e2ab818286cf15541b345918aa61642083c055020d042602a8108821b0154086410b80aa042a065c0530195041602a81048adb15442b6456f8aa215ba2c7c5530b1d16362a9858c8b17154c2c545898aa616220cec04503390e06023838085fb1bb417e42ff8dda0bfa180c6ed06010c0e37683028ae315442b847078dce1c1a381c6e70e051c063738700a5c71b7c97452c98dbe4b8a89ac6eb226948f602292c892eb18144ba47b98c161ee28f7c6eb24791cde02b91ee812f1cdc00d40958196025404b85f481e3017c078876b0e950d961cd855506ca1a7297cc69d01de4be297fc5ed0406080434e92fd88da11bc01b52fba18e151486752f98bda17ac04e91e2a5ef3fac80e82c71e614bd68418355207d4bce85c857520054bc63108578a5df07cc06880d504be45e411452ed8d161b4a975c05300ae097a974c6e30dca2e02973c5b10da54b9628d8a56a5c71b8c3708beca4971adc31585530b52492a947c5570bda0674114517184f64a3a2b5d1710ad54b8635b84c50dad4b7e3128621158d4b7626284b2a5b70f74062809ca5b3044408786d6a5af1a3c96ac6d30daa044c17052d388f21a72968c62b259f0f4421c52cd899612ca965c4650d394b26033802703394b1e315844b0cd94b1626686d2a51f18ac94752bd8c5616e422786668e8f1b7c3a352b98a96188c35792b8a44f07ac1999226a573068c2bc52278c4a468e36f91a2a00f46fc11d4ff78d3e17fc37bc6df0ded3eb62a992b89a931acc7fc470d8f721c324e0c7bb0f57213c3d582ce8f331acc8f9470d8f32011c4ba86dd0e1a208c345855313823fe46a492b31a4d27063458341067e14d49184863860e08b240fc045188a32841538cea8e1b1e6402389750dba3fdc7d6881f0e120184010806f256606cc1a092b920121c3446988c511aa17fc34f830b23f51c36386830b129a068c489470d8c4a1b7c80386ab03461c344e088630bfe489a69dc62b0cd1207e7d6804712ea0184010806f03664ae440f832b065a230240fc06100de00840d9881f11a6235445e85ff0d3e4afc18391fa903f207c40e8900903f189435391f910d620f440f8d3b257e0c1c95e4d3b91f623a40d18d3aa57f01148ad52bda3f221ac41e881f0d4e189480381a31a76401418988faa00f248434f92be9f5b4b14030806f004206cc95c804712ea4af46a4c06100de00840d98045008e24dc47289cd13b20d044af83290a92188c35781a3200e3eb418581eb0aba490c6a48578a58b4b043598ff9008a1fe419d8876a58301143fc890e9fef1e64023897500c2008403781b325723fdc960870900da0a6c03782e106821a8418792b3257e0b5484552c180da0a6c03782e125814b0e3bf811ca5831a8418792c111a6230446a85ff065647ea960c30f0d420cb495f82d5062a420a95fc921124617fc8fd4fa993b20ca414082d50a92188c35781a31f520b342c987af0af21f344104ff780c201bc01081b3257201b414d82e10dba208c95e8937068223944ec83291fed4af635992311ff214d419f52bb83d6490a37cc6df0df145460f59150a57316a435a929aa56f081c2fa52b5833e099c11d524988b2147c26e51a38dee468c92452b3865a0c9c46247b78a3e1c2a3a3c7470f6d4ac6430874506ad47ee36f91fb0ded126624c869ca55f1b4424047998f721e62952c28f060e09fc4ac86e503d60cbc1744ff783460b547fb529da49e) (q (ReplayFast.packedGroup 6 0x35c22a5127a35e449aa40c40108a90fde1fb8454a7ab01e49ea547f81f600540d2547d8c6a17d2a3dc1e30da951e63b18757014151de13e81e103c61b6aa3ac4650a12049c279536d8a164db2a39c68d08fd51c631b833d0e5151be2ec85e7081d4c0e30b93028ee71f0c3b9546d8c7e44b293bc03f0b32165493b528587864a12a35c0e5252d50762fd941ca8d314fc8345467874a1d32a32c07d04f9518e2fd86a1061e1bdaa30c5df0be6089a1fbc3f7080617d2a2fc1c9007e01348cd545d8d6a1a72a2dc4770d39516606e80f328aa02daa2bc617082151563b68764a8a703ac34e545181ba03caa27c76d0f3951360bd819ca89713141cd475d80ba061c3c687710eba512607a800f0141510e00880152885511e2518108a88b1d640505443814251069ec80f2a87f05d40c4543d81be03caa1dc77728731dac07954378f1e1e12a1ac78d0ee150ae041942aa86703d49f380fca8630a4c01b542f810602e2a15c0b728561d8aa16c0e1023e03f43bc8780a8571d5c0515429810a028408f877f0ea9491e89f9143248d509e372867b0bae1ef443592468cf719ec3419425a392508e8ab82e8a8430f6c29584f897c74bf49fe84b102062f8aa0fc1db033950768ec86f4a8370a0416a82aaa833502c07087650ef203f291ac0472469505e8cd805f0ef61f7c07f8017070949b69368340a82b432c29f90bea827482c24054119a52157aa07c67f05d1503607080faa817021c05b5055875a0e9c82a5409807a010401f8e92a80f18940f591a2a80b0eb46ab54039a7e33142ba8d60a8031e343a553ff8a1614da9fed2fd09694fee35391f923ce21229fcc68f0d3612d29fbc0ef006d4fd60f5823ea35b0ecc8d653f382ea061a9f8c6a1160549fe93f8bcca3fb1a7c8fe53ef8a2211fa9f6c1f706014fae8da86faa7d303d49f3c76b0eed4f9631885f4a7c7189438953e18f4a0ab29efc28127254f760fe93aaa7b7072c8cd53d98eb61dba9ebc28306120baa9eac07304f91fd68cd87f4a7a7045c18147f58fea13029e8c6a90e1d4f3e30186faa79b039408353cb8cfa4f262e684daa78f0b5414082cea74f07f49d3931ca78b07dc18a82fca78721b442f93c1a42e1c3c2df93bf8ce61bd29dec30b10c94eee19f8724a77318c435e83990b114ede2ea82f0a76b0c3442653b383e608aa9d8c1f304c14ebe31b83390e554eb60cd82bea6c30c4c147936105fd4eae189919285ff0c4c17f53a98c5e16429d3c14306094e968ff85f4a7471bd48da870ea61f18c498745d18ba2136a9d0c30502860bf29cfc6b30e4d4e7635a8590a737066c160531b8c064c6a9ccc19b0ad94e5e8f392b8a72b493c16653938a961abc42242ff851e0bfa9c8c7fb0e1d4e3e2c9858aa71b1a8437c538b821a483c07382fea7131d4442a53878e9a1d929c2c5f304554e0e14482eaa703044408541b983ae06e29bfc46308fd4df68d284dea6f702cc0a8537980e611529bbc28f0575457e18a915ea6eb087c2fa53738ed61d229b8c19b26df18442b85133826244ca9b6c3d526994dae27d93698c2a0c7c38353678c7217d29b2c1f705f94d8e147869ca6c30c0c0fe83468fd71fac224535f900221b4387535d88c6131423f535b8bfe1a7c37a53598a2a1c1a9abc1f723254d5610093538406482a9a8c191044d4d1635a9344a61f0e64219525787aa4c3a897d12f0bbe495a9a7c6b90c5e1c8a9a6c6170166103a8a4d14909b617142e686f5236a1c2a9a5d13f09b6173438553498b261b4a9a2c5a726894d1e40084dca68b16242c785d90c664cfe8f8933f03654d0e8da86f6a68318cc2c4533f82ee15b2965d2cb10bd48ee148923b09054cf637b933ba48a0baa1b7c7d90f9e0dba99cc4630d394cde0ec81b2a66b47ac26d533386da1f0c02f45b58a2210222b5c5b50ad54cc64218866853f0a7c2b0532f83fa0992420c80110814cb604980caa6570394994c10f02094c9e0f285bca64b0c4c181532383c20b82990c26104c607ec0db531f838a1d3298ec1fd05f94c6e8d286fca6330f6c232850909e14c5e31b93158d661c8a989c4bd0db54c4627e83c910654c3e282846509e14c36894851116694c2e27e928ea613185438053078aa207cc982c6110be94c0e0f985f4a603140c978c6030de949263079248a5df180c280929925d3469437a52298c6a48a2965c7430a8d4a8630985150e014a6622c8501251f0f2426d525583c616f2924c37f179d4906301850323f9484e0f582f0a39f1acc8d9c6350e4510d62f38434a35f40542ba9102a35b0d7c1cd516b8c2a453a6bdc6e11af5454601d92a0a2971b7c94c51378dc646b23a0c3330e81340636f916a812b014c04a4cbd84e24bba5f7c551251d170e3758bee8b83170c2e048658dbe452a2b5c5510ad521662fd91ce90a70cc489b48518a964bc2427c6eb2595213637291509097013465e48498a963402423c057242520f63709248907700fc92a48338dc64902415c10f05c1209e30b91b2897307ec25c4825865e46ba407c6e1101d0bb637282ec8abf15242af45778a9615da0c6c03f0319062601f8188831700fc0c54187807e061a1b7c04106dd0db6020836c86e301041b840a180760282051c03b0145029601d80a481ff013407f40fd809a03f207dc04d01f502e602580b8816f012c05b40bb8096) (ReplayFast.packedGroup 6 0x574e364869caba3334c66a903f2b9e3cc4425849120661074717940b016e3e1c04181411b7d573e3609494ab9340e4ae48539207557360888108ab97044c8c355c9a072150c81a903f0d9e1b2c80e903d03a23aac0a5803d2b5a3cc402680dd01e61dac3a483a52b9135263988d48ab93106c81955c78da21b2c97a55c588ca13caae1c8bb116e01faae0c7652815519e0289466ab7f007c012807eab7b05ec14c401d803a008c03f55bb856a1a72ad6c1572b5956e6039807505660b82adbc361070156d635b86b5073556ce15a819cab6346b4ad7c6310b15023e04780910be956b624f93ccab5715a41c055a9847202e23a7c03d0e9d569e01e83ad0e9d56961ad8575070d568e0ac932cab430f9c05153cd82224f32acfc419084617d23ecc3c108a91f3e1cf835b070a0db43e787d8ab3b18d4395559b86120c944265599867a06caacbc52f275d48a62979228a2831aac19582d522824722acac31b2271564e29584f0884f109c21785f4ab23091412885f4ab1f055c9e6558d891a03f2ac5c0df054e03d2ac4c04f074a15d43a587930351561e01f804d07624f6aac2c1bf02ea062aac1c463098a1202002c7dd233600141c2516f81ae45baac0c0410752466aabfc0870171374e6e983510696377a6e9cdd10692374aabed57d19a60d54675557d86a20d4c668557b8126478aabcc48d2831323664685451911327e029806304ca09f2622cc45193e33ac1548c42aaef0f9c0525575854a03d2ab1c0dd01f5557e40a87fea547557c69b83a71aad32b6ab192a3195955ce00a8186aae30aa49f9556f8ede03caab6c0cd2ad7022c0655569808a010c1165567810a0282ab2c5510aae507a622d565188a0a8c61f5565854a0a9c65055638396071464d5561808200fc652555f875e0eac696555d82ea49d2684c5751a11556eaad8748a8931d343a487590ed65122aadc76b01ed5566067824d04f9555e6ab85451ac1550631f954099cb555c67281c11995555e0e781c51965126e1db849a9abb35746a5853d1aa535762a2853f1ab9315662a8545189d55563bd80fcaaa715442ab9526aaa3450c3d1554f80a20134637554d821e1a2c34b84b7083612d2aa5c0bf087155262a98557036d551e2a8855703be0672aa2c51908b213725f7c06b00ea035406b8beeaa87201c3a5449b8aa6155424d839aaa8308d43d0529d8d5e0ca495c81a3253954fe6b185451ab154f61fd953b87760e02a9cccad18ba0a9c67e5537877603541fe8454aa6b0a9c62b55338aa2154c03480670b7954c667e835519c954be64f855d19dd54b667b835519c1520606a9480aa57466412e55298b72199a09ac139026a478aa93c1dd033954960e29486aa471a8c2ae82aaaa4333fc1aa8ce6aa3f09cc334551d83ca0b82a8dc07b00f216f2a8cc80324a20baaa8bc12f025600daa8ac51d16dd4c4e02693131c3952662ec85e104c14c4e61e8c3b00a2013c72f8e2b2626160c2c386d30daa128ca4c551382fe0a62a88d1992a1718445e75313809e38ac0288e5f187a30ec98981b7006205fc253950b0211511e0889446a627014472f807d00f24c4c73384a3073600cc0845313809e38ac0eb81d92625543e0848033292a161c1cd44a7894e12bc34e550d9c820d54725550b80f601e4254550983ae06daa83c6a10d3e29d2a82c19d2332077c2c54201852a080417e55038b224cdc2c44fc38c2e08b27d5cfc31f560b24788550181a6035c20654ff8d861a7232ec65d0ca617d20b8c05500a605c2a7ec13b07ae04eca7d830487af1a6c1eb54fb8be6080410185c2a9f3116427154f78d564722a7ac30302ba0d1aa79c6270b52199aa78c481080a11faa77c7670f0553b635484590ce14c6e94c8501263553ae9a1870a8ce313fc8a4466f8ce2176433754e9a34a1382a73c6350a6a4822a72d04b069240eaa71c03103651e160e58784a9c3043c08554df90ba205432043d789f20f841eb54dd87321af425847b78d521edaa6dc73f0ded5366308822aa9af164c32054d5a27e48faa18c1f503f250c2a69d25110de4722a68c13b28411cbe3978702a99f0cac8e454cda392173c17454cb8b4a189c33354c98d1a119c36994c7877e0e02a13c61d064e509aa62c0f9059d530e1b483eca983200442f86faa01b40341ab54bf8c3a17f4a5ec4450c8152ee1bf8974a97305dc0d953538d36523c9a98302a2c7185c8b154b787aa0f7c1c054b58336184411354b3902620da42cc61d0a36216438554b185260aeaa57c22f045606440fc8036a95b1194284847ea9571a8418686f6a95304c489a54a78aea44aaa52c4450a06151a9ccc6112731208641087af05a1528e22a80d10879528607380e9293f1b1434e549d84720692a4dc2a7030d4f961cd83d127c9526608786c9292f0424a4ac0e901ce1a72981c3d10c724c0aa49c1110946041aa48c0dd01e9104e9ce85bc8817104c2ef840aa91f0a5410083028ee70e7c1ad80f30ee60db2a46c0350702064ca45c6110ad91e5601d80f70ede1d6c8cd800701450e262ba81a707121f7c3ca54898afe12841cd54878076013406e874e887717842f9840e886b10d421d4f6980a201347b454858c5e1caa3d0c74b0f4209b2a41c32d064a0ca459652778a8a44923c2c04f007e05d493b81a70f1e1e1439e859b03111d7e3e1875ea35f)))) (q (q (ReplayFast.packedGroup 6 0x46c2b23c6b92a0545162a5914523f1026e076809b0279591618482692c7d590e18782692562518ab09c2932c2549761e9925d02520c0ab20d34329ed58fe192900d2b3558f613993b2ac77494443086f8a4631acc9185639a2860ba2b1bc3d50a1613d218dc31b0e0558d62df85c7284949960f0926486e70f9c1b9875f0149505e04586390195001631c932c800701442469417000a000c3bd80feac6701f403d81b300620422a1fc1c50aba50fab18c07d00ee18e4315827cac5f0ed4b16c6b50b1158ae315866b0bbe10e2b14c639086d589e2b4819cac4b182c335562380821f443a6800d06d95886067932cac3f17a42f9843ca887510c3ae561d854e03dab0dc5d90bd2089ab0cc04701aa0ff403f961780520e028b7c1e322dd585604d80990be9584e1488036ac2318ac1e886090be95546aa882acac1f180c1e4850107d949c614482d124e20ba2918c73124614d8e3769362ac1b18dc19e8724ac170a4414991feac13457c8c49607825a04a48f156058c120f4496895912c03033c04a55fda3ae1912aeec2690c85098e34686d684b7098c2f4825aaa1f187c11f545390de485a819c1930305335642e88170ac9334e2fd94aa90a707ac4294581823e15fe3bf876881d70374aee401f99a633540758f31003e15fc81b401f8b020e8c00f90328b033aac2c080db28a6580c81954539d56160406d95fd083a10b481a853b20753ed6110960081cf18142b6401f81d63cc4073801f00fa00cc6698cd51f6a40f41d883ab206e40c4ada945a9f6b3aac00f858101b607640ef81e51fd63ed480e82a701ea1dbc3c593f2a877550c2cf40eba876121c075950e885756bc1cd40ed81da514a075d43b090e007c03e8033091a122c819903b08560e6c07581d703ca56d42c555ff87d23e1e04180a281d750ec245903b091a40cc019801f00fa121c20d9035075a160402695ff1f0e3aac01e919b0ef603ac076839b01f2036c6698cd501f64bdc2c3869cabff50ec245903b091a40cc00f841b206a0eb42168e2f009a03e42c080db28161d943bc874d01f600fc7da81dd03a64bda8b0c60f22c150ee75580db287603f2afcc3ab2335576e0ba81a4ab8f01041d3919aab830d6c1cf836cab4f0edc03f54898076131e026822f8e9203a63ab9566803f007c81b80e90a8a40d2074ceab045e40f400f90370762160406d874f00a2012caed9032803f08bc81e801f206a0ebca4490331d5600f42c084c71e6203947c380e91c5e012ca2ed3872815131e2c080db009a1d3a074c42d0a7e40ea00fd48920661074755948920660edc117903d004a007c71780e900fe38bc0258eab098e3e1c0258eab007a16040a5847b2b8240c41d5874c898f044c0888f31076e160406d803319a6335407584c70e9e57741cd83ab25ee40c42c3945a81d3335466980e91e620354a2c8dbe81d30edc01980e901ce5172a44c22f207a0e940288eab0b02036c3a7457fab9e40fa117c22f2b8e40da117c57f20620efc11795ff1d56160406d80332b4e40d41fe95370b620e022bfceab01b603cc3b795ff0b025602117cdbf01b63aac079876f0eb657fc2c0802b004a007c018803319a633543a7839d045e569c1d190352066482c2bf869d01d6559c7c3457f99a63354347857f0736129c20e8f311c5e51660419458845f3aacaff80db0b021d3c07987690eea40dc117903108f60542117c39d0066334c66a839f20665224a4a8f310da257e2112c2250bc208baaffc0312bfd580e028874eac0308342fa55ff80a2013c81995fb1fd557f6717804b0e9d5176251945d073557e606d80f901fa03ec243918f25ed504e0158025003e00c4a0955f18d8e1a72ae8c05f0f860dc22c0c581296200c42c0901d03923ed40e18feb037a06740db8581203a07442d3903c8b033aacae890370b023cc406d80f32be21da481d87752bf1543ea879036a8731304a1c87f2abf7160c0db55f9891603f2afbc3b9073557d6a85819c8b0306f42c0901d021e57d41704581837a00c46698cd5038607447f5903d0b0206daafad5f501d2334c66a95f91fd606fcafb8fb4abf357e481e95f519a633542c0c581292957e6afa80e919a633540e581d11f6a4074afbc6b52b7557d60de80312bee40f40e295f4abef334c66a949501ce1b1c15d55f5836e3faaaf8c0db01e61da42a295f1206957ce04180a0abe31dd43b080db0842106c71790332816563479880e51f0d57be06e95ed8eda03caaf5c085014557a635d852f2b39579e1d08384abcb079403f55e38a12578623284f6abbf0faca1555dda876558aaedc41d1c5d57660eb82e0abab020c05b55cd8b6257263028668aa1f572423d8eab2062573481a83a72a1e5746367903eaa1f4074ae892f52a1e57543a781d10d9640f2aeac0db01ba0424798550f99a63354028804f009a40cc7f58f31076e543aae8c11102263cc480e804d01ba1d3c07987690eea0b64ab155cdab923aac23d903108ea5744ae68f31009a037407987690eea558c079876b007a334c66a95d50da21b3c81e83ab0e9e06f40e58fb50d92575e34e95bb25ad575680e92f505b21b2c3a483ab20795746ae4847b20623aac23a8cd319aa036c07987690ec21dd4ae8903b083640cc028839f0e9e5754ab18f31292a573c36492f4abab06f46698cd505b2407408982e10526) (q (ReplayFast.packedGroup 6 0x5ddabbdc62b2e255a5e29483db2d2e5c42bbcc60b0cd15dde17492450df95d4e3139752ac370774b0d57758bce097aac4c61d2b110e5e1cb8590aee717ec37a57718a924e249ad576f87260d9abb6c05500a6059abb5c047008610429f0d3e110b55da604f83f0aecf0774b0d9288aecb068c3dd8d170599174642d8855108a48642e85763a92a043227ac12709e95d860878108aea71814ba9575f824e5d7aa5ac1f329695d7e35e839929ba51ac25d575d89f65ce2157c283055d5096199862503d65092badc31d0e0d5d6628b870eaeaf21143fe84daaeab113c03f57538b4a19a2ba8c6350e495d3e2f4822aae9b18145e7574b8c1608a2ba4c855227e450ca6657478c1608aaba2c6210af55d0e1999716909b0c34426574185064e24a55573f8bf2175ab9ec14b02a2023409e573b82f61a72b9cc1270a4d5cde19391528a1b1434aca51958d761a7227ac3db0a5613d2293c5272329421e8129086ae6b13c40a184f8ae6711ac29284f8ae6304c48b2572f808a0afab96c5292b395cae1cc86bd0c62540ab94c32d2e2d45163109144ae4f1a3c395572590be4bc2b91c5a527715c86064825aae3f068c2bd571d8c56112c33546878dc21a1ab8dd6352ca55c3e37291552e1d5c6606492d0ae2f18948e4563b8f7658ea343c67b0d0e2114928963b90d2533233dc5d30cf52136b1d884ca44b18b4912564f8c5a593ab8ac0b302995c4eb0292c6ad7f12d425986930d2e11bc23680592d7d519603b9464ae2314a48d947278a661c9ab87c68310855c3618c9706ac6f14b40939636ad7f5afc2fa570b851e0c4c98e440d88960f4420657098cca1032b83c27303e64872b82c44b2e070f449a6570182ce1c740b453e981ba4fa2b7fc33d2dfb14d4ace56fb83ee209a98ec33926395be63178588ad2309a4b4856f7887e10d2b75c6bb0c6e5baab7ac2692de95bae29996eaadeb187c32256f3808e01142b856f18d7612c2b77c33b24bd5bb631b96eb867a1caab74c17704515b9e3d38860adcb18b41a356e38b4a4e62b70c125068d45b609282fe8b830c2c36f832305121ac42e0916d0ded47a68f485eb0d3947a614891e8adbf584c34e46838ba61a0c1744097812e1d52b6ed41b06ae06141338228adb7164c16986d8adb3010c0a45325851e4c92b6bc1fd2dab0cdc18056d3851e59f2b68c18528355b3e34786d88f3f09b43cf877aa70f4e1ca0556cd85aa0ab2b65c05700b21642b64c5f304515b1e1e483f0ad8b04c4b2d53e9a7d203eab61c0df01e95b065c2939915c94e1e1d793868e771e4c39d56bf83fe07ec01b56bd87c20f7cb0980372d77064415c56b9864a07ac17656b786464e0ab5ac46b0d395ace27085d505d94d6631c83db0be946fe30993588af308ec8df8578a71f1e6c40a823b0c86067c9c7500d83d609a480682e8ad63164c9cc56638522598ab57c62f0d72162ab31c1f52cc55ab62ef85f304595aae022804304495aa621c83c70bad5a9e2fe85f9175d5a961e8840ead4700cc09e56a181da04f28c2c60923095a7e5ad826915155a76533826914055a6e0cf92aca6af0c449ab5699867207f418043d7a9f60f5c18156978d1a13e2203ca651452068c50143f987f2101c2fa5695a0f20d4c80f56938bb2179c20456918c3e190ab47c5a72d1b1ad42c55673866e59caa1dc3af28750e5e02c8397006d5a2e2ca8bfc9033206441a56898c720972812c34b069a4092b43c05500a605ba94bd191252e12eab42ca05065228aab41c349206d5a0651483291405486e31c921aacff0caca7b567d83fa0cdc18253358f6e116428f933510cd20b64168834acf7182c336567983d60a24b3bc1a3256b0b3411d879b0f594a6e313866b256a4a6a9a8c1f526a159d60878106ace707f48c950078c4609a480356718d5644fc8a191c90b9e490ab37cff710aa450c89f869f0bfe4cf4176867f0b9e4722b36c5ff0d3e15828f4c69b052647a427c55dd8c3e5772b35c4f309ea11cc1f08036acd311c41ef84f0accf0f540599456a6fb0f24280937d26b5599601b80592c8d598e0c88182acc31a5c2fa565f868e0d04b2ec1252cb70a3c8af56598c16595e0fb8226a00f068c8039640acab0c2c0f58ff7248a490ab29c30b0dee21548a183270d56490c2e79342aca318b40f982730c1609748cc8226ac7321542e79638ac9f07cc30585f4a47309a491c541f8c461654aee52118c160f6c9084fc38c2e3f0ca0f822aa6874d0c8e453958d5e068c9ca9640a76b52ac92293b4ac83165495c43f781aa0fda5f1c53117c535ee2a58d7aa28b1b848a2409b8bde026aac4c5fb2c81000e1d18002a9930714ac44c9f80ce327a23bc47729910e261d28388a5ff1bb497f436580b20d9289bc3c9226d1d063128740a9a71aaca69563f861258fa1b9c3a706e557762fd95dcaa2b146ca8a467b8b9219eab23c62f2c8d53de30e94f6ac330eecb0c55a587565692ab8c1bf2ae14a263059288a9370724a4d562783be589a9acc31d26b156ce0ee95b2ab570efcad555fb83b257eab26c3db2b25565e35d9596a7e706fc9f94bef8bb62fbaa65c60529952146353885090931a9c424484783aa211a412c6e51049505e0669416a973074ca5c531380964c4aa42c6b92909592e30993588dbb177436e519d82ee4672b24c63901920992a69c33129a6) (ReplayFast.packedGroup 6 0x5ffe134861f0bf20c2c1928ff710ba21543cd8815228646ec9fa96912d7207142cd945caffb14d48d957fb872a540abfbc6ab2e355b06185940689f30f6c27c46578cae17d2b50d24d0aed598642e88152bb915ae31486b30ad5550eaa185a0ac9311148985637886657961db839a89e30f6c29484f0a5d31adc36c52cf88ca0f6c27b52838c0613f433e867325d24c2a929c4fd239a4f0c38788010cfa5e325c8c80b101247ac89f978d0cfa1c3a2b5c6050b625734973856b0cce494c36a4b8f8c164a0a51ad6152d4104d609a8a34971b4f64a284b85a3ae5bd25bec09302792dce1e195e496cf187499a4b278a6a253a572c535239d12e628e84a78d5220c209ad175171e2c9c2538b670c0604d442a935b09721bd45c28b8d0d4216c4b604135894e2d9c09a8b7324324c445d98b7c894f2e3c2538b91026a2dcc54b8b7d29da1a8434f8ae522c62e12593c50309fe2d9c5be8a97824e44d24a8c1272841129e5c784a7171a1c0629a9230894f129c374813516e617ec29a91cf0a4e0c8419e871b152e09a425c885d10aa1e6c40a92192dea11145b383d1259e02d40ac950f03ce17544198b7d0c2e5984a1044b9929a2544a31935b0971129e28184ff094e2d9a293c6b32b3912e657294311709129eb1b8b7c8303147c97741398c0e1ccc3804135929a25442988b2708c645d45c784a7171a149c5c886ab0d6e131425a84b1072612e45b3885916fa459409c915d2fee04d4427815510aa06040bf913f2c92480c54b57f78a0625344a8930126b61a845c28ae50aa2584c42744b98a6245d45c784a7171a149c5c88b270d56495c5be84ff0a3620c4433873f0971129e29884a724622e42253cb270d5645d45c784a7129a254419591c910ce1cfcbcc8b7d2fee0c3c5729431170a5fe627f935aafef13fc7fb8b85129a254437c86a128622b92bfac7332eab181c8a7562b83020a62a67c3bb29454b0e35594ce8a4f1aec299959d0a66149c0aa92c2a59f10fc96752c38d762fee23184c50969252e16a96428a4f5bac54b8b8d04d20c8429986e9239e1c6c4a58b67129e2e3c2fd852707a212e442e879b102a5bd421f8439086602d4a8781e70c2e109c2628d5c89734d6c25c837f1709149e27d84ff0a4e2df24a7c72d239d252e5c68533239e5bac54b8269094e17f42228645106e1f8c39f894b2e66149c1e384fb07da0da425c8507171d252e5c684450bfa2df41e484fd07da0da425c872d171d12e69ad9463170a4dc457244a7894e2e3430e861f17225bac54b44a7894e2a5c3128b910a6648c2253c4a70972049c5be44b9894e045cb758b91019214c49688b670b9a2c9c257c32b0a3613f426f8bfb101d129e2988619164e129c0de84af087e252a257c275019210e4b1585f303b25e2a253c531019205a40648531129a254408084a7086a1144baa44a78206040429880c912a2253430c838d095e01fc21c82770bde17cc2f591ff2f1605fc25344af89460e342578b270202032430c894d12a210fc228807f037a09d44a58155097209840ff8be292975bac5c886ab019214c49688b670b9a16fc4a7894b22ca2df428d84fd06561c3c435886710da1f948f587432fa20fb498584df0a8e02141d4846125861cf2bf9c433086e032429b57f1a7722c82bf7c6b30e5555760df955ca8ff1de43c8947eafdb042c08286b729295fae1de804700a6033c93257e982ea5322bf3c3152da95f961b48484a1170d3484540f181be03c2250c4a108695f8e225840890831b8c988845910815f8639c878302395b560fe81252da9497630b81f7062a209c059837f0326497420856e1a78a5b848af57df86264dda919c44b0c5648ca9b3c1fd26cd5c964009724afbb164c694d66d1a524d6abe9c8150f7950c618c93712fa64eb41bd9430afb703743a757d586165f52becc3c90bad4536303914cafaf11642e057d5a2aa1cfc92185c70ded5d9e13c9766a44b1bb491253598dd64d628c2c6eb230953b628d94ecae8b1a9cba247278d761c9a206c60908195a9e2fd96a6ab6705ecad957d38c220c649b8819b045a4eb41bd80a92c255f461e484fd07e15d96144976525755be635c96f8af9f07ec19f57cd82fa06eabe5c32f1401183630696f2af9303248b457c79016151abe2d24525755f0e30d8640a3231ba435d869d09764644088949502095b8e2a4854b17be5b8c5f2543381ba50cabe0d37117c15efe0f582e8a6770c2c99d86f8af0f1af4bc357bd833e5e2abddc51b17d15ee668b963aaf6f34a437a57b584e65892bd9c30905555ec60fa81b2af5f0d7c1c053b7a2aa47ac9db551f8c1618b4a8f57ad8c5610da340c68126155eae22285fd0c895ea630e8640accf0dfcb3353a58c564e92bd3c5092b895e9628d84ff27455e8e027804d05a14ede9db84e2af431524300979caf3f0e04241579d8dca18940f585d6af370ef4241431b8c2a0c6abc5c6392f155e662849738af2f0ec43a6579583e618b4139825caf27494443787bf1002116428f87130b9a138abc8c62d04bd5e3e2f9825eaf1b146c985578b8192097abc4c51b24b15e1e1cc84baae370a24198971aaf0b07cc12f5783840a08542fa45ab8c4e16321c8c5ab0d7a189c1c8858890a718944295781a77228d2bb4c43f2ed1153e2a7828b0ea153660fb94d8aeff58d49a1577d83d6))) (q (ReplayFast.packedGroup 6 0x4fc9fb4c2d98560d446164cb399e20d5466e8575196533c665a857519e1624602285ed0bb608ac0cb80d500fd623e1fe8380b11b1a5c24155619a82150c69e55438aa61554251839aa9930744ab08c9b009e532465385752a8553262ae8175299234aa64dcc9b0aba32fac45c6030a061beac44c55114c1621e8f79872aa9b15444e789cd01ae078434586990d22154c1da926b24ca55341b258858aa2273c4e685e30bd61a642ed830b2c122e2ac41c40f01a64992c40c70d30ff1b3c24052b1a5623fdac3ed607060561ee27e8becb0f317b42ed822904e609e439b568bad162fdac38c5510aa661c2c3bc51925dd61d627f8503175561ce27f8be6a3df155c2aa91eeb0e32c442ca8b16af6f5edc2af586f819a01fac36c283061a0aaac35c5510aa661a603b80750b79600e16d980327e547bea8b91eeb0cf14645f058658d320af2c31c63f19cd618668c835119fd617e1de847eb0ab003c07958458dae0f1492a557b81ca55eaba2c3c50b79335e676835519ad4df628b937ca3cf12d425b85170706479a933c3c124cd479e91f91e72e895f1e1968269209d5bde89185452231592630885a70ad953562a18541222548de9f086fca25f1314369481386161bea1eac5b90b7601fa030c06100b2014c1ea896324621416282806300b2014c034964887ab0f544ad8061097a48dc4a194d5127e5bdc28e805900aa3df4884912f091e251498584fd2432202440956f780c2018c02c805300d21cccb24c4550869535691b894307aa256c030805900ae014c95087330d821b2c4ab92490b1e187425c8949026a21ac2ca85f9102a4b76b7b8640a46f018402c805525b9204e02c80532dee151a1eac06100b201541ea8945102611ac35b84ba90270f544a2881312c6018425e89430d52147492b83db2c91204e030805900a612722dac6bb08d6615224ec3db30890f56030805900a60f5449f849d0a36258c282c63507a210f224ec3d5127e13fc030805900a612f421a83d1087e10f42a386350c622024a6a896287ab018402c8053086a018425e843f072e146428d894312c61aec2319854872f13fc2da97c680c312f428b917512b60f544a284ff0a0a24fc94180610c6a48dc4b14061897a45d44ad83d5128a141449f84ff0a2e016402b8025004601840138053239a16d44058547087e111421b89571026215490c9299128614bc24e839712c64f2691f81349027177c30184ff26b61bec40989488b6b47ac39f930b0cee6122282c4ff0a2e016402983d11a16255c2fd8505086e10fc2a3880d101620548f5873f0dea19dc9e4985e8a0b0f4427f85170bb218d4318841f12c604d491f88670e7e4d6c4a4837f0b690f568ba895b0a2e12f429183db0a52250c4b186a92c92141468589570bf620c430e886b10ce2054c2f85d90c62107c204813506fe25242ca83d4b0bf342c4ab805900ae014c21b843f0c82164c924858d30be2522b24c06300b2015c0298069127e140c91b8437087e11542a38fad10125356a6a8134a46f1864315870b2c92255a685c62b00b2014c1e89236902716c4685856c87ab17fc34f88130e7e157c9ad836909f613fc20483d51289617e2ca81348d7318bc35c96cab0bb18ac2ef84170ccd59ae1db83c10865580631583db0dd610cc33584370a5658028aed66922ba59aac2dc5a92c5961669888b7f09722e0ac2bc51d0a362f0ac29c6ab06564ab2a10d8532e625082c2ac05500b212eaa10d847284229a428e8a4aa52f1a3c94b5421b0a604eca105853b08e2e5428e8b752f3228daa10c46528414cfeb4786110b4e4cfac28c50922cd613e1a9834d2161569e02c95a6a38347048dd576b8be61784bb5576f87a20ddcbb7584d826244eabafc46b2ebd612e087958e904314440a8457b904215eac18c6233061468e31291a2b0931404978584788ca142427858458c6a10f2bc9c51f08b25e4c9db82f110ce173c3895843a3f2479c4285841876a0e6ab99c2830d425ddab6fc6eb0bd60f84b6f51e98dd611ac29286bb23d25ccac1fc6a70e255e1e18e8704aecb1abcbb255138aa61af41cc86312f0e1a742c894952a2560f61ee80c508795cfe2a4973ea3db033c13e40ab815610423a3c5490bfe47b47fb42ef8e8e0bbac1dc5650faa216c7fb5817ab365f4cb4856c78c061404b635653b02e2152a11c69f2ca5468e8d1983b0cf2508ac1dd1c90ce6468ac1cc33129ed60de2fd86f6b06b0a0ca665833900221b44019251301d60c619792bb03464a9c11d44d989b2175ac17c4df09ba173433e8712b05b1a9ca75514988b2147c3549148b0570ca4b215829811a00da9afd35f09bd47f62ff91fcad6b1bacb5a577f8d0a19f433b830b2c730c9cb1a977f2c721bdac13c0450579552e226954ab04b04949925823888a17f4b7a58218eda03d28bec1f7062245f2aaec04f2ab9607e30b91c2a9f70beca7d581d8c4e540ac0dc6230aed58f6305963cafff1764219423f8c3e5ffc025823eb03341642ae8fbcb02f44fc901581589f64d6a9a5d2192695604e1c98432b0230cac407580f864e503ac06c625065a485ac05d1b5242d60261999216b00f0cac8fc8134a78720049e1540fa42e1c3c2e7940eb00b1aac38958038f161ecab37c3272cdd1e5e30e9216847f07ac18582691fee1e5c11f4b85970a4bc2c00c5952f85) (q (ReplayFast.packedGroup 6 0x3fdcb73952298d70a6c05c8b1718d30b542f685e325d603c42ed8ced19fa0d0caa3881f0452097c021815f19b92c5e58b8c2d862a02e258bc9d7017203c41a08ced05aa0c6453d49db876e512a40fc5530aae1e260ec81b68173275c6358d0301e233ac4ed80b90f12207cc3e478981e22c5c67589db121e61f205cd17f25da31a407885530aae0d0c0aa815f190255f46168087108e32dc05c87650f122c5cab293f319414bb60788ceb0bda176c2a98557058e32dc8c581b6a2ff03c416a8cea93b7015402b89da98d703c42a88c6b22fe48f46228910a2ff31ac8ba917f13d62c74184987d172d45fe18796089ac7186c3214c6598ca31f42ba8c6e99935f743354c6b81e22c5e34c82ba93b333b465d82c718d5275e2a98557046206ec4ec83411976068c4eb8b171a060c2c653d17517f92c5e2a98557046206ec4ec83411976068c0788ced05aa2c5c653831d17f9329e2a98557046206ec4ec8341197615440d18bf12caa275a4ecc69922be154c2ab8231037603c44ec8cb519760bd41a88cb693b308c42a9987703462764b0349db98d20b1c65b49d7826a068c54e48638d5e188c19796788cd31164358938888a701ec03e82e0826f316460c948718f103c68ba8137197a358c2a980f113de2ff4334845310c60eec1d994030a8a45fc69e4863826e15442aa83810a2204dc6b180f113de19a4c438453808e15442aa847b077a114c1c0466997fe1cd4aa68d7888a7178c2f585db08a6620c33540f19ac6178c2ed80f110c619a436786668cd304dc07883bd08f653d40238cbd1ac61a2c34c86910aa619a2431c5510aaa04dc07883bd070211eca7a8047197a358c34586990d22154c22986698e6a35bc262836523de3424c3944538bc6176c22992650d9e19a2078cd6325da04dc2a8855501e20ecc1c08511310d20a641483b1075e352a414d4051ac103c639a8d63310a329c13381e10cca218c41489d701e234fa4ebc3a507463582431ccc9026e0b4c34b85510aaa218c170807b29e1218e4ed8699060e0afa414c551199204dc16985ed0bb61554414838100f60b8443189da9053154c2a88bf10d3e17fc39a863b197a358c6648cad026e0da42f585db081e13ec9ad885d102e157c2d0882913ad276e2a9855117e22d642f692b106420c8c9d5813493af276c4eb805e994f154466481371ac6178c2f685db0aaa329c3355885997a358ca0180f1310a621a653c3bb194e0e02c43c69708fd621665e8d63026e54f42a2917eaa7b15442aa953ca2ff355c2ba8cc281e3332439a81371ac6178c2f685510bb61554078807d03c20e043358ca787fa08a2078c1370d2e15442aa94ad01e20e0465383fb08fd329e2a28d3c81e33324653803f197a33040278d631a8a0ec465681370d3201ec1be82e130ea0a6c6a0917f189a050c0788c86a9eb04dc65e8d630aa2154c2aa806900b227741c08d091a161cd26a3c15d04c93426c528d7899931a2c34c81371a120ef43488553098a0d9423d8cc922ea011c65e8d631af233346b78d470aea2774c438bfc9a1333246b192ec9993077436791752aa60adc0c2813706d232f46b185e30bb6154c39a82df1a12621466a89ef17fa2d7cc4883bb076619aca018273159a068c1948cc3197614eca7a8cc899ab17fc34f8cd526b5621634b84fb08fd34262a881dd22ea554c15b8137197a358c2a989cf17e22fdcc4898850766342468a587f87560ec46974cbd8aa6155ca8441378d2e61fcc518d630bb604dc2f186690422199c06b81e10d164a142a89897022632f493558a3b146625ab04c90f06165822c51c1371ac6178c2ed86cf31460f0433358a38226628c09b8d630bc6176c2a985570aaa1b3c33386690e06078406b81b72b7e007438680372b4e2774c52cccd0aea351ac51cd631af262863679896b123176c2f695690bc601fc13d96253122089ac3bc93b13ba068c4734d099a1232da09bd1751ac604dc39a8d78826f154409b91752aa60adc2a99179008a358c34586970d321a4439a84830a221424ac192c506ca62845fa8bff17762fac5eb869f30ed62862a9954d1a3233346a3830b0aea2774c3e8134aa9b15442a9968a826f04dc39a85130d2e1b3c23e4cbd9af234e42ae8cae826f04dc2a9855703c206dc6b185eb0aa235e469c8caf199a15749768bf116a6068c2ba8ac31a8e2984aa6849b243504de6b1868b0bc617b42a885db0aa635e469c8caf19ce15744e68bf517e218fc13492ed1ab22b0c0899285197a461c666825f0aea10746a34133826604dc8f1587d8bda1a64c3e54f58bda1a64a7a8340aa7f05741814d63b14217b42f185530aae07940db98a32a7e198c12f86cd0da2358c29e84211ae954fe36686d12a7d628e36686d10aa61a2c2a89327250a54fac50d8a50d9a1b440f298a305c2629cc508a04b14f62a4c5291db314e520a8edc5ed0d32155c2aa88e5151a239c1918a9d23b60c12c54c6cd1a4e629636686d103ca17b41a098a5068d629e2f681e50da21b34c52d8a3304a0b82c51c6970aa2155403d953f08fe12041fd8380b1431b342f693ab2906349ac4fcc0f07d234b2c4ec309172d626e187830b15d553c6a788380b133051424156098bc617ac34c85db15d62444b0458978d2e1202c4ac2b70455624e0ec81b499bb1a5c2f686990bb6155c2aa82290152) (ReplayFast.packedGroup 6 0x34ac1cd848701fe0b1c40f8cbe802b165c6968c6b19de00f41d6853b0ede0054617804b0e9245ec3ce8ca5054e55cc07a48478aae155402198288f3b165c696803d075a31ac00a8c2f00961d243ab853b0ede015434c85570aaa01143ce829b057603d406d80df006e32140468c0f16b23e1a3cecc6b0e0e336c025803d0aa24664aa38cbf2a8234da00ac5971a5a14ec3b783ad00aa31ac677803d0aa2005465280452af6321406f80f505360a948cc95471a0e32fc69b821d13b603a460740158a761dbc2cb8d2d075a31ac677803d054e03d4004801524e91cde0ea82490e6d14ee2cb8d2d075a31ac01e868b23360144695853b076e0ee436c453b807a165c69683ad2336012c61780511a56550c2168d2f0a7634ca1d6c39d075a0e843ce8d2e8b2f31ac34c85970ebb0c6415d459798d633bc2cb875d190a037c6358cef126a03d43b7878b0e0e32942a985570696347442393f3197d24d63ae8c8518d633bc640803d0d161a5c34c86910aa20a9c1528ca51a0e0114aa3923d2332087469b8cbf181e013cab387590e9a519c49a8b171a551d766358cef007a154c2ab835106960d546838d1d19b6084409f8847194a303c65f82a702ea1d74aae4c818aa2154c0de81d1039a34dc66d8663078616f2635d8a11a71319e12695a2985b1daca1e4b59b13e050c69849db809e07143a440118022028249cc0bb28fe1d9249ac39d30fe0e943ced5431a551c1e34c8211057655922d1c1e30cc216f22cbc35519b503c609191e281870cac53e40b98b4602e419080f10aa6155c3838597140a24d406181b713ae01f43ce957c818702e419085e30bda1c1c2cb8a0504ca24e42d180c301e21a6409988b714320c1416a957b18ce0b2465a49398bc617b4029805704c924d62f185ed0aa645e4ab2825c8b2f02e406189350e0e0c848ed85a322ea03c41918aeb172e0c3c16a8597069a334249ac0b9064217b434c91a68e0f030c19480b88b47030c05c83290b4602e419091db14091c0e26286d88b4745d405c83210bc617b42a98c2d22f20974139873518d5165e2a88b8b22ea2e5c34f85ff0aa604d41338273172a165430d864323ae60da099c3231475030e2cb91750266030c2d18a8c8b2f04cc0618c81151904ce07880b902660d2c6684133869a02e2061c937127602e419085ed0d32520c1828133145502e607880c30172165ca9040b9818602e449b893b0bb60c1c3818cdd16bd165e0618d19017233c406180f10d161b540618c6b0cc6164c2a880b916a61a7c2ff821113ae24d449c80f11a4e33fc6578ccd1fee35640e4817510ba205c2af83a70e961e4c0d28231062a0d02061c55301722d642a88b530b2e164c061830722ea2d7c2ff8ff710ba205438382670cc2358c5ae47078bda176c2a880b916a645d45af85970b26030c1838ff710ba205cb36818504521a7c2ff855f06d21a5cc4c40c38b2e02e43838cf10b26154c5ac855116a61a7c69481850186099c3308b5d0c365072383c0b90bb613ec38389db16bd165e2a980b916b215445a98ceb0b2a2d743998597017224dc49d987d01722d7c2a88b5301e2154c5ac859516ba2cb41858d03068209ccabe45978172154c5ac855116a633ac2ca8b5d0e662d7c34580f10db224dc49d85e30d2e1a6434885db13b6165c8bc8211196654b433583b72a8605140a18b17883a4be24edc93712762c5a2cbc0b9185a2b6c2a98b590aa22d4c675859516ba1a2c07886d90e662d7c2cb866507821e722cbc0b90aa62d642a88b530b2a2d7434580f10db20c1c2cb85e30bb61554335826713ae4ac469289db299134961b4847b2a6a3352675c0b919d633c68ba8b5e99d702e42a88b5319d60c1c7fb885d102e59b40c2855116a603c434c953922962b6a675c0b9126e24ec68a8cdd861661f45964b1789f613fc8f78b4c818717b42ed822681732c5c06180b9190309cc635c0f118d31a2c2a88553308a1b524ebc5530aae07540db45a384e61cd205cc0b9018645d44eb85510e6a168c1088c2d81e261922d1c267060e09cc5618acd14f60b5495840c381e2178c34b85ed0d32155c2aa8b1725d6168c66e8c6b18d230b41a18c810186097a640c0f1103e54c2635cc6b0b462c5c05c8c81066e0c4c50c4c6b81722c5c2d1869901e23374635859301e21a2c2f185ed0bb6154cc388b1b0db219ac1e0879d22f249ca66ed827121d31ae078869918d60af265bc0f7194301441d29372990303c466b4c6b8bda178c97586970d32154c2ab855522f2097c12e83430187030c0af815927ed168e8ba80b90b4631ac18a8b9698d745d46408ca118d61cd43458c8101e22c5c2d186d90bc6176c33583c10d420a042f680b9060e15442aa82d519da32dc7fb885b0f4a506ca91818519de470c1c04cb78aa22e2c19b9888994303c434586d49903164c635cc2d18d531a62f185ed04ba207c69245a385c60a6c58b80b90b4631a23cec5ed0aa2176c2aa8229028a02cc1c0988c8b4703c416a8cff05c603c416a8ced068633442c99175017217b42f18b1725d60c1c4eb868b0d321a442a885db0aa6155439a86d90c7619ac3dc83c1098a0d943ce85a319de11ec1c091ef19ee02ccc39822922f233c23cec0f10bda178c97585eb0aa62ff4678917904b233740b191688b470eac0e782d5050209b43ce87db0b46))))) (q (q (q (ReplayFast.packedGroup 6 0x374a28876f01fa1d6c2438f87235a30421dec015002e0ef46058d432a8631e2605c49b18de56b46434c098a72005400b847b0a76301449a85a3007a0f8c02883830e920e943a38c2313ae1d643b69451180e1b2c64a8d732b5a31f2603cd7518fe56b464b49d7802a005c23d893507c602943a3cc1f0d96307229dc5a3026e005400b847b077a1d1c60495430a7655846038051287a1dbc605854319be275c6ac4c0b802a005c2d18747181214ec603943d0ede30143b1847b077a550cab080510222015401e80471a9e0e84a05919b186a06f4c374c09802a1d1c2d1803d026e005c23d8c090ede302c6a78ce118ee14fc0268d671ade126cab083a12336073c0e68d6b0d9a33da605c0150e8e30243b78137002e11ec2a1853919be31c46a98d59009a126cab089d79902168c01e86cd1aae275c6174c098b4630242a1945118e130262d18015002e11eca288c76980b005400b85a30ed650f423d893507c6300ca288c050e8e301c29d8c710a8631da603c015002e11ec6448543191d301600a801708f6305c6048c070a7256b460c4c038eae1dac67549d7826e154c2ab81bd036e33922d1c015002e168c23d8c57093614e462c45a3802a005c23d8c57189a168c09b80171882275c62e86d106aa310a4ebc3a5026e005400b8c41039e1d1c602847b00a224d41f191508913005c2448c31093630da244c41d0842350a09bc489002a005c23d893507c6305409b8c17180635044eb8c23191d300e00a801708f6122460b85db126a17ac20783e3083a50ac61a49d7802a005c23d8489026e305c1de85db126a17ac2078c011ad6305401e83e3074a275c61a8f870eb21d5ca3389db03a2331c65e8cf693af005400b847b077a176c49a85eb0912103c60081371ad6305c60a804700a61cdcabd8cc72a4a31da09bc015002e0ef42ed847b126a17ac244840f1802011c29c89d700a6107439b97eb0e0e32b460184212af635cc6a183a5026d300e00a8017077a176c23d89350bd612242078c0113ae1cdcbf58707195a107429c8c15084235cc6488d43074a33024ebcc0313ae302a611d43d27b257aa605c015002e11ec2448148980714e460a8015002e11ec49a85eb09120f8c1de85e3186e30647c38759087a1db4aa1945118f1275e60a8015002e0ef42ed847b126a17ac244840f1802035c023849b2b5a275c6018c39186230941d2948703a2071461595cb184d275e60a8015002e0ef42ed847b126a17ac244840f18020f8ca15954f183a304460383a52fb607144eb8c0a982b176c00a801708f624d42f58489081e0f8c62b8c050a723164210942b1845122600a801708f61d1c2448c570b47150c6274489891204fc00a801708f630542d18543186a323c61fd43d18671da43b0940a8b4700543a38c15091204fc109801708f60ef46a78ca91866322429c804b1aa6356424d85a32ac2355c0e583a519993056244813f01a600543a3801708f60ef402386970d32014c045873723c6036c07781112a8601fc6529561037a078c3a783a1074a355a244c0d3002a1d1c00b83bd008e1224bf592650bd6178c65c44898912005400b8213187e11ec62280f70ede30542a1853f195633dc6b381c90936350462ac0510742466a60ac0150e8e3052617c3a52335305667983511a19122600a80170e8e313c23d854318ad005ec43801516b230bc00b84891ac2071465e8cc4969f33941098cac8913005c24481c5002a621ca9e8b4f0a8a330a5a7ccbd185d1fde2f685db193a6254aa94489802a621ca9e9556880b033c633401789120054c43953d1052154c6ae8405182a005c8d684ab18ea521c62a4017985e101466e8489182a0054c43953d1052336c69f801707c60054c43953d18aa1f7e3a487570146003c3a74017802a621ca9e8d5d1a9615442aa838100f6315402f9487199a1f7c3a78c75191a005cac784872bcd101600a98872a7a30bc41485510aaa101462a83810766336c6668141191912262a28c2f002a621ca9e8829169e336c677803d00be1fdc24484c099df0054c43953d18a933aec2a80a299bb00f401d8c0499b732f46524489890e0054a9e8d3d00a212242468d5318e2043cac78c89199a313a5a7c015169e621a666c0df0e9d2d3e2a8855507662d3a660c0df2c0532fe0f2923499674d841a14ca580a2013c6604c3f807a00fc61f4c8582ca10ca640c35519e531f663e83a518dd168e2a885530b4531b6193813498d717b42ed822881e304840784c4b8eb60282617c68b0db1134e2698491285930062a885531801303e1d1874c9803198c92a4b598aa215541df8b4f8a220e0258bc1cb0e9d24d634b85510aaa617c1c048478c7616f240fc5ff0d3e47ea3cecd7930c635623a3c5510aaa0eecc4745978d3e17fcbdb453b80aa039442343e583a2466a1d6c3b72a85005600a8c4a846f19948d742338bd6176cbf140ff8aa61554c204015802a31ac67781cd0392336c3838ca4802b165c00a8c6d01ba08cc607823701fe03d211bcc6b19de0a9c1528ca5043a341a119c01518da037402685971a5a31ac677803d1802178c2a885db01fe03d414d82a7054a329438391992a8e336c65f8d37254619ac8ba82c70c7e45445a787a116b60f9411b82330e8d03fe06e804d1a5a31ac677803d0aa615543b4876f0eea466c1ce92a30742) (ReplayFast.packedGroup 6 0x180c24988bd0d42184c469830f1fee47ec42a88d5227e450c2a989b5306a231490897a5119d26d624980470d52560c4664823864e182c249832d1046231249ec6a90a3a53aa2b8c4930ae226d43058c09119223c4196861312e217fc24988c90c4a010c02293b5127a07dc114830f04ce450448b4c098086011c20649c58c4e616a4dac571008a011c4bc890522c2185c4e285ff181226d43549583132d3026249832d11b126d6350849311b218949da934312a60c1c0fb95688ae3124c0228047136a182c2b88c09119225c4196869f0bfe302c1838311280e24f2605d2bf11b60c2c49e4c09808a011c30586ef00860c64b5596ad2e121c324e6c1eb234526d6249806b00de25e413e804522c2271434f8c0909262364021822522fa0c1c91389529347184c47d494d8a3a1c2a4a0d13f09264acc8fc86252e521aa44a081eb0616491a4a0c94d249625024cec60b104526460d1985292ff0a046064955906224868da977291eb21ac40a97a891b70114b5582c104ce0b4c95847ef8d560c2cb8d460d887e5ea2287c61d0c85141e37f873489bb1ad42d492d489271374036806b008e01bc03884932b0624843f7860d0a0e264493c88db0a1e25c422c84dd11ea4c2a490c0472b061374022892112aa246c2b7916112ea164c48b89271812187425c886b102a52f23f7c4930fde0114023897f26de27224bfc4dd00da01ac023806f00e217ec48e967f10ce1cfca3188fb103a251c40984fb09061194491c4ff24f12476023804526dd1fbe022804726de302a30ac04d2fb5161e35a85a90da5124e2c384dd008e560c30a891b0d5214744bf8485090612f422b8465123a124c49384b910ce47ac98589170a1e24bc34f86708927137448d851d0d52010c023862d0926616c491923f10ce47ac985840d122d124e48d8043008e0e0c249840d0fde245c8f5930a92ff185427d935b0a2624ba47ac80110da604230ac4dd0d56011cac186e1139a268c43388f50c2a011c4da80472b0626748f584dd262225fc2888459115e5b6408b812512b20cc414493b691eb1524023869f26b63fdc27d84ff060e120c22b869b08ca210cb97828111e9268e26e80472b06268c4e6c51d0f72224c23285072c9a60544ce49bb8d3e4c024d1d81109b91ee628e851b1319161e023958310aa44fc26e858712361ee425c89268b0f21548a1913f09ba1aac4d1833130720a24a6691c9060e16fc3dc85872846277a4d1c4dd0d56011cac18855227e1ee4195870f239650844cb851f135d261e1e48501266922de33e883091431114a6f4613808a011c30285708a0f1194023850689bb011c8d584dc8a1f010c023850e89bb13744dd8043008e24dc4508987116e27ac287c50f0c260f4420848b789ba01148b089cd008e560c4d186b108b21b8c27f869f2ee25f5c14092c112bd228626e89bb09ba228430a89ea91431374023958313464c44400885f09fa22dc30193cf102622844af4c0d8a924a2a45bc4dd116d302e3dc89c48a0f141c24144dd8d665bfc26e4c098bee17fc2fd96f31389228618396d489bb302428b89e51132011cac1889309ba22bc306872d11421e64950854910fe221c44682890d622104351831b10ed1376022804709fe13749ad936f1141137627f845910aa486494c84dd111a045c28896d89813011cac1889313ca226422c86b3008a48c498b93af10fe22a43968887115e13fc28c830b0b8217ec34f86fb114221548b0921925322232603c5fb0df53016222839698031a3424149e5808e46aa4e3c1cb13530eaca434999aa3213724bdc61704512556490860d125d24a60419479285d236e4c8851f1351185618f858783e61854ab4442f80ae014c2f985e704c909062c38da90482013c7958f690c2e182c30889291ef625541da88db1ede10bc4bd49558482184430b804b1c363da4bd78f6112aa10747b749559ed2013c79582410c1618444948f7b0c2e161c6d4842f07ce25ea2c3c2410096386c0278f2b1ed210747b786170442182c3088f1b12523dec2178587138d24a60ec83b90b0616f246dc3b507663dbc1f38f608b0f15747b0825587665eba120c04b1c360904060804b1c36090406680cf00ea013c79581b3297205f411442418096386c0278f2b1ed231ec63c8255084e05f412081b2885f300431f8f3c84833da40278f2b180a160c7bd8c7b0096386c12a83990b0e31e421381e7085e025420e8f6f03aa075c79e866b1e9618fc46d899912521ac412089e5241256744aa832106a249c2120c04b009e0cd4312824123421c4a602cf69009e3cac12a8c7b0096386c63c97cd084d09560258e1b009e3cac7b48c7b18f209542134c018c76013c795804b1c3609240ea91ec93af00ec025919a926b526ca1a958a8e8f467c9d881b28b470a9c76c453b802a0da42ae8c9b2a5e0b1c6314489802a0da4c4b43bd8786300209bc35b0709005e00a83693119005609b8015002e11ec1de952d0d9e35ba1dec015002e11ec29d89350b4604dc1f185510aae14e41de8c09037a1224611874713ae1d643b680f728a20a6c603819d0d9632b465e95388e8f073c0e881cb0fee3342244c017026e30340e78746877b14ec2d18015002e11ec49a83e3077a308c60c849b18210ef600a801708f614ec60287770bb624d42f5840f0b460f8c2a98489077a)) (q (ReplayFast.packedGroup 6 0x24260298059086a22ec4808537112a016402983db086e18ac45584b910d658a4439881530464db444849058a6e240602c80550d6e13148e948fb8bb2177c21b48f1827222aa476c0dd0ee512de1968872881b1adc25b4233a4664b1c225860907a218ac2aa85530d160054afb8369086610dc2069501046655ac1268ff927fd23a60109233258e078c225862b07a24b442199713019e460434b868b09964b6425a44098896182431583d108120da400a91f491cb45e42d4951e843f082c10f843091c305d449a4431886210a42fa48db893e4e02256c10f020a042c256949491b300845b947dd874a07fa1c2c7670fba02dc009838491a70374ac648cf8bf217ec5a848c986b60e7c1b848c5874e01043a448c180761cf245ec4630d6e49ba457c0c90c720cdc99744bb804218e435e83990b225f24c1e81b123fe4bf408184ba91531b0c0764237878208da44cc3a7075e43c2449d1750e6922368ba8acc910f1adc897487f8c1608ac11285e9030a332240ec355211502b630b81f9015a08a23e4c10f2fd91c360aa932a83ff00fc9ed40c785260afa04ec1ff018e0272253c7bf24a2200443084e10927171437d4071804201fc932947a80df18142d8856c80db008402a929480d7128ca2380330735011e0108511057652c434d923a808b01041f383a7266500e62ec85e904590086010870d092601ac037827d008a00e2010c4a7007201b4035804700de01c49b8802124d5011618c96aa8043008402284a712be124c4729655126d011640e803880431f2425389eb0072011c9b880210e1a277a010c7c909262384134863b092601ac037827d0f9227242fc80210b261f24497849311c2129c4f59691106e455402286cd15ca22ba022c7c90926238401c804505824a94c1340218f9224bc0378493004206cc47084a713d65abc4e9859503463fc243bd66128c521c6350830d2ef908fe350977280873ef475d82a9207d00e611f84a7119e278c249803900d601bc13e80429047050c8394043894e124c47287c913d6518c42a91432b36257c021804510fd08fe249823f10ee21c211fc23f04d2208a43bc823047e1f24249887704d2238243bc06f092600840d98535104608fc13386350072233c036806b0086011403886a10bf6221cbf7832105c21acc43b828104d22314187946305aa5f5442d8855106e1e948a197b32486079c2e782290c2e232422a84450c821e147fd48878d66482243fc3150449208e11f8267119e010c022887f044a208c01c88cf0f92277c350849311b2010c02293b5109a17dc30184fb04525dac4bc487f919e124c46c8329124d208e18a8952847f00e446787c9092601b4035806f04fa08fc47089df10460b8449782d50652407c19d964512b1208e11f87c9115d08fe01c830f0d6608fc2fd946310c21d14411835705aa21fc43bc635092614d490488c1276a244a411c23f0d6618d419097ef2bd25bf4b9685170072518c42a91432432233c249887111262264acd9299110e208c446423f8d6600e4467849311b208fcb1f895329ce22a211fc8cf00720b544934039892622f443b84a7121e23a4194806f004206cc31a88cf120a09a43e4890900721acca7388ed061608fc46688fb2d1e2402467c4a7119e1c3448748cf808e25d4253849300da01ac010806f00e206cc1708fad119e1c3449b8fa924d51c363e4870c919f124c3e484a711ca1c36398860b0e1923360f598308b47168c84082a91d911f26249806b00de0c7cb55914d04f9129e249806b00de234c13e88cd0f92234c249806b008a01bc253827d11b63ef2253c4a711a6277c13488ce8f93129c46989df119e09a446d84a711a6277c467849300d60114023806f04fa0cb475d88f112120aa41538357123a1f244e488150bf2606428748f1892601ac03788d304fa233c25389df2f8e1c2440e834091b7234c384873491ab0a0ca1248d391a6129c8a696ab0c16099c38695690cc2199446a81f712b123568a688cf0c4a129c2498021008a01bc19988d512120b040d9892f05a63eb4355967913a5235646781eb0666189425382830612566ca1287bd0d4a1a9c3cd929b13a5234e4678625094e0c1c18f88d303d6534c49748d3894e4a7a467c493094e45d447048cd863e5aaa2d1c2a30b45208e249806b00860114037861703ee09f411447b9861615c619989cc894f124c3dc857110aa44fc25388c92406245a253c511094d15c63dc84a709f615c4bb9935b0d421444023897126e223c23dcc5710c3a129c27d87b90972124c0239583119a480c48d47b9888a17ec4358867102a1cfc32286fb04ce0c1cb5544a79046011c24284bd0ae2560c24184650f72233c2538c051319233e43687432949208e2b885fb008e208cac1848312ce1a6c23284b912da219ca7684ff0e7e1a8437d88f1060e5cba411c04700861fe61e894568c271aa44a645718926184c46c86250ae2011cac18997130e27944d74613808a184c3fc8613008e4dc430585710c06124c41188cf118a251c312832d0d3e4d0c3558912919f15c4301849325660c640239371092655a446d81e72346234a411c6ef008a011c183972f05821a6cc4046138ae2180c4118613119e5b0430588d5060e55a40fb830f11d9235646786130ae2180c37b8855133a2502467c69f0d42268a309c8230ae2) (q (ReplayFast.packedGroup 6 0x26061898c2492fb1444289897d130214249648457181a0a1414182872fc1359e28985110a12118c37a858517522e8427d88351ac6200441983c718da21ac92686970d2616a45da8d67166d35be1418c0c9acf164c95c964f155120d622b85090a26118c288868d08ea1bd42c28ba909f62e84354934b106a2ee430e93350b8a0f1c39a8d670da62aa42c986390c82143c21f82672fe607cc8c7978b1489359e5dc873526925a4237ac51d0a362f122c2c5090a26115c346846308ea16146b3930b100221b437a8d6f241a12e45a04d6f86562d6a6b3cbc517d21aa42fe8445106221ac40a97a90b26353e39a86d28b0b1424289845708c64b2423c8d6310025e345e2897517be1804636886910ce345c2c285130a1211e44ba8bdf08c62f1435484571696210c58489b908ea1a346a7832b1ace1b641698d6f1f5a067c1668a5705122e0461398249adf14242898b4b0656118c5e286a908ae210c58489b908d21a5c34d869317ca45140f3860b0632318c6b5c191057d359e284851308f225d45ef8463178a1aa422b8b4b10862c2434d86cd0eb9353e289850908f225d45ef8463178a1aa422b8b4b10862c244dc84750d1a1b5c36982df22e20f522c2c5090a26115c34d8d6310025e341e386970d2616145f28d4f2c9e2ae26a7c2311696068c05196e11701161623a868d0d2627142d48fad0db2075c3058d4f0b09358e231851310da31b44369811168131b6354870f0e1648fc19086190d36144c6b192df274e31b26b1c3210d1a1a6c28996cb24d2309c9d04d6194920494b3e972915593576bcd847e9aaf0c9c8e4915727ad354e0fa90329a9f07ccbd84d4b83c2077411240098012001cc1094449a870ae414881b29a830374aba4d3f8606523c34c829718c52476186891c8a47148c8b241078b9a1724bab4019abd25bf4083400b80160064ae84d3d81c2047a69cc1390a364d1a699c51b02721c3c90b8801279524e60e089389a5f05ac93681689a5b0ccc9f141398a3621b4387851b10da485c69c851b10da34b43cb87091a6604e43e586b50c325b2c35486ab1a5d34e628d886d0f2e34cc09c86250d562a22699c86d10be146c27f93c0827334e409c886d0a361c3c40786a91a6534e609c851b10da34b44078b5682731bd409c4d378d0a0baa37ac51309f6146c436879710be34dc69c8d3d0e1e485c33985bf0dea34cc5ad4d3d8a3621b49e84d398a3621b44074d378a3621b4407851b10da485c27d886d10be146c2df8d37277e1c3a69bc51b10da34b45ab4d33a4962d02698c5a92fe134be59f84bb144d34b6310983e9a570f24c24850129d134960f5830b0c3e09a42fd938f0f7a2174bdf8d1d8cf260da686d5d5010651e2683c1f90152048c96d4d038786115239dc04f0e7616d2188c311051e4eb2680c1eb0bf6187c13486fb10ba21543cd88152286543c11d96f52d225ae40e2938699ef1b8cbec4cf38a82151487e4cefa5e6434a675c5fb27d612e2157c6a1055d33862d8866699bb535c3694cc98b8a136a64ec6031939326e01f80410bfe326a3dbc6210f6d331e2d89398998b07741704cc386160c9c8e4886722aa1cfc660c6f90cf2340265cc5c7295532ae192900c99530cac8fc4c9faf1e58a264ec03b00820f2428083f2855f00fc01e830d055d326e34f8564992b0c3c1858adc9923038408e4c8f858e4fa2646c1c1045d03c6ab882a90f161dbca484021804203c2644c02124cd321e010960699030084c3e43d580420f5263fc02123d131f601096de98f30084ad34c778042457263ac021226531c601094fa8ad700842b54c6f80424972633c0212861318e01093a498b30084a7e43d780420f5a62bc0212d7d313e01096bc989b0084b324c438042582a620c0212c2530e60109264986f0084a8b4c35804245ba615c021295d309e0109354984b00849a94be380422f8a60ec02127f9306601092fc982f008497f4c1580424be2608c02123fd0f4e01083d2981f00849054c0b8042478a2e1c0210b8530260109186980b00848c04037804200da03fc02100fd2e4631496e4970b0084c3e936296e71ba48ca4acd80421a5414b829503ee4e924f5c02126aa1a6c9a982fd022e0c849c848438a921a8c140884293cb1a5c34686932ec5278e010831130fa0a3c376891b2fbe574c23f49dfb01660da4e9c6370c5e06d24e6c6031709239647294b890e30a0c43849c980a2303a4dac30d2e6526be354979293471a6c94b499d807e55724cbc51b1721263628d925292b31a7c4ac49538bf2254a3eec0510fb912ee29884ba92f31bb49b349718096571a4b6c5ff2845259e350986c82670cac09945238a465d7a4afc3d12a950ede1979764826f0e7c09b409d87ba0272035c3b700d516d60df95da88db11b4bb7449d8a521272120c04d0481149629285b492b31b7cbb845d18dc617424a9c61b247125363159604909b1a8442649478652401a4a0c32b2ce1026e2f5809a926f0f0cb17474180ae327a1c4c1c5071119c628d867081471aac3a040458a16599a009c3e72c461d6405180070026011249ac3e72bd524be06e8491070a5552493c34b2105247639f9155050652ac2e382e892370084b2d8311025a456c0c8920a922f1adc99c4913aca64bc2055c61106fe45840c9848300420dfc234920b07a602aa487c6a92c71) (ReplayFast.packedGroup 6 0x1202257c1d703b21b5224ad1f103650ac619586ab06160a244a0963510aa204a14fc3c9095d0a1603d9378812f114413b80c111f619b200dc01b0a9e144c04b84950a222ef498887fd0ffe20541428509259211d423c868d08ae0a7c158937116390ac61588b5e853f006c2a78513012e12542888bbd26221ff414f8b97050a1424964845717ee15346b78b1c8a9b144c04b849514d6144c04b849513de19c224ac54f053e006c142809708f2115c28884fb0b92146437e830b054212542a68a468dfb2db45c5867f8d3e4bba2a6c69b09f6144404b801b0a9e0c6415f82a113161532338c69b0632153415f45c98a324dc424a989b054112565b68c9515ee1a8414184948b0b0c2c150454f853e006c14280970a12144c23c845709f62fb45c1854f16162d3414489592f81153e22b86a10b822d322a6c1911a0e303a24ac5d10df10cbe2fe84452f850a7e00d8285012e11d423c868d08ae14442898509053e27bc5de8c2717da4c443ff88150ffa2d7c96482b1163a609453542b1850230345fb8d4f12ea2ff45ff8735088a186c2fe8cdc853f025c284829f0d36457c0928a58853f025c34d829f056222ea14fc69b053e0ac6092915e8543180ca609310853f006c28c80970a22291c97786a11236286200dc09708c62d0c284809708c62f1c2888ba30792269c4d089a50a262f6414292c908ea11e422b84fb05422c04158885b10aa4864270811713022de414f854f0512046408d88450a92153439c801b0ede1f0c07a8c4918a60ea41b8429f8d3e0a7a158c60308c6269c409891b16f10a861e4860308c6269c22b86a105020a845e993930ffa216c27086fd022e0c1c1868c2516f10a861408959179a0a762d3950a850b025c23185110a2614241508ba3178e2f6494182a108c6025c22b869b08ea0a742888ba30a122f1c2898bd916861abc5e983c90c0619fc33984fb149e0ac455980c9065e2de418686fd10b621543d2921909c20b5414282ad0e6a14f4a1e8c331ccd0cbe19b93a685630a8423180970d360a742888ba30a262f645a1860309f608c415896e116f10ac6197887085431ac404b851316be025c28885090d622d3428c928316710a7604b84630a261424150829d178e1ac45a642a197b21ac45af429d8a22118c04b829d17461ac459c429d8ce6025c2848513259211d423c846308ae13ec98092831a56216c42a8519022e2c044d3898116f2450c14e829fa6e22f3214ec69b061619fc339868d08ae2d0c9c992bb17a62acc18c82bf050a061439a93491a510a1634b86930c56182cb2782730b52271420a866a812f118c28885090b0a20d404b82850d522bb441e8af8850b025c2c2883508f2118c34d85110a1213ec1428af915de1474301829d16061a7c9ad93a310aa0c8489f870b0c4a29cc9d38ad312da2b8214ec60312ea2c1c30e84b9088a21ac43388150e7e19141a986fa850b115c23184790b0a20d404b851b0ce21a7c14e8859050a2bf44ba8afa853b115c27d934b10aa11e428888f315e225d457985fb0df60c1c4f58c94850b115c27d85850a364d2c42a86710d3e11e441a80970d36180c4c38859239a1bec312870f060e0c841428b0d2ca2541a142c97514ee4e9c573925915ad025e2c285090a264b2423a847908c61a3434d84570a22025c14286a70d520a7428d9283173a353c5cd429d9782353c5df42858d4213ec33882850a3a0a1c14e930110b6215489f870b0b9221141408b4912ea2d1214ecba512ea2e9a143c92109710a16350867117322efc980897510aa2f0c90c913f23960a1c1988284812f161435084630d36115c28484fb26b6215489f809709720a74338895905060a1a14ec5090a22115c231858509f64d6c42a9219227e025c25c86ab050b0a1459d40978b0a13ec41a85090a264b2423a847908c6119c346869b08ae144404b86ab0d522cec9ad885524320a16bc68b2e812f13ec9ad8855227e216c3f885590d4219c44ac82810506025c36c82d3050e147491f82850e1618645a385890b160e0c8cc849501d60c3c7678ed90aba3a3a142c4fb26b6215489f851d247e17fc3508959050219c442d87f10f4a0c1c0a28143050a0ac449e8619168e16241c180eb09290a1e6b08b6e850b0a1c15082850aba364ca148e82850b366ca148e86812f13ec4ac828705060a149ad885d102e326c42d85ff0d42164c6948597053e0a8414e8d63028a050c04b831516fd025e2d495f71ace3bac6ce8e8900a20d6cab38085012d359e366865f1d8a15147614d639db61b3475e429f853e30326a7c9750b4e353a4bec621198520d62c2846308ae144428484fb106a19cc35586a9165e4bc442a92192f1a2cea41ec51b250520d62c2883508c61a6c2848319275a20f442a913f12fa147493f8d6118db2cec4b68b6e92fb1c3cc088321064e4d5c591483d8d360c649d685110a1213ec9ad89ab174a246c301881316f520d634d84570a2213ec28d86710d3e0c649d6883d10ce47343fd91eb022e136c2e68834907b146c699981106420c9c9ab8b24906b4eb48af8cc316c9161628985110a12118c34684750dea16145d48ba109f620d46b18801107a045c41983cf079a31b44348d1708f225d45d786a9130611a434b86931ace1b64169897d15ea2cdc195898116d60a24166819f0c16598c63181f9181d)))) (q (q (ReplayFast.packedGroup 6 0x1d3446080411b25149ea0595d51b11090663d863b0a22304c14d8e43028e09041e0847b08aa0344367871519f600f46aa80f7039e1dbc989919b075637b47b294591cb909067218c7b0c76144414d82410a4e394c8408481208203447c850818d1a46cc00d4f9199f600f407b876f1aaa073c989919b076237d47ba94591ccd394e1208e43028e304c38ac70d309d149e1208e430536108420d8cfb007a03dc3b7875b0a4e37ecaf98e6e8a4f073c9898c2f23360ec488142419c86051c63d863b0a220a14284851318261c5439a8e890a4e3d5c1204e4f87621852120c29b04d209ac1a98f91007a03dc3b4876f0ec202ec72982411c9d3e4670289291b213d5e068809302b2568c8208339282604f2120c3b10a7a09048cd4eeb988200dc0bb82be8a4f31ec31d87150a26149c39a4e898e1a57a469a47159c86051c63d863b0a12304c744871500d20eec24094130d1a006c29a871d1ead1c5631d8c1318f6390c0a38e890a221424289845500c61cd437485350e3a1c547758f57970a02041a9834d1d9a377c8788f50970b2e1409e4eeb806603b4a09855107012e161008c0f17093a2628882850a261c34ac795e90e6939fe7448e7f1df23bacabc8e0a9c8731ec31d8c51003652041da96f90d360afc03491791ad3598c0548c0e98f718ec0a880d518f60f046afc0b308a935561a990d899f70d4c76d4c7b82a211fc242869b08ce0eec1fe93ad0701304e609835518f618fc14d8cfb1d8603dc3b7875b1aaa050c0a28f912ace375a6aac35320f533ee18c8cfa99271ba46494cfb85761a3c31d8c131aaa14441aa86d90fb2034413483531ba224a47214c1398f618fc1aa8cfb1d8600f484d9095039e0a6c31d80f70ede30bc8488c13063a1cd46adc267069a14e4842871d225d304e60982ba985f01446174c4b876203dc7c1876f000e312a6aac14518a21a6c15d4cfb8c7633ea6a8c3ab0c29353630a859b031d34d6072810899f70c6415d869b19f5344e12c94b89a1f611c09e4cfb82a254dc2414cf5828604fc8508ddb0a7243c405290a501060fa47248421213131ee18c8c7a9927573c0844c8b81aa115263dc35518e70d4c8404c5b8ed62312628d4812a6e0f042404c4986a23d5a60dc6d9099e131408440998e46057409e833f0126026412f4c1380b205440a5869b02820234241835f18812ff616382da86db559c06f98210eb10036a1e8ccd0ede00343e9836c926b24d45fe853f18a12ff662d89359ab624d45fe8d550a8a1b3c6af4bfd8a7a14fc3678d4c926b24d467d853f19e924d637586e90bde312449a853f1aa2292490d8bfd028a050c6094bfd8dd61ba434a8d0f05760a945fe4c138a7e304c37486e719160214ab380df0a721d643aa876d0efe5b0c08e811f0a3614641a58ab3109a2f6249acd550a8a150c6af8d6918e605140a18c1b1926037ca20893508f634d2624d14b090e31246aa85451abe128c8a68c7a98e70d446894c49890e14f429f8d4d094645346394bfd98922ff28a6c84b27ce51426a8c53f0a7235428a5c5ef0bca10ca899cb8306462d326adcd5b0a7e35da851c6e90dd614da84fc7612ba93ff684f871d21453fc67f89133039e07047fe51339fe23fa40e2902a9fe3070c0e881cd1fe144c60e895f889df17d42778a34a25f40a484b863f214943f614b89a2927308d449c50f1971a0282845c07505c142260c18c0ea0971cb48b5482d8dca07ac30f882d2de9410e1bb8036a0830eec22a50338a366044355884310cd15ae398856aa03f4d3c92d815d067d40363509240a00f1544982482fa72e480a261c46309861202340c6e3088a0f24322883723d61a044174fe38d5214743874c8980a632220c6c6c92b66516a008d4910ede1d6c3c5801103193f661dd91ae9f9f17ac2f184369f53024c04c82609f3f3e7c1d283ab075e410c820904508f6106c824853920953e7ea438eac9f0700f4a244f7b80ae05fc78d81b304e216b403f4f6f8ad256cc99c4f6981a2014c08988d8849705dc1258057077e15a4bc183d32b6d3d8607296749e97123406e94389e7b1b7cba0490f85060c24350890e9a8752e40ec8d429e5718ccb474f1f9f9e42241538edc9ac300b46b04f1b82fe06da762c36513420e6a743c28305122b6a131c26309012cf635586a70d522cf20b3c0c902cd386e2a28f9e9b532b441448adc9af32de428c8b829aeb151477a4d73819e01fa6b3cf1f1c4e3e0c7ec95791fc5270614486ab13824e0a6b0c02b0531353e02b81d900fd34ae32291d52395337689887969937164c4434c7d8bbe176402980590879314eac182551179312628d851d15f12ff6585851916012f4e93b911a90831ac44204bc7849240125e0c6b717f52e767c78f9f0c7e3e9a5afc0c9293129265248a590a32293a524c51d0a362922589c53f0a7a444a57dc445172927ae35582cc934300cc01a829893032cb41408aea91d30f24bd046f18b8a19dc37884da846723a4119977a92b304e4400978c87c31a8418697f687bf0f7c1f0803683130624a1a94509243045cbd342ed83d60ccc176452d8a5a51d245dc63916252166141830905d120f61ef8c7c906b140c15845858a0216123f8c369002919c64c0847e80e701cc17045c98c465c7a2a7c98b088a279a2a6d5030b16095495744af895e06ca1bac375099a) (q (ReplayFast.packedGroup 6 0x52b436382df044218ec1b6869b08ce11a460285dd08f20c649b882bf0322026464c81471d1204b448d8c4d00d24c9a64ccded06da1a6c18c82bf0162088416f86d1295a30142ee84790322026436381412cb63a2204cc46908c6042436886c705a6099c3cc863703e61c949758c0f0152027404c95fb06a6433c7ac8d63216e42f41d48f4a8bbb0db434d8ded01621b4411085dc980b0db434d8ded01621b44110801b0bbb121418c93ad0a9b0544059847686db02c46f686c70da211fc2408b5906da4d8c11082671d121b1c368847f09022d6437492d3056656ec16f8637044a07cc05792eb197d0db60588ded0d8e1b4423f848116b20efc11082670c760db42a689010bba30146338225264e0644b954c059bda0b7c05881e50da212041df80af00fd17766f682df016207943688481077e1534480807f04421b1c23f8b5906da099c0f980af044a08ac2ee8f6e8a9b08846f680b10d8e1b44240847f16b20db49b183bf27de0b7c133863b1a9a0d0460282250ad256ec0c894b9264e17942a64c0588fe12041df94ad03ca31440a080af00da32fc602976d0a6e29248848efd1efa449488d83a11e950db614d82b3028a050c9698c6118420db464c4d4d8d8e1b4423f848116b24d8c1df93ef295a0b7c0f28267296a4c9ca638cfb006600d46a6807e8ebb1a6c3ae4ded863237b2207c5dd0bde103a784cff70d3e504277bc5e508253a2631a8ae527753a1619f97509c9f3b0c6eb8e4728b23d1a6f9cecb1e9e3774a2c8e4a9bdb0884625c2671895353605781f30456177c90e81471a9a036404980bd0279353631980d12762460c1a195fb02ba528a67dc6332d9532de1a0881c98970d4c97a4c138dae1a3c3ae48c186aa426a110c0b10d9a0882317d615181d088618c82208ab30cbcaaf9310844302c4365863b01620b0415d869b0ab21444284851303be0a4434794b12fbe08841338481077e15a4ad582550b7a00a401788c10e6a591c3178413182604f40a34c13817a0cf43a348c1877e18ec2de825500fe1cd4b238829828e045409e81572dd9088605886cd04411fc60c88c0e814f029c620420d8d960832110c31901621b2c31d80b1041b0b0415d869b0ab21444289869503be1a642408569077e56dc2de820d044217d431787348ab31b2c23f44a389021fc434e424180b20ecc03f417381523622082c4470c2902c61208267053602c40828559173a05cc0a4847b1d1218fc0e78ef5105237c20b9c241020a099c2ac8b9d0162304c14d88c10c7e073c77a8cb72d8644043b4876f0ec21e2c0b982b71fc2128c6a68f728947128c134834d2afe438c732815f29c105ce120810502e623066aa81451181156612081050162304c14d8c4b0ab218fc0e78ef51be203dc3b7878b1bda0adc7f0818f001233ea6f6cef51be2073c14d815108f620a687b800907563e0a2acc29b0ab20adc4144c4b8482041409f8558918344742a1912a905337ec77f826b00123e0ca218fe690233c6c8bc82be898f1ba408487172929041605886cf182502c61208267053602c40828c4b098e20440a18b9d1d1218fc0e78ef51be23dcc88983b1290d20466aa863f039e3bd488983b11c9d131e62581050a2602c41208c131bda051c159863b0536204431f81cf098e03dc3b7875b1be618541d88829075623048794df39b4e559c78444c7839e3a146cb8eed1cf600ec1d884c69023204407b876f0eb63bdc2a28df32ace3e8277bcf9d2ace37ba6f6c105189602c41208143053637b431f81cf1eca393c1d88353217d393e07b876f007a18548cd80091b4d37b66f680f70ede1d6c88884450a8a02946f94c4b820a144c05882411826099c14d863b0e2a393c5ce8c4b1d1337ec1b68efe9c9f090431d8c130162041428987150536393c625c63f039e3bd46f88c4b2225393e6098105028618ec05885131aaa1c5608787350dd21c540a382b30d6633cc0848e43a6721fc4ac14cf3a8261fc4a4a48119de6151477b4715821e3a22082c105182602c40a882b7062611fc2348149090a52b4120826705360b7416f87151f2218fc8908cb701ee1dbc7b390fb2b0e3f5a38ac059076601fc06c8093017e04f2082c0b108fe118c0a48715182502c61208105016205142accd5502e718fc1a990c6820b0904609863b214a18fc0588145020a393c7b241058a261cd4374851100aa043c08290ba816342947218241182611fc242846708d2118c31f814b056e0b7c89082dd039e0a6c65b80f70ede20443c58cf300b20ecc8d6807f0ae602c40538255006e15640b9859f03160ec47ed51219dde150477650a5848242940a29120820b118c35d848106d200545b994952b76041429996f106be0954620856d0122022c2ec8438a24344442a28353219944461a990c4a177043c084829328260da400a88c0a14b09047c84e43828204fc046847f08ce11a46c48e430c7e11fc2319473090a56c4120829b1eca33cc65bc03d039e32da679ccf321f5390e120847f08c651cc24295b10536390a7c8cf910a8615148904f91a22e15048884e4f839e0d4c85f8e4f1ea53d961a98ed09ca7056c5be4e439bda00f407b876f04d60d4c8628c55217537b61a98ed89b13015c7754cfb8b363e0a63dc2dd00fd230639a86c30dd24b4a120c31904811c560878d348a4f012c29387650ec2) (ReplayFast.packedGroup 6 0x428885090d360a4c159828f056a12046c881471b72101472980390e5536e631d8c050a22092c0f085130e6a1b34000869b090236447ec82b3056a4e6401c96ad04aa10da6dac1cb038a3eba6cec6151826012c70b4d918d321ba48db93990152082410d86370bea0d84adb80691881363e34c869500a6310cac84c13807a556a3aec75d0901092e000824b18253606a2a957e8497000460285110a2618ec39a86e90d661b6418c82bb29620b0434c869b09020efc2b4824b24aa09549d445338dd25fb429981088fef031c07681850fed35fe0498159027925c60e28614800318ec60289710d9e000428883c108aa03448d78475050a314404c84c50d9235fc0a38d35189935fe31d8c0512e21b3c0008511078246bc23a8099056633a4673869c92e318ec602851100020f0422a829b013211d48d780d112e231446a6cd4d01ee3aea6a6c7690ec23dba4b8c5110782115406891af08ea0a14628847b05361b2c2628319028e34d44628d7f007603dc3b4876f0ec257547088e3f1c5a38cc0269130918b36f41a88dbe86e71da43b787612baa384471f8e2d1c4238cc1d5945e85cb36f46c68dcd1b86374c6d0400f9d62419c82990231ba63ce2000cc0508f6026414d800f0d9e1b4417280010132003c36886cf05ca3aec14d80f70ed600f4057837320ee41a488e8ff286e7044c2668c0885cb0b94602847b001e1b443678475099a1b244628d9d18c20dcc62f95ba86e73bd477f8ee51d3615741b948c586323f9c08987b50d9e0a6c07b876f0eb625c460d829b01ee1dbc3ad86c90d9e23146108c1f2b7525c614d80f70ede1d6c18c8fe702261ed436886cf12e2306e6f895f31cc925c607b876f0eb61dac01e86cf12e237ecabb90f892e30ebc989874903fe16746da83731fa90b9618c8fe70c76301423d800f0da21b3c089829b028202bc10991b718f20afca0482310d1e4d0478d84cd00e21ed402482e51dfe3a6c3c28ea685cb413407b87690ede1dac3b082e51cde55fc7d342e583fe276c7d8400f980a11ec9b8831901320a6c31d97df057652c4160868f032e003c1e286cb0b7a131493d810912e20b9475d80f70ede1d6c8348dcf2aee40c41a8902085cb1b2c1e28319028202bc6a68d4f00fe460c03086b92cbe40fc7c782e5209d25c610987b51be6306c6ee89711ee651647324c1b86a23b6a4b8c0f70ede1d6c6ee88c5aaee02840418e5c85b7444480f400f8632026400790f7001e0c64160819705761a3ca5897df180a11ec284851301320a6c26684cf18360b6c462814685b702bc03f804900ae3fc44b88eb105b6408a4b8cff112e235fe7548d7386a23aaa4b8c0f705b61dbcae39020801f0c64160819705761a3ca588c0508f60a6c10984cd099e306c3da800f1c9e36443b8c0f70ede1d6c3b880a10106398c72c8e1703a226a23b8cdef1bd2374c6d3400f9836003c6c787711d923b041d783730b3a004a3b8c3e5074e004c0e883511db10f961a88ece801f03dc3b7875b07ca002405080a52aee003c04184431cb61d3c0e88e4487cb03dc3b5803d1afe52e41f28ddb223a36e21f2c0f70ede00f43b883e48f6b014c6b94771874e03dc3b5876f007a35fca5c87711b5636ec0e186148ee30e9c4ed81d112e236021f2cda51bd601341d783e4800341a475d80f70ede1f4c3ad8dcf20ee41641d783e70002568216dc0f70ee21ed416d835125ed231664984c5099e34d446280931ca604f40ac8ded1dee5394799853f2045231606c88c499273ac475c8d8d1d5243cc75748c58c761cd426284cd099e23140de8ff11853015c03f48c5853603dc3b7875b0ed623146148f8713ae110c83383ab20a530a66148c931c6d23166e28d831b86012c462511d875e276a6eecde306a23772889d10101ed4446b068637146936461a88ed09b1f363c1a88d909ba707446a84d7f81ee1da43b082311ba602ec1238d7ea2031da487dc761285d43ce0e883ab002542ee34786d4a14b0b240754c05980a4e6418c863b02a202cc05790bb0fb2429285dc0a901660c6423f848508ce11a46c4838100d235a2852c31902a202bc0598c052732026485290bb21e6084c1b650f7a07e0d4481650f3857e0b0434d81131f1b120c6ae8f8ca1773f9c1b650a5815e02cc18c86cf099a133c15d82c10d36065c2418f8dac2e01fa7c0c7350d665bf2781cf811f1a3c0cac38f8aa09b413488e83a5220141361d783a1221538de71b8e3f1c7a38427f3c1db03c20b027f0d09f0ed13f5e16e86d89aff36046c28c8f1afd3e8660891689f3f0d2c8224f0b9e16502c70e4d638e3a358a7c8d067185e416a7b7ce412baa373a7b2d0731cfb14e483a4e3d875e185271dce7b0a8639f26e4c5391c7657546e44dcb9b96516471e4f3383a20d2c7cf8dc09def40ac1a5904c9bdb3cbc1a58f32962f03741d78b169ac7358c838853f20c5358e2a1853920c9353602980cd00fd32fe75a85431d611f7607b87dd0edd32668ef960e980b0c646028150989b3aec7a08dcf21e2020c7204c05863202cc0578c050da20f14267939b05820aec0ef869b00fe120c01494c6980b11fc242869b08ce56ac15f48538a8241ca363c8e31266214c4f746498a8241ba323c6490b7e191a2eed02d0696413a1b6d0730443150c83440b18902128c1df82551ded02666f680b10da2))) (q (ReplayFast.packedGroup 6 0x5f7c15d94b105821b6434d82911882394c09e81df090209441af837b2dda0e7223cc29b013200e40008c050032091429380f70ede1d6c23c95670945149e75985451d61128e7c585451f1111e616d8dc4848b014c0a280cd0116091416f82dd00fe094423384691b1235a2128c4a306ea3102122c2bb0582045436c869b032e48d424041738a261cd2050d5670142020c70f40a7abaa502c6d64019803200e404c829b1a9a0064602863b014e3144a40868d250902067f080f680333014288863b014e0a1400080190902504c2318109180a000400c84810036119ca09863b014e00e4284809902e61b341228251028e02047598eab0a7a0d2475b871d1d59020614d803d01ee1da43b7876b0ec211e46c4812d0246020223cc4791c7238cc71f8e290752276a23cc04b2baa371c6e18db71b9a0714ac040818ede1d6c3b48761027a020405b80a11b05094614d8143056e094407b8eb31d5e380475c8e8b0752072c29342518ed21dbc3b08f03281638e47088e331c7e388402683a903fd091616e8481003618d40a2948100d224dc4088d6882e700043ae80198c76301405380010a2654dc0b987152fbe18ec602851308f254f4288904100c654dc1dd8285087e00e400084fb01321cd437486350d661b64bf6869d19e600642c985352dfe09fc1488c43048a042419081550c8e528cb95830717c64b6c41c88370706079c8de91550e7e0ba409a861b0aee19cc3579773165505ce31d8c05014e1444a9e953708f200e400085130e6a1ba4359869d02e60944122424d8e6a1acc31a904100ea0eec7c085352b3256c4a514245a082018c62182910c6a01d41dd82c12d9e15a412a8dbb0e8e1c74a514173980a144431d80a70a261cd41228099000200e4a9b90412a7a11e437486b30d3a018c21f850909f60c1c0a182b32e0205ccb6742458d6614bc5fd41738b26191c41b873f0fc647ac1b481731b1a3804a1585fd07da4f3c1e48a5682e70a6c07b87690ec21dd40b996a70df6293452b9311148905ce1bd85a7188257dc04080b71c7238444698e34814f000404c80390496301400080a70902006c23184670d36504c04c80390536093436682df021215f415f8173028e160c6c494b9233a09147d445838c5e41542c18d8d1d5e3a7475c81c50025160e07b876f0a8a38e48368fef1b8e07144eb417382120a6c0a081730b0618be8308eb120ce3fb41d881c51b39160e2c185451d65160e07b87690a8a1d8471c940b1f1515f6602824d0002029ca09848108c60b7c08486cd013200e414d814502860adc16d90611d623edc83383b10396367216dc545088a3acc7c58c231b8d0936000875d014f026401c8001014e092e837854520d1029e01c80a701b20da400a8c0508f2000428485130c761cd435986e90d3a4d8c14982910632051c12682db0d9a0efc0ec87890b06350c6a78829022a092c2be8fa884971c74acc824a85b71accb678fd705be0904b7c8810849b0c641b48015180a11e431d85130e6a1ba4359869d052200e400085110132093412d82db0d9a0efc16095ab03be15a41af839dac8e16f216dc0390c763014289800108f2029c18c8369002a1cd437486b30d3a5b3c128d5bb0449093639a82458e3a0912125c9a30219091612282498a8a14fc8354245a0c214f483240a786d2005460284790c76144c39a86e90d661a740008039028a083416e82df014e56ec12240a780b2029a122c63528c210da053c24106be029a106c20d0db1031e5898bd2816330844948c3c8073092c0f08001180a1444284863b0e5600e402980cf04fa0c646338249049a598c9ee80b1028e024c60784811fb218ec0f080cf04fa09441248dbb04aa0da400a966300a6093412280c7042a1b4c34497832b6e304421880c9073a039439484b314923bf47be901b12e244b2063c0c72d5a394c21940b19b22086c6c7403980023014288863b1ace00e47ec91af09020c6403496310d261a6c15f862f028d00e66b3872b049607840008c050a22142431d803918362d6413e946506324eb4031986b057e051c993821503221ad425780b10d26006c48d82da96b3306c01c8d670e56092c0008c050a120a6c1188c6116b212043468697003647cc6dc82b7042a44440a34b5988f22d64af84c61984231848898c3c98371cac0008ddd1bd637a46b3824b056e1cac000829b0da61accb2f8c1b1aea3be260dc0f70ede4bec3ad8349183615148734deb980a359c1258de9056e051c39581e10002142444386d30d661ad440891ad2c5218e421a85f31a8e14da6f4c0391b71377624082b58d1a1b4a01ccd670e56092c0f08001180a144431d868f0d360acc14882b509021b4c6ee827d036600e40318c671b75377631d82b505661a540f082df00725ab47bd81f3200e36ee1df82550825359e395824b03c20004602829b0282084c0698d910d3612046dd83bf00da0b7c1208d4f1ace39fc07b87690ede1d843ba878b1e164fcc06e90152b1a403a6ddc68f0da51cae31d8c050e5636441258dbb056e051c28987350dd21b0c00084a303c214246f481470d2e1cd4374970b0c6e07cc6ee87410c5d377631b86e91bb937a613e80630c6a18ba6eec33d01365e0a317c697042a06443174dbb8e5636e618c82be9b23051410982be8e57092c60285130c761b34361873503c2) (q (ReplayFast.packedGroup 6 0x2660c7809905df07241a88ed11ea637844d490b2831f050c0c78ef31f3a2384809418f8392063c73d8ee11d4a01341d59401287d0b6e0a280d300b60b6c78b8e951f5e3f1c1528c8e85b70d447688f5320020a9c647424b9ac204f204ccf710392431480982a30131062e069826f2d320fa403f40a58016133c36084cd098a1b2c052818b09065024233808104960b5e78b8e951fa6374c7ef424b8392092c7b68f5f1cf63dc46d383ab07d60a9c3ca424b8392013412581d50f6a09446cb8eef1dc20fac8a883ab1de509461538770849710ac12591171de637bc87a90ff01ba0fac3b9424b831e3a9477382c72fd1063e0e482a72c3a1dbc3c5818f27e61574805418b8d82005c37480a50292054426686cb003218eca2d82f72916081c10c80392e06062a122c2a70fb9062e4d08380814b133c36084cd0d9618ec069805b042e052c046817300ce0294241869b0307303c0fa8182814b1b2ca4584cd002e02cc37495b70412086ca3e4099858e600a040c7f9046d017e12a835f27c900e63748fd907ea51f2008c2a728a200443b785f90ab616543c58b15026a20ec177400b899e1b0436784cd098a1b2c3748019007211d423d820d0016017c0de84a30f6a020412894510132072c7118fe11b5d02667248fe11bb502060e481d1048a36cc0408e2480bf502404c80a5074e017c0098da280bf0e9c009805e813350242b7801901320e9c009805f1b0e367c6d582a70aba23f4609405f809a18543a5805f1b36362c40387c30aba167c1b888c90ae60d641cd8d948133111c04c8e791b4a3c5415384450f29026630a8e931b265224741814301323b3c06784050546016c16d400b80321ba423a847b041a18ec0a2814101a6016c00581bd169e46dcadf84428017034c02d9409001602941d3818b1cea3c84782804f1999062e02686150e963b24746824b1d3d0296760908f1c7a3d12005c0d300b65abca0486e9014a0e9c0c587b5011609bc06594e70a6a3b1416b839d00160d44788439d80a2013c793400b8016312216bc61506a214fc76b418b874e0b5c1ce8c49001639c46668f0080171574005818a873b013c0258e0e8317466c3a5876f0f1a58741ce818a85af013430a873d0ec20d44702940b1d010296069805b08f2029473c8f251e2a238478340a58c2a0b5c76782a3014902661f28615013238540258c128a4f150c7f24479875e0d4485a444380fe1a74b4c83e9804e0a6216bc3511f89092e3c6943e841b55940ed973b2be9016e02b81d500fd00e626786c10d9e133426286cb00721ed40de81db03aa0b5c106805b042e052420283e9049610142a1834b1e3d0fa6125843f1c760b6c1a58e9085b7517c3d9834b17fa3a8a02dc14b080a016a106c3a7075e0e8477195b11dd1016e10682db00b60a8c1a58ecc841b083416dcebd06923afa16bc7b503aa076c0de82d705b6085c0a48405088e18541f482a706963c4a1f4c03d1e9a368c7908f4913b60fa460142db820a026478782a91e850b5e3da81d5037a111c2a186151826013c7944039899e1b0436784cd0d9600e416b81510422110c2518479007e0b6c7038dfd1afa0fa4026915085b7012c3a6875905b5128e2518ec903963a32251c1c903a23a62221c443075e3824a158d9a88f33a5c6ff8d8b009600ec94095fe85b711142a18f871b310b5e31d8213042e052c0b981bd03aa0b5c16d824a873b0a8c73b42db80b60a8c2a18ed485af0b5c1d78ed906a23b2216bc20d0497150c763420d80b602941a88e76814b517c3d98bfd06a23a8202dc3511d1d00e626786c10d9e1334365863b007202940a88211088e083402d8245049609467a681cb1e1d092ea28876f049639240ff8e2284973f842a18dd8848b07240e882d701d63c72106c03d0c2a08341538f491c26368caff804b2501083630a803d1b3e383478c83e900961f7a052c213042e052c0b981bd014a0ebc2d18fc1054a3f2a0b9c21301a6005c37491b700fe082410d80b3291618dc3a085f51f1a0cf419c84650135029630a80990a863d2204cc2a5054e3c4201cc6cf099e133407b876f0eb602640a88445088e150c01c8211014a36c40e48dd8813303dc3b7801901a611142238543007206f403f80b311e500e601e919b0c2a012c70c40198c7602646028001007200640b98479049505ce60285130c761cd437481730032000460285110c761acc679820d01a210746818421117a5d8436c420d82e6006401c8001180a144c04c863b048a41841068715204614f4832871d1f3d083666f86e90d6633cc0298511028a319c10682df021214cc629424582e6006401c8001180a144c04c863b048a1c5416d850902860e72122c00102e61ba43598cf30032014c066808b048a0b7c16e807f0212118c128424580021acc60281450c7608320b9c001180a18ec00c8173048a11e628880d1208210848408480848b05cc01c80010132092a0b9c0010c76301400c817308f20344288904109021424210868d2b3a3d5c37482450632051a23cc0390132301400080190dd21acc12285090c7611e40a1839d0d9a1fdc251815b02b20924a72853d20c1128e029809318160a6c29380f70ede00f435986e9027a2e14147915b2e164d8c38e89172b4652e42338077085609247c890611e72416c02e8f4a873b024c35986e900a6) (ReplayFast.packedGroup 6 0x126e0f187b488f30d546e8444389363f3a21dca250b2a288a1fac4652cd2495cbcf43eb8bb617b411543e98bbe4e121f2c5d92e9d0eb61059374826704cc50d832714550e76adf801d02790e6eb4c81b286e7304421b43718c7e434a1b3caf509fe2bba17bc44514390bbe2228a7e85cb3d0c83c82c91fe90b6e2ef96c8848b00dc60783668307060c842834920f5002e00582450a6a236a128c0af029109360888d34841b17eca6f820c848b002c08886e9098a1b0412297ef0bc6525a122c245099a131400581110c761c6c26386970bd60eb42418511294610ca122c6c1098a002c08886e906d20054a4b420d8d4260da0ffc03d008200ec6c941cdabea5134128418f83ae3c6a0c1c34b06a2429a0bdc1cd0c2905ce028804d1ecd041601796a281df0be434e40a787a210da052c3a11131028623484652e79026627e850314ad02060778c0a8073060c83d83532045004e0bf8036802301341ce400fa90a18dc990400b8102004401c80190d961b3c0058011001e026404080128133073c0e381cd031d004e36786cb0c76004c05083a7075602943ec80d106aa376c04c8e48814b0d5484c40a18c7602943ec80d106aa3754722809984d224a2009c63b0142004c04c87d901a2029c1aa81051c25029e1aa8da281330d547a6863f1e8d004e020863b009a185400987d901a2029c04c83551c05029e026874d0eca0d5413480bb1b09004e30a80a700260d5476140a786aa375c31f8dda814318ec05080a71ec618fc7af87d901a23854082c04b0131029e31d804d014a1f64068809906aa3912052c355211a18fc84740a186aa375204cc08300764a1a007c0110102003c01cc5110ff1003e008800b0d9e1b2c00c800f1d524084797902b28a20eac026876f0c2a07fc0b98fb2801f18ec005808100221b3c36580190132028401c800f0fb203440528143020a029c75a8d8d1c02577c75741059b423cfc79d8f351c220fac1d5804b22a1029ea2886150ed2029c3b0841b1b92372a052cd73014a3cfc79a8e111e620eac02582a51825029630a8351014a0eac81840a7814e415c1cf905c814f0eac1d2905081431b2c36780990d821ba40a4803905ca11d400787d900ea018c0688c152a160284a26875506e61d840538e212c3a380201cc43f020a0b9401c8c92813305cc04c40398c2a004c79a40118102002c39686c10d9e133426286cb0dd2006431d836908f600540a8814928b60bdc076824500220d5401c817b2b7a522a0bdc38104aa56dc017803502f6375c7a390991d86424401d9451039e328201cc63f041a3d345c68cf4802318ec00c86cf0016020423d81490d821ba41b4801528b6054417b80ed048a00e40088dbd1d523cbc81190f12082020c0688e2c848b56f430b962b0451004601c86cb099a1b04005808108f605243748369002a516c0a882f7003209fc0768307098a56f408b872d003218eca45838104aa56dc01780352df200440bdc24d1a1d004604c8eb120ce3ce46e280111f6d00e636586cf0d82002c040847b02921ba41b4801528b6054400c80ed087e0b6c01c92490876185c9a6822902f648f41e940398d821ba41b4801528b60bdc3608369002a1ba4076945b2b7a11ec36580992916095401c8f0d1e7e39cc1228f36807300e475c905d0742185201cc43f075e00e2128c5570d3905cea888ff0820b0e9c1d79056813307240e88fba8103002c36784cd0d9618ec082808102e6094404c8ec284a318ec1aa80991d6105ce31d817304a20bbc31d809885df42347a3909907560b5e0e7861484a3026481141738c7605cc0a29481030505ce0b9809981aa357a040c10500161b0436786cb0032020410680990c7e3d34847804d01ba0e9c3a781c7031f3fc4a888fc081331ba4797902104a20b6c668804d01ba0e9c23a874f0d3a06f40bd95f4810302041aa8099028a35ca04cc43f197d020604081450131020621f8099043a0202082c00b0d9e1b2c31d847b2a6e04140c790231ab642520c7c18f05ae0b6e2a19026831f0874106818f027e094416bc63f18e509467978fb32056013458b420d9d5218fc764418f831e18fc2a190a0831f3cbc7d9902b1f0a01340e583af1999041631d9537020a063c10e8182831f087404c80a50c7e35ca04cc0a50c7e0ebc0e88098820b18eca9b810502e5060e1a88355206905ce1a583551ac64112082c63b2a6e0202052c35506a240f204cc61506a23cc2040c0810a4e18fc1d781d11d1618547864081810202641aa8f3e813302641aa8eb88133072408240818c7e0ebc04085431e7502060e480398c2a32fa005c6c10d96006431d800b014a02640b986cb0d8202943678039030608dc288808083073d1c7619099211a3efc4e38dd68073133405284c50dd20da423d801502a2522c103821900be00e48488f471d8642647df8dd7074a072ca4341738d96133436084cf014a1b3c069805b031e034c02d821702e652047a38ec3213242346da8d5082e7034c02d848302961a6c046817300ce060a0c7d537042e3d1c761907b1ff603c47df40a58dd2084c0c7820d08ea02920c7c21308f6029610881508133002c26786c1099a1b2c37480a50a2211d423d823728120b6c16b809903aa016caa487b50d3a063c17782511de5063e0ea817f13a6015c3748207043209c42fa94e31821)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ed62ff8f088f673a1c4c0437588ce0dd204bc62d012d1d56185966e8887110c3aa45258a4a31fa2dbc5b703191e7630f938e8f3314c4a8947958d4248da3c6c329064a286a3b9c5e50bde10f23b8c15d0bb91d6e0aa85dd903a177224cc43509321d562f585e308711ca629884348e4b185c16d84108e3f16643a6462f810e34f22ecc6f517d913be88d946d20e90fde1fb82db2ffd10ae3ad8e6a88534b3c29b442580b200dc607835f0905104e93f851d30cd0fe68e591d50a1d0fde16d82290bd210ca1f5c5550aa617ac2f1963687bf17642f0825c87a709c4137807e85330494128c1310a6d092ea5c81bb05220ae210cc2f9068506661ef95e0831b0664a45401380b256bc1ca801283170344996413d82860aca000c0010016473a082c5fb2bfa60da077d2a727e9033e3598e8480231c7c077400180220004005863b019e0f0457285290d6618d43928c8b08021ba400b8c8b08060fdc17d8a3481b3140c27e8ab8803b413c7a08ff3214a3aea000c0010da2033c1e0800b0c7600748d780d703c618bc13e401d819e002c00880010da21084ad684248003002c35986d5099e033c1e080110c7614d400080d703c209f400e95bf0a521e6409e40018022000400b814307d5000600586b30daa1ba400082251a96036423a815081b3575c36a40018a5218ec067801100161acc29a975105ea1ba43908a350002185c39487d8819f004406c81410c76002c008818b01b204143a58721099e0f1435986e9002e033c209821b04121e6427740cf8a521acc0c580110dd2005c076800b01b204143a5813f242a133c04686d1078a56b428b813d016602bc3cc932d1a9e06340bd80cf21ed041626786b3001600440ae818b0da2583406c83c50c76104c09f842881b318ec374801103161d5412886d10d66002c06c84e5020a10146bf952101d9041637480110d66062c29a87550c76094406c84e508ea000422180ed0496527a06cc52902a21acc0c580110dd2005c076863b0eaa094439084cf0a6a0f146bf8105146a16bc1ce821901b1094617c82f502a211d4a4f9533190d04160828a352bca23ea0c6c17b04a1062e1e980110282002c359842b00220f4c04685350dd2005c076818b0e4204fc3b8813d01420004427848305325f3c1fc418b8d660044374801700161b54267842b24924b141e9863b0e4a062c2ec85e90c6e0634209813f044d10ae1e980110282002c35992c5002214d41e9813f011a1ba400b80ed0eaa1dc409e80010142213c21584828ee31acc37486d505f20bec34e800125aa019c0ee81d7211110aea46829887a7004421583d309ca05421e9c42b00161d5429a801102a211d41e98443080a1e721e9c6b30dd203b434e82f907a510ae00586b30eaa14d400886e905ea050c00b80ed0a520f4e35984cf258a1c846bf809b020a04f421b802d085657948cb83d3203d1d56005874b8d665d4239dce651be2020c3aa472980ea4b52334c3d12c5118be3748c692605022e04590768853207487b42578c36187c4ff4011802202cc12b42f78a86435212bc0110a2205220d0c6990d2e30520c5d69318021c92069c6170455022e7f9857520bd01c60598148808705d439d40118e96142439486350d66002cba884cd0c7600440a39481099e11d427d8001242a1ba40698053085255b404580cd00e2095c803938101021a747da827f05ee18bc3b8804281a71d2c39484cd0c7600440a39481099e1acc23a800100164854374844327021a740d080d300e2104c012818a83430bdc0d086690ee318fc62586d11aa919a681f8445192a29120d0c4470d661e64a478669095e09a47a08ebb1fe603ac0d086148ebb0b54b1f475ba85637da3a5c01102951cae4c184fd1371156e55484ff1541104e06991b700ce01c217bd0c706a641a2159cc4b21ed09462ad9062843f606483b42178d3a1b5415992d483ff09a4a87417b8132291427f8a3e819f111c7fe8f7902f63bea052c0cf00e1004639484cf099a1acc00586e90c76000418a86352ea2004410c8217235e052423d8413088631a402980cf18710046359872900165a5cba8831f0002133c26686e904a213ec23a847b028a1cac0298421085a1d6c9c0869d043e1d2c13f936f0182096403f8011037a07fca8e8b9d014a3dcc77a904d0c2902960528ccd1d7618fc77f41ff83fe230483441ff802207fc223862f23360bdc3b782d51e9e5144765475b8bb617b43ce954704511d567b98ef521e237c2395c251028a11d439486b300165d4431a8001099e1334374863b0eaa4e0434e874b03e6097c1e984552b7210963958c4c87a703641e984248eab110c5f784548e971ca418a86b300163a12128c7290d66002cba88635062a133c26686e9002e09440a48223041e10c419f92eb04be01fc0ec842598121b52209c207042217d49b78425067e4c8c137824708251cae1aa8df28827104c36a472980162b9238ac5af00fd19a622289f68737523c1cd42a189fe0a82317ca11141e285c5068a070b87152434f935b0dc619a2278c46509e1156e7b690952022156c73043d39a9e096406c424587a6410c12240818d321a5c04045a383ea170a2c1cc41057515f62228adc8adf0aec16086991f6915a60c880368ab70b1c49c4533848e09f2293c59b0b322af2263c219256d128e2cc859b14b5) (ReplayFast.packedGroup 6 0x308e2a28df098374c1c0f9952a800b10cc0028434982b112c31595c92a750efe1df8d4e9827421c8128355208d302e1a983512051301606b86631a0530062f085e90cd5160606f85812d852316c27903f0692413a23cc8c506a611e25fdc6650e692fbe86b835320e92f4e31794ef2815168e37583db0b4609125acd5b716b12e7677d80eb1ef12e662ff869f30752e368918f79091a441a5c2d5151af12dc6199921296b3095455e4b4f902a5eaa58bc639260d2be635f869c91eb23d43cb48cd95f215044664af9919a150c86f48cda1ca151487041ab83f606aa271d4c72a7619aa001d8870005023604684e28fe30954a6747e188b234e23dbd811165115a63728d6e8a9b15342b44003a272000a37ad8691a051bce51c8309142d12e6a6a96f68143028425c464985be31ea2ecd6cf057115a686485452181138e271853d0a7e44322adc3d50da5023629c808c8a9b15042a190be89e707d401b44e3a22a151488f44b9a24614f4894442988ca10a427940038006119e232847e88130d2487342998dd648ba050c53909c502362a08543221d000e04680030e6a02820cad3d52645028646690d48007023400180a1219214f40ca90d08143000c0508a49024a182c3ee915e8143023400180a1032b065429b40a1814244a20cac6ed03ee182c3ee8d3f02ba4d92050d11f0a8a0d4c88a866520e10236001808d16b21cd40ca84ff0a060284c3a8b990a3a156c2ec408d832a0c3c9bd850309fe02345774195800606545e284fd174210242a6419588ce000c0ca8bed0ad21cd45f484e30c3a12e429b886b102a0a64b6a814d157209a432497ab04265bec5d44569832a000c30581f70dda34fc0928a56832b065439a84670006138c2adc29902951536233873509c60a64b8a44e38a8244920cac4fd0ab6119c001937b032a0c8492f817a832b116409c88010c1607dc3768d3f048a045c1e384e281431bb4b088c2708fd000e0ca854d00062e045cb8b770142432486a85450e6a4304332844b20722dac1a681b9a622200409c40a1832a000c5c08b77172e153446687352e0a2dac988880124d204e2001c19508ce15340508d11219243442a2853721aa430420b84210e6a199432f841b0d7a3944225903921a642e44e281cf000606e45f240038ad23d54246800317b2506414f8ba08ad3058c1a690aa88cf1bd42b48bd881430284184846681430c24050808d15fd028618480a1011a2c72050c45906120c9c09c8d391002045c988814d014202cc57a454d832a15345c084fd26f62daa2a6c5390a9a06545ac87350de62f1427e970517411bce3798bed064e1aa4387886722aa052c08b96b716951bce27e80a10de65c145de46f3864e1aa4387886722aa5c1457a8b1727ad17662a090ca8ad314642ec454d832a0c242a684679612023623f814b0d3611a42338151057e02342b4454d8a9a1cd405084fd06125c141b3454d832a1bcc18487b71612319c23f854d09091ede27e855b09fa0284193830906ce02cc0a68117251a26ba379cbc509fa4dec5d0455ba6f62ef2050c47f02961a6c05082bf02461fc20cac1950ab61bcc68890c921aa14f42a2873521a2430420d865f0cca105c4e290390d7a04d40dcc34d06aa33bc855907d04a606e2379c1950ab60c3c46687350de62dbc5c18ae10a3a1aa46638b7b0d3e17fc9d186fd86562c8a379c1950ab6233439a830f0de62de46bc8aeb198e5c1437e46f3861e54543798adf198e2dc49ad8855227e604459046f3861e1aa422c94ed26961a7c37987e115f211fc0a584690142119c08b81230ff63bac3db8fad02692be657194bb12ea2b741b4898707920fcc312809f2c7a29ba466d1230692151429e90eb223244a420d8537220e05740b181651ef21234466455b832a0c2c86a90c90e6a151429e90c121a2199429b841b084240e485c8e51069a42ac0ae81631f2e55e47aa419589fe06549bd855a90af215489f98111645065628184ff032a2eac1858b590e6a52ec5f08ff710aa450c0a581172d6e2d320cac30b064e2d6439a8857032a2d3a42bc30b09fe215c57c86a12fee2cea42bc3270616140c27f851d121e215c1b3886729761cfc7fb8b0296b3150486741959492052c23f811702461a6c3aa8c0f057e06542094b4fa2a62c5e08b814a8d7b193c58b42458c164802056c0ad0489128635e981c8933128424c4b178cb217d22bacf6b1efe15d47964b13a21244b42ba901a8ab72d8c2818b8081b303642ad4acd89fe2e9a55ec62b087906ae0d5825e94b7108ca3749ff802a0eac1cf8d4493bf338c1aa8cf893b74944a2949d780a6016421a497d8d4e25f24e9d107294e406213bcc11087109d613a827700fd271e9258134935309e413d807e892713fc249472786761c9a4d1cb7f156e4aec5a446f18df61bc437c42f582de0bd40b449a18dc21a9c998923e817b02f49d84493aefe0c9c28d8d333066219c26d873f09252606304971c92e30c94bdf493790ce34ca48bc51b14a9234e28d84ff0a8d029602980a4919b39ac7bc94191f4906662848198918317ec8ec8c06913317ec8f242438486093c2fa483b8bf657f46034829a5961bea40ec0d10fb1201e18c9198870b212c1c2877a8fef038407e47df84d223323eec69915991f0e30e89de8a671444637424b8372092a0eac1d50a65)) (q (ReplayFast.packedGroup 6 0x129e0e5855c892718942cf448998e610d2221c30b094d0fae60a866e877b4b445ac413b8dda04ea182c6631a4902f613880bc857b035c63042b786165cda11bc30b0925020630f8080839b182c3ee41af8c6606ba0e4c501239a20c433983c90cfa5c9426d41c38dc640ca0ddc5fd0d01068601d8c8c820f1acc74440ff8dda34fa06dc5cb020d03161858c5880271a3c00940b983862ff2040c3252351010e01f80428043035c1e08c38802f1cac27f850312dd005604080b90042122406286cb002e015c06d805913fe005402080490e921dac07f410b8612242a07fc05900ae015434c85510aa61c1c15e8c4511d623fc481853b18ca33f468a8d4118b9036e06d81d1038a32d206dccfd0386332a00bc01701b6008405c80810e0e17b441340dba2ea1224062801506d2008405c80812b06133426785090e0e311434c82bd0aa226a439a8001160e2c645868afd1ac219fc57940c580420204c3040218172020434c80c5057e084c0f0848902261b3c0108c89183e343461d40218912031404080b90d161b3c34c82bf0426036c07f827100c6051c6408021067e3a1469340ff89121b4436785e30bb6199c2a985572a1202e40f0811318f2192400c8d0913a1036e2668488818b02e42448113264502e624480b901021b3cabe40b999ce020600b84890d160adc0dd8081077a1b5428882368103154c2aa848903761314af283c10bc617ac0e4810b01021cc428894a2810317ac08581430aa6155424481bb098a57940e486cb056e1544336880719ca32940d0806701fe02e42f586972e6a27fc2ab8555062a277c52480c50192020401b815f01b6030c3a78c46834300541b4868b0d2e1a442a883190399042e0a28143039212240dd84c5056e1a2c34883050e62108426785110e5e14d408581a0860b05142108c6b0bc617b42a8880704be02e418a80c30682335a0e4c2b72a4106ee24484c507d60724244868b056e1b5437f85070d32110c26280010e62050c2f185ed0e3a0c143a084cd099e0f4c0dd4443856e141c34581c90daa122426286ff01721cd40a181450e6e0fac284853702ca110a39bc6990e0e17b4182987904e6030c6238cbb1946320c4708cec8a0f122434582b703921b5426286ff0bc615442ed866b0286141c336880707d6122400085e30bda1a6438e830504ba06ee6af9381037519b62ed81450bda08a2283c5db0bc60724335868b056e141c36a41c9856e1224365866d02860722336c5e30aa2176c2a9870703be19b4ba241c9856e12243658c310aa6155426295e50e6e00546ac8caf18be325c67f81c918b6562a618c2b709121b2ca9042b78286122436882b70d9e154c2aa8cbd098a32b4af28cdb13fe317c6668c968e6f30c439b8ca4856f00541b4868b0d2e1a442a881dd056e0732673cce706a634626c9c16329c1349e0998d26986301440258c309b23077cba24c9f9a5227f24ecc639193d1cbe034806308a90bbe1778a888c0f181c39741bb944e154c2ab81bb1b22276232bc64d0cad362e8518d8a9b23289cbe58a369b1f303c23f4d8d87ca08941f491c50339362e91685369b0f18ac2fa8d85882e19b26c1ce1b1f450dc61b890389aff13140004d7d9402298c1db8a3686e30dc48604d7987ca0fa421b4d75982e0c126b9cbc1110e22f41dc806c93830cc44e04c23838a30ba4edc03d00823b9238ac1630bb90b96a9f82fc85870b0c1728f51058e3ffa261c3bb09851c0ea4c87148bc3308c6fa42c58bc24aaa161c2e5058a0b0c791463f8d6e1c0a0bec17d2dd11686a0a853d13b5088e2d0855d1fb618fc7dc420f841e088c2fa4c1d8966016460e4d6f888a29c238ac1f30e2a08a26b4c10105c11c569d8919d04b5132e38a968c8993132c264807e9acf169c5e74d6386561aac93e92c28e2b16b438a40c3864e030a6b0cb070a322bf2039c07500e5357e29a8f81273d350e35786231a8531c603782112b9904ee29583db29a218ac09d8abd0d2e31c42fa4d5b8baa20ca6aad15510b1354614482cc93b71514861459f8666276cbdf455d8aba167a2e8c4590a3217423f5c3a10fd53536246854699c3181467045af8b5e1b6267acb8319ea2d3255ec05300b22af26a2c54b0c4633da6a1c1a306520a0416a92b49a7b1ac44bf4d398c6658b24d0c54b134134debe996f483ab07540f196ae9a6b49a49494d25a7aa30d2688c6ad30350e3e318838f0b5a58b2346c68d090106be0d785af2d1907fe0f5832503fd343e32486d699c718c435a879c90cb043ca4b40c3865a030a253d77f064e129c43291a519c5340e2c9950a9a0318cc0d8859099f3066cb244cf5a5762aea05ec633017933ce1928d2499df20e4b484ce39a6e5aca66fc2d53055334640c864098b30c9468041718c625a3209dc13b02e23162245d0cf1eb2122c86b4cbfac8a5b6cc0b4ca182ca5e12649c2892f7227aa647c6a11e79322e30e820c990f1ac4144884496e318b4139967a9057455c5b84169905605a2438c32510e1085e36a82dd042d31fe0bf84ae81ff178c07f843c98f7177c2f3866698e76174bd64c0198024982605cc0b20fe0d5481d478d8f1a27d419189f298df03aca2883292201090612a818d048131a6229828521161152630c66520813136379801914ce31261858a368de71bcc185830f141130f61a983492091) (q (ReplayFast.packedGroup 6 0xa6a9b862b0051022e83b83af07560e94834905920be54dc1af83ea803b40b40ee8fbd007e01d403e807918123fcc02781e520ee373c00e808b20ea05947208149075e0e9407b9068829306f484f873c811740b40f290770a7a41bc04583af075641a482c81a508f605220d2c01d02aa3d0423d8358811706f4816807500fa01e46048ff3009e07747de803f003a1d243ab81531f1e0554035cf410c2a3aea00ecdcf03ba3ef401f807500fa01e46048ff302ea079483b81bd209e0efc720806b003a3d040b0907501160ebc1d29069083a417a045c3bf1c823fcc027873d0f1e14fc19481a920d21074045401d81f201d403e807918120072035d04f03ba3ef403a807d00f230247f98175037a01ac7a082c9034a1e4c3be95631d7501ae0358dce82a7559c6e7406b837a01d403e8079181207940ee8fbd1fe605d401f904f077e39040a98f8f02c241d483b806b0eb257ac29e853f07c641bc83487d9083a03249cf85ab20be022c1c4851d159101ae02787910e9a519c0d383b120be15cc035906e877f3fcc0279077010608e4ad487650f2252740d382c90ae6022c7a0806b2f2e41ba1c3c1d1185d0e060a08f8e86b341cc75d8e7d054710840ae8e41209e231409f8c6f1b9d091601a9626836b072c0e28fbd1a263fca0c3c3a1085a417a07bc41b20bd03c638688c480530ff4bbc8029082e0f6483a95ab28c2051406ac53920e500a667483fd077623841078c45048a40fc7de81f501e209541c0905f06b200a403c8ebb055203dc3b4876f0fae1e2cab88ff3036a15cc1c383a320de044c159402987fa0eec1c08029207e0354bbc9619077e23640de8ff3205a05d415181870f161dbcb0e8eba81e333a406a824503ea31147de820f207e2384bbc97530b66624c7f98cdb246a01547a080f11d75336e6748c451f7a083c81f8ebb01e23d0408782b299af55b420c88e099a7108483a41e383c6077c7de81e5205a021c75d82a709fa1602664d2552d9d093e1278b588bcf151484e45338a7e14f4849424f8bce0c542998201049e209e288934c849f487c127831503ee209c0ed80d70ca609f265ecdf90a7a37d2655c2970252457a299c1f7062a02cc2998fc2991f1aacbd2425f868e2e4412f4199826206623c4c7892a121b62618d17902ee467cb1645798c46068c2bc4ba39c560b1c70e4ba18a2212e25cfc68f05752e6e13986e911c21cc491886291b092d8699496ce81df0c940778970965f0d1c89d426d838e09b4a27943c95db1adc6184a3da58e0f44121496b830a259a406c46b107a47823efce2d06a238ba33dc547101a202c40a91eb19925bd2303c2d5061e1a848a083570b7e536c3e3431d947a0c745d187df0cf659745b0431d8fbe25ac5d0831d0c0e32f24b5caed16c21f7c185896b18ce2e6c5978c8f1fed1f7e8ba8cab17461f7c576d6ef14791f7e5768ba10d420c3c5b087df147a0cf45978d49191e60dc5cf4cab995619ec5b04cab95da45d45d08cab1479332e27f87fa99570c54350830f2fce497c54f8321165e252c3129203173e4504434860b04ce1e94b68965692d3494443787108fbf1f7c5d04965a2aa1cfc68e89708fbf2d841858a9f03d625a44b58965165e0a2492187bd24a220544378ccb1736480c5d1856b173e09a430f85fb19561f7caee864505b250ea665cb2f153e59545b04cbd80322e7a647c85522864aec54f86b32dfe28f233dcb2f0cf60c2c8ba8ba08cf71aac198828912d619ecb1a917517425dfc4b68c8f1736319c5764cbb8d6e390a60cc191183132d614896ba9903520c6404caf8ca217d2656c2830d420c349f08cd2994b0a245364c8181863202279c1f909e5328e162825e98f70f1463d966a992f182c3454c8d9822604c01b4c83861e2bba640ca8d06462a7237ec3270df931e65b88c7391c210649314c6b839a5b82632c7ad05a1012e062804b03fd318e0f385e90be6481ca874b23acfe2c8a573c30b061e2b9a630cae716ea34f45c34c198d6e30643a047ab957209a45f4465d8f56216a32bc1f70cb9141e44392e103ca141a00ac0150cad317e00a8d8a98bb00546c3420f802a083a432c01510c9085e00a82168b4700542d14c5b802a57c257cc01515f11af600a86bc8533005414c4245802a091262cc01529fd090e00a8242898f0054263405f802a017a623c015292d311600a8fb4875b00541d647c9802a1f22256c015095922a600a88a8886300542184979802a25e261dc0152f052dce00a8b7298730054b004c31802a5ad260fc0152fd928d600a8a34982b00548c84bfd802a318a5acc01523e92c3600a922495fb0054b0a49ff802a4c0a4efc01526b1253600a918491c30054b27484f802a58423eec01512991d0600a9362811f005404740ed802a03b2213c015084d1cde00a959e8e570054add465d802a1972383c01529291bfe00a93e48d3b0054a504095802a025234cc015109d1a5e00a92d28d2300548e844a5802a129224bc015092d1a2e00a91888d0300548c645f5802a17d2336c0150d3917b600a86ed25c21f245e045eb8b260b4c97445e3851e35d22edc6732ee509de31a82768b9718b4bda4011802a1ba4008459f8562601a2aec6050cd5155e30581f701fd1556350869f15e1154e30e980b180d15466c496628a77596c0ca45079ae64b820eac07503a9) (ReplayFast.packedGroup 6 0x17d2082c2690c3e2b3c350830f020a10fc2228b1f07a2092426385a083bb14d43748d7f178222f465d80f907060e6413f813503ba29bc53e82d528c61abc32e41dd8c36076456796430bd621da0ecc6af034615ea0ded4210a322dfa0dac519037506a66688576834f09a40d2875d166d06962fe8445030f34dcacd416f95d22bd458c8a79088a17f40f583252dea4a34be982e8827f518409f82da82b320541a997aa82ab0c2458c415395521114565414987b6578a09ecbb30de504dec4d989c823b626c58e41078c1609ccbc28177044d040e64a8af481fb242c18588ee81ef1444b8240f19a8a3192072c5310c2e0f4423685f51782040c27940e1816614441bf87f881ab18243988d490dd228f408340cd96e2105c47040bb8f7a21aca07409d8a361ffc43588b709b5023e047809c81731e648fb93b905224cda04cc5170bda2922043ce0b007a021c72580591cbe015c71580551c3a019403382e105365244a19876f091a308c73386d11cdd021e705808705a60a9c1528e271caa0844a86408780ae015470e8e2b01721ec43b594911c1501ae13e8006807f27fc13e4029809e4c7a00ec11f0afe03ca003c06b044241cc01f906f000e3e3c75d806b20d200a46e7801d08f641641d383e7180614fc3f4907509ca03c429b8001089101ae01f906f000e3e3c0438ebb078200a46e7803b0132390402980d10842107483a905f01763d0406e849101fa1dec035807f022604f205dc01d000e3e3c01f946b20dd026604380291b9e001c7c7803f20de007404c8f41279a0394a49848720be57543b287cd026e06a204cc02902dd021e01f906f0052373c0038f8f20e614e483a95ad08423d04720808321e23aea014c0071f1e00a40a09073010e108473e4087800e3e3c0a0836c8053021c8398e7d000e3e3c09f8e41007e41bcad68f41005204c475d801d28a21da43b080bb04620cfc4624029800e3e3c0438ebb007e41bcad68f41027e41cc00e82210052416420d905f11da1c1404c40878702001e01f906f003a33a475d803d01be50f43b4876f0ec21dfc06a9073000e41d4619853f1c8241a402980d10782107482f80871b9e021408f851900d6453403f81111e81021e66b9480800f3aec06f943d0ed21d843ba877f01aa41cc3b7803d007e41bc070906901ee001c04280871b9e39040668053030e051466688c5056606f408981b500fe0f1483b40f7807e41bc00e811d016e3904216905f18aa03dca0688db1e8103de16c8323205a413c0da86d120ed03c601f906f090e127c07840d5803a088429c907508423904043957f023a08c419282e3067e413a01fc54520d200fc7c780f71d7500fe0a4854520d200fc75d815301aa03c68a68f4081ab03540784153803a121c7b08f410836123482f414981aa0aca07bc0f7007d035606a8f8f007e3aec2a2906901ef50f43b4876101c31084a058e4081ab050c429401d81ee390406a9069003a41bc29e8cd281ab00742a2906e807f14f483a401d82923d0407b8e41003a41a429f907502b605947c7904f01c2054c3bb80fb01aa373c0428323192200fc3c041538ed603dc720801d20d214fc83a815b034e3e3a06ac0f71c820074834853f20ea05941109073028a231200ec0f71c8200746448113205a177475d80f71c8205640b28f8f20ea10740a48f4120be124442594330eee0a941538757207e03547de414981ee39040b0907502be00742ee853d0a7e043c8378c8920d103de07b8f8f029205547a08153028205be75d94591b9d054e07b8f8f029205747b2414981ee3e3c0a48f4102ae41d429c88231189052607b8f8f016a03e40b788c502863aec151836c81ef021c01f8765016d035610e81528117043caec403f8eda069a00ec03f1f1e007416980d51e8204f404540d5807e06947c7408b807e3e3c8398359044100fe01f80d51b9e03dc83a808b0291069ea1e8eba82933904aea8763185a3aea07bc0f701aa373c01f81bd083a05848348f41030e522207bc0d51b9e00ec01f93131c820524720841b2856110483440d5803a0b4c0ec80d5007e106c1b640d5803a41d410f80d481171074a34406b80a206f4164919a807f06f400e905f007e3e3c07b8dcf0116069c720805100d641dc0ef8fbd059200ec8cd876f2b163aea035c01d05a606f41d285dd02be01aa0d3c03b00a2502c3b2874d13920772045c0f71b9e00ec01f8f8f20be06f4839808b1c8250aca05876528ce078c83b408b81ee373c01f8f8f010a007482f808b1e82134c1a5907502ca413a045c01d05a6022a07bc35b20e6069c7a080f700390d6e00e821f85a607660a282b2834f007401f8f8f20be06f475d803d287a03ac3b782c70fa631547f9906903b2074c014821f1192416201fc03f034a417c0a081a685930e8c0eec39f20de06a623d9058834f373c0d4907502ba069a0d4cf410922069c0ac8e412baa1d943bc884b1d75069e00e82d30bb9069600e82d30eb503de16985390e2a41d2045c15f0bb900fe00e82d301aa1dc483a401da05a007407b81e5011607747de807500fa01e46048ff306da06f401f804f0e9245ec0a28ebb2ae240fa07bd02d03ba079400e8029043e4164045907700ea01f403c8c091fe603dc22a83e3034a417c1ad836f2b490696816801d00fa03dca409073083639f207bc62b2511)))) (q (q (ReplayFast.packedGroup 6 0x140c56640ef86164aec92888612caa0c9442693cf15e6319c5d640bf801e0c2c0068535017e2d2492b84f12f4e2cd427d8117279e4914b5c40bfadde00340078d5f064a07ac18585350dd213fc4268ad7017e1c5c0778511166a180c15093cf167e21742318e431a8a02e45aa40efa6ba2cfc28c831921a102fe27f9229167e0a8428c930c801f00345448323061614d431a86e9308e2adc0078aa7017e0a846298aae817f0034c238ab70dd218d4b77830b15120c8c0078aa70a02180c46e853505421bec557885b08c62f045b98d17017203e456286af18ce4f1c53b400f87a2144427f800f011b183c1bf9161188a1042007c289157e1a7c2ff82b92eed003629a86352fde0c841af810502a6003c374852d001a03bc18580192a0e60dc42a9143011a0ae4174408d85063292006c5350c6a5fbc1908d7f0d660d7c082815301de003c18585fb2dde1ba406c8c0710ba21543f288152432450c17792432706173c2ea80192a0e00342b980bf011a11141f697ab07e219041d5826704d6559c2c987592d5e07743ed94b918d2129c111853d1fb9023655097d7153d0036077830b01b2301c430874510ba1f9442a921922860bbc00c95072486173c9c1885b0f4a20542fd836d011a1b642c981b50c8209ac2238445044229c43da82d5001a32b2046c01905a6114c0ca835704d602342d0814518a63b1443283f7030a05cca0d8d6e82e719042938173199a3bb429e8ef085df0bbc53f8a832c1e4c441b4958315010db637a8c690db10d7e29a833da8e20cf47c040ef84d203ba110ca8515460ae4921417f9afe092205fd3b9035a0e642c980bf25b9003e0bf82670a6a088419e80c916be003c8f89720844305fc134810502a614d431a86b31afe088499f8a8706be038453f435f8616140c603885d10b620543d2832f0b261b649cc948b05a625ac536422184d218d4bf7832106160a24070984700320364603885b10aa1e9468b92192286490c2e785d504422a84538933f10661a8416a82ad154a453435782ce84430c2c603885d102a1f942fd844507da069e32083691a0503be18585fb0dca187c0f5832501dd05fe0a98105061617ec37285350c6a5fbc190817f0c3e07ac077c1a70dee19d433c80ef12e202d43de88150bae5bd41e391dc834f07ac30f86e510ba21543cd88152286543cb7a8683016a10fcb54417f820a054c0bf85350c6a5fbc19086b32dda473c2fd81a701c235fc36c8593036a13ec27880d8836b0c2c60388c110aa173c30d914324862a1a0d3c30b05a61b341ab87c722aa1cfc9de8813022e13ecae2924901b105fe29a86352fde0c8435996ed061617ec679968f0b4e077492482d303ae0d5cacc87c702fe1cfc34c80d91025054e11080e10a5a04140d380010a6a473c6af83210e2e08840a9835f06da09a40f5861f067a18d499f81b486db09a40ed96db10c506d65f28bb5036a2f421afc105034e054c13481eb0c3e08845a0852d169614640dd80e1166d054e6af833d034e2ac41108321020a18d42968a8b267e006453c82d506122ae422c85190d620a2446f8ac701c22aa40a980d90bfa0f24988913713321ffc3fe92192ace1f9440a8d1710121d641f6832f059a151c1d48028844304140d385350d665bb431a97ef06421b94374852d00324a341108a8b15722ac45608a7908b21ac42a4897f0d461eec420885915520ae60f381e28443006408281a70d66000411088cf197e2b62110c269020a07ac29685350c6a5fbc19086b32dda0b6c3ae8b0f161215242fc894705722c5457a879d12be1ef495d8307044207560ea827c834f14d431a86bb0dd20b6c0d383d106be185c2fa81f9098a2f8a1afc635034e0f4437482c886b731043364359a07614f481b42c98c2e07d42fa42a781661fe20d6d72b23ee0e641c781ad1852040496641a78a6a069c6bf8463117a0a9612a8480834f57a419096eb0a6a18d435d81052dde1ba41648289054a0b6c1538cbb117a2f041c1839301f21c1c27990071886069cade861b0d5e0764a458a790b264f1c927857685b7014c02c8504834f2b1c0d38b1485935bac31a82c9267e2d5a164c1052dd62a2c29a86352f322d2c35d86e90a9624cc1538b370bfa0ae2153c3d112be0a9c80342b9888a0f2441642a78b6e07e40fa84c917c50a961cc9344844302cc1c7921d044a07d4a8297fb0c920882125c2910632598c0c882b904961b349dc42a38d620872110c1f90b05076e3578269257215e48de85c719dd041629a86b31abe0cf4b7786350dd2041429692e31702076c00c8ae8843f590440c895283bb1acc9dc80010db1076e59582d505362a6c134861f0642077410f83d116d611142fe97ab106e20fc3f187452fa20d5c04f8d0d060e0fa4b56819528ca46bc0ed95591c8d087e14085f5200e185c5c48b6b0a921a8c9ca8841026a2ddc1c7839929464c3a0eecb2b05022a6c13481e703ea350c09a972b267e2ddc5c486b108b215242fc86a30f3a1d4a082c5351abe0cf419096ef0c6a1ba436f801903ba04145378a7d118e2a44350828128c61ac442d821d15260f6c4a8847108e6115c2798d3d200e2a5210ec4ff0ba1041600085fb0c6a1ba4082894b15be08743ff885d308e2b8427f931126b62b740708ae2843b09a431a86e90f362054b7a843f0afa318c0f1c3d10c2e) (q (ReplayFast.packedGroup 6 0x145c2a7898b137e17f427e89292b8644dc3948459134d06d602c8053063e19a418f82210092029c15c833d036a099c30e805900a623ec4eb81bf0a2e0c843cb886b102a5eac8a78982836b0c7c11182210092029c15c86ef002e275c0df85170642154c183830b036a2414b6a837f02690cf618f805700a601644ec431f8446088402480a705721874035806300ce09f4468851b06de232c22284fd0792072404e88e3063e0cf21b7d21f118e08dc95088e28447029c11142ff8d6a163a15cc2ff13c2016402982b885ff275c17f853111550bfe4eb89e700ae266c455852b136208dca7689570d42049445789072cbe0bfa0dfc05900a610bcb1440a78092088405381bf1155029e8e7852f00021ae402c805700a612e406384fb0a6a229c44a86350a5210dc30d806b113a029c1e38873112220cc4ec87ff04ce2d3a199c05900ae01548859127091a15d215cc8fb229d06fe29a89d6837b231c03589568093088415c81bd00920dbc6a4806500c60164029806700d25eb421781bf24be12dcae141bf80a60164bd6842f07b60ccc0df8963118e18944458729130e250a0dfc327037d0dbe02482b906de01640298d0b2f5a262c217832d11950dbe15c8d4880930ae46a481bd0572088402481bf80a60164bd6842f11ce0f6c4df8d0b1316180c2f983c713ae145c31586df138a33840ee836f139e188c34f8901134e1ab498d845925320c1c3ff87fd0bae21140f5827f05fa258a024c2b904423b7c1c4829b05720884871805921ba0e84029808700ae402402a8f5d037a18ec03280630092019c034803d125e524487687690ede1d843f68c232336502c22490ef038206fc7cd8503131a001c8758d290c9a1394670927887130ae411090e300b243741d08053010e015c80481bd0c7601241c494cb1dbe00f41cf84490fd61fa40e081bf0eae001c7e88f870426379a1cfc05921ba01547ae83a100a6021c49790ed073e1d94a058f9b0a06263487584e5135a403447b439f80aa57bc7ae438980b243741d08057201201547ae923d1fa206fc30a8ede837b0ae4110975500a60164bd6842f0712014c02c97ad085e238c4998057201201640d181bc8713238c194893286df15242a589c285730ae402c80530a2e10d21b6c9d511c6068c499435f826a24540d188c68573088415c835f00a60164bd683db0912342c2d8836d131626fc4e789010d3e4bbc4d3436d80a6016411084890b620ae41af97ad07b6275c31d852f15ca07e60fc8895113a19fc452435faeaa27bc57288b285cf5614a1b85b48573342c02c89c50e120c84110806500c6014c033806909125eb42d883c70be60f6cbaa890105ce0d7c43391eb0e7e0ae400b91cd26b649e21afd23f0e1e1aa44ca42e7930625dc4b78973063a1a9c310923f0d3e17fc22c8867268626848a291eb060e09fc17394f927a624fa15cc2b91305088602c89d70a2e0884377836d0e6a27141b783210712088c685890502ba0d7c02c80532f5a1ca41e385f3073e26b44b7837f201a4c9447b439f873e4f0c26d439f8cfa116438791cd06390d7e02c89c50a2e014c4ee89bf131624044d383812f5a0a842f9830f06bd0e2637783890a5624221b7c22106da0dbc4eb43899a16005a1c0c37f137e258c4c58585134d0dfe3538621247e330c4a291cd127d0dbe48480590dde1cd44e285172eda045c093812506de277415b813486df045c28b836f137e258c27f830b22e65adc49d436f856e48fc665894486db0164029849d13ae1c6438e82210e620db445586ef00b2014c00c80a7086e005c217887b112221cc35084451399029e02c8053014d0db639882210dde003a10ed4630d420a0410e435fa64a2442199c9bf128a0ccc4684221a2ea088219ec5fd00b2014c3f2881507e25eac04f82671af10bbe28a93688443088439a800f11650ae6480899f262226e4111c46512a22422110c9d70a2e016402987330e6227144f789d5247e219c8f58901133e342c4c1931113720f6cbd641f99156342c44841dd80b2015c4ee863127390766288898a837b27144ea41b58d6a33ea0b9d1f70a6d01ae31d806300ce08c4134806a82df04c4bd341558d5e17220a9c63b020b2c9c00740e58a6a1c044a7800e817311843a7408daf8a1be2007c535067a003c006852d17d22d6cb778b93159614d431a86e9011a039405c40ef873222f2072c3e303d6278418c8c6717e6314c3008bd526221ffc4018d4524a22fe4412838f022e051c18c80af0c920aec621856e81731ba431a96ef001a003c5ad852d17d202341f18b9305122b2c0aa816f12e20b543df83b710022fe49888bd508c61e62046cbb913c214440f182a706ee13cc0908070801f14b400796ef001a2a645bf808d16d22ca419480b916ea255c0de82a125de2b9c34f8c67170d02e629a96ef001a2a6459486e908c62dcc5e088bd04fe02e407c8383026a02fe31181d8811b0f4431a86e9011a183c0a9408d8c6a1ba40f1800d09fe5bbc0078b8726b6216c31a8b290dbe1ba4359851107a2255c16480e5054e07e45ba8377181e11641ad8c60801f003429a86350dd20c2c007832505b602fcb2a92bb0f7e494440088610a5a03bc1e8808d109a204c2fb85c5020a20cc0a980e51791054e1bf9161188a1e1a082cbdd22c62c1a046c4fb09fe02345ee40ef81de) (ReplayFast.packedGroup 6 0x509431088d68047003c011835f026a47f4c2196b11291018602c805727390156061805900ae256c471893305121aac901942510d621a43cd8d17004e4e741b640278c4a08ec1a789ea804b005cb2d402392b6018427f94ad1289005e00b8055004e13ec05381b502e5005e0ee8055004e13ec05381b5002e003c384806300b20094011805300ce1cd41e881bd04fa07cc31c916903b2057434041bd863202cc90f93b30379077602a802709f6029c0da8617002d06d60ee8048814f009c02a80a711de04c447b84ff09fa242c89e88f2814f07e40138055014e05ce6858017802e04c44ad8503127d029e00787090e6a0124031806908aa009c03380a702e618e413e921f0446001a0b9c3d100b2014c348843d12b6255c07e81350a2e1a8430e85fb3059029e1e8800f009210fc02c80570c621a442c6895b12ae03f42c98c8a804f015408b800f0092018c02c805700a601a4193817303f20ae49eb925110de47e40da802708aa0f443188591087a1a94bac40278e1201640138221014e1b1c2508755121e264a15cc90b09fe21ec09388f6844307cc139862d25d506d64ea84ff036907e69b5805483bb5e1c8df975b0cb21cba0dac9ad024e229a0b9c17300aa003c08b82b70eaa145c27d959500ca018c03380692632005c8b1892282e70c6402a84fb2b2a045c007870902e600644f09319002e5c1c363417380aa0c6427d959500920194031806702a202cc00b841f082e1bac27694ad0ade31147c686d1291501560b98125024e015428b8117001e45d40da8945056e26e20dac517036a256c3fd9811122906d619384430fc214c44cf417380aa145c08b800f0e120194031805700ce01a40da839d113a05cc453923f10ce1fec8f588b309be0c5c1e4964b112106d628b8117001e1394098888b064e0adc45981b524a221bc3cb88f0836b4f5c286887a80ab003c0da80550656220a02ac1b5001e1c240ee889d026207e41a1805483f3012428584e9157a1cba02ac05900aa43a47ad90db0922459c44a41dd836a045c00787e1120222520dac117001e016402a9687024e049419081b500c2251425987e1128506d6b438127022e0774289800f036a26e4158891e83bb5a1c19081dd24a221bc007804903f247e44d682210f2e44a415c89b08443015c28e91f7131d07e628d925110de1efc400982e83bb5a1c190800f0092018c02b805300aa019c03481dd036a1b9c0fc93090442405c7bb8e69127241c4332803f807e1152110c51b001d07e600786ab05120bc42ea851b26bd06d619087e1120206d20eec00f00ae4f5c47b9595063226e4185875505620bb480189ab05ce066c7e441b58886267a007c1f90092077400781b50e5e262c55e84fd07b626fa0dac00f03ba07e40da9257137d06d627f917513dd003e0ee81f9001e012421f805900a6587c11089bf05b61cbc4c586650e6627bc0da86030a3211641509137060e027cba342db83f208844df804903ba10fc02c805300aa112c1e889e722d2239c2888901134e146422c8f77220a123433d4221a63207760fc800f00920774110864f0e6627bc28b806500c6019c0348d0b082e262c28195c30a5614c464b8380844301240fc81dd00c601a422a822105de27ba110c1f913ce15cc024843f0bf6088492489cf0d3e60042ca8839106e1f5439f855f26b60da427d82a68443019c03482208573016402b865f0b5507e60fc800f0e620124031805300ce01a422a82db07c618d438e853503b221cc13e80b31156222c13483251b8250ac71841f9801e1cc4031804900d211540dfc63516b101ae033806505c2018c13e8057037e01ac4e8892b120e237418782d503460c547fa406b80ce0194170806b062a22fc461830f03f106fe02b89e11266242c16a88e306da09a47f440fd81fa06fc184895a8447255c13488c683f3015c02a8f59200a0b1c84141d980ae014c0f98264837f0c3c07e40a780b2015c15c400f814e003c0df9755239e145c91487010c7622cc02c8053093a07e2007c1bf001e076423d897483b306fc35992e6837f088c007c6b90092018c0338069001e48a40ec8455254227544f0899f000203840df89ca83b3003c3809755116506fe2de85950665003e480800f239e14d444a400f8092016402981d9093a01547bc8059220e124421f848d0a8e202c39f935b225201940df8d7f0dde1ae4031805700ce01a4007844b0a6a0c7c4d692790b62274a18fc3971121003e00788aa83b31bbc27f81d91afe473c29480171a1626c20ecc05503b215047ba41d989fe1bbc0ec8491091a449435c805900ae019c0348529002e26b46859127044303842de41d980b2150488141bf80b201545c640a7836a012405389bf22d627bc0df81d909fe016488380551ef210fc28c848d072e03844c541d989fe016488380551ef210fc4e7935b10be1d0c48089a70a3235320dfd16b014e14444c581bf03b22444663822283b301240318069044245ac4f786a103b2029c4df831f009210fc288974d13160da464c9300863f16c40ec42b98b4a16aa111c04900c601a4110c51108a90766053916b03b206fe4f789bf09fe273c9ad885524324c440dac901134d029e98c806500ce018c034852b2b850126053822100920ae403581b511ce07cc029808700ca018c02c806700d223ec4eb866913be))) (q (ReplayFast.packedGroup 6 0xf4c072832f0a5e28ba197c6ef01ca0c6c35983d30c6e5fbc5178a3700aa04d4626861b088a221444485030c064f3c414883b10ba09ac40a832f07ab0ec43fa43d386361cc4072984714621bbc62682a0863718dc35993152c1a48a429483d3143628bc5188a33262213f435886e308b21ff4400897f10be28249ad831b14710bc62288274812f087422880c1012e463c651427d85e201ec13e43d38c6e4c5429492290d6658340de83d306d228bc5188a37262213f422283c90bfa451a1e9c1bd053a04d4a858593145e28c42ac8a36878b4e044f2847e87430c3c15cc4ff0de100364fa82b915220f1415c8a9107422a64bfa8a9b07a6215489f800d153a146c1ea43d387422a641eb8a9529762a3c1e9930087af0ae454889f52ff24d6cbae8a9287ab48fc4e343a193ea0ae454883a1078b5e6454943a1803229bc1e2800d153a146c1d086a112aa1aac53e43a185722a444fa84fb2e722a4c27f83c48573003454e851d22ea2a6c35482b9153220c4433873f07410ae60068a9d22ea2a6c4fa83d329da2a4c093852b1a0e0ae21e9c6a10d3e29bc6638a948743518c1d043c5a2ea2a6a006c3c515320f4c396800d13e90f4e35997fd13e90f169188535077f0cfc6a443a1803229ba0d4c59303510e7e21f882686df116428f89a083db20ac1b740878a360db2017c6312ff500ae017802b0152021a0f4c0ed028d06ee2fe84452dea20dc8f582690c3e0f240dd928f09be07a40f6845f08c25f821cec5fd0c3a4cd428d84450272337447a88010fce0ec426084df2fa203a43f94247848e089a1cbc4150be90e2629b84ab2f59015e2d0805307120d5402b43898a8a14f41a79064807300e42a28c1281ff04940fb80fe87030b84033437fb0ae2fac28c8bd681fb14942358aed182a0a441c980fc86e735243058b9b067d03162fd80c506e620dc2a196f486e70c2c4b2436f8c4a60221b6c2830612124a1adc269000d003e007835a849f003c1274199801e06621afc00f10190cf600784f28667003c6464325801e306218fc00f18d50c5e007855684ef003c13b4021801e0082182c00f0bc50bc60078d0e85df003c1b942ed801e363a173c00f09950b8600784c885b7003c18242b9801e168a13ec00f0ab509d600786488007003c00140ad801e02b2132c00f04e9096600789a88493003c1e9423b801e19c207fc00f01fd08d6007891a8447003c4f141cd801e0732055c00f0155011e00780468443003c25d421d801e0f520fcc00f107907760078c7683b3003c63a41bd801e15aa0dac00f17f9062600783d682eb003c6274173801e319a09dc00f1885042e0078c4081fb003c61b40a7801e30d2043c00f185501fe0078c2680d7003c6124069801e48d2033c00f17c501960078c1680c7003c6084061801e303a01bc00f006d0166007807e80af092483040538a66179c84b403faa8a137c1e4831c804b1ac410e4023802e412c51440178dde18d4359805300465fbc98a8025002e015401f8a1e80ab003c8fb93b9073209640d886cb096211bc7d0403f804617ec31a86ef00a60094bf783391436204c42a9219064200fc2ea8833308e288201fc5fb136a00fa029ca290a5e14a450f8a2100a62874150830f007d014e5148023004a012637489fe804713fc0118529144100964f986350092009450e4049888a2734350803f8032281a012c87d110203145ac8a1a8047140c27f8a1d24ae288200bc6350dd25fbc19c8a1b061628942fd89ff143a11142818c0710ba1f9440a832f0b2610ec58b950b078e530a007d17500c2009400789330656008c485801713aa18848fc88691a2e614c1b6803f12b6012418396d71165012602b80532282099c459833704b500fe01280231216003c02b810b29a645040f382672f1622ca012c023001e005c030802505c6015407e86a107c20a0c01f8924804b0124030802300ce0194170800f002e10fc02c8063120623bc47580250c421bb4034832b23fa4b0c47f886d0b621d0c8af81f725ae5b3c35e84bd082e234c98c88f680c7016403086a100c624544928069001e012402b844b115e2464461832d248101a60308023001e1c2402b8735115e01aa030c63100c1018e18786a1001e1aac19595890c0e01a403192c33022186428b851b00c226b44e8813518fa04ea031c2d505020c3c350886910ce1e9468b873f28360ab49e392ad1fee018a034c32b0c0e0b5414086ab061e1a8431091f9103e358c43487a51a2e506c15692ad00c7071c0ba818880b3003c02c80630d420c3c441832b2b12181c4558267138a229c8068891243e222a031c02310f50156012897d120500fe3539638804b13fc28188f7226a23ca011c025014e008c007805700a60c84061863904c9008e05380230092015418c803f24390156315872e807f1794031806700d2194c01f4023814e003c384804900464bac5fd8053010e08c4024806300d209cc4948455016630844ff4023814e009400b800f00aa256c030802280ab05cc355828900aa238c11b883511a244d4465405583d65094185805482e724cc46182370f72247c2fd86031256253448c40a7804a003c384804900ae014c0f385e9063207cc061834100aa029c48a88c3061642c47ff8e4d17f608d481740a7801e1aac01281e70bd207cc02a80c300c2008c185828929a6) (q (ReplayFast.packedGroup 6 0xb7c9bb423984720b749bb423988a2113c02c422f9dbe0aa47e8421b8a6222f2104c6b30e625c420c5c2452b5506261008d8c82ef096ca0b825c80af015c0a6c13103110266092814c80af015c04c800503ee5d1c8ba873503ee0894092965d099e523c1818cc51b1a077c85d4099813207dc8ba9747000a1cd45f7409983ee45d4ba380050e6a0262069c6c9003619b202bc1f729b2089410495b306060bf402b80052e8e034c8ba83e50e6a1c34ad981251782086c001919902ee542400d818a843704c43768bc10132000c00d848118b60954b4684ef16261f2a104c1f72e8e00148ba87350565078635a917883171ad43a0405783ee536402b80052e8e034c8ba83e907ca1fc439a8ddc80af00140fb974701a645d41f483e529b2089437681df078616f435a873529460e6400186d72b66006c62d40058d6607dc11283e507d2034cba381e104120c0c02b922129721c8c366968d06761bb410d8191197631a4039845306ca001202bc3e50e4607dc11294d922ea034cba381e104120c0c19d922129720614376822f2d1a1b2c0ef8af904725a342c986ed09f6139c9bb8cbb049a062c02b424d849a28545258a5514ce290c18782a0849b11e468687df04d2327cb4e42398d9636ec242422f87ca07dc11294d907d2034cba381e1041208bc0ef85bd0dea0ee4219422f82a21bb433684750db1086e376812d07d5082617c814683c35c9c9b241dbb0ea61ec5de41d184b25de20d0c6a908b24d2c42a86fb0b7e171499a416380de30ec05c416189fa0c6a04ac62b0129055e34f891281ff0c5407f414b8dca321a083c62d020d048e19481da81f70b8c69a40d78d56035a015c3190055023e57e808e8047039401140f58dde04f2017c035005d03ce0e98c3081d71bb419740dd898a537206bc3311925032e61d8c1a814f125c24c4093841e15ba03ac04f034101b63768c1e80bf0ecc02f405d9746392a028c4cd099e016201ec121024600da019c6890d2612d2014c03325f600f40148033219e3d6402e90bd091a395476d80510709017601980291eb23b6c20d848b2299014601990cf1db600a47ac84bf229900f601990cf00a200cc21092fa806700f486b80330a7e431a01ec033218e017401e80291eb23b6c06e80f3229a1da424385430ec243540368e55028257546f1406d89ca024c0ad80cb0a6e588403a86b3019e0acc36884750e824b5202ec03d00523d6476d8f99287a03ac3b4876128163954036816500ba42c4089892680db55b40a3405d82ca42c44628329124e0c8c991965d001900f61188edb00523d6401e805d00da03ac16c90830da2436416b81c5178e40fa036c033218e00a47ac8edb01ba39540368f990a86435407981410ed243ec6f1406d9b0250f201ec033218e0bdc01990c700523d6476d80dd009a1d3c1d3803c80673b6c0198f9900da051c2008209187e3952036c14b006701b40148f591db6029c01080070da2436401982d6814f3b6c0148f5901d60f0468d9083056603d416380d721b24014053805a81eb104415940a7a1063b6c0148f59009a074407d8033874a00ca036c0a70282378c86b80291eb23b6c06e806d217a03cc20e8769213e3952036c02900da3d62053c0a721ad01b6248806c814f14e486a406d9db600a48a68f588067106c85e40298052435c29c90d50a7a433c29f90c7078201b40888edb08f6276c68d824d0212311c7cc80330d3a1b24a1e95b521b2420c3b78387217901b626290cf0052014629e90d6808309ac117403d88f642da014c03d00a2433c97d821b01ea612c6c98f992162108408793131caa0d3481f81e10776035c053806d216e43641da804102ae55fc3b280292f2e40140e58c311f99055e11882392c66401207ac0f51f32420c02892fb219e150486a821b1db6051c210840126260d5481f8c0521b2074466640f5807a055c907405180a2058446d4051ab5a3e64088803d1caa3b6c06f80511b2642c41a6903f28161d943b680f505364c8a028c9272162058c46d403d890e127c25590bd0846107c6f190cf0746014497d854121aa0acc210803d1caa0f8c1fd8f87216e1d643e895c0807b420c76d803d219e301486c81d10fe9107e76d849f219e12ac85e83a3090e150486a8141083d108e68d85310959107e7cc80df2871086e1d1853d217a106c86b42098412108486b821b000e108486b84232ef214f48678f691895086e40e853d219d082668d820904361cda07dc03d0e921dac39e877502223d6406e94911eb2420c16a80fa81cf039ca9d441185b627fc60243fd80c62c5a1fbc63b05090fae030866c877707841dd80d700d90f9e42e886b0bb620c209bc27303e65d2a08ec13702390f5e19182d52db90f4e39c956e873b0c54b2c432f88d20a5c336431b87920e7207ecbbf27722f6a06ac203025a0c0202ac0d500aa2b9206acb9301fa005c06a8b6a81fb01545c986b3067e3fe205cc5b10ab90156398872d1725005e18d872d002e039451c401786361cc428183d30c061b7c377831b0c6e1acc19785172fde5bb45178a371112005c02a8445026a186c07e8a3100321bcc50493cf10761a8416a8281041a216c13587952726166405c40fd826a145c35996ed145e1c242688521100a0f5c35996ed01f90f5e30d888511121bbc3798a0910760834135871e865f) (ReplayFast.packedGroup 6 0x2ac58582ef051e5b82136c3fb015702ac1368beb059e2aec177d7e714b10b3e2538cdf169909b613684a7053602ac1278bab0c060c3c35086f710b621843d28745169a0b3616a941b06ae0614133839c84db02ac190925f14b102ae5a682cf17ce129c5c182830156171c350830f04da0f9499e8beb28c621843a2885b1a2e1e940f881eb0b9e26f416a941b05ba0d5c0c280df04d659245f082ef0f0a0b3416586b128590bbe10687b5074e1d3a167c4a717060a0c05585c70d420c3c13683e5267a2faca31885b1a2e1e9442e924d03e207ac2e78583169a0b54a0d93df0d5e0b3c166942d091e1e142bb426d87ca09b416a8b4c84db129c18786a10156171c37b885b0f4a2e0c48e87c705064cf431d81eb06ae259c13682ac81572e0c253830f0d420f9442c925110c21bdc7fb86f90c062f8427d80ab17550b7614096cc84c3129c5c1830b2e1a33d20d9c09f2d8d05760ec813c82b70e649d540a989560a2425f4091812202a40ae85aa82771a6c6b58060815302440ae916d012214c4398815b02ba0b7436186cf0d9a02a4076813b04c2006c62c8291036656c4954426185e218ac47d82ef15fa098209dc6c301da0bc4315873105be1b3c3668c01083e04ec1778261806a006c007413b84ca0ecc1af40a981220bc4315873102b6057416e82df0d9e17c415e8c8104c210641c781431021024622386c30d9e024429b813b265602a209dc0911126111c29b82f10d861b3c6598305026604ec21691d3095a0af668f85451a4104ee1788537015212b42f78388815314441af91d302e6095204dc07f2325024638e86e9088e1b0c9ab80a90136024409d8c5881231a6c18c82bf028e0644048806081530c64054871d26ae1c6439886e905ba111c36186cd05a60af434d81e9057e051c00c819118762df451387030e8e05c42e48d7c857b1c749ab86cd27321c6437484470d861b3c62c872b052608940a38b7d146a185c2408255057a23ea054c7190dd21b0c62285db015e02a413a8375001d176e34d8db885e3113c1784551805a00c42a845d78c461abcb3b44eb89d607e2081d175020501568ba8054823b45d408e413da2ea04f22e8d1750f5503ee8ba80fa8b9345d462645bda2ea5a2a2dad175199d16ce8ba86f281b345d406c41dba2ea076a1b3d17506cd05ee8ba817a8b5745d47c045a3a2ea5b8a2ccd1752f7516468ba969c8b1f45d4b4f458da2ea5a022c2d17525c9160e8ba92c88aff45d4946457ba2ea49a22bcd175252115d68ba88b08ae745d4456456fa2ea27b22b5d175136d15768ba89b28ab745d45fb4559a2ea27a22abd1751261154e8ba892c8a9f45d45ab4543a2ea2caa299d175169514b68ba8b408a5345d455c4527a2ea2b1a292d17514f114868ba8a4c8a2b45d45584513a2ea280a286d1751451142e8ba8b768a0b45d457444f3a2ea295a278d175170113be8ba8bc489db45d45f244e9a2ea2c62273d17514d513968ba8a8a89bf45d451c44dba2ea2992269d17514cd132e8ba8bd8899345d45cb44c1a2ea2f5225fd17516b512ee8ba8bf2896f45d456544b5a2ea2ef2258d17517fd12ae8ba8b92894f45d45f644a5a2ea2fa2250d17515b1127e8ba8b1c893b45d450b4499a2ea2bfa24bd175161112468ba8b14891b45d45dc448ba2ea2aa2244d175148911ee8ba8ba888f345d459b4473a2ea2bd2238d17516d511be8ba8bb488db45d45ef446ba2ea297a234d175158111868ba8bae88ab45d45874453a2ea2f2a224d1751711111e36794ac88871a64075843d852a066221dc297006d10d61ff8c68886745d40068a0513e627c41f08a02885f3b4c2a28ed0884714f48564407a2ea101a20fc6510cb62bf220cc15b1a8d06ae31682650355104618482d52aa2490a200cafb16d90fee5f5801916150d2e1a6968285af0b5c1a8834b06aa40ba115ccaf0455078e31a81e2830f10fc2fc8186866714c41994347868e25e41a143eb98b20aea1f4d0e70a7a43b2088c111188d098619086ed0bca17c4640826504c10f9637e9132878b0a240d1862323810ee6169863e874b049caf14013802616221d1c759023257b21d0c2832e1d0e66c128346871738bc1a48e30870f0c640144385904a1f04a7c436580a211fa1afc481065f006c242431b8d6e0d7a181c319029d0bde00b800c85cf02cc41042e582e6297216cc361006d0b5eb4a8349069a4072163d37f078901ee31d946480ef16b403d80770c6634e4173838b036200da047c639011d0aa6b2e824e84b7288c12d80e516a5096e12d917516a1096e12d8b2505522d14162c13102910aa61628b33131a0c841548a22858b13fc28d825b164a288c15483211a6604e443388010e7e0e84288822315a90aa612d925f1649096e5118bb3046e2d12128c52f2461093632586550be9034e11c80d32cf608e4069828f058a0c0c8c981251721034e14780d30c520aec11c827b04ea182ca9440d3851e0afc06982458426051a069c28f057e034c102919281a70a3c15f82bb04721bb417d84050e1a0914069824d094a18ac4278437091209441ec95ab0d190946376828f094a474a126c239018e034e14780d2848b0a3c12280d3857e034c109815081a70a3c15d86ed01a5091617d828f0472031c172825081a31bb420c80d1161a0252101c6ed036a080c01b42398472))))) (q (q (q (ReplayFast.packedGroup 6 0x3d6b1e8141062d034e18380550022005406980f5062e0c1cb1e814126b903d665581f70dda2cbcb70812d052a4fe45b090fd006e0d8c12640d383ee182c3768c5f039a32ea00ac30700aa004406981f700ae014400a831681a709e4bb382b2802b04b40fb8cab0dda034c13c82732dc20a5496b8037002a0d8495440d383ee5d1c0a0806ba6ba000a02bc27b171d0046035805500ae1bb491887311a920cec17d86290c1610c464b830701a6093c09481bd04a20044086847722e2617420b8c5d0b7601442428141080a151439d406b80aa015c183831680af01543598057046a1d0202bc2c7029e0c3c50782c100aa093c65581f7058e0c3c183805700d6080418093c5022e04b401b8375235e282c50a8d7f088a4aa40c1837b032a28449be922080d7093c35986ed06720654a3291af00d60be4336869708ea098c38e835100a501ae1838147067202bc10981d5074e284c5038a1513e2087c5084057860e0b3c19c8307059e32ac177948f22be01ac07a80572ada314413b40f5849e1acc38480f50e3a1c846bf86d30dae12bc954818b03ca0e9c6dd42ef860e0b3c0a080570e3a0b4e1a98006859f07dc1808141070e0b5a163d6ef00a90b0602a96ef05820c3c50a82c100aa093c16784ff061e0c2c6bf887510f2282c169833913e206ec28b8519058e2f0417742d3a4464f12167c2c1029e0c3c50742c18446015215fc52f08710a1e1958a06845b2c041678b110b862b6a0a7c055060e0a1a07acb1b2dde285202ac30b060e03d400c8173045a015437584650a12120c6ae94b707ea564c28b8a370c162384006980d10d6205c519850908ca120c1b48d5d295a17fc34f85650abe06142c982c102261b3c12c8d3a80ab0c2c07a817300aa2dec00c8b7f045a053c15f8517170a03dc231826101ba140c09a83e523f90afe02a830b01ea05cc5bd869f00322dfc15f930126b6098427d9704857f0c2c02a88570459015611680f500320c2c15f851104c201544c6832b1651015611682bf00aa146c243822d0616144413091cd302248fc698813480ab0c2c15f8511045a03d40b9951500a90afe11680f502e6006418582bf26ba5454b82805584c24734c088b2500aa2c8215fcb870a365fe442a913f0f6d08b6185814f01ea05cc5c58019172a0c1c07b822d04c20774640422d829e0c2c07a8307045a02ac5d98a3a845b00645ca8173171603dc13081dd001a140c34f92f110aa486442e87e50bfe4c445bc839f013e08b4136c43f04da583a116c17317161a7c00c8b9501ee0984978885d102e182c43f826704da1a7c2ff8cd50abe06142c982c1057e08b49dc82d304fe079c09a85d716590e7e1e483f304db0da4ac141dd8a061a7c978885d0fca17fc30581f32c7a09cc4ef809f044e02acbe88185087e077469441c98bfe09a4a0f8ce30269053e072814f061607241308017077d072618382e6829f0394624801901eb0c3c18580f5029e2b9c2fd839f04c20f2428081c9001a187c134857d0c8a273441c88370cee19cc136869f237a47ac3f1861109c25b1cb078369179e359c2c981353036559c3af88c883930c2c18780f5073e09840a78ae7002e047428d81c8873f0e7c238989a873f0e7c0a7870906160c3c07a889309fe27fc2888d70873f0c2c006814f15ce17ec18780f509fe146c1f3881507a20e7cb7a414f86160c3c07a830708e2047427f851b095a2b740599707001a60343fd81170a22053a256c471023a0c2c18780f5131a0cac567447186160c3c0728a08885b0cfcaf444098032093a202cdf5060e051c20484051a1a399a20fc631267d10660cb805087f7147c0d043d384e618b45b886bf2c490ece4509300861b2474433830d281e49148ac43a783ee18442db91b92cad0e6628d851d09dd07be42c81ef07a50e3e8f5873f05710e2600c85b2870f0c549ab8d4b03110c1600c849c85df5bbc50642878a12076207ac0f515c109b6350869f15c507762c985ca8303049ca5697a72bc61b04275405584da1c24354851d0e1e04cc354870f04c2015434f81810e120f94354923f026a1c2c312800d1f5a06c4284852b03b9015631d805509921aa428e863b00aa13242bd870e84db098443391eb04da0a1c98884f0850f09b45d984de84db219c39f89bb04c32c7c238826116da1aac1368b650d3e0bbc1828b63070e04d42918286870f11c41308b6d0d5609b45b2869f05de0c145b1861d0b2a0e24143c31d050e13ec1c34389890e459c27d935b0b2e21743e796a085df2da41368b6504c22db423882ef10ce1cfc9ad84fb2ff22d8c1c3c4f514590bbe305920319526044006813503e6492c4ef951484db09845b6847105de2b743508c95065656245b4806f030a506c3d187a5227e216c13643058a3613fc4aa42ef99f209845b686ab08e204d41779399198e164c5b485fb105e610c1fc800d033e099c31c81f324e50bbe130832b16d909b637b85bf258509860728a2c815702ac585817301562c2c13684a7059e2e0c1858be10d3e17fc7fb885d10aa205c8a1826106d215940c28b4d19ea490c0f383190c1609cc1134261894e0b3c5c1830b05de2f847fb8855228621743f285ff04da02ac585835f0d9613342678b4d04c233d49218bab03b618b413285d52c4a0c64bb4963c85df0b3c5c184a7061602ac1c38b0a859f) (ReplayFast.packedGroup 6 0x7062318173098a4fbc2988c52815304142588893005207a419081cf095607140e184a5008e121c25f80a92f121aac249963b10ce345c8aa83192d6e490c27485cf30a64f1c8a087f703821e7a0f4c1cf0956071402381e90962224c19390ed0a62134a0fec52f01dd07a6af48046839f134c0238531039e5bbc44941cf808e12fc09281c50e4e12c419586ab302221a468b965b09d24f1c07c8bc0838b070c0e285990961011e25f804709a6073cb7784b0839f011c26984c1038612940e784b7066a06e4154848c839f011c0fe84d30982070c252851f0d620cac38788691a2e22bc0cf92ad304a13a2023c4c1038a12c42558331008e12340dc84a503872ecc2694047838a12c4260851d09560cc405484d30d621c3c43391eb22aa011c54b84a5135e20cc08b85d50a2246c41839714808f071425884c109a6185c27d8a970166129422c8d0701c20a9cb5284bb06fa11340e184e9063209d402341c5820a134a0c4c709002200ea0bcd0c50a8a43320b6c6a90a59053664297ac821f11cc27e84968207132c081810f0a29040e1188102821f14b409296d503fa59f4b698337060e09fc24c82d50a5a0cac084880f0a2e03240b64109865621a44378d170e8a27ac1ab819f04ce48aa081d6ef063d024698c8a48810718ac2278c7b018d01b648b8a68809f145c0a68a48809b040c1848260807701d4273401f821e04940364009809a00241a4834d1b7e00ec00f802905ae020c087808b0d9a3fac81e804f038a0424367848707aa0d2a041c00906920d34798800906920d346df834900520d3416b80830d9e40da041c349069a12f42a28359206a0d341a48421071631bc755404d80120d241a6802905ae1b3c1a583590a82024481c400985ae00240bc83531a0a377c014803b009a352c0c486cf21521b0c3668447215e07a40e783b1250e02140418f951c9a394c211404d809e01347ff808b1ea105e6817800700120b5c36790470a8230f40ff85ab00120b5c0038cd9044a5d1c0bc95270d8625d40f4837b067907fe16785b280130024817800705ae1b3c823853d29ca150461e80918122051a004c3530052377c16b8209043e3b3414d800903fd08260e78208843f1b3436790af076242a2104c6cd215d07fe14d8f831d9906fe2f997748247004401440b5845e00a203ac20900ea1644091881509a6144c30f97ab0912087c926879b0dd218d41e881bf03c6137c04081ff033e02d4b4784db040a164c323843f086e0afc1c18d110a410816307856d27322f3c10283ad0b660de400f833c843f082403a8591024620543cd84d30a26187c23585f912a6190c26d85932d5e067c04084df2f5606fc24441238f5a08b428b8235024605bc279412380ea163428685170412134c28985190a42090c07784db0d5e087c09192ad08d6164c9cc849c8487067c8fb8406846b08b43de8075046a13cc28c842d0a4108d626f851700ea144c2868921104908b611684df058a08b426f820909a608d4204817a846b13cc116820909a601d428985730aea08d40dd8488846b08b426f82090812134a116c7bd00ea144c10484d30032566c24e40758412134c02484890bfa01d435983392b2e5cb42908001088a13cc0bd83c926221ffc3f283ed06d212140d4c33925524e9a03ac50d0412134c02484890bfa1ba403a86bb08c614bc06e88bd178232ec262844509b60e0c3838b610c361abc0d440758a1a148426f8049091208241918075308e13ca03ac4d3088a1ac426f82890bfa146422c83c909fa4c4489b87ff0ffa200c90c80190b921f9468b8745101212744cc83ed255a151c16a83a900ea0d5a104c37304a21484918850d041213cc31481bf0c161a2c0fb8315039a122420b931d05fa4c44289871d0ffe61749268593257253cc26d422baf3a21ac696421983de0b7210aca252496289a109c0110a360e3c11b886727910756008838f126d064e1d883a90f690646284842883170c4c014418390c221bc8ac41579006218415c414f80220a82086d3c7229a0b72039c13126c1015608b84fb2675005630881f7052a08040c98d53048e5b82008c05502ae093c0ab8015029e01541878073022e0494008828701ea043428d8899131a2bca086c30f029e055c02a8073024a283a07ac50306cd01ce03980f50023055c008830f143103d60398157029e0c3c507805500e644ec190830700222cbc655948f02ae1bb418783fd01e901ce0ab8011002a224c02a810d060e5b54a478cab03061adc159807318d2341c199961b0701060e0ca92e0821b0c1c02a96d502ae004400a8893029e0c3c92f915f064209fc08683a7048a0b4a086c10d03b608b20abc0552cb60c1c02a8011002a053c0928157149214dc8ad812911260a3c3768bef042a4d5cb70819100c6090a0abc055060e456c0968324802b015400a80110dda0c1c0ab967303fa4d84094860b04e64d440da415780aa005414780112dc1005602a801501ff182c07f410d81ea320c5698a731606140c0ab40f5931a15545788ad10bfe323a069d6cf2dc100563058055195607dc00a86ed060e034c36580f50b96034408381b481eb01540088b2f2dc2015400a80d30d9e0c1c0fb80570022086416b827900a1034e02a860b195607dc00a80110dda0c1c069800301ea2cbcb70812d02820a5495482d90455)) (q (ReplayFast.packedGroup 6 0x3a187c391001d087610e800e861727140074301b0ba003a17ec63b30b10bee61c800e85f3547c00742efac7a003a0dec1bd001d0b962d1800e85b35c8c00741b5836a003a169d795001d0b3e586800e846708cc00742c7ae0e003a162d705001d0b0eb86800e858318ec2c842bf8c76163a15cc8e1001d0aceb2c800e855348c40074287909e003a142c7dd001d09eeb12800e84f357340074277a976003a139c63b235d098e31d93d484af18eca3b4251a496003a126d171001d091e4ba800e848b35240074243a57a003a11acfad001d08be36e800e845b498c00742258b4a003a111c5b1001d087e31d8892841316a400742018e62003a0ffc663001d07ee330800e83cb197c00741e38cb2003a0e7c655001d072e327800e838b192c00741c38c5a003a0d9c62b001d06a6313800e831f182c00741898c0a003a0bfc5bb001d05e62dc800e82b309cc007412d8cca003a094c451001d0416227800e81ab112c00740cb84f2003a060c66b001d029e333800e813719bc007408f8a36023a00fc0ff24be002618a800f001218740008321112600a409184e529ee0aa4435815909150026000820911190006b7782c5014e002400f80d90002099c384800f007627dc4fd8189029e111441d89f903fa095a002c295087500061628009014e007c06c96ef0e12003c18a8001007627dc4fd81050246111442e871d0fca06cc002401f8812003a004c339062a0006000824f0d660022000c6b30002002604d874080030004b77818880034fb40008c690e961b3c2a685a100124c74000874b0e321bb445486cf0d9a31a400f8201014e003c09280d5035210bc0bc802300c600dc009837b0946032c0c78fab0f0a072c30a8f22801300043a584470d9a31a4053800f032a03641b881410011007e00f80018d661c2400780e52b3a14bcb968023007605ec28b938b020a0b0c42a9219000201e4142839b022e00fc5078a3f05aa111483d4001801e008c07286b32b3a14bc9c582c30c6a000410093652d9e1e242d693371a9e092406093b0814f029c359959d0462070c053817f062a0714094871926ae065410093c519565194007852f00c600048e28cc8814f08c40bf96ef038a58840e1871d062a003c37682f90e3604b40c485a1014e00020e2c17f04624f5465581c3062a5194007965b22be44ec29d948f049e1c748d782770936002cb67412da8ca2d648d741298252080409680370d6600ba0bfc00f04d2003c00c81c3038a5bbc007861f0312073c38e81e302fe20ea0f1c4ff03c6337c0b78a2083c705bc50741cf838a5bbc359800f2bd25cb4011832919be2834507814f09fe282c2889048838b1c24b77803a8387473c00780190462003c1ad81950d66003c29780010dad0706141841080271a3c00940bf8a6202fa0d6c011256106ae00891fa83430cc410f410f81ea043a09dc319027501f603e81aa82ab1a3c63f410783f6041a0a5c011103d042e37481e2820b004460340dd86120f5a013c32d004d02fe11081ac811f13fc0ea406d8f4a345c086400f801e04140a5800f0382052c036889325c101b60a5800f1126221c0f28d69008f14c45e0400f801e289c0a581cf09a201b4af4832108c6145c06e8a630d761ba45e080f9098a32ec45e9583183e1f243838b6104fe0e0c1c9951b0ace02fc0708a01050a023c029810b05aa2852007c047039e13fc0a58463038a055c1c787af1036068419081d514d21ba435d8a270a5e07f45e08a6301f2131465d88bd0d5e560c60f870716c20e0c1c993c72a36159c0aa8a151402023c00741a1808e073c1c788672bd2070c534414b839e011c0a58a4b034229a4a7686a10d3e08920d0c14b1496068451b8047039e11640c482a11486038452e869f0b82289a0d0c14b1496068402386030bfe290c172824e8343289c02381cf09fe116436f801105421bec521885b01c2144452e8d3d044628520a5c105039e13441bf804709fe052c5eb81d506562cfa0a5c1cf008e053c0e784d106fe011c27f814b0d3e07fc00881a083ff2eec0708bf48297073c02384ff22922eec288814b05522e520a5c047039e452400886f910b6224c6b6845902962d720e7c1ff039d0826008889303d30c5401441cf839e011c00881e904120b8ca10822d14d26044433873f1fee2974070988b148506460988190845b1acc22142098412611c0f4420983fe28dc10481cf008e292c534890f12da08961728a148123145c04841ff976607a60238011044a2dfc52a96ef17d608945bf8a55039e011c0ff8b070d4207a442d88551a2e44fcc299203033e22bc55b41ff97d608945bf8a55039e08245e186b1045a0cdc55b972910ce1cfc0ff422d844a2dfc8b68a54844b08bc5f5822d044908be0828a54845b0c8c0e74225839e0a241048bc30d625d240ff421f8f52345c8aa88692362173cc024209b0a22954c28821f17d608240e780470022089455b920310ce1cfc0f48ff70d422f741888b06844b5f9c104421fadde0826023801130a208240ff88552286268cb758a54841361445bf9851098a2fac23181cf008e11fc27d82b0839f073c5a441e9808e3fdc37b8bdd0c0607a20ffc0471fee622c5ee81e981c22e9a0e7cbb3144d049e093831a838b004402341c3b022289a054c28f1975011e26980a9039e12ac023830909d2) (q (ReplayFast.packedGroup 6 0x4e4c22f81ee823f03bcbe84109a882559a077c4450a7e110494197a30f41033e00a80110df2216c3d2885d0fca283c44b889b05aa0b74a0d835701be06140e382672852047cc0f8781147e1d3422083f080ff005402280232faa1f1c05482e3002201fc19f81f3019e13fc0bd8a0f0c2e02cc06e87a30f4a450c42d8cb92485033ec23807480ff005403a850309fe13ec022802305120c8c00882450bf64cf408b8071147e35fc2334075802a011401180112fee02a450c88b9116a033c52797d70b8202ac22e845b01de3fdca55807f0c0601d2077c32305aa0a2442d88550f4a450c156924303e207ba067c0230646005402297d50f8e0044bfb80a914320b541ab826705c60d0c3d48289090e015452c80cf0df2023442d84330f4a07cc31c82ad04ba067c8a682ca819f13fc00a4055a2ca01548b340238152011417180150022281c1418023026628acbbf890f061a1a1c50f85170d4e03bc51240238046033637482e30552080406680ce81d7173c2e383b3002902a60b980eb0152096cc23801500223fdc42a9143227e11945158755301e045c28b84f881530054022828906460044bfb80eb08ca1bac00c850909063574a5b82b909ee045c99e85ff01522982075c0eb008a01fc00a80111fee21540848a2b2caa281400c8319058607745234109a28644fc00a80111282603c28d8a2080ff0054008825b2fee2982022c0150d3e011403f810902e6298411b8a50821301fc075c2e300320dca03fc045002a1a8434f801110f221d45038a0f142201fc50c86e9037a17ec06284ff13e21bec42e885513fe1f9440a91431416490c22285cf034e583a03fc2370029011600a86a10d3e03ac03f8109140e284402288351415042600a80eb00fe19e4339801105c604ccb1a857106861a7c232817313fa0064375837f05720e9c0fc40eb802a1a8434f80eb10f221d45088611037a03144f881f313bd03ae23286eb002a1a7c0b986b303f202a400c82b88153228c44f82e3002a0cfc4fe80c5048901fe00a86a10d3e29840b98a1880eb0114523403b833e08d200ac1090076005412780738dda02a200ac50d021203ac01d801508d601d4290807324ae13cc22c815d093a0a3c3768287050a08cc03f8af9066901cea54853680771224075801508d604242868075007605dc039815d80761aac370884310ce063c0ae4073893a01cc9b084f3022e0a7a0bbc0eb02121a1433b8075007605dc35b86b50a42136c1b7819109e505de22b86ed039a19b2075c01508d60424376850d00760cac35586e12396219c00c849d1086115c0bb84db0d6a03ac3368295049e122401d819902c213ca0bbc03b06561aac8e588691a2e12749e380f910ce1b84421845710d649342ca8849091e148435b84c51af5057601d832b0d56203cb8b8513059e0f6c2c2401582ba05dc084861103ee1bb403a8cab002a06d20aec17702120c44286803b06561aac30e91cb10d61f9440a819b049e12242fe97ab088a099ca6c809f2fa20574279419b80ea0d540bbc315021301d4286803b06561aac1a18109239621ac926830504ce0b040f9834f08d618441c4939919f2066c2c984db045221440cf8176871300ec355832b23960b040f9826710d2345c24e9853033e5a221a7c389069e01d401d850d0d560cac08491cb09be0c1416081f304ce21a468b87a505120d0c18c849d05aa614c35182ab033e06141ef83bc871301d4084834f06ab087c014434f860a01d401d850d0d560cac08491cb09be21a468b828906860c1c1a783bf13d50c162868109071200ec30e91410609042628680750076137c1e989410f8a0cac084835705aa12743558289284a144c1a18159063240ba084c03b0a1a1aac26f828900ea0f4ca12851306560d0c133835509b618848fc94d303ce063c169810922f20b54113831909390d5601d8235033e0d5406b43d38a1a137c1448075068600ec195830707a60d3c1df89eb1a2e21a440791f90a3a136c128852087a7063c18380750686143401d832b07a607cc169822d02b2089c66c9179084e0c2a1e9c4df0a1a00ec19586ab0a261894ba1886b0f3646ec0cf83d2877f067c13383bf05820f4e11a8406877f07cc1ef817727650ef60bb8228876311e416a84728753125c16a853282bb0c1c284815c801f5e4400740098c760022000c63b000105360a6800e8107020c00741098212003a081c103001d07760ee800e85e30bc400743a787a6003a02bc057001d0b36166800e80fb01f4007439f8c7610d21cec5cb001d0e6e31d8400872734ec00742398472003a101c203001d097e12f800e872318ec6c840d181a2003a0e8c1d1001d025604a800e82c7058c00740e781ce003a1c5c39d001d09f613e800e81ff03fc007437386e6003a04bc097001d04de09b800e820f041c00740f781ee003a066c0cd001d0e1e63c800e870748ac00743818cae003a18fc31f001d0dfe639800e86f318ec2e84317862e003a1b8cb71001d02e605c800e86cf32c4007436398e2003a1acd747001d065631d819486a7161c0074351ae32003a1a6c63b18d10d2e1de800e85330a64007434989c6003a132c265001d0cee663800e84b309640074339acf6003a19ac981001d0cce31d9868866318eca8d43299a62003a192c8e5001d07360e6800e80df01bc007431b89ba) (ReplayFast.packedGroup 6 0x5040358033026200c410086cf098a14dc6054033819607dc02b80510066073410086ed18b2006c035403382b207ec10080d280630c5410086ed009e073465d402d831e1bb404a80d106e1008618a8122802f13ec0ec81da801714440058369054d002e016801704ce0b9c183824f004217e400585930f6a141424f83270a1e0fe441c86730faa157a005c017001609bc1388051005a00cc10f86d28017005c019803d0062002c0ca86d4807b005c28880b30c2e0b6cb524031802e00cc0ca86d8805b0b9c00b82070215005e00b803305ce0c1c01085f901c214440598617007a07cc0d7863304520674a268185100e00d401680311a02162c03b859300be0da45cc85630faa20e403486e9081e183424f406999761bfa02fc511054d00f600b803305ce0c1c01080e10a22185c01e880704160a9c0c28369173214941348007001601a403885932d1a0bfc2f28cbb00bd01c62fc856329665a42034d44d2b6616ba01ec511016600f200bc0330a2202cc00b803d8e4a25ec1bb85f1067a03b4038400b8016087a00bc2e70416042c01980b30a22038400b807f007a087c15a401783be0ccc198801700d20f0c205407f80fe077c1c88333066201a423e407f88fe00f6267821f198a1b52019c51128e61acc127821f00661a2436489ff196d00ce35a86b305ce093c010821f000e084401984cf099a1b141248c81068245dc80490ef1fa2166c4ce40338a2251ca010c0e108aa23f41278ae311f2031453a8021160608dc00a8153162100860f9861713bd002603f80210066473c01e83d1089a02841ff834700120d0403a89fe80130cdc004825706b5008601991cf022600841e0807f089a302400a808d00820d02046c07f0782113413a808d002a044c66280210122100cb2b86ed05e61cdc17a409181320bcc4bd408d8a2201fe01e8019069901d66bb853d1ac901060f9978a807b005407f8033002a03940d9926d068200f40ff8d2f2f0a08bc192813f057100f6019801501ca0be41a040338d9e010437685f10dd200cc1a1926d06821dcc10f83b5025a0bc4bc581d7095205a41ca81b1007901b6000821e80cb01942de8ca7093e4a74678406584d20112020c041043e01260a98014808b187459e8d2a80831b0c36786cd040203540e5812d03c60114020834124da17d40df83d9082a075c07985891e36039c197866c8083011408282f103c6072c10086c30d9e1b342f9804106860d0412997c918ae05c47624041808205ac00a404185e201140f181cb04021b0c36788a915fa0102022c1f70d9e1b0c0e581e3008a080439b85f507ba0f64002866d002a0bd400d8002808b4fe42598065072d0106b15866d003607d4176401d84460d2a00bc1df108d0056020801706e600540208017002208040f440178082005402280490656023c00e801705020b54036819f046a01d428b8091178205bc07c8a530c42358a03ac0150d420cac020801103061e9c3a282cc80db0cac00898530f521ebc39f81830a724e3200bc0450092007400a832b011e005c50797310321007619586ab0082005400b801d0022282403f808d0d4201b442d4049803a286c022804100ea0624123827706f61bb4020801500222874c458855227e012414a8297040501d60228041002a004412d8ff710aa44fc03a80a91442146c91f821481531bb400a80111fee215489f8049052e10f203ac015002e281c3508045143e53b40c88a208093005400b8a070d4232ec50f861329da18845108a250d6a1a62022ca2b002a005c50c86a1003a28ec0208011008a29847fb885b10c21e943a2941b030a0e2c16681592d09011600b8a1905aa0a0400a86a1008200440378277030a291c15596e7260101060208001043e00540088029062a010600a85fb002e00740088a090d42010451d821f0c3a24f45178075098a005400888870b26083421f84b88083007402082f704c201240064041803a005400b8a0928c6217440a861f04d25eac13085fb07a218d4b7a8877075e164c35986e910aa48643cd88851112042c0f382051466254c2ce81c9026a5e0419096af145e5cb40cf8a31047a13fca2e9544802f006400e8041008a28ec00b808d26ba28ba046c07f10aa44fc00e851d3022286a03fc015003a00447fb988b146609dc130404586e6010600a80110082000410f818a80830c4c11c8015002200a400b854d0d9e5f7a00bc0150022008c022801d00ea10b400b804080eb13ec00e801514761424518851b02660752022c509003a00540088023145e28c415080418a220982011c31300520c4c14786ed0032080400d83ea803b005400880450152008c191828900fe1be4046933b10b6215408b87a52286490c0f3804109a200744f8807513bd00760089143248607c416e80df003901d62ef95e2808300540088023008a01fc37c88552286490c0f885d50b9e171c0f3828906464cec04680750dd25f5441b87c70f5202a4067810913e2033402097ab13fe282a020c26b13e221d443c85d50b8e005400886f910ba1f9437489ff141603bc08f80eb07da0eac02041098046005402280a906465f543e3807f05124cec00886f910aa450c92181e70b8e17540f880cf02325f5c42d87a510ba1f9404680750f521b7c16a82dd28360abc1ab8185038e099cc0f8109023e223c18e81fd1482)))) (q (q (ReplayFast.packedGroup 6 0x12e00885fb2b1206ac5a34025864e0baa000c0110bf6009427f86fb10ba2054025801f0c3e09a4bd5800080975f9c00885fb09fe1bec42a913f004a012c109808f19d659fc1908b21017a02fa025c153043e004411885fb09fe1bec42a913f243221743f2802517660324024801707360bf4b638b79125213142988e670a7a39b200fc01f001901261188070804b00641718153002217ec27f82370df621548a187b312e2012c0368a8d00920094559406d802217ec27f86fb10aa450c0a9823705c61ecc4b8821f019207cc036801700e302cc05889fe80db00442fd84ff0df621548a1823705c61ecc4b888610e8a216c3d2885d0fca087c22282a12d8e2c045a1809f12521a8416a80dd1cd639941cf8e4a809700442fd86fb10aa450c0a982e30f6625c410f8355098a14c402580c9018e028403a814513fe32f41fb834d1252130c124950c80970b8c04b40018002005a024c0110bf61bec42e879b121a012c53d4021833e022c8f34001800200640058011009200340108876809300542fd84ff0032002c4388237047e004442e88170d42144407082a7004203941b4855f15850086288861701660f8c27f8c0710ba17ec3718021002a0f44b528153043e10ac6b68d7114b6107439b8421098e0b241d680ad03ce44a400381210c7a13647d2402180920d52000c001004101ae049815080bf52b426484cb00aa005c25381db0a324c443ff87fd10061f9468b9251002a01ac24f835f06d2017c678406bab3622340ac81f319e203ecbc586b12d35017e1e484cb09920cec18c855b0c020fcc04f814705de045c1c2888c80ab0154c288049043e017c00b84450992129c00a8019023a00a40358143028a01b42f08d831dea0e8cab3406d8092087c00c834d25c101ae29880a080bf131402ac0150092132c5d98017088a01242ac856f099217f425381db079214649888459226e1ffc3f2881507da01542e781f12f561904135806c80ab17f41e4844526221ffc3f283ed06d21324372805519ee5cfc2a5855b053a329a02ac4c90c3e223430d8ca708b233c4358805519e203ec42c87bb1a2e15a4956855b033e3caa02ac019093d00ce28a93110a51008e27e81ba802f005400b803301ca12d200bc05504c20c54026803300be2bdc350802300aa0984008801706aa4e34c26832100e22ce202fc05504c25b14011c04d0066076c02a826100460c8492f8014804701340198b39009a00cc03588610e8a0044011831d00be2bdc16a801506ae099c02a8261009a00cc8e38aab04d203fa02fc05500e60982011c04d00662eac02a89851312215490c95451066045c1e683cf00460a2c14697e0804701340198bab00aa098400882a30d422bdc18997df004608ec367802880ab0134008803300aa2ce4144832300ba2eac0ed851900d6055c42a92512432356c174405580aa13ec035885522860134008803316724aec02f8aaa80d701340198011271a3fdc57b81731761017e008804d00662ce4191805509f6330442d8d172486079c144831d00be0052007c319001d017e0198531043608845e0838d176e03e408082490d5e5ef41684055a6ba0c72026c04900d500ce02f8055062a1c24052804d005a00cc18b402d82b20c5437682b928c207dc02b8387005a0c9412f404d8e120154052805f062a0134597803102450296384805500be5f9c18f4091865a007a02fc04d00aa1c24010c21f004101560488261009a01541f0805f00ba2bba02fc261046e013202ac09100be0984568804d121e0c7419386a1046e0154598409184c2013438483190122004411b835500522cc4375844729620cec0ba825b057217fc3dc8a7e8123098418c804d056201340088019009a00a4bfb869f01220cec27f8ba48123060400a405d97660052026c04d063211e402683070122098419582890d5658ec68b94250916017423980c52559024618a804d80ba1c240268091047207dcb2e965b02b600cc1b8409180ba063c0268261067602a4052848b038607cc0ac8057044e00ac0cb813b00a212041a4836106ea0ae413a86950575003e0f9818f02b2089c0cb93510056015c35b82e1012206dc169800f068605940af8c1c81230c3c11a820904ea0242052c47906561aac387886722aa21a468b886b0f36017495d80a3078a0292054c51b0a3a005423d81270639013623c847305020ec402e86ab01520984026942501ae122c062c19f03e60564bc58014815311cc054848b2daa0052054c05d08f20cac355971710d2345c9568991014b067c062405d88f20cac384861d043e005406683550152098409296d509165b84134965d04fe1a3c0aa800708e60ec46b1819504c601ec07c86d70daa3e4c05280cb17a60172066c479002a59fc4348d170c3a0cac3558307063211cc9569141033e099c13480410915032e24586ed08f21aac8e5886b249a21a43708593257211bc35a85a708c225fc22b84590cda0c7414a972a818b08d423740a985c60064026409999420b4a04bcc8106820fa204ad13f1282480c00640918db207842ec408d806a154203fd4c5178101de00883fa80e30b5442d88610f4a1d14a0d8357030a099c159406d87564a1a035c2a90a6a0052034c09702f2099202fc261050636a2027c1592f0900f697d84c7067100ce0368031862a08040fb803306b2) (q (ReplayFast.packedGroup 6 0x52039c00b0dfa002c026855d0ad611b4276849709e21884353984323f24fec3518309050623546ab86872c76219cb1a835d01c61f543d291550ac20ba4044821900850136039804d23f2052c2e38867160635545bd4073960a04d435087ef168d01bebf38014809b1a9c31080112686052c9f84035806a05cc026807b00ea01bc005807301150136000803505b2000401a8081044a063407081a903124cfc185839d082a25e409480510099020603a8035010201be00081590386062403780b922f20e0c02480cd01920342040c001006a05cc03d808b01d601ce039809105aa020407683b680eb000401a8189012207dc0f981f50116037c03a808d092a02fc03d81a3010d02fe01a81f3083d02360008035041601ba043c0a501da3ffa03ac173006b002c0008075010e022cac180f7000205640e184c50d6e063c00a808d0692095401a88bd0f120262046c001098a118c152830a810f000403a84c508c602340768081012201cc16a83b700f6560c9f78255061501d600080d900ea023405f80730d4602441408549010e210406ec0f7002d036600080d90096022a06cc001011a142423280ed0102024403982d5076e1d7403d82671aba0fd40d4830b0412106c13d408d805a0234061c0a300020c640c7824d048609f413a8b9e81470004267802e811b00040058081011a022c0f580910512039405f80170c02028c07794ad009a095403a8463081a0c2c07c807b0186068c07840a38002002c04680a50632133426786cf04b20b5a046c00100160c640c782c702b207cc007822700ae1064026406b8d3e1a8403240558d5605b201dc18f03e6462c02440198032005c016c31905cd006600c800b000213ec1f184fd0a0600b402a80dd26ba0e64299804501b2009c051803b09d901160ac81f30089006627d808d08ca35740b98483296e0c6400c86eb03660bc4035408d88ca35740b98483296e578c0978319011a04ac21280190dd60ae4a56818f099e0bec365802e81671cfc1c78ff70156622c00b924916f60c9c18682b71606045c059830281cb15ec0728080820737946868e5680bf005c06e80d9005a0db4087404d809a017a007c04d001d03ee02681028157013405540f3809a0f92077c04d06bd03b6026811c81d7013418f40e7809a0d9a072c04d01f5037e02685b48007013400140dd809a076a06dc04d1901034e02687b28037013400d40cf809a597a066c04d24d9032e0268412818b01342c140c3809a15e205fc04d0ab502f60268b788163013455940ad809a2c02054c04d134902960268340814301341a2409d809a2d0a04dc04d1659025e0268960812701344ae4091809a33c2045c04d1119021e02684ca81030134264407b809a329a03ac04d094d01ce026849e80e30134575406d809a2e2a034c04d179901960268b1080b701345f84055809a005c0ed83270059013e026862f06821e0c11887672afd012e0f982988093070c02740258d56012416e81c10f46173c2e9913f22861d4438984d7004901263558049229a147c22c80db2e1e219cc02404985aa1aac4e093c70f52068426b83a0808b063c18c802b011a089c02b841905d900c60388014805f063c0d9824d048608740e8402783460a2431281eb23f2534c43588690f36345c013402d8a0613f42784023899e1334132806901360bc436a401f8002082411a831b03ae1b52005c00b2dde0052005c00101fe00040e6800122be5b84018802c8003000400a4007866e150a002c3990a2a0db424c400182a60064000821f005e001424f888d04d2001c03d82630016005c1398445264633c416a909a80170f4428880e108124d342ad8187099100160a9821f000200bc0028bb300321874038802307a2144407086170166002c20482a7269a0df42268049003e14a423483090e2217e4351942710d221bc0f387a50e8a011406e82be809301242fc846d010e1122024c2690089008e00b8bb3005e054c10f80010032012427285330942154c2ab81a50a36008a024c4450bfa59fc4358867102a47acb7a94bf193600ca017c153043e00145d98019000208c406497e703e6012402a80170c3a00bc025849706120ea4299806d2281012e0008153043e0124bf380551766001411880c9002e00bc1938160805f17f4278851b09fa11145b3809d0a161f9429897d1125239b2002cbb3003200142e685d50002012400b83c9005e125a024c0c902a6087c024402fafce054c00080ab09e20c24a698532800b17342e285d502a62ecc00c80010096005c1e483790a52125c055832d000a13c41848283248e124c29f9204800b341c0a98bb3000214a41bc96e10a661a3c0028d43005e13b2025c5110b9a0f1c2e285d502a62ecc00c80010812038400582a7269a16d410f837d089a0114134837905ce223400f8307050625a41744045887e001c13182db00b605c4443804500ca2232000c1531766004400080ab0c3a0d5402586730d42006418a800b15c2043c661404b82a600441aa8bb3000202ac2fd983710ba21543cd913f2cfe012c03891cb0f8606ac18a86a900e601d48fb819f150602045914075aa2a1ee4556404b9766054c00080ab0096054c5d9800101565f9c37e404b802260dc42a913f2cfe472c354804b04422cea039cab50ae204d2038c091018501b613397bd01ad) (ReplayFast.packedGroup 6 0x7c00883990012001c064801b060e063c6838159058a0e74024801700aa039421f80290e1e02ec2bf88670fca58d48aa82e90baa008c0be82ec8047027cbf283ee8037000400180c90032341c08382ec8007006400180010016004406f80190026017400f8399058a017c00d80a5000206cc4668d23082e108410781028037000402e801f00220e640058013058a017c06f80a521d100660008d070012133426784bd0026002c02e801f00220e64003818f04b200641ce81f3087e0cd445d80c92f1604a400b832100aa0164014870f007601f40e9857f10d6219c1838061045258d43f29155013e0ba424185d506d20fba00cc00104b20004005801101be017400f83990012001c0d9833504f6005c02f843f0a8e20244cb913f1fc613ba009c011006e0064009800b00ba007c008839900aa1c3c4358001027220040168173008a005c0198029037223a422940198002004c14d800b00ba007c008839909de009427886a91fc6219c8f58533051200b40b9801905ca011400b846d014a00cc3008edd03da08ac1e5858080270c64005805d0022002400380e500261a5415d86cf000203bc34a82bb05be17c42f785e50a22015c12082f1029a0af2009c001003e0174008800b0a22005c00480e500520e6402a870f10ce47ac43587e5003613ec00383eb05260a4400984ef007e05cc08b8453028e1804474809f0a2a008cbe840138002004400580e50012007c02e839900aa1c3c43391eb0052001c98885331a0e06cc0318013057213b40138032805313c40dc850a8023002c0178029006a005c2818011279e215489f802f00ba007c7f1802b16dd00d600880010a22002413b802f00ba001c00f86fd006a219c39f80b31fee032a01acfe323f231b407e402f80120174003801f001b13fc0478031002a5f9c006402b85622cea014c05d01e5003603b8237001a023c19597f0804710fc1ce401f800200d4017801700ba02ac0a78015003e008c07f80bc8047000401a814f0012140c00893cf00ba001c42a91430046027495d839d0161008e0008009006a140c00893cf10ba1f9464e814f10aa450c42d87a50c0610fc0f1812d2c1e5f441b4809f048e01a41b5809d006a1a7c05480112caa490cb5b8323016207c408c821927660c64056401f806a00bc00b850300224f3c02e80ab10ba1f941368001001200542988bc10202086c1c6805d000e06cc02782590181002600f85090046002400f803907b605241d281310f1a028487540238002012c00fc0010056002c0048039003e01dc0478237001a0cac194401f800200ac00586fd001200440148039036608bc0178017279e215489f91f9007a1ad4104825106a6007c01182170222025400d8b9c807b167c5a340398002140c06e402b814600aa017c00101ed00ae00480ab09fe00540058011005200ac8918143028a3e8c6fa80e9010a1d8c05b8e67019a032406d90e6805700240088029001600bc05584ff002a00ac01c85ff26b621743f28001005200bc11781b3031e03dc121801701de0f241b495b707da10fc01e403980020024008802904b60c6403580f701de5f5c12a821b00d100ae0048011005200bc015806c805f00040d983628057026c0498097001213fc008869f26b6064c42d87a50056030c03880d305aa506c15181ad038e1fd2015c001064200ac06d401d84a22d1a004c001007200bc25e8015018e020c0d9803707d203bc004815f0696007413c83bb0db50026000812900121b6c08a821c807300040208017002a08bc061805d006a06cc29880430602013c1c980a70702039401c81b9098e30ec07380b5092d013e000818e8087000410482230b26005429881b30082005c061805d006a00dc01c81b900e50106000802f097a03545d0402f802a01040178001049a141a020c02f00ba00d41cc80a3224900be000805d018600bc0d985310073000401a84990a5a03ec16a850b000a0c2406b819f0002056404c402f8002037402e80350a3a1aa406180370372125c38788691a2e00bc9e38532805f000402e8035006e06e406184970a3a1aa4387886722aa03e400584f1005e0934acd93d700f214a408b80510192059c0278e66806f00d40008321006200ae064822c804b00d4190832722da13c2003c001004a001c01a80110d7e1b3410486cb03f607940e28319196a00542d080390f12026406740258002001c05582230412009402d8065006a02ac27f801100d61be442d8d170f4a002c036825b06465f5c357810c804b00d427f86cb0b26165c1b480ee800f000400386cd0d9607ec0f281cf0056000418c8cb5296200dc07782bb06c21a5415c80cf00710036047821300de00c2003c0010b2607140fd86cb044608240e780730a361b340bf81e50016084c0038491026a0db41938527002a07cc0069199026e607c11380af002e05144ac845706c90036000809900a60b542a74007800208242c981c503f61b2c11180730016084c28d86cd03ca031491f886b249a21440cf80250a0a003416980150132001c16a8052801b002c109800d105e150a012c0010b26146c91f886b249a21444339155102e21a43538223064e010403a93d72b360c24141811b023211a4b1a8c0d0d46158422f84d5004a010a03ac525105e1282020c0010b26146c91f886b249a21440cf81fb0082))) (q (ReplayFast.packedGroup 3 0x21a468b93c701f2011a006c01500065e6400680110002007c11b800304a22c143538621198603dc07a40118002007c0068237064e000c48e83e110ce47e400e400d8002017400f8009000e00345708015000606cc1288531026a004400b835107a20354018893502c60132008c01f0012001c00680f32019001609e8309092d000e00a800b00ba007c00883990026000c28880170032037c014801b000a06e41b685288037006c24b40198002000c28880170026002c02e801f00220e64064804900aa03940cf870f005221a468b80191aa2614c1d4801b8372126200cc533037214b2001c00100060064009800b00ba) (q (ReplayFast.packedGroup 2 0x2402e8007001a005400186b7003e0944002851b002612842a7836d09ca032423184c50c7e0084024401380060ee400f851b101e21a468b86ab000614c42bf807e800b00040028533075213b406b83b7033e14a406480488023004400680370029004600f800d00ba13c428d8505002a000c2a186ab101e) (ReplayFast.packedGroup 1 0xb000200140048003001e092c00a86b71a0e13140334005803e004419380010022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37767 : (runProg 6 (evenMask 217) (s37767,get4 s37767 0) p37767).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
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
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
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
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4059 := (m.poolC true [14, 25] [2] 0 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4063 := (m.poolC true [14, 26] [2] 0 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4065 := (m.poolC true [14, 28] [1] 0 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4067 := (m.poolC true [14, 28] [2] 0 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4075 := (m.poolC true [14, 37] [2] 0 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4099 := (m.poolC true [14, 49] [2] 0 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4479 := (m.poolC true [37, 42] [2] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6008 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6137 := (m.poolC false [9, 33] [48] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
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
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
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
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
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
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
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
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h16 h32 h48 h64 h74 h78 h86 h91 h96 h103 h106 h112 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u80 := (R u16 Z758 16)
  have u15 := (R u48 (R u32 (R u16 Z768 16) 32) 48)
  have u12 := (R u48 (R u32 (R u16 Z777 16) 32) 48)
  have u8 := (R u48 (R u32 (R u16 Z778 16) 32) 48)
  have u22 := (R u86 Z1076 86)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u124 (R u121 (R u106 Z2975 106) 121) 124)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s37767 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3739,Z7591,(R u1 Z4 1)⟩,⟨(R u117 Z1067 117),(R Z4933 u15 15),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1965,Z5923,Z1965,Z1965⟩,⟨(R u53 Z2759 53),(R Z6889 u74 74),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z175,(R (R Z4063 u15 15) u91 91),Z7695,Z175⟩,⟨(R u57 Z1239 57),(R Z5213 u91 91),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R u106 (R Z2186 u74 74) 106) u122 122),Z6254,(R (R u106 (R Z2186 u74 74) 106) u122 122),(R (R u106 (R Z2186 u74 74) 106) u122 122)⟩,⟨(R u57 Z2926 57),(R Z7058 u74 74),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z526,Z4294,(R Z7822 u64 64),Z526⟩,⟨Z1497,Z5389,Z1497,Z1497⟩,⟨Z2356,(R Z6532 u64 64),Z2356,Z2356⟩,⟨(R Z3205 u122 122),Z7174,(R Z3205 u122 122),(R Z3205 u122 122)⟩⟩,⟨⟨(R u65 Z854 65),Z4507,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1761,Z5564,Z1761,Z1761⟩,⟨Z2648,Z6718,Z2648,Z2648⟩,⟨Z3445,Z7308,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3792,Z7635,(R u65 Z22 65)⟩,⟨(R u86 Z1121 86),(R (R Z4958 u15 15) u91 91),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨(R u103 Z2012 103),(R Z6028 u64 64),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u53 Z2817 53),Z6947,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R (R (R Z249 u8 8) u14 14) u22 22),(R Z4098 u15 15),Z7728,(R (R (R Z249 u8 8) u14 14) u22 22)⟩,⟨Z1296,Z5250,Z1296,Z1296⟩,⟨Z2223,Z6362,Z2223,Z2223⟩,⟨(R u57 Z2953 57),(R Z7097 u74 74),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u78 Z626 78),(R Z4346 u91 91),Z7844,(R u78 Z626 78)⟩,⟨Z1553,(R Z5422 u91 91),Z1553,Z1553⟩,⟨(R (R Z2427 u15 15) u39 39),Z6584,(R (R Z2427 u15 15) u39 39),(R (R Z2427 u15 15) u39 39)⟩,⟨Z3257,Z7216,Z3257,Z3257⟩⟩,⟨⟨Z922,Z4617,Z922,Z922⟩,⟨(R u4 Z1825 4),Z5678,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R Z2691 u60 60),Z6752,(R Z2691 u60 60),(R Z2691 u60 60)⟩,⟨Z3550,Z7390,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3833,Z7652,(R u4 (R u1 Z39 1) 4)⟩,⟨Z1155,(R Z4997 u15 15),Z1155,Z1155⟩,⟨(R u48 Z2041 48),(R Z6122 u74 74),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R Z2880 u64 64),(R Z6981 u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u103 Z317 103),(R Z4194 u91 91),Z7755,(R u103 Z317 103)⟩,⟨(R (R Z1340 u74 74) u122 122),Z5301,(R (R Z1340 u74 74) u122 122),(R (R Z1340 u74 74) u122 122)⟩,⟨(R (R (R Z2266 u12 12) u42 42) u60 60),Z6422,(R (R (R Z2266 u12 12) u42 42) u60 60),(R (R (R Z2266 u12 12) u42 42) u60 60)⟩,⟨(R u124 Z3084 124),(R Z7120 u74 74),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨(R u78 Z687 78),Z4386,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z5479 u91 91),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R u48 (R u16 Z2467 16) 48),Z6638,(R u48 (R u16 Z2467 16) 48),(R u48 (R u16 Z2467 16) 48)⟩,⟨Z3333,(R Z7237 u64 64),Z3333,Z3333⟩⟩,⟨⟨(R u4 Z976 4),Z4674,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1862 68),Z5791,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2722 53),Z6820,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3596,Z7520,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3879,Z7673,(R u68 Z159 68)⟩,⟨Z1179,(R Z5046 u15 15),Z1179,Z1179⟩,⟨(R u57 Z2102 57),(R (R Z6168 u64 64) u74 74),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z2903,Z7023,Z2903,Z2903⟩⟩,⟨⟨(R u1 Z398 1),Z4246,Z7783,(R u1 Z398 1)⟩,⟨(R (R Z1441 u91 91) u96 96),Z5332,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2320,Z6478,Z2320,Z2320⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7146 u74 74),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z749,Z4419,Z749,Z749⟩,⟨(R u65 Z1692 65),Z5523,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2582,Z6682,Z2582,Z2582⟩,⟨Z3382,Z7269,Z3382,Z3382⟩⟩,⟨⟨(R u68 Z1013 68),Z4716,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 Z1917 117),Z5827,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2741 117),Z6842,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3671,(R Z7556 u64 64),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3758,(R Z7604 u64 64),(R u1 Z9 1)⟩,⟨(R u86 Z1105 86),(R Z4938 u15 15),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨Z1971,Z5966,Z1971,Z1971⟩,⟨(R u117 Z2782 117),(R Z6899 u74 74),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u1 Z192 1),(R Z4067 u15 15),Z7701,(R u1 Z192 1)⟩,⟨(R u57 Z1248 57),(R Z5218 u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2194,Z6270,Z2194,Z2194⟩,⟨(R u121 Z2935 121),(R (R Z7067 u64 64) u74 74),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z543 u91 91),Z4306,(R Z7831 u64 64),(R Z543 u91 91)⟩,⟨(R u32 Z1501 32),Z5395,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u106 (R u78 Z2381 78) 106),Z6542,(R u106 (R u78 Z2381 78) 106),(R u106 (R u78 Z2381 78) 106)⟩,⟨Z3211,Z7182,Z3211,Z3211⟩⟩,⟨⟨(R Z887 u22 22),Z4511,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R Z1790 u39 39),Z5575,(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨Z2660,(R Z6732 u74 74),Z2660,Z2660⟩,⟨Z3491,Z7337,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3799,Z7640,(R u65 Z27 65)⟩,⟨(R u86 Z1125 86),(R (R Z4964 u15 15) u91 91),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨(R u103 Z2018 103),Z6054,(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R u117 Z2834 117),Z6959,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u86 (R u78 Z262 78) 86),(R Z4106 u15 15),Z7736,(R u86 (R u78 Z262 78) 86)⟩,⟨Z1305,Z5256,Z1305,Z1305⟩,⟨Z2232,Z6378,Z2232,Z2232⟩,⟨(R u57 Z3011 57),(R Z7107 u74 74),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u78 Z631 78),(R Z4355 u91 91),(R Z7850 u64 64),(R u78 Z631 78)⟩,⟨(R u32 Z1558 32),(R Z5427 u91 91),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R u103 Z2441 103),(R Z6600 u64 64),(R u103 Z2441 103),(R u103 Z2441 103)⟩,⟨Z3261,Z7223,Z3261,Z3261⟩⟩,⟨⟨Z941,Z4626,Z941,Z941⟩,⟨(R u4 Z1833 4),Z5685,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u124 Z2697 124),Z6761,(R u124 Z2697 124),(R u124 Z2697 124)⟩,⟨Z3574,Z7490,Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z88,Z3840,Z7656,Z88⟩,⟨Z1161,(R Z5021 u15 15),Z1161,Z1161⟩,⟨(R (R Z2053 u8 8) u39 39),(R Z6137 u74 74),(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨(R Z2885 u64 64),Z6990,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u103 Z327 103),Z4206,Z7759,(R u103 Z327 103)⟩,⟨Z1358,Z5306,Z1358,Z1358⟩,⟨(R u124 Z2276 124),Z6438,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u124 Z3088 124),(R Z7126 u74 74),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R (R u78 (R Z700 u74 74) 78) u80 80),Z4400,(R (R u78 (R Z700 u74 74) 78) u80 80),(R (R u78 (R Z700 u74 74) 78) u80 80)⟩,⟨(R u32 (R u16 Z1609 16) 32),(R Z5484 u91 91),(R u32 (R u16 Z1609 16) 32),(R u32 (R u16 Z1609 16) 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6652 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3351,Z7244,Z3351,Z3351⟩⟩,⟨⟨(R u4 Z984 4),Z4686,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u53 Z1879 53),Z5803,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2726 53),Z6825,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3617,Z7527,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3883,(R Z7677 u64 64),(R u68 Z163 68)⟩,⟨(R u32 Z1191 32),(R Z5053 u15 15),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6194,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z2907,Z7031,Z2907,Z2907⟩⟩,⟨⟨(R u65 Z428 65),(R Z4254 u91 91),Z7791,(R u65 Z428 65)⟩,⟨Z1469,Z5338,Z1469,Z1469⟩,⟨Z2330,(R Z6492 u64 64),Z2330,Z2330⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7156 u74 74),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R Z753 u80 80),Z4479,(R Z753 u80 80),(R Z753 u80 80)⟩,⟨Z1712,Z5528,Z1712,Z1712⟩,⟨Z2602,Z6692,Z2602,Z2602⟩,⟨Z3412,Z7275,Z3412,Z3412⟩⟩,⟨⟨(R u53 Z1036 53),Z4729,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z1939,Z5833,Z1939,Z1939⟩,⟨(R u117 Z2745 117),Z6857,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3690,Z7567,Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3763,Z7619,(R u1 Z13 1)⟩,⟨(R u86 Z1113 86),(R Z4946 u15 15),(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨Z1975,Z6002,Z1975,Z1975⟩,⟨(R u117 (R u86 Z2786 86) 117),Z6905,(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4076 u15 15),Z7712,(R u65 Z208 65)⟩,⟨(R u121 Z1270 121),Z5226,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2207,Z6282,Z2207,Z2207⟩,⟨(R u121 Z2939 121),(R Z7086 u74 74),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z581 68),Z4312,Z7835,(R u68 Z581 68)⟩,⟨(R u86 Z1531 86),Z5407,(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R u106 (R u78 Z2392 78) 106),Z6556,(R u106 (R u78 Z2392 78) 106),(R u106 (R u78 Z2392 78) 106)⟩,⟨(R Z3235 u64 64),Z7205,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u86 Z895 86),Z4598,(R u86 Z895 86),(R u86 Z895 86)⟩,⟨Z1799,Z5580,Z1799,Z1799⟩,⟨Z2665,(R Z6738 u74 74),Z2665,Z2665⟩,⟨Z3501,Z7347,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3806,Z7644,(R u65 Z31 65)⟩,⟨Z1129,(R Z4971 u15 15),Z1129,Z1129⟩,⟨(R u103 Z2023 103),Z6074,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u117 (R u103 Z2844 103) 117),Z6973,(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R u78 Z269 78),(R Z4115 u15 15),(R Z7740 u64 64),(R u78 Z269 78)⟩,⟨Z1314,Z5283,Z1314,Z1314⟩,⟨Z2236,(R Z6400 u64 64),Z2236,Z2236⟩,⟨(R u57 Z3015 57),(R Z7112 u74 74),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u78 Z635 78),(R Z4363 u91 91),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1566,(R Z5446 u91 91),Z1566,Z1566⟩,⟨(R u103 Z2445 103),Z6614,(R u103 Z2445 103),(R u103 Z2445 103)⟩,⟨(R u124 Z3295 124),Z7228,(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨Z956,Z4636,Z956,Z956⟩,⟨(R u4 Z1838 4),Z5697,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u124 Z2703 124),Z6802,(R u124 Z2703 124),(R u124 Z2703 124)⟩,⟨Z3582,(R Z7500 u64 64),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3866,Z7660,(R u4 (R u1 Z92 1) 4)⟩,⟨Z1165,(R Z5030 u15 15),Z1165,Z1165⟩,⟨(R u103 Z2066 103),(R Z6148 u74 74),(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨Z2894,Z6997,Z2894,Z2894⟩⟩,⟨⟨(R u68 Z367 68),Z4224,Z7763,(R u68 Z367 68)⟩,⟨Z1367,(R Z5315 u91 91),Z1367,Z1367⟩,⟨Z2295,Z6450,Z2295,Z2295⟩,⟨(R u124 Z3098 124),(R Z7131 u74 74),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R (R u78 (R Z704 u74 74) 78) u80 80),Z4404,(R (R u78 (R Z704 u74 74) 78) u80 80),(R (R u78 (R Z704 u74 74) 78) u80 80)⟩,⟨(R u32 (R u16 Z1618 16) 32),(R Z5497 u91 91),(R u32 (R u16 Z1618 16) 32),(R u32 (R u16 Z1618 16) 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6660,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3357,Z7248,Z3357,Z3357⟩⟩,⟨⟨(R u4 Z990 4),Z4696,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 (R u103 Z1900 103) 117),Z5809,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u53 Z2731 53),Z6829,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3635,(R Z7538 u64 64),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4054 u15 15),Z7682,(R u68 Z167 68)⟩,⟨(R u86 Z1211 86),Z5196,(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨(R u121 Z2126 121),Z6210,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2911,(R Z7039 u74 74),Z2911,Z2911⟩⟩,⟨⟨(R (R Z461 u12 12) u14 14),Z4266,Z7801,(R (R Z461 u12 12) u14 14)⟩,⟨Z1473,Z5357,Z1473,Z1473⟩,⟨Z2342,Z6506,Z2342,Z2342⟩,⟨Z3175,(R Z7160 u74 74),Z3175,Z3175⟩⟩,⟨⟨Z757,Z4490,Z757,Z757⟩,⟨(R Z1736 u42 42),Z5553,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R Z2611 u122 122),(R Z6700 u64 64),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3418,Z7281,Z3418,Z3418⟩⟩,⟨⟨(R u53 Z1043 53),(R Z4921 u15 15),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1948,Z5856,Z1948,Z1948⟩,⟨(R u117 Z2750 117),(R Z6873 u64 64),(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3719,Z7576,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3784,(R Z7629 u64 64),(R u1 Z17 1)⟩,⟨(R u86 Z1117 86),(R Z4951 u15 15),(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨(R u103 Z2007 103),Z6018,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2806,Z6913,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z218 65),(R Z4090 u15 15),Z7721,(R u65 Z218 65)⟩,⟨(R Z1282 u91 91),Z5231,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2217,(R Z6292 u64 64),Z2217,Z2217⟩,⟨(R u121 Z2943 121),(R Z7093 u74 74),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z618,(R Z4324 u91 91),(R Z7839 u64 64),Z618⟩,⟨(R u86 (R u78 Z1543 78) 86),Z5413,(R u86 (R u78 Z1543 78) 86),(R u86 (R u78 Z1543 78) 86)⟩,⟨(R u48 Z2402 48),(R Z6566 u64 64),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3245,Z7211,Z3245,Z3245⟩⟩,⟨⟨(R u86 Z903 86),Z4607,(R u86 Z903 86),(R u86 Z903 86)⟩,⟨(R u103 Z1808 103),Z5672,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2672,(R Z6744 u74 74),Z2672,Z2672⟩,⟨Z3539,(R Z7361 u64 64),Z3539,Z3539⟩⟩⟩,⟨⟨⟨Z35,Z3828,Z7648,Z35⟩,⟨Z1146,(R Z4977 u15 15),Z1146,Z1146⟩,⟨(R u103 Z2027 103),Z6094,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u117 (R u103 Z2848 103) 117),Z6977,(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R (R Z304 u8 8) u39 39),(R Z4119 u15 15),Z7750,(R (R Z304 u8 8) u39 39)⟩,⟨(R Z1336 u122 122),Z5290,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2240,Z6412,Z2240,Z2240⟩,⟨(R u121 Z3036 121),(R Z7116 u74 74),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z640,(R Z4367 u91 91),Z640,Z640⟩,⟨Z1594,(R Z5453 u91 91),Z1594,Z1594⟩,⟨(R u48 (R u16 Z2458 16) 48),(R Z6626 u64 64),(R u48 (R u16 Z2458 16) 48),(R u48 (R u16 Z2458 16) 48)⟩,⟨Z3323,Z7232,Z3323,Z3323⟩⟩,⟨⟨(R Z968 u91 91),Z4644,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u68 Z1854 68),Z5703,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u124 Z2709 124),Z6807,(R u124 Z2709 124),(R u124 Z2709 124)⟩,⟨Z3591,Z7507,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3875,(R Z7666 u64 64),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1172,(R Z5035 u15 15),Z1172,Z1172⟩,⟨(R u57 Z2095 57),(R Z6158 u74 74),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2899,Z7010,Z2899,Z2899⟩⟩,⟨⟨(R Z384 u80 80),Z4238,(R Z7768 u64 64),(R Z384 u80 80)⟩,⟨(R u32 Z1399 32),(R Z5325 u91 91),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2310,Z6460,Z2310,Z2310⟩,⟨(R u124 (R Z3102 u122 122) 124),(R Z7135 u74 74),(R u124 (R Z3102 u122 122) 124),(R u124 (R Z3102 u122 122) 124)⟩⟩,⟨⟨Z745,Z4414,Z745,Z745⟩,⟨Z1659,(R Z5502 u91 91),Z1659,Z1659⟩,⟨Z2560,(R Z6670 u64 64),Z2560,Z2560⟩,⟨Z3375,(R Z7256 u64 64),Z3375,Z3375⟩⟩,⟨⟨(R u68 Z1006 68),Z4706,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 (R u103 Z1909 103) 117),Z5816,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u117 Z2737 117),Z6835,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3644,(R Z7551 u64 64),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4059 u15 15),Z7688,(R u68 Z171 68)⟩,⟨(R u86 Z1221 86),Z5206,(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨(R u106 Z2167 106),Z6222,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u57 Z2918 57),(R Z7045 u74 74),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z493,Z4289,(R Z7817 u64 64),Z493⟩,⟨Z1485,Z5382,Z1485,Z1485⟩,⟨Z2347,Z6522,Z2347,Z2347⟩,⟨(R Z3181 u64 64),(R (R Z7166 u64 64) u74 74),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u65 Z843 65),Z4498,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1744,Z5558,Z1744,Z1744⟩,⟨Z2635,(R Z6710 u64 64),Z2635,Z2635⟩,⟨Z3425,(R Z7289 u64 64),Z3425,Z3425⟩⟩,⟨⟨(R u117 (R u86 Z1059 86) 117),(R Z4928 u15 15),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨Z1957,Z5864,Z1957,Z1957⟩,⟨(R u53 Z2754 53),(R Z6882 u64 64),(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3733,Z7580,Z3733,Z3733⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3741,Z7593,(R u1 Z5 1)⟩,⟨(R u117 Z1069 117),(R Z4935 u15 15),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1966,Z5954,Z1966,Z1966⟩,⟨(R u53 Z2761 53),(R Z6890 u74 74),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u1 Z176 1),(R (R Z4064 u15 15) u91 91),(R Z7696 u64 64),(R u1 Z176 1)⟩,⟨(R u57 Z1242 57),(R Z5214 u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R u106 (R Z2187 u74 74) 106) u122 122),Z6258,(R (R u106 (R Z2187 u74 74) 106) u122 122),(R (R u106 (R Z2187 u74 74) 106) u122 122)⟩,⟨(R u57 Z2927 57),(R Z7060 u74 74),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z532,Z4296,(R Z7826 u64 64),Z532⟩,⟨Z1498,Z5391,Z1498,Z1498⟩,⟨(R u48 Z2362 48),Z6534,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R Z3206 u122 122),Z7176,(R Z3206 u122 122),(R Z3206 u122 122)⟩⟩,⟨⟨Z859,Z4508,Z859,Z859⟩,⟨Z1765,Z5565,Z1765,Z1765⟩,⟨Z2649,Z6719,Z2649,Z2649⟩,⟨Z3446,(R Z7319 u64 64),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3794,Z7637,(R u65 Z24 65)⟩,⟨(R u86 Z1122 86),(R (R Z4960 u15 15) u91 91),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R u103 Z2013 103),(R Z6030 u74 74),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u53 Z2819 53),Z6948,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R (R Z250 u8 8) u14 14),(R Z4099 u15 15),(R Z7729 u64 64),(R (R Z250 u8 8) u14 14)⟩,⟨Z1299,Z5252,Z1299,Z1299⟩,⟨Z2224,Z6366,Z2224,Z2224⟩,⟨(R u57 Z2955 57),(R Z7098 u74 74),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u78 Z627 78),(R Z4350 u91 91),(R Z7845 u64 64),(R u78 Z627 78)⟩,⟨(R u32 Z1554 32),(R Z5423 u91 91),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u103 Z2438 103),Z6588,(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨Z3258,Z7217,Z3258,Z3258⟩⟩,⟨⟨Z935,Z4618,Z935,Z935⟩,⟨(R u4 Z1827 4),Z5679,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R Z2692 u60 60),Z6753,(R Z2692 u60 60),(R Z2692 u60 60)⟩,⟨Z3563,(R Z7391 u64 64),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3835,Z7653,(R u68 (R u65 Z62 65) 68)⟩,⟨Z1157,(R Z4998 u15 15),Z1157,Z1157⟩,⟨Z2042,(R Z6126 u74 74),Z2042,Z2042⟩,⟨(R Z2881 u64 64),Z6982,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z321,(R Z4196 u91 91),Z7756,Z321⟩,⟨Z1346,Z5302,Z1346,Z1346⟩,⟨(R u106 Z2270 106),Z6426,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u124 Z3085 124),(R Z7122 u74 74),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u78 Z688 78),Z4388,(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R (R Z1602 u91 91) u96 96),(R Z5480 u91 91),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨(R u48 (R u16 Z2469 16) 48),Z6642,(R u48 (R u16 Z2469 16) 48),(R u48 (R u16 Z2469 16) 48)⟩,⟨Z3337,Z7238,Z3337,Z3337⟩⟩,⟨⟨(R u4 Z978 4),Z4676,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1863 68),Z5792,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2723 53),Z6821,(R u53 Z2723 53),(R u53 Z2723 53)⟩,⟨Z3613,Z7522,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3880,Z7674,(R u68 Z160 68)⟩,⟨Z1180,(R Z5047 u15 15),Z1180,Z1180⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6178,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z2904,Z7025,Z2904,Z2904⟩⟩,⟨⟨(R u1 Z405 1),Z4248,(R Z7786 u64 64),(R u1 Z405 1)⟩,⟨Z1447,Z5334,Z1447,Z1447⟩,⟨Z2321,Z6482,Z2321,Z2321⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7150 u74 74),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z750,Z4420,Z750,Z750⟩,⟨(R u65 Z1698 65),Z5524,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2583,(R Z6686 u64 64),Z2583,Z2583⟩,⟨Z3384,Z7270,Z3384,Z3384⟩⟩,⟨⟨(R u68 Z1015 68),Z4718,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1924,Z5828,Z1924,Z1924⟩,⟨(R u117 Z2742 117),(R Z6847 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3672,(R Z7560 u64 64),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3759,Z7606,(R u1 Z10 1)⟩,⟨(R u86 Z1107 86),(R Z4940 u15 15),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨Z1972,Z5978,Z1972,Z1972⟩,⟨(R u117 (R u86 Z2783 86) 117),(R (R Z6900 u64 64) u74 74),(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4068 u15 15),(R Z7704 u64 64),(R u65 Z202 65)⟩,⟨(R u57 Z1250 57),(R Z5220 u91 91),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2196,Z6272,Z2196,Z2196⟩,⟨(R u121 Z2936 121),(R Z7083 u74 74),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z544 u91 91),Z4308,(R Z7832 u64 64),(R Z544 u91 91)⟩,⟨(R u32 Z1504 32),Z5396,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u78 Z2383 78),Z6544,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨(R Z3232 u64 64),(R Z7187 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z888,Z4512,Z888,Z888⟩,⟨Z1794,Z5576,Z1794,Z1794⟩,⟨Z2661,(R Z6734 u74 74),Z2661,Z2661⟩,⟨Z3493,Z7338,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3800,Z7641,(R u65 Z28 65)⟩,⟨(R u86 Z1126 86),(R (R Z4965 u15 15) u91 91),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨(R u103 Z2020 103),Z6058,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u117 (R u103 Z2835 103) 117),(R Z6970 u64 64),(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨(R u78 Z263 78),(R Z4108 u15 15),Z7737,(R u78 Z263 78)⟩,⟨Z1310,Z5257,Z1310,Z1310⟩,⟨Z2233,Z6386,Z2233,Z2233⟩,⟨(R u57 Z3012 57),(R Z7108 u74 74),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u78 Z632 78),(R Z4356 u91 91),(R Z7851 u64 64),(R u78 Z632 78)⟩,⟨(R u32 Z1560 32),(R Z5429 u91 91),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u103 Z2442 103),Z6602,(R u103 Z2442 103),(R u103 Z2442 103)⟩,⟨Z3263,Z7224,Z3263,Z3263⟩⟩,⟨⟨Z944,Z4628,Z944,Z944⟩,⟨(R u4 Z1834 4),Z5686,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2698,Z6762,Z2698,Z2698⟩,⟨Z3575,Z7491,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3841,Z7657,(R u4 (R u1 Z89 1) 4)⟩,⟨Z1162,(R Z5025 u15 15),Z1162,Z1162⟩,⟨(R u103 Z2059 103),(R Z6138 u74 74),(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2890,(R Z6991 u64 64),Z2890,Z2890⟩⟩,⟨⟨Z328,Z4208,Z7760,Z328⟩,⟨Z1362,Z5308,Z1362,Z1362⟩,⟨(R u124 Z2278 124),Z6442,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u124 Z3095 124),(R (R Z7127 u64 64) u74 74),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R (R u78 (R Z701 u74 74) 78) u80 80),Z4401,(R (R u78 (R Z701 u74 74) 78) u80 80),(R (R u78 (R Z701 u74 74) 78) u80 80)⟩,⟨(R u32 (R u16 Z1612 16) 32),(R Z5486 u91 91),(R u32 (R u16 Z1612 16) 32),(R u32 (R u16 Z1612 16) 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6654,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3352,Z7245,Z3352,Z3352⟩⟩,⟨⟨(R u4 Z986 4),Z4688,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u53 Z1881 53),Z5805,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u53 Z2727 53),Z6826,(R u53 Z2727 53),(R u53 Z2727 53)⟩,⟨Z3619,Z7529,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3884,Z7679,(R u68 Z164 68)⟩,⟨(R u32 Z1200 32),(R Z5056 u15 15),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u121 Z2121 121),Z6198,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2908,(R Z7033 u64 64),Z2908,Z2908⟩⟩,⟨⟨(R u65 Z430 65),(R Z4256 u91 91),(R Z7793 u64 64),(R u65 Z430 65)⟩,⟨Z1470,Z5339,Z1470,Z1470⟩,⟨Z2332,Z6494,Z2332,Z2332⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R Z7157 u64 64) u74 74),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R Z754 u80 80),Z4480,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1718,Z5530,Z1718,Z1718⟩,⟨(R Z2607 u122 122),Z6694,(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3413,(R Z7277 u64 64),Z3413,Z3413⟩⟩,⟨⟨(R u53 Z1038 53),Z4730,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1942,Z5834,Z1942,Z1942⟩,⟨(R u117 Z2747 117),Z6861,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3691,Z7568,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3776,Z7621,(R u1 Z14 1)⟩,⟨(R u86 Z1114 86),(R Z4947 u15 15),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨Z1976,Z6008,Z1976,Z1976⟩,⟨(R u117 Z2787 117),Z6906,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4086 u15 15),Z7718,(R u65 Z212 65)⟩,⟨(R u121 Z1271 121),Z5227,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2210,Z6284,Z2210,Z2210⟩,⟨(R u121 Z2940 121),(R Z7087 u74 74),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4314 u91 91),(R Z7836 u64 64),(R u68 Z592 68)⟩,⟨(R u78 Z1532 78),Z5408,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u106 (R u78 Z2393 78) 106),Z6560,(R u106 (R u78 Z2393 78) 106),(R u106 (R u78 Z2393 78) 106)⟩,⟨Z3237,Z7206,Z3237,Z3237⟩⟩,⟨⟨(R u86 Z897 86),Z4600,(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R u103 Z1802 103),Z5582,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2666,(R Z6740 u74 74),Z2666,Z2666⟩,⟨Z3505,(R Z7352 u64 64),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3823,Z7645,(R u65 Z32 65)⟩,⟨Z1130,(R Z4973 u15 15),Z1130,Z1130⟩,⟨(R u103 Z2024 103),Z6078,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u117 Z2845 117),Z6974,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u86 (R u78 Z274 78) 86),(R Z4116 u15 15),Z7742,(R u86 (R u78 Z274 78) 86)⟩,⟨Z1315,Z5284,Z1315,Z1315⟩,⟨Z2237,Z6402,Z2237,Z2237⟩,⟨(R u124 (R u121 Z3026 121) 124),(R Z7113 u74 74),(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨Z637,(R Z4364 u91 91),Z637,Z637⟩,⟨Z1568,(R Z5448 u91 91),Z1568,Z1568⟩,⟨Z2446,Z6618,Z2446,Z2446⟩,⟨(R u124 Z3301 124),Z7229,(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩,⟨⟨(R Z964 u91 91),Z4641,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u68 Z1848 68),Z5698,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2705,Z6804,Z2705,Z2705⟩,⟨Z3585,Z7501,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3868,Z7661,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1166,(R Z5031 u15 15),Z1166,Z1166⟩,⟨Z2072,(R Z6149 u74 74),Z2072,Z2072⟩,⟨Z2895,Z6999,Z2895,Z2895⟩⟩,⟨⟨(R u68 Z372 68),Z4230,Z7764,(R u68 Z372 68)⟩,⟨Z1394,(R Z5319 u91 91),Z1394,Z1394⟩,⟨Z2299,Z6454,Z2299,Z2299⟩,⟨(R u124 (R Z3099 u122 122) 124),(R Z7132 u74 74),(R u124 (R Z3099 u122 122) 124),(R u124 (R Z3099 u122 122) 124)⟩⟩,⟨⟨Z742,Z4406,Z742,Z742⟩,⟨(R u32 (R u16 Z1620 16) 32),(R Z5498 u91 91),(R u32 (R u16 Z1620 16) 32),(R u32 (R u16 Z1620 16) 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6662,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3359,Z7251,Z3359,Z3359⟩⟩,⟨⟨(R u68 Z999 68),Z4702,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1903 117),Z5810,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2732 53),Z6830,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3637,Z7540,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4056 u15 15),(R Z7684 u64 64),(R u68 Z168 68)⟩,⟨(R u86 Z1212 86),Z5200,(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨(R u121 Z2128 121),Z6212,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2914 57),(R Z7041 u74 74),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R (R (R Z462 u12 12) u14 14) u42 42),Z4268,Z7803,(R (R (R Z462 u12 12) u14 14) u42 42)⟩,⟨Z1475,Z5359,Z1475,Z1475⟩,⟨Z2344,Z6510,Z2344,Z2344⟩,⟨Z3176,(R Z7161 u74 74),Z3176,Z3176⟩⟩,⟨⟨Z811,Z4492,Z811,Z811⟩,⟨(R Z1738 u42 42),Z5554,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2613,Z6702,Z2613,Z2613⟩,⟨Z3420,(R Z7282 u64 64),Z3420,Z3420⟩⟩,⟨⟨(R u117 (R u86 Z1053 86) 117),(R (R Z4922 u15 15) u91 91),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨Z1949,Z5858,Z1949,Z1949⟩,⟨(R u117 Z2751 117),Z6876,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3726,(R Z7577 u64 64),Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3786,(R Z7631 u64 64),(R u1 Z18 1)⟩,⟨(R u86 Z1118 86),(R (R Z4952 u15 15) u91 91),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨(R u103 Z2008 103),Z6020,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u53 Z2807 53),Z6914,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4091 u15 15),(R Z7722 u64 64),(R u65 Z219 65)⟩,⟨Z1288,Z5233,Z1288,Z1288⟩,⟨Z2220,Z6350,Z2220,Z2220⟩,⟨(R u121 Z2944 121),(R (R Z7094 u64 64) u74 74),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z619,(R Z4334 u91 91),(R Z7841 u64 64),Z619⟩,⟨(R u86 Z1544 86),Z5414,(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨(R u48 Z2404 48),(R Z6568 u64 64),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3246,Z7212,Z3246,Z3246⟩⟩,⟨⟨(R u86 Z908 86),Z4608,(R u86 Z908 86),(R u86 Z908 86)⟩,⟨Z1815,Z5674,Z1815,Z1815⟩,⟨Z2678,(R Z6746 u74 74),Z2678,Z2678⟩,⟨Z3540,(R Z7369 u64 64),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3829,Z7649,(R u4 (R u1 Z36 1) 4)⟩,⟨Z1151,(R Z4978 u15 15),Z1151,Z1151⟩,⟨(R u103 Z2028 103),(R Z6098 u64 64),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2859,Z6978,Z2859,Z2859⟩⟩,⟨⟨(R (R (R Z306 u8 8) u15 15) u39 39),(R Z4120 u15 15),Z7752,(R (R (R Z306 u8 8) u15 15) u39 39)⟩,⟨(R (R Z1337 u74 74) u122 122),Z5291,(R (R Z1337 u74 74) u122 122),(R (R Z1337 u74 74) u122 122)⟩,⟨Z2241,Z6414,Z2241,Z2241⟩,⟨(R u121 Z3037 121),(R (R Z7117 u64 64) u74 74),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z641,(R Z4368 u91 91),Z641,Z641⟩,⟨Z1595,(R Z5473 u91 91),Z1595,Z1595⟩,⟨(R u48 Z2459 48),(R Z6628 u64 64),(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3325,Z7234,Z3325,Z3325⟩⟩,⟨⟨(R Z969 u91 91),Z4646,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u68 Z1857 68),Z5704,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u124 Z2710 124),Z6816,(R u124 Z2710 124),(R u124 Z2710 124)⟩,⟨Z3593,Z7510,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3876,Z7667,(R u4 Z146 4)⟩,⟨Z1176,(R Z5042 u15 15),Z1176,Z1176⟩,⟨(R u57 Z2097 57),(R Z6160 u74 74),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z2900,Z7014,Z2900,Z2900⟩⟩,⟨⟨Z387,Z4239,Z7778,Z387⟩,⟨(R (R Z1418 u12 12) u60 60),(R Z5326 u91 91),(R (R Z1418 u12 12) u60 60),(R (R Z1418 u12 12) u60 60)⟩,⟨Z2316,Z6462,Z2316,Z2316⟩,⟨(R u124 (R Z3104 u122 122) 124),(R (R Z7136 u64 64) u74 74),(R u124 (R Z3104 u122 122) 124),(R u124 (R Z3104 u122 122) 124)⟩⟩,⟨⟨Z746,Z4416,Z746,Z746⟩,⟨(R u1 Z1663 1),(R Z5504 u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2575,(R Z6672 u64 64),Z2575,Z2575⟩,⟨Z3376,Z7261,Z3376,Z3376⟩⟩,⟨⟨(R u68 Z1008 68),Z4707,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 (R u103 Z1911 103) 117),Z5823,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u117 Z2738 117),Z6837,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3645,Z7552,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4060 u15 15),Z7691,(R u68 Z172 68)⟩,⟨(R u86 Z1224 86),Z5207,(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨(R u106 Z2173 106),Z6224,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u57 Z2920 57),(R Z7047 u74 74),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R (R Z514 u12 12) u15 15),Z4290,Z7818,(R (R Z514 u12 12) u15 15)⟩,⟨Z1487,Z5384,Z1487,Z1487⟩,⟨Z2348,Z6524,Z2348,Z2348⟩,⟨(R Z3182 u64 64),(R (R Z7169 u64 64) u74 74),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u65 Z845 65),Z4499,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u106 Z1746 106),Z5560,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2639,(R Z6712 u64 64),Z2639,Z2639⟩,⟨Z3427,Z7290,Z3427,Z3427⟩⟩,⟨⟨(R u117 Z1062 117),(R Z4929 u15 15),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1961,Z5865,Z1961,Z1961⟩,⟨(R u53 Z2755 53),(R Z6883 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3735,Z7582,Z3735,Z3735⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3753,(R Z7596 u64 64),(R u1 Z7 1)⟩,⟨(R u86 Z1103 86),(R Z4936 u15 15),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨Z1968,(R Z5958 u74 74),Z1968,Z1968⟩,⟨(R u117 Z2780 117),(R Z6891 u74 74),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4065 u15 15),Z7699,(R u1 Z180 1)⟩,⟨(R u57 Z1244 57),(R Z5216 u91 91),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R u106 (R Z2188 u74 74) 106) u122 122),Z6262,(R (R u106 (R Z2188 u74 74) 106) u122 122),(R (R u106 (R Z2188 u74 74) 106) u122 122)⟩,⟨(R u57 Z2928 57),(R Z7062 u74 74),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z540 u91 91),Z4298,Z7827,(R Z540 u91 91)⟩,⟨Z1499,Z5392,Z1499,Z1499⟩,⟨(R u106 Z2379 106),Z6536,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨(R Z3207 u122 122),Z7177,(R Z3207 u122 122),(R Z3207 u122 122)⟩⟩,⟨⟨Z864,Z4509,Z864,Z864⟩,⟨(R Z1787 u39 39),Z5572,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2658,Z6720,Z2658,Z2658⟩,⟨Z3488,Z7332,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3795,Z7638,(R u65 Z25 65)⟩,⟨(R u86 Z1123 86),(R (R Z4961 u15 15) u91 91),(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨(R u103 Z2014 103),Z6034,(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨(R u53 Z2821 53),Z6957,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R (R (R Z254 u8 8) u14 14) u22 22),(R Z4100 u15 15),Z7730,(R (R (R Z254 u8 8) u14 14) u22 22)⟩,⟨Z1300,Z5253,Z1300,Z1300⟩,⟨Z2226,Z6370,Z2226,Z2226⟩,⟨Z2999,(R Z7101 u74 74),Z2999,Z2999⟩⟩,⟨⟨(R u78 Z628 78),(R Z4352 u91 91),(R Z7847 u64 64),(R u78 Z628 78)⟩,⟨(R u32 Z1555 32),(R Z5425 u91 91),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2439,Z6594,Z2439,Z2439⟩,⟨Z3259,Z7219,Z3259,Z3259⟩⟩,⟨⟨Z938,Z4619,Z938,Z938⟩,⟨(R u4 Z1828 4),Z5681,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2693,Z6756,Z2693,Z2693⟩,⟨Z3566,(R Z7394 u64 64),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3837,Z7654,(R u68 (R u65 Z64 65) 68)⟩,⟨Z1158,(R Z5000 u15 15),Z1158,Z1158⟩,⟨(R u48 Z2044 48),(R Z6130 u74 74),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z2883 u64 64),Z6984,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u103 Z322 103),Z4198,Z7757,(R u103 Z322 103)⟩,⟨Z1347,Z5303,Z1347,Z1347⟩,⟨(R u124 (R u106 Z2271 106) 124),Z6430,(R u124 (R u106 Z2271 106) 124),(R u124 (R u106 Z2271 106) 124)⟩,⟨(R u124 Z3086 124),(R Z7123 u74 74),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u78 Z698 78),Z4392,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R Z1603 u96 96),(R Z5482 u91 91),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u48 (R u16 Z2472 16) 48),Z6646,(R u48 (R u16 Z2472 16) 48),(R u48 (R u16 Z2472 16) 48)⟩,⟨Z3339,Z7240,Z3339,Z3339⟩⟩,⟨⟨(R u4 Z980 4),Z4678,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1864 68),Z5794,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2724 53),Z6823,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3614,Z7523,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3881,Z7675,(R u68 Z161 68)⟩,⟨Z1181,(R Z5049 u15 15),Z1181,Z1181⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6182,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z2905,(R Z7026 u64 64),Z2905,Z2905⟩⟩,⟨⟨(R u65 Z424 65),Z4250,Z7787,(R u65 Z424 65)⟩,⟨Z1450,Z5335,Z1450,Z1450⟩,⟨Z2325,Z6486,Z2325,Z2325⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7151 u64 64) u74 74),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z751,Z4477,Z751,Z751⟩,⟨(R u65 Z1700 65),Z5526,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2585,(R Z6688 u64 64),Z2585,Z2585⟩,⟨Z3385,(R Z7271 u64 64),Z3385,Z3385⟩⟩,⟨⟨(R u68 Z1016 68),Z4719,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1928,Z5830,Z1928,Z1928⟩,⟨(R u117 Z2743 117),Z6852,(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3675,Z7562,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3761,(R Z7611 u64 64),(R u1 Z11 1)⟩,⟨(R u86 Z1108 86),(R Z4943 u15 15),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z1973,Z5982,Z1973,Z1973⟩,⟨(R u117 Z2784 117),Z6903,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4074 u15 15),Z7706,(R u65 Z206 65)⟩,⟨(R u57 Z1251 57),(R Z5221 u91 91),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2198,Z6274,Z2198,Z2198⟩,⟨(R u121 Z2937 121),(R Z7084 u74 74),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z545 u91 91),Z4309,Z7833,(R Z545 u91 91)⟩,⟨Z1507,Z5404,Z1507,Z1507⟩,⟨(R u78 Z2384 78),Z6546,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨(R Z3233 u64 64),Z7203,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z889 u22 22),Z4590,(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R u103 Z1796 103),Z5577,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2662,(R Z6736 u74 74),Z2662,Z2662⟩,⟨Z3495,Z7341,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3801,(R Z7642 u64 64),(R u65 Z29 65)⟩,⟨(R u86 Z1127 86),(R Z4967 u15 15),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨(R u103 Z2021 103),Z6062,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u117 Z2836 117),Z6971,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u86 Z264 86),(R Z4113 u15 15),Z7738,(R u86 Z264 86)⟩,⟨Z1311,Z5277,Z1311,Z1311⟩,⟨Z2234,Z6394,Z2234,Z2234⟩,⟨(R u57 Z3013 57),(R Z7109 u74 74),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u78 Z633 78),(R Z4361 u91 91),(R Z7852 u64 64),(R u78 Z633 78)⟩,⟨(R u32 Z1562 32),(R Z5430 u91 91),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2443,Z6606,Z2443,Z2443⟩,⟨(R u124 Z3291 124),(R Z7226 u64 64),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨Z947,Z4632,Z947,Z947⟩,⟨(R u4 Z1836 4),Z5694,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u124 Z2700 124),Z6767,(R u124 Z2700 124),(R u124 Z2700 124)⟩,⟨Z3577,Z7492,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3854,Z7658,(R u4 (R u1 Z90 1) 4)⟩,⟨Z1163,(R Z5027 u15 15),Z1163,Z1163⟩,⟨(R u103 Z2060 103),(R Z6142 u74 74),(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨Z2892,Z6992,Z2892,Z2892⟩⟩,⟨⟨(R u68 Z361 68),Z4218,Z7761,(R u68 Z361 68)⟩,⟨Z1363,Z5312,Z1363,Z1363⟩,⟨(R u124 (R u106 Z2282 106) 124),(R Z6446 u64 64),(R u124 (R u106 Z2282 106) 124),(R u124 (R u106 Z2282 106) 124)⟩,⟨(R u124 Z3096 124),(R Z7128 u74 74),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R (R u78 Z702 78) u80 80),Z4402,(R (R u78 Z702 78) u80 80),(R (R u78 Z702 78) u80 80)⟩,⟨(R u32 (R u16 Z1614 16) 32),(R Z5487 u91 91),(R u32 (R u16 Z1614 16) 32),(R u32 (R u16 Z1614 16) 32)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6656,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3353,Z7246,Z3353,Z3353⟩⟩,⟨⟨(R u4 Z987 4),Z4690,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u53 Z1888 53),Z5806,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2728 53),Z6827,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3620,(R Z7530 u64 64),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3885,Z7680,(R u68 Z165 68)⟩,⟨(R (R Z1205 u8 8) u22 22),(R Z5193 u91 91),(R (R Z1205 u8 8) u22 22),(R (R Z1205 u8 8) u22 22)⟩,⟨(R u121 Z2123 121),Z6202,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2909,(R Z7035 u64 64),Z2909,Z2909⟩⟩,⟨⟨(R u65 Z431 65),Z4258,(R Z7795 u64 64),(R u65 Z431 65)⟩,⟨Z1471,Z5354,Z1471,Z1471⟩,⟨Z2334,Z6498,Z2334,Z2334⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7158 u74 74),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R Z755 u80 80),Z4482,(R Z755 u80 80),(R Z755 u80 80)⟩,⟨(R Z1734 u42 42),Z5531,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R Z2608 u122 122),(R Z6697 u64 64),(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3415,Z7279,Z3415,Z3415⟩⟩,⟨⟨(R u53 Z1039 53),Z4731,(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z1945,Z5837,Z1945,Z1945⟩,⟨(R u117 Z2748 117),(R Z6862 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3692,Z7572,Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3778,(R Z7626 u64 64),(R u1 Z15 1)⟩,⟨(R u86 Z1115 86),(R Z4948 u15 15),(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨(R u103 Z2004 103),Z6010,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u117 (R u86 Z2788 86) 117),Z6909,(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4088 u15 15),Z7719,(R u65 Z213 65)⟩,⟨(R u121 Z1279 121),Z5229,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2215,Z6286,Z2215,Z2215⟩,⟨(R u121 Z2941 121),(R Z7089 u74 74),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R (R Z595 u74 74) u80 80),(R Z4316 u91 91),Z7837,(R (R Z595 u74 74) u80 80)⟩,⟨(R u86 (R u78 Z1534 78) 86),Z5410,(R u86 (R u78 Z1534 78) 86),(R u86 (R u78 Z1534 78) 86)⟩,⟨(R u78 Z2394 78),Z6562,(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨Z3243,Z7207,Z3243,Z3243⟩⟩,⟨⟨Z899,Z4604,Z899,Z899⟩,⟨(R u103 Z1803 103),Z5583,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2667,(R Z6741 u74 74),Z2667,Z2667⟩,⟨Z3506,Z7353,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3826,Z7646,(R u65 Z33 65)⟩,⟨Z1135,(R Z4974 u15 15),Z1135,Z1135⟩,⟨(R u103 Z2025 103),Z6086,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u117 (R u103 Z2846 103) 117),Z6975,(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨Z281,(R Z4117 u15 15),Z7746,Z281⟩,⟨Z1316,Z5287,Z1316,Z1316⟩,⟨Z2238,Z6406,Z2238,Z2238⟩,⟨(R u124 (R u121 Z3027 121) 124),(R Z7114 u74 74),(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨Z638,(R Z4365 u91 91),Z638,Z638⟩,⟨Z1571,(R Z5450 u91 91),Z1571,Z1571⟩,⟨(R u103 Z2447 103),Z6620,(R u103 Z2447 103),(R u103 Z2447 103)⟩,⟨(R (R Z3314 u96 96) u112 112),Z7230,(R (R Z3314 u96 96) u112 112),(R (R Z3314 u96 96) u112 112)⟩⟩,⟨⟨Z966,Z4642,Z966,Z966⟩,⟨(R u68 Z1851 68),Z5700,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u124 Z2706 124),(R Z6805 u64 64),(R u124 Z2706 124),(R u124 Z2706 124)⟩,⟨Z3586,Z7502,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3873,Z7662,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1167,(R Z5032 u15 15),Z1167,Z1167⟩,⟨(R Z2082 u112 112),(R Z6150 u74 74),(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨Z2896,(R Z7000 u64 64),Z2896,Z2896⟩⟩,⟨⟨(R u68 Z373 68),Z4234,(R Z7765 u64 64),(R u68 Z373 68)⟩,⟨(R u32 Z1395 32),(R Z5321 u91 91),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2302,Z6456,Z2302,Z2302⟩,⟨(R u124 (R Z3100 u122 122) 124),(R Z7133 u74 74),(R u124 (R Z3100 u122 122) 124),(R u124 (R Z3100 u122 122) 124)⟩⟩,⟨⟨Z743,Z4407,Z743,Z743⟩,⟨(R u32 (R u16 Z1623 16) 32),(R Z5499 u91 91),(R u32 (R u16 Z1623 16) 32),(R u32 (R u16 Z1623 16) 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6664,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3372,Z7253,Z3372,Z3372⟩⟩,⟨⟨(R u68 Z1002 68),Z4704,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1905 117),Z5812,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2735 53),Z6831,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3641,(R Z7545 u64 64),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4057 u15 15),(R Z7686 u64 64),(R u68 Z169 68)⟩,⟨Z1215,Z5202,Z1215,Z1215⟩,⟨(R u106 Z2163 106),Z6214,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u57 Z2916 57),(R Z7042 u74 74),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R (R Z465 u14 14) u42 42),Z4282,Z7806,(R (R Z465 u14 14) u42 42)⟩,⟨Z1476,Z5361,Z1476,Z1476⟩,⟨Z2345,Z6512,Z2345,Z2345⟩,⟨(R Z3179 u64 64),(R (R Z7162 u64 64) u74 74),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u1 Z814 1),Z4494,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u106 Z1740 106),Z5555,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2623,(R Z6706 u64 64),Z2623,Z2623⟩,⟨Z3422,(R Z7286 u64 64),Z3422,Z3422⟩⟩,⟨⟨(R u117 (R u86 Z1056 86) 117),(R Z4923 u15 15),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨Z1951,Z5859,Z1951,Z1951⟩,⟨(R u117 Z2752 117),(R Z6877 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3729,Z7578,Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3787,Z7633,(R u65 Z20 65)⟩,⟨(R u86 Z1119 86),(R (R Z4954 u15 15) u91 91),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨(R u103 Z2010 103),Z6022,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u53 Z2808 53),(R Z6916 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z225,(R Z4092 u15 15),Z7724,Z225⟩,⟨Z1290,Z5234,Z1290,Z1290⟩,⟨Z2221,Z6354,Z2221,Z2221⟩,⟨(R (R u121 Z2945 121) u122 122),(R Z7095 u74 74),(R (R u121 Z2945 121) u122 122),(R (R u121 Z2945 121) u122 122)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R Z4338 u91 91),(R Z7842 u64 64),(R (R Z620 u14 14) u15 15)⟩,⟨(R u78 Z1545 78),Z5417,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u48 Z2407 48),Z6570,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3247,Z7213,Z3247,Z3247⟩⟩,⟨⟨Z914,Z4614,Z914,Z914⟩,⟨Z1818,Z5675,Z1818,Z1818⟩,⟨Z2679,(R (R Z6747 u64 64) u74 74),Z2679,Z2679⟩,⟨Z3547,Z7386,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3830,Z7650,(R u4 (R u1 Z37 1) 4)⟩,⟨Z1152,(R Z4993 u15 15),Z1152,Z1152⟩,⟨(R u103 Z2029 103),(R Z6100 u64 64),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2866,Z6979,Z2866,Z2866⟩⟩,⟨⟨Z315,Z4190,(R Z7753 u64 64),Z315⟩,⟨(R (R Z1338 u74 74) u122 122),Z5298,(R (R Z1338 u74 74) u122 122),(R (R Z1338 u74 74) u122 122)⟩,⟨Z2242,Z6416,Z2242,Z2242⟩,⟨(R u121 Z3039 121),(R Z7118 u74 74),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z651,Z4374,Z651,Z651⟩,⟨Z1599,(R Z5476 u91 91),Z1599,Z1599⟩,⟨(R u48 (R u16 Z2461 16) 48),Z6630,(R u48 (R u16 Z2461 16) 48),(R u48 (R u16 Z2461 16) 48)⟩,⟨Z3327,Z7235,Z3327,Z3327⟩⟩,⟨⟨Z970,Z4647,Z970,Z970⟩,⟨(R u68 Z1859 68),Z5707,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2715,Z6818,Z2715,Z2715⟩,⟨Z3594,(R Z7511 u64 64),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3877,Z7671,(R u4 Z157 4)⟩,⟨Z1177,(R Z5043 u15 15),Z1177,Z1177⟩,⟨(R u57 Z2099 57),(R Z6162 u74 74),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z2901,(R Z7015 u64 64),Z2901,Z2901⟩⟩,⟨⟨(R u1 Z389 1),Z4240,(R Z7781 u64 64),(R u1 Z389 1)⟩,⟨(R u124 Z1435 124),Z5328,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2318,Z6466,Z2318,Z2318⟩,⟨Z3105,(R Z7141 u74 74),Z3105,Z3105⟩⟩,⟨⟨Z747,Z4417,Z747,Z747⟩,⟨(R u1 Z1674 1),(R Z5505 u91 91),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2576,Z6678,Z2576,Z2576⟩,⟨Z3378,(R Z7264 u64 64),Z3378,Z3378⟩⟩,⟨⟨(R u68 Z1010 68),Z4708,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 (R u103 Z1913 103) 117),Z5824,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u117 Z2739 117),(R Z6838 u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3647,Z7554,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4061 u15 15) u91 91),Z7693,(R u68 Z173 68)⟩,⟨(R Z1233 u96 96),(R Z5208 u91 91),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R (R u106 Z2183 106) u122 122),Z6226,(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,⟨(R u57 Z2921 57),(R Z7049 u74 74),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R (R Z515 u12 12) u15 15),Z4291,Z7819,(R (R Z515 u12 12) u15 15)⟩,⟨Z1495,Z5386,Z1495,Z1495⟩,⟨(R u48 Z2350 48),Z6526,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3183,(R (R Z7171 u64 64) u74 74),Z3183,Z3183⟩⟩,⟨⟨(R u65 Z849 65),Z4505,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u106 Z1749 106),Z5561,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2646,(R Z6713 u74 74),Z2646,Z2646⟩,⟨Z3428,(R Z7291 u64 64),Z3428,Z3428⟩⟩,⟨⟨(R u117 Z1064 117),(R Z4931 u15 15),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1963,Z5868,Z1963,Z1963⟩,⟨(R u53 Z2756 53),(R Z6884 u74 74),(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3737,Z7586,Z3737,Z3737⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3756,Z7597,(R u1 Z8 1)⟩,⟨(R u86 Z1104 86),(R (R Z4937 u15 15) u91 91),(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨Z1969,Z5962,Z1969,Z1969⟩,⟨(R u117 Z2781 117),(R Z6897 u74 74),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4066 u15 15),Z7700,(R u1 Z186 1)⟩,⟨(R u57 Z1245 57),(R Z5217 u91 91),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2189,Z6266,Z2189,Z2189⟩,⟨(R u57 Z2929 57),(R Z7066 u74 74),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z541,Z4300,(R Z7829 u64 64),Z541⟩,⟨Z1500,Z5393,Z1500,Z1500⟩,⟨(R u106 Z2380 106),Z6538,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R Z3209 u122 122),Z7180,(R Z3209 u122 122),(R Z3209 u122 122)⟩⟩,⟨⟨(R Z885 u22 22),Z4510,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R Z1788 u39 39),Z5573,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2659,(R Z6731 u74 74),Z2659,Z2659⟩,⟨Z3489,Z7333,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3797,Z7639,(R u65 Z26 65)⟩,⟨(R u86 Z1124 86),(R (R Z4962 u15 15) u91 91),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨(R u103 Z2016 103),Z6050,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u117 Z2833 117),(R Z6958 u64 64),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u78 Z256 78),(R Z4104 u15 15),Z7735,(R u78 Z256 78)⟩,⟨Z1302,Z5254,Z1302,Z1302⟩,⟨Z2230,Z6374,Z2230,Z2230⟩,⟨(R u57 Z3010 57),(R (R Z7106 u64 64) u74 74),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u78 Z629 78),(R Z4354 u91 91),(R Z7848 u64 64),(R u78 Z629 78)⟩,⟨(R u32 Z1557 32),(R Z5426 u91 91),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2440,(R Z6598 u64 64),Z2440,Z2440⟩,⟨Z3260,Z7220,Z3260,Z3260⟩⟩,⟨⟨Z940,Z4620,Z940,Z940⟩,⟨(R u4 Z1831 4),Z5683,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u124 Z2694 124),Z6758,(R u124 Z2694 124),(R u124 Z2694 124)⟩,⟨Z3570,(R Z7397 u64 64),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3839,Z7655,(R u68 (R u65 Z65 65) 68)⟩,⟨Z1160,(R Z5001 u15 15),Z1160,Z1160⟩,⟨(R u48 Z2047 48),(R Z6134 u74 74),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R Z2884 u64 64),Z6986,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u103 Z323 103),Z4200,(R Z7758 u64 64),(R u103 Z323 103)⟩,⟨Z1349,Z5305,Z1349,Z1349⟩,⟨(R u106 Z2272 106),Z6434,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u124 Z3087 124),(R Z7124 u74 74),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R (R u78 (R Z699 u74 74) 78) u80 80),Z4398,(R (R u78 (R Z699 u74 74) 78) u80 80),(R (R u78 (R Z699 u74 74) 78) u80 80)⟩,⟨(R (R Z1604 u91 91) u96 96),(R Z5483 u91 91),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨(R (R u48 Z2475 48) u64 64),(R Z6650 u64 64),(R (R u48 Z2475 48) u64 64),(R (R u48 Z2475 48) u64 64)⟩,⟨Z3341,Z7242,Z3341,Z3341⟩⟩,⟨⟨(R u4 Z982 4),Z4679,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1871,Z5795,Z1871,Z1871⟩,⟨(R u53 Z2725 53),Z6824,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3615,Z7525,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3882,Z7676,(R u68 Z162 68)⟩,⟨Z1182,(R Z5052 u15 15),Z1182,Z1182⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6190,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z2906,(R Z7030 u64 64),Z2906,Z2906⟩⟩,⟨⟨(R u65 Z427 65),Z4252,(R Z7790 u64 64),(R u65 Z427 65)⟩,⟨Z1452,Z5336,Z1452,Z1452⟩,⟨Z2328,(R Z6490 u64 64),Z2328,Z2328⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7152 u74 74),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R Z752 u80 80),Z4478,(R Z752 u80 80),(R Z752 u80 80)⟩,⟨Z1706,Z5527,Z1706,Z1706⟩,⟨Z2598,Z6690,Z2598,Z2598⟩,⟨Z3386,Z7272,Z3386,Z3386⟩⟩,⟨⟨Z1023,Z4720,Z1023,Z1023⟩,⟨Z1937,Z5831,Z1937,Z1937⟩,⟨(R u117 Z2744 117),(R Z6855 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3677,(R Z7566 u64 64),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3762,(R Z7617 u64 64),(R u1 Z12 1)⟩,⟨(R u86 Z1110 86),(R Z4944 u15 15),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z1974,Z5998,Z1974,Z1974⟩,⟨(R u117 Z2785 117),Z6904,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4075 u15 15),Z7710,(R u65 Z207 65)⟩,⟨(R u121 Z1268 121),Z5223,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2204,Z6278,Z2204,Z2204⟩,⟨(R u121 Z2938 121),(R Z7085 u74 74),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z580 68),Z4310,Z7834,(R u68 Z580 68)⟩,⟨(R u32 Z1513 32),Z5406,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u106 Z2391 106),Z6548,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R Z3234 u64 64),Z7204,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z890 u22 22),Z4592,(R Z890 u22 22),(R Z890 u22 22)⟩,⟨(R u103 Z1797 103),Z5579,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2663,(R Z6737 u74 74),Z2663,Z2663⟩,⟨Z3498,(R Z7342 u64 64),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3803,Z7643,(R u65 Z30 65)⟩,⟨(R u86 Z1128 86),(R Z4970 u15 15),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨(R u103 Z2022 103),Z6070,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u117 Z2843 117),Z6972,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u86 (R u78 Z268 78) 86),(R Z4114 u15 15),Z7739,(R u86 (R u78 Z268 78) 86)⟩,⟨Z1313,Z5281,Z1313,Z1313⟩,⟨Z2235,(R Z6398 u64 64),Z2235,Z2235⟩,⟨(R u57 Z3014 57),(R Z7110 u74 74),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u78 Z634 78),(R Z4362 u91 91),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1564,(R Z5445 u91 91),Z1564,Z1564⟩,⟨(R u103 Z2444 103),Z6610,(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨Z3292,Z7227,Z3292,Z3292⟩⟩,⟨⟨Z950,Z4634,Z950,Z950⟩,⟨(R u4 Z1837 4),Z5696,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u124 Z2701 124),Z6795,(R u124 Z2701 124),(R u124 Z2701 124)⟩,⟨Z3579,Z7495,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3861,(R Z7659 u64 64),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1164,(R Z5028 u15 15),Z1164,Z1164⟩,⟨(R u103 Z2062 103),(R Z6146 u74 74),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2893,Z6996,Z2893,Z2893⟩⟩,⟨⟨(R u68 Z366 68),Z4222,(R Z7762 u64 64),(R u68 Z366 68)⟩,⟨Z1364,(R Z5313 u91 91),Z1364,Z1364⟩,⟨(R u124 (R u106 Z2284 106) 124),(R Z6448 u64 64),(R u124 (R u106 Z2284 106) 124),(R u124 (R u106 Z2284 106) 124)⟩,⟨(R u124 Z3097 124),(R Z7129 u74 74),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R u78 (R Z703 u74 74) 78),Z4403,(R u78 (R Z703 u74 74) 78),(R u78 (R Z703 u74 74) 78)⟩,⟨(R u32 Z1617 32),(R Z5495 u91 91),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6658,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3355,(R Z7247 u64 64),Z3355,Z3355⟩⟩,⟨⟨(R u4 Z989 4),Z4692,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u53 Z1891 53),Z5807,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2729 53),(R Z6828 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3633,Z7535,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3886,(R Z7681 u64 64),(R u68 Z166 68)⟩,⟨(R u86 Z1209 86),Z5194,(R u86 Z1209 86),(R u86 Z1209 86)⟩,⟨(R u121 Z2125 121),Z6206,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2910,(R Z7036 u64 64),Z2910,Z2910⟩⟩,⟨⟨(R Z436 u74 74),Z4260,(R Z7796 u64 64),(R Z436 u74 74)⟩,⟨Z1472,Z5355,Z1472,Z1472⟩,⟨Z2336,Z6502,Z2336,Z2336⟩,⟨Z3158,(R Z7159 u74 74),Z3158,Z3158⟩⟩,⟨⟨(R Z756 u80 80),Z4484,(R Z756 u80 80),(R Z756 u80 80)⟩,⟨Z1735,Z5551,Z1735,Z1735⟩,⟨(R Z2610 u122 122),(R Z6698 u64 64),(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3417,Z7280,Z3417,Z3417⟩⟩,⟨⟨(R u53 Z1041 53),Z4732,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1947,Z5853,Z1947,Z1947⟩,⟨(R u117 Z2749 117),Z6872,(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3718,Z7573,Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3780,Z7627,(R u1 Z16 1)⟩,⟨(R u86 Z1116 86),(R Z4950 u15 15),(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨(R u103 Z2005 103),Z6014,(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R u117 (R u86 Z2789 86) 117),Z6911,(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4089 u15 15),Z7720,(R u65 Z214 65)⟩,⟨(R u121 Z1280 121),Z5230,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2216,(R Z6290 u64 64),Z2216,Z2216⟩,⟨(R u121 Z2942 121),(R Z7091 u74 74),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z599,(R Z4322 u91 91),Z7838,Z599⟩,⟨(R u78 Z1536 78),Z5411,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2401,Z6564,Z2401,Z2401⟩,⟨Z3244,Z7209,Z3244,Z3244⟩⟩,⟨⟨(R u86 Z901 86),Z4606,(R u86 Z901 86),(R u86 Z901 86)⟩,⟨Z1805,Z5586,Z1805,Z1805⟩,⟨Z2669,(R Z6742 u74 74),Z2669,Z2669⟩,⟨Z3536,Z7358,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3827,Z7647,(R u65 Z34 65)⟩,⟨Z1136,(R Z4975 u15 15),Z1136,Z1136⟩,⟨(R u103 Z2026 103),Z6090,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u117 Z2847 117),Z6976,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R (R (R Z303 u8 8) u15 15) u39 39),(R Z4118 u15 15),(R Z7747 u64 64),(R (R (R Z303 u8 8) u15 15) u39 39)⟩,⟨Z1325,Z5288,Z1325,Z1325⟩,⟨Z2239,Z6410,Z2239,Z2239⟩,⟨(R u124 (R u121 Z3028 121) 124),(R Z7115 u74 74),(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨Z639,(R Z4366 u91 91),Z639,Z639⟩,⟨Z1593,(R Z5452 u91 91),Z1593,Z1593⟩,⟨(R Z2450 u112 112),Z6622,(R Z2450 u112 112),(R Z2450 u112 112)⟩,⟨Z3317,Z7231,Z3317,Z3317⟩⟩,⟨⟨(R Z967 u91 91),Z4643,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u68 Z1853 68),Z5701,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u124 Z2707 124),Z6806,(R u124 Z2707 124),(R u124 Z2707 124)⟩,⟨Z3589,Z7506,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3874,Z7665,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1169,(R Z5034 u15 15),Z1169,Z1169⟩,⟨Z2083,(R Z6154 u74 74),Z2083,Z2083⟩,⟨Z2898,Z7005,Z2898,Z2898⟩⟩,⟨⟨(R u68 Z379 68),Z4236,(R Z7767 u64 64),(R u68 Z379 68)⟩,⟨Z1396,(R Z5323 u91 91),Z1396,Z1396⟩,⟨Z2308,Z6458,Z2308,Z2308⟩,⟨(R u124 (R Z3101 u122 122) 124),(R Z7134 u74 74),(R u124 (R Z3101 u122 122) 124),(R u124 (R Z3101 u122 122) 124)⟩⟩,⟨⟨Z744,Z4408,Z744,Z744⟩,⟨(R (R u32 Z1628 32) u64 64),(R Z5501 u91 91),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6666,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3373,Z7255,Z3373,Z3373⟩⟩,⟨⟨(R u68 Z1004 68),Z4705,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 Z1907 117),Z5813,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2736 53),Z6833,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3642,Z7546,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4058 u15 15),(R Z7687 u64 64),(R u68 Z170 68)⟩,⟨Z1218,Z5204,Z1218,Z1218⟩,⟨(R u106 Z2164 106),Z6218,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u57 Z2917 57),(R Z7043 u74 74),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R (R (R Z466 u12 12) u14 14) u42 42),Z4284,(R Z7807 u64 64),(R (R (R Z466 u12 12) u14 14) u42 42)⟩,⟨Z1479,Z5362,Z1479,Z1479⟩,⟨Z2346,Z6518,Z2346,Z2346⟩,⟨(R Z3180 u64 64),(R Z7165 u74 74),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u65 Z840 65),Z4496,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u106 Z1743 106),Z5557,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2634,(R Z6708 u64 64),Z2634,Z2634⟩,⟨Z3424,Z7287,Z3424,Z3424⟩⟩,⟨⟨(R u117 (R u86 Z1058 86) 117),(R Z4925 u15 15),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨Z1954,Z5862,Z1954,Z1954⟩,⟨Z2753,(R Z6880 u64 64),Z2753,Z2753⟩,⟨Z3732,Z7579,Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3789,Z7634,(R u65 Z21 65)⟩,⟨(R u86 Z1120 86),(R (R Z4957 u15 15) u91 91),(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨(R u103 Z2011 103),(R Z6026 u64 64),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u53 Z2810 53),Z6920,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z228,(R Z4097 u15 15),Z7727,Z228⟩,⟨Z1293,Z5249,Z1293,Z1293⟩,⟨Z2222,Z6358,Z2222,Z2222⟩,⟨(R u57 Z2951 57),(R Z7096 u74 74),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R Z4340 u91 91),Z7843,(R (R Z621 u14 14) u15 15)⟩,⟨(R u86 (R u78 Z1546 78) 86),(R Z5419 u91 91),(R u86 (R u78 Z1546 78) 86),(R u86 (R u78 Z1546 78) 86)⟩,⟨Z2413,Z6580,Z2413,Z2413⟩,⟨Z3256,(R Z7214 u64 64),Z3256,Z3256⟩⟩,⟨⟨Z917,Z4616,Z917,Z917⟩,⟨(R u4 Z1822 4),Z5676,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R Z2690 u60 60),Z6750,(R Z2690 u60 60),(R Z2690 u60 60)⟩,⟨Z3548,(R Z7387 u64 64),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3832,(R Z7651 u64 64),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1153,(R Z4994 u15 15),Z1153,Z1153⟩,⟨Z2030,(R Z6114 u74 74),Z2030,Z2030⟩,⟨Z2878,Z6980,Z2878,Z2878⟩⟩,⟨⟨(R u103 Z316 103),Z4192,Z7754,(R u103 Z316 103)⟩,⟨(R (R Z1339 u74 74) u122 122),Z5299,(R (R Z1339 u74 74) u122 122),(R (R Z1339 u74 74) u122 122)⟩,⟨(R u48 Z2247 48),Z6418,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u124 Z3083 124),(R Z7119 u74 74),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u78 Z686 78),Z4376,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R (R Z1600 u91 91) u96 96),(R Z5477 u91 91),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨(R u48 (R u16 Z2463 16) 48),Z6634,(R u48 (R u16 Z2463 16) 48),(R u48 (R u16 Z2463 16) 48)⟩,⟨Z3331,Z7236,Z3331,Z3331⟩⟩,⟨⟨(R u4 Z973 4),Z4648,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1860 68),Z5790,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2721 53),Z6819,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3595,Z7516,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R (R (R u4 Z158 4) u8 8) u12 12),Z3878,(R Z7672 u64 64),(R (R (R u4 Z158 4) u8 8) u12 12)⟩,⟨Z1178,(R Z5045 u15 15),Z1178,Z1178⟩,⟨(R u57 Z2100 57),(R (R Z6166 u64 64) u74 74),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z2902,(R Z7021 u64 64),Z2902,Z2902⟩⟩,⟨⟨(R u1 Z392 1),Z4245,Z7782,(R u1 Z392 1)⟩,⟨(R u124 Z1436 124),Z5331,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2319,Z6470,Z2319,Z2319⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7144 u64 64) u74 74),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z748,Z4418,Z748,Z748⟩,⟨(R u65 Z1689 65),(R Z5508 u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2581,Z6680,Z2581,Z2581⟩,⟨Z3380,Z7266,Z3380,Z3380⟩⟩,⟨⟨(R u68 Z1012 68),Z4714,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 Z1914 117),Z5826,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2740 117),Z6839,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3651,Z7555,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z4062 u15 15) u91 91),Z7694,(R u68 Z174 68)⟩,⟨Z1235,(R Z5210 u91 91),Z1235,Z1235⟩,⟨(R (R u106 (R Z2185 u74 74) 106) u122 122),(R Z6230 u64 64),(R (R u106 (R Z2185 u74 74) 106) u122 122),(R (R u106 (R Z2185 u74 74) 106) u122 122)⟩,⟨(R u57 Z2922 57),(R (R Z7052 u64 64) u74 74),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R Z517 u12 12),Z4292,Z7821,(R Z517 u12 12)⟩,⟨Z1496,Z5388,Z1496,Z1496⟩,⟨(R u48 Z2351 48),(R Z6530 u64 64),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3200,(R (R Z7172 u64 64) u74 74),Z3200,Z3200⟩⟩,⟨⟨(R u65 Z851 65),Z4506,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u106 Z1755 106),Z5562,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2647,Z6714,Z2647,Z2647⟩,⟨Z3441,(R Z7292 u64 64),Z3441,Z3441⟩⟩,⟨⟨(R u117 Z1065 117),(R Z4932 u15 15),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1964,Z5871,Z1964,Z1964⟩,⟨(R u53 Z2758 53),(R Z6887 u74 74),(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3738,Z7588,Z3738,Z3738⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37767 ok37767)
