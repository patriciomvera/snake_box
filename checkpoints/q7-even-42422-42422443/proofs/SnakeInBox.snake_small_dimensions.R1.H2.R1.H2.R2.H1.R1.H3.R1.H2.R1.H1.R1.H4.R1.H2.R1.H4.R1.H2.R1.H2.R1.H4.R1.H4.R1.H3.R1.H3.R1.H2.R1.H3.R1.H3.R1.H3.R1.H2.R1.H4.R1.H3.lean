import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1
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
private def s19182 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 94566053691436) (lf 90117) (lf 90117)) (node (lf 11611234443) (lf 1022424879901212728) (lf 11611234443) (lf 11611234443)) (lf 1761367) (lf 3211569)) (node (node (lf 11476885643) (lf 837768494790950964) (lf 11476885643) (lf 11476885643)) (node (lf 1482805) (lf 999877188910317582) (lf 1482805) (lf 1482805)) (lf 811043) (lf 3391851)) (node (node (lf 1677910037) (lf 981886980865081402) (lf 1677910037) (lf 1677910037)) (node (lf 4094124077) (lf 7674638250666331865110) (lf 4094124077) (lf 4094124077)) (lf 1941675) (lf 981883683873701940)) (node (node (lf 1351717) (lf 855762001170251790) (lf 1351717) (lf 1351717)) (node (lf 15638012103) (lf 936853181466918944) (lf 15638012103) (lf 15638012103)) (lf 7986798679) (lf 1026940570868416602))) (node (node (node (lf 1335435) (lf 1035922480349102124) (lf 1335435) (lf 1335435)) (node (lf 90673421238059478307651596) (lf 1022439174357893188) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 135804250415255) (lf 3522875)) (node (node (lf 95667109314694) (lf 98964503134260) (lf 95667109314694) (lf 95667109314694)) (node (lf 134702322458773) (lf 8191210130727875624974) (lf 134702322458773) (lf 134702322458773)) (lf 9003074083391570215076) (lf 3449251)) (node (node (lf 1269787) (lf 119854284357710) (lf 1269787) (lf 1269787)) (node (lf 12819308721) (lf 7674701301061115166742) (lf 12819308721) (lf 12819308721)) (lf 892973) (lf 126450682740741)) (node (node (lf 8412526037914533249156) (lf 1022435872601735188) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14027415749) (lf 855774093315112996) (lf 14027415749) (lf 14027415749)) (lf 1720444884563640382) (lf 125351842578437))) (node (node (node (lf 188423) (lf 837765196256067630) (lf 188423) (lf 188423)) (node (lf 97318524477583) (lf 7674638245168773726220) (lf 97318524477583) (lf 97318524477583)) (lf 14564384921) (lf 3490127)) (node (node (lf 14027202705) (lf 117655261069366) (lf 14027202705) (lf 14027202705)) (node (lf 93696104730989123407855654) (lf 792714902304587796) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 66527500755045) (lf 9060335621)) (node (node (lf 4228128795) (lf 1035945570495938646) (lf 4228128795) (lf 4228128795)) (node (lf 13490495683) (lf 84668569616410) (lf 13490495683) (lf 13490495683)) (lf 16040902830) (lf 981886982408585274)) (node (node (lf 1384489) (lf 1044959918455324698) (lf 1384489) (lf 1384489)) (node (lf 100949364644900102929465358) (lf 8191210149419573297200) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 3195149) (lf 8926511216))) (node (node (node (lf 1646727) (lf 1026916380605972526) (lf 1646727) (lf 1646727)) (node (lf 11879702701) (lf 675618015605342222) (lf 11879702701) (lf 11879702701)) (lf 6376087631) (lf 3440987)) (node (node (lf 1220629) (lf 8456634422) (lf 1220629) (lf 1220629)) (node (lf 1531963) (lf 792716001010778134) (lf 1531963) (lf 1531963)) (lf 128108407095464) (lf 1035922481355735084)) (node (node (lf 6375858199) (lf 125352782266468) (lf 6375858199) (lf 6375858199)) (node (lf 8486466154191170060422) (lf 96761050169376) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 2023635) (lf 8053702661)) (node (node (lf 12416524453) (lf 6644531232) (lf 12416524453) (lf 12416524453)) (node (lf 14698602707) (lf 8560226107782356140102) (lf 14698602707) (lf 14698602707)) (lf 3244321) (lf 837764092583657516)))) (node (node (node (node (lf 286731) (lf 963864885774172204) (lf 286731) (lf 286731)) (node (lf 12550758563) (lf 124807723647036) (lf 12550758563) (lf 12550758563)) (lf 52232641372183) (lf 3375413)) (node (node (lf 1206973497100812292) (lf 98964502855732) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 31339638464533) (lf 792711603769704462) (lf 31339638464533) (lf 31339638464533)) (lf 1859747) (lf 3408241)) (node (node (lf 2214797333) (lf 1026922977138868282) (lf 2214797333) (lf 2214797333)) (node (lf 34638576148527) (lf 828744798835245078) (lf 34638576148527) (lf 34638576148527)) (lf 1859787) (lf 98964972961844)) (node (node (lf 88253503491431971867082756) (lf 1022435872199081998) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14564335817) (lf 1044939574134423584) (lf 14564335817) (lf 14564335817)) (lf 66527500640313) (lf 119855828041818))) (node (node (node (lf 1597603) (lf 810743594062610478) (lf 1597603) (lf 1597603)) (node (lf 1062946280693907620) (lf 124809066020952) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 8191327264458147414166) (lf 3547567)) (node (node (lf 3288473615) (lf 1026922976333217846) (lf 3288473615) (lf 3288473615)) (node (lf 9002839869819446395028) (lf 936826793993306126) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 108203214782563847118798886) (lf 3375485)) (node (node (lf 12550627467) (lf 125352782102606) (lf 12550627467) (lf 12550627467)) (node (lf 12752191664) (lf 8560145016600784257046) (lf 12752191664) (lf 12752191664)) (lf 1957999) (lf 9060614198)) (node (node (lf 56628003282983) (lf 82470016352278) (lf 56628003282983) (lf 56628003282983)) (node (lf 15906414733) (lf 855775192826740774) (lf 15906414733) (lf 15906414733)) (lf 3162371) (lf 125353252077668))) (node (node (node (lf 1237127) (lf 1026916379263615022) (lf 1237127) (lf 1237127)) (node (lf 8781505959783715651750) (lf 5534689832924518449166) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 12765561280206010400794) (lf 3260753)) (node (node (lf 3422724115) (lf 1035947767908483126) (lf 3422724115) (lf 3422724115)) (node (lf 1515577) (lf 7010591491709087449108) (lf 1515577) (lf 1515577)) (lf 66527500738633) (lf 9060614149)) (node (node (lf 6375612439) (lf 8486529214475047567450) (lf 6375612439) (lf 6375612439)) (node (lf 1630279) (lf 7969786158045244817434) (lf 1630279) (lf 1630279)) (lf 13577312605488510795824) (lf 102263642062906)) (node (node (lf 7046766631) (lf 96763667415072) (lf 7046766631) (lf 7046766631)) (node (lf 62127843434569) (lf 999903577189630012) (lf 62127843434569) (lf 62127843434569)) (lf 3326221) (lf 8926511224))) (node (node (node (lf 1646737) (lf 95665968316462) (lf 1646737) (lf 1646737)) (node (lf 11879686289) (lf 6493947546356924235790) (lf 11879686289) (lf 11879686289)) (lf 8523604055) (lf 3318163)) (node (node (lf 810731505810817156) (lf 1026922976333381690) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 11584834534455804051498) (lf 936831191234117654) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 892971) (lf 95666571755566)) (node (node (lf 10551960982613441822734) (lf 1022407284762116108) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 5436416071) (lf 999895880608120864) (lf 5436416071) (lf 5436416071)) (lf 1859763) (lf 9060728910)) (node (node (lf 15637881001) (lf 1022418281489170468) (lf 15637881001) (lf 15637881001)) (node (lf 14698569875) (lf 999913472794525776) (lf 14698569875) (lf 14698569875)) (lf 3260709) (lf 1026915279751790636)))) (node (node (node (node (lf 548899) (lf 8486484153190006341676) (lf 548899) (lf 548899)) (node (lf 33538393350187) (lf 6644531260) (lf 33538393350187) (lf 33538393350187)) (lf 122610110882003) (lf 3227961)) (node (node (lf 1187981) (lf 981883682330198068) (lf 1187981) (lf 1187981)) (node (lf 11363446580124630417428) (lf 8191147080333092323342) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 13134568224772871192612) (lf 3359091)) (node (node (lf 5973155865) (lf 1035930177333149754) (lf 5973155865) (lf 5973155865)) (node (lf 69823216705583) (lf 8191183113528157863958) (lf 69823216705583) (lf 69823216705583)) (lf 1663147) (lf 98964502642695)) (node (node (lf 99517413499043) (lf 124804502126612) (lf 99517413499043) (lf 99517413499043)) (node (lf 6107553867) (lf 1044949469739221024) (lf 6107553867) (lf 6107553867)) (lf 1693419987324829752) (lf 119855828107354))) (node (node (node (lf 303109) (lf 95662746550318) (lf 303109) (lf 303109)) (node (lf 1433647) (lf 792710503452639244) (lf 1433647) (lf 1433647)) (lf 1777753) (lf 3342661)) (node (node (lf 5435957261) (lf 102263037575222) (lf 5435957261) (lf 5435957261)) (node (lf 31339772796967) (lf 8560289127390813863950) (lf 31339772796967) (lf 31339772796967)) (lf 128108608413863) (lf 3473789)) (node (node (lf 10403094669) (lf 8456699982) (lf 10403094669) (lf 10403094669)) (node (lf 14161584323) (lf 8191291199919214952470) (lf 14161584323) (lf 14161584323)) (lf 7584210991) (lf 8926511158)) (node (node (lf 88859811084653856798556166) (lf 82470016614422) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 129755929673868) (lf 891809487940714544) (lf 129755929673868) (lf 129755929673868)) (lf 3383707) (lf 126451891093509))) (node (node (node (lf 598021) (lf 963865985285799982) (lf 598021) (lf 598021)) (node (lf 1450033) (lf 675618011578810382) (lf 1450033) (lf 1450033)) (lf 1126021967331803290) (lf 3359063)) (node (node (lf 10403094675) (lf 1035953265466703926) (lf 10403094675) (lf 10403094675)) (node (lf 66524279119897) (lf 855765299235373076) (lf 66524279119897) (lf 66524279119897)) (lf 108807456308923179341512744) (lf 837764092583575559)) (node (node (lf 1812127759) (lf 1035947768579670106) (lf 1812127759) (lf 1812127759)) (node (lf 47834057990211) (lf 8191210137324945391642) (lf 47834057990211) (lf 47834057990211)) (lf 811059) (lf 102263642112058)) (node (node (lf 3825606697) (lf 15234203680) (lf 3825606697) (lf 3825606697)) (node (lf 1712329) (lf 1044953867785797692) (lf 1712329) (lf 1712329)) (lf 3293461) (lf 783720901618548780))) (node (node (node (lf 7379454317793767374980) (lf 981883680853508148) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 3959857203) (lf 8191048001141289992206) (lf 3959857203) (lf 3959857203)) (lf 1827033) (lf 3424613)) (node (node (lf 5838659603) (lf 8043744288718243676218) (lf 5838659603) (lf 5838659603)) (node (lf 11584834533905444192282) (lf 1044917583901622294) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 811083) (lf 1035923578652311557)) (node (node (lf 2885984291) (lf 1022398488803180558) (lf 2885984291) (lf 2885984291)) (node (lf 5973286981) (lf 972878680487821344) (lf 5973286981) (lf 5973286981)) (lf 2023543) (lf 117656670568534)) (node (node (lf 3154468899) (lf 91266109374502) (lf 3154468899) (lf 3154468899)) (lf 6241804357) (lf 3227943) (lf 837764093925867564)))) (node (node (node (node (lf 1204359) (lf 8486529189186280128556) (lf 1204359) (lf 1204359)) (node (lf 33538393350157) (lf 972881979761164350) (lf 33538393350157) (lf 33538393350157)) (lf 135804653084887) (lf 3391803)) (node (node (lf 5301985295) (lf 1026919678603984948) (lf 5301985295) (lf 5301985295)) (node (lf 99517816152213) (lf 999877188910546958) (lf 99517816152213) (lf 99517816152213)) (lf 128108474179749) (lf 3252619)) (node (node (lf 12416393365) (lf 117655261069390) (lf 12416393365) (lf 12416393365)) (node (lf 8523341879) (lf 972859988790181910) (lf 8523341879) (lf 8523341879)) (lf 925805) (lf 117656804573238)) (node (node (lf 125906229469349) (lf 124804502355988) (lf 125906229469349) (lf 125906229469349)) (node (lf 1794251) (lf 1044957166320730144) (lf 1794251) (lf 1794251)) (lf 25502253116) (lf 119855828156506))) (node (node (node (lf 1351813) (lf 837765193437495342) (lf 1351813) (lf 1351813)) (node (lf 91277957943850287122169894) (lf 7010501415318493364236) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 66526426882121) (lf 3342663)) (node (node (lf 9731956877) (lf 8053702710) (lf 9731956877) (lf 9731956877)) (node (lf 65425170178103) (lf 855765297221861396) (lf 65425170178103) (lf 65425170178103)) (lf 9076843046387410583718) (lf 3408255)) (node (node (lf 10335977612) (lf 981902374967394390) (lf 10335977612) (lf 10335977612)) (node (lf 55530236715075) (lf 792718200034033690) (lf 55530236715075) (lf 55530236715075)) (lf 8523735119) (lf 963872583764852794)) (node (node (lf 127005338427555) (lf 84669039607834) (lf 127005338427555) (lf 127005338427555)) (node (lf 52232238784583) (lf 999895880608219184) (lf 52232238784583) (lf 52232238784583)) (lf 3260681) (lf 126452897923174))) (node (node (node (lf 598057) (lf 981880383795314734) (lf 598057) (lf 598057)) (node (lf 62125695672361) (lf 7010438366023221690382) (lf 62125695672361) (lf 62125695672361)) (lf 52232909938767) (lf 3227993)) (node (node (lf 12013723795) (lf 126451354222646) (lf 12013723795) (lf 12013723795)) (node (lf 11511308765289616048152) (lf 7010456384819777716246) (lf 11511308765289616048152) (lf 11511308765289616048152)) (lf 128108541542568) (lf 981879282806915079)) (node (node (lf 6375563279) (lf 119855224127578) (lf 6375563279) (lf 6375563279)) (node (lf 127008023060679) (lf 792724797103849504) (lf 127008023060679) (lf 127008023060679)) (lf 2056437) (lf 126450682937349)) (node (node (lf 11879653543) (lf 124807723647008) (lf 11879653543) (lf 11879653543)) (node (lf 745555) (lf 972881979291402302) (lf 745555) (lf 745555)) (lf 3293463) (lf 7896017206044386557996))) (node (node (node (lf 9597722763) (lf 98964502659124) (lf 9597722763) (lf 9597722763)) (node (lf 12148170915) (lf 855761998686978062) (lf 12148170915) (lf 12148170915)) (lf 1859683) (lf 3457383)) (node (node (lf 963853893275631750) (lf 963872582892437562) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1126002723126591642) (lf 8191102048734865047574) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 1958125) (lf 95666572296238)) (node (node (lf 11476967587) (lf 1022407284896333838) (lf 11476967587) (lf 11476967587)) (node (lf 7047159881) (lf 6174507040) (lf 7047159881) (lf 7047159881)) (lf 8121147447) (lf 117656670683222)) (node (node (lf 3959775243) (lf 138000520937520) (lf 3959775243) (lf 3959775243)) (lf 6241689621) (lf 3522861) (lf 837764096744439852))))) (node (node (node (node (node (lf 548869) (lf 94566456344620) (lf 548869) (lf 548869)) (node (lf 11745452195) (lf 1022435875017654328) (lf 11745452195) (lf 11745452195)) (lf 52232775721031) (lf 3244337)) (node (node (lf 13624369291) (lf 837768495193604148) (lf 13624369291) (lf 13624369291)) (node (lf 33538930286643) (lf 1044913185855111182) (lf 33538930286643) (lf 33538930286643)) (lf 1876195) (lf 3457387)) (node (node (lf 2214797335) (lf 981886981401952314) (lf 2214797335) (lf 2214797335)) (node (lf 4094074925) (lf 7969786155846221561878) (lf 4094074925) (lf 4094074925)) (lf 2056431) (lf 1035926877187244037)) (node (node (lf 29140078338083) (lf 1022424877082640398) (lf 29140078338083) (lf 29140078338083)) (node (lf 14027399365) (lf 972881979022753824) (lf 14027399365) (lf 14027399365)) (lf 7986667575) (lf 1035947767908483077))) (node (node (node (lf 1597579) (lf 94566053969964) (lf 1597579) (lf 1597579)) (node (lf 90673421238057828838834188) (lf 1044959921273897028) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 122609976533143) (lf 3195197)) (node (node (lf 1187857) (lf 98964503199796) (lf 1187857) (lf 1187857)) (node (lf 828761849185206420) (lf 8560145012202737745934) (lf 828761849185206420) (lf 828761849185206420)) (lf 1892455) (lf 3473785)) (node (node (lf 6107389979) (lf 119854821228622) (lf 6107389979) (lf 6107389979)) (node (lf 1564857) (lf 7969849206241004863510) (lf 1564857) (lf 1564857)) (lf 1941733) (lf 7516635141)) (node (node (lf 8412526040113556504708) (lf 124804502618132) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13624713357) (lf 8560145024297365651492) (lf 13624713357) (lf 13624713357)) (lf 1720444884563509310) (lf 125353251962980))) (node (node (node (lf 319495) (lf 837765196658720814) (lf 319495) (lf 319495)) (node (lf 105015240155279) (lf 855760899175579660) (lf 105015240155279) (lf 105015240155279)) (lf 119311374549144) (lf 3178833)) (node (node (lf 1204243) (lf 117655797940278) (lf 1204243) (lf 1204243)) (node (lf 93696104730989123407855638) (lf 7010555462912068419604) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 66528037642343) (lf 117656804573189)) (node (node (lf 6375612443) (lf 117655798153302) (lf 6375612443) (lf 6375612443)) (node (lf 15369543875) (lf 999883785980084250) (lf 15369543875) (lf 15369543875)) (lf 62129454063665) (lf 1035930177937129530)) (node (node (lf 2751782949) (lf 124805575901216) (lf 2751782949) (lf 2751782949)) (node (lf 100949364644900102929432590) (lf 855785088431390776) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 3244301) (lf 8456634375))) (node (node (node (lf 1253509) (lf 1026916381008625710) (lf 1253509) (lf 1253509)) (node (lf 11879702697) (lf 8191029986742780477454) (lf 11879702697) (lf 11879702697)) (lf 8523604059) (lf 3473755)) (node (node (lf 10182836929063844724740) (lf 8456699958) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 34638710399027) (lf 828744798566613014) (lf 34638710399027) (lf 34638710399027)) (lf 909421) (lf 94566053412869)) (node (node (lf 6375858191) (lf 8456700016) (lf 6375858191) (lf 6375858191)) (node (lf 1035945575395639430) (lf 855780690384781344) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 2023603) (lf 8926462030)) (node (node (lf 15637749925) (lf 15234465824) (lf 15637749925) (lf 15637749925)) (node (lf 14430134467) (lf 8560262136579375169606) (lf 14430134467) (lf 14430134467)) (lf 3277089) (lf 94563234922540)))) (node (node (node (node (lf 548875) (lf 963864886311043116) (lf 548875) (lf 548875)) (node (lf 12550758539) (lf 108858295500860) (lf 12550758539) (lf 12550758539)) (lf 103367511432038939215151174) (lf 3424565)) (node (node (lf 1206988890464952324) (lf 963869283820683316) (lf 1206988890464952324) (lf 1206988890464952324)) (node (lf 33538661720085) (lf 7010555459613533536270) (lf 33538661720085) (lf 33538661720085)) (lf 1876069) (lf 3441009)) (node (node (lf 3825410069) (lf 1026922977675739194) (lf 3825410069) (lf 3825410069)) (node (lf 4228341815) (lf 7010591492808599076886) (lf 4228341815) (lf 4228341815)) (lf 1859755) (lf 98965107179572)) (node (node (lf 88255274378863047984037892) (lf 124804099964942) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15638077641) (lf 999907975236206624) (lf 15638077641) (lf 15638077641)) (lf 1693419988264484952) (lf 119854821228549))) (node (node (node (lf 7158066364012550996100) (lf 8043591159733843034158) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1062946280693907596) (lf 1044959922616074328) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 9076798002144061571222) (lf 3178821)) (node (node (lf 5435957263) (lf 1035930175722176566) (lf 5435957263) (lf 5435957263)) (node (lf 1098977826827436180) (lf 8191291195521168441358) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 108203214782563297027211302) (lf 3391869)) (node (node (lf 14698111115) (lf 126452293746766) (lf 14698111115) (lf 14698111115)) (node (lf 4765294659) (lf 7969885235038023893014) (lf 4765294659) (lf 4765294659)) (lf 7584211047) (lf 8926462006)) (node (node (lf 30239724199971) (lf 1022424877619511318) (lf 30239724199971) (lf 30239724199971)) (node (lf 129756332376260) (lf 828759092486406192) (lf 129756332376260) (lf 129756332376260)) (lf 3293443) (lf 125353386295396))) (node (node (node (lf 1368199) (lf 95665565319214) (lf 1368199) (lf 1368199)) (node (lf 8781442908838841073806) (lf 666610812324053006) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 12765570287405265141786) (lf 3342673)) (node (node (lf 5570207763) (lf 119854284357686) (lf 5570207763) (lf 5570207763)) (node (lf 66524279136309) (lf 855765297222090772) (lf 66524279136309) (lf 66524279136309)) (lf 66527500738601) (lf 9060679685)) (node (node (lf 4228128783) (lf 1026940569324912730) (lf 4228128783) (lf 4228128783)) (node (lf 47834058006599) (lf 8191147086930162090010) (lf 47834058006599) (lf 47834058006599)) (lf 974947) (lf 102263037575173)) (node (node (lf 3288670245) (lf 124806381305888) (lf 3288670245) (lf 3288670245)) (node (lf 62127843434513) (lf 972886377069330492) (lf 62127843434513) (lf 62127843434513)) (lf 3178773) (lf 9060728952))) (node (node (node (lf 1384601) (lf 837768490630168628) (lf 1384601) (lf 1384601)) (node (lf 797232803100295312) (lf 693632411967373326) (lf 797232803100295312) (lf 797232803100295312)) (lf 8523604047) (lf 3514795)) (node (node (lf 1237015) (lf 102262098214970) (lf 1237015) (lf 1237015)) (node (lf 11584834534455804051482) (lf 972859988789952534) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 909411) (lf 95666571952174)) (node (node (lf 158331889188880) (lf 76972458213388) (lf 158331889188880) (lf 158331889188880)) (node (lf 5973286983) (lf 1044931877552914464) (lf 5973286983) (lf 5973286983)) (lf 1728691) (lf 981902375437156438)) (node (node (lf 1400875) (lf 90166597746724) (lf 1400875) (lf 1400875)) (lf 6241853523) (lf 3309861) (lf 94565516623916)))) (node (node (node (node (lf 77978150488493595035746308) (lf 981879284283686956) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 33538124898341) (lf 122052435230780) (lf 33538124898341) (lf 33538124898341)) (lf 119311441748167) (lf 3277113)) (node (node (lf 1417357) (lf 981883682867068980) (lf 1417357) (lf 1417357)) (node (lf 11363464594523139899412) (lf 7010591488410552565774) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 130307766132933) (lf 3391859)) (node (node (lf 10268893333) (lf 102262635364410) (lf 10268893333) (lf 10268893333)) (node (lf 8523341883) (lf 8560117995003019984918) (lf 8523341883) (lf 8523341883)) (lf 9224444023323630321834) (lf 98965107228724)) (node (node (lf 125905692565667) (lf 1022407285298987028) (lf 125905692565667) (lf 125905692565667)) (node (lf 5302214667) (lf 999917870841004064) (lf 5302214667) (lf 5302214667)) (lf 2056411) (lf 119855223881733))) (node (node (node (lf 565253) (lf 95665028251694) (lf 565253) (lf 565253)) (node (lf 26941189349415) (lf 855760899175350284) (lf 26941189349415) (lf 26941189349415)) (lf 5973401673) (lf 3211591)) (node (node (lf 3288604689) (lf 119852807864374) (lf 3288604689) (lf 3288604689)) (node (lf 31339772796951) (lf 675621310113693716) (lf 31339772796951) (lf 31339772796951)) (lf 9076870068535266394310) (lf 3539325)) (node (node (lf 10335977612) (lf 8412697199984778100822) (lf 10335977612) (lf 10335977612)) (node (lf 13624729795) (lf 8191327228716233981974) (lf 13624729795) (lf 13624729795)) (lf 8523735143) (lf 8456159239)) (node (node (lf 88859811120682653817520134) (lf 1044959918186889238) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 129756332327052) (lf 936845484885508144) (lf 129756332327052) (lf 129756332327052)) (lf 3178761) (lf 126452763656294))) (node (node (node (lf 598033) (lf 963865985822670894) (lf 598033) (lf 598033)) (node (lf 62125695688749) (lf 6493929531958414721038) (lf 62125695688749) (lf 62125695688749)) (lf 1126020317460381850) (lf 3408215)) (node (node (lf 12013707411) (lf 125351842578486) (lf 12013707411) (lf 12013707411)) (node (lf 11511025036863824265240) (lf 693636808134836246) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 108807751456828358694338600) (lf 963864887317676076)) (node (node (lf 4228079639) (lf 1035947769116541018) (lf 4228079639) (lf 4228079639)) (node (lf 56630687948871) (lf 792723697592205344) (lf 56630687948871) (lf 56630687948871)) (lf 679987) (lf 117656804573262)) (node (node (lf 7046832169) (lf 104460248924192) (lf 7046832169) (lf 7046832169)) (node (lf 1712273) (lf 7969876249829001691198) (lf 1712273) (lf 1712273)) (lf 3162391) (lf 810742494550982700))) (node (node (node (lf 1138699) (lf 1035926877187260468) (lf 1138699) (lf 1138699)) (node (lf 3959873587) (lf 792711602964267022) (lf 3959873587) (lf 3959873587)) (lf 1827025) (lf 3457381)) (node (node (lf 5838921751) (lf 8412679170193105797178) (lf 5838921751) (lf 5838921751)) (node (lf 1126004372998078634) (lf 7010501420816051503126) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 811051) (lf 1035923580867362862)) (node (node (lf 3422855203) (lf 1022399588314824718) (lf 3422855203) (lf 3422855203)) (node (lf 7047028805) (lf 999900278654697504) (lf 7047028805) (lf 7047028805)) (lf 8523817079) (lf 117656804786262)) (node (node (lf 3959808043) (lf 1022424878693253158) (lf 3959808043) (lf 3959808043)) (lf 6241853509) (lf 3309863) (lf 7896044227642150830124)))) (node (node (node (node (lf 1335431) (lf 1026915280557473836) (lf 1335431) (lf 1335431)) (node (lf 33538124849165) (lf 1022425980218163268) (lf 33538124849165) (lf 33538124849165)) (lf 122610110881943) (lf 3440955)) (node (node (lf 783705509597364358) (lf 1026919679543509044) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 101716973625493) (lf 7231979438893234110478) (lf 101716973625493) (lf 101716973625493)) (lf 134705543946405) (lf 3375481)) (node (node (lf 14563877013) (lf 117655797940302) (lf 14563877013) (lf 14563877013)) (node (lf 8523341871) (lf 999881586957058070) (lf 8523341871) (lf 8523341871)) (lf 7584194605) (lf 119855827861558)) (node (node (lf 125906229502117) (lf 1022424877485293588) (lf 125906229502117) (lf 125906229502117)) (node (lf 1663115) (lf 792723698397610020) (lf 1663115) (lf 1663115)) (lf 25502122044) (lf 1035953265466703877))) (node (node (node (lf 1613957) (lf 7896044228741662457902) (lf 1613957) (lf 1613957)) (node (lf 91277957943850287122169870) (lf 7010510422517748121612) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 8120901705) (lf 3162443)) (node (node (lf 11879456911) (lf 8456355894) (lf 11879456911) (lf 11879456911)) (node (lf 31339772698647) (lf 999880487445200916) (lf 31339772698647) (lf 31339772698647)) (lf 9076870067985174806694) (lf 3441023)) (node (node (lf 1212556) (lf 1026938370301657174) (lf 1212556) (lf 1212556)) (node (lf 6778560579) (lf 84666422132762) (lf 6778560579) (lf 6778560579)) (lf 8523735087) (lf 963872580610506759)) (node (node (lf 783718705347707014) (lf 1022424877887946778) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 44535523106831) (lf 1044931877553012784) (lf 44535523106831) (lf 44535523106831)) (lf 3293449) (lf 8926462064))) (node (node (node (lf 79791760605869320014184452) (lf 981880384332185646) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 11215841098488869093392) (lf 7305586271203111387150) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 69825364451415) (lf 3342681)) (node (node (lf 14161207443) (lf 126451891093558) (lf 14161207443) (lf 14161207443)) (node (lf 12416622761) (lf 7969687076654419230742) (lf 12416622761) (lf 12416622761)) (lf 1049465172316979368) (lf 981879285827190828)) (node (node (lf 6375858203) (lf 1035953267077333092) (lf 6375858203) (lf 6375858203)) (node (lf 127008023044291) (lf 855775192826560544) (lf 127008023044291) (lf 127008023044291)) (lf 2007267) (lf 126452897726542)) (node (node (lf 12416524455) (lf 124807857881120) (lf 12416524455) (lf 12416524455)) (node (lf 680003) (lf 8560262132181328658494) (lf 680003) (lf 680003)) (lf 3490079) (lf 8043591158634331406380))) (node (node (node (lf 10403029131) (lf 837768491972378676) (lf 10403029131) (lf 10403029131)) (node (lf 12148170899) (lf 936826793187606542) (lf 12148170899) (lf 12148170899)) (lf 827491) (lf 3211625)) (node (node (lf 117657945956486) (lf 963872583295090746) (lf 117657945956486) (lf 117657945956486)) (node (lf 9224227823600260169882) (lf 6789194535126662774806) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 1941731) (lf 98965106638900)) (node (node (lf 12013838499) (lf 747675610113163278) (lf 12013838499) (lf 12013838499)) (node (lf 13490512069) (lf 122052099407904) (lf 13490512069) (lf 13490512069)) (lf 8523800679) (lf 117656200593415)) (node (node (lf 11745468587) (lf 1022424879364341808) (lf 11745468587) (lf 11745468587)) (lf 1531274456747098132) (lf 3359023) (lf 837764097147093036))))) (node (node (node (node (node (lf 155655) (lf 8043744281021662281772) (lf 155655) (lf 155655)) (node (lf 12550791339) (lf 104460248924220) (lf 12550791339) (lf 12550791339)) (lf 52232775720983) (lf 3260721)) (node (node (lf 1155085) (lf 981883680853704756) (lf 1155085) (lf 1155085)) (node (lf 33538930286629) (lf 7010501416418004992014) (lf 33538930286629) (lf 33538930286629)) (lf 1892579) (lf 3285391)) (node (node (lf 3825410071) (lf 981886981804605498) (lf 3825410071) (lf 3825410071)) (node (lf 1423171021246464044) (lf 792716003963699222) (lf 1423171021246464044) (lf 1423171021246464044)) (lf 1958091) (lf 1035926879402246196)) (node (node (lf 29140078370853) (lf 1022425976594284558) (lf 29140078370853) (lf 29140078370853)) (node (lf 14564270277) (lf 104459779162144) (lf 14564270277) (lf 14564270277)) (lf 16577781975) (lf 1035947770123173978))) (node (node (node (lf 1335443) (lf 94566456623148) (lf 1335443) (lf 1335443)) (node (lf 97318390243469) (lf 1022435876628267088) (lf 97318390243469) (lf 97318390243469)) (lf 135804653068439) (lf 3277117)) (node (node (lf 1140973581) (lf 102259816349750) (lf 1140973581) (lf 1140973581)) (node (lf 1098979476296319140) (lf 891790797719519246) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 57731273252903) (lf 3187075)) (node (node (lf 12550627475) (lf 119855223881806) (lf 12550627475) (lf 12550627475)) (node (lf 1564849) (lf 855766398747000854) (lf 1564849) (lf 1564849)) (lf 15906676909) (lf 8926396470)) (node (node (lf 1368103) (lf 1022401787874983958) (lf 1368103) (lf 1368103)) (node (lf 15906513093) (lf 792724797909237798) (lf 15906513093) (lf 15906513093)) (lf 1720444884026638398) (lf 125353386180708))) (node (node (node (lf 581639) (lf 963865983540903982) (lf 581639) (lf 581639)) (node (lf 105015105872015) (lf 8560145011103226118156) (lf 105015105872015) (lf 105015105872015)) (lf 12765570287955625001034) (lf 3211601)) (node (node (lf 1543675923) (lf 117656200593462) (lf 1543675923) (lf 1543675923)) (node (lf 93696104730989123407757334) (lf 7969786154746709934100) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 66528037642341) (lf 119855827861509)) (node (node (lf 2214780943) (lf 117656200806486) (lf 2214780943) (lf 2214780943)) (node (lf 15369576645) (lf 792718200839471130) (lf 15369576645) (lf 15369576645)) (lf 13577312605488510992464) (lf 102263641997370)) (node (node (lf 3288670247) (lf 91266109194272) (lf 3288670247) (lf 3288670247)) (node (lf 100949364644899552838074382) (lf 8560145035292481929272) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 3260685) (lf 9060728944))) (node (node (node (lf 1253521) (lf 95665565597742) (lf 1253521) (lf 1253521)) (node (lf 11879702673) (lf 8559964868217642598414) (lf 11879702673) (lf 11879702673)) (lf 69825364418639) (lf 3490139)) (node (node (lf 12147925139) (lf 963872580610670650) (lf 12147925139) (lf 12147925139)) (node (lf 33539064487979) (lf 82467398877206) (lf 33539064487979) (lf 33539064487979)) (lf 893027) (lf 94567060668460)) (node (node (lf 10551960982613844508694) (lf 16845135932) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 1646665) (lf 936845484885409824) (lf 1646665) (lf 1646665)) (lf 2056403) (lf 9060679758)) (node (node (lf 12416589993) (lf 127558583386144) (lf 12416589993) (lf 12416589993)) (node (lf 14430134419) (lf 999907975236386886) (lf 14430134419) (lf 14430134419)) (lf 3195173) (lf 963864884029079596)))) (node (node (node (node (lf 286739) (lf 963864886713696300) (lf 286739) (lf 286739)) (node (lf 1417261) (lf 114355853721660) (lf 1417261) (lf 1417261)) (lf 103367511432038939215151126) (lf 3359031)) (node (node (lf 11610988683) (lf 963869284357554228) (lf 11610988683) (lf 11610988683)) (node (lf 11363464596172608782372) (lf 7674638246268285353998) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 13134568226422340206660) (lf 3457393)) (node (node (lf 3825475609) (lf 1026922978078392378) (lf 3825475609) (lf 3825475609)) (node (lf 69823216705591) (lf 7674674279463350894614) (lf 69823216705591) (lf 69823216705591)) (lf 2056395) (lf 98964502642693)) (node (node (lf 88255274414891845003001860) (lf 1044959917650018318) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15638143177) (lf 1044943972181000224) (lf 15638143177) (lf 15638143177)) (lf 1693419988264484920) (lf 119855693889626))) (node (node (node (lf 106501) (lf 810743598894448686) (lf 106501) (lf 106501)) (node (lf 1062944631225090188) (lf 7010402336126691033100) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 9076770979996205891734) (lf 3195205)) (node (node (lf 2214731789) (lf 102262098051126) (lf 2214731789) (lf 2214731789)) (node (lf 1098979476296204436) (lf 8191327224318187470862) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 131407277777095) (lf 3416479)) (node (node (lf 14698373275) (lf 8053981262) (lf 14698373275) (lf 14698373275)) (node (lf 5033746499) (lf 8191246163922941165590) (lf 5033746499) (lf 5033746499)) (lf 8523751535) (lf 9060679734)) (node (node (lf 56628540203047) (lf 972859989528608790) (lf 56628540203047) (lf 56628540203047)) (node (lf 114362766885004) (lf 855780690384879664) (lf 114362766885004) (lf 114362766885004)) (lf 3416479) (lf 126451354222597))) (node (node (node (lf 1630343) (lf 95665967972398) (lf 1630343) (lf 1630343)) (node (lf 8781505959783715651726) (lf 8191020979543525720078) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 1126021967331868874) (lf 3375445)) (node (node (lf 3422740499) (lf 119854821228598) (lf 3422740499) (lf 3422740499)) (node (lf 66524279136281) (lf 7231979442191768993812) (lf 66524279136281) (lf 66524279136281)) (lf 66528037642313) (lf 94567060127788)) (node (node (lf 6375612431) (lf 1026940569861783642) (lf 6375612431) (lf 6375612431)) (node (lf 56630151028807) (lf 855768595756974106) (lf 56630151028807) (lf 56630151028807)) (lf 974931) (lf 102263507894330)) (node (node (lf 3825541157) (lf 124806918242336) (lf 3825541157) (lf 3825541157)) (node (lf 1513254010252492816) (lf 999907975236206652) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 3195157) (lf 8043564137036567134252))) (node (node (node (lf 1646745) (lf 98961281433652) (lf 1646745) (lf 1646745)) (node (lf 1466419) (lf 7010456380421731205134) (lf 1466419) (lf 1466419)) (lf 14967070935) (lf 3375461)) (node (node (lf 3691192343) (lf 102262635085882) (lf 3691192343) (lf 3691192343)) (node (lf 11584834534455803985946) (lf 82469546360854) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 909387) (lf 963865986829303854)) (node (node (lf 1335331) (lf 855760901658624012) (lf 1335331) (lf 1335331)) (node (lf 7047028807) (lf 855785088431357984) (lf 7047028807) (lf 7047028807)) (lf 9224480056518695862450) (lf 981902375571374166)) (node (node (lf 3154485291) (lf 124805576097828) (lf 3154485291) (lf 3154485291)) (lf 5973368901) (lf 3162407) (lf 94566053494828)))) (node (node (node (node (lf 1204357) (lf 981879284820557868) (lf 1204357) (lf 1204357)) (node (lf 33538393350181) (lf 127550328954940) (lf 33538393350181) (lf 33538393350181)) (lf 119311441748119) (lf 3309881)) (node (node (lf 3154255887) (lf 981883683269722164) (lf 3154255887) (lf 3154255887)) (node (lf 101716973740197) (lf 8191183109130111352846) (lf 101716973740197) (lf 101716973740197)) (lf 134705812644037) (lf 3424627)) (node (node (lf 12416393367) (lf 102263038017594) (lf 12416393367) (lf 12416393367)) (node (lf 4228309039) (lf 855766396733718550) (lf 4228309039) (lf 4228309039)) (lf 1941613) (lf 102263641554998)) (node (node (lf 125906229436579) (lf 1022418280415428628) (lf 125906229436579) (lf 125906229436579)) (node (lf 12175256455500754599946) (lf 1044953867785797664) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 2056379) (lf 119855693938778))) (node (node (node (lf 1155205) (lf 95665565122606) (lf 1155205) (lf 1155205)) (node (lf 34637904994343) (lf 936825693675978764) (lf 34637904994343) (lf 34637904994343)) (lf 8120901719) (lf 3227975)) (node (node (lf 5436088337) (lf 125351037091894) (lf 5436088337) (lf 5436088337)) (node (lf 34638441930791) (lf 8191029990041315360788) (lf 34638441930791) (lf 34638441930791)) (lf 9076870068535266394278) (lf 3359103)) (node (node (lf 1261716) (lf 981902374027870294) (lf 1261716) (lf 1261716)) (node (lf 8338874188302428700867) (lf 999881586957320214) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 7449927759) (lf 9060728886)) (node (node (lf 127004935774371) (lf 124804904779802) (lf 127004935774371) (lf 127004935774371)) (node (lf 44535523139655) (lf 972874282441343024) (lf 44535523139655) (lf 44535523139655)) (lf 3211529) (lf 126452897874022))) (node (node (node (lf 335897) (lf 963865986225324078) (lf 335897) (lf 335897)) (node (lf 62125695688745) (lf 6789077437138304417806) (lf 62125695688745) (lf 62125695688745)) (lf 761947) (lf 3424599)) (node (node (lf 14161191059) (lf 125352379449398) (lf 14161191059) (lf 14161191059)) (node (lf 11511308765289750364184) (lf 6493947550754970746902) (lf 11511308765289750364184) (lf 11511308765289750364184)) (lf 128108608659625) (lf 981879282806915077)) (node (node (lf 6375563287) (lf 119854821408858) (lf 6375563287) (lf 6375563287)) (node (lf 98530627489893313900199942) (lf 855774093314916384) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1666396739890462770) (lf 119855827861582)) (node (node (lf 7046897705) (lf 124807320944672) (lf 7046897705) (lf 7046897705)) (node (lf 1728595) (lf 882809986743828542) (lf 1728595) (lf 1728595)) (lf 3227927) (lf 6862999537914772619308))) (node (node (node (lf 1006739467) (lf 98963563135028) (lf 1006739467) (lf 1006739467)) (node (lf 3691405331) (lf 828740400520101902) (lf 3691405331) (lf 3691405331)) (lf 1777873) (lf 3359079)) (node (node (lf 84023517546404981246148614) (lf 8486466146488078221370) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1126004372998078618) (lf 747680005542428694) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 614443) (lf 95666572230702)) (node (node (lf 2886000675) (lf 1022401787338113038) (lf 2886000675) (lf 2886000675)) (node (lf 5973352521) (lf 1044936275599491104) (lf 5973352521) (lf 5973352521)) (lf 8121147495) (lf 117655797940229)) (node (node (lf 3154468875) (lf 96763667513392) (lf 3154468875) (lf 3154468875)) (lf 6241853461) (lf 3326247) (lf 8043618180232095678508)))) (node (node (node (node (lf 1597575) (lf 1026915281094344748) (lf 1597575) (lf 1597575)) (node (lf 90673421238059478307651620) (lf 1022431477776384068) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 135804250415303) (lf 3473723)) (node (node (lf 79174434898054) (lf 1035926877858742324) (lf 79174434898054) (lf 79174434898054)) (node (lf 134702591025317) (lf 7674701296663068655630) (lf 134702591025317) (lf 134702591025317)) (lf 9003074085041039229124) (lf 3408249)) (node (node (lf 14564139161) (lf 117656200593486) (lf 14564139161) (lf 14564139161)) (node (lf 12819325103) (lf 7231979443291280621590) (lf 12819325103) (lf 12819325103)) (lf 893029) (lf 125353251864630)) (node (node (lf 6641602578041397330052) (lf 1022425976996937748) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14698504387) (lf 7010555471708161441828) (lf 14698504387) (lf 14698504387)) (lf 208914457788476) (lf 1035953267547095140))) (node (node (node (lf 1105927) (lf 8043618181331607306286) (lf 1105927) (lf 1105927)) (node (lf 91277957943850287122137102) (lf 792710504258076684) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 8120901657) (lf 3440975)) (node (node (lf 14026940559) (lf 1026938369496236086) (lf 14026940559) (lf 14026940559)) (node (lf 30239992635415) (lf 7010501419716539875348) (lf 30239992635415) (lf 30239992635415)) (lf 1908841) (lf 3473791)) (node (node (lf 2214813719) (lf 1026938370838528086) (lf 2214813719) (lf 2214813719)) (node (lf 6778593349) (lf 855768595756744730) (lf 6778593349) (lf 6778593349)) (lf 7449731119) (lf 963872583899070522)) (node (node (lf 8486285992611741450374) (lf 1022435873004388378) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 52232238784527) (lf 7969849220534656024624) (lf 52232238784527) (lf 52232238784527)) (lf 3326217) (lf 9060679792))) (node (node (node (lf 1253511) (lf 981880384734838830) (lf 1253511) (lf 1253511)) (node (lf 91882494582086001678942224) (lf 7674521152677973508110) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 6376087639) (lf 3359067)) (node (node (lf 12013756563) (lf 126452293746742) (lf 12013756563) (lf 12013756563)) (node (lf 12416622745) (lf 693636812161368086) (lf 12416622745) (lf 12416622745)) (lf 1049465172316979368) (lf 1026915282100977708)) (node (node (lf 4228046863) (lf 125352379547748) (lf 4228046863) (lf 4228046863)) (node (lf 963880284776317062) (lf 1044926379994693664) (lf 963880284776317062) (lf 963880284776317062)) (lf 2007251) (lf 8926396494)) (node (node (lf 15637749927) (lf 124808529051680) (lf 15637749927) (lf 15637749927)) (node (lf 679955) (lf 7969930297422576746566) (lf 679955) (lf 679955)) (lf 3522847) (lf 810742498980167724))) (node (node (node (lf 10403045515) (lf 7896044232040197341236) (lf 10403045515) (lf 10403045515)) (node (lf 12550824099) (lf 972855590743441422) (lf 12550824099) (lf 12550824099)) (lf 843875) (lf 3342697)) (node (node (lf 117657878806662) (lf 8412697184591615311930) (lf 117657878806662) (lf 117657878806662)) (node (lf 33539064504365) (lf 792716001816215574) (lf 33539064504365) (lf 33539064504365)) (lf 2056429) (lf 98965106835508)) (node (node (lf 12013854883) (lf 1022418280012775438) (lf 12013854883) (lf 12013854883)) (node (lf 14027399367) (lf 882809985133166624) (lf 14027399367) (lf 14027399367)) (lf 8523800663) (lf 117656804900950)) (node (node (lf 11611234467) (lf 101161714024504) (lf 11611234467) (lf 11611234467)) (lf 1531272257321074708) (lf 3408175) (lf 981879282807193644))))) (node (node (node (node (node (lf 155659) (lf 8412679162496524402732) (lf 155659) (lf 155659)) (node (lf 11745452171) (lf 107758783856700) (lf 11745452171) (lf 11745452171)) (lf 48934106488855) (lf 3309873)) (node (node (lf 9887652990688889487364) (lf 98964100202548) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 33538930286613) (lf 8191102044336818536462) (lf 33538930286613) (lf 33538930286613)) (lf 1859779) (lf 3375473)) (node (node (lf 5972893719) (lf 8486529196882861523002) (lf 5972893719) (lf 5972893719)) (node (lf 1564735) (lf 8191147084731138834454) (lf 1564735) (lf 1564735)) (lf 1958059) (lf 98964099989509)) (node (node (lf 55528894341157) (lf 1022431474152505358) (lf 55528894341157) (lf 55528894341157)) (node (lf 15638012101) (lf 999903577189629984) (lf 15638012101) (lf 15638012101)) (lf 66528440295481) (lf 119855693824090))) (node (node (node (lf 1597587) (lf 94566456688684) (lf 1597587) (lf 1597587)) (node (lf 792728653582860428) (lf 1044959922079203408) (lf 792728653582860428) (lf 792728653582860428)) (lf 9076798002144061571270) (lf 3350935)) (node (node (lf 2214731791) (lf 981886979388424246) (lf 2214731791) (lf 2214731791)) (node (lf 1098979476296319124) (lf 8191246159524894654478) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 108203214782563847118798918) (lf 3219847)) (node (node (lf 14698111123) (lf 1035953265466703950) (lf 14698111123) (lf 14698111123)) (node (lf 1515697) (lf 8191210135125922136086) (lf 1515697) (lf 1515697)) (lf 1941677) (lf 7516635143)) (node (node (lf 30239724216359) (lf 124804636344342) (lf 30239724216359) (lf 30239724216359)) (node (lf 14027366541) (lf 828753594928267302) (lf 14027366541) (lf 14027366541)) (lf 14093884494345342271550) (lf 125352379449349))) (node (node (node (lf 1171591) (lf 981880382318821422) (lf 1171591) (lf 1171591)) (node (lf 7010555477762724118670) (lf 8560262104693537964044) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 12765570287955625000986) (lf 3244369)) (node (node (lf 1812111379) (lf 1026940568519524406) (lf 1812111379) (lf 1812111379)) (node (lf 93696104730988573316399126) (lf 8560081965106489327636) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 62129454227497) (lf 126452897726469)) (node (node (lf 4228128791) (lf 117656200872022) (lf 4228128791) (lf 4228128791)) (node (lf 1026930679425286276) (lf 7674638252865355120666) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 13577312605488510992432) (lf 102262634921989)) (node (node (lf 3825541159) (lf 124805710135328) (lf 3825541159) (lf 3825541159)) (node (lf 1712209) (lf 8560262128882793775160) (lf 1712209) (lf 1712209)) (lf 3293453) (lf 8456699909))) (node (node (node (lf 1384593) (lf 95665968250926) (lf 1384593) (lf 1384593)) (node (lf 11879686313) (lf 693632410088325134) (lf 11879686313) (lf 11879686313)) (lf 6376054863) (lf 3539291)) (node (node (lf 12147957909) (lf 981886979388588090) (lf 12147957909) (lf 12147957909)) (node (lf 33539064487963) (lf 855766396733489174) (lf 33539064487963) (lf 33539064487963)) (lf 893003) (lf 94567060717612)) (node (node (lf 10551960982613844508686) (lf 124803965255692) (lf 10551960982613844508686) (lf 10551960982613844508686)) (node (lf 4899528773) (lf 972874282441244704) (lf 4899528773) (lf 4899528773)) (lf 1859795) (lf 8456355847)) (node (node (lf 15637815465) (lf 1022413883442593828) (lf 15637815465) (lf 15637815465)) (node (lf 14698569923) (lf 8560262142076933308496) (lf 14698569923) (lf 14698569923)) (lf 3227941) (lf 981879282806997036)))) (node (node (node (node (lf 548883) (lf 8412697176895033917484) (lf 548883) (lf 548883)) (node (lf 26941055131685) (lf 118753900298300) (lf 26941055131685) (lf 26941055131685)) (lf 103367511432038389123694614) (lf 3424567)) (node (node (lf 1155211) (lf 963869284760207412) (lf 1155211) (lf 1155211)) (node (lf 11363464596172608782356) (lf 7969786151448175050766) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 13134568226422340206628) (lf 3482023)) (node (node (lf 5972959257) (lf 1035930176930496570) (lf 5972959257) (lf 5972959257)) (node (lf 4228341807) (lf 7969822184643240591382) (lf 4228341807) (lf 4228341807)) (lf 2056363) (lf 98964973010996)) (node (node (lf 99517145063587) (lf 1022401787740766228) (lf 99517145063587) (lf 99517145063587)) (node (lf 1663051) (lf 999913472794427424) (lf 1663051) (lf 1663051)) (lf 1693419988264353848) (lf 119854821228551))) (node (node (node (lf 172037) (lf 837765192095285294) (lf 172037) (lf 172037)) (node (lf 1062946280693858444) (lf 7010438364923710062604) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 9076798002144061472918) (lf 3293509)) (node (node (lf 3288473613) (lf 102262634922038) (lf 3288473613) (lf 3288473613)) (node (lf 34638441930803) (lf 999877188910809102) (lf 34638441930803) (lf 34638441930803)) (lf 135805324288167) (lf 3441021)) (node (node (lf 981886983751221386) (lf 8456634446) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 13356277955) (lf 7969930271034297679894) (lf 13356277955) (lf 13356277955)) (lf 7584211023) (lf 8456159237)) (node (node (lf 88858040197222780681601030) (lf 1022435872735952918) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 129756332376204) (lf 882802288551755824) (lf 129756332376204) (lf 129756332376204)) (lf 3514795) (lf 126452897808486))) (node (node (node (lf 598023) (lf 8412679163596036030510) (lf 598023) (lf 598023)) (node (lf 8781505959783715618958) (lf 5682272792713718054926) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 1126021967331868826) (lf 3424597)) (node (node (lf 10134659219) (lf 119855223881782) (lf 10134659219) (lf 10134659219)) (node (lf 66524279119913) (lf 7969849205141493235732) (lf 66524279119913) (lf 66524279119913)) (lf 66528037642281) (lf 837764092583575557)) (node (node (lf 6375858209) (lf 1026940570264436826) (lf 6375858209) (lf 6375858209)) (node (lf 56630687899719) (lf 7969849208440028119066) (lf 56630687899719) (lf 56630687899719)) (lf 974899) (lf 102263037575175)) (node (node (lf 7046766629) (lf 6644269088) (lf 7046766629) (lf 7046766629)) (node (lf 1513271052884049936) (lf 999917870841004092) (lf 1513271052884049936) (lf 1513271052884049936)) (lf 3277077) (lf 783720901215895596))) (node (node (node (lf 1646761) (lf 963869282075590708) (lf 1646761) (lf 1646761)) (node (lf 3691421747) (lf 693632414114856974) (lf 3691421747) (lf 3691421747)) (lf 14967062742) (lf 3391845)) (node (node (lf 5838675991) (lf 102263037739066) (lf 5838675991) (lf 5838675991)) (node (lf 11584825526706189451290) (lf 999881586956828694) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 909355) (lf 981880385338818606)) (node (node (lf 2617548835) (lf 1022424876948422668) (lf 2617548835) (lf 2617548835)) (node (lf 5436416069) (lf 936849882931986464) (lf 5436416069) (lf 5436416069)) (lf 16443547829) (lf 1035945571099918422)) (node (node (lf 3959791659) (lf 1022424878559035428) (lf 3959791659) (lf 3959791659)) (lf 5973368853) (lf 3211559) (lf 94566456148012)))) (node (node (node (node (lf 1138823) (lf 981879285223211052) (lf 1138823) (lf 1138823)) (node (lf 26941055082509) (lf 1022424880303865918) (lf 26941055082509) (lf 26941055082509)) (lf 122610110881991) (lf 3359035)) (node (node (lf 5301739535) (lf 8486529193584326639668) (lf 5301739535) (lf 5301739535)) (node (lf 101716973740181) (lf 855761998687207438) (lf 101716973740181) (lf 101716973740181)) (lf 134705812644005) (lf 3506547)) (node (node (lf 14563877015) (lf 102263038083130) (lf 14563877015) (lf 14563877015)) (node (lf 69823216672815) (lf 891795194289553430) (lf 69823216672815) (lf 69823216672815)) (lf 7584194661) (lf 9060335670)) (node (node (lf 99517413531813) (lf 81370504724500) (lf 99517413531813) (lf 99517413531813)) (node (lf 1663171) (lf 122052099670048) (lf 1663171) (lf 1663171)) (lf 25502253148) (lf 119855223881735))) (node (node (node (lf 1220741) (lf 95665967775790) (lf 1220741) (lf 1220741)) (node (lf 26941189316623) (lf 1044912086343483404) (lf 26941189316623) (lf 26941189316623)) (lf 5973401625) (lf 3260743)) (node (node (lf 5436219409) (lf 7516831798) (lf 5436219409) (lf 5436219409)) (node (lf 34638441930775) (lf 792714901499150356) (lf 34638441930775) (lf 34638441930775)) (lf 8781695141208057757862) (lf 3383707)) (node (node (lf 1261708) (lf 981902374564741206) (lf 1261708) (lf 1261708)) (node (lf 1613893) (lf 8560289131788860375062) (lf 1613893) (lf 1613893)) (lf 7449927727) (lf 102263641718842)) (node (node (lf 127005338443943) (lf 1022407285701640218) (lf 127005338443943) (lf 127005338443943)) (node (lf 44535523139599) (lf 96763197751344) (lf 44535523139599) (lf 44535523139599)) (lf 3227913) (lf 126452293746693))) (node (node (node (lf 598041) (lf 8412697177994545545262) (lf 598041) (lf 598041)) (node (lf 62125695688721) (lf 675618013457858574) (lf 62125695688721) (lf 62125695688721)) (lf 1826911) (lf 3490135)) (node (node (lf 10403111059) (lf 125352782102582) (lf 10403111059) (lf 10403111059)) (node (lf 11511308765289750265880) (lf 693636810013884438) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 128108541542600) (lf 981879285692973100)) (node (node (lf 4228079631) (lf 119855224062042) (lf 4228079631) (lf 4228079631)) (node (lf 98531217821732469624815622) (lf 1044925280483049504) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 2023669) (lf 125353386082382)) (node (node (lf 11342766245) (lf 138001460477984) (lf 11342766245) (lf 11342766245)) (node (lf 712787) (lf 8560226103384309628990) (lf 712787) (lf 712787)) (lf 3277079) (lf 810742496161595436))) (node (node (node (lf 1812045835) (lf 98964100005940) (lf 1812045835) (lf 1812045835)) (node (lf 12550840499) (lf 78069352366094) (lf 12550840499) (lf 12550840499)) (lf 14899937488) (lf 3424615)) (node (node (lf 83573018345606) (lf 963872582355566650) (lf 83573018345606) (lf 83573018345606)) (node (lf 1126004372998013082) (lf 7305658333195195957270) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 13355938164704931299370) (lf 95666438078510)) (node (node (lf 11208532131) (lf 124804099473422) (lf 11208532131) (lf 11208532131)) (node (lf 7047094345) (lf 104457765879840) (lf 7047094345) (lf 7047094345)) (lf 8121147479) (lf 117656804851798)) (node (node (lf 3959775267) (lf 124806381404208) (lf 3959775267) (lf 3959775267)) (lf 5973254165) (lf 3457325) (lf 8412553061706957799468)))) (node (node (node (node (lf 1204363) (lf 1026915281496997932) (lf 1204363) (lf 1204363)) (node (lf 90673421184014633310388236) (lf 1022435875822960708) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (lf 119311441649815) (lf 3506491)) (node (node (lf 95667176464518) (lf 98964100481076) (lf 95667176464518) (lf 95667176464518)) (node (lf 134702591025301) (lf 7969849201842958352398) (lf 134702591025301) (lf 134702591025301)) (lf 9003074085041039229092) (lf 3424633)) (node (node (lf 972878684850667668) (lf 1026940568519524430) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12819316910) (lf 7305766419586253045782) (lf 12819316910) (lf 12819316910)) (lf 7315693613) (lf 125353386082358)) (node (node (lf 8412490009117514285188) (lf 1022431474555158548) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14698504331) (lf 7010591500505180471332) (lf 14698504331) (lf 14698504331)) (lf 1720444884563640414) (lf 1035953267681312868))) (node (node (node (lf 122887) (lf 8412553062806469427246) (lf 122887) (lf 122887)) (node (lf 91277957943849737030778894) (lf 7010555458514021908492) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 12691900403601495359512) (lf 3457359)) (node (node (lf 11879456909) (lf 1035945568885194806) (lf 11879456909) (lf 11879456909)) (node (lf 34638307581975) (lf 8560027921910960783380) (lf 34638307581975) (lf 34638307581975)) (lf 62129454243941) (lf 3506559)) (node (node (lf 2214813711) (lf 1026938371241181270) (lf 2214813711) (lf 2214813711)) (node (lf 11953940559313576148996) (lf 972862187813208090) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 16040911023) (lf 981886982274367546)) (node (node (lf 1035920284480454790) (lf 124804905271322) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 52232104501263) (lf 855780692398161968) (lf 52232104501263) (lf 52232104501263)) (lf 3178765) (lf 8456634373))) (node (node (node (lf 1384583) (lf 8486529190285791756334) (lf 1384583) (lf 1384583)) (node (lf 11216124826914795094032) (lf 7969669057857863204878) (lf 11216124826914795094032) (lf 11216124826914795094032)) (lf 69825364451407) (lf 3391835)) (node (node (lf 14161240211) (lf 8053981238) (lf 14161240211) (lf 14161240211)) (node (lf 101716906541208) (lf 8191048005539336503318) (lf 101716906541208) (lf 101716906541208)) (lf 128108541313192) (lf 1035922479140667397)) (node (node (lf 6375530511) (lf 125352782200932) (lf 6375530511) (lf 6375530511)) (node (lf 1035937878814244998) (lf 828759092217905184) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 2007219) (lf 9060614222)) (node (node (lf 11879653541) (lf 124809065988128) (lf 11879653541) (lf 11879653541)) (node (lf 6107619411) (lf 936857580318883910) (lf 6107619411) (lf 6107619411)) (lf 3211553) (lf 810742499382820908))) (node (node (node (lf 11476787339) (lf 8043618184630142189620) (lf 11476787339) (lf 11476787339)) (node (lf 12550824083) (lf 78071499849742) (lf 12550824083) (lf 12550824083)) (lf 811075) (lf 3359083)) (node (node (lf 1253401) (lf 8486484160886587736122) (lf 1253401) (lf 1253401)) (node (lf 4094124085) (lf 7010555464011580047382) (lf 4094124085) (lf 4094124085)) (lf 1941707) (lf 963869285364187188)) (node (node (lf 8338730055520019054755) (lf 78071969841166) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14564270279) (lf 891817184522125344) (lf 14564270279) (lf 14564270279)) (lf 8523800631) (lf 1026940570734198874)) (node (node (lf 12550774955) (lf 124806918275128) (lf 12550774955) (lf 12550774955)) (lf 1531274456344330260) (lf 3457327) (lf 1026915279751987244))))))
set_option maxRecDepth 524288 in
private def p19182 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4e2d58012891f11ec247449188f61242665c04d199531560248c5498fb011c63e4c938a4e324a624c04b189119fe241867e988f00dc62342ad809a0ab2646c049191931c629c8c7085e716541794c4183ae3102614c1e9185106ee02581ba837f012c0df4361809a0d821b1c04d06c50d7e026835e86bb01341ae419f8072067a228c59308a1113e2c9844e85f7165417d444d8b261132229c59308a505fe244817e866b121c19a40a1808e028225dc485097503e602480f881fb012407e40fb809203ea04fc047013d026e023809a813b011c04e40e9806e03a207bc04901ed127e241849e8973121425c44b7890a12da25ac485096912ce24284b2833b00e40ce41a1807206820d1c03903450d1e01d834685eb165417a44a189061282650c593194106f602581bc8b5316a40094ccd8a16082c104856d17e30f8c1f2802a8c832e945d582bb15f914ce29984a8878314e41e085a717e21902665c33306bd3326023804b0495312e29d846b01323094625823e998f147c0c3821c998b01342144b4196822bb40a88a7e99870c44660c53b17d50b5e08582d68c13147423d866d0c121aa4248829307f2167265fc51d0b3117de34785f6989b0e445fc4c0f83e6303a5f5c599189a2faa31fc68f0c7d32f622d859e8c2f00dc01a813a8b6316c430b4c239846155265cc05b1972022a339c68f0ce532d629984a68b6f1a642db805a995b32b402d4caf80b632bc0c447438ce21a8435745d38d4a174a349c6ad0d261552382c74305fe1c122eaccb50ba9173635385cc99771f7c17f87fa997317042da4cb78bc205aa307c6a10c1d1a5635086950aa9196634c8658996b1a642f045c18d4e1702659c2bb05ad32c63c0877f00e132be2f285b4995b16dc34c86468bcf1a642f34cab83de0c041764ca9820a04442064ca7991e2fe2652c1cb0311318e13f827d18f5188631086290ccd317e2c18c6298b307bc0fb81888cab1a8432a46b58c52188233cc68f0cf114561868c5889fb09cc18582e8885f227c451842f09fa317a217c8a30a5a10bc44085150626169228ac8a3085e220428a86b50d6e1aa4293859906021f725f5c6b50c2e16842a782e889fb228c21788810a2a13f41f0888d0afa149c3ee889f060214b42cc86a90d6e1ad4234859e89fb13fc27e844d08ae114c09088a3085e22041898c3f0a4e1f7232fcc210d5116b609682f6895711f4255442f910e14e4217865f0b5a1ae45f54ca38af614cc2cf4ca18a12159c2294c6381e60b1a384c353094d10be384842f025a318a384c42f0e161c2417c8c639126318c5fc4c7d8176027262ec38700e12fae2178c5c85f316545f582f917de09f413f8c7c8b7316e402d4beb8b2a1444104820b17d5327e2f086118d32184230ac6690c2932761ef840c8d0714b42cf44f78d0613da5f6c59508a2113c2888bec8d5716b43554c9b812604da2d8c5b10d52166217bc595040a0c7417b4c85990a1952604c5271811324e0ff8c088cbb324c32e4c998d6e197264bc5390b49325635a8c938b621aa42cb4c918afe168a647c4e70b2d323606b80fc9917165417b4c89859231461288328885f31444514429885e15842144c878a7615fc18b85a098bf317c4494c858d421aea641c57b0a66168233fc1dd03ae127a0dec485091206f2332c5b10cfe13da2d7c5af0cc932062ca82f898ef165463b4c1988be165c35485b10cba1ad460c4c7f8d5a197a63ec39f073a00aa63dc39b072e00aa63cc52d0636169262dc52718b531de09282f898eb19dc35d4c73890e12240154c718afa11942cf4c5d98ba167a637c54718db1aac356868898d72fd434345fb8a3631842a385fb0d6e1a1a634c52d0b41319e24185251869319662686b498c70e4444346778d4219da630c1ed04a608e2340c68109ed12ae1a984aa98bf117c4434c5d8afe21da62dc0930459316613982e898af07cc13982f098ab045c07b4c5387ae102a628c46b110d313e32e8c4d8d6e1aa22ffc68f0bfd312e2ff868f0d7931260dd853f037d311e06780e885af0b5c02d86130b731a142dc42ad865e0d7a151c03903ae05dc0d040d58546157c15640d381aa034c2b642f384ee0bca208c411083215b2622c037023201c2621c177033e06742b782a6988305dc0cf4c39809a30e261fc30105d530f65bf836d171130ee61a85130b2604ba61cc33306b930de1bd837d075530d62ca81ff0a2530ce0048001042a0622618c04b03b601c2617c1d105a530b60fd85270732144a615c04d070201c2614c38b09bd179635385e4984f0f440384c258afe0c642d34c238d2a1a8430d4c218d6e185a60fc2730afe0bc460ecc130b41306e1648328981b11ec28f8c0c893b120c24e4c0b8b26302a60cc5390722167c2a68444982f048c1784c15868600aa30cc52106061662175c2eb0b621aa460386190b5a1ae42d284e30b31304e35c8c118d5a1862175c6170d6a0bac2a785a2981f09c41744c0d830e1242605c39908a53026049822a980f0bb4602c4e90b31300e2ca82f29803197432f85b10b5a1aa435c859709c6167a5ffc53b03da16845fec4f70d721a06356868097f709cc1774bf987b211542224bf782460bb25fac6b70d692fce290859697e316bc35f4bef88a62fb62b582f897d7114c1f383e9005513660f981ef0f9d135e26b806f09b1) (ReplayFast.packedGroup 6 0xdc45be8365055a0dd45c0836b16fe0de45c484a3095a12c45ad83d306d62dfc1b88b7d009a0dd45c08379171211044ea89d70bae078c0f383a707420e945aa8b631466144c0b7821700fe014c02c823700ea06c404385c10bdd1766211835c888311045c1837116fa0dac5bf832f06ea2e041bc8b8900ae014c02c8365068e0e9c24c835d06be28cc5aa8401094612c45ad816f1aba2ae4089811915ce2db415d81b30bde17cc2e085d901ea001c0444d5d88822e0c1fa8b8480ff29e403f809c9ab3014402785a902de06fc5ad4d2f9a5e0222220c4411ab2356e23a8b808b8b0a2407185cf0b8a17a40448009031935661b2836906de2dfc32b8b7c9aaf057c53c4d5582be2b9a24ac495068d354e2e080889aa301e405c809c8aa3152c2a88c138b42304c1744d4f845608b46a6c1df034131be637859698bb05bc0c681b30916128c26e45d780763172007c5b900b6175c31680f5001e0d526a5c65b0b19352627185a09a8f16ec34d4d458152029c5b24d43816a02ac5394d4186ea289a69fc5210b3134f62bd8c8318ea1a3269dc1f3047534e632d86ba9a6f05bc0c44225844a067a69ac1ad0d3134ce0a88a7885f70bec13f80fc9a630f5c6874d2f8b8a173a696c0d701f134ae13782c29a5307b464e4d238cce16bc35a86bf1a45349e18c8c909a4b09bc34a4d23862616942d184ef0a9e0bc2690c31b1a41303e17f8c0e9a4314ec2d24d1f8aea1a5268ec30f03e6305a0fdc1fb0455346e09182ee9a33165c63285a2999b3334640444589e21112681c5211a05345e1ec84469a2b0c746744d138afe15e44b14d118a723092687c0f31a1b10d42064d0b822603da684c2771901341e0cd849e9a0b0c946494d0386061672680c27705e933fe159869499d308141794ce783de0c0427e4c9d813214f411d4c5f8126149c0fd82610455307e09e81411645300e2dd86a897f309cc62f4aad81ce01c246cc0f3193922b6288822a90eb03cc2c18c9c8e4b045c07d42eb8412300a141c277054d03be14188e1183e238407787290e4a0e6465a845107ce0fa4090812d025600ac456831305d630fc17f87eb10ea23060c881fd18b519ee23a867b116f2ccc0a28aac8cf711d45c944d187ae33a2141c8cb07b2237c470857308c61c9a077cbf911be11b446088e1116e31c435c86ab0d76196c32a864f0d7a19cc2be847308ae1c94673843507ae23642c7858b081603bc26882c9097a0d24469847b0a3a32fc34a826d050619ec43a8491054a0e64419833718820eac27c84b699fb0e644194cfb825a302a67cc1ef04e20bba65cc2770ad92fe646588e108ae22dc46f85390ae62fe21a5c573069532a628e8596990b0f643934bf98722167c35c8c7f17f1315e042822298030c7465c48338a4e024c1d7472788aa0d2e6538c01088a1ae41a54723990a10321a8c6290c8d0d2e276859e83eb12f41a484b283e307fc0968c8081df230463886bf0bb61aec32d86550d7a17fc2be855d0aae14e4391872707ae237c21a858b0b1e102c20684bd03aa0d241a8834b096612e4282853f034a114c41981210636026411f8167047a07c40fa80b301dd19ee0c082c9050a315a268c48b094610d41eb858b0b1e102c20684bd06da32a40ea834906a203c4268867b0b9a188c677856109161ca439283990a460cfc229849d093e0ff41a180e30c3204ac09387eb032600aa677c4b3097213e429f867f19de06ea67bcc650b3133d629f84b299e705ec0ce4cf1825a0be2677c177093d195e197835c8aab195c2aa4ced812201c2675c1dd037533a621a840a99cf0d4c2c08457086a0f5c20586550d7631c44704ce58d2e162c671c6510d35338629183450939337e16482a499bb01f404d4cdb8d561a7266cc0d719af045407b4cd583fe3202669c07d01413346627859c999f14842ce4cb9840a300a299c1d5038e14ca653cc7f0d56329a65ac3990899329603e8c7c98c301f404e4c5984ca098c0384c57854a21d2625c1e709b5310e1ec8c3387221112134c26904ce01c260fc46b116d2fbe06b80f68e1311b41f0844c8d6f07cc17846ad83ce137a04fc0bb013d03be07780f10d4f16a42d546a5886a162a350c02d197117ee12985fa8d3f00e46214699862a312a34bc5810e111a462ca8bee8d1f0c3460f453388fa14ca346c47d19691a160188c588cfb00c465246758a623182338c30918ad19be0e58c32891b11ec24640e3805e038a253c47d094d062e018818a831b00c40c641898062062219fc033067d021e0168086811300b4044408b805a022a07ac04101e906c602181b08367010c0d941af808606ba1abc04506ad0d560228354895311f4254466b8d5a19ba2ddc6b70b75194635b86748c931adc328460d8d6e18322f4c6850bd1171634285c48c0b1a1430246378d0a192231ac6850c6d17c634c85f08c531a6431a45f98c5217e22eec6290bb9195e33586568bb719ac2ed44f78d1e13da334c68f0d19196e350869e8c171a84305464f8d42193a318c6a10ce1189e31386308c97189c33e463b8c4e196a31cc6270c9518b631386388c0f19a430345f38cd217ca2f5c6690bd5188e353862c8bdb1a9c31143958d4a0e522d4c6a50b5116f635285ec8aab1a5c2aa45bb8d2215521cac63b0729016e2de805a8b6b16ec02d45b38b6a016a2d5c5b300b5)) (q (ReplayFast.packedGroup 6 0x12c425784a317620ce4195849706ae0a046b7863281b7045421280db13ee27e46ca8ba503862e6c14a858501f5365606b8b45038200940dd8b610c5205046cf8a88884b07040128425177607246ca4425819e2b040e089f713f2109419c856f1b4213726cec629013a2a22212c0cf01ae2d1406c8557054e2d8408a81431b3a10945dc4da1871a0e1c5da83f7175d36560df8ba48c8b2a24314c145027e2bf406b8b4486ab191c32286290b8236541b483549b3f09145d64d9d827a03ec57e4d9b86fe0d726ccc5df02d5365e06780f89b2b002c044404f808a013a14ec015003201c214ac29d052a15b26c9c36907720f326c8c1e909b90a5e0748297053e15b2696c41b1a5906c61c381b09ad7075c6b54d2d822e34b26c7c0c70512038a004c3870011125e24b82a29b1b045c20d80f89b1716d430a82d29b13035c62a4d87839a0adc1694635838605bc0c640038c6a16e400183548caf0dec32b49ff80660dc42dc49ed815a1a824f4c07d18e526564f689e913fe0a2c4ca4987814e261a6c2c54313b935fe058808a944f35fc511836f144d360e08781091341026e05c809a9b0300e401a822c9a9b120c2448d4c93db27b44cc8285132527b6143828913d935fe1bb8373143932be0b78cae813701e404d407f8a8601fa1b3c51706cd2276260889c9aef120c2448d769afb13d42244d7b890612240f181a09af3120c243834680ff08dc03f4d7783c206826bac483090a01b403584da824f04ac093802a9ae714b42b985a0874315bc1d0435186aa0d441e64d7189f21404126432f865e0d1a6b7c5cd01c535b60ed81be988f044c6234d6b82ee06726b4c1d903ce12e2175c27d05d5359e25d8ceb0965359625081e30939358e291834309413586293822c9abf0e64228472787b2117c3934d5d8afe1682220c4410d35356e67b859e8d2f11f434b4d5982ba29da619c597189e30ca66dc59719b6162a672c52f08fa130c6724d57822a03ea6aac6510d51352e03280f6997b15f465e4d078b6e32da66fc4c50b1531be22a8c1898a31aec32d858a987b11b465a44ad895a162a1f7c5a109de0ba2147c60b0cb61a5414783ef0b1d30e62c6865b0d1530ae2c284b2970b09bc2dd4b7f83de0ba255cc4bd13af09442a3467d82ee06ea1b3c52d0ae613141b385a08cd71af435d86730cb6123c2c6818119bd181e2b182a48927124c35e42298336149411445ef8cd61a222e3cd4b0d7516fe262848c895b19ac34e449b97ea168224cc27b01ca0a9a249c6690a8d11065fa859e88270bfc2cc43b398d6167a1d2c3e118150e862928d0686cf31ac2a2433981b603642b641b7836e16aa12ec3b309fe0eb2118c0e305a618542e841b78b7a06bc118809a82f7140428883ae810f15bc250407f8b6a181c12e405789f214141d740518a3231ba027c36d0b6d00460f4838d09c1001e1b2807f1706001c5b1801101822e041b78b7d06ee2e241b48b7f065e013c05f80bb14f20ebc02b8c38809f124c1a3401180222df41b7804e8023001c5b18441007600445c0836906ee2dfc5c481e71855001e0438b7f06d22e040038a3306ce0142043c08706ca00445c0836f055a2df2043c07f170611041b28443000e28cc0438365088201fc5c18035082e107c1ad817b185613541a38b7d06de356a0bdcae7170e02e46ab40d384f60b7a043cb8906ee0dcc5c08051874e2df2003c07f170611041b289d513ae02140038b55007201440db8b89187a0ddc1b9804d17022df4197834709360d7420e84130ada05ec0438a7901a600ac03e8132836f001c5aa803908820d940f181b716fa06c400e832f1ac201c20dbc00716aa078c01c844106ce0dbc5bf8b81185602f453c836716fe01fc5c1844106ca021c221416d81ba15b2069c01f003202f404d80710cae0ab429f81b7083a12d2043c07f1706015e20b841f1aaa2e1a029c1e3004a034c1508497034101460288085026d01460038b5504a2110406880e905360ca2004c49909c1001e02882170012001c55c805303d23142029c03708820d94615807116fe012c1b38b5b16fa05bc0b6400780a20024220800702de2d6c02581dd0bae014c5be400780a2002410b8441000e0a245b681e900a62df40b685d680a70fe45c2400780ae014c02c81890bd617442e380e3000e021a0b6c05300b20d94023801d14f20d1c03a848b074901465c48377009f2e04008c07f08ea2e0a004c00917120ddc6af400980222ae40048b7d06de2e0405e8a7900ea0d9c5bf8067042e01fc5c1844100a60d9402880870b7e013c0628ae7083e110a028c00916fa0dbc5c080bd14f201d4256800916fa0d9c5bf806706ca05bc2f78b5a802300245be836f170202f453c8075042e014c1d0806700122df41b78b81017a29e4008800d0186085c220867d050203a2008c07506ce2dfc10b805300b2021c2e185bf0bce013c0c5816d002205bc5ad84b11ab1013e1b38b7f00a2013c1b2848b067216a40b78b5b0962136a004c21700a601641b28d5d001201d453c80bd17020da45bf832f068e122c0c585e70b86022a6aecd5d06ca0d1c1978d6196fe0da46afc3d317013576033821700a601641b2848b010e170c2f3818b02de2d6c1e98b8106d22dfc2f7c4b109bd12b610b805300b20e960c583a18bce170c04341b189320d1a03fc36b16fe) (ReplayFast.packedGroup 6 0x17dc1104db7878e0eaa224c61b089213c434a4d81812636c46c040138bd6004a672c27919c936d606880e89b67198433386950d6a13cc1784db181ce2aca6c0c5270a0e015c6b08d81032e309a6d7cb991506057c5784ce583fa3392116c4ff0a2208b26d6c33704b90dee6a88136844f09741bd82269b5704bc068813a9b5305345454d0d8aee343260ac3551829369e1e883469b4b03940974d258af234925cbcb691672055457045fd98fe17f25b9c19104592c46575815f14f92aee53b8ae502be2dea53fca7f15da057c5cb435d95760d7458d4abb8292051454c49f993f22dcc571815f14e927e64fc8b11029a2952559c0930275292e5598abb02be292a6d1c3d908c236861c8844a9b3f05345294d9d8986151a5a2cbb902862d125dfc56f177d365e221847687530fe456743a387460ea4289460d8586183434d45ef8a2e13142df85ef0a8d335e66b80f701ce0a9a6cac5310a8d30560ca82a4977f148c24e8c15093d2ef602d863907992b0e5df8ac307ea2ef26c7c577086a163a6c3c4670d3d359608d80e89a9f13146a74d5d809a0d6c0154d5798c208ea6a7c4c312b535162bc85771189350e1ec84489a6f24bc4ab84591289338e2ba852b098612a4671858c9a63146c1104d2f84ba0ebc01d8c7a9a230f643494c15832a3052250c4a11aca0672303c5570c0d09263398669091e08542a341138a7e092455c84b481f7355c07d8113054d114628e848e889f343c093844f08a20fa41cf802a9a1f0f9c1ce844c99ef0e640498527076133960c8817e984f0f4c61349ff81ca04d211fc4931ae6095412b86bd13fe17fc021803f047d13f62cc865f09f927fe6b986bd0ce616fc35d865b092613142b98cd50b1604444ff8613185d33562628ccd8b8e35ca249c52d0a2e35cc2628492999707b46634c3d898a31da0b6c53b08d602640b685a687c30f8461e4cb98a4e353a61ccc390a8d32de18b8c771a7235ca653c30303da094c30c8cc70bf317e43594c9599ee1682607c4130cbe303a5bfc27105fa2dfa63bc2cb0af21632286c5951999020e286808293ef14644fb46418a32190203ac0b100e90a5e08c8296800701140014231821608c262ec5831a1d19ee239867a973715fc5cd4c418ae6356a2a8c4eb0aa11a7e2c18d308bf714c42fd41d783ae1a7a560c273158130d62968d5c983b042c6c744b188aa329a08bc1170961078e0898d968013078c0044697838634da2dfc5170b7d176629a869686fb0df42ec422583be0892609c0ab1a892ff605b8d428a6715ec2994bbb88d63442346c57b0d1919f60eb867c865f0dec1974bb1870a35e25d7c37d19950ab61bd82ac974b00e46204b9b861a307428a4ac183de0c341744a3d88fa2ff4641408380a6020c09749f9828a052454a49f7992a35721aac27b06a9191663d8c6318ed190667b8d5c833715bc0cd8c5b1ac608040fe802b04f6039415544e389c613a46094633813214f418d846b0b4e1af42ff863f047e13d41e246298a7e12da2e2c1df033916f61c585ab83ce1382258c42101f112be1ba80b70b550e261c48442892f161425c44958082041c2db441d80de01a420cc53f04d5105e05e8c60875b02ec66e408181060204289435d829a295a1aac27900550a762ca8cb8849f335461a824782520494639423b849e141c123422f8a6208ea113c3ad075e148c197416d82ce176c35f40df8b0210d467240d38a32104a052c1f30d1d01d66c983b906a9015605a8d0680a7037c0b6402780ea009a007c00f16c1009e0528088801f003c03384b0802b00cc1b785b8801f003c06880cf168a367c57e400f801e034c5da400f96c2003c5d8837f004e0d7420f8417092e2bf2007cb61001e2ecc00f862901ba2a22007c015001e2eec560802f00a62d8405a804f196d005600a8ac0801f2b04007801582122d82007c00f00aa2e6c5608019002a034c5da838d16c2089c03880b90c89089e5b0838d00a6030c0128117023a2bf45d5828901c6172c2e785d10b7a17a430a8d87175a089c0dd82450c89089e5d2864118b9034e0698ac0801f003c51e40dd817a0272007cac1001e2ed4069c3f5176d003e5608027071a2edc1fc8baf092a0d1c245838d00aa2e6c5608053018627dc4fc822715fa0404007811d16c22eac05685c4801f2b044fc89f7071a089c57e810100aa2e6c00f8019002a009414e844301462fc41e98bb3001e15b406e80d3168a2eac03b8d2f1b1d003e2008ac115fa04040208055005e014c0128563083a161420c82ab176206fc5dc863306d219041dc800e844f045c19c8421088506c61138501045d015656080551b2a2eba02ac0270361014e02a8bab03aa2eec0e68b9b038e2e940e0802513ee27e46ce8053095e06fa6cfc13d16c136760138055175607345cd81d5177606c45d78ac11b2b0fe45db405580aa2bf45b0814706462eb2319c11d05bd12c600f8d9c892f05245dc4425870e0d1a195c11d022b0e3422140db87020d7202ac1c100aa2eac08a80da80ab033c5608027039a07545cd8bbb03622ebc02a8117065501560ea8bbb004e07345cd81b1175e033c560805506570fdc5da4055804e07345cd81d5177606c45d7838d0886070420080551756036e06d82de80ab033c560805900aa0704061802513ee27e40e381cd03aa2e945cd8bbb037e))) (q (q (ReplayFast.packedGroup 6 0x15bc291848317e20f9c072827b093204d42b683270106386c287c50f04990f9e2918c7b1c6600aa12cc9010e4e23aa099c13304b10e962bc82cb04de183217ccdfd111504ce0968133026a0bdc67882f917da0e940708061003a012c0268ca11a120e6467d845708e60c1c28085070aba15841d584bb068e0f9c3208c910efa1da406f87b88c831af435d8679093a1bb46a4876e87cf1f146fe8772879314ac70242af89861a3212cc2590af20f846f68319122a1d343a888fb086a0abc6af8cb5089e15742b583e705920b2c1e4888287cf0f8447d84351bce1a6c324873b0d3d0abe079843507ae15e422b84710d3e26b432986490d261a6c157425987ce0c8c2bc83e11bda0c7c62f8641122a1d343a888fb0ff60f5c21a80f304b2357c65a844f0aba15ac1e4888305960c0c4fe8a1887931d443a682a7054a04c40738195031e24346138dad095909663a7874b122a0c8c23884731c562c3c5758b2f11de02dc12c82cd0792341a320c3e11c4a37f46b986bb0cb61af433486730a5a0f841cc85790e721cf43f986410a3227dc18185fd10fa23cc2b7849912da0f1c23985451abe12f40958bbe92db15bc24c8523075e0eac0478343182a00aa1f3c3e707c223ec21a80f31bda2c8c2388b270e77119c4774513813211ac55043e78af20f847128d730d761ae432d86ab07ce37f443e873b13ee0b2c63b8e0d0c32163c26784cd0fe60fac0498d2512da27b44e943e787c238941f38d730d76196c32a86bd0bfe19cc1f085791c421ce439e89f70bfa23cc0cd87f303da094c64e88e487cf37f41f08e251ae61aec32d86bd0cd219cc29683990b2615e439c873d107614644fb8e050bfa23d447984850a7e148c28983e70406113c09384731c670d0c1d54e259bfa23da173c6ab191e0b9c2cd4d2b859634aa6d9c2730602339c703861a9afb138c64a44e587b21392277c6a909de308428a421f83da094c10f4c2b8a7e30aa46cc579086a117446c42f9825a04cc09a82f900323892224c273024636cc2248d7c81b3036407e4e2f9c5e0ba2718c30119ce38be32f859c9b4736cc6d14c1788ba305a62ec4b10ca5139622a849b98ba1394275849b0b2d18363068d8e9c5b04843384e2b864a2c0a6fece2108d219546fe4dcb85960bfc20984fd0d5e13cc6e54dd18a32165c60186b10d5e19cc32d8dd08c8314b43204c2384e604846468671135a308a6f6c0fd191a37b2714c4c504910a36305828c87df0bfc1f74e278a32165a712c05d01d1388e032826a980711ec6018ca89c2f0b2c6e545518ae6385a1f7c2cb061a09cc2b983ef0aa2372a359c6b31ae5387e1eb8e150d76195432d8e1e9c4311a434f44458d5e1aa434a8c990889387e2bc84351b1e0adc2064dd78406375a70ec303192934d60f68d349c37354420b83ae93ef14b44fb4d7d9afa0bc26e8c4c51ba138661f884ac8b7f07bc1808e030cbe0ba2256c4c5095a16fa70bc463182d35260d684a8982f0c2c13983d9024636cc22584f509e2308c60b4c5d8d261a5435c86af1a910abe1578d8e943318645c286a88aab09cc21a83d70af20c2c62e8a190aa936ce1858273024636ca70ac5730d0537c61eb8df097ef09c414946b58636168224ec43507ae193c32d83fd093a1a92359c4c508f615cc35e86bb0ce6196c6e886948c3f053454b45af824611545fb861f0d6a16bc3598e149ba70e446e94e158b3a139c6a145258a4a0a8a0b2c43d0b1e043408281649c2703c41184d499a92165a708cd5d1c1f0d0c19a4e0d887a0b442c74e0b8a7211ac2cf4e098242302a661c30103de14846614c8f98fe1aac6478d4283eb15dc21a83d70caa196c20581f50d49381e1eb84350aee283c34a4d1f8cb615d42618d1f07d6162a702c4c31b8a32242a34e03860234fa700cc211a3537fe09a813b00f604ba607c30f181d37f635d8c909957197c6554dfb8a22114a57fc039006e0aaa545cb6315fe0514545450d8b0a1432691c12308c6348c2234df988b632126fbc53b0b4136f62968519192917f626285bf07e6162a24dc49b0d510fbe30d86bb07dd154627985508acb15cc215c46319090f9621584290aca159c1f283e3009a17f2040c081025d32860968d00851f0a3c357465d88aa19746e643e78732302c65083e707d217f66de8512849f17f464e419184ee07fc1278c5b032219126fac121026937ae21a8dea857b0af434a4df3845a0ec25c2c579170937c62bb8d470d4937be1648d8e9bdb0fa46054deb86a6102a686c3d71a1937a61cc83ae9bc337843574de78b1e37962bc88b09bc704b41028d089bc3196c6c7422184421ac26efc58b07e6123262bc18118ad347e23e8d1e9b4f0ebc6d383b09bbb0d542b64ddb88e620ca6ecc3c708ed116622c8c4c9baf06e40894133806a00dc0994dd588aa345a6a1c4551a85127625e833709390fee08583fa847b010c01f823c9ba714f427b4dbb87ae36ea6e8c58b07da16fa6e7c04b009a12ea6cec52b1b39373622a8c4388c2310a6e5c57904de0a3a254c52b098615d42544dc9825a0e926e3c82b0742215a1ffc02f00660ffa6e2c4c30aea16326d1c1231b45370e29785469b8333dc4198dbf88e60f4468783469b7b081c101802a9b77160c34a44a1812605ec60441d783ae0352014c029068612826dcc34704b91a962bb86a48443) (ReplayFast.packedGroup 6 0x340c1818187051a1aba195c4510e8632a2178c593185900a62918028836f010c0db427b87b21122040c0930a4e2acc09b80d10101034e178805304e60f241d2832b01a60c2c2df83e504f61f7a1f2c3a50656034c1d2843507ae0bc4029857904e61c4c38784af089e0c2c2df87df0126064c0fe8d6086570bc4029832b11410e96178855100a6251444785191b95034e1658de101a50cae18580f307490bc6029855105e213b41f284350af209cc1cc832b08ae11c4239861710660fac277850f103e1b9c279450f9c060c0470386ae87d7014c6d98824865713b42a88ded0732014c17883e5086a15e41398cb51abe15742b583e902562bfc28784ef061616fc1f584751066207c3738bbf065625b21f5c0f3061610d41eb855100a615e41398b331846119c1f588030ed2066a287ccb50aba15ac57f8d5f02560fa42b3839904e61f14227830b0b7e20946c0852703fa30ea1f2c2730ef21df41cc830b0b7e0f9440644f38a1e1552276c0530aa20bc42cd84350bb215e4139845512ae1e643ca84ef0a3215b44a784f309da15bc0cd85230d5e1aa440b849d18420c040708df517f5166e22a89388a0704fc69d44e38986130444c42f18a061544029857904e637b417883d7128a1de43be85191ba238c46e5893f101a066c44742f180a615e41398c0309c61abc3548695184213cc4f089b104e60c2c09e82f089c7165c2cd8bf30a320bfc27145d987b20f5c49c45d7865e12ca1f5c5bf07d515461f083c889df386422c44ad812606c2224c45508910fae40f8c5f10c50f2602983c912ae14643cc879507d611ec4a784ed0d52308427743eb80a60f244ab85190f321e542bc82730a0615b41f583f1095a253c27686af0d52196c610858f05962254673855089db1e643ca84131c0613b22b6c5190f321e5434985bb0d3a19b435485fd0826380c276894e8aa3066c40b450380a60f244ab85190b2e1aa4610857904e637444a787990f2a13be6738dcb09db205c0cd889488930c2c22444e389da257a1e4c455079209cc1ec857909c50f2622a83c907b2014c2bc827305fe0c0427685190b2e1abc3548695193213c40918d4289db1f143e088a103362092271ca110b761aa42cd43c988aa09cc2bc805309c60f2449444e387b2300a26ac52f124912be450889b08b311ec6a38cde87df07cc17443c987b2368a17cc1a502250b7e29685448523164c242853f1859062e0c58290858f010c02082c684530e8455c8228853737d405240538aa20b8402942078a0a0ec20fbc4ed089507ae26185d882cb09cc18684e30b3213bc6be41138b0a14fc25a409780ce019416f4087853604ea041c5470a8a12bc2c54053822609cc18682f900a6025c6b980870105025e0998934810f0c3413986b30b7e04cc3b5876d1266066c402405380a6021c1f78890810f0c341398d7301071ae460885bf07de1f6c62f8093010e20aa029c459061a35cc35d827313ee347c28c85bf0d72304432d86bd0cd21acc29682810af2014c10384bd0106317c0498dc7010f38b409b4083897a0c346b986bb04e627dc68f85bf0d66204436d86d50dae203c36c85850ade148c67787fd19c2127c1a481990106048409b813501222ab2041c46b099a133c1868d730d7e176c35d865b0d7a18fc29682730af21a3c0b284f309ea07e40fb8695078a0f741ed80970d4d014e23983c90c2e204436d880f090a1614291864100a604dc09a809101ca039c1f38bbf032a13542eb808680a7148c320856f0db60484041812f0d1e19c44b68e1b00a607ac3e68323064e140c126445984e60c342df881308b2317c049831f10b204dc4908cd30a251166139830d0b7e204c23983c98a4e2acc64d86411b490be608983e107920be41868d7307de09cc2df86bb0a5a15e409987d904f6116217cc30d07de0be21e4c3c90225116613984588a1f0c8c4b643e5833637021e4c3e104e60c342df81330af20f2429686b31ae61aec1f28459996a357c1ea81210d2a13cc34743e588e6185c1cc8833100e1b4c291896d07560ebc16e82db068a33b21e4c273061a16fc3b8877310120f24460844e879309cc18685bf101209ee2398cfc814b14ec0524133863237f2089c133022609ec482891511f6146422a85970d52326422c88ee84f715e413d83c9190a1c9c22d88e4879323c46fe8e1f08ca239a13dc9011bf223da089c13302260c6413d439b8a32165c357865b0b1a322402841138266044c13dc905122a115412cc5190b2e1aa464c8dcd11dd044e2bc82591ae61ae435586bb0cb61af433485ff0ce614b42bc89f708aa17f447e84550a32196c2bc811310fe0b2c30c858f0fea0fac62f80931a4a20f418f813711ce334c04c89808227148c39f87410af215bc306811306460c7c24c8dff01ce03dc10384bd09862efc47f839b0c82161429f847507c9081e2c5854508623762089c7410e7e066c3fa83c911fe044c41e865311cd044e2c2856f0a46375c13d801f040e19046ff811307a20f4c073867f00e109ee29f85850ade120c5f8873901ca09ec24c813b0ada0c9c6a8850e8e732fc463d8e11005518363a0873f03361fd42b7852308e6239c3208653107a1834191896d09320e5c60a8c7a8c1b1cfc3a083c90c1a23fa329c2531a5118362c285230c82375c29f860c8c83023c1cd83ae8c1b)) (q (ReplayFast.packedGroup 6 0x157467d42e78ade0c142b783510ade0a7c17381b506220d62173c45507b2256c48385730a760c4424d82e70b410e1e6c0808086b315d42728c8305cf0b9c35c4351921a23f42b98358860b23f4178c0d3118d0a7e2b7829f10c60a7c2b78d1503690a7e14f82f11a2a0c1c2b9856f0aba0c1464186bb0d7219541a8835911fa0f8465a88f308ae0f5c21a840b06a623a21accc8508be23a21a8c6ab065b380c069856f18be1fa2182c4b101a62342178c29f060a0bc42b2856f19d223f41f088f3026622a2178c56f0aca0cb435c86ab1c0615bc1788c5f101d0bc635c86ab1c06034c2b7855b0e3e0bc43f4432d8ae6320c2d08539124d0b9e22a82e6860b0a7c674856f06260c6445442e39a2a23f214fc56f10be15bc14f846b10910a7e2b98c851946215c35d865507c2213c42483d71bd50a6e2ba85190986336a14ac90901a6234a110c519095235542cb42118a72117c2cf4001800215bc22a894b194215bc48481d780a603ba0bac6bd0d7619cc32d84f28023145c26282b0800315740088cb500223284000856f08ae11cc238846d0c2e05d449e88d5121625842be8165073220cc180881c82eb32840ba88e3122e0e64419830b04e616fc41341758a5a328402b85a51942015c28c86bd0d7219cc60886ab03ae08440798ded02e9084647c83991066339c40541d78e5a22bc2768e030fd905d65918ae716420fcc08780b5091a2c74248816b098e0cbc01885e1009e2c7a02bc313063222ba000c45500ae00042b78174810b157465a40578ade015c26b80110aba328428c84b103ae32d4262847b194212c422b847108da02144a084351be22f6c1718bd0810b13140428c8903cd075e3cf879d12b632d460584ed0626115c0908c3f1031015e0088ca10ade157402b82c903ae13140da8cb507c2115c70a86bb0cb6363c47980d31179075e0088057053e0b741938ca10ade04d4095813b006a0b242ae8cb507c22acc048845708e611c404e81d703ce06d40d78d450a321634351869d0ce61aac246859907e20fcc1fc8e2908b22b3c17187fa83cf15cc2e38e1483af0e646b883ab0476012c61881b90682049a0dac8d701a624320d7c52f0a62213202bc0110aba15bc2af8557065232d41cc8c0b00ae11cc0f3883309c210741c083870976097409881d6810b15cc29682b080af15bc2ae8557196a0e6460584731066021412e80570bad02162af8557012204c414d40118a3211542b78557002212f410884c3098a1dfc3c08949052a0a7c15080e501ce0ca40d781b504a2203c04281311a0223f40f78e030602088214ac55f0aae04ec5598091052a0ca414dc0d503ae077c18242958ade157c2ab82db05ba231c65880d311fa300417982eb0a02141c2888c371acd084600884bd08aa15bc2ab894d12b21e443c684bf0422254c14a829f05b60b74466813b184e0244038829b09660dfc1ac846f08ed0a6e283853f05e6216c14d8902852b15bc2ab8329052a035409d8ab3174a077c05f8305883212d214ac78d0f2215bc2ab82a101ca039c0d78815036a021409882951a021ac448185f703de0c0469841b5860a0cbc12e81b5184e13e40ec84b4860b12cc6b48c2700ad06d61d8825d0a0a31ec61381b5096906be6c0852704d2024c1168c370965004628c84550ade06bc3c7894d12b21e443c6852d0422151c34586890c621aac24684510b320cdc1f9833d07f20604008832701aa039c14a825d08ea16f46138bc7148e2e540e080ad043604343504295812604c440a8d011c06240a008c56f06520a7c563801115890846296855f04a20ca414f88cd026a2acc090881504a6216c600890303de1a3a0d7c51908aa15bc14081af0ae614b414a832d0d461a7434d86730cd21aac5fa85470a8a16642cf8d7304a20f1c108845708ee10c41a8845109de072c0b982e303120c142f4862486a31284407432d835e14b42b985190b1a0b2419482510a8e1a1c5fa8e0a8563151c2f7868b07e6196c66f4295835e14b42b984550ade0a542c6858b05920fcc19482510bde247a14ac52d0a3215bc351869d0cd21aac2a385450b3209441e3821109421ff2108c5190abe094c1808e2911fa300442b41af88aa13542b78455129e14640d786a30d3a19a435585470a8a166412883c70492128440b41af8ade253c0d7858d0b160b241f9832904a217ba0d7c579119d0006164800119c505d628c84c30aea14ac19482510736151c0ba868b0cee12a20bac4c30aea14ac2a38c390d1618c432d8d1f0bfa1a9415888bd07c2231a000c4c30aea15bc25184d70a3214ac140855d0ab615642ab82c9053e0a541918dc518721a8c34e81c50cd21aac00085450b3205d41088233016e096c30186010be217b40d780d3060900062ba8519098614ac61c8dc50d4619a42a280b70d3a1aac2cc8679094e11f427b832d19c60714021839b06a2115406f834f079a191c32186390bce0e54000866f00b62d5c0848abe86a31464295847d0aea37142618c390d4619e433484f7094e15141968369076a02dc1a844f38ae617f2258c4b111ea24444878133115513b667e8cf7033636fa178cd8105e112c648883e111fe118c642857f115512be1e38cfc825f01f4097444988d6325a1f5c5730b3d0f962d284b10d71070e0e18cae8793253c1f0893e874b20341f08816851b) (q (ReplayFast.packedGroup 6 0x4b46fd8d0883af004c029800103ae131407741d78626075c00980530ae6000414082490d7a19cc0778517092633541b38175091e072c05b823f16f109260098e1501dd08fe086816b193e0b4a0ebc001002608fc21e822103ae004a11fc00100260c4c0298281049208fc07742498002004c1898053092603ba11fc0530ae6385428b852d0d6633541b386bd05ca074461780b71c5208fc309860504b508862b98e151a72337a066c4610199070e41a830d108106a618982ec82cf07cc6e940cd989a115466840858b06305a009c013052a033449140138026115c04240cd835211ac009c29500261e343c881a9054214b406685a50d7a1ae42ff86ab038620540b389228387156c2ac8003070d059e70186531206345442d40cd852a004c0d4830706360c4c42d8ce91205004e0d482a10a5a000428b81c30026356c2bf83e11185004e2ae81c300020b8c60581210a5a145c23d80cd02ce378c11083130602325c35e86bb0d7219cc355801305ca13dc1c7870903f3317c4054013800232a400983f108f6155c34a857f0af60b9c17840138c1e14b4000851708f60a042ab848d0922131c25f803105e20b9c2bf868f04e61a540b881f90d0a0b1c1ed83dd0025059e1f08852819b14b4690831b01321af435c86bf0bfe30442ed8c0b024204b40b48167020608843388d3b0d6e095c066816b0baa03d2110c3e111f1070e2ae800105c631c435c86ab0a2e14b42be8d5b03860d4c17885570ade0d2435e85ff0d7611ec1eb869519f608841828e03049212f425984b90a7e0694420831b0ce90c163fc82730fd90bc63da87b319e212c418080811041070e1718c710d721aac0008ca90d76195435e86730a2e15f41eb840f08160fcc24684bf01e6236c000851705c631c435e86730d721aac65486bb0caa15f41eb840b07e612442198437081e010431f85ff0ade15742ab80f305ce38240e142e78a7e373c395829119e21fb470188ae83870a040e186f90dee33c411088410f9e0c4c61f41c3806214b4319831b0132194c0e183cb07850b8e29682e30d721aac3b2876319e223b4701808110010b8e2cf857d07c2246a150c92d05c61aa45fa82a085c70a544aa87bd0f7633c44898e030102208a150c1a91776237a14fc57d1bf10a561ec8455052a348c0d4429588aa000428e81a918de23b468a8ca910961aa45fa8c87117109ee09883ae849f14b42d2422f83da094c11741f587b2115461941f183de0c0427e41a991c607c448b8d1510d20c544b181f512b21f2c3e48003104e07b412981a9126107d60f88305122d07c60f88301104e0b843e587c90ab61564040838683e31f2c3e481f510d20c3c0f985af12b207c4040882683e307c447141f591c607c462f882683e309cc185800108f615740f78ce70b5e186c4ac8cb508da36ec4a340a588f611546e986b119510006000856f11aa00042b780a5129a07c4485827b000215bc2bf8960814b00042b781f1121615744b081f510c2382405241f58ade00040f8890b04e6258418685bf18be20720f8c0010ade07c4182894c83e300042b78961036b15fc21541658afe0592040c09319fa33dc1c1813b0542039c13481b0800306d42b980010d522fd4040853b0d69020600086a917ea07d40da85730ade07c41838081107e3284119c42b10ad07c62b985a10a722122040c31303690006000856f0aae020411081f103ea06d42b9856f046620fc47487f71c160c6c35e85ff0ca62422119c56f01a6380c3f4422199fa33dc6d883d107a600ec1978347003a360403884bb03ba12ca040c1f1036a15cc2b78081044223f4701880e810307c40da8573085615bc3c08d810ab6156404041f1836a15cc2b7855f046607c4215877f0f02000e2938002846715bc0da81f50ae61574110823319f6215c29d831b0b421af42ff891f0ca6252a119c305101d088622a872717e61ffa0facd15036a15cc2b7823308ae07d43548bf50b3e14e411041f5836a15cc1198457190a000429f856f0aae0cb447e83e111e623a4638846503ea1aea119c1b50ae615bc11080850e4e0bc4171422191d2034c45a41b58ade235c0da823304421abc3548655193224a46e68d87079108ce3d587a908aa33c44a742218b2e14644af41ad9956380a0d4c24f1b99064622a8c8e800736040c84001853e15bc11082e70002256c3cf879d120e15cc29d83110b421ae43558e0309da2062000c221053e15bc00081ad036a0a542548c75190d00061738221053e15bc0d48001036a15bc00183111151000614f85370aea08842b7869d0d361aac5fa81b50b42000418885970a3224220d4c29f0a6e15d417382210ade157418381a90d3a1a6c3558bf50b42243465a8e0308e633f440f41a9860e15d41738221053e15bc2ae85570006257c261858b0d4a10c449f846d084e11345d78476800714dc2ba856f0502168435c86ab000624243d287a31c0613b440d40038a6e15d42d086bd0cd219e428c84c3095237142c58d3d0a8e151435281a9087610f41198257185e28f430983b500050b9e1738221853e15bc110835106b225244638c870d7a19e46a4894a86b30d4414f856f06b20e5438e871f19e10e5664386bd0cf2352409983e112750d663cf879d19e10d462b78221060a253a110c29f0ade11542b2895b12be08840d688d6860b) (ReplayFast.packedGroup 6 0x121424481dd037d02362b481750ab60232219ccd91365107620e89da884f109c1bc83771449109e6a08a2a883f0db41b58a2a883b271c25289e488330dcc1bc8a1e881727bc31a89f287f712142448d6c87e31214243835e874b257c1d288a0802b209c00a87fa8787120c24483c287df32ec181830111050fb6070813a87d7259c4e5821713850f764d28975028a26d21edc485090e107c1b043d18ad2156c15343cb8062073468342e78a1213ec17343c98a5614bc49543c383be067a1d8c9e51b0a272a1d2c18710490e7e28484fb07060eba046c499011a31ca1cdc0d713d10e5613782c08727146460c43878fe211ac3fd436797d22abc1dd8be486b314e41f543478ebe1d74015416d863605b219dc2bb03650cce0678d0a865b025c194430586320c6c41a418191be258c4968bbb0d7231fc0c08dcd12a906a62908e1c8303258c182846d125a060448987bd0f7633c20c0c9430a7215f40c081a90d710c166af81210f7a1eec096844f12260c141f08942860b258c18984690afa168c35d86b90c1e30443558c07187e0bfc411889f19ca069446f830b17f10ac609f8aa0835330440d483011046237c62f886503e619c409082b083531aac0d48823060a048460282b0860b0c143558c11180d06a660881ef056204840d442b18562237a182c31118be2192158cc110f7a1eec2bf82730a2a0ac417f8823113e066c4ae847b0d2634441ea8c0b12a9083e2c0820e85db00042c98509073e37720f8c52103e10b9e04783b085c716c417742c7993e05aa158c30115810a5628c859881b712ec25a833301b509d654b8b77028a2c5212ec343076107de5fa8c9907be116c0fb8cbc841f14d425541af9a0a0baa03dc07b00550606189846b0b4d05d60008039006e0aa20b9c65f07dd05c653e815d15d5059e19e84c9091902960c084ac8107149c6f9408188c2048c1c881670c3a198c68e85530895005606983010fdd004e1838652800302940ba80130002157400a82e301060204069817107c205cc67d88fa82e70bb435241718af20b8c3cc8795065a000c40b82b11a2a2172040c001002a0b8c0ba88cf0002005465f817505ce0c040ba87310e6a02043f7408382ea004c2ae830512ad005605280130d5e1aa432d8c990d4a0d1c00980150af2020c29781751175020e000851d014a1ac433980130d5e196c35284510cd21aa40ba847b0a8e151412883c702e211540418665041e12841d240838106000428e86b10cd202942a283c70ce6123419b817104ba354400986af0cb60fcc2c884550a8e02dc22881cb002a15e4352817505020e3c1db83ab0a4e0e94714823f14ed05c600986b10cd20294000851d0106151c2a280b70ce611440e580150af21534246833d00621abc32d86a50d523264327817508f60a040b981af0b6a17ac0b88665072209d40ba88ce84eb05d41f088c482e3072c1078171031106be3bd83e118861e5a041c013002a153405286af0cb61a9432786b10cd219cc0ba8001010605cc3b3851d0a8e151405b84510396123419e8031177905ce21e83fb0b21020e0ba8455123a05d41f08924802b000428e80a50d6219cc246833b067a114401880130d5e196c33486a902ea11ec1408ddf0b16163421e83ed052a300c0b98367035e01442a280b7002a0d642c5843d0d4a0e1c04183e10ef5005628e8545052a001413a80150c260b1a1c3c58b087a32640418dcd0f2d020e2a280b70062020c2da85a90bd60e4c0c4820f0cc90d661e68767195906be1b381af06b10d9e00986af0cb6029435286a919320d1a0d7c01301a605d429781af1a2a23ba1acc0a500261abc32d86a50d5232640ba83470a5e22ea1a3c175128a0f841a3895686a30e641d5432d85c62412052c013000213140ba87c10f8a029441288e101a6000c48a40a582ea004c00084c506a2219c0f6817500260004262835110ce0cb44ab851d014a24ba1a8cd1505e10d1e6e6892e865b004c00084c502ea1574182430d8aee1342182ccfb05e3245406988e085631474262853103ae094c15842ed87321a6c324844d08ae343407982e791621cd43988cf083af1314298825300a105d62ae81d708ae32d40ba42e586260c0464a417583ae118c0ba42e388aa32a20bac1d705c60b940eb846b108e004c0eb846b0002321c35c86ab195205d449042e59a2a075c172846b11cd0b960eb801300a60b8e23588b2858f0a5416942a1844602bc10e429589960734228424982ea38520ebc0130002075c28e85730982328c35e86bb0d7219cc32d86ab1bbe32a20ebc2950002004c2b982a10b46147468c817503ae0b1c1f0855d049223da163c0130ae6168c35d865b0caa000428e8d1902ea11ec1734295802615cc0eb8c850542000428e8d190b4605d448080130ae6321415080010a3a34642d181750d7a1aec32d82e312a214ec3398ddf097a18fc23d856f0aae03bc14a82c703da2ffc49a838f1242026434c81a5096a125c27c8349065e36dc1e142e38542000400985730b46147468c86bb0cb619540ba8c8503ae11ec17282e305cf0f5c6868d8f19fe03ba172c9011a2a2162171c3e110a2345447b42c7826603ba150c01300020a8435c86ab195205d418c80ee8543004c2b981d70b3e14e429d8319114a345441842958f0e1e24001881284b714e429d88388493))))) (q (q (q (ReplayFast.packedGroup 6 0xec63980c30a1220cc0068079048e36646b7804e80ff26244c583f512e101e605a8986809f25c44ce8999133e0eec0274077805e00c44c94027800a35e46a8839e801b009c0028483090e25dc212803713ca01fc4e181cf0062011c01d8485091227741bb80c71762277c00689cb0762023405b80770bce12544d380cf18e601e41f58d6d138e1a5c1408c4680ef02dc32383ce801b031c5d889df13ba2794023803b090a122424381bd138e0034058896700f200ac06789a7064e27342c482bb11b60ab420e400d80fe270c0de89c702de02ec0638bb113be00344f289dd06ee073c018804700761224243807712ce01e401580cf134e041c0db82bf0576275419189cc80ef271c02189b513ca27741bb89c3039e00c403b80c91aa616ca064cbb113be044419389cc818f2ec44f1899107ea277a046c9cd13ca1624046407f93ca01fc4e681d5006e27741bb848309122ec44ef81110b12023411283c312ce083419780b113b60114350408d8762060203fc037090612240f0819f0a1220ca03dc1e91889009e0028027090a0ab44ed83bb00f5009e0028485004e0ab44ed4027800a009c03dc9dd006f0e0c6bc402793c60d240028037004d013e43d83010fad00e61c283f51379009e4da8027078e142427d83ae804f00ec24484870072049c22a80268073120c242806100be012c3ad84dd0839009e4e88027134e1d5412388e706020bfc0ae87fd110a00e44ea40378ace14240908453078e142c2b489d1190200dc22a88e6806f048c18088330ff900d624282ac804f012406b8034800b27640138a21000a05344c1402780fe26ec0028983004e34b44ec81451355001601b89ab008e00144cd843d011900de03d8a1d008e00144cd8027006e033c0278c73144201cc03c896f016202242e486391b26286c1bf83da80f711d4013c9d9004e26ec1fd807a811b26ec09e89d880f704dc013c02713b200144cd800d130605342398a20804f287c4ec8005133612142438a1d08ee0dd405a807f13760034098898312de009c2e48639079a0eec03d8a1b06c626aa03fc9d907f6048409b407b800a266c09e8145137600344c14063819e31ca027c0cf1b1900e6191808c801b011c21e4005800a040450080e103a207344fd848f13dd001602781011402042c00289ab018a06340718321018a010450e81011402042c0178485090e172c2e785d30b720d94513836914360d8420080f5057605d44f94005809e28740808a01021600bc02480c90196173c12f8005130600fc2d985e5007227bc1448c1d01c626ec061800d031200d424d896e806b1224243803500f500e60278a1d04be03240808005130603842b4855b054e0404070848f13f600fc500810b005e120c24482a31af6068c4f98a23041a01fa002c0cb0b9e01240808a01021600144f78039073626ec063816701c5001606585cf00c627ec0278a1d04be032402481011402042c0178289183a038c4dd8005001a0e6c2d980350bca25bc10b818880c701240808a010216038424789ef0512307407189bb01860e6c03180f68197013c19080ca837b076412081bc8197013c50e80c902022804085802f0b720114021803f143627cc4c180cb00de0dfc1c081bd143e288c120858913f6150c0c040cb805e013c50e80c90202280408585b9008a0fc450d40c986ca0dd41b48493143d013e08080c9009e26ec06381011402032c085802f090e063407185cf13b207044fd80b3028604f409f8a211356260c1be80bd013a286c00f804501ee31542dc8d75083d070608080e1091e013c4dd80c71402042c0c680e30ba218542e785e90196121416c848d089a288c20584c51139063608081671401013e4ec804f014e129a0b3c2871411032e241848503820754511838b09b5013e0808a010216013c0b540c981c20f42027c101140211e42f0816713de013c14080c8809f040450080e1091e27ec0e8810b005e120c2428489090e35ec0d08a2300de013c11a40c982022804070847902ce27bc24789fb03a2178430885df0b9a042c01780e305b20b4c00280c5019603242bc85b713561a4c21d84190d3a162a0b3c5e10c22177c2f285cd021600bc0e6828901c60b641698005001a032c06485790b6e06240c685bb0a3e19b40b3410186be04044ec8323142e052c253c4171305126e10d8a088487090c66e410193b226ec0848a09018e04042e680e305020a2c6bb89ee87f7354409f898286bf142427d83aa8643287412fc0b513b104061fd8100846b0d7c50d410193e608d44d581010952010c017832100d2028c2d9825f017a129a12fc483090a097a190c235093626aa11ac235142e12ac19089fa895712b44f981c513e6010c0178483090a12ac2d9836508323644511425f9b22289a11ac9f3046a27cc300832713f607142598a1d016e097c24184850a86135c51144b393e60c9c4fd81c5008600bc2428c291446106425585b3095b02cc4ec44ab8212276211ac235064e27ea1b1c42306c512a60e4848d1445126e24d84a7930605144ec449b93b204f463089ba88330d9420c836d09270f6c50d448f8ad2156c1538d4c891b120c24284d688b3130425f81808897112c09e813f12e511462a38c6d05291136242848903b206fa225c9a702a225da21ec0370912121c03e80d1005510de0f78e2e82eb) (ReplayFast.packedGroup 6 0x81a03ac40900e912b62568103021a2bec2a18b12815b02cc05640b7815a02dc0578a3489672ac40a48a6488172a0c2058af0895f04c4046440b82ba2e22046c40b011912b6081810d161912ae0a98b3a89530534527423f94ba08fc590444f816a0ddc68340438082010a1ffc0b3089d023604683ff14ce057456944a78152113a24dcad502862c1a24cc13d028e05245a8447995d211e453d40a9816e02a224acb5f0a862dd2249c1290055010e022804315ed123e549814714a912365b28b47027a2c02244cadb028e2d3a242c1c716b1102e1ff840b0296051c527430b861620da06ac1df03ca0352056c485015a02d45204485946202c45b2445988b229ea23cc15f171d116611f8b8088a305140a48a908173011c05c8070889f304c5fe8a8c889b29cc570815f16d1111e28c8450887b0aec6c540a9815229ea21dc36917c5022e10b808a886f00fc52d4433829a051459b4427829a051455a4425828e2992211c14502962ca220fc42301f903de15580f685170a1c1458b9e879704341e5441d87ae066e2be819a88372e0c54f8145164510662c2842c882729dc59d815115c9102e56c8b3d028a29b21ffc3ff02ae05040a98a5087ff023409f813d14b1031e06180c7027a050c53140c387fe031c06143ff94ce2b4c0af8b4287bf0f7c22e844687f711546ea8c4f199d059e0f7816687e307bc1808b9a818f04fc06343eb80d6388a0dfca691672051456a417d82fa06fa075c0eb168204f40a28a6e87cf09c4139887883bb012c0ee8070858f075408682c705b101be034806f04d50f6e18c831b10510c3e18a830f063622c21e8c843063220ba160c57f05810f0e56f814514e10f06458826f1105059617f816485132e845e1828915950ec640f87e90afe1b7440e80530fee0cbc215880e873b074468342ed873a0bb21cdc2cb0af2163a0ddc19f04f206ea126c2ff04990e3e0ef819e866b094c6ca422d812608b4419421f872e0cd2108c51b043d066e23480f30e460ec2018c22300621f1c2bd8775033619345fa83e10f1608443b0419b8eea0e3c1f0878a80630e6c3d386cb044616043b087c70e4e31c43c586bb0d72182c355832f0e8e00c4701870703361b8a1d8c46918490e3e22a838e8737088c28e839b0cda18c45fa86510d1611640c087c705be1a3465183b90ec100c6018802f05fe2fda1c7c3d907fd088e1c786df0a421b1c111830109620f042cb845507610f061c786df04460c0425887590d8e1aa464c8dcd07630cbc3c1422387621c0c1c786df0a421d6401680311a7e1ac42fb822303de07b425886f11bc603343c143b1871e1b7c018802f06061864357860b052609bc390439f817631821c7cc5f0f621eb428c86f10eb21edc2a0857308d60c6c68c838f08aa12bc3c1438f8a321d641cf86bd0ce60e6c3cd8669063611ac04c853d078215141c784bd18ce0e842588c0f0e050e7e2358c78873700c40198490843f00b4018821e804f185c01342ed8c2e0bb21c5c61709d9000e30b8002870b185c1f343818c2e14321bfc617089d0df630b8d5c86c7185c5df43618c2e309a1aac6170c89066e30b819a8693185c1aa432f8c2e33c2093c617024d0cb630b8bf08643185c62c42698c2e09a218bc61718c500ae30b802a80e3185c03841c383860c5c18888ae85d331dc5c2869a817702ec19642e58a3e38a20f4c14d03d1036e28280da85a7117443a42ad84ee067a141c00105050a76000829c8557000424c42a980020aaa153c001054d0a96000866a8547000466b40fb800203ea147c31b0a2509ee2b98ccc84bf15cc66a424d8d563044138841309d20ba2123c12d0d21090e09f8a60848316146e7423f829605745744235821e04342c742258ae6314470541e9809a01240a281c1965a0eec59841bd8296051c53141b7809a011c5c78a8107762e2a0d1c0d71a9633720d0c41b0e49067e00082a482f306c411581790341063622a8cd11a850626541823716b9061e1298cca82eb052c0ae8ae082df0bfc18881f31981059e1808bea8203319471340f58a5a151a071cd030e863032070c61906060b2c137828e81970934624823a8193061c19540c782b2054457740c395020554528408d967a34cc573407f8a3207d203cc35318a501de290843680c70c4c13882ff1af9013e234846b0ea500ee231846b0ea900e629082e4806f02cc0b5400d857608fa002c0051762003201ac0bb0485009e0248062801b00142418487084a001401b800d000a109c063804f007201e40648027131225e401a80c2804f0034002803b09f612242438027021e360c08189af019e0124320802a804f03240068005018e013c01c8079004e109c03f8077039e074c19389e680ef0014063804f00ee00fc683800c80ef00c403b808d026226da064c00d0072009c4c6807f1382051421940c3821e00c406140398a1213ec6a883ae804f0014063804f004e00e2063c06f1af1013e2848483091220cc0cf4039801a01e40278427000a00e44c6897d12f207540188d07006b011401a8984809f043c0868a02807300e4006850909f601fc13d804e8187073c683408d806200b44b4407f827e0032027c1450666269201cc00d000a142424184891b0620cc6bc832f00c201bc0cf807f027e265402789bf0072263a027c5690ab60aa427d80050c82)) (q (ReplayFast.packedGroup 6 0x29c08181e9150e2a9c555836908ee10c43c882250392341a14dc29b0eaa01761f0805d00c2365a14dc04d0ed2012c3af8519053e1d4c2858765086215cc22a8cdb053612f424b875a83cf145c0f3429787720d9a147c57318a235ca122c0a1051d078e0f1813482730ccc09c423f86021f4a103c181048a228c11f889308c604041034245847e1154449423f848a0f846af888d024204b4451888108d20c4c61f823f0fb90916385847308da228c446888718e21ae43558cfd0fba0cbc7018880847f10bc3858127873208fc67b809319360cc41f481271b4e0804276423f8732376c65a42079a4e21da0f0c10d01660e720ecc459096a08fa0b9c4d303c1045e0ec84210e4903e60b98598819f033c07c8117040d05de122817719d5081e20a829683ff133c1678c388383070453141af835e024c0ff8cb906aa319c0498207026e0d0c249452b99f611ba19cc0f309f5076619c8c54837707640dd421d8a4234fc2fc821c8a17012466244dd8a561372152c573054a35ca075c137026a026c19980ea837719f40dd445b8a5e19921f3c0a91779080610083e687a30c0400a430f922a13cc45041db83b6355a185c45b1a6d0786187830a82b30f440ac81e0819b03344774509880a21a2249c125092513ee2bc8d2a89e7048c13882ff0b3a063435484f51c01139623183e489c714b41f244b388c22132255c2c904f5101642180d3106d100e20284030a69126618c84ee856311a415843a3896623f2002c00507450a76002829c852f001414b4339800a0ce2208c0050821121e3448548890708d468343cf879e06021fcc31918690f760a58b0a879f255c465805312010d7e2798a4a857f0afc588814d0292297a15fc8b7172507861e882bf03c2126456c42b188d6246a0acc14f03c1055e0ac815702b6053c0b18a6682af05641588b4302ae2a020acc35f079e056459e43cf82860534536435f85622e1a173c377079d03ee17f84e481b3036407d42bf8286142a101c573057d059e29f8202804f14840b34005800a11d41af400587f2001419b8509090613ec2438da705ce04c401383dc87f30fe425543dd87ba04da255c00514520fdc4d14077860201da1fcc3f900090d7e002833706bd0fe61f983f913410f766a883dc890b0744242443b821a04140888aea828310ec0a084ab15c9108e55184231711114e56b814514d505060a3814115ad10ee5bb8b15027a2d32204c37706ea10ea083c10709c6114c5b842bf8af2102215ac2b5057e2c5415d8ba886bb2054129885a856f0d7442142b5857e0adc15a8af4877f15cc2bf83be881315d446e43bf8af6236a1dcc3b9077d0ef6204889287730ee41de8aa4879f150c1e7454196ce16245b54107821e041a286c50d11dd14f63ea87dd01a61f4a29bca730a862a0a145c28b157a0a14564443f86ea10fa29acbcf080e2c6a0bcc52702f101e62c0807888bf12c40698872881321fc06988708807100c2048b1888b714d422f845b123114d649084651269144e2be85128a2b20ac30c87cc8a2715fc289424b898a0ec2101c2030495144e2b988c28a1f15cc2be88f8896712cc4a6450d9262034c45d45058ae637da202cbcd1796101458b44dd8986111a055c0ab177908262c182730d2905fe104827d02fd0f461e88505170d07862858b3d02c22b4a0cec1e1033912262448b3f1706054c57543d18a0a13720b8c3d102e10ac62868141056114365a8814b14e11416282849915be053c56c450b82aa056c5734505828204f459344ff827e04f452b4489983e1222279c427149913be5508b27028a2e1a276c19318b50a9626282a483cf13142968e1503ce1af4164866913ae0ca2256c4ad1a0d139613882e287530ea45e94107820e044457144e3821a040c58744dd9686054c57742f185e206021b6c36d17b90f460a3814b14bd0c2e18583d088a70414575418f831e067a176c19f0c0e15ac1768452849706e412544a98a02092a220c57308821632212c6ab1c050f9e0fe802a875f2a040ae8aee872f0ebc1cb8db8878729fc2128b35028a2aba0acc15914f1030e06380c307860524254435d84a61fea057c35d1575022e057808a818f048406343c187ce0f0219ac51b066902a605980a889b70e5c70743558a220d5226ac57b190905d6545817514a6051c53944d38636134618983d0884b05240a68a608817102c211842489932f046d48b6282172d7c0858ab6894b2cb459b84a515f10c261bb84d28387070c26489170612238a264c1c310d112ce02988c6894f31a463580f489372e645b48543171d125624a8b6e814f02d40538aaa85af02cc0538a90805f00bc16b43b387661522228c5170a360ec2226c0bd19b90efe1df8bde886710cc6d7444b889a11446cf8b06877f0efc55443ff89362e5a0f1c1e301190f7622583dc8457149c115424387fe129a0dfc301096105460df8151027e04f4529415194e6054457040eb899203ac1218b4088f3051c0a58a5680eb11e42a18074886710cc25944cb97722d840a48afc886f010421b406980d2019422144c981d62b7224dc49b029204f45a5417d83b205f2263c4ff115901d65cc8a37172201d45c643c98a5a0f2215fcb0917860afc5d344bf89c6131444b40b785fe1fe203ac07515e102b605680b6896b051c0a28a9c886f011421b420789f2) (q (ReplayFast.packedGroup 6 0x1f0c28f82fd03de11542ce80c901c60a3403b81eb0d621abc19e81d50b7617dc305858705720a84017829283e7145c0f4408185c207cc62f808083e7147422a830e8103145c23d845509e620b4040888883d709c417f860883d31154279412b841604a464540a780020b6c0cc80a71ac6067c095804a838301341a88de9068a024400c41bf85b601320cdc84304b606fc41d884107ae10d40cd882e837f210c420857308560f8441e41b788aa165a0d7c1fd16e506a625f820682df36ac09b416d8626009a093c30103de0872001c003018d03ee2b981a881bf0dd41bc8be081b707cc07d40138026049a063c013035d02a60098200814f004c176407f802634ba03dc01300f501c6009838a8007004c001406180260e1202fc01307010176009837e809f004c1b1404d80260d82025c01306910126009832e808f004c196403d80260c8201dc01304d100e600983168057004c0154019802601c200bc14914f1004e00b80130079005e00980390e8a1ca402981808027017c00b80470096004c1e380390076013c2be851900ba094411d831d009a14b42cf86bd0cd20b7c25e8629009211d423984030032130c25280f30e59017e62f801680bb14b41d9403d802e00ec01c804700920c7402f84990e51005e01c804f0afa00ec0098017008e012402e86c90dea1d7c2398c7103021aec32d82450cf6031c04c8323064a10e45488a9502da00e4027857d007600f4023823505ae0e7202ec0390a3214b400983c70076013c2be86830d7a19a42a2854900ba1d9437584c304a601843ad405d802611cc01c85190a5a0f1c01d804f0afa1a0c35e86690a8a12f42a482510cf20174129806100fe1ed43708c41098a324c3cf83a10e0901fe027803b009a011c1a9820f046e2a9a030c01308e600e428c852d078e00ec027857d0d061af43348545097a013402584b9096e15842838cb5007214642968013078e00ec027857d0d061af4334854904a21ae435585971812115436d405d802611cc01c85190a5a0f1c01d804f0afa1a0c35e86690a8a12f433c804d00961be40f586f30972158465a829f0ddd013e01d804f0072004c1e3804d0096005c023804908e619ec3b987770a5a146470a87530d7a19a42a284bd0b1201744fc876f064618a412286ec80bf013c2d6846e807700ec027c01308ea11cc285403b809e00e60098473009a012423a84290efa011c15f84350f9500761da868080370bfc1034019837e1b82009c03b002601fc00c801b08ae146465186bb0cb61af4334867908e200f40238049003a07ac1578dc509863674360834f087614cc1f382de803b00e43b2401b8076004c03f845709aa017c00984a3007601fc030801909be146422b8ca30d76196c35e86690cf215ec238803d008e012406d82af1b8a130c6ce843b0b160b7c12880a900360dac23687530d860eec1ce8536803700f402386c50eaa0d341ce83bb150500660538019002e006c00e8346814f00ec009807f014e115c26a40db8f2211b43bb40a788ae328c35d865503021e24236877306a60c3203fc03b08ae029c3be846d00fe1da2053c0130f961f1406f87688027004c3ad87690eca15cc01d80a700020a0422b875f0d061af435d86b90ce6195432d86ab190a389c3aa85fd08da1d5c3a985230d4a363c686849d1c42133c70940a788ae0134025875f0dfa14b428c868318821aec17f865b0e6e1c5c63b84bd092e08a425c40138026036c01d87b90f5e05bc3b787b508ae0d6435c86ab1c4e1aec32d864f0d7a19cc28c8573014e07d43528d8f0bfa0f5c3c284cf0f3e148c67e83510dc20cdc30c83fd01e203cc118416f8f6a15cc22b846d190a1e1206dc03b01b61f2c29c8457009a012c0c0872d0afe167c35e866902de12f424b80f30eed05be28c85391b86094425086e5066a0fc437c8749040a14fc66440db809a012c06d84bd092e18a425c81c10e6a1ca437481b704521c5428c816f19861bec1d086cc83830704029822901e61cf20e0c229044a1d420dbc4570e6a1c64394871f086a088206dc45708e2013402480db08da106412083d50a5201fc2b981b7190a1c6a03fc07f0f8906de2bc859f0d76012c023844105660aec34a897b028a271206dc457009a012c0e084bb01b6141c29481b70af2091c06981e8848f091c23741b78e6a1c6428981b68383115c2b88229052e1cd40e08718852f15c411281e884531584295422580a603cc3be41e98ea21cf40e0c539036f167c35d865b0d49029e2b984350e4e1dbc2368784802700ec05381b708ae07043be87770a320d640fa86bd0d721db42ff86ab19fa1b4c70186190e7a1bfc68a8ca100261bb20e0c03b014e06dc22b846d00fe07043da81e90f090706026804b00be018424b8241097a1384283853f038107a62b98c8480ff01fc3cc41c1807611b422b852f038215cc1ac86bd0d7619a432d8c850dde1c6c19a851918ee1b6c114870083831e4422a8392836f1dcc0c0846d0f8a15943c440a7807611c405381b7086a06020dbc1b70f9600e663886b90d561af42ff857d0a5e0a7c3c88cfd0dca00e430c8749040e345437c83050ca506de01d8471086a029e026804700922cbc52f83bb165501763b984c30eed00ee01d829b009a011c22a829680770a6c02e8799008e0134024803b03821b14025803d036e) (ReplayFast.packedGroup 6 0x1ce181820680830c8c18f800f00e62d7c570811b08e611c45b28b6706ea010404d8151060604c414182068083041402080ad146200b410d8b530cfa2d642428cb280e7046c191831f08e611c40838073091a2c040a28cd3151901ce2388073160604f40a28b4919a62a3a039c0b502d6178432c800f008a10fc03980f315f605ac2f08611060605dc16382d9034e17ea039c04901e1003e022820d027e0404239847106460c945d98bb51756003c5b080b5022205ac2f086110cb210fc20080fd15fa03cc471883500e60b52071c0e302ea11c41998ac2827f2eb41f5809f16ee2a5c13a813f17de2d32022c305008a21a2080c32516c2132c5dc8b4503460534544407383da14c4129851b0c32329c358821d1b7a17fc3348183030a15ec11c83350a920c2403981b280e301c44a3810111f205b44a38539123501c64a3810111f201c410381651185040608089471a2a081c4618513063206046de830303f104064a382b110a614ec18d804907ca24da038c80b0302251c038810104ce0c9c155810280e3115403889368203128471386a917ea063c19483070201063e16e81be82af15ac13f821f005501de204815700ee2f9a0afc64100c1031e44a82ff060624140638816802f057c00b418d91f6063c22a818c831f23ec12c818d87c22412055c35b083100fe01f80aa830f061c0c68bd507ea2b320c6c3f707e62b420c3c3a917b1056613f802a82af0ddc1bc836c8273055c6a8813902b105de0bb81330092217446c845d18b905de434829f028f012442d40f191c60a7c4664079840e051c103807910d603c4099887c81e3081c2b980f080f3081c2b9807901e310ac1f083bc80f3081c0a3805310de01e414f83bd07ae10d42b984690b461aec35c864f0caa196c355840d0d4a363c70180f103aa14f41188cf7066e0ff203cc207053e0ef421a8053062220a4436846518e21aec35c86550d5601e4701845f052214f20a3c88301a621e2080c51318d100c601882230982130c3d0406382ee1f943f787eb0fda15f42968187020214642cf8c4107621aec32a865b053e34343528d8f0fce133c02485230fc20164031800101e2051a080c7ed030e0924080418782ee1f9423287e282ef04041f084550fcd04063f787eb0a3204043f283e10fce30643f141018fde1fac3f1810118e105760ae8177147e085451c4177843608645ce415d97422eb410b8a4282a70104082843c805f00bc44d414987ae082208ac27105fa07bc08a8b7e81c303845718a7502ba2db2089c113185606e41be4147846212720a1c24b1029046e1ff8cd3089504560a982ee821f14b428c8c41052a356c354854d0afe32644668da111710426471882703e2245a081cdb10a4e024c02681af00fd03fe1bd81e281c713240718163029e29ca071ca9102962da2070c48f028a0f7206fc3b1005e205a06ec279031d004e46988d70a32004c463846303ea22d2009c52d002601241d8816d1151004e2938012819f0b7416d8018819b07941c740c989f212a2033c06703b5031666983c281670ccc09d40a59496109c524814906bd022e58e8a9b028a2df2041ca2d145e0514519408188d211ac422407b8a46070203bc36b01bd016e2bc80e080b3016418182ff0fc1016611f886a80a320b418187d0808b0c6c18a88e280770a2c1444037812606c41168083070600ea01ac04506d60782019c05900ee016c4e780a51352051c502803513ea00cc5078149142601ec4b5805107da265c0688d65006e00040198a0f023628344e780b512ca177c2f185c10c6e022c17389eb142a0a64208811480f7354403bc9cf014a03144d4405b939e029403d89a88067273c0408a0d014a26a409e89b9026225ac02d8033140e029403b89a880b702944d48147140a04f44dc814512fe00d44fa8149016a0dd402080510a9613ac278802d00b60e7431c862d0c760f3417380b3087e0f142c6865b0c7902ce23f847d080e0d5a03bc401080e01da02cc059139d00ce4e7803300b22832019c47f08f600cc1b7833e80f704f44dc40738c9617d202cc0a5135204f40a289b9082e25fa019c033014a26a4317862b0be6273c059836500b20dc41b78373141e283450a8073132e01ec05e80c5828a25fa039c0a513520104240847f018a16a40a2807301ba25fa03dc0a51352120423e811b00f607744fe833b13e102ce4e786270066016e05289a90082014409e8145028e26e44bf8a05006a27d4059805b038a074c0e589f1142a05dc4f540a5939e02945078d89034226e40a18a12814b0ccc040c99707ea284203bc657141501464e78103135204244cb810d13fa043c50780ff12ca033a017c0c900ee00bc06680811086245c22a8531098a075c028832b0ff609440524081818e0204413886908aa0c0c68185f9030d03360648077005e11ec48a8867018e147422a882503da340c3588dd3125d032601780c9122a145c62f83ef01990326063851d00ee0bdc09080e3104a200c04080c881c7048422a851d0606340c0c686b109ea0e442fb8cc704a20c7445d826f18360a32064c391031a0c0c413408187b211ec26282e90fde115406440779142145c03b81f5111101de2308888805f020401788a10fbe07bc28b82e108f60fbc22a859d0d5222241c8845a805f02041ec848b08f609c40f98825074a)))) (q (q (ReplayFast.packedGroup 6 0xccc646841f016600ec10384db043e001422883370062044c2948203035217bc253889a802f0194011802d002e0ccc6c4847701660e9c0c3402d80ca00b4669406580ca023417b80d480cb0ccc09a405d833a1714194402380ba008c183813900ca11dc2268017000601a2032c065060e017400b8023017d0196183805d1b1204e202ec00308e6008c18380ab00ca0444181805d00eb04d4199814080bb000c011830700ba01a407f4065860e0194680406999b22fbc1f5832880cb11cc18382eb02560494015805f85e61444280812502f60eac03f81310682033c141405d80460c1c04d8cdd017605ec17940238b5a008a017c5190b320ad43548bf5016a137465180888047008c22b805f00ba098c1308d15180233cc2af82f704ca003c09480851ac600bc63080fe8047017c02e82f7060e329400b400580460bdc5f7806d04c6098468a8c0119e6157c10285951ac6022c625853f000a02ca02fc05d05ee2fbc0368c010b2a03dc183820500be048413182611a2a33cc13f855f001e1464132825107c204a40428d6318c216ac089806508ae00bc2cc810f0d62036c04486691a9e370a017c069018e037c181802e80d30c1c18c806300260c0c0f3820680cb0f2428c8307016e11dc1e385490d121a1c5fa806506320efc7058063060621b2032c191018d017e64682fa80bb0c1c0124031840a1654002402585d60bdc68a82050652009404b8c60805b0bdc68a839e804b0ca402f80ca80430f84016805d0042009405080c3002e04b418f402d805a0174010809d017a01a423b402d804a00b4061812d006236d400b8323014900c60128d0f00ca366c21b805d0042012c00b80c3005a0c9422581670712110c121800f06460d941c689f9054e067c21981d10262065401884ad00e9019602e8025002e00b423b832301ba0132016c05d0042019404e8017005a03240578d0f00ba0084025811d054d032602e802100ca027401680c3025a005c057811d014902be191811e805b030c09680170262039c08c80af13f20c9403c80c9005a0b2c02c402580ba009407e4109875a005e00b8108822f15cc6f240f78abe045a00bc0f7002d04f60b8841a802f005c52c814d15cd042608484ee80c3064c0304123808e11ba088c3db10f20c54416410d83b205d42a18066821306f41d741078002045a06bc333026a035c6ff41059aa212ba080c27501ff11e407f40c983f606c429280c881ff356457240f7802e053c0b18a5081e3039c026403f8cd215241bb85ff047a17dc0f682110cea08bc00381a7007d009e296802700c6014c04c40ef83da15e428c85310d621abc2ff86690cb619d411785470a92069c266803f808a27245af84f7059a0edc01f40e38a12003415b825301b3034c03140c182560bac060827f00c10306291864105d60bd40928060815703040314081810202ac2318dc908d6211a055c0810966372442e408181022154233884c8133001c3e7408584fa0562033c40b08450106170804080bf0794033401782c2005a023c3e3015500d6291819502bd003e077803500be003a01ac047001e00d449a845506160f641a58180806b0124077800f008e00d447b805f8266060201ac0ef01a60602007c05f0132255c22a8047061625141eb80d9001e245404280ee801f1efc68a886701d603bc18a81210b0603cc1ef8b2515da198433383250c1e19542ee8b0505a6103c0b48035001d017e04c89571142017c48a8455008e0c2c4a283d701de160c13784451a06000c412409980920bc2043cd51010d017e09181e905fe09c427484e705de18846a14047808e03bc689842b05e2000c41285210cba038a023c3e101de255c18c80f101ee34540c088590a0a1aec35f85db0006204c0f68047124207b413b80010afe0c6423580991a6a1a644a8858500be0a7409083d5057a05a2023c277000211ec23e894b12a2161402f829d124204a40238699032a06940bf40f781e20f8407788910302000c409830300b700cc02d40f187c20f3a071c1b5125d02de07180b71532052c5e440e396ee29dc0b18b7a814b029403c40db90060fec49240d5813604da05bc14f0c3d01ce03980b6814b02bc4fc8287014902de05b8206815302a411540c186320c543e840bf99a604e205ac8dd117e07dc46440a38fe60bfc3ec408b84fa055a004c0890012317c084400983021464044891710d200244138ab3012604dc09080d101b6081c6d88103032e00da044c1810a3201244ac865d1261021e20984ff08a5020e09289fe80ff0f4c048807e808b08d4227404187de014c02c402d860602da00ac47b0291003e11b82c4801b001c006835d0a321974400400d800e1f3c02487f909b214c428c806309fa005418f868f02420f8407f4007800e094c43488350a5a0fc40cd8147000e094c43481b5106900260e1851b10d2238c48b830104e603e2003c045001e01040438327013e01cc10683eb00de0a040dd80f7011a0384003826b03be0354056821b0262020a003c0a3018202fc0ec800d015a020c0168009000e2b9c5ad800b838e054a004c10d058e05ac21185df001216ac2e086230116122c044836f00160cfa006c21b039a28ec517800d146502b65aa8af3028a2a12043c041001e011419480e3013605741818087040d0106192831f001e0c8c02083330506) (ReplayFast.packedGroup 6 0x3854705831308ae118c01088e6800b000c00b80090a5a00140b6800b00e60a543548bf50019002e004852d000a05b400180170a32002c485847b00221af435d86b90ce619a432a86ab052a389c0db890300420f84457845711da01c4287841d07ae03cc1f9840f09220854109801d0a910046004852d000a05b40018017001b0fe4457400b801214b400180170a32015c00884e50d7a1ae40178669000f029c01d82dd00f500160018017001214b428c87f90626004435e86bb0d7219a430786ab049a0a5410384e500320f8403885130036005407982730762012c1614003806e000c005832500120c6c00280110d721aac28c82510d7a19a414a80f51822027c014812100d2042419380e108e200ac2c48007003619c43fc40038012003400886bd0d7219a4355801f000a000c024808101320c8c01184e30a29008e2b98049001a146413b803b054a08ca00fc009001a066c01b8026801b008c268400b801600dc00f400b80120c6c00886b90d560a5400685730d76196c35e86690bfe17dc29685190c3208441298675045e0cd411e854903920254266804516c60c8c01f8b5f1b16002c085833315c1007e004831b00221ae43558295001a1aec32d86bd0cd21464012801f0502303c1c386d10d9e00b425e8cb700b100b618d802d04aa095c140857300620b7c13d828f05a20a141ba80550b6e2d5c2e18d6b1afe062404d8a368063133418f803c805b15cc29684a70a9207fc25e83c7008a2d8c1918042803f0094004831b00221ae43558295001a00b426283b1097a007c004831b00221ae4355829500821f5200fc0090636004435e86690a32000401d803919c20b7416d801f019e01ec048816e805b0c6c13d82c9063e0ca2012c0090636004435c86ab052a389c00686bb0cb6183c30586bd0cd201240318025006200b412a825706361b6436a87db196e13ec1cd8c3d059609bc26680ed058216cc0d583f50bca062a018c51904ee020c15283b1007200ec25e84aa804b002418d80110d721aac14a800d0d7a018c02480050b2a15cc35d865b0cd217fc2968519094e08f42a48323097a133c01686d5008a2d7c16585410fb611c4083811a801b002418d80110d72304435e85ff0a5a001c00d8037001a0094024802d1029009618f87f916c6140c338401b80c6000c018801b115d006640a89030062006a008c0090892093c6b9845708c6008449140098012005c00c8519002206dc3548c9908aa09dc04180eb0546048468b8457018900460048005064a006402480030046005c28c895910ba205c46787970f2615e4298825306460aac156828301de039c2cb8011129e066402680348013002400c89171162045c0198905004a063432484350d36337c2c7858b121a0b2425e82ab007100ce28c865d0a19009601084570d3e0632004c02518be006400488e305c214641e88063052a07bc35886af0bee196c019830700ea0484171826d009e04ec62b82a8809f03941998101025e01f41f08c7d118a37bc1944033809e06b2012c0090e661cbc47182e10a3210140b9831f0a6200cc07183d100c6049c07c844716ee109401281cf0a9e1a74022403380620062004c0d30011006600c801700a200cc44140518032317c00c8017078200241f782950d5e1aa432a865b1842014c02888b1073610d40c6405381b21fea028cb7f19ce07bc08a8cf902b6346c46783e11a1a2312027c121026e04d41998086806721e40f88c5f0fbd00660048033009e012444a80030fbe0014416832310f2008c388870d064a006201fc2530af214c428c8669007e0cd2019c04f009200140018023006620dc028805b0fa100ce28c80330606018c40b857904de06dc22a83d90d5e1aa469284450c1e326427884fb02aa350a019c325052a1abc0198e1700c6233c1298455176d013e02788b102e6220c02982950d5e183c19c818c80a700dc1f7404f85c201e41708519181e1422025c2c90075011e02980628087126c24a84710a8100f626782570a86120c5c08473170d00ee15580010a4600e425e82df078e00d4320819f1ac6012a01cc5230002013c24f808f0c820664078813a806f317c293809300622acc09b8c4701a236d4036806b006e0c940848473072e08b43208060806f149c0498031098e02a412e8178806336c4559803701ca065c081402f902a1094481402d8a5a1392015c13d194a1222014c137026a0ccc08240258a6214641298425090d0066129851901de06da00bc31d000b019400b8005025604b4092800f05d600ac00c832908e611c466c802519ba017c05d402583b205d42a180670246030426b40198006019400283ad05d604ac092802b002e008c0378069004a006402e832708e20384017813d008e081c356858900cd0066002806500de0fac175812504ee0bcc066850100fe0062012c065025a11bc00b4005802e009413182611a2a3004679800f08ae01940908023025616b42398471064e00140168131005100be0568101050a0382014c2eb04fe00ac2b585630abe09440748039005201b42d5822700ee33d4216817d008600c40d4802f0606037c271814280632f5c5c48bc51746291405883ca805b0bac600827f025600ac011811f007a0d040c34005802e009419382eb180209fc095802b04c6098468a8cf30ad6094400780650046)) (q (ReplayFast.packedGroup 3 0x400a803b0a460b2416e82db04f6013425e864119c2035c191832702de02e408640158012000c00b80050016003428c80110d7a1ae435582951c4e001c33480150075006633985fc802b0f8418c82c905ba0b6c12f807b002704cc47940078cd214b428c806305ca11540098007114d00461fc8e1508ae118c01088a6801b0014004852d02da011a005c009000a000c00586b90d560a5402080090006001400586b90d560a5435d860f0ae6005c29680590632003425e84c3096200443ea82cb06720e5417c80a2802303ec03c400d8012000c002800b002e1ae435582950d76196c02c8c7700f1002e2b980171ae6) (q (ReplayFast.packedGroup 1 0x4435e86bb0d72196c35582951c4e001c00c800100260f8422a83a2800300240018017000a002c006851900221af435c86ab052a389c00383190cd2) (ReplayFast.packedGroup 0 0xf0006317c0018017001200142b9800b001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19182 : (runProg 6 (evenMask 217) (s19182,get4 s19182 0) p19182).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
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
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z3942 := (m.poolC true [44] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3962 := (m.poolC true [59] [1, 2] 0 1 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4159 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5993 := (m.poolC false [5, 30] [48] 0 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6049 := (m.poolC false [6, 18] [48] 0 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6065 := (m.poolC false [6, 30] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6217 := (m.poolC false [10, 45] [48] 0 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6297 := (m.poolC false [15, 18] [48] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [48] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  intro h15 h42 h62 h64 h78 h91 h94 h96 h102 h103 h106 h112 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u80 := (R u112 (R u96 (R u78 Z800 78) 96) 112)
  have u32 := (R u96 Z1606 96)
  have u38 := (R u102 Z1924 102)
  have u110 := (R u112 (R u102 (R u78 Z2389 78) 102) 112)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u62 (R u57 (R u42 Z2952 42) 57) 62)
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u127 := (R u128 (R u112 (R u96 Z3300 96) 112) 128)
  have u124 := (R u128 (R u112 (R u96 Z3309 96) 112) 128)
  have u120 := (R u128 (R u112 (R u96 Z3310 96) 112) 128)
  have good : Claims4 f s19182 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5145 u103 103) u124 124),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u117 Z1059 117),Z6502,(R u117 Z1059 117),(R u117 Z1059 117)⟩,Z2189,Z3546⟩,⟨⟨(R u65 Z218 65),(R Z5337 u124 124),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1288,(R Z6943 u80 80),Z1288,Z1288⟩,(R u57 (R u53 Z2525 53) 57),Z3803⟩,⟨⟨(R u4 Z548 4),(R Z5562 u120 120),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u62 Z1509 62),Z7232,(R u62 Z1509 62),(R u62 Z1509 62)⟩,(R u117 Z2741 117),Z4284⟩,⟨⟨Z864,Z6065,Z864,Z864⟩,⟨(R u68 Z1854 68),(R Z7455 u80 80),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u57 Z3013 57),Z4628⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5184 u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1100,Z6618,Z1100,Z1100⟩,Z2225,Z3596⟩,⟨⟨(R (R Z333 u79 79) u103 103),(R (R Z5414 u120 120) u127 127),(R (R Z333 u79 79) u103 103),(R (R Z333 u79 79) u103 103)⟩,⟨Z1334,Z7006,Z1334,Z1334⟩,Z2611,Z3861⟩,⟨⟨Z599,(R (R Z5728 u103 103) u120 120),Z599,Z599⟩,⟨(R u96 Z1637 96),Z7259,(R u96 Z1637 96),(R u96 Z1637 96)⟩,(R u62 (R u53 Z2762 53) 62),(R Z4349 u91 91)⟩,⟨⟨Z914,Z6150,Z914,Z914⟩,⟨(R u102 Z1951 102),(R Z7522 u94 94),(R u102 Z1951 102),(R u102 Z1951 102)⟩,(R (R Z3233 u61 61) u64 64),(R Z4677 u120 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z5232 u124 124),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1161,Z6823,Z1161,Z1161⟩,(R u112 Z2275 112),Z3686⟩,⟨⟨(R u68 Z379 68),(R (R Z5477 u91 91) u120 120),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1363,(R Z7108 u94 94),Z1363,Z1363⟩,Z2668,(R Z3930 u103 103)⟩,⟨⟨(R u15 Z708 15),(R Z5810 u127 127),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u102 Z1739 102),(R (R Z7303 u80 80) u110 110),(R u102 Z1739 102),(R u102 Z1739 102)⟩,(R (R (R Z2857 u103 103) u120 120) u127 127),Z4392⟩,⟨⟨Z970,Z6286,Z970,Z970⟩,⟨Z2001,Z7657,Z2001,Z2001⟩,Z3373,(R (R Z4718 u120 120) u127 127)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z5300 u124 124),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u96 Z1210 96),(R Z6913 u110 110),(R u96 Z1210 96),(R u96 Z1210 96)⟩,(R u15 Z2416 15),Z3737⟩,⟨⟨Z440,(R (R (R Z5505 u91 91) u120 120) u127 127),Z440,Z440⟩,⟨Z1447,(R Z7190 u80 80),Z1447,Z1447⟩,(R (R Z2718 u120 120) u124 124),Z4172⟩,⟨⟨(R u15 Z724 15),(R (R Z5861 u124 124) u127 127),(R u15 Z724 15),(R u15 Z724 15)⟩,⟨Z1815,(R (R Z7424 u80 80) u94 94),Z1815,Z1815⟩,(R u121 Z2937 121),(R (R Z4541 u103 103) u124 124)⟩,⟨⟨(R u68 Z1010 68),(R (R Z6333 u80 80) u110 110),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u121 Z2121 121),Z7821,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3471,(R Z5088 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z5161 u120 120),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u117 Z1067 117),(R Z6538 u94 94),(R u117 Z1067 117),(R u117 Z1067 117)⟩,Z2207,Z3563⟩,⟨⟨(R (R Z250 u14 14) u38 38),(R (R Z5372 u103 103) u127 127),(R (R Z250 u14 14) u38 38),(R (R Z250 u14 14) u38 38)⟩,⟨Z1302,(R Z6972 u94 94),Z1302,Z1302⟩,(R u121 (R u117 Z2551 117) 121),Z3827⟩,⟨⟨(R u4 Z557 4),(R Z5573 u120 120),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1564,(R Z7238 u94 94),Z1564,Z1564⟩,(R u117 Z2747 117),(R Z4302 u124 124)⟩,⟨⟨Z885,Z6082,Z885,Z885⟩,⟨(R u68 Z1862 68),(R Z7459 u80 80),(R u68 Z1862 68),(R u68 Z1862 68)⟩,Z3072,(R Z4636 u120 120)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5193 u91 91),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1124 u94 94),(R Z6674 u110 110),(R Z1124 u94 94),(R Z1124 u94 94)⟩,Z2237,Z3620⟩,⟨⟨(R u4 Z340 4),(R Z5425 u91 91),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1338,(R Z7023 u110 110),Z1338,Z1338⟩,Z2635,Z3873⟩,⟨⟨(R u78 Z633 78),(R (R Z5742 u103 103) u127 127),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u96 (R (R Z1653 u80 80) u94 94) 96),Z7263,(R u96 (R (R Z1653 u80 80) u94 94) 96),(R u96 (R (R Z1653 u80 80) u94 94) 96)⟩,Z2806,(R (R Z4356 u91 91) u120 120)⟩,⟨⟨Z924,(R Z6193 u94 94),Z924,Z924⟩,⟨(R u102 Z1969 102),(R Z7588 u94 94),(R u102 Z1969 102),(R u102 Z1969 102)⟩,Z3317,(R Z4690 u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z5262 u103 103),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1177,Z6884,Z1177,Z1177⟩,(R Z2320 u61 61),Z3692⟩,⟨⟨(R u1 Z395 1),(R Z5483 u91 91),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1394,Z7119,Z1394,Z1394⟩,Z2680,(R Z3958 u120 120)⟩,⟨⟨(R u15 Z712 15),Z5823,(R u15 Z712 15),(R u15 Z712 15)⟩,⟨Z1765,Z7338,Z1765,Z1765⟩,(R Z2883 u64 64),(R Z4412 u124 124)⟩,⟨⟨(R u4 Z980 4),(R Z6301 u80 80),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2036,(R Z7738 u94 94),Z2036,Z2036⟩,Z3380,(R (R Z4726 u124 124) u127 127)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z5311 u124 124) u127 127),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u96 Z1222 96),Z6920,(R u96 Z1222 96),(R u96 Z1222 96)⟩,(R u15 Z2420 15),Z3756⟩,⟨⟨(R Z490 u106 106),(R Z5536 u103 103),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R Z1469 u61 61),(R Z7196 u80 80),(R Z1469 u61 61),(R Z1469 u61 61)⟩,(R u53 Z2725 53),(R Z4196 u91 91)⟩,⟨⟨(R u15 Z731 15),Z5974,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u4 Z1825 4),(R Z7431 u80 80),(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u121 Z2943 121),(R (R Z4552 u103 103) u127 127)⟩,⟨⟨(R u68 Z1016 68),Z6358,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u121 Z2128 121),(R Z7837 u110 110),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3493,(R Z5096 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5167,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1078,(R (R Z6553 u94 94) u110 110),Z1078,Z1078⟩,Z2216,Z3583⟩,⟨⟨(R u102 (R u78 Z269 78) 102),(R Z5393 u120 120),(R u102 (R u78 Z269 78) 102),(R u102 (R u78 Z269 78) 102)⟩,⟨(R Z1312 u58 58),Z6979,(R Z1312 u58 58),(R Z1312 u58 58)⟩,(R Z2585 u58 58),Z3833⟩,⟨⟨(R u4 Z566 4),(R Z5580 u127 127),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1568,Z7245,Z1568,Z1568⟩,(R u117 Z2751 117),(R Z4311 u127 127)⟩,⟨⟨Z895,(R Z6110 u80 80),Z895,Z895⟩,⟨(R u53 Z1885 53),(R Z7477 u80 80),(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R (R Z3078 u58 58) u64 64),(R Z4640 u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z5211 u91 91) u103 103),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1129,(R Z6781 u80 80),Z1129,Z1129⟩,Z2242,Z3641⟩,⟨⟨(R u4 Z347 4),(R (R Z5430 u91 91) u127 127),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1343,Z7034,Z1343,Z1343⟩,Z2649,Z3877⟩,⟨⟨(R u78 Z683 78),(R (R (R Z5751 u103 103) u124 124) u127 127),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u65 Z1694 65),Z7280,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u53 Z2810 53),(R (R Z4366 u91 91) u127 127)⟩,⟨⟨Z940,(R Z6217 u110 110),Z940,Z940⟩,⟨(R (R u102 Z1975 102) u110 110),(R Z7645 u94 94),(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,Z3341,(R Z4697 u124 124)⟩⟩,⟨⟨⟨(R u4 Z151 4),(R Z5281 u120 120),(R u4 Z151 4),(R u4 Z151 4)⟩,⟨Z1182,(R Z6902 u80 80),Z1182,Z1182⟩,(R Z2345 u110 110),Z3716⟩,⟨⟨(R u65 Z418 65),(R Z5494 u91 91),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1410,(R Z7141 u110 110),Z1410,Z1410⟩,Z2689,Z4135⟩,⟨⟨(R u15 Z716 15),(R Z5828 u120 120),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1776,Z7367,Z1776,Z1776⟩,(R u57 Z2927 57),(R Z4420 u127 127)⟩,⟨⟨(R u4 Z987 4),(R (R Z6310 u80 80) u94 94),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u112 (R u102 Z2067 102) 112),(R Z7761 u94 94),(R u112 (R u102 Z2067 102) 112),(R u112 (R u102 Z2067 102) 112)⟩,Z3418,(R Z5072 u127 127)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z5319 u91 91),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u57 Z1242 57),Z6929,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u128 (R u112 Z2486 112) 128),Z3778⟩,⟨⟨(R u15 Z506 15),Z5551,(R u15 Z506 15),(R u15 Z506 15)⟩,⟨(R Z1473 u61 61),(R Z7200 u80 80),(R Z1473 u61 61),(R Z1473 u61 61)⟩,(R u53 Z2731 53),Z4233⟩,⟨⟨(R u1 Z817 1),Z6030,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u4 Z1833 4),(R Z7439 u80 80),(R u4 Z1833 4),(R u4 Z1833 4)⟩,Z2999,(R Z4606 u120 120)⟩,⟨⟨(R u53 Z1036 53),(R Z6409 u94 94),(R u53 Z1036 53),(R u53 Z1036 53)⟩,(R u42 Z2141 42),Z3501,(R Z5104 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5178,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1090,Z6581,Z1090,Z1090⟩,Z2221,Z3591⟩,⟨⟨(R u15 Z301 15),(R Z5404 u120 120),(R u15 Z301 15),(R u15 Z301 15)⟩,⟨Z1322,(R Z6998 u94 94),Z1322,Z1322⟩,Z2602,Z3854⟩,⟨⟨(R u68 Z586 68),(R (R Z5721 u103 103) u120 120),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u15 Z1572 15),(R Z7252 u94 94),(R u15 Z1572 15),(R u15 Z1572 15)⟩,(R u62 (R u53 Z2755 53) 62),(R Z4336 u91 91)⟩,⟨⟨Z905,(R Z6130 u94 94),Z905,Z905⟩,⟨(R u117 (R u102 Z1905 102) 117),(R Z7486 u80 80),(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),(R Z4648 u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z5224 u103 103),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1151,Z6797,Z1151,Z1151⟩,Z2250,Z3651⟩,⟨⟨(R u68 Z361 68),(R (R (R Z5461 u91 91) u103 103) u124 124),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1348,(R Z7073 u80 80),Z1348,Z1348⟩,Z2663,Z3882⟩,⟨⟨(R (R (R u78 Z703 78) u94 94) u110 110),(R Z5795 u127 127),(R (R (R u78 Z703 78) u94 94) u110 110),(R (R (R u78 Z703 78) u94 94) u110 110)⟩,⟨Z1715,(R Z7295 u80 80),Z1715,Z1715⟩,(R u53 Z2820 53),Z4386⟩,⟨⟨Z956,(R Z6253 u94 94),Z956,Z956⟩,⟨Z1982,(R Z7649 u94 94),Z1982,Z1982⟩,Z3355,(R Z4708 u127 127)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z5288 u120 120),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1195,Z6908,Z1195,Z1195⟩,Z2412,Z3727⟩,⟨⟨(R u65 Z427 65),(R (R Z5499 u91 91) u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1420 u32 32),Z7179,(R Z1420 u32 32),(R Z1420 u32 32)⟩,(R (R Z2714 u120 120) u124 124),Z4159⟩,⟨⟨(R u15 Z720 15),(R (R Z5836 u124 124) u127 127),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨Z1799,(R Z7411 u80 80),Z1799,Z1799⟩,(R u121 Z2931 121),(R Z4533 u103 103)⟩,⟨⟨(R u68 Z1002 68),(R Z6318 u80 80),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u57 (R u42 Z2089 42) 57),(R Z7787 u110 110),(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,Z3428,Z5079⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z5326 u91 91) u127 127),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u121 Z1270 121),(R Z6937 u80 80),(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2507,Z3789⟩,⟨⟨(R Z543 u91 91),(R Z5556 u124 124),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R Z1498 u94 94),Z7224,(R Z1498 u94 94),(R Z1498 u94 94)⟩,(R u117 Z2737 117),(R Z4244 u124 124)⟩,⟨⟨(R u65 Z843 65),Z6046,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u4 Z1838 4),(R (R (R Z7449 u80 80) u94 94) u110 110),(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u57 Z3003 57),(R Z4618 u127 127)⟩,⟨⟨(R u53 Z1043 53),(R Z6456 u94 94),(R u53 Z1043 53),(R u53 Z1043 53)⟩,(R u42 Z2154 42),Z3534,(R Z5112 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5147 u103 103) u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u117 Z1062 117),Z6514,(R u117 Z1062 117),(R u117 Z1062 117)⟩,Z2194,Z3547⟩,⟨⟨(R u65 Z219 65),(R Z5339 u127 127),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1289,(R Z6944 u80 80),Z1289,Z1289⟩,(R u121 (R u117 Z2538 117) 121),Z3806⟩,⟨⟨(R u4 Z551 4),(R Z5563 u124 124),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u62 Z1518 62),Z7233,(R u62 Z1518 62),(R u62 Z1518 62)⟩,(R u117 Z2743 117),Z4293⟩,⟨⟨Z869,Z6070,Z869,Z869⟩,⟨(R u68 Z1857 68),(R Z7456 u80 80),(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u57 Z3015 57),Z4629⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z5187 u120 120) u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1101,Z6622,Z1101,Z1101⟩,Z2233,Z3599⟩,⟨⟨Z334,(R (R Z5416 u124 124) u127 127),Z334,Z334⟩,⟨(R Z1335 u94 94),Z7007,(R Z1335 u94 94),(R Z1335 u94 94)⟩,Z2613,Z3862⟩,⟨⟨(R u15 Z615 15),(R (R Z5729 u103 103) u124 124),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u128 (R u96 Z1639 96) 128),Z7260,(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,(R u117 (R u102 Z2785 102) 117),(R (R Z4353 u91 91) u120 120)⟩,⟨⟨Z915,(R Z6154 u110 110),Z915,Z915⟩,⟨(R u102 Z1957 102),Z7537,(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R (R Z3234 u61 61) u64 64),(R Z4678 u120 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z5234 u127 127),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1163,(R Z6839 u94 94),Z1163,Z1163⟩,(R (R Z2292 u106 106) u124 124),Z3689⟩,⟨⟨Z387,(R (R Z5478 u91 91) u124 124),Z387,Z387⟩,⟨Z1364,Z7109,Z1364,Z1364⟩,Z2671,Z3938⟩,⟨⟨(R u15 Z709 15),(R (R Z5811 u120 120) u124 124),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R u102 Z1744 102),(R Z7304 u80 80),(R u102 Z1744 102),(R u102 Z1744 102)⟩,Z2878,Z4404⟩,⟨⟨(R u4 Z973 4),(R Z6294 u80 80),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2002,(R Z7688 u94 94),Z2002,Z2002⟩,Z3375,(R (R Z4719 u120 120) u127 127)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z5302 u127 127),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u96 Z1213 96),Z6914,(R u96 Z1213 96),(R u96 Z1213 96)⟩,(R u15 Z2417 15),Z3738⟩,⟨⟨(R Z461 u14 14),(R (R (R Z5507 u91 91) u124 124) u127 127),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1448,(R Z7191 u80 80),Z1448,Z1448⟩,(R u53 Z2721 53),(R Z4177 u124 124)⟩,⟨⟨(R u15 Z725 15),(R (R (R Z5870 u120 120) u124 124) u127 127),(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R Z1817 u103 103),(R Z7425 u80 80),(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u121 Z2938 121),(R (R Z4542 u103 103) u124 124)⟩,⟨⟨(R u68 Z1012 68),(R (R Z6334 u80 80) u110 110),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u121 Z2123 121),Z7825,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3472,(R (R Z5091 u91 91) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5162 u124 124),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u117 Z1069 117),(R Z6541 u94 94),(R u117 Z1069 117),(R u117 Z1069 117)⟩,Z2210,Z3566⟩,⟨⟨(R (R Z254 u14 14) u38 38),(R Z5386 u120 120),(R (R Z254 u14 14) u38 38),(R (R Z254 u14 14) u38 38)⟩,⟨Z1305,Z6973,Z1305,Z1305⟩,Z2560,Z3828⟩,⟨⟨(R u4 Z560 4),(R Z5574 u124 124),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u15 Z1565 15),Z7239,(R u15 Z1565 15),(R u15 Z1565 15)⟩,(R u117 Z2748 117),(R Z4304 u124 124)⟩,⟨⟨Z887,(R Z6086 u110 110),Z887,Z887⟩,⟨(R u68 Z1863 68),(R Z7471 u80 80),(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R (R Z3073 u58 58) u64 64),(R Z4637 u124 124)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5200,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1126 u94 94),Z6682,(R Z1126 u94 94),(R Z1126 u94 94)⟩,Z2238,Z3632⟩,⟨⟨(R u4 Z341 4),(R Z5426 u91 91),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1339 u94 94),Z7024,(R Z1339 u94 94),(R Z1339 u94 94)⟩,Z2639,Z3874⟩,⟨⟨(R u78 Z634 78),(R (R Z5746 u103 103) u127 127),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u1 Z1663 1),Z7273,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u53 Z2807 53),(R (R Z4358 u91 91) u124 124)⟩,⟨⟨Z928,Z6202,Z928,Z928⟩,⟨(R (R u102 Z1971 102) u110 110),(R Z7633 u94 94),(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,Z3325,(R Z4692 u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z5265 u103 103) u124 124),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1178,(R Z6886 u80 80),Z1178,Z1178⟩,(R Z2321 u61 61),Z3696⟩,⟨⟨(R u1 Z396 1),(R (R Z5484 u91 91) u120 120),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1398,(R Z7128 u94 94),Z1398,Z1398⟩,Z2681,(R Z3962 u124 124)⟩,⟨⟨(R u15 Z713 15),(R Z5824 u120 120),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨Z1770,Z7340,Z1770,Z1770⟩,(R u57 Z2920 57),(R Z4417 u127 127)⟩,⟨⟨(R u4 Z982 4),(R Z6302 u80 80),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2040,(R Z7749 u94 94),Z2040,Z2040⟩,Z3412,(R (R Z4728 u124 124) u127 127)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z5313 u91 91),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R Z1231 u120 120),(R Z6922 u94 94),(R Z1231 u120 120),(R Z1231 u120 120)⟩,(R u15 Z2421 15),Z3763⟩,⟨⟨Z493,(R (R Z5538 u103 103) u120 120),Z493,Z493⟩,⟨(R Z1470 u61 61),(R Z7197 u80 80),(R Z1470 u61 61),(R Z1470 u61 61)⟩,(R u53 Z2726 53),(R Z4212 u103 103)⟩,⟨⟨(R (R (R Z784 u14 14) u32 32) u48 48),(R Z5989 u94 94),(R (R (R Z784 u14 14) u32 32) u48 48),(R (R (R Z784 u14 14) u32 32) u48 48)⟩,⟨(R u4 Z1827 4),(R Z7432 u80 80),(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u121 Z2944 121),Z4590⟩,⟨⟨Z1023,(R Z6361 u94 94),Z1023,Z1023⟩,(R u42 Z2137 42),Z3495,(R (R Z5098 u91 91) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5168 u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1081,(R Z6557 u94 94),Z1081,Z1081⟩,Z2217,Z3585⟩,⟨⟨(R u102 (R u78 Z274 78) 102),(R Z5394 u124 124),(R u102 (R u78 Z274 78) 102),(R u102 (R u78 Z274 78) 102)⟩,⟨(R Z1313 u58 58),Z6983,(R Z1313 u58 58),(R Z1313 u58 58)⟩,Z2598,Z3835⟩,⟨⟨(R u68 Z574 68),(R (R Z5581 u120 120) u124 124),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u15 Z1569 15),Z7246,(R u15 Z1569 15),(R u15 Z1569 15)⟩,(R u117 Z2752 117),(R Z4312 u127 127)⟩,⟨⟨Z897,Z6114,Z897,Z897⟩,⟨(R u53 Z1887 53),(R Z7480 u80 80),(R u53 Z1887 53),(R u53 Z1887 53)⟩,(R u121 (R u117 Z3148 117) 121),(R Z4645 u127 127)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z5218 u91 91) u120 120),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1130,(R Z6784 u80 80),Z1130,Z1130⟩,(R u42 Z2244 42),Z3644⟩,⟨⟨(R u4 Z351 4),(R (R Z5456 u91 91) u103 103),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1344,(R Z7038 u80 80),Z1344,Z1344⟩,Z2660,Z3879⟩,⟨⟨(R (R (R u78 Z700 78) u80 80) u110 110),Z5790,(R (R (R u78 Z700 78) u80 80) u110 110),(R (R (R u78 Z700 78) u80 80) u110 110)⟩,⟨(R u65 Z1698 65),Z7284,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u53 Z2817 53),(R (R Z4367 u91 91) u127 127)⟩,⟨⟨Z941,Z6226,Z941,Z941⟩,⟨(R (R u102 Z1976 102) u110 110),(R Z7646 u94 94),(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,Z3351,(R Z4698 u124 124)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z5282 u124 124),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1186,Z6905,Z1186,Z1186⟩,(R Z2346 u110 110),Z3718⟩,⟨⟨(R u65 Z421 65),(R (R Z5495 u91 91) u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1415 u32 32),(R Z7173 u80 80),(R Z1415 u32 32),(R Z1415 u32 32)⟩,Z2690,Z4156⟩,⟨⟨(R u15 Z717 15),(R Z5829 u124 124),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z1782,(R Z7399 u80 80),Z1782,Z1782⟩,(R u57 Z2928 57),(R Z4520 u103 103)⟩,⟨⟨(R u4 Z989 4),(R Z6313 u80 80),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u112 (R u102 Z2071 102) 112),Z7771,(R u112 (R u102 Z2071 102) 112),(R u112 (R u102 Z2071 102) 112)⟩,Z3422,(R Z5073 u91 91)⟩⟩,⟨⟨⟨Z175,(R Z5322 u91 91),Z175,Z175⟩,⟨(R u57 Z1248 57),(R Z6934 u80 80),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u128 (R u112 Z2488 112) 128),Z3780⟩,⟨⟨(R u15 Z512 15),Z5553,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R Z1495 u94 94),Z7206,(R Z1495 u94 94),(R Z1495 u94 94)⟩,(R u53 Z2732 53),Z4236⟩,⟨⟨(R u1 Z819 1),Z6034,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u4 Z1834 4),(R Z7441 u80 80),(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u57 Z3000 57),(R Z4608 u120 120)⟩,⟨⟨(R u53 Z1038 53),Z6418,(R u53 Z1038 53),(R u53 Z1038 53)⟩,(R u42 Z2147 42),Z3505,Z5106⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5179 u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1093,Z6602,Z1093,Z1093⟩,Z2222,Z3593⟩,⟨⟨(R Z328 u79 79),(R Z5407 u127 127),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1328,Z7001,Z1328,Z1328⟩,Z2606,Z3858⟩,⟨⟨(R u68 Z587 68),(R (R Z5722 u103 103) u124 124),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u15 Z1573 15),(R Z7254 u94 94),(R u15 Z1573 15),(R u15 Z1573 15)⟩,(R u53 Z2757 53),(R Z4340 u91 91)⟩,⟨⟨Z908,Z6138,Z908,Z908⟩,⟨(R u117 (R u102 Z1907 102) 117),(R Z7502 u94 94),(R u117 (R u102 Z1907 102) 117),(R u117 (R u102 Z1907 102) 117)⟩,(R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64),Z4673⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z5226,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1153,Z6809,Z1153,Z1153⟩,(R u42 Z2256 42),Z3661⟩,⟨⟨(R u68 Z366 68),(R (R (R Z5463 u91 91) u103 103) u127 127),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1349,(R Z7079 u80 80),Z1349,Z1349⟩,Z2665,Z3883⟩,⟨⟨(R (R (R (R u78 Z704 78) u80 80) u94 94) u110 110),(R Z5803 u120 120),(R (R (R (R u78 Z704 78) u80 80) u94 94) u110 110),(R (R (R (R u78 Z704 78) u80 80) u94 94) u110 110)⟩,⟨(R u42 Z1720 42),(R (R Z7297 u80 80) u94 94),(R u42 Z1720 42),(R u42 Z1720 42)⟩,(R u53 Z2821 53),Z4387⟩,⟨⟨(R Z964 u91 91),Z6262,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1984,(R Z7650 u94 94),Z1984,Z1984⟩,Z3357,(R (R Z4710 u120 120) u124 124)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z5289 u124 124),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R Z1203 u32 32),Z6910,(R Z1203 u32 32),(R Z1203 u32 32)⟩,Z2413,Z3732⟩,⟨⟨(R u65 Z428 65),(R (R Z5500 u91 91) u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u96 Z1431 96),Z7183,(R u96 Z1431 96),(R u96 Z1431 96)⟩,(R Z2715 u120 120),Z4160⟩,⟨⟨(R u15 Z721 15),(R Z5856 u127 127),(R u15 Z721 15),(R u15 Z721 15)⟩,⟨Z1805,(R Z7414 u80 80),Z1805,Z1805⟩,(R u121 Z2932 121),(R Z4536 u103 103)⟩,⟨⟨(R u68 Z1004 68),(R Z6322 u80 80),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u57 (R u42 Z2091 42) 57),Z7789,(R u57 (R u42 Z2091 42) 57),(R u57 (R u42 Z2091 42) 57)⟩,Z3465,Z5080⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z5329 u103 103),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u121 Z1271 121),(R Z6940 u80 80),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u57 (R u53 Z2512 53) 57),Z3794⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R Z5558 u127 127),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨Z1499,Z7227,Z1499,Z1499⟩,(R u117 Z2738 117),(R Z4256 u91 91)⟩,⟨⟨(R u65 Z845 65),Z6049,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1848 68),(R (R Z7450 u80 80) u94 94),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u57 Z3010 57),(R Z4619 u127 127)⟩,⟨⟨(R u117 Z1053 117),Z6462,(R u117 Z1053 117),(R u117 Z1053 117)⟩,(R (R u42 Z2159 42) u58 58),Z3536,(R Z5114 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z5157,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u117 Z1064 117),(R Z6533 u94 94),(R u117 Z1064 117),(R u117 Z1064 117)⟩,Z2196,Z3548⟩,⟨⟨Z228,(R Z5365 u103 103),Z228,Z228⟩,⟨Z1299,Z6950,Z1299,Z1299⟩,(R u121 (R u117 Z2544 117) 121),Z3823⟩,⟨⟨(R u4 Z554 4),(R Z5565 u127 127),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R (R Z1521 u14 14) u32 32),(R Z7234 u110 110),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,(R u117 Z2744 117),Z4296⟩,⟨⟨Z875,Z6074,Z875,Z875⟩,⟨(R u68 Z1859 68),(R (R Z7457 u80 80) u110 110),(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u121 Z3039 121),Z4632⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5189 u120 120) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1114,Z6654,Z1114,Z1114⟩,Z2234,Z3602⟩,⟨⟨(R u4 Z335 4),(R (R Z5420 u91 91) u103 103),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1336 u94 94),(R Z7018 u110 110),(R Z1336 u94 94),(R Z1336 u94 94)⟩,Z2623,Z3866⟩,⟨⟨(R u78 Z631 78),(R (R Z5731 u103 103) u127 127),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u128 (R u96 Z1641 96) 128),(R Z7261 u110 110),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,(R u117 Z2786 117),(R (R Z4354 u91 91) u120 120)⟩,⟨⟨Z917,Z6170,Z917,Z917⟩,⟨(R u102 Z1962 102),(R Z7568 u94 94),(R u102 Z1962 102),(R u102 Z1962 102)⟩,(R (R Z3235 u61 61) u64 64),(R Z4680 u120 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z5259 u103 103),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1172,Z6854,Z1172,Z1172⟩,(R Z2316 u61 61),Z3690⟩,⟨⟨(R u1 Z389 1),(R (R Z5480 u91 91) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1366,Z7113,Z1366,Z1366⟩,Z2677,Z3942⟩,⟨⟨(R u15 Z710 15),(R (R Z5813 u120 120) u127 127),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u102 Z1750 102),(R Z7333 u94 94),(R u102 Z1750 102),(R u102 Z1750 102)⟩,(R Z2880 u64 64),(R Z4408 u120 120)⟩,⟨⟨(R u4 Z976 4),(R Z6297 u80 80),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2003,Z7703,Z2003,Z2003⟩,Z3376,(R (R Z4720 u120 120) u127 127)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z5307 u120 120) u124 124),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u96 Z1216 96),Z6915,(R u96 Z1216 96),(R u96 Z1216 96)⟩,Z2418,Z3739⟩,⟨⟨(R u78 Z472 78),(R Z5533 u103 103),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1452,(R (R Z7192 u80 80) u94 94),Z1452,Z1452⟩,(R u53 Z2722 53),(R Z4180 u124 124)⟩,⟨⟨(R u15 Z728 15),(R Z5914 u94 94),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1818,(R Z7428 u80 80),Z1818,Z1818⟩,(R u121 Z2940 121),(R (R Z4544 u103 103) u124 124)⟩,⟨⟨(R u68 Z1013 68),(R Z6342 u80 80),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u121 Z2125 121),(R Z7827 u110 110),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3489,(R Z5093 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5164 u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1076,(R Z6545 u94 94),Z1076,Z1076⟩,Z2212,Z3572⟩,⟨⟨(R u78 Z262 78),(R Z5387 u124 124),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R Z1310 u58 58),Z6976,(R Z1310 u58 58),(R Z1310 u58 58)⟩,(R Z2581 u58 58),Z3829⟩,⟨⟨(R u4 Z563 4),(R Z5576 u127 127),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1566,Z7242,Z1566,Z1566⟩,(R u117 Z2749 117),(R Z4309 u127 127)⟩,⟨⟨Z888,Z6094,Z888,Z888⟩,⟨(R u68 Z1864 68),(R Z7472 u80 80),(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R (R Z3074 u58 58) u64 64),(R Z4638 u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z5207 u127 127),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z1127 u94 94),Z6722,(R Z1127 u94 94),(R Z1127 u94 94)⟩,Z2239,Z3633⟩,⟨⟨(R u4 Z345 4),(R (R Z5427 u91 91) u120 120),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1340 u94 94),Z7028,(R Z1340 u94 94),(R Z1340 u94 94)⟩,Z2645,Z3875⟩,⟨⟨(R u78 Z635 78),(R (R (R Z5747 u103 103) u120 120) u124 124),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u1 Z1672 1),Z7275,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u53 Z2808 53),(R (R Z4360 u91 91) u124 124)⟩,⟨⟨Z935,Z6213,Z935,Z935⟩,⟨(R (R u102 Z1972 102) u110 110),(R Z7643 u94 94),(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,Z3331,(R Z4693 u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z5267 u103 103) u127 127),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1179,Z6898,Z1179,Z1179⟩,(R Z2342 u110 110),Z3707⟩,⟨⟨(R u1 Z401 1),(R (R Z5485 u91 91) u124 124),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1404,Z7137,Z1404,Z1404⟩,Z2683,(R Z4132 u91 91)⟩,⟨⟨(R u15 Z714 15),(R Z5825 u124 124),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨Z1771,(R Z7353 u94 94),Z1771,Z1771⟩,(R u57 Z2921 57),(R Z4418 u127 127)⟩,⟨⟨(R u4 Z984 4),(R Z6306 u80 80),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R (R Z2052 u38 38) u48 48),(R Z7751 u94 94),(R (R Z2052 u38 38) u48 48),(R (R Z2052 u38 38) u48 48)⟩,Z3413,Z5065⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z5316 u91 91) u103 103),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1235,Z6923,Z1235,Z1235⟩,(R u112 Z2428 112),Z3775⟩,⟨⟨(R u15 Z499 15),(R (R Z5539 u103 103) u124 124),(R u15 Z499 15),(R u15 Z499 15)⟩,⟨(R Z1471 u61 61),(R (R Z7198 u80 80) u110 110),(R Z1471 u61 61),(R Z1471 u61 61)⟩,(R u53 Z2728 53),Z4220⟩,⟨⟨Z811,Z5993,Z811,Z811⟩,⟨(R u4 Z1828 4),(R Z7435 u80 80),(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u121 Z2945 121),Z4592⟩,⟨⟨(R u53 Z1027 53),(R Z6362 u94 94),(R u53 Z1027 53),(R u53 Z1027 53)⟩,(R u42 Z2138 42),Z3498,(R (R Z5099 u91 91) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5169 u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1087,(R Z6561 u94 94),Z1087,Z1087⟩,Z2219,Z3586⟩,⟨⟨(R u15 Z289 15),(R Z5396 u127 127),(R u15 Z289 15),(R u15 Z289 15)⟩,⟨Z1316,Z6989,Z1316,Z1316⟩,Z2600,Z3837⟩,⟨⟨(R u68 Z580 68),(R (R Z5583 u120 120) u127 127),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u15 Z1570 15),(R Z7248 u94 94),(R u15 Z1570 15),(R u15 Z1570 15)⟩,Z2753,(R Z4316 u91 91)⟩,⟨⟨Z899,Z6126,Z899,Z899⟩,⟨(R Z1893 u38 38),(R Z7481 u80 80),(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R u121 (R u117 Z3149 117) 121),(R Z4646 u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z5219 u91 91) u124 124),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1134,(R Z6787 u80 80),Z1134,Z1134⟩,(R u42 Z2245 42),Z3645⟩,⟨⟨(R u4 Z352 4),(R (R Z5458 u91 91) u103 103),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1346,Z7050,Z1346,Z1346⟩,Z2661,Z3880⟩,⟨⟨(R (R (R (R u78 Z701 78) u80 80) u94 94) u110 110),(R Z5792 u120 120),(R (R (R (R u78 Z701 78) u80 80) u94 94) u110 110),(R (R (R (R u78 Z701 78) u80 80) u94 94) u110 110)⟩,⟨Z1706,(R Z7287 u110 110),Z1706,Z1706⟩,(R u53 Z2818 53),(R (R Z4368 u91 91) u127 127)⟩,⟨⟨Z947,(R Z6234 u80 80),Z947,Z947⟩,⟨Z1978,(R Z7647 u94 94),Z1978,Z1978⟩,Z3352,(R Z4700 u124 124)⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z5284 u127 127),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1189,Z6906,Z1189,Z1189⟩,(R u62 (R u42 Z2354 42) 62),Z3719⟩,⟨⟨(R u65 Z422 65),(R (R Z5496 u91 91) u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1417 u32 32),Z7176,(R Z1417 u32 32),(R Z1417 u32 32)⟩,Z2696,Z4157⟩,⟨⟨(R u15 Z718 15),(R (R Z5832 u120 120) u124 124),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨Z1787,(R Z7402 u80 80),Z1787,Z1787⟩,(R (R (R u57 Z2929 57) u58 58) u61 61),(R Z4524 u103 103)⟩,⟨⟨(R u4 Z990 4),(R Z6314 u80 80),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2083,(R Z7772 u110 110),Z2083,Z2083⟩,Z3425,Z5074⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z5323 u91 91) u120 120),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u57 Z1251 57),(R Z6935 u80 80),(R u57 Z1251 57),(R u57 Z1251 57)⟩,(R u128 (R u112 Z2497 112) 128),Z3784⟩,⟨⟨Z517,Z5554,Z517,Z517⟩,⟨(R Z1496 u94 94),(R Z7217 u94 94),(R Z1496 u94 94),(R Z1496 u94 94)⟩,(R u53 Z2735 53),(R Z4240 u120 120)⟩,⟨⟨(R u1 Z823 1),Z6038,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u4 Z1836 4),(R Z7442 u80 80),(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u57 Z3001 57),(R Z4609 u124 124)⟩,⟨⟨(R u53 Z1039 53),(R Z6453 u94 94),(R u53 Z1039 53),(R u53 Z1039 53)⟩,(R u42 Z2149 42),Z3506,Z5107⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5180 u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1098,Z6606,Z1098,Z1098⟩,Z2223,Z3594⟩,⟨⟨(R (R Z329 u79 79) u103 103),(R Z5408 u120 120),(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨Z1329,Z7003,Z1329,Z1329⟩,Z2607,Z3859⟩,⟨⟨(R u68 Z592 68),(R (R Z5724 u103 103) u127 127),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u96 Z1581 96),Z7257,(R u96 Z1581 96),(R u96 Z1581 96)⟩,(R u62 (R u53 Z2758 53) 62),(R Z4346 u91 91)⟩,⟨⟨Z911,Z6142,Z911,Z911⟩,⟨(R u117 Z1914 117),Z7503,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u62 (R (R Z3183 u58 58) u61 61) 62),Z4674⟩⟩,⟨⟨⟨Z88,Z5227,Z88,Z88⟩,⟨Z1154,(R Z6819 u94 94),Z1154,Z1154⟩,(R u42 Z2258 42),Z3683⟩,⟨⟨(R u68 Z367 68),(R Z5475 u91 91),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1355,Z7086,Z1355,Z1355⟩,Z2666,Z3884⟩,⟨⟨(R u15 Z706 15),(R Z5804 u124 124),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u42 Z1726 42),(R Z7298 u80 80),(R u42 Z1726 42),(R u42 Z1726 42)⟩,(R u53 Z2822 53),Z4388⟩,⟨⟨Z966,Z6274,Z966,Z966⟩,⟨Z1986,Z7655,Z1986,Z1986⟩,Z3359,(R (R Z4712 u120 120) u124 124)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z5291 u127 127),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1205,Z6911,Z1205,Z1205⟩,(R u15 Z2414 15),Z3733⟩,⟨⟨(R u65 Z430 65),(R (R Z5502 u91 91) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u96 Z1432 96),(R Z7184 u110 110),(R u96 Z1432 96),(R u96 Z1432 96)⟩,(R Z2716 u124 124),Z4168⟩,⟨⟨(R u15 Z722 15),(R (R Z5857 u120 120) u124 124),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R Z1813 u103 103),(R Z7421 u80 80),(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R u121 Z2933 121),(R (R Z4538 u103 103) u120 120)⟩,⟨⟨(R u68 Z1006 68),(R Z6326 u80 80),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u57 (R u42 Z2093 42) 57),Z7818,(R u57 (R u42 Z2093 42) 57),(R u57 (R u42 Z2093 42) 57)⟩,Z3467,(R Z5085 u124 124)⟩⟩,⟨⟨⟨(R u65 Z212 65),Z5331,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u121 Z1279 121),(R Z6941 u80 80),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u57 (R u53 Z2518 53) 57),Z3800⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z5560,(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨Z1505,(R Z7228 u94 94),Z1505,Z1505⟩,(R u117 Z2739 117),(R Z4272 u103 103)⟩,⟨⟨(R u65 Z851 65),Z6058,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u68 Z1851 68),(R Z7453 u80 80),(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u57 Z3011 57),(R Z4620 u127 127)⟩,⟨⟨(R u117 Z1056 117),(R Z6493 u94 94),(R u117 Z1056 117),(R u117 Z1056 117)⟩,(R (R u42 Z2160 42) u58 58),Z3538,(R Z5140 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z5159,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u117 Z1065 117),(R Z6537 u94 94),(R u117 Z1065 117),(R u117 Z1065 117)⟩,Z2198,Z3550⟩,⟨⟨(R Z249 u14 14),(R (R Z5370 u103 103) u124 124),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1300,Z6968,Z1300,Z1300⟩,(R u121 (R u117 Z2550 117) 121),Z3826⟩,⟨⟨(R u4 Z555 4),Z5572,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1553,Z7235,Z1553,Z1553⟩,(R u117 Z2745 117),(R Z4301 u124 124)⟩,⟨⟨Z882,Z6078,Z882,Z882⟩,⟨(R u68 Z1860 68),(R Z7458 u80 80),(R u68 Z1860 68),(R u68 Z1860 68)⟩,Z3061,(R Z4634 u120 120)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5191 u124 124) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1123 u94 94),Z6666,(R Z1123 u94 94),(R Z1123 u94 94)⟩,Z2236,Z3613⟩,⟨⟨(R u4 Z339 4),(R Z5423 u91 91),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1337 u94 94),Z7019,(R Z1337 u94 94),(R Z1337 u94 94)⟩,Z2634,Z3868⟩,⟨⟨(R u78 Z632 78),(R Z5738 u103 103),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u128 (R u96 Z1650 96) 128),Z7262,(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,(R u117 (R u102 Z2789 102) 117),(R (R Z4355 u91 91) u120 120)⟩,⟨⟨Z922,(R Z6174 u80 80),Z922,Z922⟩,⟨(R u102 Z1963 102),(R Z7578 u94 94),(R u102 Z1963 102),(R u102 Z1963 102)⟩,(R Z3237 u61 61),(R Z4681 u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z5260 u103 103),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1176,Z6876,Z1176,Z1176⟩,(R Z2318 u61 61),Z3691⟩,⟨⟨(R u1 Z392 1),(R Z5482 u91 91),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1367,Z7116,Z1367,Z1367⟩,Z2679,Z3954⟩,⟨⟨(R u15 Z711 15),(R (R Z5815 u124 124) u127 127),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R Z1762 u106 106),Z7337,(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R Z2881 u64 64),(R Z4409 u124 124)⟩,⟨⟨(R u4 Z978 4),(R Z6298 u80 80),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2030,Z7725,Z2030,Z2030⟩,Z3378,(R (R Z4725 u124 124) u127 127)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z5309 u120 120) u127 127),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u96 Z1219 96),(R Z6917 u80 80),(R u96 Z1219 96),(R u96 Z1219 96)⟩,(R u15 Z2419 15),Z3741⟩,⟨⟨(R u78 Z478 78),(R Z5534 u103 103),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1453,(R Z7193 u80 80),Z1453,Z1453⟩,(R u53 Z2724 53),(R Z4188 u127 127)⟩,⟨⟨(R u15 Z729 15),(R Z5970 u80 80),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R u4 Z1822 4),(R Z7429 u80 80),(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u121 Z2942 121),(R (R Z4551 u103 103) u127 127)⟩,⟨⟨(R u68 Z1015 68),Z6354,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u121 Z2126 121),Z7835,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3491,(R Z5094 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5166,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1077,(R Z6549 u94 94),Z1077,Z1077⟩,Z2215,Z3575⟩,⟨⟨(R u102 (R u78 Z263 78) 102),(R Z5389 u127 127),(R u102 (R u78 Z263 78) 102),(R u102 (R u78 Z263 78) 102)⟩,⟨(R Z1311 u58 58),Z6977,(R Z1311 u58 58),(R Z1311 u58 58)⟩,(R Z2582 u58 58),Z3830⟩,⟨⟨(R u4 Z564 4),(R Z5578 u124 124),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u15 Z1567 15),Z7243,(R u15 Z1567 15),(R u15 Z1567 15)⟩,(R u117 Z2750 117),(R Z4310 u127 127)⟩,⟨⟨Z892,Z6106,Z892,Z892⟩,⟨Z1871,(R Z7476 u80 80),Z1871,Z1871⟩,(R (R Z3075 u58 58) u64 64),(R Z4639 u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z5208 u91 91),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z1128 u94 94),Z6755,(R Z1128 u94 94),(R Z1128 u94 94)⟩,Z2240,Z3639⟩,⟨⟨(R u4 Z346 4),(R (R Z5428 u91 91) u124 124),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1342,(R Z7031 u110 110),Z1342,Z1342⟩,Z2648,Z3876⟩,⟨⟨(R Z651 u79 79),(R (R (R Z5749 u103 103) u120 120) u127 127),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u65 Z1689 65),Z7278,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u53 Z2809 53),(R (R Z4365 u91 91) u127 127)⟩,⟨⟨Z938,Z6214,Z938,Z938⟩,⟨(R (R u102 Z1974 102) u110 110),(R Z7644 u94 94),(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,Z3337,(R Z4696 u120 120)⟩⟩,⟨⟨⟨(R u4 Z147 4),Z5279,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1180,Z6901,Z1180,Z1180⟩,(R Z2344 u110 110),Z3710⟩,⟨⟨(R u65 Z415 65),(R (R Z5487 u91 91) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1409,Z7140,Z1409,Z1409⟩,Z2684,Z4133⟩,⟨⟨(R u15 Z715 15),(R Z5827 u127 127),(R u15 Z715 15),(R u15 Z715 15)⟩,⟨Z1773,Z7365,Z1773,Z1773⟩,(R u57 Z2922 57),(R Z4419 u127 127)⟩,⟨⟨(R u4 Z986 4),(R (R Z6309 u80 80) u94 94),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R (R Z2056 u38 38) u48 48),(R Z7760 u94 94),(R (R Z2056 u38 38) u48 48),(R (R Z2056 u38 38) u48 48)⟩,Z3417,(R Z5070 u124 124)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z5318 u91 91),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u57 Z1239 57),(R Z6928 u110 110),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R (R (R Z2453 u79 79) u103 103) u127 127),Z3776⟩,⟨⟨(R u15 Z500 15),(R (R Z5541 u103 103) u127 127),(R u15 Z500 15),(R u15 Z500 15)⟩,⟨(R Z1472 u61 61),(R Z7199 u80 80),(R Z1472 u61 61),(R Z1472 u61 61)⟩,(R u53 Z2729 53),Z4224⟩,⟨⟨(R u1 Z814 1),Z5998,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1831 4),(R Z7438 u80 80),(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u121 Z2981 121),Z4604⟩,⟨⟨(R u53 Z1032 53),Z6370,(R u53 Z1032 53),(R u53 Z1032 53)⟩,(R u42 Z2140 42),Z3500,(R (R Z5101 u91 91) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5171 u127 127),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1088,Z6570,Z1088,Z1088⟩,Z2220,Z3589⟩,⟨⟨(R u15 Z290 15),Z5403,(R u15 Z290 15),(R u15 Z290 15)⟩,⟨Z1317,(R Z6992 u94 94),Z1317,Z1317⟩,Z2601,Z3840⟩,⟨⟨(R u68 Z581 68),(R (R Z5585 u124 124) u127 127),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1571,(R Z7250 u94 94),Z1571,Z1571⟩,(R u53 Z2754 53),(R (R Z4328 u91 91) u103 103)⟩,⟨⟨Z901,(R Z6129 u94 94),Z901,Z901⟩,⟨(R u117 (R u102 Z1903 102) 117),(R (R Z7483 u80 80) u110 110),(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64),(R Z4647 u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z5221 u91 91) u127 127),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1135,(R Z6791 u80 80),Z1135,Z1135⟩,(R u42 Z2246 42),Z3647⟩,⟨⟨(R u4 Z353 4),(R (R (R Z5460 u91 91) u103 103) u120 120),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1347,(R Z7070 u80 80),Z1347,Z1347⟩,Z2662,Z3881⟩,⟨⟨(R (R (R (R u78 Z702 78) u80 80) u94 94) u110 110),(R Z5793 u124 124),(R (R (R (R u78 Z702 78) u80 80) u94 94) u110 110),(R (R (R (R u78 Z702 78) u80 80) u94 94) u110 110)⟩,⟨Z1712,Z7290,Z1712,Z1712⟩,(R u53 Z2819 53),(R Z4380 u103 103)⟩,⟨⟨Z950,Z6238,Z950,Z950⟩,⟨Z1981,(R (R Z7648 u94 94) u110 110),Z1981,Z1981⟩,Z3353,(R Z4705 u127 127)⟩⟩,⟨⟨⟨(R u4 Z156 4),Z5286,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1192,(R Z6907 u94 94),Z1192,Z1192⟩,Z2401,Z3722⟩,⟨⟨(R u65 Z424 65),(R (R Z5498 u91 91) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1419 u32 32),(R Z7178 u94 94),(R Z1419 u32 32),(R Z1419 u32 32)⟩,(R (R Z2713 u120 120) u124 124),Z4158⟩,⟨⟨(R u15 Z719 15),(R (R Z5834 u120 120) u127 127),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨Z1789,(R Z7409 u80 80),Z1789,Z1789⟩,(R u121 Z2930 121),(R Z4532 u103 103)⟩,⟨⟨(R u68 Z999 68),(R Z6316 u80 80),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u57 (R u42 Z2086 42) 57),Z7785,(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,Z3427,(R Z5077 u103 103)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z5324 u91 91) u124 124),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u121 Z1268 121),(R (R Z6936 u80 80) u94 94),(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u112 (R (R Z2502 u80 80) u110 110) 112),Z3787⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R Z5555 u120 120),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨(R Z1497 u94 94),Z7220,(R Z1497 u94 94),(R Z1497 u94 94)⟩,(R (R u53 Z2736 53) u61 61),(R Z4242 u124 124)⟩,⟨⟨(R u65 Z840 65),(R Z6042 u80 80),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1837 4),(R (R Z7444 u80 80) u94 94),(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u57 Z3002 57),(R Z4612 u124 124)⟩,⟨⟨(R u53 Z1041 53),(R Z6454 u94 94),(R u53 Z1041 53),(R u53 Z1041 53)⟩,(R u42 Z2151 42),Z3531,Z5109⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5182 u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1099,Z6610,Z1099,Z1099⟩,Z2224,Z3595⟩,⟨⟨(R (R Z332 u79 79) u103 103),(R (R Z5412 u120 120) u124 124),(R (R Z332 u79 79) u103 103),(R (R Z332 u79 79) u103 103)⟩,⟨Z1330,Z7004,Z1330,Z1330⟩,Z2608,Z3860⟩,⟨⟨(R Z595 u80 80),(R Z5726 u103 103),(R Z595 u80 80),(R Z595 u80 80)⟩,⟨(R (R (R Z1605 u79 79) u91 91) u127 127),Z7258,(R (R (R Z1605 u79 79) u91 91) u127 127),(R (R (R Z1605 u79 79) u91 91) u127 127)⟩,(R u53 Z2760 53),(R Z4348 u91 91)⟩,⟨⟨Z913,Z6146,Z913,Z913⟩,⟨(R u117 Z1917 117),Z7513,(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R (R Z3232 u61 61) u64 64),Z4676⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z5229,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1155,Z6820,Z1155,Z1155⟩,(R Z2267 u48 48),Z3684⟩,⟨⟨(R u68 Z372 68),(R Z5476 u91 91),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1358,Z7093,Z1358,Z1358⟩,Z2667,Z3885⟩,⟨⟨(R u15 Z707 15),(R Z5806 u127 127),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R Z1735 u38 38),(R Z7302 u80 80),(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R u117 Z2845 117),Z4390⟩,⟨⟨(R Z967 u91 91),(R Z6278 u110 110),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1995,(R Z7656 u110 110),Z1995,Z1995⟩,Z3372,(R (R Z4717 u120 120) u127 127)⟩⟩,⟨⟨⟨(R u68 Z162 68),Z5298,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R Z1207 u32 32),Z6912,(R Z1207 u32 32),(R Z1207 u32 32)⟩,Z2415,Z3735⟩,⟨⟨(R u65 Z431 65),(R (R (R Z5503 u91 91) u120 120) u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1444 u91 91) u124 124),Z7185,(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,(R (R Z2717 u120 120) u124 124),Z4169⟩,⟨⟨(R u15 Z723 15),(R (R Z5859 u120 120) u127 127),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R Z1814 u103 103),(R Z7423 u80 80),(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u121 Z2934 121),(R (R Z4540 u103 103) u120 120)⟩,⟨⟨(R u68 Z1008 68),(R Z6330 u80 80),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u57 Z2095 57),(R Z7819 u110 110),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3470,(R Z5087 u127 127)⟩⟩,⟨⟨⟨(R u65 Z213 65),Z5332,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u121 Z1280 121),(R (R Z6942 u80 80) u110 110),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u57 (R u53 Z2524 53) 57),Z3801⟩,⟨⟨Z546,Z5561,Z546,Z546⟩,⟨(R u62 Z1507 62),Z7229,(R u62 Z1507 62),(R u62 Z1507 62)⟩,(R u117 Z2740 117),Z4280⟩,⟨⟨Z859,(R Z6061 u94 94),Z859,Z859⟩,⟨(R u68 Z1853 68),(R Z7454 u80 80),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u57 Z3012 57),Z4626⟩,⟨⟨(R u117 Z1058 117),(R Z6494 u94 94),(R u117 Z1058 117),(R u117 Z1058 117)⟩,(R (R u42 Z2161 42) u58 58),Z3540,(R Z5142 u103 103)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19182 ok19182)
