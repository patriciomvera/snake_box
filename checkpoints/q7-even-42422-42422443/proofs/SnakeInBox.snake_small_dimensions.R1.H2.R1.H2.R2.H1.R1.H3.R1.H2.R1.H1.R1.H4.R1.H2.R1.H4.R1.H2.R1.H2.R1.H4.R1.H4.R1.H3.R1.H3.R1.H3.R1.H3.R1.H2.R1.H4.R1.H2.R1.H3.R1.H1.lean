import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1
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
private def s31101 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3277145) (lf 8191291225207982391364) (lf 286725)) (node (lf 8486322021408760414342) (lf 1035951066443415604) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 5973286981) (lf 124805576458276) (lf 5973286981) (lf 5973286981)) (node (lf 909355) (lf 846758100785922068) (lf 909355) (lf 909355))) (node (node (lf 1646737) (lf 139649519812615) (lf 1646737) (lf 1646737)) (node (lf 12819194023) (lf 8265069188806141919290) (lf 12819194023) (lf 12819194023)) (node (lf 131406606491791) (lf 7231799293808627335180) (lf 131406606491791) (lf 131406606491791)) (node (lf 958547) (lf 7969849206241004863510) (lf 958547) (lf 958547))) (node (node (lf 10403111059) (lf 139652338728965) (lf 10403111059) (lf 10403111059)) (node (lf 135802102669479) (lf 9150593980134220103758) (lf 135802102669479) (lf 135802102669479)) (node (lf 122610110881943) (lf 7969660050658608447502) (lf 122610110881943) (lf 122610110881943)) (node (lf 1007675) (lf 6936768493214165762080) (lf 1007675) (lf 1007675))) (node (node (lf 4093812749) (lf 1144026467081486380) (lf 4093812749) (lf 4093812749)) (node (lf 17114325175) (lf 1022398488668962828) (lf 17114325175) (lf 17114325175)) (node (lf 53332690018385) (lf 8191291195521168441358) (lf 53332690018385) (lf 53332690018385)) (node (lf 3211569) (lf 999890383721447462) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1335435) (lf 3539303) (lf 1335435) (lf 1335435)) (node (lf 12416524453) (lf 7527109351664846848054) (lf 12416524453) (lf 12416524453)) (node (lf 1679563) (lf 1022424880169648188) (lf 1679563) (lf 1679563)) (node (lf 7584194661) (lf 6125012669280108625942) (lf 7584194661) (lf 7584194661))) (node (node (lf 7453250302387237781643) (lf 1035927978779656246) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1369155862660448272) (lf 8486511182484352008250) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 101553901350691461164236816) (lf 6125039685380314759180) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1108019663920054450) (lf 7305631313796454940698) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 5838921751) (lf 139653412601861) (lf 5838921751) (lf 5838921751)) (node (lf 11511025036863824265240) (lf 1117015860944044116) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 66526426882133) (lf 6493947546356924235790) (lf 66526426882133) (lf 66526426882133)) (node (lf 211114555015264) (lf 7231979448788838760480) (lf 211114555015264) (lf 211114555015264))) (node (node (lf 4228079639) (lf 9150593961442522431532) (lf 4228079639) (lf 4228079639)) (node (lf 855787295642878112) (lf 1022405085873045518) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 15101272273) (lf 6125012668180596998164) (lf 15101272273) (lf 15101272273)) (node (lf 3211577) (lf 7674728336952530599984) (lf 3211577) (lf 3211577)))) (node (node (node (lf 188423) (lf 3506547) (lf 188423) (lf 188423)) (node (lf 33538393350181) (lf 8265105215404137693238) (lf 33538393350181) (lf 33538393350181)) (node (lf 114912724082829) (lf 124809468772446) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906676909) (lf 7010483406417541988374) (lf 15906676909) (lf 15906676909))) (node (node (lf 9961593089371192508422) (lf 927853682484691020) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 3557187619) (lf 9298276008120105762874) (lf 3557187619) (lf 3557187619)) (node (lf 8855446076609906933904) (lf 7674638245168773726220) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 2023543) (lf 6936804518712649908250) (lf 2023543) (lf 2023543))) (node (node (lf 3825410069) (lf 139654889267324) (lf 3825410069) (lf 3825410069)) (node (lf 94905178124557991190806554) (lf 1144039664039788630) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1008925627905540248) (lf 7674566188674247294990) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3195149) (lf 972865487422292000) (lf 3195149) (lf 3195149))) (node (node (lf 15100813465) (lf 1116992771199516724) (lf 15100813465) (lf 15100813465)) (node (lf 97926090784102505085681668) (lf 1022435872601735188) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 134706081079461) (lf 7231844334202947633172) (lf 134706081079461) (lf 134706081079461)) (node (lf 3342661) (lf 7969885253729721565240) (lf 3342661) (lf 3342661)))) (node (node (node (lf 204817) (lf 3506557) (lf 204817) (lf 204817)) (node (lf 130304812884133) (lf 1144040761403949110) (lf 130304812884133) (lf 130304812884133)) (node (lf 52232238784527) (lf 6789068428839538032652) (lf 52232238784527) (lf 52232238784527)) (node (lf 2089199) (lf 8191147084731138834454) (lf 2089199) (lf 2089199))) (node (node (lf 10805715087) (lf 139651802259534) (lf 10805715087) (lf 10805715087)) (node (lf 93091568025196665124454420) (lf 1144031966787190860) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 12544308434414017740820) (lf 7674728317161321299980) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16577650871) (lf 7674737332057157451802) (lf 16577650871) (lf 16577650871))) (node (node (lf 1269787) (lf 8855256905078282829868) (lf 1269787) (lf 1269787)) (node (lf 8389107771) (lf 9298276029010826690656) (lf 8389107771) (lf 8389107771)) (node (lf 1826911) (lf 6936804512115580141582) (lf 1826911) (lf 1826911)) (node (lf 3522845) (lf 8191210142822503530532) (lf 3522845) (lf 3522845))) (node (node (lf 88255274414894044227608580) (lf 1026933971449659444) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 98531217821735768226848774) (lf 1022431474957811738) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1108012517094375590) (lf 7231916391796985692180) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3260753) (lf 8191291220809935880252) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 286727) (lf 3440993) (lf 999906876395864132) (lf 286727)) (node (lf 3825541159) (lf 139653009899572) (lf 3825541159) (lf 3825541159)) (node (lf 7047159881) (lf 124805710676006) (lf 7047159881) (lf 7047159881)) (node (lf 1958125) (lf 8191210134026410508308) (lf 1958125) (lf 1958125))) (node (node (lf 7379454317793767374980) (lf 136348368306228) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 16040386703) (lf 9150512904345811009594) (lf 16040386703) (lf 16040386703)) (node (lf 8781650092566125297806) (lf 8191029985643268849676) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 679987) (lf 7969885235038023893014) (lf 679987) (lf 679987))) (node (node (lf 14161240211) (lf 1135030259721961479) (lf 14161240211) (lf 14161240211)) (node (lf 105015642742935) (lf 9150666037728258162766) (lf 105015642742935) (lf 105015642742935)) (node (lf 118211661586583) (lf 5903633721598635327502) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980484285) (lf 7674638256163890004000) (lf 16980484285) (lf 16980484285))) (node (node (lf 1279055281669701644) (lf 963864884029325356) (lf 1279055281669701644) (lf 1279055281669701644)) (node (lf 17114325179) (lf 1022407284762116108) (lf 17114325179) (lf 17114325179)) (node (lf 6510338081) (lf 5682272796012252938260) (lf 6510338081) (lf 6510338081)) (node (lf 3326257) (lf 7231970450385677025328) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1597603) (lf 3359083) (lf 1597603) (lf 1597603)) (node (lf 3959791659) (lf 7896125297933001785398) (lf 3959791659) (lf 3959791659)) (node (lf 13893197963) (lf 1022424880303865918) (lf 13893197963) (lf 13893197963)) (node (lf 8389501029) (lf 7010456384819777716246) (lf 8389501029) (lf 8389501029))) (node (node (lf 5167521805) (lf 1135007169977434117) (lf 5167521805) (lf 5167521805)) (node (lf 1450153) (lf 1144037463137452090) (lf 1450153) (lf 1450153)) (node (lf 123709085573321) (lf 7010483400919983849484) (lf 123709085573321) (lf 123709085573321)) (node (lf 8121131093) (lf 720660609754202138) (lf 8121131093) (lf 8121131093))) (node (node (lf 118209782145171) (lf 139654083772421) (lf 118209782145171) (lf 118209782145171)) (node (lf 12416639145) (lf 139653278367828) (lf 12416639145) (lf 12416639145)) (node (lf 103972048137830297584173080) (lf 7231817309306648477710) (lf 103972048137830297584173080) (lf 103972048137830297584173080)) (node (lf 3195139) (lf 8191210140623480274976) (lf 3195139) (lf 3195139))) (node (node (lf 6375858203) (lf 8855464070661142249516) (lf 6375858203) (lf 6375858203)) (node (lf 104465954111648) (lf 124804100063246) (lf 104465954111648) (lf 104465954111648)) (node (lf 1013431976446263456) (lf 7010456383720266088468) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3326265) (lf 891809490222497840) (lf 3326265) (lf 3326265)))) (node (node (node (lf 1237127) (lf 3424633) (lf 1237127) (lf 1237127)) (node (lf 90673421238059478307651620) (lf 8412724203990356328502) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14027432133) (lf 5903597691702104670220) (lf 14027432133) (lf 14027432133)) (node (lf 1957999) (lf 7969714098252183502870) (lf 1957999) (lf 1957999))) (node (node (lf 1187857) (lf 1080976068271767559) (lf 1187857) (lf 1187857)) (node (lf 12282388627) (lf 1144027568740614220) (lf 12282388627) (lf 12282388627)) (node (lf 5704933443) (lf 7010591487311040937996) (lf 5704933443) (lf 5704933443)) (node (lf 7986798679) (lf 8191183115727181119514) (lf 7986798679) (lf 7986798679))) (node (node (lf 5973155865) (lf 94563637559340) (lf 5973155865) (lf 5973155865)) (node (lf 105015911276699) (lf 1144050659156230230) (lf 105015911276699) (lf 105015911276699)) (node (lf 1117015867454455960) (lf 6789140487533087719438) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 3244303) (lf 6936768495413189017636) (lf 3244303) (lf 3244303))) (node (node (lf 11208532131) (lf 1026922976333217844) (lf 11208532131) (lf 11208532131)) (node (lf 125907840344261) (lf 1022405086409916438) (lf 125907840344261) (lf 125907840344261)) (node (lf 1099004218327990436) (lf 720657311219318804) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3260743) (lf 7231979464182001549372) (lf 3260743) (lf 3260743)))) (node (node (node (lf 598041) (lf 3309953) (lf 598041) (lf 598041)) (node (lf 8707655931444491223180) (lf 9298276005921082507318) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 100949364644900102929465358) (lf 7674512144379207122956) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7584161873) (lf 7305739397988488773654) (lf 7584161873) (lf 7584161873))) (node (node (lf 11879456909) (lf 126450682986501) (lf 11879456909) (lf 11879456909)) (node (lf 34638441930775) (lf 8855464088253328293964) (lf 34638441930775) (lf 34638441930775)) (node (lf 52232775721031) (lf 936825695286984716) (lf 52232775721031) (lf 52232775721031)) (node (lf 8120901689) (lf 936833391868379162) (lf 8120901689) (lf 8120901689))) (node (node (lf 12550627475) (lf 7600896322462261133356) (lf 12550627475) (lf 12550627475)) (node (lf 8389107757) (lf 1144046262049177700) (lf 8389107757) (lf 8389107757)) (node (lf 6376054863) (lf 7674692289463813898254) (lf 6376054863) (lf 6376054863)) (node (lf 3490079) (lf 6936768496512700645414) (lf 3490079) (lf 3490079))) (node (node (lf 1026915284114751620) (lf 117653516222516) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 118211393151171) (lf 1022413883174158368) (lf 118211393151171) (lf 118211393151171)) (node (lf 57731273498697) (lf 6936804515414115024916) (lf 57731273498697) (lf 57731273498697)) (node (lf 3424597) (lf 999902478349353020) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1204357) (lf 3424613) (lf 999907975907491910) (lf 1204357)) (node (lf 7046766629) (lf 1117019159478976564) (lf 7046766629) (lf 7046766629)) (node (lf 14027399365) (lf 1022431476434206768) (lf 14027399365) (lf 14027399365)) (node (lf 1958115) (lf 7674737328758622568468) (lf 1958115) (lf 1958115))) (node (node (lf 10403029131) (lf 17046741044) (lf 10403029131) (lf 10403029131)) (node (lf 1071953479747289230) (lf 1080966172667183162) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 53331750412365) (lf 6789095450437302304780) (lf 53331750412365) (lf 53331750412365)) (node (lf 2007251) (lf 8191327228716233981974) (lf 2007251) (lf 2007251))) (node (node (lf 5704458261) (lf 1035953265466703877) (lf 5704458261) (lf 5704458261)) (node (lf 9076653869361651925142) (lf 1144052857642647630) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798002144061571270) (lf 7010438366023221690382) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 140204243271870) (lf 7010591498306157215776) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 6375612443) (lf 139649520140332) (lf 6375612443) (lf 6375612443)) (node (lf 12819341473) (lf 1022425976460066828) (lf 12819341473) (lf 12819341473)) (node (lf 6510223393) (lf 6789077440436839301140) (lf 6510223393) (lf 6510223393)) (node (lf 3506485) (lf 8191201142220318539824) (lf 3506485) (lf 3506485)))) (node (node (node (lf 303109) (lf 3506539) (lf 303109) (lf 303109)) (node (lf 12550774955) (lf 1144026467752575030) (lf 12550774955) (lf 12550774955)) (node (lf 44535388872717) (lf 1022431477776384068) (lf 44535388872717) (lf 44535388872717)) (node (lf 8389500973) (lf 7969687076654419230742) (lf 8389500973) (lf 8389500973))) (node (node (lf 112711552868493) (lf 927843786745823290) (lf 112711552868493) (lf 112711552868493)) (node (lf 132503030833321) (lf 1144039662160740410) (lf 132503030833321) (lf 132503030833321)) (node (lf 132505178595473) (lf 720652913172807692) (lf 132505178595473) (lf 132505178595473)) (node (lf 8389566517) (lf 7010510430214329516058) (lf 8389566517) (lf 8389566517))) (node (node (lf 963870386017198214) (lf 1135043453861691397) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 16711622809) (lf 139654620708948) (lf 16711622809) (lf 16711622809)) (node (lf 123709622509769) (lf 8191048001141289992206) (lf 123709622509769) (lf 123709622509769)) (node (lf 3514795) (lf 882793494874718240) (lf 3514795) (lf 3514795))) (node (node (lf 6375858191) (lf 9150666019036560490540) (lf 6375858191) (lf 6375858191)) (node (lf 13624713411) (lf 1022407285298987028) (lf 13624713411) (lf 13624713411)) (node (lf 1892579) (lf 8191048004439824875540) (lf 1892579) (lf 1892579)) (node (lf 3473723) (lf 7674692312553558081592) (lf 3473723) (lf 3473723)))) (node (node (node (lf 139271) (lf 3539321) (lf 139271) (lf 139271)) (node (lf 97318390292621) (lf 9298167919530025418806) (lf 97318390292621) (lf 97318390292621)) (node (lf 130306155323533) (lf 7674485122781442850828) (lf 130306155323533) (lf 130306155323533)) (node (lf 16175194343) (lf 6936714444521079078934) (lf 16175194343) (lf 16175194343))) (node (node (lf 5435957263) (lf 139651668041804) (lf 5435957263) (lf 5435957263)) (node (lf 33538661834789) (lf 1117004865827668044) (lf 33538661834789) (lf 33538661834789)) (node (lf 14430134419) (lf 7674692288364302270476) (lf 14430134419) (lf 14430134419)) (node (lf 16712130791) (lf 7969840201240773361690) (lf 16712130791) (lf 16712130791))) (node (node (lf 14563877015) (lf 1035922479140732972) (lf 14563877015) (lf 14563877015)) (node (lf 846779546229620890) (lf 1144039664710877280) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1728667) (lf 7305658328797149446158) (lf 1728667) (lf 1728667)) (node (lf 3211543) (lf 7010591500505180471332) (lf 3211543) (lf 3211543))) (node (node (lf 8338730055520019054755) (lf 1135009369000722484) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1026932878448541828) (lf 1022425977131155478) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 108203214782563847118798918) (lf 7231862348601457147924) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3457357) (lf 8191210156016643063868) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1253511) (lf 1026915279751708679) (lf 1253511) (lf 1253511)) (node (lf 11879669927) (lf 7896125300132025040954) (lf 11879669927) (lf 11879669927)) (node (lf 131405666967751) (lf 5682272791614206427148) (lf 131405666967751) (lf 131405666967751)) (node (lf 111225344864161882050265136) (lf 7231970436092025864214) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 14027202705) (lf 17046339589) (lf 14027202705) (lf 14027202705)) (node (lf 93696104730989123407855654) (lf 1144046260438564940) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 103367511432038939215151174) (lf 5534689832924518449166) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 136905641107641) (lf 6493992592248802672672) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 2214813709) (lf 8855274919476792344620) (lf 2214813709) (lf 2214813709)) (node (lf 16980091053) (lf 9298240003512342544486) (lf 16980091053) (lf 16980091053)) (node (lf 140202833862871) (lf 7674701296663068655630) (lf 140202833862871) (lf 140202833862871)) (node (lf 3162407) (lf 828753597881057318) (lf 3162407) (lf 3162407))) (node (node (lf 10847144904496058220550) (lf 136347495596084) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8486466154191170060422) (lf 1022431475360464928) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66528037642341) (lf 7969822183543728963604) (lf 66528037642341) (lf 66528037642341)) (node (lf 3359063) (lf 891817186803892286) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1204359) (lf 3359079) (lf 999917871512141912) (lf 1204359)) (node (lf 11342766245) (lf 139654083772468) (lf 11342766245) (lf 11342766245)) (node (lf 1663051) (lf 1022424879901212728) (lf 1663051) (lf 1663051)) (node (lf 1859755) (lf 936830093333495828) (lf 1859755) (lf 1859755))) (node (node (lf 11476787339) (lf 100064484294710) (lf 11476787339) (lf 11476787339)) (node (lf 1450033) (lf 8486466146488078221370) (lf 1450033) (lf 1450033)) (node (lf 62128917192781) (lf 7674539165976971395084) (lf 62128917192781) (lf 62128917192781)) (node (lf 2023603) (lf 6789122479731647971354) (lf 2023603) (lf 2023603))) (node (node (lf 83572884127876) (lf 1080990361923141637) (lf 83572884127876) (lf 83572884127876)) (node (lf 1515577) (lf 1117010363385823316) (lf 1515577) (lf 1515577)) (node (lf 9076798002144061472918) (lf 7969669057857863204878) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8389599345) (lf 7674692299359418548256) (lf 8389599345) (lf 8389599345))) (node (node (lf 4228128783) (lf 1144031964639707180) (lf 4228128783) (lf 4228128783)) (node (lf 12685090993) (lf 124803965845516) (lf 12685090993) (lf 12685090993)) (node (lf 15101321377) (lf 7674521155976508391444) (lf 15101321377) (lf 15101321377)) (node (lf 3424567) (lf 7969849220534656024624) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1351813) (lf 3359091) (lf 1351813) (lf 1351813)) (node (lf 1400971) (lf 1144027567264219190) (lf 1400971) (lf 1400971)) (node (lf 12249124497688531386380) (lf 124807723941956) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 16175177933) (lf 6125039690877872898070) (lf 16175177933) (lf 16175177933))) (node (node (lf 918828891447050372) (lf 1035930177802911802) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 16174686353) (lf 1144040761672384570) (lf 16174686353) (lf 16174686353)) (node (lf 8855446076609906966728) (lf 7010510422517748121612) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 16980582645) (lf 7305703371390492999706) (lf 16980582645) (lf 16980582645))) (node (node (lf 2214797335) (lf 139654620831864) (lf 2214797335) (lf 2214797335)) (node (lf 94905178124558541550665770) (lf 8855446079352376918102) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 136903762043033) (lf 6789122473134578204686) (lf 136903762043033) (lf 136903762043033)) (node (lf 3227913) (lf 7969930276531855818784) (lf 3227913) (lf 3227913))) (node (node (lf 1318945) (lf 1144052855360946220) (lf 1318945) (lf 1318945)) (node (lf 1613893) (lf 1022424877485293588) (lf 1613893) (lf 1613893)) (node (lf 57731139018789) (lf 6493974571253223391252) (lf 57731139018789) (lf 57731139018789)) (node (lf 3547567) (lf 7969849224932702535736) (lf 3547567) (lf 3547567)))) (node (node (node (lf 139269) (lf 3391869) (lf 139269) (lf 139269)) (node (lf 103915728511141) (lf 9298185933928534933558) (lf 103915728511141) (lf 103915728511141)) (node (lf 8707800064226900869260) (lf 5682263784414951669772) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 17114718439) (lf 8191102048734865047574) (lf 17114718439) (lf 17114718439))) (node (node (lf 3288604689) (lf 1080977169192976462) (lf 3288604689) (lf 3288604689)) (node (lf 33538661720085) (lf 8412679180088710447180) (lf 33538661720085) (lf 33538661720085)) (node (lf 12544308436063486623812) (lf 7674701295563557027852) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 17114783959) (lf 7674701303260138422298) (lf 17114783959) (lf 17114783959))) (node (node (lf 12416458905) (lf 139649519878188) (lf 12416458905) (lf 12416458905)) (node (lf 4094124085) (lf 1144040764222521440) (lf 4094124085) (lf 4094124085)) (node (lf 2072801) (lf 7305703364793423233038) (lf 2072801) (lf 2072801)) (node (lf 3375389) (lf 7969840206738331500580) (lf 3375389) (lf 3375389))) (node (node (lf 29140078370853) (lf 1008918473160097844) (lf 29140078370853) (lf 29140078370853)) (node (lf 56630687948871) (lf 1022407285701640218) (lf 56630687948871) (lf 56630687948871)) (node (lf 135805189808295) (lf 8191102047635353419796) (lf 135805189808295) (lf 135805189808295)) (node (lf 3457359) (lf 882808888037507132) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1384581) (lf 1116987273641295877) (lf 1384581) (lf 1384581)) (node (lf 11879637135) (lf 8855355991966666555450) (lf 11879637135) (lf 11879637135)) (node (lf 113813078204559) (lf 6493929530858903093260) (lf 113813078204559) (lf 113813078204559)) (node (lf 1085498367919390896) (lf 8191201127926667378710) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10134659219) (lf 1080981567373705302) (lf 10134659219) (lf 10134659219)) (node (lf 101717107957911) (lf 1008919572671791182) (lf 101717107957911) (lf 101717107957911)) (node (lf 103367511432038389123694614) (lf 6789068429939049660430) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1121531563521802424) (lf 8191093047033168429088) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 4093861901) (lf 7896125292435443646508) (lf 4093861901) (lf 4093861901)) (node (lf 12819325111) (lf 9298276037806919712880) (lf 12819325111) (lf 12819325111)) (node (lf 17114587343) (lf 882783599270068238) (lf 17114587343) (lf 17114587343)) (node (lf 3440941) (lf 7969885243834116915238) (lf 3440941) (lf 3440941))) (node (node (lf 127005875314855) (lf 1117010363385823284) (lf 127005875314855) (lf 127005875314855)) (node (lf 4899528773) (lf 1022413883442593828) (lf 4899528773) (lf 4899528773)) (node (lf 893027) (lf 7231970434992514236436) (lf 893027) (lf 893027)) (node (lf 3490135) (lf 8191327250706466537534) (lf 3490135) (lf 3490135)))))) (node (node (node (node (node (lf 548869) (lf 3293529) (lf 936856481612562500) (lf 548869)) (node (lf 1384489) (lf 1080987063388209204) (lf 1384489) (lf 1384489)) (node (lf 7047028805) (lf 1022420480646676518) (lf 7047028805) (lf 7047028805)) (node (lf 811051) (lf 7231979442191768993812) (lf 811051) (lf 811051))) (node (node (lf 1384601) (lf 5637570565) (lf 1384601) (lf 1384601)) (node (lf 11476983951) (lf 8412643141396086767674) (lf 11476983951) (lf 11476983951)) (node (lf 8781650092566125297862) (lf 7305586270103599759372) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 958515) (lf 8191210135125922136086) (lf 958515) (lf 958515))) (node (node (lf 12013723795) (lf 139652339130454) (lf 12013723795) (lf 12013723795)) (node (lf 135802102669463) (lf 9298167932724164952142) (lf 135802102669463) (lf 135802102669463)) (node (lf 119311441649815) (lf 8191020979543525720078) (lf 119311441649815) (lf 119311441649815)) (node (lf 2072701) (lf 7010555469509138186272) (lf 2072701) (lf 2072701))) (node (node (lf 1279055281669750804) (lf 8265069181109560524844) (lf 1279055281669750804) (lf 1279055281669750804)) (node (lf 2089151) (lf 1022399588180606988) (lf 2089151) (lf 2089151)) (node (lf 6510338137) (lf 936826794798612494) (lf 6510338137) (lf 6510338137)) (node (lf 3244337) (lf 6936804530807277813808) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1597579) (lf 3211625) (lf 1597579) (lf 1597579)) (node (lf 12416589993) (lf 8264979114614571089974) (lf 12416589993) (lf 12416589993)) (node (lf 13758980235) (lf 1022425979681292348) (lf 13758980235) (lf 13758980235)) (node (lf 8389533805) (lf 6493947550754970746902) (lf 8389533805) (lf 8389533805))) (node (node (lf 1155085) (lf 1080963975053443126) (lf 1155085) (lf 1155085)) (node (lf 11216124826914660876304) (lf 8855446063959214129210) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 123709085573325) (lf 6493974566855176880140) (lf 123709085573325) (lf 123709085573325)) (node (lf 2007157) (lf 7674566195271317061658) (lf 2007157) (lf 2007157))) (node (node (lf 84023517546404981246148614) (lf 139653412855910) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 94300641405253634983526424) (lf 1135030259721961556) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 66526963769431) (lf 6789095451536813932558) (lf 66526963769431) (lf 66526963769431)) (node (lf 211114554949728) (lf 7305766425083811184672) (lf 211114554949728) (lf 211114554949728))) (node (node (lf 6375563287) (lf 9298167914032467279916) (lf 6375563287) (lf 6375563287)) (node (lf 104466222612656) (lf 1022420479036063758) (lf 104466222612656) (lf 104466222612656)) (node (lf 15101272225) (lf 6493947549655459119124) (lf 15101272225) (lf 15101272225)) (node (lf 3227961) (lf 8191237171017337569328) (lf 3227961) (lf 3227961)))) (node (node (node (lf 319495) (lf 3539315) (lf 319495) (lf 319495)) (node (lf 26941055082509) (lf 8412679167994082541622) (lf 26941055082509) (lf 26941055082509)) (node (lf 13758980293) (lf 5460875833932270125068) (lf 13758980293) (lf 13758980293)) (node (lf 16980484301) (lf 7231844335302459260950) (lf 16980484301) (lf 16980484301))) (node (node (lf 13892722831) (lf 963882479503720524) (lf 13892722831) (lf 13892722831)) (node (lf 3959873587) (lf 1144050657277182010) (lf 3959873587) (lf 3959873587)) (node (lf 8855446076609772716176) (lf 8191147079233580695564) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 8121147495) (lf 7010591495007622332442) (lf 8121147495) (lf 8121147495))) (node (node (lf 5972893717) (lf 819749693805723692) (lf 5972893717) (lf 5972893717)) (node (lf 105016045559963) (lf 9150666042126304673878) (lf 105016045559963) (lf 105016045559963)) (node (lf 1117015867454570648) (lf 7969714093854136991758) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 3244301) (lf 999887085186564128) (lf 3244301) (lf 3244301))) (node (node (lf 15100813457) (lf 139650190983220) (lf 15100813457) (lf 15100813457)) (node (lf 97926681079912863791333380) (lf 972858891627593748) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 134705543946405) (lf 7674566191972782178324) (lf 134705543946405) (lf 134705543946405)) (node (lf 3162439) (lf 8191246182614638837816) (lf 3162439) (lf 3162439)))) (node (node (node (lf 335889) (lf 3539325) (lf 335889) (lf 335889)) (node (lf 130304812884109) (lf 9150666024534118629430) (lf 130304812884109) (lf 130304812884109)) (node (lf 52232104501263) (lf 6936642381429482881036) (lf 52232104501263) (lf 52232104501263)) (node (lf 1958095) (lf 792716004769005590) (lf 1958095) (lf 1958095))) (node (node (lf 11879456911) (lf 117656670355540) (lf 11879456911) (lf 11879456911)) (node (lf 93091568025198314593222676) (lf 8855446073854818779212) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 12544308436063486509076) (lf 8191246158425383026700) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 2039929) (lf 8191246166121964421146) (lf 2039929) (lf 2039929))) (node (node (lf 221203) (lf 9150404810258172526636) (lf 221203) (lf 221203)) (node (lf 4094074925) (lf 1144050659827318880) (lf 4094074925) (lf 4094074925)) (node (lf 53332690001999) (lf 7010591488410552565774) (lf 53332690001999) (lf 53332690001999)) (node (lf 3408159) (lf 7674737337554715590692) (lf 3408159) (lf 3408159))) (node (node (lf 774711505958748292) (lf 1080977167783411764) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 118211393167559) (lf 1022435873004388378) (lf 118211393167559) (lf 118211393167559)) (node (lf 9076870067985174806694) (lf 7674638249566820237332) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3342673) (lf 936852083566051388) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 548899) (lf 3473761) (lf 7969930297422576746566) (lf 548899)) (node (lf 7046766631) (lf 1080989262411497524) (lf 7046766631) (lf 7046766631)) (node (lf 13490512069) (lf 1022418282294476848) (lf 13490512069) (lf 13490512069)) (node (lf 1941731) (lf 855765300040679444) (lf 1941731) (lf 1941731))) (node (node (lf 1006739467) (lf 136348502523956) (lf 1006739467) (lf 1006739467)) (node (lf 16040583311) (lf 1144027567532654650) (lf 16040583311) (lf 16040583311)) (node (lf 8781650092566125265038) (lf 5903651734897633214476) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 111830139851395718072385586) (lf 8191246163922941165590) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 7748434236364146507923) (lf 139653010202720) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135801968320663) (lf 9298239990318203011150) (lf 135801968320663) (lf 135801968320663)) (node (lf 122609976533143) (lf 6493929531958414721038) (lf 122609976533143) (lf 122609976533143)) (node (lf 139104597409980) (lf 8191147090228696973344) (lf 139104597409980) (lf 139104597409980))) (node (node (lf 2214813719) (lf 1008900880974118956) (lf 2214813719) (lf 2214813719)) (node (lf 17114325175) (lf 1022418279878557708) (lf 17114325175) (lf 17114325175)) (node (lf 6510288977) (lf 5903633724897170210836) (lf 6510288977) (lf 6510288977)) (node (lf 3375413) (lf 7305757426680649449520) (lf 3375413) (lf 3375413)))) (node (node (node (lf 7158066364012550996100) (lf 3391851) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3959775243) (lf 8265060179407863906358) (lf 3959775243) (lf 3959775243)) (node (lf 1663171) (lf 972881979761164350) (lf 1663171) (lf 1663171)) (node (lf 7315693645) (lf 7231817313704694988822) (lf 7315693645) (lf 7315693645))) (node (node (lf 5167751181) (lf 1135007170581987382) (lf 5167751181) (lf 5167751181)) (node (lf 1450129) (lf 8486529196882861523002) (lf 1450129) (lf 1450129)) (node (lf 132505178595529) (lf 7674566187574735667212) (lf 132505178595529) (lf 132505178595529)) (node (lf 8121131061) (lf 6936714446720102334490) (lf 8121131061) (lf 8121131061))) (node (node (lf 819738705199775878) (lf 139654083944560) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 12416639129) (lf 139653412601940) (lf 12416639129) (lf 12416639129)) (node (lf 103972048106303450790821912) (lf 7305604285601620901902) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3293443) (lf 855771897110446112) (lf 3293443) (lf 3293443))) (node (node (lf 4228046863) (lf 9150611975841031946284) (lf 4228046863) (lf 4228046863)) (node (lf 103366442483872) (lf 675621314609987604) (lf 103366442483872) (lf 103366442483872)) (node (lf 827491) (lf 7305604288900155785236) (lf 827491) (lf 827491)) (node (lf 3359035) (lf 8191291214212866113584) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1368199) (lf 3449251) (lf 1368199) (lf 1368199)) (node (lf 90673421238059478307651596) (lf 8486511180285328752694) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 114912724033677) (lf 6493893502061884063756) (lf 114912724033677) (lf 114912724033677)) (node (lf 7584211047) (lf 8191075027137100775446) (lf 7584211047) (lf 7584211047))) (node (node (lf 1140973581) (lf 1117004865827602437) (lf 1140973581) (lf 1140973581)) (node (lf 12550824099) (lf 963882476215369804) (lf 12550824099) (lf 12550824099)) (node (lf 5704933395) (lf 7969822179145682452492) (lf 5704933395) (lf 5704933395)) (node (lf 7986798647) (lf 7010609509406131847194) (lf 7986798647) (lf 7986798647))) (node (node (lf 10268893333) (lf 963864884029063212) (lf 10268893333) (lf 10268893333)) (node (lf 855787295844221098) (lf 1144052858179518550) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1827027) (lf 6936714440123032567822) (lf 1827027) (lf 1827027)) (node (lf 3195157) (lf 7010555471708161441828) (lf 3195157) (lf 3195157))) (node (node (lf 11476967587) (lf 1035930175722176564) (lf 11476967587) (lf 11476967587)) (node (lf 918844288368394372) (lf 1022407285433204758) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 9003074083391570215076) (lf 6493992585651732906004) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3342663) (lf 7305766440476973973564) (lf 3342663) (lf 3342663)))) (node (node (node (lf 598057) (lf 3342721) (lf 598057) (lf 598057)) (node (lf 8707709976289488486540) (lf 1144050657008746550) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 100949364644899552838074382) (lf 7969660049559096819724) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7584161841) (lf 7969822184643240591382) (lf 7584161841) (lf 7584161841))) (node (node (lf 14026940557) (lf 136347495596037) (lf 14026940557) (lf 14026940557)) (node (lf 31339772698647) (lf 1144039663368699980) (lf 31339772698647) (lf 31339772698647)) (node (lf 52232775720983) (lf 8191327223218675843084) (lf 52232775720983) (lf 52232775720983)) (node (lf 66527500640313) (lf 8191327230915257237530) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12550627467) (lf 7896044227642150830124) (lf 12550627467) (lf 12550627467)) (node (lf 12685107373) (lf 1144050660095754340) (lf 12685107373) (lf 12685107373)) (node (lf 15101321431) (lf 7969840194643703595022) (lf 15101321431) (lf 15101321431)) (node (lf 3522847) (lf 8191147093527231856678) (lf 3522847) (lf 3522847))) (node (node (lf 1026915284316102788) (lf 123151745450036) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 127008023109831) (lf 1022418281220735008) (lf 127008023109831) (lf 127008023109831)) (node (lf 66528037642343) (lf 7010591491709087449108) (lf 66528037642343) (lf 66528037642343)) (node (lf 3473749) (lf 882809987549134910) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 1335429) (lf 3457381) (lf 8191327260602071187536) (lf 1335429)) (node (lf 3825606697) (lf 139653412601908) (lf 3825606697) (lf 3825606697)) (node (lf 14564270277) (lf 124806381764656) (lf 14564270277) (lf 14564270277)) (node (lf 1958091) (lf 8191246162823429537812) (lf 1958091) (lf 1958091))) (node (node (lf 11476770955) (lf 17046757428) (lf 11476770955) (lf 11476770955)) (node (lf 1071961176731369614) (lf 1116994970223018042) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 62127843434573) (lf 6936669403027247153164) (lf 62127843434573) (lf 62127843434573)) (node (lf 2007219) (lf 999881587628425238) (lf 2007219) (lf 2007219))) (node (node (lf 5704687637) (lf 139653278367749) (lf 5704687637) (lf 5704687637)) (node (lf 9076626847213796245654) (lf 1008923970718318676) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8191327264458147414166) (lf 7231799294908138962958) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 140204243140798) (lf 7969822190140798730272) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 2214780943) (lf 8265105209906579554348) (lf 2214780943) (lf 2214780943)) (node (lf 12819308721) (lf 1022431474018287628) (lf 12819308721) (lf 12819308721)) (node (lf 12986944728738332016672) (lf 6936651393026784149524) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3522869) (lf 846773493948710960) (lf 3522869) (lf 3522869)))) (node (node (node (lf 565253) (lf 3285391) (lf 565253) (lf 565253)) (node (lf 11611234443) (lf 7896134305132256542774) (lf 11611234443) (lf 11611234443)) (node (lf 12249124497688531386436) (lf 1022435875822960708) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7315497005) (lf 8191048005539336503318) (lf 7315497005) (lf 7315497005))) (node (node (lf 774698310208405636) (lf 102263507550266) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11879686289) (lf 8855473085556978401338) (lf 11879686289) (lf 11879686289)) (node (lf 132506252353741) (lf 6936714439023520940044) (lf 132506252353741) (lf 132506252353741)) (node (lf 7852564565) (lf 8191102050933888303130) (lf 7852564565) (lf 7852564565))) (node (node (lf 963870385950048390) (lf 139654620708869) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1116994424628641944) (lf 139654889177172) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 136904298930391) (lf 693632414920163342) (lf 136904298930391) (lf 136904298930391)) (node (lf 3383707) (lf 7969885240535582031904) (lf 3383707) (lf 3383707))) (node (node (lf 10551816850932691550222) (lf 9298239971626505338924) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 13624729795) (lf 1022413882368851988) (lf 13624729795) (lf 13624729795)) (node (lf 1859779) (lf 693635713455046676) (lf 1859779) (lf 1859779)) (node (lf 3506491) (lf 7969840217733447778360) (lf 3506491) (lf 3506491)))) (node (node (node (lf 204807) (lf 3187075) (lf 204807) (lf 204807)) (node (lf 103915460059301) (lf 1144037462869016630) (lf 103915460059301) (lf 103915460059301)) (node (lf 15906480325) (lf 8190993956846249820172) (lf 15906480325) (lf 15906480325)) (node (lf 17114734831) (lf 7010501420816051503126) (lf 17114734831) (lf 17114734831))) (node (node (lf 2214731789) (lf 963883579015348302) (lf 2214731789) (lf 2214731789)) (node (lf 33538930286629) (lf 1135019264605585484) (lf 33538930286629) (lf 33538930286629)) (node (lf 1728707) (lf 7969840193544191967244) (lf 1728707) (lf 1728707)) (node (lf 16712130775) (lf 8191201130125690634266) (lf 16712130775) (lf 16712130775))) (node (node (lf 10805780629) (lf 1080958476085526572) (lf 10805780629) (lf 10805780629)) (node (lf 855786745484361882) (lf 8855473106447699329120) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1663131) (lf 6936768483318561112078) (lf 1663131) (lf 1663131)) (node (lf 3277079) (lf 7674674287159932289060) (lf 3277079) (lf 3277079))) (node (node (lf 1351717) (lf 139650459451444) (lf 1351717) (lf 1351717)) (node (lf 1026932878649892996) (lf 1022439171270885398) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 108203214782563847118798886) (lf 7674584206371291693076) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3490125) (lf 855787290273235004) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1646727) (lf 1035922479140667397) (lf 1646727) (lf 1646727)) (node (lf 12819243179) (lf 8265060181606887161914) (lf 12819243179) (lf 12819243179)) (node (lf 114912858267791) (lf 5903633720499123699724) (lf 114912858267791) (lf 114912858267791)) (node (lf 132507057660081) (lf 7305757412386998288406) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1204243) (lf 17046741076) (lf 1204243) (lf 1204243)) (node (lf 93696104730989123407855638) (lf 1144050658485141580) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103367511432038939215151126) (lf 5682263785514463297550) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136905708437720) (lf 6789140497428692369440) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 4093911067) (lf 9150422824656682041388) (lf 4093911067) (lf 4093911067)) (node (lf 138551150198956) (lf 1144046262183395430) (lf 138551150198956) (lf 138551150198956)) (node (lf 140202833862863) (lf 7969849201842958352398) (lf 140202833862863) (lf 140202833862863)) (node (lf 3211559) (lf 7010609516003201613862) (lf 3211559) (lf 3211559))) (node (node (lf 10847144912192706764806) (lf 17046339636) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 8486466157489772093574) (lf 1022435873407041568) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 62129454227497) (lf 8191183112428646236180) (lf 62129454227497) (lf 62129454227497)) (node (lf 3408215) (lf 7969930293024530235454) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1335431) (lf 3408231) (lf 1335431) (lf 1335431)) (node (lf 11879653543) (lf 1135043453861691444) (lf 11879653543) (lf 11879653543)) (node (lf 5302231115) (lf 1022435875017654328) (lf 5302231115) (lf 5302231115)) (node (lf 1663147) (lf 8191327227616722354196) (lf 1663147) (lf 1663147))) (node (node (lf 13624270987) (lf 100064618512438) (lf 13624270987) (lf 13624270987)) (node (lf 62125695672361) (lf 9150548933142830039098) (lf 62125695672361) (lf 62125695672361)) (node (lf 101553310987325458780586000) (lf 7969687071156861091852) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1859795) (lf 6936696432321592819738) (lf 1859795) (lf 1859795))) (node (node (lf 10000416900) (lf 1117019159478976517) (lf 10000416900) (lf 10000416900)) (node (lf 66524279136309) (lf 139652338729044) (lf 66524279136309) (lf 66524279136309)) (node (lf 9076798001593970114710) (lf 8191029986742780477454) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389599329) (lf 7969840204539308245024) (lf 8389599329) (lf 8389599329))) (node (node (lf 6375612431) (lf 8412724198492798189612) (lf 6375612431) (lf 6375612431)) (node (lf 12685090977) (lf 1022398488803180558) (lf 12685090977) (lf 12685090977)) (node (lf 123710025179345) (lf 7969669061156398088212) (lf 123710025179345) (lf 123710025179345)) (node (lf 3473719) (lf 8191210149419573297200) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1613957) (lf 3391859) (lf 1613957) (lf 1613957)) (node (lf 12550758563) (lf 1008906378532257846) (lf 12550758563) (lf 12550758563)) (node (lf 12249124496039062568972) (lf 1022435876628267088) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16175177901) (lf 6493974572352735019030) (lf 16175177901) (lf 16175177901))) (node (node (lf 918828891648401540) (lf 1135009369605242938) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1466419) (lf 9150666026733141884986) (lf 1466419) (lf 1466419)) (node (lf 8265082710607389065360) (lf 8191102043237306908684) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 16712114405) (lf 7674638252865355120666) (lf 16712114405) (lf 16712114405))) (node (node (lf 3825410071) (lf 139654889177093) (lf 3825410071) (lf 3825410071)) (node (lf 94905178124558541550665754) (lf 9150593984532266614870) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 136904298930377) (lf 6936696425724523053070) (lf 136904298930377) (lf 136904298930377)) (node (lf 3260681) (lf 8191291205416773091360) (lf 3260681) (lf 3260681))) (node (node (lf 270361) (lf 918834384642424884) (lf 270361) (lf 270361)) (node (lf 46734412128323) (lf 1022425976996937748) (lf 46734412128323) (lf 46734412128323)) (node (lf 107598678076773038304280644) (lf 6789122476433113088020) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3178821) (lf 8191210153817619808312) (lf 3178821) (lf 3178821)))) (node (node (node (lf 204805) (lf 3416479) (lf 204805) (lf 204805)) (node (lf 97318390243469) (lf 1144039661892304950) (lf 97318390243469) (lf 97318390243469)) (node (lf 1695823) (lf 5903624713299868942348) (lf 1695823) (lf 1695823)) (node (lf 16040911055) (lf 6936768487716607623190) (lf 16040911055) (lf 16040911055))) (node (node (lf 5436088337) (lf 1080977169327194190) (lf 5436088337) (lf 5436088337)) (node (lf 93091568025198314593337380) (lf 8855401037858544992332) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12544182333624451366932) (lf 7969849200743446724620) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 17114783927) (lf 7969849208440028119066) (lf 17114783927) (lf 17114783927))) (node (node (lf 14563942553) (lf 7527091331768779194412) (lf 14563942553) (lf 14563942553)) (node (lf 68723570860085) (lf 9150666047623862812768) (lf 68723570860085) (lf 68723570860085)) (node (lf 2072781) (lf 7674638246268285353998) (lf 2072781) (lf 2072781)) (node (lf 3440925) (lf 8191201135623248773156) (lf 3440925) (lf 3440925))) (node (node (lf 55528894308389) (lf 1117004865827602484) (lf 55528894308389) (lf 55528894308389)) (node (lf 98530627489893313900199942) (lf 1022420479841370138) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1108016365720846534) (lf 6789194534027151147028) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3490127) (lf 7969885255928744820796) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1646725) (lf 1116987273641295879) (lf 1646725) (lf 1646725)) (node (lf 12819243151) (lf 9150503897146556252218) (lf 12819243151) (lf 12819243151)) (node (lf 122609439694991) (lf 6789077436038792790028) (lf 122609439694991) (lf 122609439694991)) (node (lf 1085498367919390896) (lf 846759200297549846) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10403094675) (lf 1117010363385823237) (lf 10403094675) (lf 10403094675)) (node (lf 105015777091751) (lf 139651801841742) (lf 105015777091751) (lf 105015777091751)) (node (lf 119311441748167) (lf 6936642382528994508814) (lf 119311441748167) (lf 119311441748167)) (node (lf 136905708208312) (lf 6789149504627947126816) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 2214764557) (lf 8265060173910305767468) (lf 2214764557) (lf 2214764557)) (node (lf 1564859) (lf 1144050660901060720) (lf 1564859) (lf 1564859)) (node (lf 140202699579599) (lf 7674737325460087685134) (lf 140202699579599) (lf 140202699579599)) (node (lf 3457325) (lf 8191246172719034187814) (lf 3457325) (lf 3457325))) (node (node (lf 12282290339) (lf 1135024762163740724) (lf 12282290339) (lf 12282290339)) (node (lf 5973286983) (lf 1022418281489170468) (lf 5973286983) (lf 5973286983)) (node (lf 893003) (lf 7674692292762348781588) (lf 893003) (lf 893003)) (node (lf 3539287) (lf 972881980096708670) (lf 3539287) (lf 3539287)))))) (node (node (node (node (node (lf 90119) (lf 3342681) (lf 8191327254005001420868) (lf 90119)) (node (lf 2751782949) (lf 1117015860944044084) (lf 2751782949) (lf 2751782949)) (node (lf 5973352521) (lf 1022424878693253158) (lf 5973352521) (lf 5973352521)) (node (lf 614443) (lf 7674701299961603538964) (lf 614443) (lf 614443))) (node (node (lf 1646745) (lf 126450682724357) (lf 1646745) (lf 1646745)) (node (lf 12819193999) (lf 8486430117691059191866) (lf 12819193999) (lf 12819193999)) (node (lf 8191291231262545068174) (lf 7674521151578461880332) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 974931) (lf 855766399552307222) (lf 974931) (lf 974931))) (node (node (lf 14161207443) (lf 1035951066443415557) (lf 14161207443) (lf 14161207443)) (node (lf 105015642841239) (lf 1144037464479629390) (lf 105015642841239) (lf 105015642841239)) (node (lf 135804250415255) (lf 666610817155891214) (lf 135804250415255) (lf 135804250415255)) (node (lf 14020088513050675347516) (lf 7231916398394055458848) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1279055281669750796) (lf 8412643133699505373228) (lf 1279055281669750796) (lf 1279055281669750796)) (node (lf 12819325111) (lf 1022401787203895308) (lf 12819325111) (lf 12819325111)) (node (lf 6510338129) (lf 8191327224318187470862) (lf 6510338129) (lf 6510338129)) (node (lf 3260721) (lf 828759095439196208) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1335443) (lf 3309929) (lf 1335443) (lf 1335443)) (node (lf 828759099802173604) (lf 8486340043499488362550) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 13893198019) (lf 1022431477239513148) (lf 13893198019) (lf 13893198019)) (node (lf 7584194637) (lf 6789095455934860443670) (lf 7584194637) (lf 7584194637))) (node (node (lf 5167489035) (lf 1116992771199516677) (lf 5167489035) (lf 5167489035)) (node (lf 1450157) (lf 9150593969139103825978) (lf 1450157) (lf 1450157)) (node (lf 132505178595533) (lf 6789122472035066576908) (lf 132505178595533) (lf 132505178595533)) (node (lf 8389599349) (lf 7969714100451206758426) (lf 8389599349) (lf 8389599349))) (node (node (lf 118207768879251) (lf 139653412872294) (lf 118207768879251) (lf 118207768879251)) (node (lf 11511308765289750265880) (lf 139653009899604) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 66526963769429) (lf 6936669404126758780942) (lf 66526963769429) (lf 66526963769429)) (node (lf 1729450434685173856) (lf 7674701306558673305632) (lf 1729450434685173856) (lf 1729450434685173856))) (node (node (lf 4228079631) (lf 1144037462197927980) (lf 4228079631) (lf 4228079631)) (node (lf 104466222612640) (lf 1022424877082640398) (lf 104466222612640) (lf 104466222612640)) (node (lf 15101206689) (lf 6789095454835348815892) (lf 15101206689) (lf 15101206689)) (node (lf 3277113) (lf 882802290967740464) (lf 3277113) (lf 3277113)))) (node (node (node (lf 581639) (lf 3252619) (lf 581639) (lf 581639)) (node (lf 33538393350157) (lf 8855401025763917086774) (lf 33538393350157) (lf 33538393350157)) (node (lf 112713566560397) (lf 5534662810227242549260) (lf 112713566560397) (lf 112713566560397)) (node (lf 16980484269) (lf 7305631311597431685142) (lf 16980484269) (lf 16980484269))) (node (node (lf 13892706443) (lf 1008918473160097799) (lf 13892706443) (lf 13892706443)) (node (lf 12550856883) (lf 1144052856300470330) (lf 12550856883) (lf 12550856883)) (node (lf 1728595) (lf 792710507210866700) (lf 1728595) (lf 1728595)) (node (lf 8121147479) (lf 7674674281662374150170) (lf 8121147479) (lf 8121147479))) (node (node (lf 3825475609) (lf 837764092583641132) (lf 3825475609) (lf 3825475609)) (node (lf 103916399648923) (lf 9298239994716249522262) (lf 103916399648923) (lf 103916399648923)) (node (lf 1117012018962432152) (lf 8191075022739054264334) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 3293453) (lf 6789149506826970382372) (lf 3293453) (lf 3293453))) (node (node (lf 123156108083344) (lf 918836583665713204) (lf 123156108083344) (lf 123156108083344)) (node (lf 97926681115941660810297348) (lf 124804502716436) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1099008066820260036) (lf 7969714097152671875092) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3211591) (lf 8191327247407931654200) (lf 3211591) (lf 3211591)))) (node (node (node (lf 598033) (lf 3383707) (lf 598033) (lf 598033)) (node (lf 6936768500368374268044) (lf 9298239977124063477814) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 100949364644900102929465414) (lf 7010429357724455305228) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1974385) (lf 6936804516513626652694) (lf 1974385) (lf 1974385))) (node (node (lf 14026940559) (lf 117656804573268) (lf 14026940559) (lf 14026940559)) (node (lf 1499191) (lf 9150593979034708475980) (lf 1499191) (lf 1499191)) (node (lf 1761367) (lf 7969930265536739541004) (lf 1761367) (lf 1761367)) (node (lf 8121032793) (lf 7969930273233320935450) (lf 8121032793) (lf 8121032793))) (node (node (lf 221195) (lf 1144014372453400620) (lf 221195) (lf 221195)) (node (lf 68723570810925) (lf 1144052858850607200) (lf 68723570810925) (lf 68723570810925)) (node (lf 6510338135) (lf 8191183109130111352846) (lf 6510338135) (lf 6510338135)) (node (lf 3440927) (lf 999889284209819684) (lf 3440927) (lf 3440927))) (node (node (lf 8412490009117514285188) (lf 1117005965339246644) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 127007486189767) (lf 124804905369626) (lf 127007486189767) (lf 127007486189767)) (node (lf 62129454243941) (lf 8191147083631627206676) (lf 62129454243941) (lf 62129454243941)) (node (lf 3375445) (lf 8191327249606954909756) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3514795) (lf 936857581124190278) (lf 77978150488493595035746308)) (node (lf 3288670245) (lf 1117018059967332404) (lf 3288670245) (lf 3288670245)) (node (lf 14027399367) (lf 1022420481317765168) (lf 14027399367) (lf 14027399367)) (node (lf 1941707) (lf 7674728321559367811092) (lf 1941707) (lf 1941707))) (node (node (lf 1812062219) (lf 138546787024901) (lf 1812062219) (lf 1812062219)) (node (lf 855780697633505422) (lf 1008908577555513402) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 8781650092016033906830) (lf 6125012663782550487052) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2023669) (lf 8191291199919214952470) (lf 2023669) (lf 2023669))) (node (node (lf 1220629) (lf 139653009899527) (lf 1220629) (lf 1220629)) (node (lf 7010591510958326464662) (lf 1144046260572782670) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804653068439) (lf 6789077437138304417806) (lf 135804653068439) (lf 135804653068439)) (node (lf 140203773386943) (lf 792721502327144480) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 2214813711) (lf 1080958476085788716) (lf 2214813711) (lf 2214813711)) (node (lf 12819341497) (lf 1022420478901846028) (lf 12819341497) (lf 12819341497)) (node (lf 53332287299617) (lf 6051207677487115059220) (lf 53332287299617) (lf 53332287299617)) (node (lf 3424565) (lf 7674692308155511570480) (lf 3424565) (lf 3424565)))) (node (node (node (lf 106501) (lf 3441003) (lf 106501) (lf 106501)) (node (lf 1417387) (lf 8855355989767643299894) (lf 1417387) (lf 1417387)) (node (lf 1663115) (lf 124807321288766) (lf 1663115) (lf 1663115)) (node (lf 7315693613) (lf 7305604289999667413014) (lf 7315693613) (lf 7315693613))) (node (node (lf 81000834017446539126980612) (lf 139650190983173) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1974449) (lf 8855464078357723643962) (lf 1974449) (lf 1974449)) (node (lf 132506252353743) (lf 7969714092754625363980) (lf 132506252353743) (lf 132506252353743)) (node (lf 8389566565) (lf 7010501423015074758682) (lf 8389566565) (lf 8389566565))) (node (node (lf 963853893275631750) (lf 139654083772423) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 16711622839) (lf 1117024657037197396) (lf 16711622839) (lf 16711622839)) (node (lf 103972048137830297584074776) (lf 7674539167076483022862) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3416479) (lf 7305793446681575456800) (lf 3416479) (lf 3416479))) (node (node (lf 6375530511) (lf 1144039661221216300) (lf 6375530511) (lf 6375530511)) (node (lf 4765294659) (lf 1022401787740766228) (lf 4765294659) (lf 4765294659)) (node (lf 843875) (lf 7674539170375017906196) (lf 843875) (lf 843875)) (node (lf 3391803) (lf 999895881279586352) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1630343) (lf 3473785) (lf 1630343) (lf 1630343)) (node (lf 90673421238057828838834188) (lf 8855446061760190873654) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 15906513101) (lf 6936615359831718608908) (lf 15906513101) (lf 15906513101)) (node (lf 7584211023) (lf 720658410730946582) (lf 7584211023) (lf 7584211023))) (node (node (lf 2214731791) (lf 139651667558405) (lf 2214731791) (lf 2214731791)) (node (lf 12550824083) (lf 1008918473160163404) (lf 12550824083) (lf 12550824083)) (node (lf 1761491) (lf 8191183108030599725068) (lf 1761491) (lf 1761491)) (node (lf 7986667575) (lf 7231970438291049119770) (lf 7986667575) (lf 7986667575))) (node (node (lf 10805780631) (lf 1008900880973856812) (lf 10805780631) (lf 10805780631)) (node (lf 855787295844221082) (lf 8486529217773582450784) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1827019) (lf 8191093037137563779086) (lf 1827019) (lf 1827019)) (node (lf 3277077) (lf 8191147092427720228900) (lf 3277077) (lf 3277077))) (node (node (lf 12013838499) (lf 1080966172666970164) (lf 12013838499) (lf 12013838499)) (node (lf 8412634141899923931268) (lf 1022420479572934678) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892455) (lf 6936714443421567451156) (lf 1892455) (lf 1892455)) (node (lf 3375437) (lf 7674701321951836094524) (lf 3375437) (lf 3375437)))) (node (node (node (lf 79791760605869320014184452) (lf 126452897726469) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 8707709974640019669132) (lf 1144052856032034870) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912858300559) (lf 8191020978444014092300) (lf 114912858300559) (lf 114912858300559)) (node (lf 62129454063665) (lf 8191183113528157863958) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 11879587985) (lf 136348368306260) (lf 11879587985) (lf 11879587985)) (node (lf 34638307680295) (lf 1144040762880344140) (lf 34638307680295) (lf 34638307680295)) (node (lf 48934106488855) (lf 972854492306014220) (lf 48934106488855) (lf 48934106488855)) (node (lf 113643491687329514818043960) (lf 972862188887408666) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 102264984453258) (lf 8264979109117012951084) (lf 102264984453258) (lf 102264984453258)) (node (lf 16980091067) (lf 1144052859119042660) (lf 16980091067) (lf 16980091067)) (node (lf 15101321423) (lf 8191201123528620867598) (lf 15101321423) (lf 15101321423)) (node (lf 3195173) (lf 792724800862027814) (lf 3195173) (lf 3195173))) (node (node (lf 1368103) (lf 125351037141044) (lf 1368103) (lf 1368103)) (node (lf 7896134315035445444742) (lf 1022420480244023328) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 62129454243881) (lf 7231952420594004721684) (lf 62129454243881) (lf 62129454243881)) (node (lf 3490133) (lf 7969885257028256448574) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1597573) (lf 3506533) (lf 972891875701358672) (lf 1597573)) (node (lf 7046832169) (lf 1117024657037197364) (lf 7046832169) (lf 7046832169)) (node (lf 14564335817) (lf 1022420481854636088) (lf 14564335817) (lf 14564335817)) (node (lf 1958059) (lf 7969930269934786052116) (lf 1958059) (lf 1958059))) (node (node (lf 13624254603) (lf 837769595174993974) (lf 13624254603) (lf 13624254603)) (node (lf 1071961176731336846) (lf 139650459664442) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 62128917192783) (lf 7010456379322219577356) (lf 62128917192783) (lf 62128917192783)) (node (lf 2023651) (lf 6125039693076896153626) (lf 2023651) (lf 2023651))) (node (node (lf 83418980840614172431630340) (lf 139653278638180) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9076653869361651826838) (lf 1026938369496236116) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798002144061571222) (lf 7305586271203111387150) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 140203706269886) (lf 8191183119025716002848) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 4228128791) (lf 8412679162496524402732) (lf 4228128791) (lf 4228128791)) (node (lf 12819308705) (lf 972854491970469900) (lf 12819308705) (lf 12819308705)) (node (lf 15101321433) (lf 7010438369321756573716) (lf 15101321433) (lf 15101321433)) (node (lf 3359031) (lf 7305766433879904206896) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1155205) (lf 3457393) (lf 1155205) (lf 1155205)) (node (lf 1400995) (lf 8265069186607118663734) (lf 1400995) (lf 1400995)) (node (lf 12248998395249496195084) (lf 972885279906660420) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 16175177957) (lf 693636812966674454) (lf 16175177957) (lf 16175177957))) (node (node (lf 918813498284261508) (lf 963872583764852794) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 16174686381) (lf 9150620990736868098106) (lf 16174686381) (lf 16174686381)) (node (lf 132506252353737) (lf 7010501415318493364236) (lf 132506252353737) (lf 132506252353737)) (node (lf 7852564533) (lf 6936768489915630878746) (lf 7852564533) (lf 7852564533))) (node (node (lf 1253401) (lf 139654620815480) (lf 1253401) (lf 1253401)) (node (lf 1531963) (lf 8412724221582542372950) (lf 1531963) (lf 1531963)) (node (lf 123709622509721) (lf 6051252710184853962766) (lf 123709622509721) (lf 123709622509721)) (node (lf 3178761) (lf 8191246169420499304480) (lf 3178761) (lf 3178761))) (node (node (lf 10551960982613844508694) (lf 1144046258291081260) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 14161600707) (lf 1022418280415428628) (lf 14161600707) (lf 14161600707)) (node (lf 1859747) (lf 6051252713483388846100) (lf 1859747) (lf 1859747)) (node (lf 3522875) (lf 8191201146618365050936) (lf 3522875) (lf 3522875)))) (node (node (node (lf 335879) (lf 3219847) (lf 335879) (lf 335879)) (node (lf 95119232770189) (lf 8855464076158700388406) (lf 95119232770189) (lf 95119232770189)) (node (lf 13758931085) (lf 639588119879991308) (lf 13758931085) (lf 13758931085)) (node (lf 16175194319) (lf 8191093041535610290198) (lf 16175194319) (lf 16175194319))) (node (node (lf 3288473613) (lf 1008919575289135182) (lf 3288473613) (lf 3288473613)) (node (lf 33538930286613) (lf 139651667624012) (lf 33538930286613) (lf 33538930286613)) (node (lf 1728659) (lf 8191201122429109239820) (lf 1728659) (lf 1728659)) (node (lf 16712130743) (lf 846761399320805402) (lf 16712130743) (lf 16712130743))) (node (node (lf 12416393365) (lf 1116987273641361452) (lf 12416393365) (lf 12416393365)) (node (lf 1548349) (lf 9150621011627589025888) (lf 1548349) (lf 1548349)) (node (lf 122059885199514) (lf 7010555459613533536270) (lf 122059885199514) (lf 122059885199514)) (node (lf 3293463) (lf 7010609514903689986084) (lf 3293463) (lf 3293463))) (node (node (lf 29140078338083) (lf 112155823800372) (lf 29140078338083) (lf 29140078338083)) (node (lf 1630279) (lf 124804636934166) (lf 1630279) (lf 1630279)) (node (lf 108203214782563297027211302) (lf 6789149498030877360148) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3539277) (lf 7969876248729490063420) (lf 3539277) (lf 3539277)))) (node (node (node (lf 1187973) (lf 1035922479140667399) (lf 1187973) (lf 1187973)) (node (lf 11879669903) (lf 8412634134196832010298) (lf 11879669903) (lf 11879669903)) (node (lf 122609573945487) (lf 6051207673089068548108) (lf 122609573945487) (lf 122609573945487)) (node (lf 132507124990160) (lf 7674692293861860409366) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 1543675923) (lf 1008923973335646294) (lf 1543675923) (lf 1543675923)) (node (lf 93696104703966975552176150) (lf 1144052857508429900) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 103367511405016791359471638) (lf 5903624714399380570126) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 136905708437688) (lf 6936714450018637217824) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1812111373) (lf 9297996777246626889772) (lf 1812111373) (lf 1812111373)) (node (lf 1564735) (lf 1144050660229972070) (lf 1564735) (lf 1564735)) (node (lf 14967038159) (lf 8191210130727875624974) (lf 14967038159) (lf 14967038159)) (node (lf 3309863) (lf 8191210143922015158310) (lf 3309863) (lf 3309863))) (node (node (lf 12282306727) (lf 1008923970718318644) (lf 12282306727) (lf 12282306727)) (node (lf 8486466157489704943750) (lf 124805308022816) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 108807751456828358694338600) (lf 828743702276407316) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3424599) (lf 8191291221909447508030) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1597575) (lf 3424615) (lf 1597575) (lf 1597575)) (node (lf 12416524455) (lf 139654620708916) (lf 12416524455) (lf 12416524455)) (node (lf 13893214411) (lf 124806918635576) (lf 13893214411) (lf 13893214411)) (node (lf 1071986468854513834) (lf 972858890352525332) (lf 1071986468854513834) (lf 1071986468854513834))) (node (node (lf 11476885643) (lf 963870384741597238) (lf 11476885643) (lf 11476885643)) (node (lf 1369121227708629008) (lf 1144031965579231290) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 101553901283135817486237712) (lf 8191048000041778364428) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1859763) (lf 7010483408616565243930) (lf 1859763) (lf 1859763))) (node (node (lf 10201768068) (lf 1117019160351539302) (lf 10201768068) (lf 10201768068)) (node (lf 66524279119913) (lf 1035951066443415636) (lf 66524279119913) (lf 66524279119913)) (node (lf 1777753) (lf 675618016410648590) (lf 1777753) (lf 1777753)) (node (lf 8389533793) (lf 8191201133424225517600) (lf 8389533793) (lf 8389533793))) (node (node (lf 6375858209) (lf 8486511174787770613804) (lf 6375858209) (lf 6375858209)) (node (lf 12685025441) (lf 1022399588314824718) (lf 12685025441) (lf 12685025441)) (node (lf 123710025179297) (lf 8191029990041315360788) (lf 123710025179297) (lf 123710025179297)) (node (lf 3522871) (lf 855780693203468336) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1105927) (lf 3424627) (lf 1105927) (lf 1105927)) (node (lf 12550758539) (lf 1080963973643927606) (lf 12550758539) (lf 12550758539)) (node (lf 12249124497688531337228) (lf 124808529248336) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 16980484325) (lf 6789122477532624715798) (lf 16980484325) (lf 16980484325))) (node (node (lf 1171471) (lf 139650460065850) (lf 1171471) (lf 1171471)) (node (lf 3691421747) (lf 9298239979323086733370) (lf 3691421747) (lf 3691421747)) (node (lf 8855378520966094717072) (lf 6936768482219049484300) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 16980549861) (lf 8191147086930162090010) (lf 16980549861) (lf 16980549861))) (node (node (lf 5972893719) (lf 139654889250940) (lf 5972893719) (lf 5972893719)) (node (lf 94905178124558541550600218) (lf 9298167937122211463254) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 136904298930329) (lf 7010483402019495477262) (lf 136904298930329) (lf 136904298930329)) (node (lf 3293449) (lf 936836690403262496) (lf 3293449) (lf 3293449))) (node (node (lf 270353) (lf 100061195714612) (lf 270353) (lf 270353)) (node (lf 46734412161093) (lf 1022431474555158548) (lf 46734412161093) (lf 46734412161093)) (node (lf 107598678076773038304280612) (lf 6936696429023057936404) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3195205) (lf 855785091249979448) (lf 3195205) (lf 3195205)))) (node (node (node (lf 335877) (lf 3441021) (lf 335877) (lf 335877)) (node (lf 103915728511117) (lf 8855473083357955145782) (lf 103915728511117) (lf 103915728511117)) (node (lf 52232238784583) (lf 6124985642184786214924) (lf 52232238784583) (lf 52232238784583)) (node (lf 1958119) (lf 7010555464011580047382) (lf 1958119) (lf 1958119))) (node (node (lf 5436219409) (lf 1117005966212005966) (lf 5436219409) (lf 5436219409)) (node (lf 93091568025198314593337364) (lf 9150548943038434689100) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12544308436063486623764) (lf 8191210129628363997196) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 16577781975) (lf 8191210137324945391642) (lf 16577781975) (lf 16577781975))) (node (node (lf 14564139161) (lf 8264961094718503436332) (lf 14564139161) (lf 14564139161)) (node (lf 4094124077) (lf 9298240000213807661152) (lf 4094124077) (lf 4094124077)) (node (lf 16980385997) (lf 8191147080333092323342) (lf 16980385997) (lf 16980385997)) (node (lf 3473693) (lf 846766896878944292) (lf 3473693) (lf 3473693))) (node (node (lf 55528894341157) (lf 139651667558452) (lf 55528894341157) (lf 55528894341157)) (node (lf 98531217785703672605851654) (lf 1022424877887946778) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1108016365720846502) (lf 6936768486617095995412) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3178833) (lf 8191246184813662093372) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1253521) (lf 1135001672419213319) (lf 1253521) (lf 1253521)) (node (lf 16040583345) (lf 1144026468021010490) (lf 16040583345) (lf 16040583345)) (node (lf 122609439662223) (lf 6936651388628737638412) (lf 122609439662223) (lf 122609439662223)) (node (lf 132507124760752) (lf 7305766419586253045782) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 12013707411) (lf 1117010364258517078) (lf 12013707411) (lf 12013707411)) (node (lf 105015777091735) (lf 9150548944137946316878) (lf 105015777091735) (lf 105015777091735)) (node (lf 119311441748119) (lf 7010429358823966933006) (lf 119311441748119) (lf 119311441748119)) (node (lf 136905573990584) (lf 7010510433512864399392) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 4093911061) (lf 8412634126500250615852) (lf 4093911061) (lf 4093911061)) (node (lf 17114325179) (lf 1144052859924349040) (lf 17114325179) (lf 17114325179)) (node (lf 1144037465621446862) (lf 8191246159524894654478) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3522861) (lf 8191291208715307974694) (lf 3522861) (lf 3522861))) (node (node (lf 15503515811) (lf 139652338729012) (lf 15503515811) (lf 15503515811)) (node (lf 7047028807) (lf 1022420480512458788) (lf 7047028807) (lf 7047028807)) (node (lf 892971) (lf 7969840197942238478356) (lf 892971) (lf 892971)) (node (lf 3211609) (lf 7674737355146901635140) (lf 3211609) (lf 3211609)))))) (node (node (node (node (node (lf 155655) (lf 3318163) (lf 972885278631592004) (lf 155655)) (node (lf 3288670247) (lf 1135030259721961524) (lf 3288670247) (lf 3288670247)) (node (lf 7047094345) (lf 1022425978204897318) (lf 7047094345) (lf 7047094345)) (node (lf 109412288176133264657432618) (lf 7969849205141493235732) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1646761) (lf 136347495333893) (lf 1646761) (lf 1646761)) (node (lf 12819161231) (lf 8855364999165921312826) (lf 12819161231) (lf 12819161231)) (node (lf 8781587041621250719886) (lf 7969669056758351577100) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 811059) (lf 8191237156723686408214) (lf 811059) (lf 811059))) (node (node (lf 12013756563) (lf 1135030259721961477) (lf 12013756563) (lf 12013756563)) (node (lf 100617327796375) (lf 1144039663502917710) (lf 100617327796375) (lf 100617327796375)) (node (lf 122609976631447) (lf 5682272792713718054926) (lf 122609976631447) (lf 122609976631447)) (node (lf 16980549821) (lf 7305703374689027883040) (lf 16980549821) (lf 16980549821))) (node (node (lf 1279055281267048460) (lf 1144027566593130540) (lf 1279055281267048460) (lf 1279055281267048460)) (node (lf 140200551866551) (lf 1022405085738827788) (lf 140200551866551) (lf 140200551866551)) (node (lf 53332689952801) (lf 999877189581914126) (lf 53332689952801) (lf 53332689952801)) (node (lf 3309873) (lf 7010609521500759752752) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1597587) (lf 3342697) (lf 1597587) (lf 1597587)) (node (lf 1400875) (lf 1144016572147777590) (lf 1400875) (lf 1400875)) (node (lf 1695947) (lf 124807187071036) (lf 1695947) (lf 1695947)) (node (lf 7584194605) (lf 6936669408524805292054) (lf 7584194605) (lf 7584194605))) (node (node (lf 3020038157) (lf 1116992772072472630) (lf 3020038157) (lf 3020038157)) (node (lf 16174686381) (lf 9298167921729048674362) (lf 16174686381) (lf 16174686381)) (node (lf 114912858316945) (lf 6936696424625011425292) (lf 114912858316945) (lf 114912858316945)) (node (lf 8121131109) (lf 8191075029336124031002) (lf 8121131109) (lf 8121131109))) (node (node (lf 118209782161559) (lf 1135039055815114757) (lf 118209782161559) (lf 118209782161559)) (node (lf 11511308765289616048152) (lf 1080989262411497556) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 103971162662587912732344344) (lf 7010456380421731205134) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3162371) (lf 7969849211738563002400) (lf 3162371) (lf 3162371))) (node (node (lf 6375563279) (lf 8486529189186280128556) (lf 6375563279) (lf 6375563279)) (node (lf 104466222547104) (lf 1022431474152505358) (lf 104466222547104) (lf 104466222547104)) (node (lf 123709622460577) (lf 6936669407425293664276) (lf 123709622460577) (lf 123709622460577)) (node (lf 3309881) (lf 8191246178216592326704) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1171591) (lf 3408249) (lf 1171591) (lf 1171591)) (node (lf 33538124849165) (lf 1144031965310795830) (lf 33538124849165) (lf 33538124849165)) (node (lf 13758980237) (lf 5682236762817187397644) (lf 13758980237) (lf 13758980237)) (node (lf 15906480301) (lf 7674566193072293806102) (lf 15906480301) (lf 15906480301))) (node (node (lf 927820697673220230) (lf 1035940071326973957) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 12282388643) (lf 9150512914241415659596) (lf 12282388643) (lf 12282388643)) (node (lf 5839167571) (lf 6936804511016068513804) (lf 5839167571) (lf 5839167571)) (node (lf 8121147447) (lf 7969822186842263846938) (lf 8121147447) (lf 8121147447))) (node (node (lf 5972959257) (lf 918828887084269612) (lf 5972959257) (lf 5972959257)) (node (lf 103916399583387) (lf 1144046261109653590) (lf 103916399583387) (lf 103916399583387)) (node (lf 9150593986187843141784) (lf 720654012684435470) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 3162383) (lf 6789194542823244169252) (lf 3162383) (lf 3162383))) (node (node (lf 2617548835) (lf 1008908577555300404) (lf 2617548835) (lf 2617548835)) (node (lf 97926681115943860034904068) (lf 1022401787874983958) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1099008066820260004) (lf 8191075026037589147668) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3227975) (lf 999900279326097464) (lf 3227975) (lf 3227975)))) (node (node (node (lf 335897) (lf 3277185) (lf 335897) (lf 335897)) (node (lf 8707709976289488486564) (lf 1144046258962169910) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 100949364581849158054887438) (lf 7231790286609372577804) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 7584194609) (lf 7010591492808599076886) (lf 7584194609) (lf 7584194609))) (node (node (lf 10805715085) (lf 123154228576340) (lf 10805715085) (lf 10805715085)) (node (lf 34638441930791) (lf 1144037464345411660) (lf 34638441930791) (lf 34638441930791)) (node (lf 48934106587159) (lf 8191291194421656813580) (lf 48934106587159) (lf 48934106587159)) (node (lf 8121032761) (lf 8191291202118238208026) (lf 8121032761) (lf 8121032761))) (node (node (lf 483355) (lf 7527109346167288709164) (lf 483355) (lf 483355)) (node (lf 8389107765) (lf 1144040764490956900) (lf 8389107765) (lf 8389107765)) (node (lf 6510338127) (lf 7010609502809062080526) (lf 6510338127) (lf 6510338127)) (node (lf 3473695) (lf 6789194543922755797030) (lf 3473695) (lf 3473695))) (node (node (lf 1026913085091496068) (lf 139651801792564) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 127008023060679) (lf 1022407286104293408) (lf 127008023060679) (lf 127008023060679)) (node (lf 66527500755045) (lf 792714905257377812) (lf 66527500755045) (lf 66527500755045)) (node (lf 3391829) (lf 972880880585080892) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1138821) (lf 3375461) (lf 8191327255104513048646) (lf 1138821)) (node (lf 3825541157) (lf 139653278367796) (lf 3825541157) (lf 3825541157)) (node (lf 14564270279) (lf 1022424879364341808) (lf 14564270279) (lf 14564270279)) (node (lf 1941675) (lf 8191237155624174780436) (lf 1941675) (lf 1941675))) (node (node (lf 9597722763) (lf 17046077445) (lf 9597722763) (lf 9597722763)) (node (lf 1071961176731369638) (lf 1035930175722389562) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 1712209) (lf 6493947545257412608012) (lf 1712209) (lf 1712209)) (node (lf 2007267) (lf 936831192845123606) (lf 2007267) (lf 2007267))) (node (node (lf 3556974613) (lf 139653010219104) (lf 3556974613) (lf 3556974613)) (node (lf 9076653869361651925158) (lf 1144050658619359310) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804116066455) (lf 6936651389728249266190) (lf 135804116066455) (lf 135804116066455)) (node (lf 140204243271902) (lf 6936804522011184791584) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 4228128795) (lf 1116987273641623596) (lf 4228128795) (lf 4228128795)) (node (lf 12819341489) (lf 1022424876948422668) (lf 12819341489) (lf 12819341489)) (node (lf 6510288929) (lf 6124994653782087483412) (lf 6510288929) (lf 6510288929)) (node (lf 3473717) (lf 7969840213335401267248) (lf 3473717) (lf 3473717)))) (node (node (node (lf 172037) (lf 3457387) (lf 172037) (lf 172037)) (node (lf 11611234467) (lf 9150503894947532996662) (lf 11611234467) (lf 11611234467)) (node (lf 1679437) (lf 1022425980218163268) (lf 1679437) (lf 1679437)) (node (lf 8389501005) (lf 7674539171474529533974) (lf 8389501005) (lf 8389501005))) (node (node (lf 112711552835723) (lf 139650191630390) (lf 112711552835723) (lf 112711552835723)) (node (lf 11879686313) (lf 9150611983537613340730) (lf 11879686313) (lf 11879686313)) (node (lf 123709085573265) (lf 8191075021639542636556) (lf 123709085573265) (lf 123709085573265)) (node (lf 8389566549) (lf 6789149501329412243482) (lf 8389566549) (lf 8389566549))) (node (node (lf 7896026202252887867526) (lf 139654083960944) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 16711622825) (lf 139654083772500) (lf 16711622825) (lf 16711622825)) (node (lf 103972048137830297449857048) (lf 7969687072256372719630) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 3449251) (lf 8191237162221244547104) (lf 3449251) (lf 3449251))) (node (node (lf 6375858199) (lf 1144040760732860460) (lf 6375858199) (lf 6375858199)) (node (lf 13356277955) (lf 1022405086275698708) (lf 13356277955) (lf 13356277955)) (node (lf 1876195) (lf 7969687075554907602964) (lf 1876195) (lf 1876195)) (node (lf 3440955) (lf 7010609525898806263864) (lf 3440955) (lf 3440955)))) (node (node (node (lf 57349) (lf 3506553) (lf 57349) (lf 57349)) (node (lf 90673421238059478307602444) (lf 9150593966940080570422) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14027432077) (lf 7010402336126691033100) (lf 14027432077) (lf 14027432077)) (node (lf 7449927759) (lf 6789140491931134230550) (lf 7449927759) (lf 7449927759))) (node (node (lf 3288473615) (lf 139651668025420) (lf 3288473615) (lf 3288473615)) (node (lf 837769598262853778) (lf 1080976068271833164) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 14430134467) (lf 7010609501709550452748) (lf 14430134467) (lf 14430134467)) (node (lf 17114800375) (lf 7674692296060883664922) (lf 17114800375) (lf 17114800375))) (node (node (lf 12416393367) (lf 1026915279751774252) (lf 12416393367) (lf 12416393367)) (node (lf 855787295844155546) (lf 8855464099248444571744) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1826971) (lf 6936723447322287325198) (lf 1826971) (lf 1826971)) (node (lf 3162391) (lf 6936804524210208047140) (lf 3162391) (lf 3162391))) (node (node (lf 11476983971) (lf 1116994970222805044) (lf 11476983971) (lf 11476983971)) (node (lf 1026930679425286276) (lf 1022424877619511318) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 57731273252903) (lf 7010501419716539875348) (lf 57731273252903) (lf 57731273252903)) (node (lf 3440973) (lf 7969849227131725791292) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1187975) (lf 927836090298646572) (lf 1187975) (lf 1187975)) (node (lf 8707709976289488437388) (lf 7600977394952135344186) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 122609573945543) (lf 666609717644263436) (lf 122609573945543) (lf 122609573945543)) (node (lf 7583965233) (lf 7010609507207108591638) (lf 7583965233) (lf 7583965233))) (node (node (lf 14027071633) (lf 138546787287045) (lf 14027071633) (lf 14027071633)) (node (lf 34638307581975) (lf 9150666036628746534988) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232641372183) (lf 999876090070286348) (lf 52232641372183) (lf 52232641372183)) (node (lf 136905775325369) (lf 999883786651680794) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 2214813717) (lf 8486340038001930223660) (lf 2214813717) (lf 2214813717)) (node (lf 139100906021037) (lf 9150666050922397696102) (lf 139100906021037) (lf 139100906021037)) (node (lf 17114603743) (lf 846754802251038734) (lf 17114603743) (lf 17114603743)) (node (lf 3227941) (lf 6936804525309719674918) (lf 3227941) (lf 3227941))) (node (node (lf 10846928731713944436742) (lf 131948912214068) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 8486430125394151096454) (lf 1022424878290599968) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66527500754985) (lf 7674674278363839266836) (lf 66527500754985) (lf 66527500754985)) (node (lf 3539285) (lf 8191246185913173721150) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1138823) (lf 3539301) (lf 999913473465630800) (lf 1138823)) (node (lf 7046897705) (lf 1135039055815114804) (lf 7046897705) (lf 7046897705)) (node (lf 972891882211819716) (lf 1022421581366280248) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 1859787) (lf 8191291198819703324692) (lf 1859787) (lf 1859787))) (node (node (lf 10403045515) (lf 927841587722567734) (lf 10403045515) (lf 10403045515)) (node (lf 1071961176328683662) (lf 8265105217603160948794) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 62127843418185) (lf 7305604284502109274124) (lf 62127843418185) (lf 62127843418185)) (node (lf 2023635) (lf 6493974574551758274586) (lf 2023635) (lf 2023635))) (node (node (lf 83572884127876) (lf 139653278654564) (lf 83572884127876) (lf 83572884127876)) (node (lf 9076653868811560468630) (lf 1080981565829988436) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076770979996205891734) (lf 7674521152677973508110) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1148553160883421374) (lf 7010609512704666730528) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 6375612439) (lf 9150548925446248644652) (lf 6375612439) (lf 6375612439)) (node (lf 12819243169) (lf 1022435872064864268) (lf 12819243169) (lf 12819243169)) (node (lf 15101321425) (lf 7305586274501646270484) (lf 15101321425) (lf 15101321425)) (node (lf 3408183) (lf 7674701315354766327856) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1220741) (lf 3482023) (lf 1220741) (lf 1220741)) (node (lf 1532075) (lf 8855364996966898057270) (lf 1532075) (lf 1532075)) (node (lf 100344827885064449117683724) (lf 1022439174357893188) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16980517101) (lf 6051252714582900473878) (lf 16980517101) (lf 16980517101))) (node (node (lf 7527046280383705464964) (lf 1026922978548154426) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16174686377) (lf 9298194943326812946490) (lf 16174686377) (lf 16174686377)) (node (lf 132506252353681) (lf 8191093036038052151308) (lf 132506252353681) (lf 132506252353681)) (node (lf 7852433461) (lf 7010555466210603302938) (lf 7852433461) (lf 7852433461))) (node (node (lf 1677910037) (lf 139654620708871) (lf 1677910037) (lf 1677910037)) (node (lf 34638710399003) (lf 8486511197877514797142) (lf 34638710399003) (lf 34638710399003)) (node (lf 136903762043081) (lf 6493974567954688507918) (lf 136903762043081) (lf 136903762043081)) (node (lf 3211529) (lf 891800694129475616) (lf 3211529) (lf 3211529))) (node (node (lf 10551960982613441822734) (lf 1144050656337657900) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 8338874188302428700867) (lf 1022420479438716948) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1876069) (lf 6125039689778361270292) (lf 1876069) (lf 1876069)) (node (lf 3350935) (lf 846777891995222072) (lf 3350935) (lf 3350935)))) (node (node (node (lf 598023) (lf 3375485) (lf 598023) (lf 598023)) (node (lf 103915460059277) (lf 9150611981338590085174) (lf 103915460059277) (lf 103915460059277)) (node (lf 15906480269) (lf 5534689831825006821388) (lf 15906480269) (lf 15906480269)) (node (lf 1974511) (lf 6936723451720333836310) (lf 1974511) (lf 1974511))) (node (node (lf 5435957261) (lf 1035941170838618117) (lf 5435957261) (lf 5435957261)) (node (lf 31339638464533) (lf 8265105227498765598796) (lf 31339638464533) (lf 31339638464533)) (node (lf 48933972254741) (lf 846753702739410956) (lf 48933972254741) (lf 48933972254741)) (node (lf 17114783975) (lf 7231979445490303877146) (lf 17114783975) (lf 17114783975))) (node (node (lf 14563877013) (lf 1135001672419278892) (lf 14563877013) (lf 14563877013)) (node (lf 33539064504365) (lf 9298194964217533874272) (lf 33539064504365) (lf 33539064504365)) (node (lf 1843405) (lf 7231916388498450808846) (lf 1843405) (lf 1843405)) (node (lf 3326231) (lf 7674692301558441803812) (lf 3326231) (lf 3326231))) (node (node (lf 55528894275619) (lf 963882476215304244) (lf 55528894275619) (lf 55528894275619)) (node (lf 56630151028807) (lf 1022405086678351898) (lf 56630151028807) (lf 56630151028807)) (node (lf 131407143297191) (lf 7010510426915794632724) (lf 131407143297191) (lf 131407143297191)) (node (lf 3408207) (lf 8191237177614407335996) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1253509) (lf 1080958476085460999) (lf 1253509) (lf 1253509)) (node (lf 12819243175) (lf 8486421110491804434490) (lf 12819243175) (lf 12819243175)) (node (lf 131405666967695) (lf 6124994649384040972300) (lf 131405666967695) (lf 131405666967695)) (node (lf 132507124990128) (lf 7969840199041750106134) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 1812127763) (lf 1035945568885194757) (lf 1812127763) (lf 1812127763)) (node (lf 93696104730988573316399126) (lf 963883575726997582) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 103367511432038939215052822) (lf 6493920524759159963662) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1121531563521802424) (lf 7010501426313609642016) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 4093861909) (lf 1144016571476688940) (lf 4093861909) (lf 4093861909)) (node (lf 4228341815) (lf 1144052859253260390) (lf 4228341815) (lf 4228341815)) (node (lf 17114587351) (lf 7305793436785970806798) (lf 17114587351) (lf 17114587351)) (node (lf 3326247) (lf 8191237165519779430438) (lf 3326247) (lf 3326247))) (node (node (lf 15503532199) (lf 1026938369496236084) (lf 15503532199) (lf 15503532199)) (node (lf 1646665) (lf 1022408385884373028) (lf 1646665) (lf 1646665)) (node (lf 108807751488355205353373736) (lf 7010609506107596963860) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3473751) (lf 936853183077679166) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 1204363) (lf 3457383) (lf 1204363) (lf 1204363)) (node (lf 11879653541) (lf 139654889177140) (lf 11879653541) (lf 11879653541)) (node (lf 13758980291) (lf 1022421581634715708) (lf 13758980291) (lf 13758980291)) (node (lf 1941613) (lf 5903651740395191353366) (lf 1941613) (lf 1941613))) (node (node (lf 13624369291) (lf 1026920779524898870) (lf 13624369291) (lf 13624369291)) (node (lf 11216124826914660876304) (lf 8412724206189379584058) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 101553901350691461298454544) (lf 693631315408535564) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1728691) (lf 7231844337501482516506) (lf 1728691) (lf 1728691))) (node (node (lf 1237015) (lf 1135033558256893957) (lf 1237015) (lf 1237015)) (node (lf 66524279119897) (lf 1080987063388209236) (lf 66524279119897) (lf 66524279119897)) (node (lf 53332287348821) (lf 5903651735997144842254) (lf 53332287348821) (lf 53332287348821)) (node (lf 8121098337) (lf 846764697855688736) (lf 8121098337) (lf 8121098337))) (node (node (lf 1812127759) (lf 8855446056262632734764) (lf 1812127759) (lf 1812127759)) (node (lf 12416589985) (lf 1022401787338113038) (lf 12416589985) (lf 12416589985)) (node (lf 123710025113761) (lf 5903651739295679725588) (lf 123710025113761) (lf 123710025113761)) (node (lf 3178809) (lf 7305793455477668479024) (lf 3178809) (lf 3178809)))) (node (node (node (lf 122887) (lf 3473779) (lf 122887) (lf 122887)) (node (lf 1417261) (lf 139650191228982) (lf 1417261) (lf 1417261)) (node (lf 14027432139) (lf 124809066119256) (lf 14027432139) (lf 14027432139)) (node (lf 15906676941) (lf 6936696430122569564182) (lf 15906676941) (lf 15906676941))) (node (node (lf 5301739535) (lf 139650460082234) (lf 5301739535) (lf 5301739535)) (node (lf 3959857203) (lf 1144046259230605370) (lf 3959857203) (lf 3959857203)) (node (lf 8855446076609906966672) (lf 7010555458514021908492) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 138555110105316) (lf 792718203792261146) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 2214797333) (lf 139654889177095) (lf 2214797333) (lf 2214797333)) (node (lf 94905178115550791936065562) (lf 1144037465016500310) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1117015867454570696) (lf 7231844330904412749838) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3326217) (lf 8191327234213792120864) (lf 3326217) (lf 3326217))) (node (node (lf 794657) (lf 1008906378532012084) (lf 794657) (lf 794657)) (node (lf 55531042086981) (lf 972858890016981012) (lf 55531042086981) (lf 55531042086981)) (node (lf 107598678076771388835266596) (lf 7010483405318030360596) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3227973) (lf 7674737348549831868472) (lf 3227973) (lf 3227973)))) (node (node (node (lf 598021) (lf 3473789) (lf 598021) (lf 598021)) (node (lf 130304007577741) (lf 9150620988537844842550) (lf 130304007577741) (lf 130304007577741)) (node (lf 44535523106831) (lf 6493920523659648335884) (lf 44535523106831) (lf 44535523106831)) (node (lf 17114718415) (lf 7674638250666331865110) (lf 17114718415) (lf 17114718415))) (node (node (lf 9731956877) (lf 139651802243150) (lf 9731956877) (lf 9731956877)) (node (lf 93091568007182266614972436) (lf 9298122895628379537484) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 102762974708232082422267924) (lf 855760901994168332) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16577781943) (lf 855768598575562778) (lf 16577781943) (lf 16577781943))) (node (node (lf 7969822190145161576596) (lf 8412535047308448284716) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 68723570860077) (lf 1144046261780742240) (lf 68723570860077) (lf 68723570860077)) (node (lf 16913268940) (lf 792711606722494478) (lf 16913268940) (lf 16913268940)) (node (lf 3490077) (lf 7969849213937586257956) (lf 3490077) (lf 3490077))) (node (node (lf 88253503491431971867082756) (lf 1008919572671742004) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 98531217821732469624815622) (lf 1022425977399590938) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1071983720075411622) (lf 7010555462912068419604) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3244369) (lf 7969930291925018607676) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1384593) (lf 139649520541740) (lf 1384593) (lf 1384593)) (node (lf 16040468623) (lf 7896134307331279798330) (lf 16040468623) (lf 16040468623)) (node (lf 131405532684431) (lf 7010438364923710062604) (lf 131405532684431) (lf 131405532684431)) (node (lf 132506990543024) (lf 7674701301061115166742) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 14161191059) (lf 1135024762163740677) (lf 14161191059) (lf 14161191059)) (node (lf 101717107859607) (lf 1144031966921408590) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610110881991) (lf 7674512145478718750734) (lf 122610110881991) (lf 122610110881991)) (node (lf 1024123) (lf 8191102054232423186464) (lf 1024123) (lf 1024123))) (node (node (lf 4093911053) (lf 8855355984270085161004) (lf 4093911053) (lf 4093911053)) (node (lf 1564855) (lf 1144052860461219960) (lf 1564855) (lf 1564855)) (node (lf 1843297) (lf 891790798524825614) (lf 1843297) (lf 1843297)) (node (lf 3178801) (lf 8191327237512327004198) (lf 3178801) (lf 3178801))) (node (node (lf 15503646887) (lf 1026943867054456884) (lf 15503646887) (lf 15503646887)) (node (lf 5436416069) (lf 1022424878559035428) (lf 5436416069) (lf 5436416069)) (node (lf 909387) (lf 8191201126827155750932) (lf 909387) (lf 909387)) (node (lf 3227993) (lf 7969930296323065118788) (lf 3227993) (lf 3227993)))))))
set_option maxRecDepth 524288 in
private def p31101 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd4a890c32d06f20c3a88fc6530e21447632885dca2371b4c29986f2a233195c85f5117865a1b5437a51158b5e1aec2e25113906e204a39cc8450e7201b23efc49f0fbe01b2888c811109621723a7c8530e9d443e29e80889077216c41d868aa21b13b4469474b90aa1d2a21bc41b086d442e1ad896ca21325641ad89768f470a8419287a30f05441e25b8088a20b422c147479990961e62881c6b5107b212c41e868a8e8f214c3a350a38d9213c485185d08e8321543a0510181de022287fc1b9075543f63f284dca1f714bc39dc06d0e7620023efc7df0e7143e625087ff8ffe1f7e42287de8edf21143b74917922a245c04450f781ca0222860c15d011142de15683a8856f0ae415b8088942b08a41af833c94230a9c506c6570525279626683b507d9276e18b830f0202053c09649cf8cc243024aac6d70cb21c4217bc6cd05ed1fd685b87108f57212c3fa45198f56273c50e85190c1e18241be871110571a642a783528fb719342498607105611923d5c7ab143618dc50a863d141a287430487db0e1e1b5c50885e5218a27e4322895513e21c242ac8a050a7e0d7428f8fe69063057411180f101111f6e50e87ab143619144aa82290c7a28342d5864313b618dc50a87010c3e43e42b785770af228144fc89e50922106c3038831101a1f6c80d90f68f6b1ee43da50f98c9643de50890f38dae419a3d5c7ab12aa18ec50a90f30e3a28742b78a04a1e743cc50e50f5854a0a3a414c2a50525207e41b881e8f571c041af87ab10ca215c50e8829142a1c74502856f21e71824878c3830e2920a630f8635141a1ab438247ab86be1eac50e82290c1243c44e086db105143c638082c306ee0ce21f5c3eb0bb543be25f8856a14b16b485250ed81c6031a17bc12105ed43ae1ec85d0a1d30dec873c34b0d261c2a872c6370e15412631980ab2091438e162837906a5437e39d806c8f4721143d1482b9056216c3eb50cf90061e9e40387a6a197194c86350b78d320d2a445c6570cf520be41786069113194c387451986f61462398c657051d1466444888b219e42dc2ac8a1b21960dac4aa8631068e0d141aa86ff02d605a485981610a32155c2a8855313e2276c05c86af01561c1466e88610e621d7c0c281950332322462990df00fa038c07290871986339c350866f0d7e2854870c6350cae187286fc88b018e198c38a8a1ca16f42dc11e842d0aaa436e34f90d8a16f22244458859216e43661bd8352a16f186c11d84d290b31a7c16582cd216e1552396c72d10b142f611b90bca1a708dc30e50cfa1a60db4867504782d610b482390dea19f434c86c90cf21b5437e11e816b06a1437604080850389436e38586932055436630490c71439435e1f5901ea1ab18dc32a8674a1a7286c50290cf0e3a285450e90d18ca61c52867c37d143941f632a907ca19b048474150cb846e0d2c34c8a1d0cc21c5a864c1010265150e28f84f28a7f14fc04285428a33146450e8561218f0df438a45198a3227e450e865f0ad2279228cca1d0ac21b641be87128a27146434b8512884b10a4212802a8bab16b42ea50c58db21c3a861ccdd03023f42860c3890e2120a61c587108e671ccc4148606a17f0ab433b50bd86f60d3a85dc2b50ced42e604f8169216f10ac01550b58bca174a859c5b30b6a00aa858c85f0fa320dc3e850af8c4e124c856c41b015610e2855c5af0d7a18f42e350a98b5e190483e481d90962072813d0270c0d429e1b89062a14b0f642ea50a3903e20dc3fb50a186f20d2a84fc1510255427630886090d7a171a84dc66f0cd23eb284ccf031cba062c75b509781c2038c1d450958cba0802849c65d20d5424636a832d0df1423e192806d0f4a1cee419873aa11b0ebc1f7508b807208640e481e6816700d412e80b2a11303fc07e86a0a10f04ac370812c812b025411c861c823b00dc08e501f8dbe407a842c6990d3e14422ebc5b10bae1872841c1c903c542060e481e4876701341d9841d07d941fe79183fd1e553cb67968f3707f23cc2796c3fd08063cb283ec2310c39045e07d8155022d41ee116864720f3108430e5077881a11bc2604f3d8cd619bc79e507581f6045a839d06f016a191c1335071868605b2837c03501651db642a876c8027012c009506b843241aa836c395073e0e6c7c3506b80960724100506980960874009c201002602223e1c8530f851eb636790668ec70d040db87ad10b61d8a833c66107061c42832c1dd06c61cba831c63d0d7a1c2a830c32f0662022282fd05f0e0a215c39987ab10720ce4301868aa0bf17e42fe905d8d160ce482dc83d10961eba82cc0f902351cbe1df86b3015616ac2df88110e5e415e3bc87cf205a181421d505580fa1502829c7d30c0e1cc44185051898e147c278504f8cc61232826c4cd20521554825c42b07dd12fe43287aa897312e404084bea093124420d8438a08f1a7c2aa44d389a61552822c3e90055410e7e48ccf08623f32820c23106d60d3a816c633205940fe08984dca07b16bc2e2503b8dc21a8281cc36303ba40de0898dcca06b104c3795033899a15d4818c4270aa940be42d87aca05b02ac126502b846e0d2a814c427099a1552813c85b10554096161833ea0470ebc20586bb079d4086055818489a7134c26a802aa03f16c432e81ff0bc5407636d8716a037158c20d83d908c9) (ReplayFast.packedGroup 6 0x13041988a63231229141f983d90a4646348055193a32646562bc8a66a327293452e8a37231229141f983d922d6298c2a3871b0a4629942ad8a37149a12e45168491201546460ee886aa31b16442c58f32a3031cdc3c382a0a2f3179c812c62b204940368bc900d14ce197c8784fc78dd21b947e35019a0323f128a4c0fb023540368bc900d2292460451b807d0ad2291453384cd0a6a1b6428a814d0b52155c25e5181a29240348bc918d14c628dc52e9181148a0fcc1ec8fc30dce40428bcd1792019463e3188704a31b14f437d500da2e2299c2bc900c9d8f3b1c3738eeca01b29348b58a632292462438d8a65148a01f452e8a3707e613041ec855b145a12447df86e72019462e35e903ca313458c53351878a721bea8c2c09721d9460e04b80c6a29345248b85181a2e6299a8bfc10102d945f6251841d090545ee367870ea29345248bcc56f14cd45de15582a9011145d628e86faa29345248b851738cc243128b8ca6722df0e0c8b6c6610e2945ae3d68a66a2d319843875021837e40828a4d14914cd459e2a086faa2cb16ec8aec4d90fda20528a4c57914ce297451b864f149a45248b18a4507e60f643d68a630a8e148c7e086e722ba2192422c4911089458e36c9066a29315842b2856714ce291489d8a36a2870db4831513d8c861c2a89dc65f218940663739018a243197c2b9870ea1d7084c84750a3843e07aa841c6b90de941ce15982af011141c6080812a85471cdc3c382a2a0bf0384044504d8a261444268812aa04b0efc2dd501b81da0712649c6cf142b197c38744858c2612124edc3af07e11c9e393872a90d71ad489d47db88361f6a3b1c7010ec521a637f905e90cb16b4851485ba286276a42ac0392105214e01a90728b8b16bc2e2484b8d9243aa424c04d20991cbe319872e908b193c80d48438d2e44f2420c17d192520fe1629120906f1b4c8a448338e02285240cc09120e10cf6380833c8b7716ac2dd45d18b5a17420efc03103bd0f0e01983c2878300cc1e043c580660f12056c02d0159048e0208122822b00bc08a40c1807e03020f8c04303e107be02181ee878f00cc1e341e1806207820f9c04303e52036380902487bb01141ee43df808a0f7a1edc04507b50f8602283e08ba716b42e947e790b61f9a39ec8650e791fc643288188fc321943f8479590ca1e523c2c8330f091f2641987e08f8f20cc3e447bf908a1efa3dcc8450f8d1e763dc879c8f271ee43c9477d8f721df23b5c7b90ed51d863dc87608ff320343fc47ed901a1fb23e9c80d0fa51da640687688ebf20343af482f906e20ba41ac8371069204642588488f1b212c3c647e990961fa23e0c84b10211ede3db87c0904f1edc41348058f6e20123f1c7b70fc520963db886a8f971edc3e54807900e20923c3c8070f0d1dd640387749073201c434472990aa1ca23dec8550f791c9e42987268ee3214c3b8468b90861a2a416c8410d151cfe41f868a8e7b20e43454607905a181a036c73f00d91cde39e806c8e6b1cdc036472b8e6a01b2006c72b00191ca6394800ca2c30efc31586b30876028c13681d30b7d42d632585ad21690ce6380833886831c041a0433b8e020cea19fc701067d16f62d585bc8b7f16ac2df50658c664192825c04d2095453e023914ea29b16cc8a6509f8092427a876c04721d944762d8911ca28318e48a049e5809a2792508c22d1421431e33090c6a10f0124843509580964252059c0e901654236026908ca193012486450818432420208bc037022d41d601b90748403012c10043f1809a0fc21fac04d07e90fbe02683ee87db01341f643f3809a0fca0f2c03903c902e601a80b8816b00d405a41d18b6a07421dbc5b3076d046e01b811a8bc716c42f15059806e4162096c049025904be024812e826701240994131809204c2063c047018d02de01a80b6817700d405d4119806e0462095c0490255171e2d785c68b9316bc2e445e18b6217822efc5b10bbd17762d885dc8bb716c42ed41e38072078a0f5c03903d5079e01c81e683d300e40f443cd80760f321e5c03b07950f4601d83d0879f00ec1e743d380760f4a2e5c5af0b95454e0239152a2bf18d488a512d8c7644b2811c03b204545762638a3c8e4f1c9c006515b813618721dac3f10b660ed4350515998e6362c0ba8e1e899f133c268802a9fbf3f7c78c858b1e353f7e2c8858f1fbd455e30c8617014242ca8aacf691f060bac72d515381ca11b48a751518d1e1a54379514f8136031a37ec6bb0de5092631681dd04910fae2d883ea88d3106c24884688b8b1aec81a85c48df71bec34686fca29b103c20983b6a21f14ec887514b82a2053c37b51498a72145a8a3cef91b8e0b5c78a51459aea3fd422f8feea287012402583169c8734fc721819f1d3d450632a84a50cf544fe0a0908ea27b1a4427e86f6a2771e2c16d83190de944e635691378c521c1637f8704a26b1e3c3bdc8370ef53a560ba8bd69b6f3a5c6dc81751945328674a8ca102ea36da757ceaf1baa05bc77d4e0b9c163f4a3ecc8370fb1382e2dc8fc899bf382c66f817b1e5544ce6498ca702ea3a6a649c16f02f6324a898c5a7038944be16d8813902620dc3c7512d806a00e4153822d04d11de6124881110961de2895c6150cf544a669c82d719e9416e82d868aa24f07745fe5125840a3022891c27504f6)) (q (ReplayFast.packedGroup 6 0x133428852b38daa4862958c64104d54abe1b690a0a55b109c24152ab8e821e02954c65321894a9e29986f6a40b1b5490252a58ae6324a951c43b0fa6205281ad03507a54a861148338a53f17c42dd529d8bca16ea898c0ef2261128e25183ca824b009400f8125099d4a6e844928ca47b0b5c0ef43b387e20fb41d9923ca533041408186a0a52f023c06f906f016a496c93fc41d0cc649fa94ac65d051d4a4e012814d03f604aa935c15124d54a46304861308b14a3e22b84470c394a360a9811883e3173c0f8528b829e087417f83328eef173c0f883e10f961dda944c02d01ae1caa245c4d7075a0f02242c48509154a1e02280411d154a1632c8716a50703c42615281889e130a4c4d2810a4a148c4c45281931e147c4cb527f8c8e47f293ec15b0a8d49ee043807f098149e62f283c2a4ef0ff439c44518dbe19740ff85dc8883183430d8266862b1104228861c861b0c5434c830ca4eb050c07a84ed024549ce03080630dd60c8a938c81f0e7d49be1648332a0ff0fdc795907f080e100c7928f21075e499a251c54109460fb2936c1070d41497e92f8e40a4d7140c096526989ca1502181c30305f21a82183c3070d41499e22483caa4cb024405a5263a112046a930c3af0795497e0d68d3ca4bb022c060525b811e037c06352598d3a1a541895257812603ac05a5255843e079a929c6d5061d49462668514a49f101461e524d85fa04c22fbc8070bed133e2678514a33b1ac48ce49db8816276a925c1c703bd48be12d81e4a3e32f1416c8c0085c740f41e489da82c7153c1718162a0770b1481d43bb82ae0472171c36d21790b060ad8541049f02040e241d9965e2bc450c8b6920ca26d20b1c54f23e248bc2ab856d0ad6058a0eac18f030d0596055818882c72df4494892d165e2bc45868b470d5e131c317841b217a0d541b58705143226d442f885d10c2044c8ce80ab0fa21dec3f4878d0ebe061c1dd83bd087213740c4816502c6036c0a381d50e521cd40ec824f04260b8a0eac2c103aa0b82924c5e116e5491e1668350a45f153c8f88b7d16be48bc5a390bd06d628644da86b123ca21743f48b2f207f147c81f5245898e137282fd05f0525490e07380baa47f0534098522fa3e22d7c5be854f0aea42f41aa836b143226d435891e510be21743e887e90f1a48bc5978113247e28dc920c23721c548fe15e82dd05c20c6418d81d303ba2dec5b486d30c7e1aec2e586f707721474271523d8cb6187291dc5cb03a640b291cc0df017548de0cf8d3ca46b1e3416e523382260b728f8c54f2455150e28f84c70a861adc08991f0a4631b24852522f95e22c3482489b4a45b0db491451ed8d5e47b2915c389046e273c34c8352a4530b141bc834ca44f0da48c75225898e13ca8c7c6af231d488e31591f8a37b08dc1a94b2d871246f258bcb2d162e14945a14b2d8a46147c596436f8c8a0dbc385522183fe0c5a90fc10102592a1e15e82f294f32a1c2488a78870f1b6c1c38710a43b02ac0c3521b8c8a1c2a90cc2c50d41485e0e983b90b954856322921386e21c2a850c2c52141484634991a4a41f044c50c43eb8cb61b741f5520d86da40ae16283792055482e0ee86b50b79482619686faa35f0dac8d751bf8d76172a3fac37d06da46fc3fa870aa40f1b6c8335205865a1ae437b52038d8620f22fec5fd067d4806116826aa3ff08b414951fd845a18728fdc1dd05b525fe317897ea3f30efc2df51f7868a1a828fac4250c3947ce36e86a0a3cb1ac431891e4a3e313743f387f28bc31aec2f051ef86f60a941d34a5d8d6229728f6c62f0e0913ce090852109e5473e16191cea3d7148426c51e98d9a1b1c5a151e7829604aa4bfc63112fd47961b28704a3c716b4365883ca3c30d9c50c51df8e362dea8eec377157d476e5bd871b16bd476611e834ea3af062c0c78e80a3ab1a943578b2ca3a71cf442b51d185860bda8e3d1c7154543fe14c831921fd150e2638542a39f0af44e651cd8c3609aa8e5c2c3067547260a88130a38f1c6c55d51c5a38a285c1ac8abca38b0d9c1b089cca3871e4c34551c180fe020c0e247f58c12183c3fa51bf8d1a1a4c3888615069546f633082370fe946ee8dd836706c626ca8ddca1706d2254a8dcc07d098546de0b3833a9d233a440c98d84a36b098430e51b3829a04aa19ec229067946c6331861ca35f08c41a551ad812641ba8d0c6d1234146ae43091a98ebe06128d3c6d70cb21c3a8d2c37b2055468e88985ba89e30f542784a37946e299a8d0c65d0bb5467e0e681e2a33b044c1b384e123371c143f688608bc31b4437986f50a3a0cbc27883d50bb6178430490950392171a8ccc3af07d9462e315851f0d66131c1df84d908661f443f551718ff220b2814c53b0de528de8798a3687c70214266902907c614c4288851322d70404843504d884e402e331848294bb0d9c3824a45810a1b4c29b83e3209928de51b91708f6f0f043db806c946f28dc53343c98c7e0f2481e4a378ade458c8b585790ac2402c043808514ba28dc1998a4507b2193c5268a630e3629942918a3d0a7e131c43286e70bce3f0452a840b0c7a462a8cbc101232b053c095503f898e40fa805d00b22e1464e3ba81eea017299c2b7900aa31b0a4c14a8235040146263c38736a01b055408c500ba32a40348c9815d02b201f45268a5d146e) (ReplayFast.packedGroup 6 0x80c7c9820b1ed2080484a85da80c7080c01280631f2608447a4806b0d76079a035c203004a3e4c1088f4900d6078c0f392e70c8208b4205937d04d602c49b5406b8662018e03585ed1bba019c10183011e020564836926f270e018c72d8203004a303410085d9272d17b6033820302aa0cca180c0630b86396a035c30100ce018c10186910d260ccc042807d02aa05640858f010bda018c72d806b004e4d349c08d528bdb1a4434680630a2a4e049a58d528b8705ec9ba8cbc8603018c72d8203003200440ae840f263e02242a281c309fe3c04035c1971f21019e0338f4904223e4a033c06706024e1a033c2c905ca018c72d8067040603cc0128c0d1f26082c7b482fb1f0e4e4c35081e70d7617049a285b70b863e249d284e502461d4c3e393a900d606bc7c8406b89ca3e4c03584ff1f160eb41ef85ef0bda0e9c2ce90672232476c5bc53a9a7523e3a9d3c6e50a554e9660682c927261a84012820303ce170c7c485b70d763e4c1058f6905f63e1c17280631cb601ac03380f3003e4e947c793a71f164eac09184eb032a06ac7c88f011aa603849d6c47d018d4eae012820303ce170c7c485b7268a4ea63ab88050ea21ef40318e5b00d6019c97b8ddd0216135c1e3842f0abe153c2bf8f9109d6149a9d3c3ad09da048c3a887bd078a135c97b8ddca74b14fc2d183a6a7273e4c1058f6905f63e1c03193931cb54b9e0f192e703cd4e8e33484a0a74305d465e80e7273f115405a53978d424e4e08481a11d69018e03193991f060bfc9c3cf6904163e4a031c0f91bba040475a820327323e0c0a7833300c63e249ca906d272603849c35393840600949b5840b1f26082c7b491a104014e3e00c801108224402031cc0d04064e647c1814f271e3e3c19986e301f23774035806709ae018c9cb852a80c74e7c7c593991f06053c10193931e0203e46ee8c0d271e3e3c0808eb500d6018c00f801910021f240ba8cbd01ce4d6c05a840d085e3e4c7c686690b1612829cfd3991f06053c10193931e0203e46ee8c0d271e3e3c26b83330dc6040475a806b00ce007c1d693970a561ff43de8175078232f49cec42f2737039c05a5399842e3e4a9cbc4e502614e560b78f00a72703e46ee9391820205bc75a538f86661bbc9c6c6f125314e2e073906ea713031c6a95387834a354a9c2c42f086202d465e538384023da29c0c193031a396c0808eb4a6ff135c1e58f88a6fb0ebc20583caa6f718d433b5379a53204b29bbc40f07d94dd6606819326e74a5c6a95371811e037c05a444b889602d29b7c0f902594db60488852a4ef011493b536b80220064044536980fa02042a453679076206c2ea53658da61b441f847b7808a0eb43db53638cb61772867c41502a214042a0452f8a5e433c1934855843221529b0c3ad0b9e0f729afc151243d4d7606f906ea6b700d4073808888db11b423b861ca2770fe41d683db07821ef43e2457b8cbe1c5a23cc57b227509fe23c847f0c3909d613a827f0c39122e1fb80810f76122c21780b4a6b301f404284c10c7212ea9abc59903894d56040807f079e00a40f353538a0e041409653518202427a9a7c15702314d3623e83eca0ab020482a534b88fa460a9a4c7c721be000c1ed53478066100486f52678822499a420c84118b205cc63153458d7a079a909c6450d1e484a9a1c09721654d065f1858d17c14cfe613817317c94cf6024804b24b14cc613c9252976b2edc5fd8c1505b22ed25d3c0cd174d4cb69968c3907fe30f2892d331224a3002925c2d924954cee17f8200a67341645e25337807200d413653358b5e16d492a4bb7a66a2edc1698bb0a66b0b5416b8bfca667113c05a53318422082c5fb532f806600c45ff532d880e100c618532ba65605f40b98baca6572edc0b78bdaa653034c06d8b92a64f11541e85323805e00cc5dc4b8da6462e340bd8bb6a64705f49915325a622099a991c17f17014bfe20792fea6432f042c68bbca63f05742078548a63b2fbc0b78bdca637054c08e531986764c5e0c193158ebe1eca989c0cb21bd4c462d785b525e14c3e2f385eb169d4c3625f878aa617007c05a530981b20a8a5e8c04500822f42983c6950d3616c42d985170a2a11bc1f75301a6021b943738c1aa60330743748c3ea5fb4bf498051658c560efc8b2530588ea496a981c5af0b660f3a980cbf10b162fca97fc5b10b6613fc1f852fd8b1e164461d52fb889210441e642b1856219da977c03725dd4be66008bc505ae307297bc15502394a060759280a313462414e52f5987a19bc60952f381d612ea978c22103cd4bbe07d809121654bb607884c08e771cec29352eb864a433c29552e98c12183c14952e78c8240f2972c1510a0604ba971c1510a06103c2a252e1875e0f3a287c42709111426284850f0d414b7e37d9087843a0802183d087060e04aa96ec0e920dd4b6e165823b06954b667558cb302ea373296bc64704d947660b591d8a5ab055c83a529f8d4e4a7a969c0ef01e20e9a968ccd51eb6090c7c852cf9a8a392c0d58f2890b31a7c42c52cd8c3608ec11e84d2a59716a433e839f0df54b2611081eaa58f1ae41b752c58daa0c4233fc2b70cfb19fc304867ca587418437d484b8b5a212a960c6b921c94afe0a6812ca57b19a423252bb8db21c4a95cc1211c954ade0a7813090b315542168858a56b))) (q (q (ReplayFast.packedGroup 6 0xbc27f8f8d01b60c0439587c3032e06549c08f911f0e354c14380c726963da422d8f8b0bef01841f045ed838e07ba2ecc315016901862e78f928007018407d80f91d6a396c001818b1e01111620780888603101c7c9400380c2054c001936b01f63ad407c8e5b01c20c02137c6ef0de24222001c0031f1e0204030815301f2396c07d8eb5038a16740d18f908007020403080f91cb603ec75a801f00063e2c05fc1a3033e17b2001c06101f2396c09e83f7010211147c680fb1d6a03cc00f802509da3e4c05f80030bb21f0c3a78123033e0b946a9826f018e116c1f045d981f2396c09e83f70bb102fe03084451f1a17dc7c48f9301f2396c276813d07ee02040208063003e02fc94493328bef03e472d84ed07ee020400f83ad0bee1f0c93783da8bef00cc07c8e5b027a17660208063181a4eaa222c06102a60f1e077824f8b4a071205fc06101f2396c07980250f861d3c1ef812305ca09ba030c01f1bba02fc0808eb50bb2093c7c7806109ae4e847c440618bb2111405f81011d6a3e4c1278f8f081201846ee802f00c6007c0128c0d25ce05d40408cbd27364a5c9cf842f1aa63e2401f83c68bb302fc080848b9d6a4e546ee4445817e093c7c78ddd004e122c26b8f89088a3c0406d80d31f1a32f42089372888b032400f814d271e4e7c222448b817e37749738c0d09161cec7c6448b810a17647c580bf02023ad47c9824f1f1e10240308ddd00c6007c01284111f120eb40ba8cbd09161f0c2fb83df0b9e09bc7b482e505fe3e0c37592ea8bef37741278f8f017e040475a85d91f1605d465e80c909d23e449828d53019a3c042f7c59f038911162228cbc8bb302fc0808eb51bba30340ba92e7197a4a5c206939c8a57103423983ec882f142c9d6840d1f1a035c0688cbd1aa611f492d43c59f0e0ba47c1426f8b9a173c9c140bf9cb601047c9824f1f1e01846ee802f00c617bc7c584ed04de3c0405f8f89082e032407380e101de49dc65e8d531f1a1d249d240bf849e3e3c2768f93081201846ee84d7075a02fc7a485b9078a1ef43fe93a6882f3e4c1278f8f081201846ee8063004e105c7c6938f082205647c186eb0b4a11249bf84c3079a14ac33285b70bee200a20bcf93049e3e3c0308ddd003e105c2ec9333a73e32f22eccf93049e3e3c0ac8f830dd60214020840900c23774017806301e600940138c0d01ae4a2486f874f1002048c29582e527320ba49bf90951f0e110c22982810c39105e0208409005e018c00f939f197a035c86f8801038a15fc372852c84df3e4c7c78409003e05ec2ec826f197a105c040939e8bdf396c00f85ef010210342058f8d1f124e14939824f1f1e377426b80411f261024030802f00c600941e3c7350f7a0f1c2db85b903ce3d22939cc0d0e77035c9d445ef9cb601047c9824f1f1e10240308ddd005e018c00f80190022009499984e504de3c042f78f91099e1b743708201275e1d543a987570f4e437c40280c9011205649cc8f8324e61bac089852a84df00bc031801f004e05bc0bd85d91d6a32f47c6826f26e6163439d45ef9cb63774606854f1d6a05d40cf85eea667396c0139333275e3e449a68d53033e153c75a53af849e3e3c03080f3003200442758197035a06bc0918f011aa63e1c070828727320222999c02707da01047c9824f1f1e10240308ddd005e018c00f801900221d4c3ab90df100a032404493ad1f2213ac9d78f8d08e6354c065933319794ebe20480db0b023c0429681590dd63e0a9d6c3ed08de4d349cecf8d01a2354a3ddc665097117660bd8cbd0b8703ac99944ff803e065c9c08f911aa6117623a80e5018d093e6ee824f1e021eec2e18ddc849f01847c98063003200440ad85d91f1a101c9ce8e5b008213fc7c5845d1f221674127935b011232f406480e12512354c3a393a588be4972127c15b049d117627f8f8b273a396c0208f930bb23e34203815b00c237740178063181a13bc22e93a508263e241d683db0f864eae3959289275303442f753a58032004404480e1035a354a27fd39d1cb6056c00c8011081e02240708d5309fe06b47c844ff881e056c27f859d0a814e766ee939182023ad43ee936182b6039c99dc5a3038901866ee81371cb6040475a80610fbb05d465e45d9882a176224ecc0d081e140c1ee938d0a890f76377939080c3377409b8e5b02823e0c0a18f8f027e3c040308069026a3e4c00f8019004a039c9ad840f082610547c58f891f1a49bc9ce83dd0f861f74334849c87bb0eb49b083dd1ed2173499d5399829a05648aa539785ae0c9a9c9c473018d4e462828544a70f168c0ad8548a6eb03ac227925710a54dce26b937f08aa3e22137c0c901b649942278f8c84cb0994307826ea5cf00640808eb502de05d47808cbd029a4d6a937c45b08be4e223e3c02f00c6007c60681011d6a05d465e9297016a354c21780d10f6d1eee9c88e5a8bdf4dcc65e45ed9aa64eb47c845d982b603bc9b5444581ae3e3205fc4ed026e01040178063003e00941d684d703ce16dc1e287bb0f7a1f0c39a83db0192116c05f938880c7018c9cc8f828603067c6a940b182b64d6a035c255251e02d2033c01f20dd018e0318067040600940138c0d00d63e4c108820b1e923da40f181e725ce080484a8641234208b4199826b0c3a021422283ca80d7018c03380250d1a) (ReplayFast.packedGroup 6 0x99a394c19b1a1d17be2f78e7307fa39ea2fbc6d30a35027e04f809d0c3917d607784c28bdf17bc73a84071cf517be1d792668b3b195420e852f8c721872294c4d309ff05a401544a3829a440224ec6d9223d11f630286010fb2207c23286690ba110ce20d84328897297415e91d2882f1a4434b86f687c3144c36988430a210a5620683ee851b0a5430a828c815f1b5405743dd86fe0c421d8cd8509da35f2180c2c506f246ba17ec2c506f202ba137c6212539093e070918284330ab450641e18d260c42079c0e7017f024483740af865a0c42046c0af04660282035cd852026117c807406987b2179c4324065829e0bf40954063a1be2004296406187964df41d884828007018c7c780030b460182001c0631f1e01a42728003010e020c2a04061875601a42728003010e020c0318f8f0a8a018472d8c0d07ba4e32031c0611cb603e46ee81011d6a000c043802700ca018c9b987dc80cb0fec1278f8a80c701a40318f8b09d23e440308e5b01f237740808eb5000605bc78085992381018e03484e500ca018472d80f91bba00bc0808eb50006021c03180f3004e0fb41f8865b017e02346a9803f21be05bc035874d1e023d2408a82d7034a41b47c140bf817e3e3406881e0817f009c001808700d213941f684731aa6009c0308e5b082e3e4408081a71d6901a67c980691f12018472d80f91bba040475a800300fe007c0ba933280d301a47c580611cb6040475a82190a163e4404680be843309bc7c780611cb603e46ee84d7077201a47c58003010e009c180821907c21a3458c86eb1f0608847a485c90b722c5210cc26f1f1e018472d80f91bba000c10e82191f063d2437582d713f10c060138003010e01a47c583ed07e2196c0308e5b01f237749b285dd00d608747a489e905ae3e0a137c0691f16018472d80f91bba000c0418087004e303424e85031f0615141f683f126ca196c94c85dd20461aec10c8f891e9216e416b89f6849f018472d80030106021c01383011f1a3e4c20484031f1e3e2428184a280d301a41fe8f9280d301940308e5b01f237740808eb5000601fc00f80691ed208640b781751e0232f49d093751f123e343e384d727223e3a034c06903c3354c046c0611cb603e46ee81011d6a30340ba9297197901ae0308e5b01f237740808eb502ea01ac65e4069800601fc00f806924de118c7c68f910bde4e04780406980c2396c022806501f23774017806300d2002c1ed87c30e5603340688f011f1a000c041807f049d01a62fb80611cb6040475a808d008a019407c8ddd005e000c03f806301e6007c3e287c30e521cac1d680d101963e247c6844b197901960308e5b01f237740808eb50006020c03f808700c6007c6068069028605047c78f83043a12741ee82211ed23e2c94c8f491f26071c378854509ca14047c88065017f069c6a94065818e116c3bb40618006020c0438c0d00c213940328137027604f46ee8f831f1e09bc2a2406580c213940018083010e009c05f8f8f0a8a11f403293651f1613bc7c883ab0b3a4702032c06109ca000c04380271f2614a41f082191e9214bc03084e5017e3e3c23e8f930a52000c013808707c2086439d80650ea63ad47a483f10b9a3e0c04185450dc601fc031801f181a17d4411876d09fe42246ee82d703c205d411f906f19791d4e7a48003010e009c1f885cd1f06020c2a286e300c6303407d81091bba408c16b8f890b7217d441387a9064d1cee0138003010e018427285291f2602fc7c780830e76101c2018f8d09463e2239dc003004e021c03084e50a520f8410c8f4900620fc42e68f93010602fc7c785450dc601040318737100e17d4297c5b70b720f3c7c4452988fa018427280bf1f1e3e2c27785291f2113fe0018083023e13fa294c003010e020c2a0859d075513fe3488693023a042a23ec06109ca000c0438083017e3e3c2a2807f0032004483043e187da4d8c1f84109821249b205fc06109ca000c043802709da13ac7c58f91269a354c001808300fe4e049ab8f0080c313fc7808061017e3e0a1e2c0cb197901861f08f8f027a018427f8f01023e000c03180f3063214a409183c522aa470475a82190afe03ec7a48f931bba1024375847d05ae14ba294c73b0eae20141f08f8f027a018427f8f011f221ba42c1852908fa4c6c6ee473b80c213fc78085ef8006020c03f85ee878b067c0d183c51aa611d47c8447d8006021c01384d726fe11247c443e189fe3c0403085a72382000a05fd06d000608747b482211e92071c03182ef017e464c3aa40bf81e6048c09b81a11bba03ec75a406189fe3c047c68061026e04ec6ee8f8301f63ad40d0906c80c301846ee80fb1d6a02fc1e2c00300fe007c0cf9388817f49cc0308ddd0602116c07d8eb509fe3c04020811f000601fc03180f3003e067c05f81a11aa63e2c7c39349050e1d4c1e2812280c3018427f8f010006020c03f801f018e0f82030c02f0082018c03092730602437a035c00300fe007c606806b20dd018660687530e7603cc091802f09fe3c040208003010601fc03183010e561f0c03083e19aa606b49ab8f9080c3116c27f8f01023e000c0308f8b08fa3e440d78f87050e0f16836915480c30f842e683c500c23da21e2c2e5010601fc0439069050e0f1227fc041000601fc031801f0272062c75a80fb1bba)) (q (ReplayFast.packedGroup 6 0x4c540c345c78d5213743f5877b205a074c2e34b95a86251041b8836d172a4fde9038b5e972b50c4371941d0c6e2d445548a090d7a1c0408982bf0ab60b2429f8b3f0a422e5462cc6c521f92e564d28ae7015616b45ca8b590ca24fda164c9a515ce02ac2d78aa90dc2133435082c9058e046c9b78023017205b40b38c58a88b133481d5441a88250c2a21c09f02d943f635484c70a421cf487e5441a0c62d44a0e8b4ea87f1f243d2543d8c5a47ba4bdc6270c4a25ea8f7c2bf06ae48040ee91eea877418ca185439867e50de25f880ea86350c49038b64a86b066c6b3543186fe50c49038aa90e320c044d286e323b60da45048113244e21843af890b121e08dc920865702c205ac0b48187216602ac83c8ae6a8631c6437192072862476a82ecc2b20b950c61b081670d520ab450482bf022650c419f8229134a50ce31d9118a8631ebc3d9878d0ebe0b740c1831903720ea29ecc4dd27b20b72a17c61504d550ae089942aa85b1a7c9e4842b0aa950ae42e87e909b950a60ce8182a84f18ec1355425854a09ac92d91fea847179c905531f8a2a4c7c28d54218be22d32910c22d054a4882a0fc0e1018d507636d8381223d5066a0c89d8a7930b1c9e4541b8c26505aa0cca030926277a9fbc82726ea19ea419d0ef106540661619019098e4fdc3f95417899a15dc2aa52a395ce2d448328a088af715e42bd51fd82c240ca8fccf031cba064c6aa44418c560efc31b8657054e47f41168419088209ac0e980a3254647e2a0ac0c30519504e1e984110ce94fde380902f27ed447636f911ca82316bc35e9218a81f195c83d50d38cae434aa06c08b019602b2926c6572499502e348851aa81305ac0b490b2a80f1b64a02c5770e25500e330907aa80315e450a53ff8d1e1c2a9fed30d24494fee2bb90c4a7f30d1c30e53f78d0e20ea645c1811915196632c85daa3fb191490991fca0a7414c21953f5807600e42e5515d8d520efc8ae9100a783131c9e050b9a5ae07ec85c41c9839209a2901c5ad24054fce3c98862a7e3025405c53ef8c2e1a82434c2c30d5e21a2343c6030d0e0ce2434c4c710d14fb629993eb8da649429f4c5b907854f9e1df8432a7cb044c44853e38cc612229f0c9ad0bca26ba9efc6d10bb54f7634986990df121a63668868a7b7186c13445d38c9617ac36185d2a78718fc81e530b8b5a4f0a3bac07d261500363ba800ca7b31fb43c853d7892610ca9eac10902d94f4e31685baa7a313649e7c7ed10594f3626686a0a79715ac95a53c9859200aa9e3c161067d47ae26391eaa78b198c213861ca2030efc8805333845a4d24999909304cd4f0e364883ca783148426e53bf8ade0e2a209c41307954ef67a18d47035a39329ddc60d0c3609b280ec039006a09921c5c661071640729dcc023004e05b29dbc19b1aa9177e2ef8b76a0f318e483c53b58ebe061a9d9c0ab0c66092a9d8c41b08754ebe6ef8eb702ea32fa9d6c52116954eae7858e97034638ea417c633105d4ea672481ad1a854e9e69d8e3f035a3c729d2c10100c91ca69d287291cf14e960cb81931ad935966b28f151c7a06b469c4d659aca39b40cd8d0ca743362c6e381ad19e94e760bb8e98a733062c73353958336342a9c8c237069d4e3e966885906a14e3634b8554a7131b4c28a5161a2261f448b0538582fa05fc6375383812a02d29c0c73d101d4dfe2498b10a6eb03a405d53738da217729b7d03d253a0f2a9b5c06d0fc6126a9b3c6bb2342171c2e4840b075e18fc1e553658bca2dda403c28f100e0a329b1c151025948860ff92949f8b1b7c9104fc19f8a39ac2778fc0a6bb17ac5b341fd8cba07f42ee534984d64dc4146533384d64dc48ff52eb8a4227f2973c0c723194b862d7861d084e1084216842b25ae0f2c42a85caa5af0a3c8768296a543421484fd09f0a35427658a909ca53f215484e529d810e4a260f185c6a3bf4b3442c835289f31b342d683d923be20b417787f909f1175640f85d4a50b024405c5277856a49ce31d867aa4df0ddc51f526d829e04b28b9c57122e5499e31486ad0b79497631b911f0d1a1c2a92ac6cf0e214936116863b0c3941f631d842720f9492e32392d724aa09aa91ec0ab06c632ca917c6450462439a2d3c6fb0b4e19f2883c4b5220d489615f8359236d480615f8357254147be35a87b10f5e444c3c685bd0dce0b6a8efc5ad26cd1ede1fc87b6a3a701149a444f38d9a13ca1dac04d07691f6e31287da824b01dc09242e38c7e0b8a80cc6cd24493f1e7e3901881ef04f407b44a38092128a8ccc20524950ac631d82b083e3082c0f85193841e48f2814c6d1205145561b591ee87c715b41f144238e3a477a046c423011944c60a5936ea19f166c86751018c424a7a425c64f10954306065925ca11b087c9175089829e49324bfc62312fd20fe36a883ea103023c9ae506982a641d27c7c40b25c13e2e20993029f131b5c9424f698816466273ac40b211939c601c90809acb064c0cb8d649cb70a9c9004d858ca619da58cc2232181177e32e85de962b087c0f1482781d602ea07bc4ed01ee048a411c66324b5201e33191828ffb1aec2e347dd84720a248ad47c781ca11d48c147c38c1a12223d4c0e9017d1dde07781c48eaf03ac22792648eab056c0e2475382b644c22f7c5ef1ce2100c73d474d82ea31f239dc6090c2a) (q (ReplayFast.packedGroup 6 0x25543c748298cc220a2515c071023127d61718b2d0f1f0b8c3c7836d245e0b8c3c7836d234a1a4c89e8a970d7a0db496d863d253a08dc85e92e1213a4a7c944807f100d26fe18d82bd06ce48ca3c7c78f05c621948ed8b6492f70b340b4834c90cb08dc2d78635055a195c869829322a619ea3c7c6a916ca2d44504862906360af41b381130b8f171c52e462182b207122e3d23510b90b8e31082c905c6294c43294071482131c290878f0d7a18f483192150ab60d544ae8a2b0b8e26fa3c7c62105920b8c52994071482131c8688a4d12aa292c36185ad10ca1c043548a49245a1cf440791010ab628aa310c2e310ca188435e878f20c6501c1aa921505861aa44bd831b02260b743c584bf06ee48924bdc2c30d8e0ddc4fa480d96a62ce489b8a028f1f0b8c310863d0d7a21943c78b3f098e148483192150ab60d544d28a0915ce171e11481130b8d1e3e171862121a22d7c35e886505861aa483192150ab60d544d28a0915ce08a418d811305ba1e3c3c587d1097e42bc999880c8c431884951886505861b1c38082e30ab63d041aa8371152e25544bd8b3513fe2d3489bc1130b5a43f24bdc97b0be247ba7a0c2e30ab61b8c310853f10ca0b0c36390d10e0244dc5a88b3512aa14845a685ad261e43f47f3817d030205dc7a08ced241a3bb289bc2e30ab6188495188650be245744aa837710ca3f4c1ac9136a2bb2cfc57384c70a4245728f7c3770dc614fc16186c713ea3fec29091ef13251886951886505860b8c16486a9280e2d4431085f124ba156c5739101101e205425f87d326162694114835d215e0cfc999d1fd16094c2e3229170a4bb0d541b889a524ba2822951d0d110ca1b8c5af8955280e2d4c29f8b39261e14841bb8ffaa3e713348f9525d8226204a8b8c2a5266541762f3862d102527d6371853f0e021aa44fa894d098e1484114905ca26f1b8c29f89f5140227fc29085e71ff50ac61b882b5074e0e8c0ac833304421cec1584a97a54626924cec02502d921965548955154226745519163152e45bc29084c70c9617ac2b0886507b215e4540499d85c62aa41648a230d52497424e8355152e2674263852106360af408993d8a1a30b8c59bc63722310bb634690e485c70b8c17682c9166e44dc1bb8a511482131c29090d10e322932868d0d112aa15842bc8a4b146a193c0349417149113e632784f8a26f0b245298b3716ca2cfc8ed84c705861b1c38086a9289a2d64985885d22e216bc1b0913716a1513638085b122e2217441e85ab16a2505e31a9118a2e30d849138705134a18bca078ae6966f501c164837714a50bb61718aa715521bfca038a9705da505a2ead29902650bb626382c914461b1c35490d112aa15842bc8aa11502193c1ec84f909e60bb42ea87f696071334434d44d0aa90b8e16486e305c6513ca03853f10d2294452085210e322934868854f02ce3b6a434d40712aa2cdc38086a90d8e0b0c4348b3d16ae131c41d881b22e22d748b785eb0af2212c58148698586501c354871906c221a459c911f0d2a059c19d87b510c6489c38289930c5e500c56b544f8592294c171944f16c9514631d90baa89f0b0c35491db06c2059c19d87b510c6489c38289a50c5e18a45738b51084216bc926544d8842157aa23c36110d10b8e3718aa7288e2a8455494070a7e2a5c26385210e322a8c2af911f21a21a342b085791502193c1ec80691fda0b8c54f544792aa2aa28edc6e30e32476aa1dc57922dd50c6835828ea82f1c6455151718dc612748688b3d0a7e45c2615c6550cf52cde371853f0b5a30ac2908b36a2e315848b8522d857e26fa417c7010452106c41751798d5245e28b8c2c30a42131c36386a906ee13cc6159170a14f17ac2e8499d938e1fd4504457b856a4502220c15303890b2691682c9286211044ce87f50db62a5c2638521070215ec38989550e222a042b094171541267655483012875110691682c90b561aa4380844106ea0e0459f8a09244a131c36282bf20b5110622082c90be21884a1886a9288e0afc0898359102626741b8944d214d267691682c9134a264c36d857b0e26255426385210e22260c2b094171339511e91682c913ea282426385210db615ec38989550e22277c2b08a01282f1924034522d859216dca189417280a2aa450492af245a0c041b68113047645246e689a4a82f11041649431280a28240898359057e429e354855b15ce44041df9446859350c437182c906020dc48538a9f282e14fc59a852116a20e0436d871313fe153c1ac81671da1505e8538b51280b1b841c09404a14f0b248539430a41b02449cd42c9a862505c164920d153d512e1b691a4859350c4164920728771b8c29f943114122aa44d28b3f02260d8c916836d0a4245246fe42c98c7a1af42d794450ab60b22a0bd417240e2d42a0bd43b06aa50c431e86bd066a512c1649207134a28245738b3f0452044c26385210b8d0b262d786e1099a1a84163936f08564ee4a0b8a0902260b22a26c3811c024bdc98d83a490270774905881305c125b64b6906514e5512e2ad9430a88f205440b87ed0f26511a986c2bf0452077419f930d05c14fde15691409b9b07a45cac1dd06c63732220cb9528621aa49fb85b7283a11041b889a50ab64a8a220c5b70ab62b9c951844113495126156888aa88f138c37482dca883) (ReplayFast.packedGroup 6 0x147c5a440698c9e01a2559c5ab15654b8e106829d0f061dbc39c800903bd4ab616e835f12c949160df85929cb718ec72d509f94ce0b7455f4a4d958a2934536501f8a4a0b22802c3e909053f160df81889c17147c9224ab981d2499255bc4d71bed2ace1df862b1565136626384d8956b382c7aa44d98a3e1362559c49120a51446348868d213e1442555c16b0a512a860908762953303c425e4a8f82ce0cfa542d02522221c12419d22702ce20ca53bc65720f128967e292e3203d25f62cc938e92df00bc01984e2906318e486947ef8c7218ec4be44f38fde2adc2798ab30e324fb2396c085025913ce2799417155513ce3f78ab7151e20c455a871b15422ae41e6941d0ca62a6451284c70d8a14840908a7724ee25bc39684f309ea15842b483d5255a2a12396c7ef156e2a3c3f9872d244d29de4188ab5151e1fbc55b8ab90e362a841e68a990a4216dc2d08597095a12cc25a8a8514ee0f4c2b483bf20094b2e2cc85a50b464b2a9f4c2ad0cf91bf635d86fca3171f048124c358966272e15a867c8fdf156c53b87ef155630d455a86b9151e48549f489caa1fb124420d918a986b2a3c53b87ef15560efc2d5855915421b8c292871f15662ae431b8653283a272c9fd9413144a044c54c853f186a1b3415e90fc8fdf29dc2ac8aa1151e18f435e8831156a149438f8ab315721fbc32984c727f62a6237ec6530d9e1bf2a0dc09722fd4ff620783f0a7eb025c0b653f3856a509a9f6cab510631eb455c46fd8c6a4dec37e85c50cea20c437a47ef93961adc08984dd0fde1d84385921506aa25bc05593ed0b2206229f6c0ab0c66419435b81131556137491dc7eb0fa21dec21e84390772181491d53e9a0ca25ba9e8c23527894f063678716a45b1544350522384b22152910c13102561b4c94c44fd8de213f435051b184ba1ea2166c2cd06a5415e055863320ad12768f2836503ba127442e50ab846e46c2273c4e70dd9177685588550bb9482e3169422a25f100c9f4412580e20492868c37f244142ee3599222a0b715ac9f650258d66409280cc62d241527ee0e692f088971ac422549f7854a48b24a7c62d2416077489743e78bce2da216ec94f05ba1c6c1f3494f85ba0d84354905b27810b7616e8a4d13f6253c2b7855e929f45bc52643e78cb20b2216eca4d0ab20b749e8865327f60f9c831835506e227dc868894e93ef434480c894a87cf29342ac93d10ca64fec16e83e721a20d744a7d30b129d0f9e526855905ba4f44329863713f6504c37193fb0a7e1b1c16183e721a214944a7901913ee252c1df83711fa9253e4fd901913ad0f9e31b865327f61c041ac90bb129e251c1f3894aa7a329342ac82dd27e64fd436c93d0a7eb0d7498593f487cf131c1f353f58e3e27ec80c8adaa7e7156416e871f27a21a3490a90d112a54f468338a4ca54718ac9514a4da7e64f4459b82dd0a4a1c7c4fd8af127ea293498589b4949b27ec57886a9242a286435e8113149a2da43c883bf0fda138a9fac35914314fce2ac93d1a1a2287a9e0c9fb21a2277280cc5652031416e317905aa66718bc1b0905b8e0a4ccc42b473f8b56416c8db42b98dba0ae21f3c6a90e7d0ae632883eb0cee19d42ed82b907ce12ea39fc5ab169a0efc315873ea71b1c4c38a868d0c121c2a4fdd0d113f54cce25f91b6a1a30ddc86849fb93f61c6c2ab82c893f74e349e082dd0ab6458c4fd837702ce06fc99953c18cb24e362ad8a1ea667131c99981210aca1fec3b581b4a0330ddc35486c720314e1e1ab89b8a53f021494f46598ade45ba278c6d7234e19642b084f0a6671594279531586ee0d02987c63d27e94a8e1df92a2a617059c8db92e1a62a4082958c07d09754aae86e9386a5534fcc4df50538836414a951c49108654a7e03e84bca36f0b0c1bb91b6a10b1b64350851b210a054494ed29902550f362b892a8875f0ebc1e65289a5560a7292ec5b10cba41ea8fac65523e9495e213856d0aa948d635382c3063607749008357093a1eba816d217205947ce31d91f2a45f0d741ac8952a3e70ad4132873b23e548b61168266a3e7099c92b9276a3df198c8ff42a7845a195c153828ea35312cc5ab51a3847e0dca8aec5eb109544de2ac89ea8e7f1cfc37291a2a1a34ff4526c6a90586293284ed1a90f653d0603f807d06652d5e31c944896a712cc33e4b4d8b560efc9e84b3984624ac2171c167030d0b26171838305ba0b245294a8786362a1a59ad41b27f526fe35489be85bb0b8c1bd82e306ea1aa41c18aa905860b745044a9f8b6247ca16ec31b06b2044c9fe82dc952f12fc912496d92da2a7a526c31b1497044c1ac82dc9483131c41e4a3586b2281a515c2c3068127d600c8a2a90cb15e4213938d280121468778704901b19449bd478f8b5a2d6224ec78d05b50b8e16482e30f1e127452887f514a512763c782e30592203438c8a4d093a29042638521093a2904865856112aa292c2bc8a350c9e01a44328a48901b0b243c78a528f2b1aa49e0478f85c627d43c787f5101a281c18d86a9057a0d5408982dd0f2621443c587e10f2a1b1c54b8b57280e2cf42638521024213d437685cf05e920363c78b351f120b8c86586ff0d8e1c64a03880c966b1e3c2bb86ff05c61b1c11b8661152e273c34c83530e322cd4406ca03057a203259ac237055a0a4c3e3867c952f))))) (q (q (q (ReplayFast.packedGroup 6 0x6ca577d20f165d197e32f887e95cb24d449e871b12152aee50e811316612aae50e8a0f0bce284a550ca1f02262cca531c60f0c2a19da522cb2f166217c459448db943e1c6450e442391b6108c0d948db917e476c38f8b7c8847108c5bf48bf85922c92405c41521ed1f0e20680888d4718243e1465f80ee01d401b803900f6224448b903911e51446288916f117d180636c84cd11b50fd621383f4891b197c20e848c8a23165403880730a921eb445f443d9016164a0ebc57322d902a620792e50a06009c1f64065887a02a4300806516fa2d1c2b28a6280cb2df4495892f099a158403286b90d460b149598aa103ad019652284cd00ca50442884aa18b6616d430b8aaa8a2314445b44a638ab22d7a288cb2f1432156c5789065060226d2032c64f148a24bc49584cd0ac228dc35186930d7a28645978b6902260c6c1b6855b271e2bc40b4914920ca0efc28889b526fa46bc6f6855900ca4c7a351ca45125624bc26685610ab22d7c2b38b0d206605a40b590b30d461a82522c69928951806054843d0c01236e024804d0a35236646d88d9005526fe29992088d470b2c8228a628c031bfc2b0892f125618045a385650ad22d7c5868b2f098e286435192cd271e495c2ab90e306d613544bf8a370266046c366812102262eac22546a38c022d1c2b28a19165e131c3578b5f02c245241b381130d460c044da8ae510c21d7c0c380ab0e4f155c57846a386ce1bfc51b90c90d9a04846c98bab06d6155c4bf844a8c0347843938b5f0ace2c348198169125e24ac0b590b30ac205840df86a3146e2cbc3578a19057a044c0c1875b0ec21e3443189bf24660b848c787050c020c640e989b50c3e29148c3823106d641cc13349b18c521aec5b446a3899a0c0481d91e1136a1a8c5728a1910c21d7c0c18113165d1c9e495892f0ac2155c578872714320d9c95e8b2f10c2044c3af89b1146e0de418091df136a058490e49b194324af442e878d06ce1a8c15e89bf2466180418c85330df51c9e495892f0ac226c43934a638d324a824d8c4cd06f240eca0491de8e4f155c5788a37165e1abc50c8367257a0af442e878d137e48cc30083190da64a9a0ebc4cd0da6409a054c43d157d029608992bd10c21d7c0c380a50152060c42e87e910be444c357862f077e2a1485d919d09c6084420481d70992132c0a387268f470a9413442c78dc20b1c350479b81f2479a222c04d08891d9e7a083a08c9f2dec32782f7218e2aea327c2f702c62aea300ca4f0aca159c5bd8b4308f22c2219ec35d0156427419e42f785ee2dea235c6b3169911a61618aa08683084c3d142f7a87619849fd8b43240e298c161837716120d040f682f70f36207c32790f316dd0d065848469017a059c527866127f62d0c2b2920714c604848f482c306ee0e0c4aa829716de089c1ec83410f5e1ecc3d5876909ee163c0da44699612293c33093fb168615949038a6302420ddc59d86010c0a08a44d88167036e1d9c3ec846908d62bbc1ec925d16dd2cee527866127f62d0c2b2920714c61d8e09082c306ee059c3b1433d86ba0cf2590c14f243d2c062b9916e949f293c0d945fd8bfa2972572c63106d21c12552c2a506e5293e2ac8b790aae2bbc31791d5149e2aec1b0870510ae12fc8db8a63277e2dea527c16322de2dea520d2bd022602ac9da8860940b15c438949a186ee4742301c17b199d17ee0c68d7487eb197c24642f3857e044ca20833e836717ec5b1911f0c060fd4552816723561ebc3cc87b10ef619847298769240e4fec5278b3b05861b3409082f705e607b418c89a1036a06cc2b08569017a469c580850f084e219482793b9081a0fc24d0ce7d16c206e41c18b5b0752268414c855b27662b92301d1ab0f5e19841fa8aa50e02180c852920727f6293c59d8a0516421b3435b8a40a3570fd45529207236e293a88fc3f5154a0d645024e7d9cfa293c9038b629cfb0fd45528361236e1ed4431911f13422d8c73e94030d2a419a73ece7d15c9447e1fa8aa50bf620cc590464f8d92193a813d3ef0aa917ee1fa9027154910f62b0916e886b10f42fd8434a1eb12e46344e5396c628143d983f5154a394c91250a587ea2a9415f8a04a04f504c5b14e7da57a2812729c3f528262a925adc22d21e90fd61fa922b16c52d56165823b06a520ae04a80b28faf33240b88f1087eb0dec1fa44f9a35647921facb6307ea153c86543f5a80e2cec330823716b613e43eb89a1140a0d8c5aa8a4f2192048473783f505260a3c840885510552d563fa8b61046e48c41c58579160120ae59d84f90fae268452790c9024231fc72e82431ca50fd6a038b3b0cc208dc0b584f905522554813920716aa2c0496b8a4f21920f6410081211cfa00a41fa464f8c9e429227cca0516c613e4a1d8b0089f30dd411b84f9223e20ac86544f986ea509c5b0823716b648c452782bd0d621bfc4e786d90dae2cec5aa856909f2131c59052318fae268416290e32462489c59052318c9a217c40f944d03da501c0ff8b3b24622d52a26c6db280e216aa13c7f516c5508e35b811305c1491e08d9149248d4af63178a5ca1eb198487a47d786d61f5a813c8650cbe15e41a18714903b044c6de47d796c60df48d7869904620d3c2a791688c0f193c1ec85ad0c0e409c40e87d7257a212aa09c377240e293a9f6d01f16c6) (ReplayFast.packedGroup 6 0x307c5b385bb0d2a16bc2d8868f184e1bd45554b678b76043c2d885b516ce300c100828720d6020c5d18bb5176e2f340cf907517b52ede07c812a96cf16ec60a810f0b5e16d41758bcd16ce04ac041814b03ce2eda5b3c5bb182a16bc2d885b50b6603e40808bb703ce309c04385cf18460fbc81983f096c71a7482791a5169b2d3450f836113a52d361b38359158924965f48ac5270e287a2f8c5b1209e2ddc2f889250b6226bc2d78b670b6a07a48938a12924b16c42dd8c151246249408786110c3216bc30585b50b660a94133826b20d6300c14882eb24b6023c5e6802b0202079c0419033026117c62d8869d234a0d8427945bba26a16ec6138c3f0be20e7c5b18bf4949b293459945f18b7644d4613868f0c161c2c30c869d0b5e4c446008267234a41122ddc5bb0be21a7489a861907260d2c14c868f0c161c2c18c85af266a417c85f8b69157e2864152835b03b626d22f8c5bb0d1e182c89a870b021e46bc30886190b5e16d433b83e723ce0cbc8d581e714322afc133835b04922ff22ddc68f0c1644d43858c3f02ba043c8d786190b5e16d42dd8b4d065e079c8d585f104ce2fa43358c0c8be330f42da85af03ce1a3c305870b169a0a9415585f117d22ff433481dd184a105448b51e7969a2df28d5c6110c321a748d2837b07320a3a61fcc3f226a1a748d24c3f8d1e1a5437990bf07ce043c61f8c39260644260428087066530fe9888c3e929f2ccc4a78b2e987f1a3c34a86f3217e0f9c61f86190c1644d48d581552212099c1cf9075267e2fd2884d109226b043c8d7912d8c2218641cc9134a2131a3c34a86f3217e0f9c087860b0e16309c884912d13710f9e2dd85af0b62193c1f38b729877479c20484071875479e9278c3ea3b716bc2d992faa3a3100c2048c32a35f16c42da9086969b16bc2d88b4ca357309c8f88bc509ae27ca8cec55d017544d61c6828e84932da41248a18a0bf16bc50f8ac5054a417a896c9b712ee4ab44c8511f94622b5457982dd14f944261ae8369158942fe308860b217d43de80c943724013a5674a90a582f605c45d650398b5e16c481c89aca08b2fa48228a1e97d344241b2835f13a52f9e896887e978f2e1c5f4824317cd2e7e5e38b9f03262f5a74ace95175d42761bf90b6a12316c42d9850307e12de6308860b0ced043e08786110c162de433b5039936e179c4d74b79855a043a5b0cb2b0bce2cc219bc6950d3a0c4413b9258821f1a3c0879039066d2d369b28b6c866f0cdc34a869d0b5e16d45bc8b61242607a45a64b61866e2de434a869d0b5e2d84188830f2116416497c4b6196c20cdc087868f06f22b14848838f222e4bd45bf84230b424c02848cb7906b2309a82fd04513720d5c5fe4b79866e4cf434a869d20be42441ce838f17ea0c445bc9338a12316d484892130b5e07a460089590c221864609824317320dfc8408292a1232d8450f505f96c2287c827c60b27fd0cde5b0810f0c161a3c19685bb066e287c50e870b242625649888c0107324bd4609871f048628245cc855d104d0cde087832d0b760cdc1cc92f5071a30b41cd8bf5209e2f140b7817b17ca1d5c5cc504f822e063c5f243378b5e0cb408785bb262230045b086190c161a3c8508c2723e20cdc385904596da07744dc4337984e1864305921304ce09b44a08ac507264bbc616833717c940ee38c8ac2987b16bc2d88c3ca073445c2dd4e7d820220625b0cb610d1e445a61eca0f0bca284a5bcc5b50b6605bc0bd8be517320244080803500552d8e1aa817d267e4b545e24b6196c62d84381810f05ca16ec2118c1d187e1c645bc85a317e92de649b89330b5e2dac2dd86170c1616d40a28f8b1662168461c932d077e30f497a8af301b61164847908d041e30025b1c10f065a16ec5b14b618a3a39f45b086950d3a16bc988908b16f139f6087868f212216ea5b0c51d0e06043c5b0832d16c74bdc5e2871915752d8608786950d3a1a3c37b88db169b4be482c83dc929f1c645984811893226922ddc5b10b7517c62d785b127c116ee2dd85f10bca2dd22ddc5af0b624d745b542db8b5e16d412c821f03c909260ee89b483b70afc35a822903ba092489a82da821f16bc5b485b116e6186430585b516c6043c8508abf0b760eac19481db03ce2d322ddc619021e428455f85af16d216d415482a503ca26d450c8357224d076e18c832d0c9e286435385e706ae0afc4a7410f86aa16bc5b48929125a16c45b9869d1cfa0c641968b61071a0e64327931114321b0c35385e71802076c60981dd01b226d48d79213157e2df415f86290e0a171c42f885d021e444c40882a30b7610043764e7d86fe2d8c2d78b69125e24ac2d88b730d2a1a743478311222e193c2f38bf5185a06640c78ba917ca394e080934296f30dfc1874b638b5e2da4497892b0b622dcc34a869d0d1e06e45b08b6307220e74188830f029a1bd432785e7260230745bc81f50c22186482f4b7b81c20a4a5bcc39d0b622dcc2d78b690bce304c1098929125a0fdc20a8c3d01ba46040a08bc5226214c486e4b6383722d845b1864f16df1a5434786f496c718648508abf0b5e2da42d88b730c161a3c2f38c270e160d845be4b618b5e2da42d88b730c32182c196864f262228642f38c0117ea07741cd839f169b099c4da4b4386fe0ea259dd3691613105426048bf917e)) (q (ReplayFast.packedGroup 6 0x3d420a840d186630bc61c84ed03e2173c00583de81eb30143a78bcf026e0c8401780430ea2270439a86950d3a16c434780f518664c1c1da8c2f112649d207acc050e9e2f3c09b8321005e010c3a889c10e6a057407a84e50be230dc2cd854081eb03d409b812311270bbc61483931126303a4e0cbcf0b6216cc1fb932d18720ff461783ef08de11cc61b81ad17491d3e3a78c2913820e4c60749c18e9e30a44e0889381b2224a4e0cc05040e1d3c6148043005e1e2439a813f11270e545f747c3872630a23bcc0dd0cde0a823a7c74f0c2218641ba828e8e9f0e7c1cc8bef0e2f05f461043218b5e16d4102820717fe303c16d908d06422e3a2f8c4e50b6216cc27584ef18664ff461745e9844616c42da820104ee0bfc13c8c29179e15ee0d58ba48647010c0208c0505fe2f3a190c181184107ce1cf8bee82972ffc5dc82d7138103de10480430b5e16d419080370bd21de42bd889303e62fbc07681530be2052c38b8323179e1e7c3d2874f0ee207bc00081c721be2ffc10f908d171e032c5d28047104a202c0448bdd1866103407b8c2e83e70c843bc88930af617a410480430b5e16d4192879f0f4a1dc40f78001038e437c5ff80d3211a2e3a0a5c321029601243bc88930af600dc10480ed0be21c5c191879f18721dc40f781f3038e173c5ff8c2f043e1f0a449c14502762fbc5e780f925191de619082e505d61e6c5e745e9863207b434a85af0b621a3c2bd8789179e49641758c390dea295c2f48a5e86434cd419082eb179e1de43c4c78918711de699a832105ce30a43bc8bef11262ee45ff82d702824c8c104804321be1e942bd83269127033413d8ba48f130fdc8e883fd212230ba3bcd33506420b9c1cb8c2886432ee40a0820917fe071c16b81ef0ee21e7c190471784124cd45ff81c703de1dc43cf871717de17c43bc8bb902820c823bcd33517fe1c5c5f785f10412071c0f787710f3e41645e7813b0e5715ec19147179862036c0a28bff038e4cbc104804303de1dc4996872a8be34cd45ff82d30bcf0e7461045bb811e4b722bdc6e718710f9e04780b285ef0dd438b810e830b2de40c5818d1739043e2d781850bce0bdc1f383750b76043c30886190c1616c41bb89d309e62d9c2bd82a504d247fc9b8925b14c24fdc2f28abe8af7043c0c2837505ee179c1bb8b6713a616bc1f3877912ed0f9e1bb8ab085ef179c0c283750b76186434e85af0b6a0d2c1b581e905ee283c1f38a6085ef15ec0c285e70c321a741ba835306960dac2dd810f0c2216bc2d88ba105d21e244488893155617c45ea82f71ca60a4a3c4c5e7030a0b9c174857b0c321a741ba83530b6a16bc1a5836b03d2043c18d8935127226dc0ee8bcb17ee1e6c72982f70f112e862da85af03d216ec2d88bfb183a2aac0ee903896df011c025829696cf184430c85b120d64cd41474a61983a4be4174905917a91de60ee83e7180117c660e82e71811179e08785af14b617c490989650c5a179c5b382990c161a3c385835506da2e844e18a27203208a43bc45f1821e29b45b382ad0b762dbc2f845e7821e16c453085af14b616ec34a868f0bce1bd45354b678b7606141ba810f0d2a184430c860b0b621a3c1f3828f20d61bd433b8c010be22e8453641858b761a5434786f503091a9e38e8a52830b2d9c08781850c22182c34786a70e1629b433b85f08d4f043c0c28a6b0d4e17c45d48a6c8d4f0d5408785af030a296c53586a70b6229842f38b670c22182c5da867a9743043c2d78ba114b52ed65d48a6d0c521c6c52984b314622a1451f4ba9821e16bc0c28a5b24260db44b289c3287a289a5d0d21312ca07744e14b67830a16ec0878b67071e15ec5d08a6a96cf16ec34a868f0dea043c347860b0e1629b42d88a610b5e296c53585e7184e17c415a896506ca270a2f8c10f14d61c6453341858be206141c78b669743305c3738c2c8af716ec5b742f78b6216d410d8200830b186430885f1030a0a4c1c883e717522fd40c6819b17ca153c620418596ce0dec17b818506e617c217bc5f105ee2e845da86190c1609a49b8925b0af6286438e855714112ed61aa810f0c2218642d785b103a641ac147837b07ce274c5079267286e46da5d0c2f7030a287a5bccbc9033e2e8217bc2f7030a16ec34a868f16ce0dec5bc8ac50dea40ec55f4b6787ce30b2412c0370b6a16cc04b80fb00551e262dd810f0c2218642d8829120d60f9c97c42f7a44a0cd40c285f106e60d542dd8b6f16f20f9c2dd8789183a304c333831b05ed1e263c4816707ce16bc5b686b50f661d7c3d891130c32182c2de81d30f46028c55081868f131ed44318a5c87cf16ec34a860b0d1e446437a83e68e4712fc435418596ce16ec2f88c1707222fac2d792130b6a07a40c2838f06da2ed4371872307ce3072391c5bb17f6302c10680d90e0619941508789104a06fc39141858b762d9c60b85f106da06125b3cb67176e16ec34a90830b5e16c45558c2c96cf484c2f8831b06da2d9a5dbc5f106da061418d8bb5a4262d9a5d1c17b17112d9e2dd86950b5e182c34786f522322b0c5b589b707ce43da0c2c5f124260d5408786110c3216c42da89d312b20b0c114838f07220ce43d981670ebe2d9c0519081030a0a440df8201141201fc8ce4b67a42625642da85af03d22f1c0df8b638ab228222f8c5f116c6) (ReplayFast.packedGroup 6 0x396401f8d1b04f239842dd860d250e2f4c74985cf249a18e431a8e7124723954644824310e216e4743840b075d173e0218e591d2600fc68d82871f1209e4730866b125916ee01f8d1b008639649438bd30b9e020407180e51d1a0a0c1438289018618748258e930cf23e2449685bb0cda39822e7c03f1a36010c72c928717a60a0c3ee827f018d16ee01f8d1b008609e472c45b3805a00fc989459b8cda101c8c0432382f605c46ce80fb1c650bee12891ac85b70b5c7004277870228120aac70f021d043615287a881f316c42d9829481b70eb41ed400b80163e2c00585af0b664c9c07c815504ee043410880db042a0bec5c682db17462ec217dd31117f1055613b80db01f24c440aa912520ea46bc17f859b262244948d782ff04222f2c0c58bd884ef036c00580f90b5e16cc13b82fb264e05545cb907502e22f8a17dc277001616bc2d98bc107a2115438b8b9684ef002c8ed80f903724bf400585af0b6609dc00591db01f216ec00591db1876036c08683230be2173c07c814706321be417d85e90cea01b43f181710e562eec08b8bde8e57476c3a7815527461caa3a7c45b177a2eb4250845f0cda2e6c8c28bb28ceb173c07c8147063217a403687e30ce91be600591db1876036c08683230b9e03e40a385af0b6600bc03687e30e2e4c9c33ac00b23b64e8c5c945f18b9e03e40a383190016476c2d785b326060f440428455265217a403687e309362e4c0b8817b0e5517a6018802d0be1173e2f483b517a116ee06485bb2652023c9cf410d85f604345cc40db801616bc2d987510cea036c9938b9881b7002c3a886750d2a1a3c37c80f90b9e476c61d85af0b660f447c7842f08aa2e445cb8b9317160114375858d01b61db482c8b81005e1d3a3b6cb91008a2e5c34a869b0a2e2e0c27688fb00c51d463a88215042e0844605933517f51d4660e8213041e304c99a8c008ceb19d4086c0f9001605ec0b88bc5021a2f9233ac67501f2173c00591db18761c5c07c80d3005a002c2d781711f1e476c2d785b326060f44042842f0e561d3c0228bd120b22eea3a7c06d0fc64e8a395cbbd20ea2f8238bc17b01f119d607c800b23b619d40bd932086470c8c005467581f2002c8ed9303010a41d40b893408183116c06045f197124c445c545e9808a010c60345e7963e1c6459145cf828e051460d45bb81b62e9a2cdcbe503162f5213bc42f07a103e6005827723b603e213bc00b04ee002c2d785b30aae0f422bdc66925e9149e2c581b287cf05340e243dd8dca193a1dac2ff235d0cde26384e081f33e2c07c43238b5e3e3a190c14326d50bee00585af0b664c9a17bc14d243d09de86e930281f32fd45f98bf10d2a1844305868f25fa03e2086c0fb2606034604281188017002c5dc905904ee2f74068810d17de166461b81a3179d09de0868bef001641a45dc40f98de619d43728669149d03460058bb9021a2fbc0a980d10a9e2f740e280e701c203e45d2819f179d07ce07381c4821b002c5dc9059021907c6227855e821b2f3c0058bb90316064c5ee810d1749052e1c687108247113c413410d808e2092068c00b177203445f7810d20d22f72086c6950d361a743478161204d03e60a98037009203e48ab80f781c20712068cc3701a206445ee40f58a4e407c29640d180162ee401b819703362f3c5d280491ca5002e07b800b01a20ea407b8bef02fa308498e81f1171e20642a7810101e903de09181f1171e039c068800b1832043434a85af0b6a1a3c8e081c501ee05340ad8c05179e496461986f703ce0bac374814a83e305ec0c08bef18420e4400580d102f62fbc0f882fb238203de30886190b6216d410080f706fe2dea0f8c17b17de048e0688c0f0016306434a86110c161a3c2d285a3186230cc37b867b0cde1ba432740f78d2a1a740e2814d07b903460688b8f02f606042f38bee81a3002c60c85b10b6a03a40f980f7180a09dc10d820103e230a419b80d1029a30c409181c483e72fbc98e817d236230820f8c1f10016306499a8bff05ae07cc0a0802f0b6216d410d820105ca0cdc3c490df0f4a1caa0f8c043007e07c20f9c00b1832084c1078c0f266a2ffa068c00b1832037406881f283e307c45d241f3981e2e9407b81f184f2301207acc37032e2f3a005c00b01ea2fba005c00b01de0e54614862102471a54308859f05ed03d607a800b02f61d5c5c740f597ba03d40ba8b8e81eb2f7407a817703e503d65f78bdd01ea06345d240f597de2f740059305032230da005c00b0eda00bc07a8c050086048c0f88c0f040e0c845f7813f186219bc9969180864307c407a839505f7184430c828e83e70e6c61041f183e607c45d281990f8507c61cf8bef03e20f9c38b41f181ea3014005876d26222ffc5c781f1073230820f8c2472331048e61885af0b6a037406880d7181e2e945c783e7211a16ec6108bff047e466207ad32d186203d406e80d1181e09e45d240f581ea46bc17f8bcf026e0c8c01787390f0617a43bc8c0e81eb46bc17d8c2905fe2f3c07a8c0f04f215ea07ac20d26222ffa005c02f0c22186400591af05fe0bec2f48323179e27046148c0f052604dc0d781a1186e2f743e38c3101ba1cd410a8c38801730143a78bcf026e0c84017804313821cd407a800b186103d606e80db03e6303a005c74f13822f3c60287730f8a))) (q (q (ReplayFast.packedGroup 6 0x2c9227cc9f323ca21743c683650d620b1451f869905761a4c31a8b29093a19d418c86f516610d164f98b3323ca217c3e8836515aa08fc34f8789164a02ac8578afb24ae15b40b0834506924a1427c8cd5033a333a3c4c71d16651e0e56a89f3047e156431e86370e122c9459481e9165e0d8c05581dd093232cc4138f568ceb0af418d8674814308e406280a08d0312642498a8089c733849ba8fa089b7138c34084da8f0308dc14747798c8a099413581cb03cd1dce0078b190de91dbe32e937310aa4d9a3b6c6350ff909b6304861504d91d46625817b19ed1d3e6388193188d1cae30d84588e471c7438bc71b0c9d1be60cc81ab1c751b7e90081dd0e4519e60bd816f191d19d635a91fa85b70b6c7db82d91be9197e31b867a8be3377c65f817b1e0517a616c82d7198d0b6e16982da8b9f1ae490a44cf82261e521c4c2ad03bf0dfc0ef43878c7244621adc38d21050c5635c9116853f1b44379407ba12a0a3203cd241058a435c0ff86df10b501de0558cec80eb16ac8814057848a3d3202acdc5195a05d47524051834e067c725403b9a8a068c68440398b2a1c3a01bcef305b23c3a009ce9d246e3902007c00f0f5a004a01ac5652571004e009803500a221fa01ac8f300aa245444890650ab6233a009c93d11e6224435b8037006a00e401d811306ce004c43f8be7045a24ac31182a504d219043238915119e2a141df866b1bc1004e49e88f311220d9c08986b7001e01dc03a8037006a00ec03c807b047e489c42f885d10c2444c3e8878d0ebe004c495871d1216015c48b91150c1e18fc46780ab215e061c63188df02c20dcc86d925680af077480c82e1062a0af422888ae802700ec8af9119122a18e483288ce801f0e1c00788bd11220afc009835b126a23cc02b893d07122f9c14f4389801e23cc49a838706b6004c45e8891057e468c02bc89106aa1aa402a8371122a4f9443f905d08a2248a009c00f070e22f4009807900ae21fc49a88f3006e00d49f2865f18c60154055893d15ca233c38c91a9125504be6318dbd02e2369a00ac1451be1004e1aa805711220d5c43f400f870e003c00940118db24942007c011001e05b2009c387002622cc32c88e700ee01ec2a4920711320ddc00a916311c500569038077002204ac44c88ed0a4604841c18e808027004c00a80698cb206ca00ac013240e01dc03d82c922e6151400a82dd00d215644554069a40e198403a800f00f21c64451838316020ab44aa92e6802b01dc008812f006e00d444a88b50a4204846cd8c8702ea38c2009d20700ee01ec2bf85490026219400a838905ba225c03490f3114101a62b184c70a4a01a21c4c4c70a4a481c45885630706255445c806980d21c6c1c44015802a458c45a4015a40e0b748b1889c8027481c453807700ea004400a807900f60e0c83389550db2004c48e83f1025e23f428f886511ba0f647bc8e8905de3fb21d7d003202a135c70c438987120b7445b805511750e2644f805511550e1e1d78387071208dc330807700ea01e403d89550e2a004c26782968b770a5c4aa8200899f01d40078579018d0e1e3308386875f23cc1d7902b06aa49040b08237255e0c0449e887f27ca463c430875f030e060c05588cf0aae06fc48543af915e24d4479889106360af403c807706661aa401b84cf27ca37cc1d78037006a318403b80751bd24d5c2dd43af86aa0db41b583af127916ee0bf8dba899f22bc49a88f311220c6c03c807706660dec01b801102564f946f581af1b210ebe43f86310b8d0d6e45788f3126a0b7445e433ba5d25122191c6b322c90c5649585e512450a7e38c892a816f0afc35b862f016d07ee0b394292449077e19683a8816f0d6c428833a80af0a9480e40558d7a4c3a028c371045a191499b404f8096011c30d8613052d00f61d6806d0f9649a41ed400988622322002c03f1a36001464480df00110016002823f007e346c0218e5904f2398412188551ca90026002823f007e346c047906e800b015c2dd803f1a36001464480df011e098c0ef80b6800b015c01f8d1b0086396413c8e610b760024002805100aa0a743c187810ede1d04056803d1b3a05ec725839b1cda464c72a826110a900f6943829f085e010c72c804f03ea07fc0fd803f1a3600f401b83151d1a0394239808909760fbc1f9853500461b842674315853e10bc21892611d0d0a7e206840b1d1a10c47434057809e00fc68d8e792056015c644818102f2367471980fb27e9015e0218e59007e346c13c8e6100ae4dc40efc0431cb200fc68d82791cc216ec307860917a60c5432386391d1a19bc43b40578b7600fc68d80431cb208fc12082451caa3224738863f2471013e01f8d1b0086396413c85bb0c1e0ebc83581df009e099406f808f10a5013e0ef80431cb200fc68d82871d0616ec1318c89009e392c0c78e33012e0c8c029c36b02d9013e0ef823f008639641d7906b1caa00fc68d82791cc2013c028805300ae0e6c9718e6d05ae4c6c6ce41df808639641d7906b1caa00fc68d82791cc2077c12190811911077e0ef83af007e346c0218e59050e16ec304887510ee22049e0887b0bd63a4a0efc0431cb20ebc8358e55007e346c13c8e610b761834004805100aa2f4c332924d0c7218dc91c8c8904860a7c43e87830ede077c1b38e7906e6432c44043af8086) (ReplayFast.packedGroup 6 0x8a41ab82df0f662a3a16fc99913fa0d5c58d81130ab62b84055875f05c509de20f83b6849b1d7c40a41ef81d612f202fc09102d90176314843722710166359826e8003156402c81ef00b2000412687ad12261aec02e911b1201017635d9117115a017436585ad11e2131c35786ff006600bc39e878b0fca017c8ba84de80bf00c40178319111e1ac416f405d857a223a02dc53300b5016602c88fb22e624ca02cc559126201642ab88ca80b323ac35782770fd2217495e8886800309342ac84f30c56000449886ad117220543f6805904ee23aa02cc62b0ab224c445c88150fda1f4c40787f10d5a15fc016803311d610ec21a886d0bfe016202dc6d327950006279824d00020e2431588b9102a1f4c3e0885d0fda203c3f886ad0afe00b4019843b086a21b42ff8059257a220a02cc05900b6017c02e8033005e25bc270852d0d0a20043e491d3093e17942e843898f5a1ab431588b9102a1fb44788277806600bc19b40018ab2000436486cb127623fc13b88a88003156400088a907121acc47743898c5600c401985bf102a1fb42d3838911dd169e3158033006216fc40b87930df600c4017831910e62232000c559006223bc85d880f102e1fc43c98000871300cc017851d0a66137c26388fe80030cb42ac837f000242d449382ad0b4e0e22279c80b09e507be3d6893a800307b4000805b00ba00c401782e5065a07bc929888d0ee20aec35a879f064a0b7a439c2bd05bd202e2ab87ad11991bf619683a289e7232c2ac89310c5222e440b87930d5a13cc43c80330016500c49944f38ab224c44438031005e0d9417082bd114a481c499424d9242093448f802d006600bc2ac890509e60d5437e891b0ab61b3c463940111ae124421a87d50ec23f1237ec24d123e156437e88c7101623a4019802f203e136a405c24d123e13cc1aa803100661fa482b837110e51bf6126855b123d13ce126891f0ab2241437e891b09e6246431b865320c61c2c2ad93fb122223a434688c711ee500487e88d68dfb093448f8559120a1ae42ad86cf0e16418c46394010c12244446b93fb11d243f447b44f3849a247c2ac871f120910de88888b8849b0934482871b086d093612689190e3210de48d87ad1241093640584f30dfa093446b843706d2272c439486d805a00cc9d846fd90161f3c3e087e911722444490886d005e0f3437e88f712361e5447444f3901613ca21bc02d0066123c2598437118d202e318862f10e630d446344f3806613cc42f885d22261fa445c89111016246c49083cd11ee1aa4474480b90da1bf449044f38e0a1abc474424d91d20934463862f116e00c4019802f0d5e1c1442e87e90f1a138434482e11109093640589190caa00cc005824d0c6241ec439424d91d21abc40589190caa00cc0059079044e22dc0168031005e1c1442f885d10ae1dec3f484bf049a138419b88730d1223dc83e9033278e13ca45cc03100661ab42df48b786ce221245ac5791925202e38c871d123624149528920801f003c4054445801e1112459c00f23bd1bf600786fc8cff003c33f48b1801e25f2457c00f23e922ae007938e914f003c9e448a3801e50b2450c00f220d128e00784a28a53003c294489f801e2c6244ec00f2599226600792c290b3003c42c4897801e45da44ac00f20e5224e007910e856f003c15b4425801e1092448c00f2165134e00784d28057003c0154089801e022201ec3f9007922061358233046205b22eac69b0d2e1a442ea487fa68a1c2a234c37708d113f636984fc90b7033c14e45e78592179a2dac62b27cd1276358849c89ff027427f42778db209da2bdc48f0af50b1e2da82c68d531aa48f542b18b9e0ac2428c6b710b517b61ab8850885303949c940db87f2036a050c429014101e61c28078840b08142f640118aee004243ec6d914090fd62bc83f490f70e0c5ad47ef8c6a1fba412c3831049001602080048c0315dc300487786fe0aa40fa828c90eb08b4a124871845a4d22225c6ff089521ae1ae930a90b70afc52548538d6e48ca428c6b526191ede01987b6905318949eb4825845a20a240cc2ff2329204e50e8abb136e2e545b547e3a4324f523eec361236d0c5e18b830f020a49b23e1c6b7207d1e26007816b0c26109c85c47838e3a25022fbc04d009213342fb46519d16117c74646438332065468d462d809a011c79d8d4508be3cd227fc00f047613fa240c48108f61872130c26104a609fa2edc5012391053e0a79353060604ac098850d253114be007906089f7454c06384c10976026432b852e89f3382467e81ad1b291316017802d18b50a6615291ff051a424c39d41db9652077435a862d057e08a41ab81db2032204c4078817097e1df419f81750499076e0ed8b29166647941ab8229057e077435a862d10be217442b877b0f1a12fc12682e102ea0cfa0edc357165213145988a4516c218dc328867705321b9c0ed44c586ae2ca40ee86b9222e28fc27c84c50da22cac2f28b37165d131615f87010d6a16ac087886b0de61a84262873d0d961b345958b1b0cba13ec2ed44f986ae2ca40ee869905761a4c27c8b37148a21ac88b84bf24de480227ccb29166613e45988b6108a228fc937923489f31ad434c82bb0d261bd418c849c868b0d1432186390aae2ccc3c48b2e868b0b2c3c18b3309f20d1459747898e3a)) (q (ReplayFast.packedGroup 6 0x19ac9e9477b8f5a274a397c1690312418c59b85cf139a27bc917872f04922cdc35c855903121dec0b489cd0e16182492a838110d628da3bdca0320ca2c7a0c4c1690d721f24831913d166e173c3fb8a0b155a22e45748b270452480405581130f621ebc3d9877b0f1a1d7c9d9885121fe06223fbd0630fee1eb450747f78d7215643e49063227a0bc43d68ab103b62d441ab92010156044c3d887af0f661f443f4875f215e1fda19bc4c7279e0cda46bc7ad12b11b7e15f83570dbd233e1148a2a919b1f2435c913d0b9e0bc44a348cb830205fc6e348c9895e12a404448b78d661adc5074057a5a2015c12082471985015e02b8cb68c07430c70442b9857232a478b81811b7d0ae6301817d057122d62c8858f2025223e4b68a8c8f931ae42ac8375111e1c2c46487c912f6183c1a5869f0d3218343f882ab116a14ba441ccd51bfe05ec78e47c986ea1ae4385860924aa418c89e85cf0f92274c53e8ab1152a41944bb47c98d720dd418a85cf0e16182492a9063116e0ddc44189650f92270a464c375074a03b4463c1c5117b056c37d48bb9fae37fc26b8fe491731dc41b18a0a8b7316e43b848b7866a221a45ad2db0de645348ec802a883f107c4b848ad8d0229e455146818d0229cc24a8a6e911f156444748a9835e389a452c8a50cde19ac77448a59d7619a475f488f86ea0e8c1d386b90e164ba40708620911b19ac7d5488793e626440ed8a94910b05a455f488382d22ac41bb8a5a90fb294c1bb8aa88fe3183c3048b6e8d971b2c7f085891e311b2e2c285911e390aa642a81eb05520a3a2e5c69923490bc643c888302d20bc436885cb280229f22e5c5cf0cb6177436886b9057e0d5c90084bf23221fc2178c87d057e220c17888b515d90bc659b888510f2221c44187ad111a48043d7878d0fd20d5c35c8aeb0c7a1b2c57086d305e228c42e59204911b179487b46cb8f862b52178d2010f5e1e643c687e9097e0d5c35c919115d618f483185c505e21bdc2e5c51d15aa044ca11921709b50bc646886cb06320e341cc852f05e207b4a0a41cd839a172a2eec6d10bb9220e44188878f5a2b9a441c8830f5a2b22441c879110621f2442c7ad15e1220e90087af0f1a1fa425f8357057e1ae444186d323221eb4575863d15aa044c42894230632074c37b85cb0a3a0ee426d48838d72445c90087af0f5612fc1ab82bf0b9e1eb45188ae10d9a22144418aec910b158c1ec905115a9220e35c865d0da246442ee8aea90fb05a43d68a7c90f3173c3d6898090e70e3437d486d8ace159457f48459e223bdc16b8dbe902f205c2c785911fe5205e793858b1e490b3e0138029059d20560bd8ccc902305040a48e1a901f38cc0c98d3090173ca4741818b1db91fde3e18187160e47f45a047f18f5a2baa3f7ca21057a27123edca27057a274a142c28522a618723e9c55b14f91f26832855b14611e7e7aa8faf05ae37da301c6031bed1dc63b889ac8f1312dc25a88988ee3458c8b7856f13361dc44d487ad0e3e26aa3b8c77121e6269a3b8c9950ee21eb44d54771a2de15e44c283d9240e257c090856f13361b342b0852309ee1fdc3ec88450fde44621bec37d10f91a161dc83bf0b962d422dbc5e520310e166ff82d71eb50dbe4da881113010d16468892f0932243a15ccdbf02fe3192158c71f14a505a63fa8169056226443fa836d046e0dec8d2834521cd0ac61b6836e840b0c0415c41698ab61fd41b68169040a418c5754205840a044c0b4855b0ab21fd41b682b122862d445b592c10b9e1ae43858b69135a183c24c80ab06c6491c63188271bf50ae61bd9170856305a4158836d24210ac61b690e50ab20b243fa91430e3e2da20b4c5b70ab6156410287f5021e0db408982b915ce0ac44c08169070a1a4c34c82cb24c637321c2c98106c607742db81bf070a08ec0f48b9526363bd21c2d24706a2153c6ff42b18ab61fd42ac82b915ce0c042e78af30e3e2bc41bd82b085730db415c836fa34a1a4c1b742b9877e081483281130b6e156c2ac87f506da26941c292c10c6e26dc80f84db0fd61fa488987d1101245e495189af130e435415c848f1332159492243858fea15644d282050226156c087836d136a126434286b9070a1a64165903524c607a46fc8e0d1ba2209c1698c671bda05fc6e080ef0c411a164da871f136d0e163fa836d0ab22694102810f0d721c2c30792af06a225942a886a10d821b4c4cc85650242150a102c38506da1fd41028a18870b1fd45b187f5070a4b1c38f8a1c870b0e1434284990afe19941b69063085e1fd44ac8a0f01560efc35984350f9e1f043f49101204a016426c8a1d142627f435c86d107d640d425c866b09c51a163fa89f2870b1fd414bc55b13b905a62db856106da156c11f904701721fd41b181dd052e07a491e88d1115605a408d903715a90a5e1b682cb234901e632e8237070a07fc920807925ae025c14b462b810a46e22ffc71d1431176638d8b488ba3088c11082648b7f02542ec45a781c24d2a250c66f01ba12822cdc5ad07b21f6a279c60d0c26111c04a939a809f08dc9208385009e1e2226fc5af0d761a8224fc2150b3510ee11b837b052510de36886bb0de9107e1b189cc87130db44e64205846e18dc87441f983f24472006c043001a0812171c0ab0fa21dec816843485bf27f415f85cf1332) (q (ReplayFast.packedGroup 6 0x1b34171878b10a10b8e380873d0b5616b43b88389135d076e0ed826f8f5a0cfc114824b03120cb418c835505c6270c42882bf04dd0b8e19f824b0e020624384800b06aa173c16182e30da20e2445b82f113fa283c26386cd0e7d0ce63d791b685e30b0c17884c709b10bc65a090650ab62b82171c33f0586092c380818907320e34196832f0632002c17188510f221e4c3f6855905be1adc26386cd0f861e3c34542e3845227f45b18a130e020b8c4f38663231a02f42b2876285c7158c2cd82968497173c125833f065a15642ad82e313aa0ce44f542e38d72156c2ac833f04520624384836d06aa173c21e82f124021ec43d68887164a1264171443d865a0cfc1bb87ad147d10d66d48e9d02f632521c4c6b907110cfe0c4836d067e1a0a1c4c5dd234240f432d8f6886b711f4303433f8f5a06241b689d3065a0c64005818906da0d5454e87db10a61e443f687c30ab22aa2178c2f113a90b463379180858f164470b418782ea05c46df40598342392a005c00b03120db41638059280e2a5202cc2d104520164005818906aa059c0c390210eb212fc19f82bf0f5a27ca0c3c00b0ab2061a168c00b05a10cf60b381bf06790b1e0c486d306b501662ac80590ab6002c1788375280e2b52126c7ad15a90736024804b0619061e3d68b2480b31eb44f9800b8ab613c430f84f1030e156c12686d303122cdc2e786b9039a40d4288800b08f228642e78b37031209342ad818709e21b4c35c81cd206a14440058479077e126405584350f9e1f0402c83eb1425002e2bf84b90016126405583bf086a138c3e7866b2315002e2bf84b9077e002c1c489e301561c0411484911566338432480b90e1202520e6c18709e215fc2ad824d0da606241b68b370b9e1ae42d7863d0b8a498c26693cd039a4814163851d26de4454011842b07721f8c05c90330aaa12e42b0860b13c6124421e460b893210f60558435193231a43e8816f08791446278824d03120db41aa8b371392144423c8a0e8a2308a43808a0b0c662784857864d08361f3425f87330d0e0dd4a038a0e89e306241aa818709e20afc288824c8b270afc288c22902260dba278c6d30d7213c408981870a22156c126818906da2cdc2c981870afe156c0c4836d05e20dd4a038a7c8b27044c2bf9065155a126455884790aee12e454185671c2d14460c3857f0ab61b4c0c4836d166e173c35c85af0c7a171493184cd279a073490282c70a3a14449b7911500464ee41dc88a32066136c2b08501115a12e43f48d991b5a20240c58592830f156c12686d303120db459b85cf0d72061c2ac8a73138e2a8c4b680ab022616bc31e85c524c613349e681cd058e4dbc01193b9017240cc34090f4830f15640c345e584520aee15f8a8e84df1e2c25f8a8e830f06240c3855b13b209342f2862704521c043698355166e1ae430589ff0b561acc1df800b279a0aec35a83eb206628040b0943904dd1ad64ec89df28321934829460b899a06240c3855b0da60db42e786b90c7a171426f81cd280a28220c3c113057e0934114855b03120d540b38a8f0f661d7c0c380ab05e20dd4a038ae68bcb156c12686d303120db459b85cf0d72280c5719065169e16bc31e85c5279a0734a028b5e89e30eec97b86f689b3044c35b86b921061bcc18c851d27b10dbe0df8167262e2a3a167c113037e059c98b91b6849b156c1b785cf049a1eb44d2424d83120dbc36982cf0d7240d40ed88790226173c3b883bf0016498c1aa8b37049a13641ba9407136913660c486b9077e002c931835b1c0509361df84991c1a12e41f584790aea40cc4d78e0f02c201642c4824d03050dbe35c911a866f470ca1142cf8ab621e431e86d30b8a16bc0ed818906da2cdc2e786b90ab213349e681cd240a5014163851d222a4dbc1dc801d00461f8c81988a30ac2044c26d87eb0fd21f4440482cf06de4912167c99f1052260a0e6c2cf26de0f2c0e641db8b9e235a0c4c5cf0d721c2c304818903b60cdc9fd8958866f15640c488cd0b9e418c3b881db12920efc3598b3712a625344a583150a3e131c26c894306461f9436685e50fc22544278895883b7076c0c482d18b9e092e3d6899083b7076c2e7906303121dc435a86b90ab22334385860b227a0efc08986df0e5e0cdc34482bd09c21fac88990bb05a2092c88b86cf12c91cbe2ac8189119a173c83187710e0205a439743378dbe044c35c8559031223342e790630ee20efc0ed86b50b561c2c305913d02d21cbc1ac824b0d821b3c19b89988e5f25ac4bb90fd0d9e50044b446df82261ae42ac8189119a173c8318771077e1c2c3058609227a1b4c9fd903524c637e41ac816912ed076e2e7906303121dc435c8559119a1c2c305913d13160efc0ed8169111d076e4c581130ee21ad42d58701057e0d640ed824ba06a498c6fc41db8d821b4c19b89928313062412581dd0f921ae42ac913d05e2418c39792010dbe1ec436791132176076a397c7c90312092c35c8559227a0bc483281690d071eb454a424b8d7244f4125861f8f5a2772125c72f02d2062435c85590f921c2c30f913d166e02ac3bd835d0d06282489b86cf077e5004a0c824a8d071ae40c481690e5e02ac38587c90ef60d7430f86090932092c1df89f324aa0e0419cc86b1379092e11484350f9e1f343ea87c1097e1df419c824b0d06) (ReplayFast.packedGroup 6 0x1e4e3d6856f0a7d181e3c9866b0c0d098e05a8263012922d672188b5031a062c689472f83b625444a189470e5d225644a837292d309749ba495f882a130a49ec93d1149254e005855e92a319bc0ed494b9ab619ac6c149498cde35524a3c18d031619bc68b49438cde25020edc1db128606340c58d0a928734dc0cf8e3a8ee7038c3b949419c8e35040cf8ea2927b062c74749398f2619b43034933914a1f24499816f0cd6386249ac1a11ae115ee97a857b0cd63042499cebb1bc605bc78447c99e7a1f22488c9111dbe062c74249319e4a391c0d08ea2925733640bd8e049147228c4958c5f02fe3772451cf01194606046dc46858d0a228c68e492b82f605f465e472b8c1e1caa48dc29325d21caa48bd14f0aa923f648b88fc922b24544958db28cf3246c33c817118bd24ae0bd8c9e924f3b54700817519ad248e0b7817b193108f611e802a91231a7434d8890924339347a181a31d51247e47882d905aa3d1a345c0410d15228e0cb8d86810f021c451491d808a01047224545810201f42a248a381061512288c8a3032e062c75e447d82ba0cca097c511025e11f46458d9e923719e46d14919992205ec6d24917a70a335c0bd8e00922b05bc0b88c6e92273a545c390a5170205bc5c24911831e065471a4297a5fe0a5a485cfab1ab606b472f425f8042079a128c25104be1872482cdfb02de3b3a480c60d239923fe304942e91fb3c7c6e48181196123ee0849442881f372465881751d510fce20783f284a7094c8da48f782ea32aa0f4cf890cc20e2ca1841cb839607a2479c661052123c67a48f8305ae3772477c661231923b67328faf05de3dba475c60d27b523a676c8ff5034e35c2278c4f1036500de01b8db51b760b4c6de48e791d2239c6fd82d71ead23a647382d505a6374a16dc2db1eb921164229147036244a469a48e79ea637bc16c8fb091c70114021803f1aa1237e0178033005a319a345c0450d15237646e818f0316397246eceb7032a388a46bc1951c112336466818b03223a4a466ce35032e3bba45ccd471c9a06ac795443d85d20bbc77d4013887a004a3f0c7e11a8122460858890916f068474d48b59a52064c71544378336341a009c013086e347c0d58e1e915b0b9c71c48a39c460644730488f831606540cb8edc87fb0ff47d283f91f510ff620183fd1f3d086e025821b011122164428e4f05b2399201bc03705aa0b5c77a488585aa0b5c72848799e123aec0c58e5e90d721ac75b81ab1c4521ae0d2819f1cb91fde2c488b48ec71fdc3b1401585be0052420ce31032a3b6a414c4790c151f363e681b29013326466c81a518a11fde3fb818d031633c23fbcd8b033e33d221ec437087a06640ca8d068fcb19a473147e39ab619a46af40cd998a19a466040cb819a34dc0658ca28fc3391c0d68f3a8fb7064c0cb8d5c8fab370c3348dc88f9f011c06f80888f9b17aca1047c99e1219a478647939bce19a46f1478f9a6e38ec0d68f0a819b034c0668c4a8efb1df44a0478b8e321c740d9477d8e3224e23bdcdc31b5a063467f4137827e04da3b1ccf31b3e064c6c4473f8472456c148473d8cde3f8a399c04d08160222397cd2d0dbf064c71746b584861dc2345c03f1a291a1e06780d518911a160cd81931d251a0e0cd81931b391a060c98c88826f050c09b8e488c9304e40a38d9a8c6734140458c6e8c4f19bc674461f83661c8c534460b8cca108a303c66f1c31177632091148b9f446415692e88b8b32b40bc8ea4841717141058215040e3dc2105c5c51ece082c7c245c58412085c1098f6c8b6f0b5416c8f508b3715fc2114563841e4e5a288c12f02fe2102278c64f0932125456344e38cd638d2270c66b1a65136669d8e9b033e38fa23ec17702f2316a097d133025d10f67148e9d0326349a21bc437034a063c0d08d08886f004c0c6818b1a21014601d80510316064468d403b886e014401d44379a3e387c0d68ea6858f16241634389989633dc0ba8d20867f47041d543398cc21c42191c22d062b16bc320861c801f011c007425584aa0b8e0e581e285bf050c0a381491b750a5e30b8611090d09be04b809d0525092e94c92be80a30634028400b8f5a002a0edcd211d2e064c71141899b32370c0c98cfe801706241b683550b9e1ae413782e3052e1adc08981db0016156c4bb8a7d0c4e41940558ab10c7a15645548e0b093248ea005c18906da076c0058a9c83b7156400582df052e0b8c13781db03120d5435c83230672092c5ac86c9098e0afc38081130d6e16b418a873d16a21e2c3f2863d2846156c0e98ae70d0a138219cc32304520b8c14b82bf022606241aa836e86470b8c2638297057e1c0408986b703b6173c4d2851f1c161f942ad887906461b0484143238e7a11ac2d68771086e26ba18ac5ab057e1c0436493810b6d0a5e2e7818906da0c544e989c3052e25642ac886b14110bc6263832285c706241b68a950b9e0c544c88a3f0ab6156456a886b164909be59b826f062a299a137cb37110a2cdc50c8b3700162d1c59b818906aa076c1b691cf165e09bc1258b7284df131c35b870123c60ce2125c6d12105076e0058b3706320cfc0ed87ad04de092c50c426f966e076c3d68b2e849721443c887ed168e15643e18b5e83b70cfc0c48709065a0c6400585cf049609bc0ed87ad12ca266415f86b7098e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf40c291630c1614dc02380f90c15061601e838f280e061429b860a830b00f41c7839d030a14042a78012830b00f41c792bb030909ce139827d0c390eb6332803d082a4a0c2ad803d0cca10549768479030b182c3c180f98a72225a029c1a71a7900f601e86650af61054029800b0a92156c3154053807a15ec0c283ad0c22014c305854f2189014e20a86950d361a3c29c86f50abe153c197851b00a603e21d6c6110d1e1404862860b222e4d420c2c3ad0cca00f42bd8b0313fa40cc4e08184875b00f434a869b0d3a1a3c280902685630ac4535429b8932278210bced919b205d4702421190d6277a105c1b305922b32101cfbf1c220b5c7b1405180a234ac0c98e2c80a306340c58d148077014401d880f032e10da09fc55b06e503de20e914e812305bc3a7405388f2129c3c18088807b014c3328415007a4da42618b3b0ab620a2029c09101ee27fc01e936913ce040402980be81ef024401e905926d21d544c140db8e3e2aea056c17511490246048803d26d21d542a789e6812300f444687e526d21d540cb87c880a70244029403d8a7200f43bb803d015a036c280888d01ee1f8c1c881b11f3a19a47cb40f78cd619bc4a581b107223fda06dc7e5007a02b406c80db0fc6153c0cf88a481b700f405680d90cd619bc2a787da81b31f9444680d9121619a44c840d98cde261a056c53901ed00f629c853709ca13842808503015a254c1dd86650f924a04262842f089a10fc22491151e5a036406580db1e1a36e47858f071e0a34dc1d6846307b644ec3e287bd078604442f9803c81b7138c3358f371e62351c4c280db0f721d2486040d98f9219944d6800f08ee116c06c8f0d1e0e3c1423683ad01b61f143de912f1de2094c0e540d98406131427180d50cd6372479b8f312276044401e40ad92a6199429b851125021384281850107761394217844d0892445446f80ad07fa036414d80cb09fa084409f820b1f5a066c6af420b8416085a09fc13f028a376a10bc0450e6a01b43de87cb07bd08467d1819b1aad082e10882170416422c7a3429b8cca26b423b84fd050a0ea206ccfa7033606746ac88cd1f2902b646f91150a06140429c85370dc619941aa84e501b219ac33388fb1292247c4a883f9075a18cc3a087390536081c10680ad0e861d143df883907820f0c35985bd0f82217438287210ace3d948458f808e7318cc1d683f9008a03643db90df0e721cd443387430f7a02b41e182430d6616f43e0885d0e0a06fc390474181b2036c01e87c505361d04056463399de066c62a40ad815a05ec3194951a012066c6bc491f935a003c23b845b040600f448f4949827e051427e8df4923f4024142819d1fd523ee808819b033a35fc4668ff0807b011401e48cd935a11dc14243df875a49e41ef451189c214041dd888d13ce066c0ce897d252e39f44a4894a89c31b4c33284e10a2223343e4451189c21b4c3328511119b254c2a78921089a26b423b809708da10a41a3851b0d2223ea288c4e10fca065c2a7888c89c3199427087c90a2219ac0ed89fd123d144646689fd12d9138e3358cb089c314dc33289e70a22138c0c5819309c226b407289fd08ee130c447844d0509138e332851109c6063433589508a23076c4fe851092a323344fe8d1c8fcb1f944a849ff81ce1d524fec475135927be2f381b293cf1f2445288790322140444649e3914e0c424d5cee7031e3fd218bc69f062d1ca639493a6802b04fc00a405182c201422cdc6650b35158e0a0856290b7081c42d4297852e26aa324c15303e5029609f864880bb017405247a3845a1e8a24fc0dd093d171e35885c693c32c142498ae693bf355468581a11a4127661a183a88d4f1a9c53646f9a3f21be468581951a6d13f6378853909fa0be491049d5a56648824e4c9c91f35095e04a825693934edc78149c1882a26f607784c0935f1a34a0549ad81ca2c224d5c6170c2212224d4cc73048638da4d3cca904863bda12bc25720dd1e0e3c1890e911b426c446901693371824307828e933300bc89f4995a08246b41a74993946a2a9a4c8c66f21361f8c0d68e62930f06b44a547938f2645ba4c2cf431a8e118c79b49218d0e19ac342c68527792336466892089c7138c71147db9b063a3c0cf8ee88f1f3f642188cd68e9f05ec3a746878fb61e3a065c68701951f6e3ed93951cc1246648c817102de3182491c8f70cde19e247bc8f71b5a248c75148f791ee248c0b88c6891ef23dc6e148a391fa19ac451418983121f840bd8984923f14449d548f1923e23c24c2cc85032631424c1c97d0f9125464a88e5e92fb03340bd860692f719a43378f9292df0b2c015492b92563c92477c955240e23ba49cc939002525061c1801292730e3c39742578c8e095c30e46798cf236da499c7c9114a24cc0b78938923f247c6ed82d31b9506160c28b9e8d0f03643434891808e4a5c047889084d736cc0c08c9e838f191c135400d838e003236fc94112de063436f496f9a5a062c68b4935926a38bc69681ab1db124d64b789351a2d25be0d2819f1cfd25b66a38ea9033e39324b5caa7127b1c7c560461f8f162944332861e90f31f24452818b10f21f9633787e490f31f2443c866b1279189e0b9816f1c010336066866b0c4d25463358e8e8c3f1c7c30f4947871e004a2ddd2070cc216ea4a1c47b04e9) (ReplayFast.packedGroup 6 0x353a482c9051e3122b64568e3c8e9b364c3a68e2694f3364c0bd8c7c94e705c466946b3994e1acc7804a6f9b4a05cc6dd45b78b6e373c1698dea94d33b3c6fd817519a129862f4824325b1297e0bb8db894a305e46554a4f82e605fc64c466794563eca0c2c1850ccd27864f0817302fa36b24f0cea302ee370a313c9e10c4d29360898a92902b205478a4a4b9d8237a40b78f0e948b33ec0b78d24824b047408d83bb024928d6202852c946310342604a2b9bfa0b5c7ac42ed85da2222513cfe509da39e2509ced31bfe05d466a42fb81d20bec9474a0b9bba32f40ba8eb48bb317645a5472186c21c82502ca1f0e362872501c1811fc927462bf842302d22afc38f8ac292af25d44ab89d092eb0d8c1ac836712e92806500836906ce2562416c2b707450f2635d83c889df13a42778e768bff17fc50f4795904e25a433e4511a4ca14442a285a88d8b2bbc3ca46b78d921b145ba435b87b20d6a2fcc8610d6229742fc882c866f1adc1b183369403287c1b189b88ecf197414945ab85661d9a19bc5ab03ba0cda495c92b0cd2337a4abc35906ba255a1f2c65b07ca4f7a0fbc1f726e527fe56582dd145127f65878afb05ba28e24f8c2bf13e127ee7ee8fdb09d639ca4fcd0af136d27c60898c5893db236c3118a5c93d32c3438c8b0e88971b3422549e78caa51424f1c6e50dce3ee24e0c4c724e1246648c89c093c327840b981771b9127866d9817d1d51189e76a86271e3d277e9958bec93b70d8431186af0e0910d637783a8870b0e147da4187886a061c654816f18c927066dd8ca502ea3a624d8c1130c0d232e6738e1702f63cea441c883119632bc0be8c6c847722943e481710199074611d82cb03a126b675e8cc302ea37924d1cff50cde3e6a3c7c78f1fc5267634c86f493271ad47c349919d9637dc0ba8cce930f331c6f481751d81098e4c382630175261e22b8256815b181c05680cc930b183430984212705202e74d81a31c7d016602c880a92fb13ac2748e4492db23ec74e81af1c3d07360e689e292a708741994951814a04dc6e2494d928e36fa4a5c02f005a318a466c22103c5149646685249293021403e84c08bd3318c2f48cb29263362c0d08d9e9083210449845259596149456e451f9292149428f89f8929327a429189f0928f33d40d28d9e901f203c7528f270342392249cc939128e3a040cf8d72928f06840d28d188fef1fdc4a348399072247c0d08d1a91af163c46b4323864608b488247f78fee242a4a3c7f71e7e161479c494593721c6c4db46b5956a3d5435a8cce90d721ac69c47db8fb63c9c3ed8ea5034a350a49ccd2f1db606ac7184673a2a619cc13a4839834a247a02cc83900b1247e6ba8edd033e3a0a189c6d50dee1a4c18948e5827a050c0a48d908a5710a4011852a9137226c09088e48bf7247c0c785fa923f3b740cc8d30907320e44478e33033a38a2485c58b0b063cea47dc1a30352390246bc58b1d452336291851f15a121ae74c81a51e212106420818f031639fa420ced9032a38ba41cc18f03163a0a414c18d0316343a407d1d710811f6e3ed8edb031a35ca3f1c5911dc91f6e0c781991a5d1f563418d028f9708c49f94681995e1a0462947c59aea3a0c0c98f2887430dec15291a50742099448088ff064627ea3e0cb3f0ad22c123dec7bd06ce0da44a647bf93260d841b389c68f7b268c1b18a0685fb1b5417e476f9f1e1dbc4ed435f86be1ef41b2910a86bf281c4e3835f12991ef64d18357154d1ee609e81491c7904e60a281391cd5016602c8ea68f6f1ea41d347739a9a39540c98ef8883f48bc20f45bd8b7a193a3acc663064514460759264830b0614288474f92ca0ddc4bb4749a3ba28da3a2ca9d1636291c16e8b488e8704ec72447418d5e1ab435889ec843308dc1bd82188963104420683b6895712ac25888988e7329345bf473586560ca4044472186d22512359c2431de91a269f68b1b0a46147c598446b898e11aa333c18516bd18ce04292b0845f08bc01545fd9c123eec16b8f608be735140d58e4a8b7b427c597457b85ba2cba28dcedd1c1205d466e423d847a371c65781751d4d14465788491161913f66738e1702ea3b9a11ec23d1b6205c4636423d82f605bc64e410b82162d5411e835289f72cc438d8b3289c7039427d44e18ca649ca253c6570ced11e67128d2303263a6223bc8d71b3911b620a867c88b7011c026848481f314dc29c80f908b60adc02385f7073a153c024894688b71eb407c85390a6e00f44978896886f269c78143fd8c1a184c33d4387887e19ea07cc7ad0016157c1c380f887bf00844ce40f981f2254a1edc2bd10a50f0e1ba922481f3002c01e83550a3a2df459786af01f20dac5778a19136a479442e87e90f1a136c26e83b90d120b840e982490c7e46fa07cc03d0da62afc0b38b2f00162df41aa8aef143203e40dc83c1857e060c3ac8761097e218c2fe40f9857e002c5be83550a3a03e41d483190de2214c2e387910c521fb45b484db07724f0a07cc00b16fa0e3407c89b10de903e61ba8a5d152e215a01ec03d01f21a54308838f0e22043a1d6c21f233d0a6e38f8ae681f303e414d8709007a0e7428083ad0a9e153413a8938858f453c13a429b81f20eec01e800b071e4aec1ce83ad117e036c16387d484fb011c3b941858536278424a8ac881f3)) (q (ReplayFast.packedGroup 6 0x156c3838187117e053c551834111ee1644498434195fe12e2153c147054e18841ca80ef01c20cea153c14725ee153c09782a7166e0dca153c14725ee153c489854d2499051e1538341028e16bc9218383027e0e8a2d7c341028e13862bc925b10490d060a38579054e437427089bd0aee49f41a0931b015a193c2018ec714de05d45768cca8b1f1b943748fbc89c3051c32982a70af2163c1d184e10eee4d6433b458f8706051a293c5bf1502149453444038c9e2c5c201451f889e4bca270c65309c2197c1b94341828e2b1c0a38579054e093c56642a79582051a0c2c64f083e2a043758926828f0a9c0c2814706824aac55a4341a1ba20342fa42a7830a0a9c1a0851f16ae490a28fc2a7030a0d044e544bb9ace39bc0cf8eca8683039c0e2807121ba47043ca81230b86113c31d8021003e024c97988af04ce16bc0f342a7854e18dca2482a70c6e061486e80ef0ab612ea19ec19f189d0a9e2a78185028e0a9c2df833d0e420d04534851f01c21d5454085258dd2149a28fc721141629a406e85bf0426252c332851f255600fc2c38a81080a460228fccfb189a05d46924341867a0a9c2a78185028e1534390877702b62a048e08721141616fc37481b3128a281453081eb05c616bc870433d9cb60a9e0c2839106e6153415342818c661dda0c2c54f030a15d40a38281025e0cf421183710ab614fc45f8055154614942c789890156316a19ec1470502246409781850aea0d041b9855b075214fc1ba80550dd206cc4c485250a3e163c055833d149a316a1a0c12f06e20d04252855e868318ec615428186821e8c14081228f470d040a387a3075611b623683728f470a041a0c185068212944f388268683061432a865f075649cc1b941858a9e0612140cab3075506160a382810682108c2ad84b9030a23da1a0c28106821d0e22784b886830a041d5814706820dc4236c7090ab61c1c05c802300424dbc49981d88683108c140c3a90756051c3a1854d0cfa1e8c31b855b0e0e18cc2368633123215342be801500aa1ba40d9858f06fe19e448986650cae0a1430e80cb05020d0420382eb22b2143494e47a3922649341b9474387561d0c3cac1f106e2048a3a1c3ab13961a6e1b9855b0f290a9e31d8657054e261c3d1448b89161ee40b9817d1b450cfe26b913a828f452498d869b16120eac0a3833f0236047401380250e8618ac383870926de08ec0ec474380fa021431b84ba828f1a6c2af4139828e04e43a18f12841b084c1068f4e945733440b88ece8d371a6c406c55b08451a6e8a0857d0d36416498d811b023a0eec2ad83ab004e03f404283731456203435f8a9e963306fc26c4b099612108ca1980669613156c08d8775023928ae1f7857d0a2e1a54a0744998e3e146447384990b1628aa4b5c72112d62642583c9390b1624d2582c03d0f2528c607684408b8b28c42e2817f02e6326a580d27b12920cca4b5cb010c3e1e2c1bb896a960328dc1bb91c7157927463a4887d0e3e27441bb8a6a95ff11d40094aed8dce1ba4776817519d92b96108866f12692b8e056874894df02b4537433f86e20cfc3bc4acda3820e44477470d874e0e043868f41235a02ec947868f13be44f43904acb81ce1882563c38307452b061c183a8956b22fc551860714df193c525ca4b0dd229ba559c37108452ac600f811a930f0c8c42a45bf8b7e261a556c377139925ee4bd8fe30cd63e32555d2130c8a1cec04a4a359c1205ec794449b880a43e451a445f88be126a236c46d0a912a9e372840e9547036c5774779a0c61de254bcccd1d9205d46f94a4b9be21b946fa4905920a292a476d05922920eec08e8085109113c627888e685f70bec4768e6f05d63dca3c1c783125d073e0e7823c828b4ba40a24957992e36ac0bd8ea080ab255c02a47e38b22163c67281710fc5245638c8738881f2454207469b8d221a5c34d9262897719f433b865509752a5636984170a2d29e60bd8cea94e723dc2c5859100a929be3738e1c94bf29b4535871b14a52786307912a930b336c7cc82431ebd25d66cb816f1c59073e2c4858300a903a607481ce8b7f16fc0bc81811b4916fe6308177192109ae135817702f231ba17dc8ed05d20b9c72b41cf85f64e0a0e4c1cf0391019e08e811b00fa019a075c0eb0b7d212626685130a2a1b7442449519b2237541778dea920b29bc0be939c902b20546f945b99fd23d6c7eb80570b71161e0a481411bf9081e10982068b03161c2c080548fff00fc8c041378a26145436e83ee814b029409b461782f636522ebc617130916ae93285ab2509101e4828ca084d31a343488514828b08b40a2826888070b2458f413d81ca101a09bc13712a204f46c542df85be1ffc80a84031ffd110e229844304fe175c73a495792ae31ac0b88dae92af05ec0b78c9a920b241462e81711b4124160bd816f1919081e1038eae8f73297c74b43ff93c2241216fc40507fd05168ff90930519005600a82df02891c864ab89750e41051e0a387b894633c6c5398ed093fb29e471f496793fa2a2a409c813203e221a24cc8e706c60d6424c896692374a4448d440788e628c20a2cf13028205146e243ff87fe101c8034a8f87f610047fe47ff88021024801449b880a126c3ff8a34950b010401f8d0e95073c5c765816f1bed2a067688cd302ea37f253ec043007e) (ReplayFast.packedGroup 6 0x1f6c372862712d2197c1d447e3954e01522a6c54d110516ae55d8af3243a26da18bc37b06d616ac18b47d7842a46223e6c42727c51e8e2d4854f05bd1e567e684611acd1a7601c869c8eeb187c11e41cb8b5215bc2b581ca85bf24cc3ba862712d2103a0e5c54f0df60b7c19692b7014a1e8c3ca91c50e921ee43e5838d072604bc1ff848b26e2085454288b50066072a3e5c18726e2004a3dcc627081e0e349b8891111711e8e2a781630f2b24cc3ba83990c4d1dd6334893307fe25a447b4743901606440cb8e268e2309e41d4470d95e6124c58743ad80b20eb44b6888f1c51100e02c896d111e067420147099c6632240b88e4a8b63153c82c811d023601f400f80fd018e16c485e838f23791c1e56191b714d51bd657989f9161d15360ce81b10a991bae2b785a88a9b153469d469d8f8a4a5c30c447788ee371a34ac0ab18d51a3e4f992eb14391a260ce896c8bf7084c8c4405380a617ec0d4819d0362347a2fdc0530bf63a9c0d28d4480a71a2434780531d391a3e0c8819b1a4d1a262fd8f288cbf4dc432f928b002519de5bf93ad1665187e9b885c50075186651a8cdc8c2300e42a891f68b8b04c43ba81328b631cbc0b145af82c220e22c8c57f0d110eb60c888fa87430b0c98a431786d60e82168c53727d50aa634b831684170dac3e541f78cba07da102c2590759072e06e82d082bb072c1544155933621c2018c36b04090036018800c8297082c568871b15a500e62c880390295043e078810e8297052c033410f882a227a007c15d001d00e601c86110d2a165c0aa40398072043c2cc85918d2a18440aa43b5810a0472087c5a90ade043a14bc5a30ea903e629980f8829745440a5815b0b8a406c308814b22a2171434a85b10d1e47043aa80e10dea445c1ca918c829745441dd82970b5e171430f869d02960a5e308917b021d052e8a885c50cee16bc34a868f0dea45442e2854f0b220e641da829702950ed6308861911220ed4844828e82971a54308814b0af91a761dd91508cef03e42a78590822b135c08a461f83e2484c09145c5a2a200e634a86110072043a2ddc557241916be2a789128b23277c9958bd702ee2eba2bbc07300de130a02fc10100bd153667a81811891149e4db84e181562bca25cd2e9094d11ee23d865508ea09d433d449988ea12e21c3c639070e187223cc405151d11b630f8a3687f311242af4051916a10041fc80511e650a863c282a086571c6c561406786561a742a780670c3243621b6c36d05d20b9c63b8e2102e238e21b6c40305d632e477e81711d610cae2a78067217a11b4033836d0656108a236c54f2456019a151c40505450cae195854f217a019a0cac46d0342065474c446d9c7a063c71244039c8231fc0b88e2887bb1f5c7614341808a01044ba891c8657019c1b6854d1062157a15ac479056a34e40cf8e3c856b06340c58d0c828f03bc83b413f857a171a086c3410b5e22dc71f40e99e220bac77e40db8042005c00f8233115d023e33583dc80cf023c06d8a31021a0ad40748067028e0eec195855b023a4bdc31583a5027e0e0c45f432b81b604340478a31028e108c97b8383074909ae0c286e91f6d061637386e51f6504fe2e28fdf0fc6235c2c58a50821b036c82c808f07320e3c1ce80e9056a0dcc08e811b0776007c156855b0c56004c13c90ed061a219445f89d1102d03a68a480db811e03a48e0839701da0f9c2a780db1122051c15a937520de46b401085bb1019036e2a780e9011e03b43aa839d073e0e5c8e090dd0b7e051c15a80db0af225549039067137a25ac3468527030a418c2ad870b04d61f340f5849881b716fc8e090dd0846418c2ad81eb0bea0614293826b117e036c33488131c2903a6047813f054e0434074832b0af21d0c2bb82b526ea156c29f87211fbe27ba195c08f027e0a9c08680e9056a20349ba42b5854a023a074c2b526ea048c2ad863907fe1c844ef80e90ca622fc27d8a050b222072086c08f027e0434153c54f025d04fe04782a506e604fc2ad8968827f023c15283730732153c48c855b028e0a9c2bb85790a7e12e409f42a7828e023c15283730a9e1c242ad854d071e061c48988bf15460aac13a82a711ee16444a342a7917e12e44af85750d1201520a3c2ad011d04fe02a852511ed023e153814715964bdc15381470a9e023c7a0832b210202ec837801f232a04fc2ad87210e1a2c6445f432b86561384153432b828e023c7a082a70656153411684030ab6191405a82670042088443f4403884608b431d932524990cae1b88423054e0dc40f8867c811f100c153808f0af2496c36d857706fe051c195854f074e1c441b986110e0e4de40094403811e0a9c2bc925b283a15dc1bf854f074e0dc40f8853f1266100c3ed408f854e153c04781230cee0dfc23683a68cef0a9c047837f0ced1a6e5228d3a8cef1a6c1d3408f811e0dfc55983a68cbf44b494b828c811f0a9c1bf867d0b86024c0478a0c8c67389c0c98d248b5f06540c78e2686833c5c737818b1d950a9e0a392f7054e0d042bc8577028e153c2d790dd0c420e541cd927d137a3d0436d8711015a23fc20f8403150116be33c85af11ee19bc29f840300a916be9038b008683051c2a782a706824704310839b01de4bdc211855b20c61de405681d886830a9c2a7814725ee244c0978423071a))) (q (q (ReplayFast.packedGroup 6 0x6ec3a8831d2611077e051864f095212bc0af873511da2bbc525415f8c9e2cbc53386a925522862051cb2f15e21334247905b0da61a9442f815f0fa24a7c58685b516d21aec26f86f705f221fa02ec7190002165c05281df15e6123c02e8b0f0836193405186e10d522aec50e92b510be21841b383d50fb21d7c23284670336069c0c140a3966229ac05187091585028e5358af3161e106c598854d0c46123c3548abb143a217c42e8367057a1f443c682e10dea16d421c81d306d608c45b580a3277609b418a405d8002165c05281df0e32133425484af084e40c43ab805d0dc2086c95a851507be4ee42388101024e0dfc44b826f005501760b0893716622bcc2a68a6b062e217442b88610f1a12fc3af87dd15862aec50e836700ba0af42d58b6b05c20dac85481d304d90c5e5988af323da276c05d83171585077e02d840d20b613340af929f097a07bc54c807f01ca077c82c812b20e221fc012812f0aaa014c35d81e711d60dec1b9415f80b6103482d84cd095e40c4239852f230e41c443b88c8814b155c052413f8aaa454c01d40f185720ffc44140a58002165c0af80a5027e0dfc078805322a64dc40728555080612f426a872c81e30dfc3ab845101e204040968b21010a2a641d440f18dfe03c425e9183010a1f8c83a868507a61b941aa8b3115e62c3c3278b4916ea47b4317841b0ad21adc1ad40f181e2039437c87e3011e1a12165c0e5230504fe4af8335027e22ac459861f06d60e34354880d1232217c3ba80550fa2019437486f4827f432409f8081010a460c83a86850fc61b945878b4914d615a40908abb1b3904fe54c84bd1e82251a052d2090002057c2cb813f0b2e0b2c040808507ee104420681310c4e1bec0528b4d0812121c30f838d025d10263ab918311be1a143458729071a0e641b986f9019608fc3eb42cb83de2a6425e807d0192039409887e30d0e00ec9dc907507960fb405288df0d162d343948373047e1a1420487d6827f25542a98551219205ac2d480810962460c37d868509fe14a418c82cb12d204fc343496987260e641a545a9953212f437d80e506321a1c342813f8cd62bc45338a1915de18bc1b3813e82bf00042cb8899095e12a40af873507b60dfc1d48aa507490f6e18083790d522804459885d10c205843f4875f0b561c642d4415f8002165c44c84a907b6057c4afc5bd128624542d8cb311586127c53543db86321aa442e87e90f1a16c438c88db166229ac1b383da82bf057c4aac37b1165057e86489472292057c44b4899895e12a444c494793b20eaa4a1cb1b168e291c54e870993b643bc3ee40db8c3e1dd48988708807300e406d40eb807203aa1c3c039070d24c601c93f8888700e422142638072098a339c0390ce5247601c93d0922700e453b425180720942488c039288509ce01c827284af00e412b48fb807247da46bc03913a922e601c9378916f00e44a148af80724fc2129c03904a51cfe01c873e850b00e4142424b8072092a279c03909e5053e01c814e84c300e4130448180721202448c039215520c601c883089c700e4271430380720c0a415c039105509d601c8274911f00e49e6487f8072488243cc039245921c601c908490cb00e493148398072434a413c0392889027e01c809e903b00e493f47cb80724f123dcc0392499167601c859c812b00e404a41098072042213fc03904fd142601c85088f4700e494c430780720c1a386c039252d1bce01c929a876700e41d9461d80721872350c0390d4107e60fc88a08dd742c421c46c594722b249998a8a84370b141bc87350dc20ea41878311024e086a354c9ed0d4b2bc495e8a188b8b05ec62945b18c9e16a659786c5168d153635286af166100062ab8000893f0ddca23448b865a0a941d441cb80721954307861b039500063758000890f187c0298403026604c400f807d018d11ee9b885c488570dac1808317217900a601180290856134a1ffc1af13f90f4e2a682b880034fa400041cb88f6121a000c5a9039615b42b585b10a9e00045be8ac515ea19dc588816709263b921dccb7d16fe29b45bb8a1f154217ac18d8df4868308dc9ee8352839716a42d881cb077215ac2b6800106820ee4311871916621c345878ac315e610cc85889da8683193c8ea8b2f15e22afc5a3862f06c2466c3544001839616c4313856b26fa153c90487a30e921bec00092b70d761f2c1e883d3071a008c040939f025d000601c86fb0dc61bcc0a786d1014a0d043e587b900020e4c1c683ff093e122a2d8c5a90a9e15b40b185b105bd205e38c8af2902704bc9b8869a81734a1405c40bb936e0da45bf40b9a6e202e405d803b003e01f4096480b80aa1ba448c458f8b1e278c7fd4185830a09ac7f345c58b8a004a3eacaf516da26e450f90651665072e9f481ca8dbf0b9409090c91c95197e361880a86b70d6c42f42c78faa4e82071c03901c60b1a0e5c1cb0cbe1b7c32790590b52153c2b7856b165e2d1c0b185210b7a0dfc407457b947a15ec548480da0b2047408d914900fa007c26a9031018e00ea36fc65f03961b7c2d4480b8c96429a3f1c7e32752066c0cb8d188fc73a4479f46dfa0b2153c2b7856d10f21b7c386871926fe2bd236fc6df04f6210232fc1cb0c4f4bdc37d41cb83961e8c375864f0b52153c0b1862706fe16f2313c7e326e2) (ReplayFast.packedGroup 6 0xee402e89d707fe25e41e98a7115c20f6c36786db15ba28a41bb9235282e2b621ffcae107d70e0c0fc43dba0ce2b821e9cae1075a0f4c56d856f21950f4e1e9871915b90f4e3d68ae0877b0864a24915310710eb61d68adf15ae2b8438d83b98f5a2b721d6cae100162b743fa8a7113fe0d6e005806707150c5e2d686c91382212a18ac81f109a20843ce881b0d560c6c0f784e7107508ce29b80f90a7220b2117c233045d06460c88dc719ea069c6cf41918322340c0c68db08323066c0c88cf283ef13b42758fc2810f021c0fb838b05f3165405b423b8cc645f20fbc0b70b2a021c05c87030476155c1ed80b9010e02dc11d85570b42165428e80bb05f24b549af8511062a0624342866903ed0c562a280972306229c1bf8a2527fa413217cc0b9010e02dc2a2859505f205440968025003e13542699257229e0dfc02942f986fe0162137c7431da639e40c58f1c810f02e405b826f0aae165417c808722de10ac1bd847d11660e940b083550a9a188c38288610ebe1c642d542f9816e08ec2ab859522de14740fbc1f7165d0a1610e880684df08ec05b80b90b2a45bc2de89430e3216c211dc0b70b424fa20fbcb4715e207dc50c40b9816e14ec29e80b9065a086e44b8b4283ef131c06fc6af28564af205cc0b70b2a02e429e853b06f6225c45983a7086a0ea43788610817302dc05c8703062a086c1ba853d0a76168444b81f70cba0a1444991ff01be08ea10dc315043602dc29991c90b2a02e48d385a1128609bc02c92d50d3a155c2b482f90cb6143c386892a84df02dc2ca853d0a7614cc2d0889703ee224c8d381f723921b4413793b91242197418b426fa39200ec06187cf077609ba18bc28701864ddc2f14315843602dc2ca80b9234e14cc51b8abf165e127c5a342f995f61abc36240b9816e14f429d88970aae1c0c10d80b70a6616842ca91c90176104c9fe80b905f247143e487e5032e223217cc5330b4216543d6904d0bba0be2137c23d0cf223dc337826e85f30be44468741146e0c543828857157e12fc3ee43158c5e18a457442f98e82250c2b486c484df2c342b48b46817309bc05c428586e60e9a05cc0b90d7602dc2ca87030176104c1dd837307560cbc88a85c90c12183c83581e305220f7c05e88128173086c05b85330b4216543d687030176104c8e4837307564b2405c826f8e061c8205cc70306e609bc05c85b884df09bc4bf870510ae12fc14287c9032e1f9211dc23b05c34b544c14285946e46dc032426f8d5e1ab459442258d260c3a02cc0590d120eb210dc0b70a7a14ec2d0867e84171094802802a83f3272c3dc9153142107be3638a8682bf053c37b413f95ea205c57841278af6193a06dc2bf02264c6205bc559000102964fd84ef144d0006000859722de016a02ec71915b5016e02e80b7099a016c000859701b61b8428a92b5081a029425b81f9043602ea052c40d0b2e155c05284bd1532039409380bb07de0dfc96990d106e5049e1368379128e4a2c14640a596fa1034093859711da2dfc257842720660fac23888c90eae2ddc05285eb11f9036e02e80b7099a016c5bf80010b2e29b439c80db027e12dc4768a1f0636057c2aa88b31156175c1c6891882bf0b2c10c413f8002165c02e805b016e036c39c8a6d16fe155c94f88ed143e0c6c09f9071025622cc455801f071a170c48c413f899a144c09f840d059612f47a0826e81b72dfc256903307d62df45bb88ed0bd6036c8cb83b881b7144c2398684816f01745a5805b0cee2dfc0008597016e2ccc50f880d1542371470d8bbf178606744f88e0706f22b1205bc67716962dfc5368b33143e203455082bd177e2f0c62c405b80021e2402e85570002165c06d920900b6103482d84cd016e4a7c25e81ef153221fc838812b00fe1aec2aa802503ce23ac3ea40dba41201745a585570002165c536812111322c4494f85690262036c725875720ea089205dd3b900510176000805d02be12cc3c484cd096a12dc2cb848f0a9a0a1401488490aaa07e482c841922a6175c02a812f06aa02ec88f80530c5e0e34382891910ae1ba425f8706817704bc459820b071a246437480bb16610a16000805d02be12cc3c4854d095a165c2478553059608649dc81f9223e0a144b341f9899a12b425a86e1256a14541f7812703f10a1631781610f722fa4382885f10ae1f4425f90ad0e9e25dc8e5896481772bcc31780bb0a4e1bac8f6415f82be000402e84b5096e1cd484e426d913a438a112cc8902f636720afc15f0002017425984ad0b2e089497b8285256e09b417082f9090e0e3445542f985961f8c3728684850b4adc3ba87570596220c3f1838d0d1e1f1423b8113147e2c6c09086df0332346a112c22504da0a1430f880d10150b8613689670ad2291c58d82dd15390a1686482cb04df1f8c3748d6484db2d242b48b0e844b08944068774844b1d5c86482cb0fc635943748b4914d616c4090820b0a4e32220efc28b0509057e02e8789000101762ab805c816f416c26680a320610296093821b0e6a22541b983a904a60c2411240a3820241c48ca918680bb0294000859700ba028c0ef8af1161a106c327862f165e24a4496848f02be1b8447686a914322bbc95a885f10ba0d9c20687d10f1a12f40f78a99086610e407283bd015626d41808abf02ce02dc1e088510332)) (q (ReplayFast.packedGroup 6 0x246c1f380ed01ce032486e91c1094605341e9800b060e1aec1e780270dfa46ca183c5010a0e1b4c371814f0f46235c43f83070b7e1efc1728a7d129629a450585871502101487544d38f5a0f4a260c16b002d012602480b6897b169405b44b780162b0a259c5ff14110c3e186916b061d12c66758a031c3512ae36c8067111108ce11980f90a6e14e400d92d30149123629980b688b705dc78e41e18d1a0782126ce9d02ee36fa0a5cad502961eb456887190e3e0934569414b82962cdc567424d8ab207ba0a5c14b0cb22b520a5c24d029510f63cc8764883313342b585550b420ff20fac32d06f210f40fa81c301da0e8c20c920883eb0bf421e883f065a07d41f380490df510f61bc832d074a482407c82fd26be4902208c11309b510269b1935f09aa495a128c37b054a0a64386832283971674252825103961caa00bc0170961099e00b826687d7005c2044001802e0002119c017046508be00b822e8417005c105421b802e086a05dc0170175016e00b805a8173005c05c40b7802e02da136c01704d9021e00b80868053005c014410f802e043a1d8c01709550d1600b87348217005c0854313802e225215bc017119108ee00b84fe8163005c05840e9802e22ca052c0170cfd024600b88b08113005c4554073802e2282038c017113d01be00b935a80d7005c44e404d802e2162025c017112d012600b8892808f005c15b4031802e134a015c0170055007600b80888037005c2974019803210f40744019915a390200bc01700e201bc00e81c5008e0124035837b0025005e00e804b0036005c0058782802f006400b816d008e01c4037801d038a00c200dc01d00ce006a00ec04d003a006c03585950ab20fac189809080d7153c00d404d8ade006a018c049128100762cc801b8062007400d845b00e201bc0238049038a00ec4fa8757096d00c600e801b08b601340378017047602d44fa80310b4a12da018c01b08b6011c02485a50075007600d804d008e0fd40268049068a144c481801b003a116c2d28345009a011c02487e312fa13a4275819b1a29007600d804d00920d14289804b091a240c2b2890e8037013402483450a26012c038806f00e6006c0e284c1003a00c43fb88f4806315a42b288d4803b01bc039804b0036130403881c5009a01241a2851309de06fc47a806b11a9006e038806f0032005c02380490aae02d4287801b09ce00ea00dc55700e6012c03784bd0a1e146403588c1002e02d41a28019008e012400d85af096600747198c8902da02ac43787f1006100761a2804d008e06ac1d8401b80de146428780170aae02d41a2804d008e01241c880a5003605e4644819f18a5006e28c850f00de0e5c00e801b002e006402580730aae12f403588d906f605b4773866f1d7901ae1a2804d0032005c023804900d610442768d7d033e06ac7718515096514662878073009601bc2ab84bd009a01241a285130032005c02388c311a623e420884931b02067c0d58ee7228a14561bd816c8a1f013402483450a2645bc287451186a20e549ee43eb80961df44974345868a01c403985490bee15021a2c5570a220d143008792868b01c400c8119068a006400b8049008e00ec0b6833507d601bc05a804b096e15643be8064868b011c1f5804b00e201bc02680730986151c242860106890fae1f585f70f2623421f5c04b07d6116c2d0857687d714442fb801700de02d4025807100e612f41f58540868b01cc025806f097a01240238017016a00649a7834503110fae02480470076006400b816d066a012c4fa8189096e01941f5849311c1144603780712675143e4708569120513be02680491e6a392c79f862d2219139e08c84b78032005c0b6804700921a04163888302f60d0c96744b59e7e29e470d43cb832e34f2148c54f0e5102460248047007615ac0378017003a01cc2ca855713ea0f2c05a8763116a015404884d711364562025c047055a012c32b8a63052112ce02680491fde3a0c2768ff88963041c4b7816c891b011c026845b091a15da257cabd0953285c1ab89b28903066c67d41cb9f1e072a17cc2f914361564033916f14390be617c865914390be60d987230a324462133c59905f107a63308383104a08b41528875090207a4133449f8352068c737443b8cc610ea247cedd07223a9a04ac0950141121e070844088fb1cfc0634471926224420c8c03b20b20642233cea71da605f40bf8db1193a4164232c70d007510d63d6843380ce45ba215c00b07a5109608091b2883b10140a4873688334da407c905481a3170c01c801f01a1104e23a84e287c31b4c37b902307c10c8e13288ff12020c8a01cc5c302464a0428f863b007107de0fb8fc08823194468d44098386070404442518c72107432a9141012a094496e4313865a012402583128807198c32e8e7487ff1b5c2f143eb8a661e4a1edc7f707a706cc16481ee8773452c45c40018b32165400043ad83de14cc59843158f4604ca0f7cb2503de2a343d687f51646019c865878b163d07be4f58b2522c60c5458f941d14762c4c1bb8315163e507451d812107d6262c90087af0f321eb40f781b2862b1eb418a83ad06ee28ea18ac1b3057e1c04833916322de481c36086d7162628ec58e85ad0bd60c54425857915f10eb60d9866506b6179a02ec05d15be15641d6405d95c2) (q (ReplayFast.packedGroup 6 0x9e46a442db854a0ab409d839d05b6108c596835f0e4624f425742db854a0e741cf87ad124a4694169c693133909ae1ce82ad02760b4c1358a0906ee2cb44e342d394322cb4556426b8e3e1c7417c800b0f5a287a107c20902760e74156820f05aa09ac5968169096509ae104820f05aa0ab409d826b0f5a0be41bb89c70e3e2732135c209041e0b541bb89d2841f0b941ce820f084a48fc85e837704c5083e1ce82a504120504174839f072e0bec2f782791a1e0894728820f04d603cc63e85b30f4a158c3738e7a84d70694713426382760ab48b1887d0e92096638e871f096e2b1212bc69710d10826104814d049b04ec80d4225854a2152104c397073e0e741048207049a0e5c1cf8deb04e204ec1ce80ed0eaa381c374825704b24f741a5822484b3019c0d985831c11095e831800b211607ca126c397073e0e741048207027603b412b8d91049a1d54831800b1b36422c3748d8d05a60be212bc397073e0e74104820702760ba4126800b00ce06bc6f9424d827603b43aa8271073a0e7c1cb822506964f741568b2d084508961528720841337a46fb82e91b25081e4a882071bae0bac6ca420785d20b9c6c741f385f2062e2db879e82ff1a34112417d84ce4e3209dc559027505e60bc8e791da606847e84179893e22a47654173835e06c4687413b854a0e7409d8721165a280209dc0ed052e0e7415282ad073e0e5c37d81850c9e0be409d85a520d205e496d817282f341a41ef8173962a05ca09dc1c1023a0a941ce839f072e42f4390813b0aae490a0b9c8e70cd20b6a09dc99104ce168c8b68a130df62a040d4826b1576369a08dc11b06c212a208dc97106d22af2088c3b50825035e36980f90ded032623a859f21ba138a059c4252056506a053c101103101ee2dd81f280df01bc03d8197033631fc3868d1080f71f143868cdc80df3ca47208ca9035a1c3469e402d9f7606b46b14027805a4c6c01683d304ae009c6d4802d07a632540c08ecb073601bc07088c680df009c64a802d1b520604765839b07a622f4013806f005a36a464a81811d960e6c12680c921ba459c1e9406f87a600b400590dd2382416491f814d236607140378110805b009c1e986e31d3a06f40dd802d20b236a40c3817d005e1c345418d2700a600fc06485db08f64adc09881330fb6108422a808300fa009400f8ed704c602cc26b8401212a3adc10390fa805b3a740dd81bd0dc601640098e290e1a32540c3802d02fe3b2c97b83dd014e01ec1fb841307762104202880e814f084c107820911ba3ab49118eb080f70104847812100c60eec407402780f60d040c3879b02f2009c97b8f10804f0d0403d8187060e1e6c00981791952029c83f83d30dc605cc086818b005a390402081670276009c77b820f01ae426421b918881af004c89182790711029e06a80d71e063c94339849908ea113407140279c8204ec654802d0026061c1dd880f08be009c06a80a71e06488c12c836d12b9009e83f804100c61394276811d02363c8c04280272699117e10982091e06488c77e418b830e1a4c34c886482f3062c0b88c7e82e705e40b98ca887130db4511434180f60f4c005821720b248fc0a691b3038a044626880e1022221a210bd0dd0dc60e240708441038a18843aa8341026a146c209821708be01042458c651992336c0178177080a26441ce8cbf0426037423c899889170104016817902ea035c4c88e071bd60e742028ddf21d6084c23cc12100c5117e6ca817518fd0e2619e817507124c6c6ca4389833e4c6c67e433d867a31fa03dc07b07a6095e8e090dd159602c437d407b8e1a0e24029801302fa03240988133150611ec041807d004a007c059842108ae01ec12b43898f3619240094341834636540ba870d18fd0c1e3cd805908820384126c91f042308440d381a31a21084669381ad1c51080e08981ee82bf0d0443e40c98192004c28087db02220f4c0af800b0406063c0cc8cf303de157c26b84551a51080e00580130a021f6c4a681ef09ae157c22a8e9f034a34fa0afc0c907a6044400985010fb61434101894d02be07bc2af84d708aa3c82101c20302de063467e420381920f4c08880130a021f6c2868da90406057e35c815e840707bc2af84d708aa3b5a0bec24d02e605f46d4414f90d6063c0cc8d2282230324097806709a6061c00580130a0204441b9848b10f9044611b83530d26053c9ee40c9a38243741e986e30da6002c18380f907360e7437b86bb0422142c1f384a301ce07bc26984e50abe10bc064811102262822088ce071b5e069468040c983de032408881491b4a33e40d28dea819303241018389275e069475c845f1d75080e06484a709362024101852d07f63b840d28d7a840700b406488030f4e139c10984db064e11e41fd93550405139e76281751bdd136e4008213121a437a253c217093719bc24d421187a6002c183839b0da603e420b839d0dc6139449c85170abe23942178211089a129c0a34211842224d457280dd09350c1e1e9800b21ba470426981ef060e157c26d80e7159602c422a89951272139c27784eb10f913be55b8fc889b7134c26d86210eaa139c4c884eb10fa4f741a644eba7ba4b12273c00b09cd136e00584d301da136c273c7bf20821ef226dc9910dfa42f443e430787a6002c86e91c107ce128c07380ed0abe) (ReplayFast.packedGroup 6 0x40426f92ab04d101ce00e80ef000241a41cd80ed00e602d60c0897a80e7024c00e81c3073601cc7a0838b0167108c831855b03b1024e00e81c300e6019a047c32d023101ce196839b00fe046200ec07f0006000407681c5003a111439983f7081a4d5c2bf9069073601cc0c08559237605548e2407391be0e6c16d897b00e6024c0d881af1ade35ac6a98d0f011e0cb4212409391be0e6c1ca8d6720da3f347e990431f9e37dc3ca803f042a0c82039c2db09623e446ff8fe91ada08540a187fe80070004834839b072a03b438680e1049e025c0598323040207140eb866306520cb41a2902b056e05b42ac85530aae15b414b87210906000c205867d027e253c821878f1176023c0d78e76800308740f5807300fe03b41e380930736039c5658395132a02d412a822110aa1c3414c82ff000205e2110c28d10460a3a10ec07300fe0e6c831821c812707ac5658557012502d697b8220812707ac0738395073603b49219371016a1cec0498292844347143038177114901ce0f58acb073603b433e8b5300e6490c11091f2843b07ac56580e70aba092412f80b483d703b40f583c70cf907ae03f81eb0736046203fc329050a01fc11091c1043a09261cd80ed049215749218aab01690a161cd822100fe03b414280f3045a4db2142c39b0652080210ec32f00fe0e6c1ca8285132a0872142c3331e820e6c1ca80ed0ba20a2414280fd04390a269c88720849307ac1cd80ed001644241998f412382174408e828904920f1c0568091083d0a26076828504930f1c05241eb81da0cac14483c706760e541cd817d06521de483181eb25ee4b64056824882fb05f41ad433ba40e0a24195832d0846070c1a7428986520a240398776851303b4144839506750cae144839b24520e540768323078e4c6c19d839e85130e6c9148329072a03b407081c5072e0c8c390811d051201cc195428981da0a2420f439f815a107a1cbc39f065a0e5a1cfc39b065203840e2839501da01cc4f085990e620bfc0bc439781c20d3e97b839b01da0a1650582971502023c493421d87360e54076807f0442470410e8329051a266c88c89f721020d3c142916d0cc215cc23e434f81da107c98d8289878e02b2142d08101da0f1c2cc836920b205e208cc201217a03b41ca83230666046414488ef00160f1c390944926360da2100c39501da080411b820f06660a241a7828c841f01fc1424201a7720f7c0768395041e188486e91c10eee03847a08119051a002c10090950da21d9c48881090d760f3c395855e841f0e54107856f22d9083e0768395078e0e5c191820f0ab21c821cbc395259627844a98730841f0f1c2ac906901da083c19785bd129e0e264d888da841f0f7c076839506462334199811905120fac1468201212a40a49b3891127be408c10780030e9219ac39e4289823203b41ca832306661eb400580e1038a0074965853b05120e248348807049e025c11b82e3056e05b4390800307c615b4826876f0ffa1ad43a4866b0cde0ebc4434389866603840e292cb01da0e5419187ad001642f439083c725ee0da2144c0e102320a2414187cb229e187208cc39501da0ccc4cd92e9069e038400e811907be093c1f2820082330ccc076839525d203840e292cb00160c8c4cd834f0e421eb41e38389283e007c08c438986660714965801d069e0e5407683e5210e009408cc11906d32b8c4c8434f81da0e5496d8201046e42f43b3824f01c20f9400e42318c9e01947e3415582aa08c41b48389069e039c9b6920d06f64b6c10f92f10792006a1a7c511069d0e2685e815501ce08c49b6839707110e767e3888d0c9d0e5e180815904420cca1c4c37b043d0da69b0815486a308c49ee8350830303340c08606869b27a4588415584ca2ce4118908b038e0dec0aa42c7a7421a0c6788197058d03f608b900d01fa0d320c8c55308e105be233819102de116a1abc26700cd073e03381ce869741a408b894686830354944940c865718dc445402d805a399a023c53b0a7a011c2d0867c85e32bd45998b4b05e22db20e6c34503990c1e1b5821e85f7152c01842ef81c600ea175c37f03f10b6e16d80cf07890b6e6a980d5189907de0fb8ff50b063fca0fbc58b0b0a3fe208fc11f03ed0b665278a2a85630f342554095813e0252135c3570bc904560a18114828f167c0a342638b4212f2126c53b016d087e1d180ed0749083e132899284131b8c48a41f38dfe17e20c2c359078103b615680ec82770cac56240ed872e0e7409d81f301da0614903846d00ce4e320c2c39f117a0932076c1f3027603b41cf8397030a002c16981c5029a4b140f0c6a7146d06160f9813b041204ec1ce842320c603b41cf8397038a1d54220814d20560784186870b227a486c84582790c560f4c03386a3030a13c417c41858e3e107c0c242098562299a0f9c1f302a609320f9c39d072e0e7c104820f03e6098c0c5821f054a467a131c397073e04ec07682f90eaa163a107c39f05a607ce1ce91a501da04ec0e2814d0eaa0a94104839d073e0e5c37d858f03e6418c1ce839f072e0be4390818b044a0bea0f9d0a303e5082610782e5073a0e7c1cb820906ee09ac7328425247e42f4131426b823e06ac17d82791ac10826107820904d60b6415282e5073a0e7c1bb82db20c605a4131923f2146221417781ab1e8a))))) (q (q (q (ReplayFast.packedGroup 6 0x3220b2c24f01b303b406c415f8cca04fa0adc5a3029f098c0a5856b015a155c0a78159a6e22ae406c414f8ad6052c05b92d5015a053c0c486690d09053e2a982751305052e056856b099a495c2aa82630c1a052c05b83bb08ca0bbc491414b8ad602b413180ed111a1f940d188a4815b13342b581430aae052c2aa842d27361e6c13180ed0159052e2ab86650ab213340a19257166a098c3cd848d027e19940a584930699052e33288f70e1a253c46d81130ef5050e2129351016d047e2b88870823321ac0a78ec3031a358a08ac11f1f8239b42748e6881eb065476193991e21036e4e480db0362067469b40db9aba066478540c9819226dc00582088193193c4c6897105ba2582050c00b0845027e196919680ff018410f405d86fe087a005c55908562cdc2bf80a100ba10bc0b480930016027c03f8abf136a0dc4831806715de28645b48b2f01760d641df901f02ce0f447668fd525aa37e204fc0930e3e027a059d31b1019027e02e80ab014205a455f835d04522cbc50c816705e501fe38f809280bb05a404f80b30ab6024c03f8a75138a418c1aa80c90fde288418d814b10a61e443f684cf22c6017203fc07f06e20d54049814b05ba03244dd895b057e044c114836f0ab20b22064d3bf06b501fe049906302960b7403f838102f902ce2ad855915ce052c04f8aeb0d7a02cc831921513ba0d542c98980816705a43e9409f82d2027c3e980a18ab2002c219409f8142156c05985590126002c1e9835b013d02ce31b82ad1b0902862ad85590142059c4ee835915ce06fc0a5811301b617b41ba81f9130102862ad8af10126156414d409f82960b7438f8a2c812b247405082fa8127156c2ac800b0366024c04a8371242a418c346806702d22a4c53d80bb155e06fc1e883bf013e2854561409f94f606cc54484910ace40041408f2e812b025400582f906c6019c0d9809302d22a4c53d80bb022641940df8165155e1d743ad863d0d7a4dbc3e887e907be41243e18a8920662a6a04ac00b012605a44b94093801602542ac81b3013e418c1b880670125027e005857f013e052c579835b05f228bc1ac82ce813f15fc04a87010016027c3b8898f136e0d6c4b182c322c626244cb86cd08d5027e00583710c8a027c0f48b30813f002c1b882f902260d6415f857f00ce19140b381bf06de036c0c182270c0a0dd43ae938d22c22daa04ac09500160d7417c855902ce09ac97081b2812b08a40a5835d00160be42ac82bf02260dbc0d94093a2de26da00dc2d10035023e12b8712810b198c04a408182ce036a03fc08514b201fc521808114aa002c1584085810a292438d8a570f5a296a03fca5b00fe296404787ad0e36295a03fc00b14ae020452a808f0aca296c32985230afe13940df806705da1c541c8807e811f2924042c08114aa296c329856f21e1020e3c980b68103296c0408a590e321eb452b40818016295c38f8559149101fe29f8f3e80f726ac79d406d8f8e025c214851280c305640004041819e17ea003c0ed02a6053462b802f02b231ec0ad8c87008231c409a8c79042601b464280dd00c215fc1338c890cde1ba400382d505ae31f463a807b00c5001e0ad814d190e056463d86e918f201b464280dd080a084c0a98c57005e04d419387a5000e437c0218c7680f70114021803f190631dc622885504c2093a030c15b029a056463d806d190a321c03d800b0a49001e0a68c7900da321406e815b190e10140ac8c7b0426054c62b802f008231c409a80850f421e943a590df008a00fc0038c83188a045412785a708fe0a0c640844300c101ee0ad814d190e01b4642840502b231ec63c821302a6315c09a858b0dd207bc2af8113085e0c9ca1f84a080db05340ad8c8702a6315c0208c71038201ec005806d0a9e32242c181ee80f705340e0815902b6321c0208c7118f61ba40d985830a9e3222039c665129101b626b855f08923202020c14d02a6010405e81a5033e0cf40368c5680c7101403185690fbd01060a6804102a6315c0398c89035201b463f407382b205340208c7b038231140ad8c8702a6315c0b08085082632140368c7f0a4a162c9ee92c50f5a057a036c39102ee31f2020c16102b2054c0d181a100e601ec076804119920e442df40418342056c0208cdb072201fa020c1a1029a054c0208c43067a0e440bb8c4c808306840b0814d02b2054c0ad80810722010463180c918d214942c5800b0f7a0d443df4041826a01b40208177197a032406e8cd080db10140bb80c919a101060bb802f008232f406482130dd2334403689990b16201409080f4810305840648cd90a4a162c10b407f82a6056c635817719a501ee66e815318da0e440bb8cd480e7020c04283ea802f08440d781b10352341a001cd530cde35a2000c00100f6000c1ca80ed09720e6c03f808f002d00762cf8776802f0d5c1cd839501da0c8c001807f002e0074049833307160004834839b072a03b403983df0ab223340404093856e1212040c721069a02046b3860308c63f2a040c721051a0bfc4a7817300ae37fc089895880e701fc199839b2055007603f833307160004834839b01da1ddc00e80b5016500763bc8422802f01fc0018001073603b400e8081038603bc049807304ca23fc480815509120f7c9dc89e507da0fbc0f386dd0c82027c440801710f2) (ReplayFast.packedGroup 6 0x3b4112887d06d609e41638845033a0b0a00cc0ed071e01648d88151073241d418681e100320b241038619102a05ec1748c8882a30e641c780ed058205440ab82ad03de0b5416482cf08ed0b56160815102ae0ab407681ef04f20b1c167c11305250b2618681e1040e00640ce817b00dd0b0e13c88551aca0b5c3b942c1855a028415dc3990df50ade15680a1073203e437d42b18532168c07c92aa855721f43a481e106ee096214dc1e102422d1c38e81c28533168c160404d89820132149c2811411013e0278838851b087c03083a681870aac061843a84cb09944e7428989b220a431942858aca4332140ca190e3a056a0dac1210aca06d2034cb4900d215fc21a8b4884eb06e4043426da32e0b348ca42698ade431a132c6590d9e10ca05dc0bb038509860d683ca811f23dc2c0823c8017002c047425f8016253a09dc00b0275078600581e084af002c1fc42558016297a0f8c00b03e109260058b4c848f002c502424580161c82121c00b1401090600585d88473002c4a2423580160d7a118c00b09f508b600586a68457002c189422180161efa10ec00b10d1086e0058aa0842f002c581421580162db2108c00b16b9082600589088403002c48341eb80162cca0f4c00b140d079e0058b6483b3002c53641d780162cf20e6c00b16fd070e0058b4a8383002c5bb419580162d120c4c00b14c906060058b0a82fb002c588417780162bd20b9c00b16f905b600589b882d3002c55e416580162dc20afc00b06e5056e0058a1e82b3002c2af4155801626ca0a7c00b0d7d050e96d83de827f00342de411f8f5a0032084c00b16ca15945a540d381a6042465f82411969042612382451e95034e7aa8f870486333a05dc00b024229b2056c58b01573bac70d817519d5029643687c0812b016c30e8911047208d40184093884e0252048c57527d501e611791ac80ef2bf457b8a7f05ba28ca038c00d0c9d016e012801f021200c2006c00d012601c48b7856f00b501c6006809316fe188c03881b905f20d9c52e88610ebe01dc0b0807880ef003417c80930c1601c40dc8b7f00ee2b0c0b38abb030901de048839100ed01e655d818280bb0dac02e4071801a024c3058267001a024c3328b7f0b36182c05b807100f20eb4008855704da0c0409f82f902c226dc5008a4080f3024c0438b7e80e30034049860b16fe02dc043800d01262dfc56183610b36182c1d685310a6a276c42e88570f1a12fc383821b0632214417c400d814a01c400587190cca003417286c7015a2d2c0908a1f0d560af418d894f0cee131c03c87970fe6211c17a84f50dda07b41ea85eb0bbd01e650f87e7099d01de13380e880bb02dc0768154801b002c0528665129e1c640068b7714da01dc86880a50e32002c50f8ac514da26e41b9826b0f5e1e34428831900b901de38c800b014a29b4006807916ed00360528719001629b403886650bd600345628379060226e455080770ad61b842ab812501d204fc94280ab18dd01de052800b0e3219dc5a58aa10cca253c50f86ab060226e41bc86c30bd601c426787eb0fda207c427915d0ba61bb458881ed063215b42ab830d01d204fc942905908121a52006c0a50e32002c53683350bd617340388665001a034c2b680bb0cee109c2b6855704c604fc178904d0f9a1d649fe870d00ee26e2069c56d06fe40cc37083e304c64ee43e6941b012e030c0e6400d814a1c6400583350c9617ac2d6893f127601c4332834d02ce00343d887af0f661f4440f88350f1a1d7c32f83d70aae287c5a6813f129e2a843128493083620bc42886710872060c18e831f01a64622006c00b014a19940388719069a059c3808335023e08ac50f8b4d0d560afc91281430ad6155c476813f129e2a84249814b033a060c3ae875b103e1e3490185d328461324265800c8297098c70b41438d56002c0528665069a17ac38c8b4b062e253a08fc00b014a1c6419a8a1f169a0aea08dc04b074d029632c80718e3e0f4a02dc4330c1500460528071016e050c008805b014a01c405680b7028603b482d82630cfa16f2052c05b00e202b42b584cd0aaa156413180b709e618343098b3501da19ec0528901023616f43698125023e0e5437d411f81da0da2052c56b099a15543098071016e03b492b80d90c360e44149405b80e215ac1be8559014a03a4044839100b502962b580710286416c1be855900b603b41318335015a018433e823080e3047c056807107760562038d2d500e214142b5811f06fa02b413185a3029e02940a5414f823e172c038c11f0a6214cc05684cd077605640a788fb111e0d2410f85a31e8201c41d34159866a15ac2ab84cd0aaa03a404482630b461834309838f06d60ff445780650479052e19a80650295053e2b58143023e1a4c1dd837d066a02b413185a3014a01948d2814b86862bbc23b40a58a6a14c4052411f8a6215ac26680bb02961b6489091a7166a0fbc9a889af023d052e0a58533015a16f20a5c5350a62098c05240118b46004206cc0e1049e245a064c1970c2d02b60a580ad0ad6155c13181590296032496a85a30a6a14c413180cd8096260a064c14b0192199405b9069015a18249fd82630ab2416c4a780ed071103260a580ad20b619942b58557029e48340ad80110a261564131855302be059406c80ed04fe0334448822d0156)) (q (ReplayFast.packedGroup 6 0x1bfc074914903de297408984c710ba2eac41e4029852607845af8b4700ca0a6c3668543165d00663d68018804303e41cd86fa803300a415580190037018410f82b10df500660f3801902fa159c0df823702e6006c08c83a904da008401a803d27d500860f3817302fa12542a5857d0da600f428b854f108204f4009401ba722153c78e401983ce06fc061803922aa05b400d80192722087c05f8117054e008200dc4270cc6030c11b83a9051e10ec13689870e1a013414d8575003501364d48e3a8073030c14981e703c21d540e2814d0122042414d81c30d9a150c0f54029865a087c08c83a905624822010cf1d0d96160c0878f1a801715a40e14005801643740768057043a085c0ac86910d2e00a426a80210de6001402d803900d6013202dc395053203b40a1404d848a284a002c005042e0a6410e869100ae0e5434b86f707a60084379800b09aa00a40ac90dd01da0134227845701ce01e41d984850aca159c052838100ed013603582450b062a02002c21d0042056410b8057000a013202bc057001743741c8839b056202240e28441029a085c10e81590d3e1a5c20b802100160c441e9805b0e1a01ec04780ad09f9023e2b287448113085c03e8089025a041410e408981121a5c10e408981c20ac41cd83910e26087420b83d300b7164449c4057842e008410e86910d2e092c14c81590842016c01480ed00ae022407780e700d605e458382348113188410f406b845e071a02bc0210d2e1a44125842101da1c34002806b11fe09140bc404d81c203dc34b86910099001638680e121ba01ec14b848701ee1824323863f08a6237c002402181120e440744005a1ba1a5c8b48021000a0dec074402180521a5c24180c507e207f4018400581c2071409a91c101da1884243941f014a008454b8005135a13f405581e501ba084c202918902be015a035c6970d221874035809480f7113404984e280b308743868159085e135410b807b00b244c49b1823d030e01540d4819d1b3e025c04785670aca11242958e9f067e255a04bc6970d220ee41e9407b82b20874021870d08421a5c348804d02b2182431c8647043a1a5c10b837502320e3438780a1082e0eec47b823d124616140848065133e20cc597404d85160252022c0091019010e22681de8013121c834928d003e03fc92b941e800b0024002807b050e013484b80c6800b01ec04c800903fe010c28e804d04f2496c0118097000a0a540a14005800a011467181571dc50266002879b009a496c04c91b3025601f48c1823c813300143cd804d24b6007c080941f047901ee021851d0012013492d8005014e0bfc40c8025003e040c1418287210e031ca0f83531f12039405b807b013221f42c6890a8133337476e81711e51010e02680050086026482c809b0a0611441f9409b808a384c022804d24b6338c0ba817b1dc6093c79a4099800a4164026925b0131010e026925b000a01143cd80430152026625a824f0155010e3cd900f1c26338c9a881751dc5002602280431ef6013492d8cbb02fe0574a0f80230132026c076899b1ed60a3c398929508060a547bb84591f023df4336800882bb057402181d082bb010c77f817f1eea013492d8cbb008a3dec002823702ba0a3c2018f77031e3acc08082cb24d63df494880b71efe16340ee415d808605fc7ba804d230a05720bfc37b008605fc0e8c04d24b632ec00281d128363aca0e8c04302e23bfa0bfc04d000a507c00f837f236505760c78eb282af41640ba8e12828719f437d839c809b001402290590e1a0134072847304c60f9c7098ce302f63cd2026c427201600140ab9033009a09e4112817f012e040423f820b25260ea2026c17f040a055c8198097000a04042138043008a3dec23f847307d2082c026823b02860744284827f04a617040ae422582fe08140ab9033012e001408084cd084e010c02280a7232a0c0c7bd847f08e60fa4105823b0286074413f82530b824b22102c1572066506c0024157800a08140ab420782320ea2102c17f000a081418582ff20b21c3410382f70e21081e8188691049608f2102c17f084e010c00290591bb20aa4386855519760bdc0bd8efe82ff00140bf815706f200140bf81570612001489880431bb21c34a0d8cbb02ea3aca0eec431118905fe002903306f6506a0abd0c90baa40c20a8c21502da07740ad40d78d260ea49ee80d70531046600c815081eb2aa4071c259157d01c61238a08803301c400c8399071e03b403390b703ea046413c81e10e1a038c307854f06a61a4c34c80d7062a0db407a411980e200641cc838f01da42dc0fa81e10a9e046400990590bb64f741a9860f0c2a09c4415840705ce061a071c8b701c50546152815e80e3006403886e300cd01c615687ad00e100668b782ad056e0e641c780ed02a20064050815726be0aea0abc6d500a60ee413c817e80330adc0a8801901da175486491c902621fdc818894882a3006415b8399071e03b40508059006a0c3496293dd040a4b5414982791aca0b1c42282d70b121dca01ac1e1053606fc725803502121c745a34019855a054415b8399071e03b400c812d0262487c08180532662028200cc151071e03b402c91b1003241d40ab806f0c320324720827904c1055e0a880ed071e0164050907500320e64149815705a64b120abc399071e) (ReplayFast.packedGroup 6 0x74024870d009a0024509405781da015c01080e1052e0184024870d009a002454085bf0b061ba40d985a50131015e070829700c901360af8391028d00860708297003a0184006841720620362002c01d0b46001200ec26700ce00740af8021004720740ac40218f5a00842be401d80ce43748e080ed00c2012402b8085026a1d4c00e80ef025a128c23a8153009a47bc25d80230e9a06ac0d08d24809b1eb41bf8a9501ea08b402681670242389a042c05700ce1eb4076804901ea059c75a866f1d9d008e1f381c501da4ba43d690dd271646b401180850ece15f41f7854b106d015e05f8053814e0562024c355048a0124054813101be186c309890101d60492024c11f049100960598025043a085c348869709aa012401d936307720f4c0e7805d00ad01263868059025d009605980250e1a04bc131815f006204c415782b300920032018c92302790096059803b00a600dc05b85570b4200940bd8156804b4d8c012801f00620b7c092417382be040c38e80f682c7154c06f410389a62aa41108a09057e06040b987af0f6a1e3443183d303de058c89c81d302062d420c0c2211412188c15f816703de044c4ed81850b8e215c0dc8319097e0f0c01e417f89a62aa20b9d1b704d6294c0b989a482f71234006416386ce508a055c0ab0af904fe098813f02c64b7a027c2e310aa04fa01cc04f007105e69f4803881eb199407a41758cca0aaa00cc665003100a6332802882e70bac01c4171a16e00e20b4c5cf0071011e023803882cb19941494163846600e20aec1cb0071055e20c803882ab0ef401c414ba82e00e20a3c1f9007104fe3988038827b272c01c41358cca051a099c387007104c61568038825b19944de412b843200e2093c913007104961fe803882374fcc01c410f876200e2082c6650be9040e3b6803881ff20c401c40fd94c600e207bd4330071038e9fb803881bf1ee401c40dda4ee00e2061d37b007102fe88c8038817b284401c40ad8cae00e2055c655007102a631d8038814f18e401c40a38c6a00e2050c665098502762528038813712b401c40998cfa00e204ac2ad0129025e0fa8010812b003401c40918446083a047c1af04c101d6131825680bb098c0f8404b8146432201cc04b00720b9402e8075011e1964093408f80ba01d4025826904bd01d6025807500ba1c8c0f7407b8b46019603086fa80971eb4032403980ba28dc01c804b277e097a01cc07b00ba00e45974065965e0176032808f00ea017450c8aef037e059c0c24065811e01d40328a3701220c0450c89b506ca479442e88610fd21d7c50c805d15de06fc3e18183168e058404b40658122023c032809500ba2d1c36681210a860a0204ac08f00ea017404a8a1915de06fc15e809702c2060c3ad87610f1a218c1bd8853231e0c6418389b4812f01742bf8163042d025604791e100e9024604780e300b9023e04787ad0c9d023e02e871b00e900e603a80390e2d0176047805c8097012c2d1920880970cb41bf804b0751023e32c807a80bb28640478b47098e01ec03a805d0c9e148406f872680bb024450c811300ea023c19a8065168e131c03d86af03ea28dc36682bd03e61fb426e851d012a01744da409580ea131c15e86cd03e61fe437f8631066e112c5b485ad2491024655f8a1915de01d4047807b02ce09d40c2408f81221b84047807b00ea15ac2ab812514322bbc57892bd10ae218425f875f012a26fc03d80750c9e0dfc70480970b46018470d86e91be5025e0a592bd10c21d7c42e87e906ce371c05b851d082210c40ea409580ea0d9c0fd806481270eac01b821e8123004403d408fa2e601ea044c30106d6094203dc4d316bd00e61c0803880f31eb4033407582e6458c03a817280ef4d7c05b407580ea481c0c44075832a0b940b98659042215941328659042205a43d6864f146e0654291817302ce0484366807509ee0f541bb866100ee055411488cf08d21ebc05e879907ea26840c081ed07b20ffc0b2407786ee0484412887b017a07b40db843d134101d62b2837702421fcc3fd902f0ed61e741d088cf036e26841138155017a07b415288f280d701d40358d6d03323f4203acf171a7606c478e406b833a50d202dc239134900de01b8383055a0dec1bf813e806f01ec044807700b60ab41c1838f072603b4149807920b204bc482827b0d3600dc035837f026100de01b8075031a0b5c6d340798112016c1c780ed00f1022602d838f01da09ec148807706fe432203dc0ed009702dc29e853b009501de02d838f01da01dc03c827b052101e613d828880ef0e3c076905900ee1234097815908ae111c13940778726210c82c86d300b60ab41c1838f01da09ec0518379060a0f7c8bf805f09be02742468293054e056444180772496428a03bc0370bd205ec24040759a960634755406b8726096c58a837f004a461c099405b854a0dec1224057816e0f6a026c1c30e3a2cfa01ec207043d00e63678338805300a41558001006a03e437d86d3099a000401a80f90a2e04641988061023a153c00981630e1a04f44914035a722087c07e8061054e45543db40018da6494416880f90a72087c000811a80531eb40f082ab05260af400c837700521c743118b3f02421b3401a85610d9a0af435886ff03de2974263885d00ea478c3d58b510bc22d6201acb3f0d62))) (q (q (ReplayFast.packedGroup 6 0x5400e89d302960dd40b091cb0f6a218c507913902b500762a783850b0a160c47387530ccd005601086e300060f7c00280172382007c00780f703c603cc122839101da41a4030801d002a17a4478886701aa08341504021800a003c00b8003003e03dc122837f07060dd40dc816104aa00848e587b30ed2008c0da88be8047008c00780170706090408181d68047001400780170006007c1bf8067084a437407693b9099a02643a98137013a0562010c00f002e0e0c09d817e803f003c0028017072243748e080ed000641a400f8753016202d200fc00f002e0e0c00f810303cd007e00b800f000a0e0c0b2837501ea48943d9876906fe08b4001842500c2003420b81b902c21c740da81c30a9e4e2200bc00501da000c0028557241a098c0079069072202d40bc400f800a0184076800f0562007c13186fb002d007e007815f02b22074001854f22da001486e800f02be007c09680f6803f000c002800f02be0564323854f056203b4030801f05ee040402f8191252202641f0800c803f000c00290dd0aa2153c00782b101da01849dc8137014a050a00bc00d0131003e03f8005800a003c1d38003000a003c00b801f054a091200fc06b27ea506c38680fb01e1003e001854f001d007608181e8801f00dc002800307be024c9d2801d001e007c2bf81bf013203f43ab811b048a2334359843500b5007e01b8003000a024c9d2801d001e026413183d2801f00dc001800501264e9400e832f01ee091404c87290596003c087401d80060014049811712421c344514005800600740108023002e007c002802b003a0034017801f071a008c01880f502ca1c741ba8355010207aa018cb050df500be002801f002e008c010801d000606fc015c10303d2003401581e70702012a015c203058d001600e800d003e0e3401181190042007400289830df6105407280430141007e011811900420074002801f004b17c43358cde803f005c0118021003a00140af823f00060094015801f03321714681401f8232036c06584c5003e32bc6a28dc7005e205404f800c805f00fc0458141042601041a0829d085e125c3bf88cb0e8e03043dd402b80460094001801d00120464006809f0751009600b80032836007401193f5020e00348b680af02e9008e131801d016e008c29e800c8047001400e802113060074115824d001900868a48002803f007c00485f2803f497c30c401d8006058c0af401582061c92002c00300be1c348d880150a9e1a1c3ab80050fc100560af800323621c3402f80150336064c00b86870aa61d5c746866f01bd005e2a78002802b000c8d8870d00be153c3438757002a065c0028d16802b00146c04009811e06740d88d088007000c0128267002a1584004815f0006005c82c801d04ba1c34397813c803b00540688017802a01742b0800902be04f42b0800902be005412e8003126500560018017025e057c00a8003004900562b08267002a007a00bd059000601241dd80b7003a005c144803b0026057c08c838d047e032c0ed82b5027203dc109872f00ea11bc45a868b00a200cc8c4401780060eec05b90590092005c2b080590e850076001801d002e1584012401d80060eec05b905900920a240af811901ee1cbc039811c802b00240018017002a1d8c03c8173043500560ac90cf0006015400481190cf2019c37180170196057c11f8647011a10fc22488df0a96007428583b700420b94196812912320054015821303920c9420388e30f4a423c3c2934707f6216c6bb402182be21cc0a2401d8012019c0af801d07721b3c40e857c803b000c004806702321aec00e87ad02ba15f200ec0210cf1005e0018017008a08f200bc009002e007200fc1190061005e133811902be000c00f813d002e248a00fc1bf0206082410081bd037604640af823f0006104c08883f70cf21f5c207401d84ce04640af8003003a05fc0b38e9701ee19ac754401d84ce04640af8003003a19e400f915301be0086335840e803f0464033892314e603743d680f901550076133815f002f2ac408e807d0046031a004c0030092002474d8f1d02ce099c0bf8017025e41641dd828902223f7a00bc0030092002474d81671e3a099c0bf80670e1a0a24049832d0bb601747ef4009800601240df8009025e1c340b7869b04ce063408181e90406369a004c1bf0006012482c83bb04de0a2408680b702fe024c01b8167201a3ad400f870d08ba0b64002c66f0131000e0768049002e00840308003007e069c0d68ec11d6a389c10980cf20b205346d383c7005e050476784610b0a19bc3ef8405000a3b42001c049002e00840048d250346343c0a683c70006026200bc02100120074030815f072203b4158801720b205341e3804d00c6015c6aa81a91a41018e69681a91ae1015e33780bc809b00fc0d381b11d863adc76d81f71b5223a410980cf0dd20524017866f00c50086004801d00c206e402480211d923b4c698815f007e08fc07682b1091e3af477581ab0426033c719829d20b205343c38db1078e00bc20e8ee68043002400e8061009200846b6819f1cf241640a68a1301da0f1c073829702850086004801d00c2057c1c8823f01da0ac42d79059029a0f1c01081a51aba36043378168804335d44d18fbb1f363fe470488e9007e204410980cf005e0a8a004c0570042) (ReplayFast.packedGroup 5 0x340158379007a04c400282fd0056019c1bc80090e1a0004037830104ca0ca408b86190be2032402d804f134d00160fa800505ee001c00882b1029a0de4000877700ce07dc1e9400786020de41628005029a0184187885520d203cc076800104ca034c0c58958800b00ac0fa800506f240ac08c8781251600f2002c00d0159000600081f5001a000401580530071000600280ed000208dc1ba800704da002c01e4007800a0004003800b81da02e404a4007800a0a94098826506ea00341218028800b002c00c82b100c200ac1ba8237002a0014132803100ce003c00f80e1049e42040e2800d01c60264036802100b60954038803302420454003831b09c100ce1208b3e80630dd400d801980160d540158375046e00f41368319000a00041328019005202b409981588033099402d800d04aa01c40aa80a3057a12745b5871b16a1002e1ba828c800300ac1ba8001006a0994019815b011205b41b18031039a00dc11b803d04da002c2be80f900322d541a9869300520a7c09f401984ca00c40e68375000200d408c815b011205b41b1816b003204ac22e80988017099401881cd06ea000401a811902b602240b683630876031422e801901310006132803302b602240b683630062073401b83750016007c01e809f065e00040848029026202b4061804f0176054472a403784ca00c40e68375003500ce018826503ea073200cc375003100c6371800d0dc60224132823706ae05b4093817702b6090c005801f03ce0584810875d0eb6444c3e8878d209205f43e580a3042a19d490581d908a20702017c13101fa18848508f408057099c00540118ad6002a007c00d0255002e008800b003e000c007824f025500460058011001a0a640324011801a025c001400b80161234005817b001600440018827029e028c01c400b8056002c007801f230602dc02385448057007c007800b059602dc8c2925b05c1002e041802b001200ec017800f016e155c04392d50016000c1a1888315722482017c02b001200dc1318098805701dc00f400f801e003404d8178801f15b400f802b25aa14ec29e807b091a000c2ab921f04c6011c0078005250a0332015c07b016d003e29d856d01261bbc37885510d420d241d3827d001300240074023856201fa010c473081a138a005c00b02f9007e00f80e90005007e1bd8002803b454c09240098012023c688819b1c81003e00787c4802f160c1e94015884a0b348d9400f8c8617ca002c36b0007007c0078005002e0e448e0800320d201841ef80f707060dfc12281e3002a00744e1800f000a005c1c18003003e03dc0309069072209141ef91c103c6)) (q (ReplayFast.packedGroup 3 0x24007d197128d002e0118007000a1094006802b00020994005839b20d2019c007809900da163c03481b3050a0952007c067005a13e412a807102260c6c11881b280170034015802f043d001e0038267003d001e00f8067001e04c4005800f0262000482080070131003e00781192179003e00f806720820004007800700c2470486e87770ea604d408284a302a6105c9ee844904ee042a007c001000a009c0df801f00ce1f24005c061043e035c8de4007803e048c0c390590222004a002d241000a0bf41bc8301000209940158067000e03b4079906900c20c3481588550562016c4c28071002e17f2003c00505fa) (q (ReplayFast.packedGroup 2 0xd2c3868011001a0004012401180560034003800502e2465c004801d01fe0562004c54f001100360158119000e000415282370f52491c15c400b812a002c1d380070016251c015806700221c340038347001600340448005000209948cb811700de186402d80c90122013c21b4011801600ac003800500ce) (ReplayFast.packedGroup 0 0xc1bd800b003600340038005001e001c0048007001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31101 : (runProg 6 (evenMask 217) (s31101,get4 s31101 0) p31101).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z601 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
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
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2604 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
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
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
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
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4357 := (m.poolC true [26, 59] [1] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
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
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6009 := (m.poolC false [5, 43] [48] 0 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6101 := (m.poolC false [9, 10] [48] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6611 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h14 h15 h63 h64 h78 h79 h87 h90 h96 h106 h109 h110 h116
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u23 := (R u87 Z1129 87)
  have u32 := (R u96 Z1606 96)
  have u46 := (R u110 Z2348 110)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s31101 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3729,Z7805,(R u1 Z6 1)⟩,⟨Z967,(R Z5398 u90 90),Z967,Z967⟩,⟨(R u4 Z1833 4),(R Z6394 u116 116),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2729 53),(R Z7135 u116 116),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z170 68),(R Z4187 u63 63),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u87 Z1166 87),Z5535,(R u87 Z1166 87),(R u87 Z1166 87)⟩,⟨Z2023,Z6756,Z2023,Z2023⟩,⟨(R u57 Z2917 57),Z7260,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4617 u63 63),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1376,Z5735,Z1376,Z1376⟩,⟨Z2222,Z6896,Z2222,Z2222⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7424,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u14 Z669 14),(R Z5137 u63 63),(R u14 Z669 14),(R u14 Z669 14)⟩,⟨(R u96 Z1586 96),Z5958,(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨Z2459,Z7024,Z2459,Z2459⟩,⟨Z3546,(R Z7630 u116 116),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3792,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1010 68),Z5419,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 (R u109 Z1905 109) 117),Z6538,(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨(R u53 Z2754 53),Z7175,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z225,Z4350,Z225,Z225⟩,⟨(R (R Z1207 u23 23) u32 32),Z5567,(R (R Z1207 u23 23) u32 32),(R (R Z1207 u23 23) u32 32)⟩,⟨Z2056,Z6780,Z2056,Z2056⟩,⟨(R (R u121 Z2945 121) u125 125),Z7300,(R (R u121 Z2945 121) u125 125),(R (R u121 Z2945 121) u125 125)⟩⟩,⟨⟨(R u15 Z512 15),(R Z4705 u63 63),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R Z1415 u32 32),(R Z5771 u106 106),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2245,Z6920,Z2245,Z2245⟩,⟨(R u64 (R (R Z3287 u32 32) u63 63) 64),Z7453,(R u64 (R (R Z3287 u32 32) u63 63) 64),(R u64 (R (R Z3287 u32 32) u63 63) 64)⟩⟩,⟨⟨(R u15 Z717 15),Z5175,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u96 Z1653 96),Z6042,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u110 Z2491 110),Z7055,(R u110 Z2491 110),(R u110 Z2491 110)⟩,⟨Z3582,Z7661,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3840,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1087,Z5474,Z1087,Z1087⟩,⟨Z1954,(R Z6702 u116 116),Z1954,Z1954⟩,⟨(R u117 Z2786 117),Z7193,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R Z304 u23 23),Z4472,(R Z304 u23 23),(R Z304 u23 23)⟩,⟨(R u57 Z1244 57),Z5584,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2081,Z6823,Z2081,Z2081⟩,⟨Z2999,Z7343,Z2999,Z2999⟩⟩,⟨⟨(R u4 Z560 4),(R Z4732 u63 63),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1473,(R Z5806 u63 63),Z1473,Z1473⟩,⟨(R Z2290 u106 106),Z6940,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3373,(R Z7481 u116 116),Z3373,Z3373⟩⟩,⟨⟨(R u96 Z803 96),(R Z5324 u90 90),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1734,Z6150,Z1734,Z1734⟩,⟨Z2604,Z7074,Z2604,Z2604⟩,⟨Z3641,Z7713,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3878,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1120,(R Z5502 u63 63),Z1120,Z1120⟩,⟨Z1986,Z6737,Z1986,Z1986⟩,⟨(R u117 (R u87 Z2847 87) 117),Z7235,(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4552 u63 63),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1313,(R Z5679 u63 63),Z1313,Z1313⟩,⟨(R Z2161 u46 46),Z6857,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z3041 121),Z7377,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨Z599,Z5098,Z599,Z599⟩,⟨(R u14 Z1510 14),Z5850,(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨Z2401,Z6982,Z2401,Z2401⟩,⟨Z3458,Z7536,Z3458,Z3458⟩⟩,⟨⟨Z890,(R Z5367 u90 90),Z890,Z890⟩,⟨Z1790,Z6270,Z1790,Z1790⟩,⟨(R Z2663 u116 116),Z7110,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3692,Z7756,Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3760,(R Z7815 u116 116),(R u1 Z10 1)⟩,⟨(R u4 Z978 4),(R (R Z5402 u63 63) u90 90),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1838 4),(R Z6442 u116 116),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2737 117),Z7142,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z174 68),(R Z4302 u90 90),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u87 Z1174 87),Z5539,(R u87 Z1174 87),(R u87 Z1174 87)⟩,⟨Z2027,Z6761,Z2027,Z2027⟩,⟨(R u57 Z2928 57),Z7273,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4667,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1384,Z5747,Z1384,Z1384⟩,⟨Z2230,Z6902,Z2230,Z2230⟩,⟨(R u110 Z3204 110),Z7428,(R u110 Z3204 110),(R u110 Z3204 110)⟩⟩,⟨⟨(R (R u14 Z678 14) u46 46),(R Z5148 u106 106),(R (R u14 Z678 14) u46 46),(R (R u14 Z678 14) u46 46)⟩,⟨(R u87 Z1594 87),Z5974,(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨(R u64 Z2464 64),Z7037,(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3551,Z7644,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3801,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u53 Z1032 53),Z5445,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 Z1913 117),Z6570,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2758 53),Z7179,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u14 Z243 14),Z4361,(R u14 Z243 14),(R u14 Z243 14)⟩,⟨(R u96 (R u87 Z1213 87) 96),(R Z5571 u63 63),(R u96 (R u87 Z1213 87) 96),(R u96 (R u87 Z1213 87) 96)⟩,⟨Z2061,Z6784,Z2061,Z2061⟩,⟨(R u57 Z2949 57),(R Z7305 u116 116),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z535,(R Z4717 u63 63),Z535,Z535⟩,⟨(R u96 Z1425 96),(R (R Z5778 u63 63) u106 106),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨Z2265,Z6924,Z2265,Z2265⟩,⟨Z3319,Z7458,Z3319,Z3319⟩⟩,⟨⟨(R u15 Z721 15),Z5179,(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R (R u96 Z1657 96) u128 128),(R Z6094 u116 116),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R Z2505 u128 128),Z7059,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3587,(R Z7671 u116 116),Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3860,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1098,Z5488,Z1098,Z1098⟩,⟨(R u110 Z1961 110),Z6716,(R u110 Z1961 110),(R u110 Z1961 110)⟩,⟨Z2806,Z7197,Z2806,Z2806⟩⟩,⟨⟨Z334,Z4499,Z334,Z334⟩,⟨(R u121 Z1277 121),(R Z5662 u63 63),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2091 57),Z6830,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z3013 57),Z7350,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z5078 u90 90) u106 106),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1485,(R Z5815 u63 63),Z1485,Z1485⟩,⟨(R Z2294 u106 106),Z6948,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3385,Z7502,Z3385,Z3385⟩⟩,⟨⟨(R u65 Z840 65),(R Z5334 u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1750,Z6174,Z1750,Z1750⟩,⟨(R Z2610 u116 116),(R Z7080 u116 116),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3647,Z7733,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3891,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1125,Z5506,Z1125,Z1125⟩,⟨Z2001,Z6742,Z2001,Z2001⟩,⟨(R u64 Z2876 64),Z7241,(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4569 u106 106),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1347,Z5694,Z1347,Z1347⟩,⟨Z2194,(R Z6872 u116 116),Z2194,Z2194⟩,⟨(R u64 Z3071 64),(R Z7386 u116 116),(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨(R u109 Z644 109),Z5104,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u14 Z1520 14),(R Z5859 u63 63),(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨(R u15 Z2419 15),Z6995,(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨Z3465,Z7568,Z3465,Z3465⟩⟩,⟨⟨(R Z915 u90 90),(R (R Z5373 u90 90) u106 106),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1802,Z6302,Z1802,Z1802⟩,⟨Z2669,Z7118,Z2669,Z2669⟩,⟨Z3710,(R Z7766 u116 116),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3778,(R Z7830 u116 116),(R u65 Z21 65)⟩,⟨(R u4 Z986 4),(R Z5409 u90 90),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1857 68),Z6470,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2742 117),Z7152,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z206 65),(R (R Z4310 u63 63) u90 90),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u87 Z1178 87),(R Z5547 u106 106),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2032,Z6768,Z2032,Z2032⟩,⟨(R u121 Z2933 121),Z7284,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u14 Z453 14),Z4673,(R u14 Z453 14),(R u14 Z453 14)⟩,⟨Z1390,(R Z5752 u63 63),Z1390,Z1390⟩,⟨Z2236,Z6908,Z2236,Z2236⟩,⟨(R (R Z3259 u125 125) u128 128),Z7435,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u15 Z709 15),(R (R Z5156 u63 63) u106 106),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R u96 Z1635 96),Z6002,(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R u64 Z2474 64),Z7042,(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3569,Z7649,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3808,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1058 117),(R Z5453 u63 63),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1937,Z6606,Z1937,Z1937⟩,⟨(R u53 Z2762 53),Z7183,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z270,Z4378,Z270,Z270⟩,⟨Z1221,(R Z5576 u63 63),Z1221,Z1221⟩,⟨Z2066,(R Z6791 u116 116),Z2066,Z2066⟩,⟨(R u57 Z2953 57),Z7323,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z544 u79 79),Z4721,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R u96 Z1439 96),(R (R Z5787 u63 63) u106 106),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2273,Z6929,Z2273,Z2273⟩,⟨Z3337,(R Z7466 u116 116),Z3337,Z3337⟩⟩,⟨⟨(R u15 Z725 15),Z5187,(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R u65 Z1692 65),Z6114,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7065,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3594,Z7691,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3864,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1105,Z5492,Z1105,Z1105⟩,⟨Z1966,Z6725,Z1966,Z1966⟩,⟨(R u117 Z2833 117),Z7205,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4512 u63 63),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1293,(R Z5669 u106 106),Z1293,Z1293⟩,⟨(R u121 Z2125 121),Z6842,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3027 121),Z7357,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u68 Z581 68),(R Z5083 u90 90),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1498 u125 125),(R Z5842 u63 63),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u110 (R u109 Z2328 109) 110),Z6964,(R u110 (R u109 Z2328 109) 110),(R u110 (R u109 Z2328 109) 110)⟩,⟨Z3424,Z7513,Z3424,Z3424⟩⟩,⟨⟨Z859,(R Z5338 u90 90),Z859,Z859⟩,⟨(R Z1763 u106 106),Z6206,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2634,Z7087,Z2634,Z2634⟩,⟨Z3675,Z7738,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4167,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u87 Z1156 87),Z5523,(R u87 Z1156 87),(R u87 Z1156 87)⟩,⟨Z2009,Z6748,Z2009,Z2009⟩,⟨Z2882,Z7249,Z2882,Z2882⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4585 u63 63) u106 106),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1363,(R Z5704 u63 63),Z1363,Z1363⟩,⟨Z2210,Z6884,Z2210,Z2210⟩,⟨Z3094,Z7399,Z3094,Z3094⟩⟩,⟨⟨(R u14 Z654 14),Z5111,(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R u96 Z1541 96),Z5864,(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨Z2433,Z7003,Z2433,Z2433⟩,⟨Z3498,(R Z7586 u116 116),Z3498,Z3498⟩⟩,⟨⟨(R Z940 u23 23),(R (R Z5379 u90 90) u106 106),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z1815,Z6326,Z1815,Z1815⟩,⟨Z2677,Z7123,Z2677,Z2677⟩,⟨Z3716,(R Z7780 u116 116),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3784,(R Z7846 u116 116),(R u65 Z25 65)⟩,⟨(R u68 Z999 68),(R (R Z5414 u63 63) u90 90),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1871,Z6502,Z1871,Z1871⟩,⟨(R u117 Z2748 117),(R Z7161 u116 116),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4330 u106 106),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1182,Z5554,Z1182,Z1182⟩,⟨Z2044,Z6773,Z2044,Z2044⟩,⟨(R u121 Z2938 121),Z7296,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),Z4693,(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨Z1394,(R Z5758 u106 106),Z1394,Z1394⟩,⟨Z2240,Z6912,Z2240,Z2240⟩,⟨(R u64 Z3275 64),Z7447,(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩,⟨⟨(R u15 Z713 15),(R Z5164 u63 63),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u96 Z1643 96),(R Z6022 u116 116),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u110 Z2484 110),Z7047,(R u110 Z2484 110),(R u110 Z2484 110)⟩,⟨Z3575,Z7655,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3833,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 (R u87 Z1065 87) 117),(R Z5463 u63 63),(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨(R Z1948 u46 46),(R Z6622 u116 116),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2782 117),Z7189,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R Z279 u78 78),Z4402,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R u96 Z1228 96),(R Z5580 u63 63),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2077,Z6809,Z2077,Z2077⟩,⟨(R u121 Z2973 121),Z7336,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4728 u63 63),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1469,Z5798,Z1469,Z1469⟩,⟨Z2278,Z6935,Z2278,Z2278⟩,⟨Z3353,Z7474,Z3353,Z3353⟩⟩,⟨⟨Z758,(R Z5192 u63 63),Z758,Z758⟩,⟨Z1712,Z6138,Z1712,Z1712⟩,⟨Z2576,Z7070,Z2576,Z2576⟩,⟨Z3620,Z7700,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3874,(R u4 Z148 4),(R u4 Z148 4)⟩,⟨Z1113,Z5497,Z1113,Z1113⟩,⟨Z1973,Z6732,Z1973,Z1973⟩,⟨(R u117 Z2843 117),Z7224,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z351 4),Z4538,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1305,Z5674,Z1305,Z1305⟩,⟨(R Z2157 u46 46),Z6850,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z3037 121),Z7364,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z5087 u63 63) u90 90),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u14 Z1506 14),(R Z5846 u63 63),(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨(R u110 (R u109 Z2377 109) 110),Z6975,(R u110 (R u109 Z2377 109) 110),(R u110 (R u109 Z2377 109) 110)⟩,⟨Z3451,Z7526,Z3451,Z3451⟩⟩,⟨⟨Z875,(R Z5356 u90 90),Z875,Z875⟩,⟨Z1782,Z6238,Z1782,Z1782⟩,⟨Z2659,Z7104,Z2659,Z2659⟩,⟨Z3684,(R Z7746 u116 116),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4177,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u87 Z1161 87),Z5528,(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨Z2016,Z6752,Z2016,Z2016⟩,⟨(R Z2908 u116 116),Z7254,(R Z2908 u116 116),(R Z2908 u116 116)⟩⟩,⟨⟨(R u65 Z415 65),Z4608,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1370,(R Z5710 u106 106),Z1370,Z1370⟩,⟨Z2215,Z6890,Z2215,Z2215⟩,⟨(R Z3102 u116 116),Z7408,(R Z3102 u116 116),(R Z3102 u116 116)⟩⟩,⟨⟨(R u14 Z660 14),Z5129,(R u14 Z660 14),(R u14 Z660 14)⟩,⟨(R u96 Z1580 96),Z5869,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R u109 Z2441 109),(R Z7014 u116 116),(R u109 Z2441 109),(R u109 Z2441 109)⟩,⟨Z3530,Z7613,Z3530,Z3530⟩⟩,⟨⟨Z952,(R Z5387 u90 90),Z952,Z952⟩,⟨(R u4 Z1822 4),Z6354,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2722 53),Z7129,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3722,Z7788,Z3722,Z3722⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3730,(R Z7806 u116 116),(R u1 Z7 1)⟩,⟨Z970,(R Z5399 u90 90),Z970,Z970⟩,⟨(R u4 Z1834 4),Z6410,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2732 53),Z7137,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z171 68),(R (R Z4273 u90 90) u106 106),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u87 Z1167 87),Z5536,(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨Z2024,Z6757,Z2024,Z2024⟩,⟨(R u57 Z2918 57),Z7262,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4620 u63 63),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1377,Z5736,Z1377,Z1377⟩,⟨Z2224,Z6898,Z2224,Z2224⟩,⟨Z3158,Z7425,Z3158,Z3158⟩⟩,⟨⟨(R (R u14 Z675 14) u46 46),Z5141,(R (R u14 Z675 14) u46 46),(R (R u14 Z675 14) u46 46)⟩,⟨(R u96 (R u87 Z1588 87) 96),Z5962,(R u96 (R u87 Z1588 87) 96),(R u96 (R u87 Z1588 87) 96)⟩,⟨(R u64 Z2460 64),(R Z7025 u116 116),(R u64 Z2460 64),(R u64 Z2460 64)⟩,⟨Z3547,Z7633,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3794,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1013 68),Z5424,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 Z1907 117),Z6542,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2755 53),Z7176,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z228,Z4354,Z228,Z228⟩,⟨(R Z1208 u32 32),Z5568,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2058,Z6781,Z2058,Z2058⟩,⟨Z2946,Z7301,Z2946,Z2946⟩⟩,⟨⟨Z517,(R Z4706 u63 63),Z517,Z517⟩,⟨Z1418,(R Z5772 u106 106),Z1418,Z1418⟩,⟨Z2248,Z6921,Z2248,Z2248⟩,⟨(R u64 (R (R Z3288 u32 32) u63 63) 64),Z7454,(R u64 (R (R Z3288 u32 32) u63 63) 64),(R u64 (R (R Z3288 u32 32) u63 63) 64)⟩⟩,⟨⟨(R u15 Z718 15),Z5176,(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R (R u96 Z1654 96) u128 128),Z6062,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨(R u110 Z2493 110),Z7056,(R u110 Z2493 110),(R u110 Z2493 110)⟩,⟨Z3583,Z7664,Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3841,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1088,Z5475,Z1088,Z1088⟩,⟨(R u110 Z1955 110),Z6713,(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨(R u117 Z2787 117),Z7194,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u87 Z317 87),Z4480,(R u87 Z317 87),(R u87 Z317 87)⟩,⟨(R u57 Z1248 57),(R Z5585 u63 63),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2082,Z6826,Z2082,Z2082⟩,⟨(R u57 Z3001 57),Z7344,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u4 Z561 4),(R Z5073 u90 90),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1476,Z5811,Z1476,Z1476⟩,⟨(R Z2291 u106 106),Z6941,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3375,(R Z7486 u116 116),Z3375,Z3375⟩⟩,⟨⟨(R u96 Z804 96),(R (R Z5326 u63 63) u90 90),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1735,Z6151,Z1735,Z1735⟩,⟨Z2606,Z7076,Z2606,Z2606⟩,⟨Z3642,Z7715,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3879,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1122,Z5503,Z1122,Z1122⟩,⟨Z1995,Z6738,Z1995,Z1995⟩,⟨(R u117 (R u87 Z2848 87) 117),(R Z7236 u116 116),(R u117 (R u87 Z2848 87) 117),(R u117 (R u87 Z2848 87) 117)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4554 u106 106),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1314,Z5689,Z1314,Z1314⟩,⟨(R Z2162 u46 46),Z6866,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3052,Z7380,Z3052,Z3052⟩⟩,⟨⟨(R u15 (R u14 Z600 14) 15),Z5099,(R u15 (R u14 Z600 14) 15),(R u15 (R u14 Z600 14) 15)⟩,⟨(R u14 Z1517 14),(R Z5851 u63 63),(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨Z2406,Z6983,Z2406,Z2406⟩,⟨Z3462,Z7546,Z3462,Z3462⟩⟩,⟨⟨(R Z911 u90 90),(R Z5369 u90 90),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨Z1796,Z6274,Z1796,Z1796⟩,⟨Z2665,Z7112,Z2665,Z2665⟩,⟨Z3696,(R Z7757 u116 116),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3761,Z7818,(R u1 Z17 1)⟩,⟨(R u4 Z980 4),(R Z5404 u90 90),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1848 68),Z6450,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2738 117),(R Z7143 u116 116),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4304 u90 90),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u87 Z1175 87),(R Z5541 u63 63),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2028,Z6764,Z2028,Z2028⟩,⟨(R u57 Z2929 57),Z7275,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z436,(R Z4670 u63 63),Z436,Z436⟩,⟨Z1387,Z5748,Z1387,Z1387⟩,⟨Z2233,Z6905,Z2233,Z2233⟩,⟨(R (R Z3206 u125 125) u128 128),Z7431,(R (R Z3206 u125 125) u128 128),(R (R Z3206 u125 125) u128 128)⟩⟩,⟨⟨(R u15 Z706 15),(R Z5150 u106 106),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u87 Z1597 87),Z5986,(R u87 Z1597 87),(R u87 Z1597 87)⟩,⟨(R u64 Z2471 64),Z7038,(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨Z3563,Z7645,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3803,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u53 Z1043 53),Z5447,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u117 (R u109 Z1914 109) 117),Z6581,(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨(R u53 Z2759 53),Z7180,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u14 Z248 14),Z4362,(R u14 Z248 14),(R u14 Z248 14)⟩,⟨(R u96 (R u87 Z1216 87) 96),Z5572,(R u96 (R u87 Z1216 87) 96),(R u96 (R u87 Z1216 87) 96)⟩,⟨Z2062,Z6787,Z2062,Z2062⟩,⟨(R u57 Z2950 57),Z7310,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z540 u79 79),(R Z4718 u63 63),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u96 Z1426 96),(R (R Z5782 u63 63) u106 106),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2266,Z6925,Z2266,Z2266⟩,⟨Z3325,(R Z7459 u116 116),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z722 15),Z5180,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R (R u96 Z1658 96) u128 128),Z6101,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7061,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3589,Z7675,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3861,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1100,Z5489,Z1100,Z1100⟩,⟨Z1963,Z6719,Z1963,Z1963⟩,⟨(R u53 Z2807 53),Z7199,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z335 4),Z4501,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u121 Z1279 121),(R Z5663 u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2093 57),Z6834,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z3014 57),Z7353,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u68 Z574 68),(R Z5079 u90 90),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1495 u125 125),(R Z5816 u63 63),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u110 (R u109 Z2322 109) 110),Z6949,(R u110 (R u109 Z2322 109) 110),(R u110 (R u109 Z2322 109) 110)⟩,⟨Z3413,Z7503,Z3413,Z3413⟩⟩,⟨⟨(R u65 Z843 65),(R Z5335 u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1760 u106 106),Z6178,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2611,Z7083,Z2611,Z2611⟩,⟨Z3651,Z7734,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3892,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1126,(R Z5507 u63 63),Z1126,Z1126⟩,⟨Z2003,Z6743,Z2003,Z2003⟩,⟨(R u64 Z2877 64),Z7243,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4577 u106 106),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1349,(R Z5697 u63 63),Z1349,Z1349⟩,⟨Z2196,Z6875,Z2196,Z2196⟩,⟨Z3072,Z7389,Z3072,Z3072⟩⟩,⟨⟨(R u109 Z645 109),Z5106,(R u109 Z645 109),(R u109 Z645 109)⟩,⟨(R u96 Z1528 96),(R Z5861 u63 63),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R u109 Z2428 109),Z6996,(R u109 Z2428 109),(R u109 Z2428 109)⟩,⟨Z3467,Z7575,Z3467,Z3467⟩⟩,⟨⟨(R Z916 u90 90),(R (R Z5375 u90 90) u106 106),(R Z916 u90 90),(R Z916 u90 90)⟩,⟨Z1808,Z6306,Z1808,Z1808⟩,⟨Z2671,Z7119,Z2671,Z2671⟩,⟨Z3712,(R Z7774 u116 116),Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3780,Z7834,(R u65 Z22 65)⟩,⟨(R u4 Z987 4),(R (R Z5411 u63 63) u90 90),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1859 68),(R Z6486 u116 116),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2744 117),Z7155,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z207 65),(R (R Z4312 u63 63) u90 90),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u87 Z1179 87),(R Z5548 u106 106),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2033,Z6769,Z2033,Z2033⟩,⟨(R u121 Z2934 121),(R Z7290 u116 116),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u14 Z459 14),(R Z4689 u63 63),(R u14 Z459 14),(R u14 Z459 14)⟩,⟨Z1391,(R Z5754 u106 106),Z1391,Z1391⟩,⟨Z2237,Z6909,Z2237,Z2237⟩,⟨(R (R Z3260 u125 125) u128 128),Z7439,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u15 Z710 15),Z5158,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u96 Z1637 96),Z6006,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R Z2476 u46 46),Z7043,(R Z2476 u46 46),(R Z2476 u46 46)⟩,⟨Z3570,(R Z7650 u116 116),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3823,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1059 117),Z5455,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R Z1945 u46 46),Z6610,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2763 53),Z7185,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R Z275 u78 78),(R Z4382 u106 106),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u96 Z1222 96),Z5577,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2070,Z6796,Z2070,Z2070⟩,⟨(R u57 Z2954 57),Z7329,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R Z545 u79 79),(R Z4725 u63 63),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R Z1444 u90 90),(R (R Z5788 u63 63) u106 106),(R Z1444 u90 90),(R Z1444 u90 90)⟩,⟨Z2274,(R Z6930 u116 116),Z2274,Z2274⟩,⟨Z3341,Z7469,Z3341,Z3341⟩⟩,⟨⟨(R u15 Z726 15),Z5188,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u65 Z1698 65),Z6122,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7066 u116 116),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3595,Z7692,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3866,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1107,(R Z5493 u63 63),Z1107,Z1107⟩,⟨(R u110 Z1967 110),Z6728,(R u110 Z1967 110),(R u110 Z1967 110)⟩,⟨(R u117 Z2834 117),Z7206,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u4 Z345 4),Z4520,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1299,(R Z5670 u106 106),Z1299,Z1299⟩,⟨(R u121 (R u109 Z2126 109) 121),Z6843,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u121 Z3028 121),Z7359,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u68 Z583 68),(R Z5084 u90 90),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R Z1499 u125 125),Z5843,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u110 (R u109 Z2330 109) 110),Z6972,(R u110 (R u109 Z2330 109) 110),(R u110 (R u109 Z2330 109) 110)⟩,⟨Z3427,Z7516,Z3427,Z3427⟩⟩,⟨⟨Z864,(R (R Z5339 u63 63) u90 90),Z864,Z864⟩,⟨(R Z1764 u106 106),Z6222,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2635,Z7089,Z2635,Z2635⟩,⟨Z3677,(R Z7739 u116 116),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4169,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u87 Z1157 87),Z5525,(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨Z2010,Z6749,Z2010,Z2010⟩,⟨Z2901,Z7250,Z2901,Z2901⟩⟩,⟨⟨Z387,(R (R Z4586 u63 63) u106 106),Z387,Z387⟩,⟨Z1364,(R Z5706 u63 63),Z1364,Z1364⟩,⟨Z2212,Z6885,Z2212,Z2212⟩,⟨(R (R Z3099 u116 116) u128 128),Z7400,(R (R Z3099 u116 116) u128 128),(R (R Z3099 u116 116) u128 128)⟩⟩,⟨⟨(R u14 Z655 14),Z5112,(R u14 Z655 14),(R u14 Z655 14)⟩,⟨(R (R Z1551 u78 78) u90 90),(R Z5865 u63 63),(R (R Z1551 u78 78) u90 90),(R (R Z1551 u78 78) u90 90)⟩,⟨Z2435,Z7004,Z2435,Z2435⟩,⟨Z3500,Z7588,Z3500,Z3500⟩⟩,⟨⟨(R Z942 u23 23),(R (R (R Z5381 u63 63) u90 90) u106 106),(R Z942 u23 23),(R Z942 u23 23)⟩,⟨Z1816,Z6330,Z1816,Z1816⟩,⟨Z2679,Z7125,Z2679,Z2679⟩,⟨Z3718,Z7782,Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3786,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z1002 68),(R Z5415 u90 90),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u53 Z1874 53),Z6514,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2751 117),Z7164,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4332 u106 106),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1195,Z5556,Z1195,Z1195⟩,⟨Z2052,Z6774,Z2052,Z2052⟩,⟨(R u121 Z2942 121),Z7297,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),Z4697,(R (R (R Z491 u78 78) u90 90) u106 106),(R (R (R Z491 u78 78) u90 90) u106 106)⟩,⟨Z1398,(R (R Z5760 u63 63) u106 106),Z1398,Z1398⟩,⟨Z2241,Z6914,Z2241,Z2241⟩,⟨(R u64 Z3276 64),Z7448,(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩,⟨⟨(R u15 Z714 15),Z5172,(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R u96 Z1644 96),Z6030,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2485,Z7048,Z2485,Z2485⟩,⟨Z3577,Z7657,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3835,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1067 117),(R Z5466 u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1949 u46 46),Z6654,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2783 117),Z7190,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R Z280 u78 78),Z4414,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1235,Z5581,Z1235,Z1235⟩,⟨Z2078,Z6815,Z2078,Z2078⟩,⟨(R u121 Z2974 121),Z7337,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4729 u63 63),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1470,Z5799,Z1470,Z1470⟩,⟨Z2285,Z6936,Z2285,Z2285⟩,⟨Z3355,Z7476,Z3355,Z3355⟩⟩,⟨⟨(R u15 (R u14 Z759 14) 15),(R Z5315 u90 90),(R u15 (R u14 Z759 14) 15),(R u15 (R u14 Z759 14) 15)⟩,⟨Z1717,Z6142,Z1717,Z1717⟩,⟨Z2581,Z7071,Z2581,Z2581⟩,⟨Z3632,Z7702,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3875,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z1114,(R Z5498 u63 63),Z1114,Z1114⟩,⟨Z1977,Z6733,Z1977,Z1977⟩,⟨(R u117 Z2844 117),Z7228,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u4 Z352 4),Z4540,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1310,Z5676,Z1310,Z1310⟩,⟨(R Z2158 u46 46),Z6851,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u121 Z3038 121),Z7365,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u68 Z590 68),Z5090,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1507,Z5847,Z1507,Z1507⟩,⟨(R u110 (R u109 Z2382 109) 110),Z6976,(R u110 (R u109 Z2382 109) 110),(R u110 (R u109 Z2382 109) 110)⟩,⟨Z3454,Z7528,Z3454,Z3454⟩⟩,⟨⟨Z879,(R Z5360 u90 90),Z879,Z879⟩,⟨Z1787,Z6254,Z1787,Z1787⟩,⟨(R Z2660 u116 116),Z7107,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3686,Z7749,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4179,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u87 Z1163 87),Z5529,(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨Z2018,Z6753,Z2018,Z2018⟩,⟨(R Z2909 u128 128),(R Z7255 u116 116),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u65 Z418 65),Z4609,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1372,(R (R Z5716 u63 63) u106 106),Z1372,Z1372⟩,⟨Z2217,Z6891,Z2217,Z2217⟩,⟨(R (R Z3103 u116 116) u128 128),Z7412,(R (R Z3103 u116 116) u128 128),(R (R Z3103 u116 116) u128 128)⟩⟩,⟨⟨(R u14 Z663 14),Z5131,(R u14 Z663 14),(R u14 Z663 14)⟩,⟨(R u96 (R u87 Z1581 87) 96),(R Z5870 u63 63),(R u96 (R u87 Z1581 87) 96),(R u96 (R u87 Z1581 87) 96)⟩,⟨Z2444,Z7016,Z2444,Z2444⟩,⟨Z3531,Z7615,Z3531,Z3531⟩⟩,⟨⟨(R u87 Z954 87),(R Z5388 u90 90),(R u87 Z954 87),(R u87 Z954 87)⟩,⟨(R u4 Z1827 4),Z6358,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2724 53),Z7131,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3724,(R Z7789 u116 116),Z3724,Z3724⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3732,Z7809,(R u1 Z8 1)⟩,⟨(R u4 Z973 4),(R Z5400 u90 90),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1836 4),Z6418,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2735 53),Z7139,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z172 68),(R Z4293 u90 90),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u87 Z1169 87),Z5537,(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨Z2025,Z6758,Z2025,Z2025⟩,⟨(R u57 Z2921 57),(R Z7263 u116 116),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4653,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1379,(R Z5737 u63 63),Z1379,Z1379⟩,⟨Z2225,(R Z6899 u116 116),Z2225,Z2225⟩,⟨(R Z3183 u46 46),Z7426,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R (R u14 Z676 14) u46 46),Z5142,(R (R u14 Z676 14) u46 46),(R (R u14 Z676 14) u46 46)⟩,⟨(R u87 Z1590 87),Z5966,(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨(R u64 Z2462 64),Z7028,(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3548,(R Z7641 u116 116),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3799,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1018 u116 116),Z5426,(R Z1018 u116 116),(R Z1018 u116 116)⟩,⟨(R u117 Z1909 117),Z6546,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2756 53),Z7177,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u14 Z237 14),Z4357,(R u14 Z237 14),(R u14 Z237 14)⟩,⟨(R u96 (R u87 Z1210 87) 96),Z5569,(R u96 (R u87 Z1210 87) 96),(R u96 (R u87 Z1210 87) 96)⟩,⟨Z2059,Z6782,Z2059,Z2059⟩,⟨(R u57 Z2947 57),Z7302,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z523,(R Z4708 u63 63),Z523,Z523⟩,⟨(R Z1419 u32 32),(R (R Z5773 u63 63) u106 106),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2254,Z6922,Z2254,Z2254⟩,⟨(R u64 (R Z3290 u32 32) 64),Z7455,(R u64 (R Z3290 u32 32) 64),(R u64 (R Z3290 u32 32) 64)⟩⟩,⟨⟨(R u15 Z719 15),(R Z5177 u63 63),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R (R u96 Z1655 96) u128 128),Z6070,(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨(R u110 Z2495 110),Z7057,(R u110 Z2495 110),(R u110 Z2495 110)⟩,⟨Z3585,(R Z7665 u116 116),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3854,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1090,Z5477,Z1090,Z1090⟩,⟨Z1957,Z6714,Z1957,Z1957⟩,⟨(R u117 Z2788 117),Z7195,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u87 Z323 87),Z4487,(R u87 Z323 87),(R u87 Z323 87)⟩,⟨(R u121 Z1274 121),(R Z5586 u63 63),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2083,(R Z6827 u116 116),Z2083,Z2083⟩,⟨(R u57 Z3002 57),Z7347,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u4 Z563 4),(R Z5074 u90 90),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1479,Z5812,Z1479,Z1479⟩,⟨(R Z2292 u106 106),Z6943,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3378,Z7490,Z3378,Z3378⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R Z5328 u90 90),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨Z1736,(R Z6162 u116 116),Z1736,Z1736⟩,⟨(R Z2607 u116 116),Z7077,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3644,Z7724,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3881,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1123,Z5504,Z1123,Z1123⟩,⟨Z1998,Z6739,Z1998,Z1998⟩,⟨Z2859,Z7238,Z2859,Z2859⟩⟩,⟨⟨(R u68 Z367 68),(R Z4556 u106 106),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1341,Z5690,Z1341,Z1341⟩,⟨Z2189,Z6869,Z2189,Z2189⟩,⟨(R u64 Z3069 64),Z7383,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨(R u15 (R u14 Z601 14) 15),(R Z5101 u63 63),(R u15 (R u14 Z601 14) 15),(R u15 (R u14 Z601 14) 15)⟩,⟨Z1518,(R Z5852 u63 63),Z1518,Z1518⟩,⟨(R u15 Z2408 15),Z6989,(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨Z3463,(R Z7564 u116 116),Z3463,Z3463⟩⟩,⟨⟨Z913,(R Z5370 u90 90),Z913,Z913⟩,⟨Z1797,(R Z6286 u116 116),Z1797,Z1797⟩,⟨Z2667,Z7115,Z2667,Z2667⟩,⟨Z3707,Z7760,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3763,(R Z7821 u116 116),(R u1 Z18 1)⟩,⟨(R u4 Z982 4),(R Z5405 u90 90),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1851 68),Z6454,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2740 117),Z7146,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4305 u90 90),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u87 Z1176 87),(R Z5544 u106 106),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2029,Z6766,Z2029,Z2029⟩,⟨(R u121 Z2930 121),Z7280,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z440,(R Z4671 u63 63),Z440,Z440⟩,⟨Z1388,(R Z5749 u63 63),Z1388,Z1388⟩,⟨Z2234,Z6906,Z2234,Z2234⟩,⟨Z3257,(R Z7432 u116 116),Z3257,Z3257⟩⟩,⟨⟨(R u15 Z707 15),(R Z5153 u106 106),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u96 Z1633 96),Z5990,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨Z2472,Z7039,Z2472,Z2472⟩,⟨Z3566,Z7646,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3805,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 (R u87 Z1053 87) 117),Z5450,(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨(R u117 (R u109 Z1917 109) 117),(R Z6594 u116 116),(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨(R u53 Z2760 53),Z7181,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z251,(R Z4365 u63 63),Z251,Z251⟩,⟨(R u96 (R u87 Z1217 87) 96),Z5573,(R u96 (R u87 Z1217 87) 96),(R u96 (R u87 Z1217 87) 96)⟩,⟨Z2064,Z6788,Z2064,Z2064⟩,⟨(R u57 Z2951 57),Z7311,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z541 u79 79),(R Z4719 u63 63),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u96 Z1427 96),(R Z5783 u106 106),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2267,Z6926,Z2267,Z2267⟩,⟨Z3331,Z7461,Z3331,Z3331⟩⟩,⟨⟨(R u15 Z723 15),(R Z5182 u63 63),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u1 Z1663 1),Z6106,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7062,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3591,(R Z7685 u116 116),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3862,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1101,Z5490,Z1101,Z1101⟩,⟨(R u110 Z1964 110),Z6721,(R u110 Z1964 110),(R u110 Z1964 110)⟩,⟨(R u53 Z2809 53),(R Z7200 u116 116),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4509 u63 63),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u121 Z1280 121),(R Z5665 u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 (R u109 Z2121 109) 121),Z6836,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R u57 Z3015 57),Z7354,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u68 Z577 68),(R Z5081 u90 90),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R Z1496 u125 125),Z5838,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u110 (R u109 Z2323 109) 110),Z6956,(R u110 (R u109 Z2323 109) 110),(R u110 (R u109 Z2323 109) 110)⟩,⟨Z3417,Z7509,Z3417,Z3417⟩⟩,⟨⟨(R u65 Z845 65),(R Z5336 u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1761,Z6194,Z1761,Z1761⟩,⟨Z2613,Z7085,Z2613,Z2613⟩,⟨Z3671,Z7735,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3954,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1127,(R Z5508 u63 63),Z1127,Z1127⟩,⟨Z2007,Z6745,Z2007,Z2007⟩,⟨Z2878,Z7245,Z2878,Z2878⟩⟩,⟨⟨(R u68 Z377 68),(R Z4578 u106 106),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1352,(R Z5701 u63 63),Z1352,Z1352⟩,⟨Z2198,(R Z6876 u116 116),Z2198,Z2198⟩,⟨Z3076,(R Z7390 u116 116),Z3076,Z3076⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z5108,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u96 Z1530 96),(R Z5862 u63 63),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u109 Z2429 109),Z6998,(R u109 Z2429 109),(R u109 Z2429 109)⟩,⟨Z3489,(R Z7576 u116 116),Z3489,Z3489⟩⟩,⟨⟨Z917,(R (R Z5376 u90 90) u106 106),Z917,Z917⟩,⟨Z1813,Z6310,Z1813,Z1813⟩,⟨Z2673,Z7120,Z2673,Z2673⟩,⟨Z3713,Z7777,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3782,(R Z7835 u116 116),(R u65 Z23 65)⟩,⟨(R u4 Z989 4),(R Z5412 u90 90),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1862 68),Z6494,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2745 117),Z7158,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z208 65),Z4314,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u87 Z1180 87),(R (R Z5550 u63 63) u106 106),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2038,Z6770,Z2038,Z2038⟩,⟨(R u121 Z2936 121),Z7294,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z464,(R Z4690 u63 63),Z464,Z464⟩,⟨Z1392,(R Z5755 u106 106),Z1392,Z1392⟩,⟨Z2238,Z6910,Z2238,Z2238⟩,⟨(R (R Z3261 u125 125) u128 128),Z7441,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u15 Z711 15),Z5159,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u96 Z1638 96),Z6009,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u110 Z2481 110),Z7044,(R u110 Z2481 110),(R u110 Z2481 110)⟩,⟨Z3572,Z7653,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3829,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 (R u87 Z1062 87) 117),Z5457,(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨(R Z1946 u46 46),Z6611,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u117 Z2780 117),(R Z7186 u116 116),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R Z276 u78 78),Z4386,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u96 Z1223 96),Z5578,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2073,Z6797,Z2073,Z2073⟩,⟨(R u57 Z2955 57),Z7333,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z546,(R Z4726 u63 63),Z546,Z546⟩,⟨Z1447,Z5796,Z1447,Z1447⟩,⟨Z2275,Z6932,Z2275,Z2275⟩,⟨Z3351,Z7471,Z3351,Z3351⟩⟩,⟨⟨(R u15 Z728 15),(R Z5189 u63 63),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u65 Z1700 65),Z6126,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7068,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3596,Z7694,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3868,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1108,Z5495,Z1108,Z1108⟩,⟨(R u110 Z1968 110),(R Z6729 u116 116),(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨(R u117 Z2835 117),Z7212,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u4 Z346 4),Z4528,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1300,(R (R Z5671 u63 63) u106 106),Z1300,Z1300⟩,⟨(R u121 (R u109 Z2128 109) 121),Z6845,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u121 Z3029 121),(R Z7360 u116 116),(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨(R u68 Z586 68),(R Z5085 u90 90),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1500,Z5844,Z1500,Z1500⟩,⟨(R (R u109 Z2347 109) u125 125),Z6973,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,⟨Z3428,Z7522,Z3428,Z3428⟩⟩,⟨⟨Z869,(R (R Z5353 u90 90) u106 106),Z869,Z869⟩,⟨Z1765,(R Z6226 u116 116),Z1765,Z1765⟩,⟨Z2639,Z7096,Z2639,Z2639⟩,⟨Z3679,Z7743,Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4171,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u87 Z1158 87),Z5526,(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨Z2012,Z6750,Z2012,Z2012⟩,⟨(R (R Z2906 u116 116) u128 128),Z7251,(R (R Z2906 u116 116) u128 128),(R (R Z2906 u116 116) u128 128)⟩⟩,⟨⟨(R u1 Z389 1),Z4596,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1365,(R Z5707 u63 63),Z1365,Z1365⟩,⟨Z2213,Z6886,Z2213,Z2213⟩,⟨(R (R Z3100 u116 116) u128 128),Z7401,(R (R Z3100 u116 116) u128 128),(R (R Z3100 u116 116) u128 128)⟩⟩,⟨⟨(R u14 Z657 14),Z5113,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1553,(R Z5867 u63 63),Z1553,Z1553⟩,⟨(R u109 Z2438 109),Z7006,(R u109 Z2438 109),(R u109 Z2438 109)⟩,⟨Z3505,Z7602,Z3505,Z3505⟩⟩,⟨⟨(R u87 Z948 87),(R Z5383 u90 90),(R u87 Z948 87),(R u87 Z948 87)⟩,⟨Z1817,(R Z6342 u116 116),Z1817,Z1817⟩,⟨Z2690,(R Z7126 u116 116),Z2690,Z2690⟩,⟨Z3719,Z7784,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3787,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u68 Z1004 68),(R (R Z5416 u63 63) u90 90),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 Z1900 117),(R Z6526 u116 116),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R (R u117 Z2752 117) u125 125),(R Z7165 u116 116),(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩⟩,⟨⟨(R u65 Z218 65),Z4334,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R (R Z1203 u23 23) u32 32),(R Z5558 u63 63),(R (R Z1203 u23 23) u32 32),(R (R Z1203 u23 23) u32 32)⟩,⟨Z2053,Z6776,Z2053,Z2053⟩,⟨(R u121 Z2943 121),Z7298,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R (R (R Z492 u78 78) u90 90) u106 106),Z4698,(R (R (R Z492 u78 78) u90 90) u106 106),(R (R (R Z492 u78 78) u90 90) u106 106)⟩,⟨Z1409,(R Z5769 u106 106),Z1409,Z1409⟩,⟨Z2242,(R Z6915 u116 116),Z2242,Z2242⟩,⟨(R u64 Z3278 64),Z7450,(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩,⟨⟨(R u15 Z715 15),Z5173,(R u15 Z715 15),(R u15 Z715 15)⟩,⟨(R u96 Z1646 96),Z6034,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2487,Z7050,Z2487,Z2487⟩,⟨Z3579,(R Z7658 u116 116),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z88,Z3837,Z88,Z88⟩,⟨(R u117 Z1069 117),(R Z5469 u106 106),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z1950 u46 46),(R Z6666 u116 116),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u117 Z2784 117),Z7191,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z281,(R Z4418 u63 63),Z281,Z281⟩,⟨(R u57 Z1239 57),Z5582,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2079,Z6819,Z2079,Z2079⟩,⟨(R u121 Z2977 121),Z7340,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4730 u63 63),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1471,Z5800,Z1471,Z1471⟩,⟨Z2287,Z6937,Z2287,Z2287⟩,⟨Z3357,(R Z7477 u116 116),Z3357,Z3357⟩⟩,⟨⟨(R u15 (R u14 Z760 14) 15),(R (R Z5317 u90 90) u106 106),(R u15 (R u14 Z760 14) 15),(R u15 (R u14 Z760 14) 15)⟩,⟨Z1723,Z6146,Z1723,Z1723⟩,⟨Z2582,Z7072,Z2582,Z2582⟩,⟨Z3633,(R Z7703 u116 116),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3876,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨Z1116,Z5499,Z1116,Z1116⟩,⟨Z1982,Z6735,Z1982,Z1982⟩,⟨(R u117 (R u87 Z2845 87) 117),Z7229,(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩⟩,⟨⟨(R u4 Z353 4),Z4542,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1311,Z5677,Z1311,Z1311⟩,⟨(R Z2159 u46 46),Z6853,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z3039 121),Z7367,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u68 Z592 68),Z5095,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u14 Z1508 14),Z5848,(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨(R u110 Z2388 110),Z6979,(R u110 Z2388 110),(R u110 Z2388 110)⟩,⟨Z3455,(R Z7529 u116 116),Z3455,Z3455⟩⟩,⟨⟨Z882,(R (R Z5362 u63 63) u90 90),Z882,Z882⟩,⟨Z1788,Z6262,Z1788,Z1788⟩,⟨(R Z2661 u116 116),Z7108,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3689,Z7751,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4183,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u87 Z1164 87),(R Z5531 u63 63),(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨Z2021,Z6754,Z2021,Z2021⟩,⟨(R (R Z2910 u116 116) u128 128),Z7258,(R (R Z2910 u116 116) u128 128),(R (R Z2910 u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z421 65),Z4610,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1373,Z5722,Z1373,Z1373⟩,⟨Z2219,Z6892,Z2219,Z2219⟩,⟨(R (R Z3104 u116 116) u128 128),Z7414,(R (R Z3104 u116 116) u128 128),(R (R Z3104 u116 116) u128 128)⟩⟩,⟨⟨(R u14 Z664 14),Z5132,(R u14 Z664 14),(R u14 Z664 14)⟩,⟨(R u96 Z1583 96),(R Z5871 u63 63),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R Z2452 u79 79),Z7019,(R Z2452 u79 79),(R Z2452 u79 79)⟩,⟨Z3534,Z7620,Z3534,Z3534⟩⟩,⟨⟨(R u87 Z956 87),(R (R Z5389 u63 63) u90 90),(R u87 Z956 87),(R u87 Z956 87)⟩,⟨(R u4 Z1828 4),Z6362,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2725 53),Z7132,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3726,Z7797,Z3726,Z3726⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3756,(R Z7810 u116 116),(R u1 Z9 1)⟩,⟨(R u4 Z976 4),(R Z5401 u90 90),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1837 4),Z6422,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2736 53),Z7140,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z173 68),(R Z4301 u90 90),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u87 Z1172 87),Z5538,(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨Z2026,Z6759,Z2026,Z2026⟩,⟨(R u57 Z2927 57),Z7269,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4665,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1381,(R Z5742 u63 63),Z1381,Z1381⟩,⟨Z2228,Z6901,Z2228,Z2228⟩,⟨(R u110 Z3203 110),Z7427,(R u110 Z3203 110),(R u110 Z3203 110)⟩⟩,⟨⟨(R (R u14 Z677 14) u46 46),(R Z5147 u63 63),(R (R u14 Z677 14) u46 46),(R (R u14 Z677 14) u46 46)⟩,⟨Z1592,Z5970,Z1592,Z1592⟩,⟨Z2463,(R Z7034 u116 116),Z2463,Z2463⟩,⟨Z3550,Z7643,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3800,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1023,(R Z5430 u63 63),Z1023,Z1023⟩,⟨(R u117 (R u109 Z1911 109) 117),(R Z6562 u116 116),(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨(R u53 Z2757 53),Z7178,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u14 Z242 14),Z4358,(R u14 Z242 14),(R u14 Z242 14)⟩,⟨(R u87 Z1212 87),Z5570,(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨Z2060,Z6783,Z2060,Z2060⟩,⟨(R u57 Z2948 57),Z7304,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z529,Z4713,Z529,Z529⟩,⟨(R Z1420 u32 32),(R Z5775 u106 106),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2264,Z6923,Z2264,Z2264⟩,⟨Z3317,Z7456,Z3317,Z3317⟩⟩,⟨⟨(R u15 Z720 15),Z5178,(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R (R u96 Z1656 96) u128 128),Z6078,(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨Z2498,Z7058,Z2498,Z2498⟩,⟨Z3586,Z7670,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3859,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1093,(R Z5480 u63 63),Z1093,Z1093⟩,⟨(R u110 Z1959 110),Z6715,(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨(R u117 Z2789 117),Z7196,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R Z329 u79 79),Z4493,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R u121 Z1276 121),Z5660,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2086 57),Z6829,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3003 57),Z7348,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u4 Z564 4),(R Z5076 u90 90),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1481,(R Z5813 u63 63),Z1481,Z1481⟩,⟨Z2293,(R Z6944 u116 116),Z2293,Z2293⟩,⟨Z3382,Z7501,Z3382,Z3382⟩⟩,⟨⟨(R u1 Z814 1),(R Z5333 u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1738,Z6170,Z1738,Z1738⟩,⟨(R Z2608 u116 116),Z7079,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3645,(R Z7730 u116 116),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3890,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1124,(R Z5505 u63 63),Z1124,Z1124⟩,⟨Z2000,Z6740,Z2000,Z2000⟩,⟨(R u64 Z2874 64),Z7239,(R u64 Z2874 64),(R u64 Z2874 64)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4562 u106 106),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1346,(R Z5692 u63 63),Z1346,Z1346⟩,⟨Z2193,Z6871,Z2193,Z2193⟩,⟨(R u64 Z3070 64),Z7385,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u15 (R u14 Z602 14) 15),Z5103,(R u15 (R u14 Z602 14) 15),(R u15 (R u14 Z602 14) 15)⟩,⟨(R u14 Z1519 14),(R Z5856 u63 63),(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨(R u15 Z2410 15),Z6992,(R u15 Z2410 15),(R u15 Z2410 15)⟩,⟨Z3464,Z7567,Z3464,Z3464⟩⟩,⟨⟨(R Z914 u90 90),(R (R Z5372 u63 63) u90 90),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1799,Z6294,Z1799,Z1799⟩,⟨Z2668,(R Z7116 u116 116),Z2668,Z2668⟩,⟨Z3708,(R Z7761 u116 116),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3775,Z7824,(R u65 Z20 65)⟩,⟨(R u4 Z984 4),(R (R Z5407 u63 63) u90 90),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1853 68),Z6462,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2741 117),Z7149,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z202 65),(R (R Z4309 u63 63) u90 90),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u87 Z1177 87),(R Z5546 u106 106),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2030,Z6767,Z2030,Z2030⟩,⟨(R u121 Z2932 121),(R Z7281 u116 116),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u14 Z452 14),(R Z4672 u63 63),(R u14 Z452 14),(R u14 Z452 14)⟩,⟨Z1389,(R Z5751 u63 63),Z1389,Z1389⟩,⟨Z2235,Z6907,Z2235,Z2235⟩,⟨(R (R Z3258 u125 125) u128 128),Z7434,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u15 Z708 15),(R Z5154 u106 106),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u96 Z1634 96),Z5998,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R u64 Z2473 64),Z7040,(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨Z3568,Z7647,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3806,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1056 117),Z5451,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1924,Z6602,Z1924,Z1924⟩,⟨(R u53 Z2761 53),Z7182,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z264,(R Z4366 u63 63),Z264,Z264⟩,⟨(R u96 Z1219 96),Z5574,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2065,Z6790,Z2065,Z2065⟩,⟨(R u57 Z2952 57),Z7321,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z543,(R Z4720 u63 63),Z543,Z543⟩,⟨(R u96 Z1438 96),(R (R Z5785 u63 63) u106 106),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2268,Z6927,Z2268,Z2268⟩,⟨Z3333,Z7465,Z3333,Z3333⟩⟩,⟨⟨(R u15 Z724 15),(R Z5186 u63 63),(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R u65 Z1689 65),Z6110,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7063,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3593,Z7688,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3863,(R u4 Z143 4),(R u4 Z143 4)⟩,⟨Z1102,Z5491,Z1102,Z1102⟩,⟨(R u110 Z1965 110),Z6722,(R u110 Z1965 110),(R u110 Z1965 110)⟩,⟨(R u53 Z2818 53),Z7204,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4510 u63 63),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1282 u90 90),(R Z5668 u106 106),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u121 Z2123 121),Z6839,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3026 121),Z7356,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u68 Z580 68),(R Z5082 u90 90),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1497 u125 125),Z5839,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u110 (R u109 Z2325 109) 110),Z6961,(R u110 (R u109 Z2325 109) 110),(R u110 (R u109 Z2325 109) 110)⟩,⟨Z3422,Z7512,Z3422,Z3422⟩⟩,⟨⟨(R u65 Z849 65),(R Z5337 u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1762 u106 106),Z6202,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2623,Z7086,Z2623,Z2623⟩,⟨Z3674,Z7736,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4148,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1128,Z5521,Z1128,Z1128⟩,⟨Z2008,(R Z6746 u116 116),Z2008,Z2008⟩,⟨(R u64 Z2879 64),Z7248,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4581 u106 106),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1358,Z5702,Z1358,Z1358⟩,⟨Z2207,(R Z6881 u116 116),Z2207,Z2207⟩,⟨Z3088,(R Z7395 u116 116),Z3088,Z3088⟩⟩,⟨⟨(R u14 Z653 14),Z5110,(R u14 Z653 14),(R u14 Z653 14)⟩,⟨Z1535,Z5863,Z1535,Z1535⟩,⟨(R u109 Z2430 109),(R Z6999 u116 116),(R u109 Z2430 109),(R u109 Z2430 109)⟩,⟨Z3491,Z7578,Z3491,Z3491⟩⟩,⟨⟨(R Z938 u23 23),(R (R Z5378 u90 90) u106 106),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨Z1814,Z6318,Z1814,Z1814⟩,⟨Z2675,Z7122,Z2675,Z2675⟩,⟨Z3715,Z7779,Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3783,(R Z7840 u116 116),(R u65 Z24 65)⟩,⟨(R u4 Z990 4),(R Z5413 u90 90),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z1865 u116 116),Z6498,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u117 Z2747 117),Z7160,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z212 65),Z4326,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u87 Z1181 87),Z5552,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2042,Z6772,Z2042,Z2042⟩,⟨(R u121 Z2937 121),Z7295,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z4692 u63 63),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1393,(R Z5757 u106 106),Z1393,Z1393⟩,⟨Z2239,Z6911,Z2239,Z2239⟩,⟨(R Z3263 u125 125),Z7444,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u15 Z712 15),Z5162,(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R u96 Z1640 96),Z6010,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u110 Z2482 110),Z7046,(R u110 Z2482 110),(R u110 Z2482 110)⟩,⟨Z3574,Z7654,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3830,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 (R u87 Z1064 87) 117),Z5460,(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨Z1947,Z6618,Z1947,Z1947⟩,⟨(R u117 Z2781 117),Z7188,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z277,Z4398,Z277,Z277⟩,⟨(R u96 Z1226 96),Z5579,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2076,Z6803,Z2076,Z2076⟩,⟨(R u57 Z2956 57),Z7334,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4727 u63 63),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1450,Z5797,Z1450,Z1450⟩,⟨Z2276,Z6934,Z2276,Z2276⟩,⟨Z3352,(R Z7472 u116 116),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z731 15),(R Z5191 u63 63),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1706,Z6130,Z1706,Z1706⟩,⟨Z2560,Z7069,Z2560,Z2560⟩,⟨Z3613,(R Z7695 u116 116),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3873,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1110,Z5496,Z1110,Z1110⟩,⟨(R u110 Z1970 110),Z6731,(R u110 Z1970 110),(R u110 Z1970 110)⟩,⟨(R u117 (R u87 Z2836 87) 117),Z7217,(R u117 (R u87 Z2836 87) 117),(R u117 (R u87 Z2836 87) 117)⟩⟩,⟨⟨(R u4 Z347 4),Z4533,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1302,Z5673,Z1302,Z1302⟩,⟨Z2151,(R Z6846 u116 116),Z2151,Z2151⟩,⟨(R u121 Z3036 121),Z7362,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u68 Z587 68),(R Z5086 u90 90),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1505,Z5845,Z1505,Z1505⟩,⟨(R u110 (R u109 Z2376 109) 110),Z6974,(R u110 (R u109 Z2376 109) 110),(R u110 (R u109 Z2376 109) 110)⟩,⟨Z3430,Z7525,Z3430,Z3430⟩⟩,⟨⟨Z873,(R Z5354 u90 90),Z873,Z873⟩,⟨Z1771,Z6234,Z1771,Z1771⟩,⟨Z2658,Z7098,Z2658,Z2658⟩,⟨Z3682,Z7745,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4175,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u87 Z1160 87),Z5527,(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨Z2013,Z6751,Z2013,Z2013⟩,⟨(R (R Z2907 u116 116) u128 128),Z7252,(R (R Z2907 u116 116) u128 128),(R (R Z2907 u116 116) u128 128)⟩⟩,⟨⟨(R u1 Z398 1),Z4601,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1367,(R Z5708 u106 106),Z1367,Z1367⟩,⟨Z2214,Z6889,Z2214,Z2214⟩,⟨(R Z3101 u128 128),Z7402,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u14 Z658 14),(R Z5114 u63 63),(R u14 Z658 14),(R u14 Z658 14)⟩,⟨(R u15 Z1565 15),(R Z5868 u63 63),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R u109 Z2439 109),Z7009,(R u109 Z2439 109),(R u109 Z2439 109)⟩,⟨Z3506,Z7609,Z3506,Z3506⟩⟩,⟨⟨(R u87 Z950 87),(R Z5384 u90 90),(R u87 Z950 87),(R u87 Z950 87)⟩,⟨Z1818,Z6350,Z1818,Z1818⟩,⟨Z2692,Z7128,Z2692,Z2692⟩,⟨Z3721,(R Z7785 u116 116),Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3789,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1008 68),(R (R Z5417 u63 63) u90 90),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 Z1903 117),Z6534,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2753,Z7173,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z219 65),Z4346,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R Z1205 u23 23),Z5566,(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨Z2055,(R Z6777 u116 116),Z2055,Z2055⟩,⟨(R u121 Z2944 121),Z7299,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z493,Z4701,Z493,Z493⟩,⟨Z1410,(R Z5770 u106 106),Z1410,Z1410⟩,⟨Z2243,Z6917,Z2243,Z2243⟩,⟨(R u64 Z3281 64),(R Z7451 u116 116),(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩,⟨⟨(R u15 Z716 15),Z5174,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u96 Z1649 96),Z6038,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2489,Z7053,Z2489,Z2489⟩,⟨Z3581,Z7660,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3839,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1076,(R (R Z5472 u63 63) u106 106),Z1076,Z1076⟩,⟨(R u110 Z1952 110),(R Z6682 u116 116),(R u110 Z1952 110),(R u110 Z1952 110)⟩,⟨(R u117 Z2785 117),Z7192,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u15 Z290 15),(R Z4420 u63 63),(R u15 Z290 15),(R u15 Z290 15)⟩,⟨(R u57 Z1242 57),(R Z5583 u63 63),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2080,Z6820,Z2080,Z2080⟩,⟨(R (R Z2998 u90 90) u106 106),(R Z7341 u116 116),(R (R Z2998 u90 90) u106 106),(R (R Z2998 u90 90) u106 106)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4731 u63 63),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1472,(R Z5801 u63 63),Z1472,Z1472⟩,⟨(R Z2289 u106 106),Z6938,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3359,Z7480,Z3359,Z3359⟩⟩,⟨⟨(R u15 (R u14 Z762 14) 15),(R Z5320 u90 90),(R u15 (R u14 Z762 14) 15),(R u15 (R u14 Z762 14) 15)⟩,⟨Z1729,Z6149,Z1729,Z1729⟩,⟨Z2585,Z7073,Z2585,Z2585⟩,⟨Z3635,Z7712,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3877,(R u4 Z151 4),(R u4 Z151 4)⟩,⟨Z1118,Z5500,Z1118,Z1118⟩,⟨Z1984,Z6736,Z1984,Z1984⟩,⟨(R u117 Z2846 117),Z7232,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4550 u63 63),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1312,Z5678,Z1312,Z1312⟩,⟨Z2160,(R Z6854 u116 116),Z2160,Z2160⟩,⟨(R u121 Z3040 121),(R Z7368 u116 116),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨Z595,Z5096,Z595,Z595⟩,⟨Z1509,(R Z5849 u63 63),Z1509,Z1509⟩,⟨(R u110 (R (R Z2400 u78 78) u106 106) 110),(R Z6980 u116 116),(R u110 (R (R Z2400 u78 78) u106 106) 110),(R u110 (R (R Z2400 u78 78) u106 106) 110)⟩,⟨Z3456,Z7534,Z3456,Z3456⟩⟩,⟨⟨Z885,(R Z5366 u90 90),Z885,Z885⟩,⟨Z1789,Z6266,Z1789,Z1789⟩,⟨(R Z2662 u116 116),Z7109,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3691,Z7754,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4186 u63 63),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u87 Z1165 87),Z5533,(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨Z2022,Z6755,Z2022,Z2022⟩,⟨(R (R Z2911 u116 116) u128 128),Z7259,(R (R Z2911 u116 116) u128 128),(R (R Z2911 u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z422 65),Z4613,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1375,(R Z5724 u63 63),Z1375,Z1375⟩,⟨Z2220,Z6895,Z2220,Z2220⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7420,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u14 Z666 14),Z5134,(R u14 Z666 14),(R u14 Z666 14)⟩,⟨(R u96 (R u87 Z1584 87) 96),(R Z5872 u63 63),(R u96 (R u87 Z1584 87) 96),(R u96 (R u87 Z1584 87) 96)⟩,⟨Z2454,(R Z7020 u116 116),Z2454,Z2454⟩,⟨Z3545,Z7624,Z3545,Z3545⟩⟩,⟨⟨(R u87 Z961 87),(R Z5397 u90 90),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R u4 Z1831 4),Z6370,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2728 53),Z7134,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3727,Z7803,Z3727,Z3727⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31101 ok31101)
