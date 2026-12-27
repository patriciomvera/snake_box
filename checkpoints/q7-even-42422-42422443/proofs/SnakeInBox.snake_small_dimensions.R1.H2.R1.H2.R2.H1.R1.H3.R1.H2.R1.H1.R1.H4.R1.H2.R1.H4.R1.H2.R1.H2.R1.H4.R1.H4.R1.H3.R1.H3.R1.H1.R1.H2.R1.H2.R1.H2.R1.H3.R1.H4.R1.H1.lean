import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1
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
private def s33015 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3375437) (lf 7231844337501482516506) (lf 90117)) (node (lf 1384489) (lf 138553767010404) (lf 1384489) (lf 1384489)) (node (lf 13758980291) (lf 1026932871938080844) (lf 13758980291) (lf 13758980291)) (node (lf 62129454227497) (lf 15235416144) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 9597722763) (lf 3424627) (lf 104464342564896) (lf 9597722763)) (node (lf 105015105904807) (lf 1117005965339246636) (lf 105015105904807) (lf 105015105904807)) (node (lf 62127843434573) (lf 1035953265466703956) (lf 62127843434573) (lf 62127843434573)) (node (lf 8523735119) (lf 101164465455116) (lf 8523735119) (lf 8523735119))) (node (node (lf 12013723795) (lf 138550143148078) (lf 7969849227131725791292) (lf 12013723795)) (node (lf 16711622809) (lf 8265105211006091182126) (lf 16711622809) (lf 16711622809)) (node (lf 14564384919) (lf 1022399588180606988) (lf 14564384919) (lf 14564384919)) (node (lf 8121147447) (lf 87970459942926) (lf 8121147447) (lf 8121147447))) (node (node (lf 6241394701) (lf 138552156414028) (lf 6241394701) (lf 6241394701)) (node (lf 13624729795) (lf 1117019159478976566) (lf 13624729795) (lf 13624729795)) (node (lf 53332555800657) (lf 1022408385615937568) (lf 53332555800657) (lf 53332555800657)) (node (lf 3195149) (lf 7674701299961603538964) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1204363) (lf 3391829) (lf 7969822186842263846938) (lf 1204363)) (node (lf 12416524453) (lf 1144040758250029158) (lf 12416524453) (lf 12416524453)) (node (lf 100344827939107644646129676) (lf 1135030265090670668) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 9150666052579048063176) (lf 8117206980551277395980) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 112159649513604) (lf 3408255) (lf 7305658340891777351716) (lf 112159649513604)) (node (lf 11879702697) (lf 1080987063388209196) (lf 11879702697) (lf 11879702697)) (node (lf 132505178595533) (lf 8855446079352376918102) (lf 132505178595533) (lf 132505178595533)) (node (lf 13577312605488510992432) (lf 8117504218126684389388) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 83573018345606) (lf 126452897726518) (lf 7969885257028256448574) (lf 83573018345606)) (node (lf 855787295844221098) (lf 1144052855495180334) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 66526426865737) (lf 1022399588314824718) (lf 66526426865737) (lf 66526426865737)) (node (lf 66527500640313) (lf 7305793436785970806798) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1812127759) (lf 125351037140999) (lf 1812127759) (lf 1812127759)) (node (lf 1026930679425286276) (lf 9150503897146556252218) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 123709890961617) (lf 1044959919126413348) (lf 123709890961617) (lf 123709890961617)) (node (lf 3490079) (lf 7231817313704694988822) (lf 3490079) (lf 3490079)))) (node (node (node (lf 122887) (lf 3375457) (lf 8560262112390119358490) (lf 122887)) (node (lf 12550758563) (lf 139654889267326) (lf 12550758563) (lf 12550758563)) (node (lf 130306960629901) (lf 1117005965339295822) (lf 130306960629901) (lf 130306960629901)) (node (lf 1941731) (lf 7969669056758351577100) (lf 1941731) (lf 1941731))) (node (node (lf 927837190347636870) (lf 123151745122309) (lf 7969885243834116915238) (lf 927837190347636870)) (node (lf 12685090981) (lf 138555109081132) (lf 12685090981) (lf 12685090981)) (node (lf 8855446076609906933904) (lf 8855464099248444571744) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 958547) (lf 5682272792713718054926) (lf 958547) (lf 958547))) (node (node (lf 10268893333) (lf 102263507550266) (lf 127556503011396) (lf 10268893333)) (node (lf 69823216705583) (lf 138552155930678) (lf 69823216705583) (lf 69823216705583)) (node (lf 1117012018962432152) (lf 1022438071625023508) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 139104664395965) (lf 7010438369321756573716) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 15100813457) (lf 1008923973335646294) (lf 15100813457) (lf 15100813457)) (node (lf 8486466154191170060422) (lf 8265105217603160948794) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 107598678076771388835266596) (lf 1022435874480783408) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3178801) (lf 7010510428015306260502) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1384583) (lf 3539303) (lf 8117360113933724549152) (lf 1384583)) (node (lf 26941189316623) (lf 1026922976333217836) (lf 26941189316623) (lf 26941189316623)) (node (lf 14027448523) (lf 8855473096552094679118) (lf 14027448523) (lf 14027448523)) (node (lf 7315497005) (lf 8117288045344570212364) (lf 7315497005) (lf 7315497005))) (node (node (lf 10805715085) (lf 139647037456428) (lf 114361021104176) (lf 10805715085)) (node (lf 34638307581975) (lf 7896044228741662457902) (lf 34638307581975) (lf 34638307581975)) (node (lf 48933972254741) (lf 9372026978707803340900) (lf 48933972254741) (lf 48933972254741)) (node (lf 1728691) (lf 6936669404126758780942) (lf 1728691) (lf 1728691))) (node (node (lf 12550627467) (lf 138550948454458) (lf 12550627467) (lf 12550627467)) (node (lf 12819243169) (lf 1035945568885194806) (lf 12819243169) (lf 12819243169)) (node (lf 16980386013) (lf 10067140630) (lf 16980386013) (lf 16980386013)) (node (lf 140204243271870) (lf 8117288049742616723476) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 1368103) (lf 1080987063388209159) (lf 1368103) (lf 1368103)) (node (lf 14027399367) (lf 9371972912422530613306) (lf 14027399367) (lf 14027399367)) (node (lf 135805324288199) (lf 990896378270679102) (lf 135805324288199) (lf 135805324288199)) (node (lf 3440955) (lf 7969849206241004863510) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 548875) (lf 3490125) (lf 8117288053041151606810) (lf 548875)) (node (lf 7046766631) (lf 1144039658134208519) (lf 7046766631) (lf 7046766631)) (node (lf 1695947) (lf 138552155996236) (lf 1695947) (lf 1695947)) (node (lf 66528037642281) (lf 15235481688) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 10403045515) (lf 3252619) (lf 107762877497376) (lf 10403045515)) (node (lf 7010555477762724118670) (lf 125351037141036) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 53331750412305) (lf 1144039658134208596) (lf 53331750412305) (lf 53331750412305)) (node (lf 17114734831) (lf 8117414146134136815628) (lf 17114734831) (lf 17114734831))) (node (node (lf 7748434236364146507923) (lf 102263641554998) (lf 8560172059089269456956) (lf 7748434236364146507923)) (node (lf 34638710399027) (lf 9150593962542034059310) (lf 34638710399027) (lf 34638710399027)) (node (lf 14430134423) (lf 1022408384273760268) (lf 14430134423) (lf 14430134423)) (node (lf 7986798679) (lf 91268994875406) (lf 7986798679) (lf 7986798679))) (node (node (lf 6241624085) (lf 963883579015348302) (lf 6241624085) (lf 6241624085)) (node (lf 46734412128323) (lf 138554572144694) (lf 46734412128323) (lf 46734412128323)) (node (lf 1585320401323098192) (lf 1022421579755667488) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3326229) (lf 8560172037099036901396) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1597587) (lf 3359063) (lf 103364428267546) (lf 1597587)) (node (lf 15637881001) (lf 138554572316784) (lf 15637881001) (lf 15637881001)) (node (lf 121509793849541) (lf 9150611993433217990732) (lf 121509793849541) (lf 121509793849541)) (node (lf 9150666052579047833768) (lf 6051198665889813790732) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 5301739535) (lf 3539327) (lf 103365099356196) (lf 5301739535)) (node (lf 16174686353) (lf 1035953265466703916) (lf 16174686353) (lf 16174686353)) (node (lf 132505178595473) (lf 8486529212276024311894) (lf 132505178595473) (lf 132505178595473)) (node (lf 132507192074417) (lf 8560280119092047478796) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 117657878806662) (lf 131950455947318) (lf 8117540274411494113342) (lf 117657878806662)) (node (lf 855786745484361882) (lf 1026922976333217846) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 103971162662587912732344344) (lf 1022420479036063758) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 13872496542763149099064) (lf 107761669537806) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 1288063580436119574) (lf 126452897726548) (lf 1288063580436119574) (lf 1288063580436119574)) (node (lf 56630687899719) (lf 8486430117691059191866) (lf 56630687899719) (lf 56630687899719)) (node (lf 1013430876934635680) (lf 1022420480646676518) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3326245) (lf 8117261029244364079126) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1171591) (lf 3490145) (lf 6493992592248802672672) (lf 1171591)) (node (lf 33538393350181) (lf 1026916379263352876) (lf 33538393350181) (lf 33538393350181)) (node (lf 8707854109071898132620) (lf 9150548944137946316878) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1958091) (lf 6125012663782550487052) (lf 1958091) (lf 1958091))) (node (node (lf 3288473615) (lf 125353251864620) (lf 120957419880486) (lf 3288473615)) (node (lf 16443187349) (lf 918829986595913774) (lf 16443187349) (lf 16443187349)) (node (lf 5704933443) (lf 9150621011627589025888) (lf 5704933443) (lf 5704933443)) (node (lf 811059) (lf 7010438366023221690382) (lf 811059) (lf 811059))) (node (node (lf 10805780629) (lf 1008908577555300357) (lf 8560262136579375169606) (lf 10805780629)) (node (lf 8523341879) (lf 1026933971449659446) (lf 8523341879) (lf 8523341879)) (node (lf 1810635) (lf 1022401787874983958) (lf 1810635) (lf 1810635)) (node (lf 139104597278908) (lf 6493947549655459119124) (lf 139104597278908) (lf 139104597278908))) (node (node (lf 11208532131) (lf 1035945571099918422) (lf 11208532131) (lf 11208532131)) (node (lf 4899528773) (lf 9150548933142830039098) (lf 4899528773) (lf 4899528773)) (node (lf 128108474179749) (lf 1022421581366280248) (lf 128108474179749) (lf 128108474179749)) (node (lf 3309873) (lf 91269531746326) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1384581) (lf 3457387) (lf 7674674284960909033504) (lf 1384581)) (node (lf 91277957880799342247591950) (lf 112155823800364) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 114912858267791) (lf 1135039061318041678) (lf 114912858267791) (lf 114912858267791)) (node (lf 16980484325) (lf 6936723446222775697420) (lf 16980484325) (lf 16980484325))) (node (node (lf 14027071633) (lf 95666571755566) (lf 7010609525898806263864) (lf 14027071633)) (node (lf 93696104730988573316399126) (lf 8855274920576303972398) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 102762974726248130400632852) (lf 9150666050922397696102) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8121131093) (lf 7674539167076483022862) (lf 8121131093) (lf 8121131093))) (node (node (lf 4093911067) (lf 112159112200268) (lf 4093911067) (lf 4093911067)) (node (lf 12416589985) (lf 1026943867054456886) (lf 12416589985) (lf 12416589985)) (node (lf 1843415) (lf 1022413882771505178) (lf 1843415) (lf 1843415)) (node (lf 3416479) (lf 6789149498030877360148) (lf 3416479) (lf 3416479))) (node (node (lf 30239724199971) (lf 138553498271751) (lf 30239724199971) (lf 30239724199971)) (node (lf 14564270277) (lf 9371981919621785370682) (lf 14564270277) (lf 14564270277)) (node (lf 9076870068535266394278) (lf 1022425980218163268) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3350935) (lf 7674737329858134196246) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1138821) (lf 3440975) (lf 6789149501329412243482) (lf 1138821)) (node (lf 3825606697) (lf 1080990363466727526) (lf 3825606697) (lf 3825606697)) (node (lf 1679437) (lf 8486466156383682871372) (lf 1679437) (lf 1679437)) (node (lf 136905372803303) (lf 15571116136) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 13624369291) (lf 3449251) (lf 8117504229121800667168) (lf 13624369291)) (node (lf 8781505959783715618958) (lf 139646433132588) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 62127843418129) (lf 1144040757645852756) (lf 62127843418129) (lf 62127843418129)) (node (lf 16040911055) (lf 7969849200743446724620) (lf 16040911055) (lf 16040911055))) (node (node (lf 83572884127876) (lf 113258623778870) (lf 8117504244514963456060) (lf 83572884127876)) (node (lf 94905178124558541550600218) (lf 9371972905825460846638) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9076770979996205891734) (lf 1022421578413490188) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16712130791) (lf 96766553096206) (lf 16712130791) (lf 16712130791))) (node (node (lf 10478164998019837231116) (lf 138552290164741) (lf 10478164998019837231116) (lf 10478164998019837231116)) (node (lf 55531042086981) (lf 139654889193526) (lf 55531042086981) (lf 55531042086981)) (node (lf 1585320401054597152) (lf 1022435873407041568) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3326231) (lf 114359142055956) (lf 3326231) (lf 3326231)))) (node (node (node (lf 172037) (lf 3490135) (lf 7969849208440028119066) (lf 172037)) (node (lf 3154468899) (lf 138555109081093) (lf 3154468899) (lf 3154468899)) (node (lf 130306155323589) (lf 1135033563625603148) (lf 130306155323589) (lf 130306155323589)) (node (lf 892971) (lf 7010429357724455305228) (lf 892971) (lf 892971))) (node (node (lf 81605370723237347941498886) (lf 95666437472300) (lf 127554355527716) (lf 81605370723237347941498886)) (node (lf 1532083) (lf 1144039658134208556) (lf 1532083) (lf 1532083)) (node (lf 123709085556881) (lf 1135033564296691798) (lf 123709085556881) (lf 123709085556881)) (node (lf 132507057660081) (lf 5682263785514463297550) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 3825410071) (lf 16912523318) (lf 127556100358206) (lf 3825410071)) (node (lf 16980091067) (lf 138550947823670) (lf 16980091067) (lf 16980091067)) (node (lf 136904298930391) (lf 1022401787740766228) (lf 136904298930391) (lf 136904298930391)) (node (lf 1121531563521933528) (lf 8117504219226196017166) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1318945) (lf 136347495596039) (lf 1318945) (lf 1318945)) (node (lf 98530627489893313900199942) (lf 9371873833230728282170) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1892579) (lf 1022435873809694758) (lf 1892579) (lf 1892579)) (node (lf 3457325) (lf 7010483406417541988374) (lf 3457325) (lf 3457325)))) (node (node (node (lf 204817) (lf 3424613) (lf 7969732118148251156512) (lf 204817)) (node (lf 90671650296583557193433100) (lf 113254932594732) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 44535523139655) (lf 8486511193479468286030) (lf 44535523139655) (lf 44535523139655)) (node (lf 1663147) (lf 84671790792716) (lf 1663147) (lf 1663147))) (node (node (lf 5435957261) (lf 131950321729580) (lf 103365904662576) (lf 5435957261)) (node (lf 1098981675520901268) (lf 1026916379263418414) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 14430134419) (lf 1135039062526001248) (lf 14430134419) (lf 14430134419)) (node (lf 2007267) (lf 7969669057857863204878) (lf 2007267) (lf 2007267))) (node (node (lf 14563942553) (lf 1026922978682372154) (lf 8560262142076933308496) (lf 14563942553)) (node (lf 17114325167) (lf 1144027563506122806) (lf 17114325167) (lf 17114325167)) (node (lf 1663131) (lf 1022420479572934678) (lf 1663131) (lf 1663131)) (node (lf 1720444884832141422) (lf 8117261028144852451348) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 12013854883) (lf 138552827486294) (lf 12013854883) (lf 12013854883)) (node (lf 5436416069) (lf 8855446063959214129210) (lf 5436416069) (lf 5436416069)) (node (lf 9003074083391570215076) (lf 1022424880169648188) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3506487) (lf 96767089967126) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1646737) (lf 3375473) (lf 7010609512704666730528) (lf 1646737)) (node (lf 97318524510375) (lf 1080976068271767596) (lf 97318524510375) (lf 97318524510375)) (node (lf 13893197967) (lf 1008923970718318676) (lf 13893197967) (lf 13893197967)) (node (lf 1957999) (lf 7010555458514021908492) (lf 1957999) (lf 1957999))) (node (node (lf 1543675923) (lf 1008901983103090734) (lf 107764488110136) (lf 1543675923)) (node (lf 1405154423445192728) (lf 918829987132964910) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 48934106488855) (lf 9372063008604333998182) (lf 48934106488855) (lf 48934106488855)) (node (lf 2040053) (lf 6125039686479826386958) (lf 2040053) (lf 2040053))) (node (node (lf 6241345557) (lf 1026932874152804428) (lf 6241345557) (lf 6241345557)) (node (lf 104466222547104) (lf 138553498271798) (lf 104466222547104) (lf 104466222547104)) (node (lf 17114603735) (lf 1022421579353014298) (lf 17114603735) (lf 17114603735)) (node (lf 3547567) (lf 96766955749396) (lf 3547567) (lf 3547567))) (node (node (lf 88859811120682653817520134) (lf 1035953267547095140) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15638143177) (lf 1135043458022441018) (lf 15638143177) (lf 15638143177)) (node (lf 1908841) (lf 1022435875957178438) (lf 1908841) (lf 1908841)) (node (lf 3260741) (lf 114359276273686) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1138823) (lf 3244369) (lf 7010555466210603302938) (lf 1138823)) (node (lf 11879653543) (lf 138553900974085) (lf 11879653543) (lf 11879653543)) (node (lf 51132458639373) (lf 9371909871923351961676) (lf 51132458639373) (lf 51132458639373)) (node (lf 136904835899593) (lf 6124958620587021942796) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 5167751181) (lf 3219847) (lf 8560280130087163756576) (lf 5167751181)) (node (lf 62125695688749) (lf 1117010363385823276) (lf 62125695688749) (lf 62125695688749)) (node (lf 101553901283135817486237712) (lf 138555109081172) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16040714415) (lf 8560172032700990390284) (lf 16040714415) (lf 16040714415))) (node (node (lf 3691175955) (lf 123154362794038) (lf 118759872987196) (lf 3691175955)) (node (lf 103916399648923) (lf 1135039059170557998) (lf 103916399648923) (lf 103916399648923)) (node (lf 53332287348809) (lf 1022438071088152588) (lf 53332287348809) (lf 53332287348809)) (node (lf 16577781975) (lf 7674701296663068655630) (lf 16577781975) (lf 16577781975))) (node (node (lf 4228128795) (lf 117656670355540) (lf 4228128795) (lf 4228128795)) (node (lf 125907840311491) (lf 8265060181606887161914) (lf 125907840311491) (lf 125907840311491)) (node (lf 15101304993) (lf 1022408385884373028) (lf 15101304993) (lf 15101304993)) (node (lf 3490077) (lf 5903651740395191353366) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1220741) (lf 3227993) (lf 108861986488346) (lf 1220741)) (node (lf 3959775243) (lf 1144050653720461432) (lf 3959775243) (lf 3959775243)) (node (lf 130306155323533) (lf 9372062994310682837068) (lf 130306155323533) (lf 130306155323533)) (node (lf 811051) (lf 6124994649384040972300) (lf 811051) (lf 811051))) (node (node (lf 783705509597364358) (lf 102263507337260) (lf 103365233573926) (lf 783705509597364358)) (node (lf 12550824083) (lf 1144040757645852716) (lf 12550824083) (lf 12550824083)) (node (lf 8855446076609906966728) (lf 9372026971011221946454) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 8892402629997261095088) (lf 7010429358823966933006) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 5972893717) (lf 139647037456438) (lf 8117504248913009967172) (lf 5972893717)) (node (lf 34638576148527) (lf 1008918473160097846) (lf 34638576148527) (lf 34638576148527)) (node (lf 136904298930329) (lf 1022420479438716948) (lf 136904298930329) (lf 136904298930329)) (node (lf 1121531562716496056) (lf 127552879132686) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 6509830161) (lf 16912121863) (lf 6509830161) (lf 6509830161)) (node (lf 127008023044291) (lf 1080966172667183162) (lf 127008023044291) (lf 127008023044291)) (node (lf 57731139018789) (lf 1022418282294476848) (lf 57731139018789) (lf 57731139018789)) (node (lf 3440943) (lf 7969714098252183502870) (lf 3440943) (lf 3440943)))) (node (node (node (lf 79791760605869320014184452) (lf 3408231) (lf 6789194540624220913696) (lf 79791760605869320014184452)) (node (lf 90673421238059478307602444) (lf 136347495350316) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 12322920481182758551566) (lf 9371954909019137376334) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 7584194637) (lf 6936696424625011425292) (lf 7584194637) (lf 7584194637))) (node (node (lf 9731956877) (lf 16911794181) (lf 8560172052492199690288) (lf 9731956877)) (node (lf 31339772796967) (lf 1144009971319881774) (lf 31339772796967) (lf 31339772796967)) (node (lf 48933972369477) (lf 1144052858850623584) (lf 48933972369477) (lf 48933972369477)) (node (lf 2023635) (lf 6051225688587089690638) (lf 2023635) (lf 2023635))) (node (node (lf 221203) (lf 1116994971095728186) (lf 8560280160873489334360) (lf 221203)) (node (lf 12819341489) (lf 136347495596086) (lf 12819341489) (lf 12819341489)) (node (lf 6510321749) (lf 972859989528608790) (lf 6510321749) (lf 6510321749)) (node (lf 14093884496544902529086) (lf 6936696429023057936404) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10773096719422698307588) (lf 1026943869403299936) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 7047094345) (lf 8486529196882861523002) (lf 7047094345) (lf 7047094345)) (node (lf 108203214782563847118798886) (lf 1022435875286089788) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3277113) (lf 7674692293861860409366) (lf 3277113) (lf 3277113)))) (node (node (node (lf 7379454317793767374980) (lf 3482023) (lf 103364830920736) (lf 7379454317793767374980)) (node (lf 97318524477583) (lf 963883575726948396) (lf 97318524477583) (lf 97318524477583)) (node (lf 8781587041621250719886) (lf 1035951066443415636) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 7584210991) (lf 96766418878476) (lf 7584210991) (lf 7584210991))) (node (node (lf 10403094675) (lf 1116988374025961518) (lf 8560280143281303289912) (lf 10403094675)) (node (lf 1515689) (lf 8855364992568851546158) (lf 1515689) (lf 1515689)) (node (lf 12618104419007622332438) (lf 1144052859924365424) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2023543) (lf 7231844330904412749838) (lf 2023543) (lf 2023543))) (node (node (lf 2214764557) (lf 1117004866700378188) (lf 2214764557) (lf 2214764557)) (node (lf 4765294659) (lf 1117018059967332406) (lf 4765294659) (lf 4765294659)) (node (lf 2089167) (lf 1022438072027676698) (lf 2089167) (lf 2089167)) (node (lf 3227913) (lf 101165002326036) (lf 3227913) (lf 3227913))) (node (node (lf 8486285992611741450374) (lf 1080989263955099748) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5167996939) (lf 1135020369485873228) (lf 5167996939) (lf 5167996939)) (node (lf 57731273498665) (lf 15235334214) (lf 57731273498665) (lf 57731273498665)) (node (lf 3260743) (lf 6493974574551758274586) (lf 3260743) (lf 3260743)))))) (node (node (node (node (node (lf 155653) (lf 3391821) (lf 7305631313796454940698) (lf 155653)) (node (lf 2751782949) (lf 138553767026788) (lf 2751782949) (lf 2751782949)) (node (lf 1679563) (lf 1035940071327039564) (lf 1679563) (lf 1679563)) (node (lf 66527500738633) (lf 1022438076188426328) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 10403029131) (lf 3473779) (lf 7674728328156437577760) (lf 10403029131)) (node (lf 105015105904783) (lf 138552290164780) (lf 105015105904783) (lf 105015105904783)) (node (lf 44535523155985) (lf 1080989262411497556) (lf 44535523155985) (lf 44535523155985)) (node (lf 8523735087) (lf 7010609501709550452748) (lf 8523735087) (lf 8523735087))) (node (node (lf 14161207443) (lf 1144009971790233646) (lf 8117423179721670639676) (lf 14161207443)) (node (lf 16711622825) (lf 1135024765519183918) (lf 16711622825) (lf 16711622825)) (node (lf 119311441649815) (lf 1022401787203895308) (lf 119311441649815) (lf 119311441649815)) (node (lf 8523800679) (lf 6125057700878335901710) (lf 8523800679) (lf 8523800679))) (node (node (lf 6241624097) (lf 1144026464464650316) (lf 6241624097) (lf 6241624097)) (node (lf 14161600707) (lf 138553900974134) (lf 14161600707) (lf 14161600707)) (node (lf 53332555800609) (lf 1022413883174158368) (lf 53332555800609) (lf 53332555800609)) (node (lf 3244301) (lf 7969849205141493235732) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1335435) (lf 3424597) (lf 101165404979226) (lf 1335435)) (node (lf 15637749925) (lf 1117024657909678192) (lf 15637749925) (lf 15637749925)) (node (lf 100344827939109294114897932) (lf 9371954907919625748556) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 9150666052579048063144) (lf 78074720927756) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 112159850864772) (lf 3441023) (lf 96768029491236) (lf 112159850864772)) (node (lf 11879702673) (lf 1117015860944044076) (lf 11879702673) (lf 11879702673)) (node (lf 132505178595529) (lf 9150593984532266614870) (lf 132505178595529) (lf 132505178595529)) (node (lf 111225344864161882050265136) (lf 114358605185036) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 963853893275631750) (lf 131948911968261) (lf 108864402407486) (lf 963853893275631750)) (node (lf 855787295844221082) (lf 927843783054671926) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 66526426865689) (lf 1022401787338113038) (lf 66526426865689) (lf 66526426865689)) (node (lf 13872496543863466164312) (lf 7674728318260832927758) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 4228079639) (lf 125353386082388) (lf 4228079639) (lf 4228079639)) (node (lf 1026932878448541828) (lf 1135019268766269498) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 123709890961569) (lf 15235055652) (lf 123709890961569) (lf 123709890961569)) (node (lf 3522847) (lf 7305604289999667413014) (lf 3522847) (lf 3522847)))) (node (node (node (lf 188423) (lf 3408225) (lf 118757591285786) (lf 188423)) (node (lf 12550758539) (lf 837765192095219756) (lf 12550758539) (lf 12550758539)) (node (lf 8707854109071898132676) (lf 138552290213966) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1941707) (lf 8117243009348296425484) (lf 1941707) (lf 1941707))) (node (node (lf 1187857) (lf 123154228576300) (lf 108862791794726) (lf 1187857)) (node (lf 12685090965) (lf 1144050653250650156) (lf 12685090965) (lf 12685090965)) (node (lf 8855446076609772716176) (lf 1135032465456136288) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 974947) (lf 5903633721598635327502) (lf 974947) (lf 974947))) (node (node (lf 10805780631) (lf 102263641767994) (lf 8117504250012521594950) (lf 10805780631)) (node (lf 8523341883) (lf 1144026463994478646) (lf 8523341883) (lf 8523341883)) (node (lf 9150593986187843141784) (lf 1044959918052671508) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 139104127525053) (lf 7969669061156398088212) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 123156108083344) (lf 1026938369496236039) (lf 123156108083344) (lf 123156108083344)) (node (lf 8486466157489772093574) (lf 8412679170193105797178) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 130307766132933) (lf 1044959919931719728) (lf 130307766132933) (lf 130307766132933)) (node (lf 3211569) (lf 7231871356900223533078) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1646727) (lf 3309929) (lf 8560081971703559094304) (lf 1646727)) (node (lf 34637904994319) (lf 1116994970222805036) (lf 34637904994319) (lf 34637904994319)) (node (lf 114912858300559) (lf 9150621001731984375886) (lf 114912858300559) (lf 114912858300559)) (node (lf 16175177957) (lf 8560009903114404757516) (lf 16175177957) (lf 16175177957))) (node (node (lf 11879456909) (lf 95661135872005) (lf 118759067680816) (lf 11879456909)) (node (lf 93696104730989123407855654) (lf 8264979110216524578862) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 51132995510293) (lf 1135043460841013348) (lf 51132995510293) (lf 51132995510293)) (node (lf 1108019663920054450) (lf 7010456380421731205134) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 102264984453258) (lf 1144016568860000314) (lf 102264984453258) (lf 102264984453258)) (node (lf 12685090993) (lf 1080981565829988406) (lf 12685090993) (lf 12685090993)) (node (lf 16980353229) (lf 15234940950) (lf 16980353229) (lf 16980353229)) (node (lf 3162371) (lf 87970862596116) (lf 3162371) (lf 3162371))) (node (node (lf 30239724216359) (lf 1117015861950873696) (lf 30239724216359) (lf 30239724216359)) (node (lf 14564270279) (lf 8855473085556978401338) (lf 14564270279) (lf 14564270279)) (node (lf 128108608413863) (lf 1044959920871243838) (lf 128108608413863) (lf 128108608413863)) (node (lf 3473723) (lf 8117423158830949711894) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 286739) (lf 3539277) (lf 87971265249306) (lf 286739)) (node (lf 3288670245) (lf 1144039658738401380) (lf 3288670245) (lf 3288670245)) (node (lf 13893197963) (lf 1144026463994544204) (lf 13893197963) (lf 13893197963)) (node (lf 108807751488355205353373736) (lf 1044959922884509788) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 11476787339) (lf 3375481) (lf 7674737335355692335136) (lf 11476787339)) (node (lf 8781505959783715651750) (lf 131948912214060) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 62127843418185) (lf 1080990361923141716) (lf 62127843418185) (lf 62127843418185)) (node (lf 16175194319) (lf 8560136003903971360780) (lf 16175194319) (lf 16175194319))) (node (node (lf 1220629) (lf 112155286749189) (lf 107764756545596) (lf 1220629)) (node (lf 34638710399003) (lf 1135030263077404718) (lf 34638710399003) (lf 34638710399003)) (node (lf 16577650887) (lf 1022418279878557708) (lf 16577650887) (lf 16577650887)) (node (lf 7986798647) (lf 7010555459613533536270) (lf 7986798647) (lf 7986798647))) (node (node (lf 6241624077) (lf 1008919575289135182) (lf 6241624077) (lf 6241624077)) (node (lf 55530505150531) (lf 1144046255204073526) (lf 55530505150531) (lf 55530505150531)) (node (lf 12986944727638820388896) (lf 1022424878290599968) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3211543) (lf 107762072190996) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1597603) (lf 3408215) (lf 7231979445490303877146) (lf 1597603)) (node (lf 1400875) (lf 138554572333168) (lf 1400875) (lf 1400875)) (node (lf 112713566560397) (lf 9371972922318135263308) (lf 112713566560397) (lf 112713566560397)) (node (lf 9150666052578913616040) (lf 6493920523659648335884) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 3154239499) (lf 9060139013) (lf 8117423166527531106340) (lf 3154239499)) (node (lf 1080961229026295952) (lf 1080989262411497516) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 123709085556937) (lf 1135032464785047638) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507191877809) (lf 120955675049996) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1253401) (lf 136348368306230) (lf 8560262132181328658494) (lf 1253401)) (node (lf 1548349) (lf 1035930175722176566) (lf 1548349) (lf 1548349)) (node (lf 103972048106303450790821912) (lf 1022431474152505358) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 136905775456473) (lf 7969885230639977381902) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1288063580436119566) (lf 131950321729620) (lf 1288063580436119566) (lf 1288063580436119566)) (node (lf 47834057990211) (lf 8855364999165921312826) (lf 47834057990211) (lf 47834057990211)) (node (lf 827491) (lf 1022421580158320678) (lf 827491) (lf 827491)) (node (lf 3309863) (lf 84672461881366) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1237127) (lf 3514795) (lf 6789140497428692369440) (lf 1237127)) (node (lf 26941055082509) (lf 1116988373152940076) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707854107422429315212) (lf 1135024767666667598) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1958059) (lf 6936669403027247153164) (lf 1958059) (lf 1958059))) (node (node (lf 5435957263) (lf 126450682658821) (lf 8117396151526836600880) (lf 5435957263)) (node (lf 12684927125) (lf 95663149203502) (lf 12684927125) (lf 12684927125)) (node (lf 5704933395) (lf 1135033564967780448) (lf 5704933395) (lf 5704933395)) (node (lf 679987) (lf 7231799294908138962958) (lf 679987) (lf 679987))) (node (node (lf 12416393365) (lf 1008908577555300359) (lf 118760544075846) (lf 12416393365)) (node (lf 8523341871) (lf 1080977167783411766) (lf 8523341871) (lf 8523341871)) (node (lf 1810587) (lf 1022405086409916438) (lf 1810587) (lf 1810587)) (node (lf 139104060407996) (lf 6936669407425293664276) (lf 139104060407996) (lf 139104060407996))) (node (node (lf 11476967587) (lf 1080981567373705302) (lf 11476967587) (lf 11476967587)) (node (lf 5436416071) (lf 1135024766324490298) (lf 5436416071) (lf 5436416071)) (node (lf 9003074085041039229124) (lf 1022435875017654328) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3408183) (lf 7010555464011580047382) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1646725) (lf 3506539) (lf 7969822190140798730272) (lf 1646725)) (node (lf 91277957943850287122169870) (lf 963882476215304236) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 16040730831) (lf 1135043459364618318) (lf 16040730831) (lf 16040730831)) (node (lf 15906676941) (lf 7010510422517748121612) (lf 15906676941) (lf 15906676941))) (node (node (lf 14027202705) (lf 837765197128482862) (lf 103366441533496) (lf 14027202705)) (node (lf 1515577) (lf 9150422825756193669166) (lf 1515577) (lf 1515577)) (node (lf 102762974708232082422267924) (lf 1135039062928654438) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 7852564565) (lf 7969687072256372719630) (lf 7852564565) (lf 7852564565))) (node (node (lf 6241394715) (lf 112159246417996) (lf 6241394715) (lf 6241394715)) (node (lf 855787295642878112) (lf 1035951066443415606) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 1843407) (lf 1022418280818081818) (lf 1843407) (lf 1843407)) (node (lf 3449251) (lf 7010510426915794632724) (lf 3449251) (lf 3449251))) (node (node (lf 56628003266595) (lf 138553498591328) (lf 56628003266595) (lf 56628003266595)) (node (lf 15638012101) (lf 9150666026733141884986) (lf 15638012101) (lf 15638012101)) (node (lf 8781695141208057757862) (lf 15235317828) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3547567) (lf 7969885235038023893014) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204357) (lf 3457359) (lf 7010510430214329516058) (lf 1204357)) (node (lf 7046832169) (lf 1117019159478976517) (lf 7046832169) (lf 7046832169)) (node (lf 51132727140421) (lf 8855401037858544992332) (lf 51132727140421) (lf 51132727140421)) (node (lf 136905372803301) (lf 5460875833932270125068) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 7453250302387237781643) (lf 3473785) (lf 114359947362336) (lf 7453250302387237781643)) (node (lf 8781505959233624260750) (lf 1008923970718318636) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 62128917192777) (lf 1117024657037197396) (lf 62128917192777) (lf 62128917192777)) (node (lf 16040911023) (lf 8117423153333391573004) (lf 16040911023) (lf 16040911023))) (node (node (lf 1237015) (lf 113258757996598) (lf 114361826410556) (lf 1237015)) (node (lf 94905178115550791936065562) (lf 1135033561612337198) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1777753) (lf 1022425976460066828) (lf 1777753) (lf 1777753)) (node (lf 16712130775) (lf 101164599672846) (lf 16712130775) (lf 16712130775))) (node (node (lf 10478164998020239884300) (lf 138552290615374) (lf 10478164998020239884300) (lf 10478164998020239884300)) (node (lf 97926090784102505085681668) (lf 7600977394952135344186) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 12986944727638820388896) (lf 1022438072430329888) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3375389) (lf 118757188632596) (lf 3375389) (lf 3375389)))) (node (node (node (lf 303109) (lf 3539287) (lf 8117423161029972967450) (lf 303109)) (node (lf 3959808043) (lf 138555109187704) (lf 3959808043) (lf 3959808043)) (node (lf 114912724033677) (lf 1135039061183823948) (lf 114912724033677) (lf 114912724033677)) (node (lf 909411) (lf 8117234002149041668108) (lf 909411) (lf 909411))) (node (node (lf 96216999387275) (lf 95666571690028) (lf 8560081975002093977638) (lf 96216999387275)) (node (lf 1466531) (lf 1080990361923141676) (lf 1466531) (lf 1466531)) (node (lf 132505178579089) (lf 9371981935014948159574) (lf 132505178579089) (lf 132505178579089)) (node (lf 132506789224625) (lf 5903624714399380570126) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 5972893719) (lf 16911876103) (lf 7674737355146901635140) (lf 5972893719)) (node (lf 16980091067) (lf 1144016568389681206) (lf 16980091067) (lf 16980091067)) (node (lf 136903762043081) (lf 1022405086275698708) (lf 136903762043081) (lf 136903762043081)) (node (lf 1121531563521933496) (lf 114358739402766) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 270361) (lf 136348502523988) (lf 270361) (lf 270361)) (node (lf 98531217821732469624815622) (lf 963872580610719802) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1859779) (lf 1022438072832983078) (lf 1859779) (lf 1859779)) (node (lf 3506477) (lf 7231844335302459260950) (lf 3506477) (lf 3506477)))) (node (node (node (lf 335889) (lf 3457381) (lf 90170691190816) (lf 335889)) (node (lf 90673421184014633310388236) (lf 123151745204268) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 44535523106831) (lf 8855446074954330406990) (lf 44535523106831) (lf 44535523106831)) (node (lf 1071986468854513834) (lf 6125039685380314759180) (lf 1071986468854513834) (lf 1071986468854513834))) (node (node (lf 3288604689) (lf 131948911886343) (lf 104465416306736) (lf 3288604689)) (node (lf 1098979476094877844) (lf 1080959575597170734) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 1728707) (lf 9372026976508780085344) (lf 1728707) (lf 1728707)) (node (lf 2007251) (lf 8117243010447808053262) (lf 2007251) (lf 2007251))) (node (node (lf 14564139161) (lf 1035930177802911802) (lf 118761215164496) (lf 14564139161)) (node (lf 140200551866543) (lf 117653516222518) (lf 140200551866543) (lf 140200551866543)) (node (lf 120960373571738) (lf 1022421579084578838) (lf 120960373571738) (lf 120960373571738)) (node (lf 14093884496544902529086) (lf 84672327663636) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 8338730055520019054755) (lf 138552827502678) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5973286981) (lf 9150593969139103825978) (lf 5973286981) (lf 5973286981)) (node (lf 1892455) (lf 1022425979681292348) (lf 1892455) (lf 1892455)) (node (lf 3522871) (lf 7969822184643240591382) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1384601) (lf 3408241) (lf 7674692299359418548256) (lf 1384601)) (node (lf 105015240155307) (lf 1117004865827602476) (lf 105015240155307) (lf 105015240155307)) (node (lf 16040714439) (lf 1117010363385823316) (lf 16040714439) (lf 16040714439)) (node (lf 7584211047) (lf 7231916387398939181068) (lf 7584211047) (lf 7584211047))) (node (node (lf 1812111379) (lf 1035923578652311557) (lf 108863999754296) (lf 1812111379)) (node (lf 11511308765289750265880) (lf 8265060175009817395246) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 12618104419557713788998) (lf 1144052859253276774) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 16980549861) (lf 6493974567954688507918) (lf 16980549861) (lf 16980549861))) (node (node (lf 4093861901) (lf 1026932874287022156) (lf 4093861901) (lf 4093861901)) (node (lf 104465954111648) (lf 1144037459110920246) (lf 104465954111648) (lf 104465954111648)) (node (lf 17114603727) (lf 1022425977399590938) (lf 17114603727) (lf 17114603727)) (node (lf 3383707) (lf 7010591491709087449108) (lf 3383707) (lf 3383707))) (node (node (lf 96218610196643) (lf 1035953267681312868) (lf 96218610196643) (lf 96218610196643)) (node (lf 1663051) (lf 9372062984415078187066) (lf 1663051) (lf 1663051)) (node (lf 62129454243941) (lf 1022438074980466758) (lf 62129454243941) (lf 62129454243941)) (node (lf 3342661) (lf 118757322850326) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1204359) (lf 3260753) (lf 8117360110635189665818) (lf 1204359)) (node (lf 12416524455) (lf 138553901228134) (lf 12416524455) (lf 12416524455)) (node (lf 100344827939109294114947140) (lf 8412724216084984234060) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 136904835899561) (lf 6493893502061884063756) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 81000834017446539126980612) (lf 3416479) (lf 120957017227296) (lf 81000834017446539126980612)) (node (lf 11215841098488869093392) (lf 138552827101228) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 101553901350691461298454544) (lf 1144050653250650196) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1974385) (lf 107761535320076) (lf 1974385) (lf 1974385))) (node (node (lf 5838659603) (lf 125353251864630) (lf 8560280145480326545468) (lf 5838659603)) (node (lf 103916399583387) (lf 9372026949020989390894) (lf 103916399583387) (lf 103916399583387)) (node (lf 66526963769431) (lf 1044959917515800588) (lf 66526963769431) (lf 66526963769431)) (node (lf 1144050661371723990) (lf 7969849201842958352398) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 2214780943) (lf 117656804573268) (lf 2214780943) (lf 2214780943)) (node (lf 125907840344261) (lf 8412634134196832010298) (lf 125907840344261) (lf 125907840344261)) (node (lf 15101272273) (lf 1022420480512458788) (lf 15101272273) (lf 15101272273)) (node (lf 3522845) (lf 6493947550754970746902) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1351813) (lf 3277145) (lf 7969930273233320935450) (lf 1351813)) (node (lf 11745452195) (lf 1144050653854679160) (lf 11745452195) (lf 11745452195)) (node (lf 130306960629957) (lf 1144052857508446284) (lf 130306960629957) (lf 130306960629957)) (node (lf 614443) (lf 6493929530858903093260) (lf 614443) (lf 614443))) (node (node (lf 927820697673220230) (lf 102263641554988) (lf 7969849215037097885734) (lf 927820697673220230)) (node (lf 12685090995) (lf 1117024657037197356) (lf 12685090995) (lf 12685090995)) (node (lf 8265082710607389065360) (lf 1135043459901489238) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1085498367919390896) (lf 7969660050658608447502) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 3825475609) (lf 918836587625283642) (lf 114362363281476) (lf 3825475609)) (node (lf 4228341815) (lf 1026932871938015286) (lf 4228341815) (lf 4228341815)) (node (lf 1117015867454570696) (lf 1022425976996937748) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 1121530463204868280) (lf 5682272796012252938260) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 6509830169) (lf 16912539732) (lf 6509830169) (lf 6509830169)) (node (lf 127008023109831) (lf 1116994970223018042) (lf 127008023109831) (lf 127008023109831)) (node (lf 107598678076773038304280644) (lf 1022424879364341808) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3457327) (lf 8117288050842128351254) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1106053) (lf 3424615) (lf 7231916398394055458848) (lf 1106053)) (node (lf 1433647) (lf 16911876140) (lf 1433647) (lf 1433647)) (node (lf 12322920481182758518798) (lf 9150611994532729618510) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 7584194605) (lf 7010483400919983849484) (lf 7584194605) (lf 7584194605))) (node (node (lf 10805715087) (lf 16912523308) (lf 107763951239216) (lf 10805715087)) (node (lf 34638441930791) (lf 7527109347266800336942) (lf 34638441930791) (lf 34638441930791)) (node (lf 48933972369429) (lf 1135033565236215908) (lf 48933972369429) (lf 48933972369429)) (node (lf 2023603) (lf 6125012664882062114830) (lf 2023603) (lf 2023603))) (node (node (lf 221195) (lf 1116994971229945914) (lf 120960775323736) (lf 221195)) (node (lf 12819341473) (lf 16912121910) (lf 12819341473) (lf 12819341473)) (node (lf 6510321741) (lf 1022435872735952918) (lf 6510321741) (lf 6510321741)) (node (lf 17114783983) (lf 7010483405318030360596) (lf 17114783983) (lf 17114783983))) (node (node (lf 88255274378863047984037892) (lf 1035951066443415557) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7047159881) (lf 8855464078357723643962) (lf 7047159881) (lf 7047159881)) (node (lf 108203214782563297027211302) (lf 1022438074309378108) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3309881) (lf 8117414151631694954518) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1138699) (lf 3539313) (lf 7674701306558673305632) (lf 1138699)) (node (lf 105015240155279) (lf 1008919572671741996) (lf 105015240155279) (lf 105015240155279)) (node (lf 1712209) (lf 1080987063388209236) (lf 1712209) (lf 1712209)) (node (lf 8523735143) (lf 7010591487311040937996) (lf 8523735143) (lf 8523735143))) (node (node (lf 12013707411) (lf 1116988374160179246) (lf 120958627840056) (lf 12013707411)) (node (lf 1515673) (lf 1135020367472607278) (lf 1515673) (lf 1515673)) (node (lf 14564384979) (lf 1144052860461236344) (lf 14564384979) (lf 14564384979)) (node (lf 8523817079) (lf 7674566188674247294990) (lf 8523817079) (lf 8523817079))) (node (node (lf 4093911061) (lf 1117004866834595916) (lf 4093911061) (lf 4093911061)) (node (lf 13356277955) (lf 138553766740022) (lf 13356277955) (lf 13356277955)) (node (lf 17114521807) (lf 1044959918455324698) (lf 17114521807) (lf 17114521807)) (node (lf 3260681) (lf 7010609506107596963860) (lf 3260681) (lf 3260681))) (node (node (lf 1035920284480454790) (lf 1117018060839911524) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 5302214723) (lf 9371873843126332932172) (lf 5302214723) (lf 5302214723)) (node (lf 66528037642343) (lf 1022435876628267088) (lf 66528037642343) (lf 66528037642343)) (node (lf 3293511) (lf 6789122479731647971354) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 548869) (lf 3440973) (lf 7674566195271317061658) (lf 548869)) (node (lf 3288670247) (lf 1144039658134208517) (lf 3288670247) (lf 3288670247)) (node (lf 13758980235) (lf 1080976068271833164) (lf 13758980235) (lf 13758980235)) (node (lf 66527500738601) (lf 1044959922616074328) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 11476770955) (lf 3506547) (lf 7969876233336327274528) (lf 11476770955)) (node (lf 105015105872015) (lf 117653516222508) (lf 105015105872015) (lf 105015105872015)) (node (lf 53331750412361) (lf 1117018059967332436) (lf 53331750412361) (lf 53331750412361)) (node (lf 7449731119) (lf 7231970430594467725324) (lf 7449731119) (lf 7449731119))) (node (node (lf 12013756563) (lf 1144009971924451374) (lf 8560145037491505184828) (lf 12013756563)) (node (lf 16711622809) (lf 8412724199592309817390) (lf 16711622809) (lf 16711622809)) (node (lf 135804250415255) (lf 1022405085738827788) (lf 135804250415255) (lf 135804250415255)) (node (lf 8523800663) (lf 90169483231246) (lf 8523800663) (lf 8523800663))) (node (node (lf 4093812749) (lf 1144026464598868044) (lf 4093812749) (lf 4093812749)) (node (lf 8338874188302428700867) (lf 1144040757645852726) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 53332555735073) (lf 1022418281220735008) (lf 53332555735073) (lf 53332555735073)) (node (lf 3162383) (lf 8117423157731438084116) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1597579) (lf 3473749) (lf 7010609509406131847194) (lf 1597579)) (node (lf 12416589993) (lf 1117024658043895920) (lf 12416589993) (lf 12416589993)) (node (lf 121510062301387) (lf 8486529206778466173004) (lf 121510062301387) (lf 121510062301387)) (node (lf 8855486620552901755048) (lf 5682263784414951669772) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1171471) (lf 3473791) (lf 8117396144929766834212) (lf 1171471)) (node (lf 16174686383) (lf 138553498271788) (lf 16174686383) (lf 16174686383)) (node (lf 132506252353743) (lf 1135030265761759318) (lf 132506252353743) (lf 132506252353743)) (node (lf 13577312605488510795824) (lf 8560262104693537964044) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 963853893275631750) (lf 131950321729590) (lf 8117504245614475083838) (lf 963853893275631750)) (node (lf 855787295844155546) (lf 963872580610506806) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 66526963769417) (lf 1022405085873045518) (lf 66526963769417) (lf 66526963769417)) (node (lf 13872496543863466164280) (lf 8117450176030667472910) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 4228079631) (lf 126450682986501) (lf 4228079631) (lf 4228079631)) (node (lf 1026932878649892996) (lf 9371864826031473524794) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 123709890896033) (lf 1022413883576811558) (lf 123709890896033) (lf 123709890896033)) (node (lf 3227941) (lf 7674539171474529533974) (lf 3227941) (lf 3227941)))) (node (node (node (lf 319495) (lf 3440993) (lf 120956614574106) (lf 319495)) (node (lf 837765199679471754) (lf 927837185984806956) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 8117504253868195217548) (lf 1144027563506171982) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1941675) (lf 82472767504396) (lf 1941675) (lf 1941675))) (node (node (lf 1140973581) (lf 123151745122311) (lf 8117504232420335550502) (lf 1140973581)) (node (lf 12416491669) (lf 139654889193516) (lf 12416491669) (lf 12416491669)) (node (lf 1728595) (lf 9371972933313251541088) (lf 1728595) (lf 1728595)) (node (lf 974931) (lf 6493929531958414721038) (lf 974931) (lf 974931))) (node (node (lf 12416393367) (lf 963872583764852794) (lf 8560226107782356140102) (lf 12416393367)) (node (lf 4228309039) (lf 963883575726948406) (lf 4228309039) (lf 4228309039)) (node (lf 1117015867454455960) (lf 9932922900) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 139104597410012) (lf 82473304375316) (lf 139104597410012) (lf 139104597410012))) (node (node (lf 2617548835) (lf 1026938371845161046) (lf 2617548835) (lf 2617548835)) (node (lf 8486466157489704943750) (lf 8486466146488078221370) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 130307766132901) (lf 15235153968) (lf 130307766132901) (lf 130307766132901)) (node (lf 3244337) (lf 7305658333195195957270) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1187973) (lf 3359083) (lf 96767761055776) (lf 1187973)) (node (lf 34637770711055) (lf 138550947823660) (lf 34637770711055) (lf 34637770711055)) (node (lf 14027448519) (lf 1135033563759820878) (lf 14027448519) (lf 14027448519)) (node (lf 16980517101) (lf 87970325725196) (lf 16980517101) (lf 16980517101))) (node (node (lf 14026940557) (lf 95666437537838) (lf 120958090969136) (lf 14026940557)) (node (lf 93696104730989123407855638) (lf 8412553062806469427246) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 102762974726248130400632900) (lf 9372063007504822370404) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2007157) (lf 7231817309306648477710) (lf 2007157) (lf 2007157))) (node (node (lf 2214813717) (lf 1144016568389681159) (lf 2214813717) (lf 2214813717)) (node (lf 12685090977) (lf 1117010363385823286) (lf 12685090977) (lf 12685090977)) (node (lf 139103322218701) (lf 1022405086678351898) (lf 139103322218701) (lf 139103322218701)) (node (lf 3195139) (lf 90169885884436) (lf 3195139) (lf 3195139))) (node (node (lf 56628003282983) (lf 138553498271749) (lf 56628003282983) (lf 56628003282983)) (node (lf 15638012103) (lf 9150620990736868098106) (lf 15638012103) (lf 15638012103)) (node (lf 135805189808295) (lf 12751495230) (lf 135805189808295) (lf 135805189808295)) (node (lf 3506491) (lf 104463671476246) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 548883) (lf 3359055) (lf 7010501423015074758682) (lf 548883)) (node (lf 3825541157) (lf 1080990361923141637) (lf 3825541157) (lf 3825541157)) (node (lf 1663171) (lf 8265105227498765598796) (lf 1663171) (lf 1663171)) (node (lf 132506789404901) (lf 14764761180) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 13624270987) (lf 3408249) (lf 108862389141536) (lf 13624270987)) (node (lf 8781442908838841073806) (lf 136347495596076) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 62128917192781) (lf 1117019159478976596) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175194287) (lf 103363488743436) (lf 16175194287) (lf 16175194287))) (node (node (lf 10182981044251920580612) (lf 112155286749191) (lf 8117459208518689669180) (lf 10182981044251920580612)) (node (lf 94905178124558541550665770) (lf 9371954891426951331886) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14430036119) (lf 846753702403866636) (lf 14430036119) (lf 14430036119)) (node (lf 7986667575) (lf 7674638246268285353998) (lf 7986667575) (lf 7986667575))) (node (node (lf 10478164982626674442252) (lf 1035941170838618117) (lf 10478164982626674442252) (lf 10478164982626674442252)) (node (lf 46734412161093) (lf 138555109081142) (lf 46734412161093) (lf 46734412161093)) (node (lf 1585320401323098144) (lf 1022425977802244128) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3277079) (lf 108861583835156) (lf 3277079) (lf 3277079)))) (node (node (node (lf 7158066364012550996100) (lf 3424599) (lf 7305766421785276301338) (lf 7158066364012550996100)) (node (lf 3154485291) (lf 1144046255673950320) (lf 3154485291) (lf 3154485291)) (node (lf 121509793849485) (lf 8855473095452583051340) (lf 121509793849485) (lf 121509793849485)) (node (lf 909421) (lf 6789068428839538032652) (lf 909421) (lf 909421))) (node (node (lf 5301723147) (lf 16912539653) (lf 7969876235535350530084) (lf 5301723147)) (node (lf 1466419) (lf 1117018059967332396) (lf 1466419) (lf 1466419)) (node (lf 132505178579145) (lf 9371972927815693402198) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507057856721) (lf 127552744914956) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1677910037) (lf 136348502523958) (lf 118760007204926) (lf 1677910037)) (node (lf 4094124077) (lf 1080966172666970166) (lf 4094124077) (lf 4094124077)) (node (lf 103972048137830297584074776) (lf 1044959917650018318) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 136905641238745) (lf 8560181040999756775438) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1288063580436086798) (lf 131950455947348) (lf 1288063580436086798) (lf 1288063580436086798)) (node (lf 56630687883331) (lf 9150512904345811009594) (lf 56630687883331) (lf 56630687883331)) (node (lf 843875) (lf 1022424878693253158) (lf 843875) (lf 843875)) (node (lf 3375405) (lf 6493974572352735019030) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1368199) (lf 3375461) (lf 7305649331493499338784) (lf 1368199)) (node (lf 33538393350157) (lf 138550142418988) (lf 33538393350157) (lf 33538393350157)) (node (lf 8707854109071898083468) (lf 9371909873022863589454) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1859787) (lf 7010456379322219577356) (lf 1859787) (lf 1859787))) (node (node (lf 2214731789) (lf 126452763508780) (lf 101166881374256) (lf 2214731789)) (node (lf 846777896962130068) (lf 963865983540707374) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 1761491) (lf 9371981940512506298464) (lf 1761491) (lf 1761491)) (node (lf 111830139851395718072385586) (lf 7305586271203111387150) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14563877013) (lf 1008908580172857402) (lf 120959567364166) (lf 14563877013)) (node (lf 12819325103) (lf 1117005965339246646) (lf 12819325103) (lf 12819325103)) (node (lf 14832722075) (lf 1022413882503069718) (lf 14832722075) (lf 14832722075)) (node (lf 1139544861982818492) (lf 7010456383720266088468) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 12013838499) (lf 1117010364258517078) (lf 12013838499) (lf 12013838499)) (node (lf 5973286983) (lf 8412724206189379584058) (lf 5973286983) (lf 5973286983)) (node (lf 9003074085041039229092) (lf 15235219512) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3424567) (lf 7674638250666331865110) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1253521) (lf 3539307) (lf 8117396142730743578656) (lf 1253521)) (node (lf 91277957943850287122137102) (lf 1008918473160097836) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14027448463) (lf 9372062995410194464846) (lf 14027448463) (lf 14027448463)) (node (lf 16980484301) (lf 7969741114352389636108) (lf 16980484301) (lf 16980484301))) (node (node (lf 7674638256168252850316) (lf 837765197262700590) (lf 8117423177522647384120) (lf 7674638256168252850316)) (node (lf 66524279136297) (lf 1135009372356165678) (lf 66524279136297) (lf 66524279136297)) (node (lf 102762974726248130400518164) (lf 9372026979807314968678) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16980582645) (lf 8117261024846317568014) (lf 16980582645) (lf 16980582645))) (node (node (lf 1812111373) (lf 963882479503720524) (lf 1812111373) (lf 1812111373)) (node (lf 104466222612656) (lf 1080987063388209206) (lf 104466222612656) (lf 104466222612656)) (node (lf 2089185) (lf 846761398985261082) (lf 2089185) (lf 2089185)) (node (lf 3482023) (lf 7010555462912068419604) (lf 3482023) (lf 3482023))) (node (node (lf 56628540137507) (lf 1144037459715145824) (lf 56628540137507) (lf 56628540137507)) (node (lf 14564335817) (lf 1135039059975864378) (lf 14564335817) (lf 14564335817)) (node (lf 9076843046387410583718) (lf 13154345028) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3178821) (lf 108861718052886) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1335429) (lf 3490127) (lf 7969741122048971030554) (lf 1335429)) (node (lf 7046897705) (lf 1117019160351539302) (lf 7046897705) (lf 7046897705)) (node (lf 44535388872717) (lf 9150548943038434689100) (lf 44535388872717) (lf 44535388872717)) (node (lf 132506789388489) (lf 5682236762817187397644) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1155085) (lf 3506553) (lf 8560262115688654241824) (lf 1155085)) (node (lf 1450033) (lf 1026938369496236076) (lf 1450033) (lf 1450033)) (node (lf 62128917192721) (lf 138554572144724) (lf 62128917192721) (lf 62128917192721)) (node (lf 17114718415) (lf 104463000387596) (lf 17114718415) (lf 17114718415))) (node (node (lf 3691192343) (lf 8926167094) (lf 8117540273311982485564) (lf 3691192343)) (node (lf 94905178124557991190806554) (lf 9371981913024715604014) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 53332287348821) (lf 1022431474018287628) (lf 53332287348821) (lf 53332287348821)) (node (lf 17114783975) (lf 7010609502809062080526) (lf 17114783975) (lf 17114783975))) (node (node (lf 2214813719) (lf 138552290631758) (lf 2214813719) (lf 2214813719)) (node (lf 97926681079912863791333380) (lf 918836584202731578) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15101305049) (lf 1044959918857977888) (lf 15101305049) (lf 15101305049)) (node (lf 3391773) (lf 120956211920916) (lf 3391773) (lf 3391773)))) (node (node (node (lf 565253) (lf 3178841) (lf 8560145018799807512602) (lf 565253)) (node (lf 3154468875) (lf 138555109081095) (lf 3154468875) (lf 3154468875)) (node (lf 130306960662733) (lf 9372026965513663807564) (lf 130306960662733) (lf 130306960662733)) (node (lf 909355) (lf 81373255860236) (lf 909355) (lf 909355))) (node (node (lf 113811198713999) (lf 8925921324) (lf 96768163708966) (lf 113811198713999)) (node (lf 1466515) (lf 1117019159478976556) (lf 1466515) (lf 1466515)) (node (lf 132506252353737) (lf 9150666042126304673878) (lf 132506252353737) (lf 132506252353737)) (node (lf 1085498367919587536) (lf 6124985643284297842702) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 2214797333) (lf 16912539702) (lf 7969885260326791331908) (lf 2214797333)) (node (lf 2072765) (lf 112155823800374) (lf 2072765) (lf 2072765)) (node (lf 136903762043033) (lf 1022413882368851988) (lf 136903762043033) (lf 136903762043033)) (node (lf 1121531563521802424) (lf 118756785979406) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 270353) (lf 16912121861) (lf 270353) (lf 270353)) (node (lf 98531217821735768226848774) (lf 1008908577555513402) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1859747) (lf 1044959919260631078) (lf 1859747) (lf 1859747)) (node (lf 3359023) (lf 7305631311597431685142) (lf 3359023) (lf 3359023)))) (node (node (node (lf 598033) (lf 3506533) (lf 6789149504627947126816) (lf 598033)) (node (lf 90673421238059478307651596) (lf 125351036895276) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 43435743043599) (lf 9150593980134220103758) (lf 43435743043599) (lf 43435743043599)) (node (lf 1941613) (lf 6493974566855176880140) (lf 1941613) (lf 1941613))) (node (node (lf 5436088337) (lf 136348368306220) (lf 7305793455477668479024) (lf 5436088337)) (node (lf 1098981675118133396) (lf 1116988373153005614) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 1728659) (lf 1135043460572577888) (lf 1728659) (lf 1728659)) (node (lf 2007219) (lf 82472901722126) (lf 2007219) (lf 2007219))) (node (node (lf 7969822190145161576596) (lf 1080966174076698682) (lf 120960238452816) (lf 7969822190145161576596)) (node (lf 139650796044462) (lf 123151745450038) (lf 139650796044462) (lf 139650796044462)) (node (lf 1810525) (lf 1022425977131155478) (lf 1810525) (lf 1810525)) (node (lf 1720444884832141374) (lf 6493974571253223391252) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 1351717) (lf 1144031962157006934) (lf 1351717) (lf 1351717)) (node (lf 7047028805) (lf 1135030263882711098) (lf 7047028805) (lf 7047028805)) (node (lf 57731273252903) (lf 1022431477239513148) (lf 57731273252903) (lf 57731273252903)) (node (lf 3211577) (lf 101165136543766) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1646745) (lf 3441009) (lf 8117414157129253093408) (lf 1646745)) (node (lf 97318524510351) (lf 138552155930668) (lf 97318524510351) (lf 97318524510351)) (node (lf 13893165199) (lf 138552827101268) (lf 13893165199) (lf 13893165199)) (node (lf 8523751535) (lf 7674638245168773726220) (lf 8523751535) (lf 8523751535))) (node (node (lf 3422724115) (lf 1080959577006932014) (lf 114361557975096) (lf 3422724115)) (node (lf 11511308765289750265880) (lf 1135019267960963118) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 12618104419557713788950) (lf 1135043461646319728) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 2072821) (lf 6789122473134578204686) (lf 2072821) (lf 2072821))) (node (node (lf 6241345549) (lf 1035940071326973957) (lf 6241345549) (lf 6241345549)) (node (lf 103366442483872) (lf 1035953265466703926) (lf 103366442483872) (lf 103366442483872)) (node (lf 1761487) (lf 1022431474957811738) (lf 1761487) (lf 1761487)) (node (lf 3178761) (lf 7969822183543728963604) (lf 3178761) (lf 3178761))) (node (node (lf 127005338427555) (lf 1080989263820882020) (lf 127005338427555) (lf 127005338427555)) (node (lf 5302231115) (lf 1144052856300486714) (lf 5302231115) (lf 5302231115)) (node (lf 66527500755045) (lf 1044959921408114758) (lf 66527500755045) (lf 66527500755045)) (node (lf 3162439) (lf 120956346138646) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1335431) (lf 3342673) (lf 96767358402586) (lf 1335431)) (node (lf 15637749927) (lf 138553901244518) (lf 15637749927) (lf 15637749927)) (node (lf 100344237589254090412032012) (lf 8855446073854818779212) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 136905372803273) (lf 7010402336126691033100) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 79174300680324) (lf 3359103) (lf 127554087092256) (lf 79174300680324)) (node (lf 11216124826914795094032) (lf 1026943867054456876) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 101553901350691461164236816) (lf 139654889193556) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 62129454063665) (lf 108861046964236) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5838921751) (lf 125353386082358) (lf 120958896275516) (lf 5838921751)) (node (lf 105015911276699) (lf 1135043457217134638) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332287332425) (lf 15234859020) (lf 53332287332425) (lf 53332287332425)) (node (lf 2039929) (lf 8117423154432903200782) (lf 2039929) (lf 2039929))) (node (node (lf 4228128791) (lf 123154228576340) (lf 4228128791) (lf 4228128791)) (node (lf 918844288368394372) (lf 8486421110491804434490) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15101272225) (lf 1022424878559035428) (lf 15101272225) (lf 15101272225)) (node (lf 3359007) (lf 6789095455934860443670) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1613957) (lf 3293529) (lf 8117504225823265783834) (lf 1613957)) (node (lf 12550791339) (lf 139654889193477) (lf 12550791339) (lf 12550791339)) (node (lf 121509793800333) (lf 963883575726997582) (lf 121509793800333) (lf 121509793800333)) (node (lf 109412288176133264657432618) (lf 7010438364923710062604) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 7600842263877932630150) (lf 112159112134700) (lf 8117423167627042734118) (lf 7600842263877932630150)) (node (lf 12685041829) (lf 138554572144684) (lf 12685041829) (lf 12685041829)) (node (lf 8855378520966094717072) (lf 1144052858179534934) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1085498367650955440) (lf 8117234003248553295886) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 5972959257) (lf 927843786745823290) (lf 118760409858116) (lf 5972959257)) (node (lf 69823216705591) (lf 1080976068271767606) (lf 69823216705591) (lf 69823216705591)) (node (lf 1008925627905540248) (lf 1022431474555158548) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1040507) (lf 5903633724897170210836) (lf 1040507) (lf 1040507))) (node (node (lf 6509830161) (lf 139646903238740) (lf 6509830161) (lf 6509830161)) (node (lf 7896134315035445444742) (lf 138550948036666) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 107598678076773038304280612) (lf 1022425978875985968) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3506479) (lf 87970996813846) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1187975) (lf 3457383) (lf 7674638256163890004000) (lf 1187975)) (node (lf 26941189349391) (lf 927843783054671916) (lf 26941189349391) (lf 26941189349391)) (node (lf 12322920480632667160590) (lf 1135032464248176718) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 7315693645) (lf 7305631306099873546252) (lf 7315693645) (lf 7315693645))) (node (node (lf 11879456911) (lf 16912539692) (lf 8560181059691454447664) (lf 11879456911)) (node (lf 34638441930775) (lf 7600896323561772761134) (lf 34638441930775) (lf 34638441930775)) (node (lf 51133264076869) (lf 9371981942711529554020) (lf 51133264076869) (lf 51133264076869)) (node (lf 1859795) (lf 6493947546356924235790) (lf 1859795) (lf 1859795))) (node (node (lf 483355) (lf 138550947823621) (lf 127557845188696) (lf 483355)) (node (lf 12819308721) (lf 1008923970718318646) (lf 12819308721) (lf 12819308721)) (node (lf 6241820749) (lf 1022438071759241238) (lf 6241820749) (lf 6241820749)) (node (lf 17114783935) (lf 7674566191972782178324) (lf 17114783935) (lf 17114783935))) (node (node (lf 15369281699) (lf 1035951068658057312) (lf 15369281699) (lf 15369281699)) (node (lf 99135754527527676485877828) (lf 9150611983537613340730) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 135805726957799) (lf 15235252284) (lf 135805726957799) (lf 135805726957799)) (node (lf 3359035) (lf 103364159832086) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1006739467) (lf 3359091) (lf 7969849211738563002400) (lf 1006739467)) (node (lf 131404458762415) (lf 1026933971449659436) (lf 131404458762415) (lf 131404458762415)) (node (lf 44535523156041) (lf 138553498271828) (lf 44535523156041) (lf 44535523156041)) (node (lf 7449927759) (lf 7969822179145682452492) (lf 7449927759) (lf 7449927759))) (node (node (lf 14161191059) (lf 138550142418949) (lf 127555697705016) (lf 14161191059)) (node (lf 2039993) (lf 1008901980485746734) (lf 2039993) (lf 2039993)) (node (lf 14564384967) (lf 1022395190134030348) (lf 14564384967) (lf 14564384967)) (node (lf 8121147495) (lf 7969714093854136991758) (lf 8121147495) (lf 8121147495))) (node (node (lf 6241394709) (lf 138552155930629) (lf 6241394709) (lf 6241394709)) (node (lf 13624713411) (lf 1144039658134208566) (lf 13624713411) (lf 13624713411)) (node (lf 139653010866382) (lf 15234973722) (lf 139653010866382) (lf 139653010866382)) (node (lf 3293449) (lf 8117414150532183326740) (lf 3293449) (lf 3293449))) (node (node (lf 1035923583082487942) (lf 1117018059967332359) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 5302214667) (lf 963882476215369804) (lf 5302214667) (lf 5302214667)) (node (lf 66527500754985) (lf 1022438075651555408) (lf 66527500754985) (lf 66527500754985)) (node (lf 3342663) (lf 6936696432321592819738) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 90119) (lf 3457357) (lf 7969714100451206758426) (lf 90119)) (node (lf 3825541159) (lf 1144039658604183652) (lf 3825541159) (lf 3825541159)) (node (lf 13893198019) (lf 1117004865827668044) (lf 13893198019) (lf 13893198019)) (node (lf 66528037642313) (lf 14496325720) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 13624254603) (lf 3539315) (lf 8117450185926272122912) (lf 13624254603)) (node (lf 131404458745999) (lf 123151745450028) (lf 131404458745999) (lf 131404458745999)) (node (lf 62128917192783) (lf 138553766740052) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175194343) (lf 7674692288364302270476) (lf 16175194343) (lf 16175194343))) (node (node (lf 14161240211) (lf 102263507337270) (lf 104466221613116) (lf 14161240211)) (node (lf 1531963) (lf 8855446057362144362542) (lf 1531963) (lf 1531963)) (node (lf 14430134471) (lf 1022407284762116108) (lf 14430134471) (lf 14430134471)) (node (lf 8523800631) (lf 7305658328797149446158) (lf 8523800631) (lf 8523800631))) (node (node (lf 6241296397) (lf 113258623828046) (lf 6241296397) (lf 6241296397)) (node (lf 1613893) (lf 1117024657037197366) (lf 1613893) (lf 1613893)) (node (lf 53332287299617) (lf 1022420480244023328) (lf 53332287299617) (lf 53332287299617)) (node (lf 3195157) (lf 104463537258516) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1335443) (lf 3490133) (lf 8117414153830718210074) (lf 1335443)) (node (lf 15637815465) (lf 138554572144645) (lf 15637815465) (lf 15637815465)) (node (lf 114912724082829) (lf 8855464088253328293964) (lf 114912724082829) (lf 114912724082829)) (node (lf 9150634525732254580904) (lf 5903624713299868942348) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 3154255887) (lf 3506559) (lf 7231970443788607258660) (lf 3154255887)) (node (lf 16174686377) (lf 1144037459110920236) (lf 16174686377) (lf 16174686377)) (node (lf 123709085573265) (lf 9371954913417183887446) (lf 123709085573265) (lf 123709085573265)) (node (lf 132507192074449) (lf 118756651761676) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 117657945956486) (lf 131948911968263) (lf 114361960628286) (lf 117657945956486)) (node (lf 846779546229620890) (lf 1008908577555300406) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 66526963769369) (lf 1022413881966198798) (lf 66526963769369) (lf 66526963769369)) (node (lf 13872496543863466033208) (lf 8560172033800502018062) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 4228046863) (lf 126452763508820) (lf 4228046863) (lf 4228046863)) (node (lf 1630279) (lf 8265069188806141919290) (lf 1630279) (lf 1630279)) (node (lf 123709622460577) (lf 1022418281623388198) (lf 123709622460577) (lf 123709622460577)) (node (lf 3309861) (lf 7969687076654419230742) (lf 3309861) (lf 3309861)))) (node (node (node (lf 581639) (lf 3473761) (lf 127553684439066) (lf 581639)) (node (lf 26941055131685) (lf 1008901980485435436) (lf 26941055131685) (lf 26941055131685)) (node (lf 8707800064226900869260) (lf 8265105228598277226574) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1958115) (lf 5903651734897633214476) (lf 1958115) (lf 1958115))) (node (node (lf 2214731791) (lf 123154362794028) (lf 118758396592166) (lf 2214731791)) (node (lf 16443187365) (lf 837765192095285294) (lf 16443187365) (lf 16443187365)) (node (lf 5839167571) (lf 8855473106447699329120) (lf 5839167571) (lf 5839167571)) (node (lf 974899) (lf 6789077437138304417806) (lf 974899) (lf 974899))) (node (node (lf 14563877015) (lf 963872583899070522) (lf 114362497499206) (lf 14563877015)) (node (lf 69823216672815) (lf 1008919572671742006) (lf 69823216672815) (lf 69823216672815)) (node (lf 1810643) (lf 15234924564) (lf 1810643) (lf 1810643)) (node (lf 139104597409980) (lf 5903651739295679725588) (lf 139104597409980) (lf 139104597409980))) (node (node (lf 2885984291) (lf 1035945568885194757) (lf 2885984291) (lf 2885984291)) (node (lf 1646665) (lf 8855401027962940342330) (lf 1646665) (lf 1646665)) (node (lf 134705812644037) (lf 1022420481854636088) (lf 134705812644037) (lf 134705812644037)) (node (lf 3260721) (lf 7674593214670058078230) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1253509) (lf 3391851) (lf 7010591498306157215776) (lf 1253509)) (node (lf 91277957943850287122169894) (lf 1144016568389681196) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 131405666967751) (lf 9150666037728258162766) (lf 131405666967751) (lf 131405666967751)) (node (lf 16175177933) (lf 7231862344203410636812) (lf 16175177933) (lf 16175177933))) (node (node (lf 11879587985) (lf 95661135872007) (lf 127555160834096) (lf 11879587985)) (node (lf 93696104730989123407757334) (lf 8486340039101441851438) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 102762089264516544363790356) (lf 1144052859119059044) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 8121131109) (lf 7305604285601620901902) (lf 8121131109) (lf 8121131109))) (node (node (lf 2214813709) (lf 927853682484691020) (lf 2214813709) (lf 2214813709)) (node (lf 12685025441) (lf 138552827101238) (lf 12685025441) (lf 12685025441)) (node (lf 138553499295948) (lf 1022408385213284378) (lf 138553499295948) (lf 138553499295948)) (node (lf 3293443) (lf 6494001592850987663380) (lf 3293443) (lf 3293443))) (node (node (lf 56628540153895) (lf 138553498574944) (lf 56628540153895) (lf 56628540153895)) (node (lf 14027399365) (lf 1135033562417643578) (lf 14027399365) (lf 14027399365)) (node (lf 9076870068535266394310) (lf 15235268670) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3522875) (lf 7674728322658879438870) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408207) (lf 6494001596149522546714) (lf 77978150488493595035746308)) (node (lf 7046766629) (lf 1080990363332509798) (lf 7046766629) (lf 7046766629)) (node (lf 1663115) (lf 8412679180088710447180) (lf 1663115) (lf 1663115)) (node (lf 136904835916005) (lf 15235514460) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 11476885643) (lf 3424633) (lf 7969930276531855818784) (lf 11476885643)) (node (lf 8781505959783715651726) (lf 16912121900) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 53331750395921) (lf 138553900974164) (lf 53331750395921) (lf 53331750395921)) (node (lf 17114718439) (lf 7674701295563557027852) (lf 17114718439) (lf 17114718439))) (node (node (lf 10268876947) (lf 112159246352438) (lf 108864268189756) (lf 10268876947)) (node (lf 94905178124558541550665754) (lf 1135032462100693038) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16577650839) (lf 1022420478901846028) (lf 16577650839) (lf 16577650839)) (node (lf 17114800375) (lf 8117360104038119899150) (lf 17114800375) (lf 17114800375))) (node (node (lf 10478164998020239933452) (lf 1117005966212005966) (lf 10478164998020239933452) (lf 10478164998020239933452)) (node (lf 55531042054213) (lf 1144050653250650166) (lf 55531042054213) (lf 55531042054213)) (node (lf 1585320401323032608) (lf 1022431475360464928) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3293463) (lf 8117504222524730900500) (lf 3293463) (lf 3293463)))) (node (node (node (lf 106501) (lf 3473751) (lf 7674701303260138422298) (lf 106501)) (node (lf 3959791659) (lf 1144046255808168048) (lf 3959791659) (lf 3959791659)) (node (lf 121510062301381) (lf 9150621000632472748108) (lf 121510062301381) (lf 121510062301381)) (node (lf 893003) (lf 6936642381429482881036) (lf 893003) (lf 893003))) (node (node (lf 5301985295) (lf 139647037456389) (lf 8560280132286187012132) (lf 5301985295)) (node (lf 3959873587) (lf 138553766740012) (lf 3959873587) (lf 3959873587)) (node (lf 132506252353741) (lf 8855473100950141190230) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507057856689) (lf 5534689832924518449166) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 2214797335) (lf 16911876101) (lf 120959030493246) (lf 2214797335)) (node (lf 1548475) (lf 1116994970222805046) (lf 1548475) (lf 1548475)) (node (lf 103972048137830297449857048) (lf 15234875406) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 136904835801273) (lf 108861181181966) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1288063580033433614) (lf 136348368306260) (lf 1288063580033433614) (lf 1288063580033433614)) (node (lf 56630687948871) (lf 1135020368277913658) (lf 56630687948871) (lf 56630687948871)) (node (lf 1876195) (lf 1022425978204897318) (lf 1876195) (lf 1876195)) (node (lf 3440941) (lf 6789122477532624715798) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1630343) (lf 3391845) (lf 7674584212968361459744) (lf 1630343)) (node (lf 33538124849165) (lf 112155286749228) (lf 33538124849165) (lf 33538124849165)) (node (lf 1695823) (lf 8412724217184495861838) (lf 1695823) (lf 1695823)) (node (lf 1859755) (lf 8117261023746805940236) (lf 1859755) (lf 1859755))) (node (node (lf 3288473613) (lf 131948911886341) (lf 7231970450385677025328) (lf 3288473613)) (node (lf 1098981675520901284) (lf 1008901980485500974) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 14430134467) (lf 9150666047623862812768) (lf 14430134467) (lf 14430134467)) (node (lf 2023669) (lf 7674521152677973508110) (lf 2023669) (lf 2023669))) (node (node (lf 12416458905) (lf 1026922978548154426) (lf 127556637229126) (lf 12416458905)) (node (lf 17114325179) (lf 138552290164790) (lf 17114325179) (lf 17114325179)) (node (lf 1728667) (lf 1022418280549646358) (lf 1728667) (lf 1728667)) (node (lf 2089087) (lf 7674539170375017906196) (lf 2089087) (lf 2089087))) (node (node (lf 11476983971) (lf 138552827101189) (lf 11476983971) (lf 11476983971)) (node (lf 7047028807) (lf 8486511182484352008250) (lf 7047028807) (lf 7047028807)) (node (lf 9003056068993060733092) (lf 1022421581634715708) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3473719) (lf 8117360108436166410262) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1384593) (lf 3285391) (lf 101165807632416) (lf 1384593)) (node (lf 91277957943849737030778894) (lf 1026932871938015276) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 13893198023) (lf 1144052857642664014) (lf 13893198023) (lf 13893198023)) (node (lf 1135039063399366860) (lf 6789194529629104635916) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 1204243) (lf 95666572001326) (lf 104465953177656) (lf 1204243)) (node (lf 66524279136281) (lf 9371783754641110941742) (lf 66524279136281) (lf 66524279136281)) (node (lf 1761367) (lf 1135043460975231078) (lf 1761367) (lf 1761367)) (node (lf 16712114405) (lf 84671925010446) (lf 16712114405) (lf 16712114405))) (node (node (lf 4093861909) (lf 1008918475777507404) (lf 4093861909) (lf 4093861909)) (node (lf 104466222612640) (lf 1117015860944044086) (lf 104466222612640) (lf 104466222612640)) (node (lf 15101255887) (lf 1022420479841370138) (lf 15101255887) (lf 15101255887)) (node (lf 3514795) (lf 8117360107336654782484) (lf 3514795) (lf 3514795))) (node (node (lf 56628540203047) (lf 1035953265466703877) (lf 56628540203047) (lf 56628540203047)) (node (lf 15638077641) (lf 9372026955618059157562) (lf 15638077641) (lf 15638077641)) (node (lf 9076870067985174806694) (lf 1022431477910601798) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3195205) (lf 8117504223624242528278) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1597573) (lf 3178833) (lf 91269800181786) (lf 1597573)) (node (lf 11342766245) (lf 1117019160485757030) (lf 11342766245) (lf 11342766245)) (node (lf 51132727140365) (lf 1135024767532449868) (lf 51132727140365) (lf 51132727140365)) (node (lf 132506789388457) (lf 5903597691702104670220) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 5167521805) (lf 3187075) (lf 118757993938976) (lf 5167521805)) (node (lf 26941189365777) (lf 1035945568885194796) (lf 26941189365777) (lf 26941189365777)) (node (lf 101553310987325458780586000) (lf 1144046255204073556) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 17114718383) (lf 7969876222341210996748) (lf 17114718383) (lf 17114718383))) (node (node (lf 5838675991) (lf 117656670355510) (lf 8560262131081817030716) (lf 5838675991)) (node (lf 105016045559963) (lf 9150666020136072118318) (lf 105016045559963) (lf 105016045559963)) (node (lf 66526426882133) (lf 1022435872064864268) (lf 66526426882133) (lf 66526426882133)) (node (lf 17114783959) (lf 103363622961166) (lf 17114783959) (lf 17114783959))) (node (node (lf 2214813711) (lf 1144027564110495822) (lf 2214813711) (lf 2214813711)) (node (lf 97926681115941660810297348) (lf 7896125300132025040954) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15101305041) (lf 15235022880) (lf 15101305041) (lf 15101305041)) (node (lf 3473693) (lf 127553281785876) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1155205) (lf 3211609) (lf 104463939911706) (lf 1155205)) (node (lf 3959775267) (lf 138555109204088) (lf 3959775267) (lf 3959775267)) (node (lf 121510062301325) (lf 1135043459230400588) (lf 121510062301325) (lf 121510062301325)) (node (lf 811083) (lf 5682272791614206427148) (lf 811083) (lf 811083))) (node (node (lf 113811198697611) (lf 9060139052) (lf 101166210285606) (lf 113811198697611)) (node (lf 12550824099) (lf 138553900974124) (lf 12550824099) (lf 12550824099)) (node (lf 132506252353681) (lf 1135039061854912598) (lf 132506252353681) (lf 132506252353681)) (node (lf 1085498367919587504) (lf 6493920524759159963662) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 3825410069) (lf 139646903238710) (lf 8117459212916736180292) (lf 3825410069)) (node (lf 1564735) (lf 963882476215304246) (lf 1564735) (lf 1564735)) (node (lf 136904298930377) (lf 1022418280415428628) (lf 136904298930377) (lf 136904298930377)) (node (lf 9187586568371679461560) (lf 120955809267726) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 794657) (lf 16912523348) (lf 794657) (lf 794657)) (node (lf 127008023060679) (lf 1035930175722389562) (lf 127008023060679) (lf 127008023060679)) (node (lf 1876069) (lf 15235072038) (lf 1876069) (lf 1876069)) (node (lf 3408175) (lf 7674566193072293806102) (lf 3408175) (lf 3408175)))) (node (node (node (lf 598057) (lf 3359079) (lf 91270202834976) (lf 598057)) (node (lf 90673421238057828838834188) (lf 131948911968300) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 12322920481182758551622) (lf 1135030265224888398) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 7584194661) (lf 6789122472035066576908) (lf 7584194661) (lf 7584194661))) (node (node (lf 5436219409) (lf 136348502523948) (lf 7969876242132420296752) (lf 5436219409)) (node (lf 1098981675520786580) (lf 138550142484526) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 51133264076883) (lf 9372063005305799114848) (lf 51133264076883) (lf 51133264076883)) (node (lf 2023651) (lf 5903651735997144842254) (lf 2023651) (lf 2023651))) (node (node (lf 1269787) (lf 1080966174210916410) (lf 127557308317776) (lf 1269787)) (node (lf 12819341497) (lf 131948912214070) (lf 12819341497) (lf 12819341497)) (node (lf 53332555767885) (lf 1022431474689376278) (lf 53332555767885) (lf 53332555767885)) (node (lf 1720444884832075838) (lf 6789122476433113088020) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 55528357404707) (lf 1026943869269082208) (lf 55528357404707) (lf 55528357404707)) (node (lf 5973352521) (lf 9371954898024021098554) (lf 5973352521) (lf 5973352521)) (node (lf 108203214782563847118798918) (lf 972880880249536572) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3227961) (lf 7010609507207108591638) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1646761) (lf 3457393) (lf 8560136014899087638560) (lf 1646761)) (node (lf 105015240155303) (lf 1144026463994478636) (lf 105015240155303) (lf 105015240155303)) (node (lf 16040714383) (lf 1026943867054456916) (lf 16040714383) (lf 16040714383)) (node (lf 7584211023) (lf 8117360102938608271372) (lf 7584211023) (lf 7584211023))) (node (node (lf 10134659219) (lf 1080959577141149742) (lf 118759604551736) (lf 10134659219)) (node (lf 1405189058262794264) (lf 8265069182209072152622) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 12618104419557713690646) (lf 9372063014101892137072) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 2007269) (lf 7010483402019495477262) (lf 2007269) (lf 2007269))) (node (node (lf 6241624091) (lf 1035940073541779532) (lf 6241624091) (lf 6241624091)) (node (lf 1597507) (lf 1080989262411497526) (lf 1597507) (lf 1597507)) (node (lf 2089175) (lf 1022435873004388378) (lf 2089175) (lf 2089175)) (node (lf 3211529) (lf 8117396136133673811988) (lf 3211529) (lf 3211529))) (node (node (lf 783718705347707014) (lf 1080989262411497479) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 5167996995) (lf 8412643151291691417676) (lf 5167996995) (lf 5167996995)) (node (lf 57731273498697) (lf 1044943973456347206) (lf 57731273498697) (lf 57731273498697)) (node (lf 3211591) (lf 127553416003606) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1597575) (lf 3375445) (lf 7010591495007622332442) (lf 1597575)) (node (lf 11879653541) (lf 1144040757645852677) (lf 11879653541) (lf 11879653541)) (node (lf 100344827939109294114947084) (lf 9150593979034708475980) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 136905372803241) (lf 7969633027961332547596) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 918813498284261508) (lf 3383707) (lf 6789149506826970382372) (lf 918813498284261508)) (node (lf 11216124826914660876304) (lf 1035951066443415596) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 114912858317001) (lf 8412724221582542372950) (lf 114912858317001) (lf 114912858317001)) (node (lf 13577312605488510992464) (lf 7969930265536739541004) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 84023517546404981246148614) (lf 126452763508790) (lf 127555966140476) (lf 84023517546404981246148614)) (node (lf 105015911211163) (lf 9372062977818008420398) (lf 105015911211163) (lf 105015911211163)) (node (lf 66526963769429) (lf 1022398488803180558) (lf 66526963769429) (lf 66526963769429)) (node (lf 66528305946681) (lf 104463134605326) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 4228128783) (lf 123154362794068) (lf 4228128783) (lf 4228128783)) (node (lf 8412634141899923931268) (lf 8855355991966666555450) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15101206689) (lf 1022425978070679588) (lf 15101206689) (lf 15101206689)) (node (lf 3408159) (lf 7010456384819777716246) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1105927) (lf 3318163) (lf 114359544709146) (lf 1105927)) (node (lf 11745452171) (lf 139654889250942) (lf 11745452171) (lf 11745452171)) (node (lf 130305886822541) (lf 1008919572671791182) (lf 130305886822541) (lf 130305886822541)) (node (lf 1958125) (lf 7674521151578461880332) (lf 1958125) (lf 1958125))) (node (node (lf 927837190414786694) (lf 8926167084) (lf 104464745218086) (lf 927837190414786694)) (node (lf 12685041813) (lf 1144046255204073516) (lf 12685041813) (lf 12685041813)) (node (lf 8855446076609906966672) (lf 8486529217773582450784) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 1085497268139327664) (lf 81373390077966) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 5973155865) (lf 927843786880041018) (lf 120959433146436) (lf 5973155865)) (node (lf 4228341807) (lf 1117004865827602486) (lf 4228341807) (lf 4228341807)) (node (lf 1117015867454570648) (lf 1022435872601735188) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 1007675) (lf 6789077440436839301140) (lf 1007675) (lf 1007675))) (node (node (lf 15100813465) (lf 139647037456468) (lf 15100813465) (lf 15100813465)) (node (lf 8486430125394151096454) (lf 1144016568389894202) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 107598382910851810972958756) (lf 1022431476434206768) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3522863) (lf 6125057705276382412822) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1253511) (lf 3506535) (lf 7969786161343779700768) (lf 1253511)) (node (lf 34637904994343) (lf 1008908577555300396) (lf 34637904994343) (lf 34637904994343)) (node (lf 114912858300615) (lf 9371972923417646891086) (lf 114912858300615) (lf 114912858300615)) (node (lf 7315693613) (lf 7674566187574735667212) (lf 7315693613) (lf 7315693613))) (node (node (lf 14026940559) (lf 139646903238700) (lf 108863462883376) (lf 14026940559)) (node (lf 31339772698647) (lf 837765193840148526) (lf 31339772698647) (lf 31339772698647)) (node (lf 51133264076821) (lf 1135039062794436708) (lf 51133264076821) (lf 51133264076821)) (node (lf 1859763) (lf 6789095451536813932558) (lf 1859763) (lf 1859763))) (node (node (lf 12550627475) (lf 138550948438074) (lf 127558113624156) (lf 12550627475)) (node (lf 12819308705) (lf 1026938369496236086) (lf 12819308705) (lf 12819308705)) (node (lf 15101305037) (lf 1044959918186889238) (lf 15101305037) (lf 15101305037)) (node (lf 17114718399) (lf 7969714097152671875092) (lf 17114718399) (lf 17114718399))) (node (node (lf 1026913085091496068) (lf 1080987063388209157) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 13490512069) (lf 1135032462905999418) (lf 13490512069) (lf 13490512069)) (node (lf 131407277777095) (lf 972881979761164350) (lf 131407277777095) (lf 131407277777095)) (node (lf 3391803) (lf 7674701301061115166742) (lf 3391803) (lf 3391803)))) (node (node (node (lf 5033287691) (lf 3391859) (lf 8117423164328507850784) (lf 5033287691)) (node (lf 131403519221903) (lf 1035941170838618156) (lf 131403519221903) (lf 131403519221903)) (node (lf 53331750412365) (lf 1144037459110920276) (lf 53331750412365) (lf 53331750412365)) (node (lf 7449927727) (lf 8117396131735627300876) (lf 7449927727) (lf 7449927727))) (node (node (lf 10403111059) (lf 138550143131694) (lf 7231979464182001549372) (lf 10403111059)) (node (lf 16711622825) (lf 138550142730286) (lf 16711622825) (lf 16711622825)) (node (lf 16577667287) (lf 1022398488668962828) (lf 16577667287) (lf 16577667287)) (node (lf 8121147479) (lf 8117288046444081840142) (lf 8121147479) (lf 8121147479))) (node (node (lf 4093911053) (lf 138552156397644) (lf 4093911053) (lf 4093911053)) (node (lf 14161584323) (lf 1080990361923141686) (lf 14161584323) (lf 14161584323)) (node (lf 1843297) (lf 1022407286104293408) (lf 1843297) (lf 1843297)) (node (lf 3326217) (lf 103364025614356) (lf 3326217) (lf 3326217))) (node (node (lf 1035923583015338118) (lf 138553766739973) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13893214411) (lf 1008918473160163404) (lf 13893214411) (lf 13893214411)) (node (lf 66528037642341) (lf 1044959922079203408) (lf 66528037642341) (lf 66528037642341)) (node (lf 3375433) (lf 7010483408616565243930) (lf 3375433) (lf 3375433)))))))
set_option maxRecDepth 524288 in
private def p33015 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c2c5c847cd91221f32440c89111021b323c2c8970f094a3e381867b08f20e9c3ac92150bad4a3642e87e2a5171c2427991ff0bad1e0644c8780a5130b7c17a528782a2039c03c528586822b5a941c1530e654a061c384e4a4ff207c27449d793ae276403c527da2c61f2a297c52f23cb01648f2883a903320643bc4839907220664448818a4f70d8c35b47a591121e92505ca07141601e293cc0df00f149de0a98078a4eb0a941b9527385520a9c03c52718d1a0a3a90fc697243d49be38a868f0ec149b639f833d1091494e3869252a47f48fc3b0482d912220b2935c705233149a633b84810c7a219c22b526790962052932c153044a498e0758078a4c31fac3f3485d90f221728fdc73f067a47ea92fc73f055e0cec18647538e7a1d4c363830ca4bb484c329525b836e163a406c89f101948062d69200a4b31c0c33d8750a4af037405d52558c9a1b742a95253823a0ba2928c3af0bad493e3328746a49b156c3308099232d492e0b5817d1e99492604c83910841491e3418756a48b128423c521988f617c435a5167a2c20c9c8b382b7243146463a4874b0daa4642921d1e500b145863288241048645823ebc8890fad219e433889b101d1f6e41f87da8ee71dcc3d652418cce1ad291fc6db064148f633a8750a4771a3435d486990d218f2913c409244d48e63468652a46f08f41a68324a46b08f43295225a44a20b23abc73d0ead48ce1218161064d48c6038922f80ea070a916c6810ead212638387548edf1dbc42451e780b2479c17b522b81fe04a229fc51509e914ee29d80750a7d48a6341873d0e0e0d1c3a952278d16194a912c8911145101e20584070059488e39e87030cf61d4a2edc5ad0bb548862d8869107761c642f7521f86a61d8290ec21d042e173290dc5b10b6a07e2432c77310ca18f290cc2b9081e10340165217880a10040165215a406228a909c5b30b6a00b2908c7050ea1201e43c8806a41f1594336874aa41b196c24083f50132107a905d16b10e148263da889f10e145c639e87528fbf16bc37986690b991efe7c381791d291db62d691708ed316b43ef87e30ed21db43db885910d209bc2ed84550c791dc63b887bea40f1764902c7b92407224442d516fa2de18f2900c3af0bb547fe42e8879105d47f63ac91ed04cd47ee157830c84bb18c431d86a504ba11628fcc63b08b147de11982af062947d60a38120a3e7131c27947518e7a1d428f8c89d113e20028f7c73d0eb247b413647bb90f21eea8f6c7bb10f22292091c0c1017e00840368122a3d707dc34981faa3d301340fb8693237d0bd617a805923cf1f648f2c86f0ef50b5e1bd83be859b0b3436a82d681f703f407d86e2a3c70ac4190409d8d1a028c04e8667010e08fc32951e18b3e1aea8efc4fb09fe1b8a845c3cd07ae422a8eec039029601e2285c5e307ca142a8edc1c903be1bdc16851d98392077a8ebc66b0cce18921c0c38108de0f0c1e0846506f6110a237c3df07c2110a1c0c46f0701475634883ff0ca5142e026850aa3a7084417851d182c60c7c2a88652a39f100c32951cd80e201bc02e850b83f600ac1e045078a16141c37151cb87c2119426051c9809e0f9403c51c7a13a1a7484951c58b621c5437151c3862e058a8e0c037013946ee02691baa37f085c02681c903f546f613b91b8a37707ec00a8078a373013410c81fc80030024003800100b20ec43ba87f5912e1fd28dbc70f236146d618a81af23671f7c44d879ea3631a5c1a88760a35f0cfc05781aaa35b19a43798746a3570c0c1828078a3531cf438383490eb1469e1f78078a3331cf41a1919922f51dae2ae83910dd602642d585c110a21dac8d2c7af100a32bc31d8420a34701b429e51a1901218f43b7886aa33f10341df519d913e1f728cdc73d055e1c1c18a9199a2fa1d4a25fd17f0b1112e625c8071097d465e23f83f5083d465623f858e995f198465751938e7a0d0434182330eae45f418851918c8a0c828c7c2b105a9463628a8588a31716bc2e551898806154a8c3c6d30aa545ee39e834302ba0cb41178310a2f30bf41684c6187d21cc2559d17b19d2318467591870aaa06dc8bd8ce919da318467586ed231245e45598746a2ff45ac4204ab3a2fe2f8c376873d0c8a19b46168ab301320bf415882d1064e042c0ab8b7f031a1c1c3cd87550ee222a28c4c1b722f633a46308ceb0dda1d1c507866d185a2acc83c80991d1a038405151878dda1d228c2c11d035145fe1968ab287330e640164c6199da45e46768c61230a2f8a8bec8a122c7226c3ef4c618e7a458c3ef876911423182657c09904ad318639e87550eae1c143408caf0aea31828bdcced22f245ec5f18ceb19da1bec39e87550dea45f43368c2d0ab645fa8bec89d0ee621048c28ceb0e9a15548be5185866233aa8bdcced0df61cf41a1875511421da43ef917b22c705741959163061d460e2ab918188fe16228bdcced0df61cf41a1875522f645fe44e8773108245f60db858d0a3e322a8bdcceb0aaa1bd43a6866d0ab630b28bcc34916fd45de1f58628a2eb06dc2c651738e7a1a0c11691718ea618f4450916f9136219a8b6c2af062545ae44f889ca2d31dbc45351678aa61b8419351658132063a8b1c2af16fd45862a984d309aa00b21c0c3810789292e1fa83af08ad188e119822f1495188631080770c45) (ReplayFast.packedGroup 6 0x47da424c73d1091215e04191c286231cfc18845bb8b5616ea2ebc5ad0bad076e01981da83b300cc0ec4395806a0e521c9c03507250e5e01a8396813700bc04d411f8086047a086c031021902c602080b083e301140f8484f8e7e45b21d9c04707650ec602383b0876b011c1da47558e7a1d522ecc5ad0bb11e5644d87949007226c401482191362082425c89b109d1dfe44f877e9053227c42b481b913e20a23cec89f0f391fc643787f08f8f21bc3e347f990de206a3f5c86f0ff11f4e3f587d28f471fac3d1479b8fd61e6a418c84b1061209e42588269013212c40447a190961e823ccc84b0f3121a643c886890c721e443b48519122223a411c89110451fce44888508fd31fa43f9481d8fd220723fec7e90ff920fe41f88628f9320fc3e447ab907e1eaa3d3c83f0f4d1d9644c87648fdf22643f74763912e1d8a366c8870d9921ae44286cc8fff220c366477f90fa1b3231ec86d0c791df6435863c87bb1ffc1ee40598efe01623bbc77d00b11dd63bb80588ecf1dd402c400f8ece003a3b2c765001d1f9e3f387eb115245c2916c73d24590c3639f830c862b1cfc18a430f8e7e0c3a189c73f062516f62d585bc8b7f16ac2df45c18b56170222fc04f08bd4b6602492d8a3eb012c8fa52578092495a4c9c5b113254af633392bca3d3085c8f451eb809a47aa983c0e3238148762d7921c85af013c16b522b809648aa908c6812421476610b91d88a1708742855305810647020fbc04d03ed07e602681f883f701340fd41ff809a07fa1e0c04f07810f1602783c4877f013c1df43bd809e0ef21e1c04f078507f602681fc83bf00ec0ef40a1806e02820e9c5b503a50e162d98384822300e408840bd809202f2060c049018117be2d885ee824b012c0924129809604a2093c04b024d02fe02480be8173012405c40bb809202ea04fc037013d028e01b80a28243012c09045cd8b5e17322e7c5af0b9d17b62d885ec8bd716c42f545e98b6217a22f3c5b10bcd0e7e01e839e873b00f41ce43a3807a0e8a1d0c03d07410e9601e83a48ba316bc2e844638092118a94ec6632539486e026921a90cf219c31e5303865e0d52891cad316c62dfc34a83c316964bcc1d7806f21be07f43af90c304be448a97ad15721fa439c97a8ff6a5c32b4c5b18b7f07862d2c05783af1e5e37e497080c0a6030d2c96852ff845a295a97ecb8716c6150c5b6851b21c54bee9798b8716c615cc971854316da4be628d8f34a5ef102423c52f581ae045c17a52f395a62d8c5bf83c3169602fc05792f1875e3cba977c4090ca51d8e3b1800ea5db035c97252eb898e2d5a974c7390ada14f2973cfd51e2604a401080b88ef701643bd886f0fb20bc2972c3cb25354b8e05c92e18116023432952df8a363fca96ed0e721c61c8486651698dc604248b444d18c9e090c12086e3099f133c268802ca33f41e48898587223145a6327864d0126484a40ac67b0bb11d6639e868108b21d648b4881488c7037c23192d888bf117c8cf52db8da21b5c39852d9811a02ea96bc049009a0a3296ac683015e46a48f6826ea5a71bbc3098730a5a319fc3818758a59f16ac2d68cdaa59b0fd423f845898c33c7c13090be8b971bbc63085caa59740740b38e78a5933de40b290228e771a0c33d8b128e731ce4367873aa58f3a4c7c2817920fd4a6629b9298a58b05940bc8e4ea58714d428852c19cb63d6c0c3907e9f673be47d981a120014afe8048fbb03423bfa95ec68b09421aea95dc68b09521aea95cc2fd05994ade8b5884ca56b16b433f870b03de17623eec13705e91dce3b987dc913b227c44e9222a40b481413350118b624042959c70f1cd14ac67fe8f4a8f6321e43d852af82da359282ac03900761bc48c750118c221c444c94f69a0223da40b29054a55b0a5413352ab9ec64aa673292a782da402a952c68b094a1aea951c6110d0e1ada409c87910253ff69508e5902da3ff2950c16502f2392a94fc5a70385481e39f823306720c32124c2490c22286c90388db236e28fc381867b236e28fc01c803b05fa0b34197919912bd481e1248611143623fc33f85f1007a4a7450085ab007200ec37882fd059a0b4c498832b065e0ab438581ef11b6257c2ec822d0e7e0ce4946830ca3fb192c35d518d8cfe1c2c0f7920704d91ed644f87b48493092401d8da3049200f494e8a011bd616e470850a1840636d2734c6890ec10926378824893271a1c2f44249849228fc38786890e661adc1ae8760849309244c9868b0d6a11ec25284a113ce25fc73486f90e221c4c50d89d10cf61d4444e889f108226dc781c557231939a612489930d161ad4252806700d61cc43b6c5750a79092612484558d1a0a9435b4249807a4a74500805b002a01a446d824914361c4434381f70bd1092632f8011089e016c03280bd11fe005403485d303f21db4498806b002e113c02d85d3077e1c0c11686810e7a00dc01d834703de11548fe8249049639a23b6c7030cbe23fc11686810e7a0cac498834703de1da48fd832f12bd115638186810e7a0d1c0f78f03214211543b6529d8b5e4a7242dc85b1122204294ec6ef0c26172a429c87910a5222633d85d68ef322243bc8058a537126c40cc81900b14a6629c807890ff226c43f86cc8f0f22643c352978fae1f1294ac539252712dc03c528596624a145c852918e06)) (q (ReplayFast.packedGroup 6 0x147c37487230be217d45bb86f30cd2462c2e682d7237e4b928c1c71316ae2e243768735236a144c8c18b3ca36b19b42b1874480ff2d2c5b6807f16fe221c5b183c3075e46d45c385430a36452a8dad1b700fd221e38b91b08e3f11fc443407f8e3e15ac38f807f08f62b4c5bf8b4b015e46d45c592690ae22d8c1e192f0a4d3037c05f471f8e3e01fc94a9268a54319b43a3529588da15d45b68b87024e2d8c2a1851b1e6a3fcc0cd9097251703a40e15269970e2b4c5bf84c1169601bc06f80af03fa18a47898f091e721c842ea8f351e5e474e27e85428e3f01fc23d8ad316fe474c38f8b8b236a15ac5a551d380fe49a45b68ad316fe2e24376857516c64a545c5834b1106229c3b7925125161d2433684c301d203ac8e9526996da2b4c2608b4b01d2037c05781b71e01474e9348372a36b0d2c44188a5102619fc057845b075e15a45b1471f80fe2b4c5bf857125da2d8c384847b0cfe02bc1d7845b1022480c96a85d680ff01fc2bb871ea2473c040ce8ed4a1fb084417a50e78dda1cca863c2270c49249e2b18b3c924703fc090471f95a62e2c1a58b7f1106229445187bb10ba214438f8b87124e4b845c492a112462ddc8d686f30e8a15845b6854516ae147c1ac912c92471b9c2fa8b8b0e062b4c1a5867f124643f48ab85d90bae44c439181e506c204fc891909d1e7203542c380af2369249e38f8ad317160d2c5bf8883114a249c9508b88924f1c7c5c38ad317160d2c5bf888311462144452885d0e0619fc491892717124b148738b770de61d148c585cd0ac246fc5b68b570a8a147c96e915d25ca431c13082d708ea3cd2873c6e70bea1c9439191570bae439c10883cd027e035c3bb87db23a54b165c385f10c421bcc3a2856116da2d5c6fbc6e90a3e1c8a44dc7770f920a7a38fc07f15a62e2c1a58b7f11062294429871f16ae1c4c32a8b890dda19a43368b77167a1bac1c887330be216ea38fc71315a62e2c1a58b7f1106229c3b78b890dda1d1439a85550ac2144c8ba8b6c8bef1bbc31240a7872216ea03fcb7f15a619fc0938df7171201fc94a8b8725c2029c3348b770dce17d497e40a79bee2e2403f929525c22e1c5b1812716fe2b4c33f92ff21fa4bf4360871f25ea292a03fcdf7171246e45bf8b63024e2b4c33f8b8b0696220c45288a3114e2174428876f00fe2e1c97092a125161b9437992d125cd01fe5698b8b0696220c453876f114620b445287bb052a2d8c38481270cfe16b449189270dda226c94581eb03ca18fc32186550cd219b45bb8b3d14ae08b48b9912304d601fc1fa83f7014e2d2c23c91db074e17c42fb8739258a144c27b52ff96fe2e1c2fa8b7723722b4c49492ff26020f0c5a592f3015e03747975301a5c22e1c5b1857316da150c28d914b25c64ba297fcb8716c60e9c2ea83af216e2d2c39085730a864b9297ecb8716c62dfc7fb92fd075e13c45a5915d0ae6150a97ecb7f16c61c248a785d7078621742b9889316da146c39152f596c6049c7fb92f509e215fc2a1915ca5f708cc18a52f596da2d8c5bf83af25db15cc5a552e98dee462a973c7090bae1c8c2788ff6a5c3089c31452d58be24ba28c9c0dd017d226e1a58295217e226c7e483610336415a8b7c0a72585448e14a80a525fe09aa6fbcb8923264a545c38b7f15a619fc89186550cd219b43108b77167a295c2fa822d0af22d8c5bf85ad07862d2c1d7888f07ea37dc8b7512392522e248c99295170e2d8c5bf912325aa17c42fa8b770de6462c2e691bf0a824b8c97292e10ae6146c5b652e5a18e17548a552e386f60f0296acb8923264a545bf8ad30cfe4b8c1e18b4b015e4b52971c9291712464c8919295170e2d8c569857325fa2db42a1851b1c124574314806f043a4bec13090c6a24724a489152d596fe2d8c1d78b870b5a223c42f926708ba0fd459e85630e8a2d5c2a086f30a2e18848a452958dda1c3c39a87330be22dfc94a8ad2a2df45bc42c52958a262d8c33f92eb14960ebc2bc8b4aa3272e245bf8b630e122b4c5c5834b1106229445188a710a21dbc8c98b8725424a2c37286f316ae4a545bb52d18bea2dda950cb8710a62dfc32a86690cda2ddc59e86e70bea16ec1c88b56a3274a845698b8b06962d8c5bf8883114e1dbc4948b890e12049c2d68923124e1c74376928b0c861954334866d167a295c8b983f907ee0fd45a592d10be21ccc36c856b16da49443a485530656055c8c98b2d062e156c89752d1845a0d2c44188a70f42229442e87bb0e1219fc2d685d90bae476c0f581e50752029497a826b0c4a0a5c03792c525ce06b409d82f4a58b045c08d92c38ec61d9a950cad317160d2c5b18b7f1106229c3b788a310a22e24384863f25161b9437986ed16ae2ddc5c392958bea4a3e28b8722a5172d8c3a2856124a22db2934c33106a949462aa8b5723ef14548ba51ef86622cb48cc8a56a3b71cf494747698d0a1da28e1c04725d946d602392e4a3370fd4934425d8d0a09728c6c73f236945b602492e2949716b4945489f896a4a5244dc68323dd027601b809c913300ec8ed4897868a4b522e5c5af0b9522462d6918c911f1c249284381809e0e023b5c6610ed5222619e919a910f19f452548858e7a4c0240ac5ad1029220e39e92d090fb05f4962487982f64a8243bc5ad111121be38992c28247012c091486d8672) (ReplayFast.packedGroup 6 0x4cd63c38774a66719ac1d0532b845e0c42994c7050a2a1d548bf858c90330ac4371449990321262989c08b01814bfe04291c0a5db053c03c4a578e22295a5b1c799031d2cf619791e2924f1b8c16bc37f073901fe16b856b00fe0b5c59e86cf0d222db45c486ed0de62e1c5ab8b770a3e15e45c586fb0aea2d8c29d8559243a249c8ad5251869a4bb259ec2d70ad62db403f82d70d222d5c2ba857916c62e2c38284c70a2a4bfc29d8b89236a2cf42ab915b0a9649448218845108220b48b584f503461d52912d22509e94bfe5ab8b6d16c614543828711171246d459e8557243a4cbc5bb521d8722197437584c709ca209440f8853103616ec27991ef8be20e9c2f34b4b8a8e1b8a52bc60f15a50b5e9948b4b26262e2c3408a57170e1bec16b91ef17112b4e2f385ed0c7e1a4c90e932b03ed0b5e5a5931317161a0452b8b8700fe2db42be8719171246d459e82d715a62dda16bc6fb0cd20b5a52bcb4b26262e2c340873d266615a45b19211114a2e248da856125fe2cf43a48b7707ea19742d5886914ae08bc1998b2ca66701fc3888b4b26262e2c34085b116da15f426686e326662ddc5c491b5167a2b4e5698b56a6671c44307873109fa179c2f6863f0d2648748e44ad38cba11fc1fa85570dd60e4420d880510021fcc40685bb259a115c2f880af074e2b4c998c6930bcd4cbe19a91aca65b0bf4399532b83921732989d31326531bd45c453138ada2db42bb8b6316964c4c5c3851b171246d459e84b908fe14ec8a9532786f60ef2989c56d0aee01fc9898b7716962d8c5b69327171145d63b79174a64f46d459e847f07ea2d5c992c65d0a2a1bac26385570722139420d880710494c4e38a860f26264c9439852f5906221aa2b2c56525e94c96347871507c60fc42f353238d1e1c542f785e7043a18aa989c68f0e2a183c39985e70bd2086c1de802b236e07da985c1951fc902ce11f80b3051d4c060908510a5cf0d4493752dda12642342298f00a5ab08740fb51c983a207da5bfc3930fd2016203fd1c90ad6472403f80752616049c5b18b8916fe2d2c33e92d50ada2e2c92c88a5114621744289300a5ab2dfc5a5867d23924c2c5b18709171215b437691ef1715472603f80752616049c5b18b8916fe2db48e492d50af22e2c33d9259114a228c453885d10a21dbc96e92e6a62319a43798744a5ab47245b68b7f26162d8c3848b890dda15e45c5867b24b2229c3b79312a3932db49858b63171201fc5bf8b4b0afa0ebc9918b870a3614ec49291c922964c4496a532396962db4376870f236a2cf425c847f228e0f8c1f28730a61715a42ba8b8900fe4c8c5c3857726162d5a991cb4b16da1c4c376853316ae1cc41f7861907d62ddc8da8b3d264311fc1c8913aa63f223c391931d9052222a8e4c07700ea01c48e483f122954c2e5c58b6d26162dfa98dd097211a13c47de45cb8c32172a98cc87f11414c5e11e8292a62b0bac167531187be4bae33492eaa613022405c503981fe0514090407f80fe0bac5bf903926122e1c37e856d17164964451885126222ddc97f8b88a6130bf403f51ef8ac247ba81cc07f20722e2c17e9308a62749448f7d1ef0e914c265bf925911462144381867b05d62e1c98493118dce17d439250398aee40e42bc9310a07315dc5b1807f16fe15e45a583c3075e2d2c3878929124a46c418291ab15a6049c0578fed1e5e036c962908d032a40e2986cfeb034e4482979c28f052208ec0fd52ed847a0c82962c089018143ce84e90970e4241ba3e4c7770f920a722fbc5f5014f1974053407fa58a15ac962807f00da01cc5bf8b4b0bee2e1c314856916c60f0c1d790f3229e1c848a58151028e42347f6819b032a4bb22fbcb7f258a01fc29c80730e72189437787350e1e2e2c33d86db0be217dc5b187090b5a2d2c4479203114622148b88ad3066e0d0c596823d065e0c82962d2c525e64c442bc8b8b16da2dfc9868b86a6232d8c5b68b870a362dfc5a583c3075e14ec8a552f3a58a2d8c5b68b7f25e62e2c92c88a70ede2e243769251236a1d1459e866916ee2d5c1d28557261f0e4489f52f38af24b1403f806d125215f48db92f2a58b2dfc03f807300da17dc5c38629258a2db45c5930d96ae4c2e92c88a310a219ec37e851f0dd21c8c2fa930996ee2e2433486f305ad4bae379918aa58b1c5c2bd91b116962dfc56981fd017e02bc7848f131e7217543908f2f09fa3cd22fbc71300e614d439c85f70e6901fe03f8b7f0b5a15a42b6856b16c62e2c5a583c30cf649641d788a521e6217444792c5170e1c842a0914aa58b4bac9625301a5ce4bfe379866925fb15843a252e7970e2dfc5bb86210dce17d497352f58cda1d12978c08924ad4bb6797903925a3022405d52c58e12229496288a285470a8c1508078a58b2174416887709e617c4289873880ff2db45bf807f25a22d8c9628b870a86146c96a857917164964453876f17124b76379866924a21d1296acb8716fe2ddc31085f522b94b169688b6300fe2db45bf8b890dda15e48da8b8b167a4964453876f24a21d1432a8669258a2dda8b2c1b722c94b462ba807ea58b2d8c5b68b570a7a145426385570e7217c41c886eb252b16ec8c1c4e5104e215216bd1ef0e8d01fe5b68b7f169601fc5c5857d0e06496445188a710a21dbc8c18b89170e2db45bf8b570a8a))) (q (q (ReplayFast.packedGroup 6 0x17941e054a5a84e04824e1c9c3008e143479749c3808a3c240238f2f1386179469789fda84e04a24e1cf35008a3c240238f2f25c63ca4a5291bf0a163c142e78f390b7226844e1851713f9529628594a5028a1ce2a52c1250a16009c39c94a3843607eaa50c0f702820492a4fc2b704820c82a4ec5ef25aa179aa4dc5d10446462a9b4c16126d1510e3739442a9331c3ca35549781d203ac1b8534b81d24d2aa4ac6670966038422454938cce128423c9425089150ee28f86fb28761632a48c0db2611523e35886ab0ca5523635e83690e71522e8d580790c3e1ce2a44c70722e1134638c84d0a90f1a1c30886b4a90b199c35c54838d1251aaa40c66528ff0ccc9cc547da8fa1ce429b85390d7f49cc35ec6bf0c7e1af2a3ec4b70b3612d48d58738a8f7199c25786b4911f16b444754798dda493aa3bc6e10a8e153c8b08328a8eb1bb48da5473a8ba1a7a98fc6770b5a17ec98f5471828a049aa37c54f22cd51b62ff8722a3ab16c48ea546b869e1d82a34c3870b75519e45188510e455106a2085bca8cb510439154638e464c742eb5461a2e218d4186545f8e4a51764288874a8b71c642f354598c1a1a1c35a5457a7a645c2a2ac80910a9514e1f583a4a8a3183c39b544f875e292aa26c3350e91512e3369396a86b19d437d85ff286a45c28c2c34923094c5645288a310a621442de872503aa4c52a24c6db059d50f6a1e88a4a88b0ac4a225233880648cc225844301ca4702a23c15f288b463c167814b022121ce4258872a7bb4f7445154438bfe16eaa20c84b111950fe2f985baa87b218c350543ba2fe1d42905d20b0ea150e62ea915ea86f13343714acb867a2b2aa1ad20b0d3d50ce5598cc6a8634ad40f788610fa60ba2a16d42d23e950be30f824900f150b6080810328554a7e074929ea8571cb439586e2a85303eca0d5427820604043715425810203648e054238d260a2aa10c4e1283f03c408653898c4a4e24315444d889a190c222442d888210b4329541d856e0904193541b82920442a0cc5c308620e7a353c6ad0d4e194a9fbc3eb0cce4fdaa0bc6630c4d50562d086baa8271bdc2e847918ffa1e42a08c4e106f20e4aa07c0eb098550360368542a5cb4b948ae540b886e130aa04c0e50981501e1f283c2a80b18fc3248448a807500c28f851b1509500e5468515153150063f48788a7ff01dc03784c0a7fb03fc8fa53fb82221514133c6f101f508d608e93c91fe508c61ec869d04ce09b4118823501964b0a1b5c2f906d54fe637a874ca7ef170c1cf53f58b920e829f9c1050dc54fc610b81f6a7df140c09253ed81f204429f5c083013d4fa638b8760a7cf01f405853e58102036405d53e38e7e1b0c3a9c8690fc622943a946c38d861b249f0d17122fa0c329efc22103bd003692180590f1a1ff408f800d07614f764288724a7b71dfc44553d98192031c82e53d781aa032c7794db187ae37fa41fcdf11b621754702460b8eee20fc30553d58e06488c90a887684d708cc13552e387be4b8a9e9c85111454f461d08442a79f0cfc11991af23660c429dcc71327714f1e0f78896a7730ac437883270c9e1b8a9dac1e925852be62a593bd15f14e8e0a8853d00e2070a57cc54b276a2be42ca855f0ad615a467c8c3318d20cbc65b868107ea48dc03f8b19270202bc45288a3102620b422e93b9075e4e1c6754af98a964f1c57c8cd1196e0cbc382923700fe2c649cd88a3105a047429f8c9495f30cbc57c81b719a12be666893c70a9601fc2ba923715f2229c3b78555279e4e8c64a53cfa78e152c2ba923700fe155457c88a70ede16342899384a79b131c27453cb81c2028a9e4c143024d4f1e9da8cf8a78b036c05f53c383aa32ba9e0c0d901454efe34191709def068477b53bd8dea0ccc15887470c8a0c9a9dac54b27694eee3b7858ca76b0d3c19793b4a7734ddc64a8cb719ea4ede263937ca76b0c8c19286db0c961d829d9c5150b194ec632e9394a75b490c9d653af8df61d529d6c83b0a554eae28d851519254ea63768730a74f03fc09253a5975611fc5cf53a399ea147c2c653a180da04429cfc6910e320eec2f3539d869221229cdc34b0ea9491e1a59246a7331bd43a35343869e0cc49a093430e8d4e5e37a83350e8d4e561c885c0a7270bac39a44d1856213448f147d783de494a203c4070ca518f605783f504de1dc431e47c58f8a1f5c17b4821904222829c8c53127094e3e38c86e294af1bbc52b538d8be24ad29c5c08100594e2638885eea70f1c449ba5365869a4d929c2c71326e94e0e383870119ed2be68d493810d062be29c0c68123514dfe3879374a6fb04749bdc51709e94de628b84e4a6ef1c343808cb4a6eb1bc417e8734a6e704741d784f8a6e30ac4193536fa42a4ad29b6c5ad0e1622029b5c2b106454da61218324a6cf10ec3295365847a2cf29b1c11d1fc14d86057868504d535666ac92f4a6bf06540cc8fe0a6bb04a4915810106454d6e1579252a6b301dc0398544a6af07bc85f5355815e1a149665353a5ea13d29a8c11d0e1a14fe263853ea2f31bc48bc534f828e049a9a6c34506762ba29a5c0e1088d4d2633581dea68f086c0fe534580de01cc0e153438c7e191491f53418d9e1b543b0864b064149760b0815f063e497299fc76f11294cf603684c2a6770574187533985620b4299bc1430241) (ReplayFast.packedGroup 6 0x1d41d0553b81b64b42081c14302064e9c2a9530d8f42229a70fc2a524e116460a4811127da03f42a943818aaa06c42ad8c0908060e0419b8361261a32742c88c950cce4af462186812a72154c0ab8e1f22e21bec3818c992546323a70fd2bd18860cdc45088a722c61e840d580af1c3e2bfaa9cc4cd0af94c361a7835116b62ef457f873f02ba21b43f287a10af246bc6215239804a00a426981630aa516461c0835b066e156c60484030aaa19d43ab88a5114e1eec3b787a124722bfc2c881c300e2036c07480e108921114a02866b0a162a3c23c8299045a4d846214591836201b40a8814902864c342c885811f26062488c45918b2254e4a9d8fdd0aea119463a84f1221d54ee0bb8189035215d42328c7509e23e32a9cd11303123e42986caff0d36310c91780bf090e54ea91cc381066e19d43ab88a122c6387e1a68bbd22f62a3a1c0c55b1812100c2aa81b12a72154c0ab8381193a387c2c092390aea310c5ad93810692228445391630f4206ac05280af15fe4c349179126a61b1a34152828f151e08f48bd8bbca47348e463a815703624c3270fc381193a387c2ba93a32a7a2bfc1a5912caa83199c34584a108df524c221837b08de0f04a2c850aaa7b15542ad8c09080654e470f857518ea0e0464e85530d3254f464a866709420a9435d553d8e0a055c0d8923d261b229c3d0918516b5387e1c08c9d0aaa156c60484032a72154c0d8857d1886387c64a84870b2221048b59239a73a2d6a70fcc4308061554a4a8667038601d40a881490286387c041808f0112112475d94bf24722bfa70fcc4301763aec57f82a50d1a0a3c3278e1e9d7702bc1a58f1a9c3f194c70f80af15fe470411e8bbd06863e0c0c38e909c3f3aec0c391c11c3d0e062aa855b1812100ca9c85530aee15e463a93a3188654f4aa08e69292a1a2433386d70e2a194c647838124563cae04783af01764c34795554198863254917848722a554fe0709304aa7b15542bc8c430ab6302420195390aee31d42a985810a3632648db92b3258a2bfc917953b815e3ccaa9cc9bb136e1b642668c75274654e464e85791cd2310c64a84870a9e51dc5de815d245e40bc81d833f0a362bfc8db8c98a45f03a491784c0aa7326ec4db9477177a05741a1854f206d54de8e0844caa6b45ac9085533875e17d45255531a48620ec29653f3820e4fcaa97c01b002605341f68078aa5b1a4c329552b88ea4f92a94c7fd00b1534607294d0aa4f11b406f80baaa4b1f6c17b552382a215123c8c11f0f220ecaa90c15129d1547e01091c0aa3b140c294551b8bc607eaa8cc3e108ca0ef2a8bc3eb074154561f283c0aa2710f404f551182a61cbc1f88540aa1f038404f550d81c24702a85c37b07be0e72a84c3e90a79541e34b926f29460a2aa82c3cb0761540e1148078aa0302fc1a8857ca9ff46dc2be54fd8fb61e3aa7dc6130cc61adaa7cc0f929c953de37882b123bd53d6008801900f1099e133811081f703ec08854f380da01c42a254f187da03a425d4b7f808e0de45bf54ef810a021c32954ed8b920e7a9fac3eb27e953ae0398126a9d300dc070807884ff0f241bc83b107261fbc3fb427584ea09fc329442781ca109c043809ea9cf092c04d425980da01d4260866709750946128863104b11eae2cc81c283e31eac0f841038a12040c09254e5829a04428d1c07123451fae23a92d0800b1fac92180050761538e26084bb29c3199c22551a781d6469a05ec27903f2008c05e4e2587ce10bc1ce487990f238940b48e2ea9b7536c0bf81691a05537e2788d5e9097212c42c52898112484a6d5cd770b0e35d26a9cde31a2237246d58d53042a00bc066813b2511533e0638d2aa14334cc09c8d90990317ec6404c2f8be630ba6d0d4cf21423682a6ec13d026a34fa06cc0d9010202e2a6dcd6f02ce343aa6cd2430e421f6417b54d7829a1512a6ac0d7019234aaa69c14101ee0442a68c437013d533e10782091b31367601a80331b3934e669c817b02d234c269ccd3902ca35baa66c0cd01aa3452a65c43d0745532600c805d013d370ea648dc3040a36d2a64c21304123692a5bc3e3296d531e69f85871a790c4e43487e3062550d632b9434991b1e643f24c85990a17cc6464c03980e300c2fa8c00a98b530c65f85ff198d530e2fa85fb19815306010809e9b1716e46c54d55808e010c6aa54bf8dae1b742d885b30a2211941df54bd9c2238243908dcca52b19741c89294a97737ac2708e08a97316bc2d983a0a96f16c42d984fd078152d67048e010b0e365aa59c42f29630f9c1cf54af85be352a8f2c03923c952b64509163061d52ae2d785b100c6018431254a9a95234640bc8d40a95305f40c08cfea7df382c0b593eea94f07ec145540b81ca502a1fbc0e509750e2e32e838b07ee10828e1c45323854fbe6bd8e0b02fa06046a18d1b23cb03e404192129e5316bc2d8807500e618924e1c6f30e9926c633a86fb22e10b1e02182c71da926868f285288fe318fc322828e8bcb051c9f7450b86f60e82163c0471e5e143416345038fe220ea163c2c700ea049a163c5e51e6a011c79780451e12142c79c81290a0600a407b8ebf0de21bdc1d08f2909c226c44d087210b723c4c1638f048bcb011c7978503028e0f8c37885408a07011478480471e5e34bc4e181470a060f8c0928029284e)) (q (ReplayFast.packedGroup 6 0x56ce012802902c54dee37f937aab6312ac1d055af87d60e72ad6c3ff0891566e1c8959aab571c045c851cf8cce473a7e7c71913253c3e8308f0f03363f3a12ac0990cc20952ad4cf7d1d1205e483a55a78a2e32f2ad2c66110d1568e0c2818720e956860a593ec87331bdc1cc559f8bfe33ba21fc42b087e194aaced4ef013d566e32b85ff288621cc35055998efe2132acbc0e301454b1e31f86490885406e1f483a09e93406c7a4817d258d565633c86a0873319ac8c583990b9907760ee802c86fb0df41ce5593a9de4c1aac8c5cd0b9e0f7c1bd866b07394b1e7a481711ff14b0696392c102fa06047184f499e9205ac7aa558f8dfe145c393501ba0c23dbc0b2901a8773013c1dc802cab1b0394982558b8be633ca414c82910e133762fd8cdca937526c314918aab13196c12a5587889a112401e9216ab0b01cc10d811105a50e660ee83989adb21742ed4d0d9a1a35b4ac1c08301414f7e158958301f2463c9ef82d0ab070ac4a2281df00e6088408882d0aae71eec3e754498d9e5122ab3d43d2ace55caac0c23d23c555fe96280c101160c9aabed471024e0504168557b8806199c92e5579852a1af2abbc5b11352484aabad163062955ce2ff93dd136148160f792052ad10c4e39f8312a87b19d432b89b10bfe50f2545c665151555c63878760aadf17d495a530d8d0602bc9869170aadb1d2c3a4863f0d9e1d82a2fd45f0d4155ae9e989b0a52712d494955698be64ad2ab3c29505d60db2640c5ff190118f6342863ca85f1874a1751db8b5a476a001c3cd00053aee1e98eba96ff0f245bf531f8e124c7a9bec70d26f945962ad9164a33719648cd555d8e0e5572ab2c06d27d9140e1e68502a8631c2ca18546f8a8e51ba361c6330d854ede38693b69133085c44c555b855e556aaacc68f2ab1522633a948888670f9c2195547886e551aa73c0cf29cd48e62069238817b037405e529f82924a7aa08c3cd282150860999420aac711b4934541987de5062233c3e508cd53b61f594ecaa370874a8d54f18b4e53c2a21c6572885223e33e888ea8b3198ca2c53e7818a4f9aab0c21f03bd4f6606593d8a7af035c9eb48158e06205243bc70310ed21b639f886caabf05249f642c780820b1a285c3df0a154c9e1f494b8a3d30f7c993445f87c2117a0e4c1c923d1476601d91d8aabb0cf43f391faaab708bc19e830caab31c54a4e54f7856a53da8f6d22d23da4d82aaad55518ee2a1c3308c7d17fe555e37991b4a47f0d3c91f55558cbe2a1aaa9c0af0d0a0d2c8b888a50f76204c137863b08b94ba61f88544a4ef100c36c8552a293089493b478d844e18aa281c13306f213c41cb85030a5500160a58004859316048a4420987ae035c3b3400d81ca028a002c2c901f5000e02384f1001a0014001878d023d076e97481de838b08242dc81c503b5554637785ccaa9f037c23692d0aa971a6423c4779827e1de2aa2c0e32609550e06e9308aa83039421b93eaaa73007c1d0552f829a54bc0884433807a03942198079003e0e7a8d3c227234d5476048808f0ca5119e2ef8467077d53de159802ca81b00ac0ef53f183924fc2999c46d2647037c25d53018d160ffc93ec6670ca548be0af802ca30b0abc174927d061945261e884dd08263aeea8e83929a8b1c5c73449c384ea171e06e916c89af0fd420d44458dda15921e1c6d30db21cd21c0c3e1077d0a46038940c85130a443258288851f19a44e141038702040c63e41abaa72154a081c5550702550c2c8855d184253dc2228cd50dd2040c66c86fb035615d4aa08ca519a2145c33a8f930ea2061c27188a31d4e44f44288433078506ae66a8cd90df61574610855518ae15f434084cd0aa6135ca4a92d10356062426f828f1d762c2c9b285c6851f0d6c88c41aba92a4b440ab8c570d02335437d81b1051e0cdc8b888a70f4206ac0578b0b069a171eaa58aa4851f1a042e38b0b0d1a0a941478aa5047a552a2e3c34b015e3ae226bccd918ae1a0466a86fb0e7a1ba4918934519a248bc3a888a310a20f0c26f84dd09ae351c6a28f911f16220415691491f2e18a431585c7271d452634e87211ee20da47bc43c3a2a63e4c39181890d3a44641b390e28207335491893450aee15e46528517020648bc1e19149077a5514012950ca2931a3c2d893230cd611243298f2b81c24bfa1e1ccd118ae329466a8ccb078618a41d785fb2291040e2bc8c570aee040c65294950cce1a248c286d90dae1d7438a85530ca6332c1e18f2aa30b315c6528e6923625404585933316e111161c0954329ee4dfc2aa83812a863364a7b855d184211149808ca50afa550466886750b221c14aa747a38f464612aa7caa523322f54aa6c2b1065e45e23d1c7a3115246a2aa5d19917a9551e21c808324aa53ba980c14f028648c4266857510de154c98083bf2a9248bcaa355498c221ce2980c06d246200941bd95372382538a222c9eb24624d140e194e9088a036c07495450052134ca0284790afa1c4c9804445a4624d140e194e901d21112999c11d015e3b42222c44526661122aa3d54700e20384aa25547838601d49829545888a1124335850aaa8715742018c20a9ef05440e180710a8a038407493a30aaa15746108449088a190433583a129ee48e21c0c55907014c3698681aa9247050c491543f8cae50faa9ec5b30b5e) (q (ReplayFast.packedGroup 6 0x1366104822f067a0abc37d96850dd20cb4361955d098a131c33a8ca10e321362afacaa12b8a2a7226cc33d045e0cb4aae84d90cea144c6608c1d072257d2ae2d5cf136142ee117955c913345ac8b84877804e058a104c20924de2f3cb428bd10aee2f0428b84c70ce617ec52583af0af22e9a104cb2717ae0d245eb873d164e1c044a5894911121ba4b428bd1136219d445288a310ba218c428889909de57145e785ad0bf61c942ec88770e460bbc17682d92b9e220419a8bcd09920a3c2b18b990cb21a8434f848104121fd4a82489990a22c9c38088890e3a14ec5e085172b1e377c94782eb05b20ab42f885ff21762f3437a83350cd21734b2e810b113157162d889b1114620b4593870111124edc5e084cd0e3215d48f79687174e2b8cae780af179a555c5cc83f509021d628f7c6930b62229443188130cea133438c8575174e5a1cae78bcd2b8a2e64240865907ea1a7c8f78456ab8b19a437984030ac6194c2a9823f2b895a1e15686f50dc55a16b33888991122f5419d8b7084af075412b4de1894249026b6cd6d105d2226444857728c92226a328b7117aa33646f08ccb0cf60574444822f154937866f382af0e02378466889b10cea2284ae7916319865a148978567080619ac0ae967910da1a4c5855685820605748408183061d59ee436928da51a4ad26f0cb710d0e16c4b3d96831842159c6f0857518ae1a048b888a52cee2a92b3cc65302ba59e2b41c6870b62473c115815d11121a042ba8c56acf713342aa84db0aea100c8e78c572cf6154ab40c4552cff0a2410e92f2a78f08b49e3564d8cc659326efc6e91bbd59f69f885eaacf71a040ab967984562222b22c1ef0c7918ce3199170a8cb1c74652853b2c89510e2ff9465288551fe19991e30c8a51fab3bc73f045e56961fa95a49bbf131c28b8ddf110117de37485f6aceb45f418a5673843a07f2b38c1ef0bb14bd61578517098e1c04374833b26fa377c97a566f8df648f23bec65f0ef959b615292bcabf31ba426395f8acd70d0c8bd917d136159a62d886211c2157a626395e8aa1f020ca8755d790a2208c37484ed2bae1c8aaf3c77f103e222caf354938d161284a49850b088552b634094acaaf302641c8865f10a6201c3d880a7084609542f8847b2af1599e3329396a4770a9491d566582ba45ecb31cc8d0321598633d9198acbb145c26386e910462144b2e84eaacbf05947c953e186821a0c11993e0acbb575c947565baa3a058aa56c15d068652b48b8527f8dd2131c28b877f24fd596614c86a0acaf0a64a1e47f98ff2125ab2ac65b0cb229b2ae7c5ff0b561bec39e86e9114a228c42988512b9e2202b29c6650e9559468ce884cac9f1a048b8564d8c1a1ada432c68507ea2192b25c2a5051159262fa928e8a471ba42918727027604c40d456478cc6462ab22c5172259590e34087508bb719ec2ed56418dfe145c263882d10a213cc8f7928eac7f306c2ff8c1c817b086405e563d81b602eab1dcc2118ae1204668563991462122b1bd119223e1c8487556358cba4e52b19c8270f6558c60509583010e154ab17c00d2b2e1aeab16c6650e890776a0981dca2030af43714dcf80e20e7226dc55d184113668808dcf0dc60ab436184d909b643fc7bd950b29a61442b15c03b00720b529f1c68107ea4f8ab14c69727d14e5617583910dd21fcc4119395014e075439082cd021613b2b13c6cb06190eee1dd87190d22527295bc66515422a744d892b72b815896a2983a507ce1ad2b11cf9522b6138489f56218d024662361c73d0d85577639f91632bb9587e58385ff160908ee92a823b0aa5587684b961b9fe6065482156178d06585ab0cc5ff2886137439154618fc25182361c6c30d9a2204930946191465182361c6390d85585e3408af6a46b1a3491a5615a232442c2708f7e80fb01f4062809aac271a5c91a521382c2057c9095611aa3a5712b07d0971e6a066c7f9560da1363e540bc8eaaac1733445e896098cda51fab03c4ad07410c6e18d8652abbb577443f423b89a6135411d8652ab5b199c25095aca6c7145c9b156059e3a3f8c0cd907eac0712841ff8446ac030f9c1d255ff830a391a1dcc3b9293957f6af98592ab734ba41f895b8abf71a3c2f355f98dfe57de9ed928eabeb43fc88083e9074946868d084d6abe7218c42355f18aae147c37495c10bfe460c42986c511261c8aaf7d1df0a75504e01e803b0ba107760ee9412a3071ba41c891832b814a06374882310a21ca439385f10d8a4a048c5537b898e4deaaf6c4af0cce157caf5c403089157a628b95e7a51e5796aeb84e4abc7172422355e1a9de0282ad8c4492b62112aaefc3db2a61577631c86c90619576e3358446872b16e41ca55d98722135aaebc5f1070e462aaeac7110bcd574e36a86db0e6d5746057826eab9f1c8c26c9442ab9b013402785eeab971bdc40c45d98ce617ec37e85d88e4b17ec37e8724ab9301b4a60423b847e08ec01655c78902135aae2d3f302c5570e32f85ba90d71394413886aa51f1ba4947558f8dd2563a9bcc4c726f14bbe34c92eeab830e44a2155bf82ce21e2adec02102214a3e37f928eab7701d4adcc0730c5556de32b85ff0d3d56d633b85ff0cae0e44240944310e721cc34f47a78a2e32da007c7a7001d56be34787150bd109ae43887b504d5504ea0995af0b99) (ReplayFast.packedGroup 6 0x306a0ebc5b11181000613682e300020b64157873d0e02082419b86e90caa19a433695f5065a5a2c11787e324c2214c40387b1115226c44ef89e1183a330426d855d195e09542d580a70c060e441c581d70d9a108c21084cb01ae0fd41fc8763102e126a16cd39704d907b6349945a83cf1c041cc400185c609b4104833717a226c4452885303ce0cd400041e78dd219a43368bcd173217fc053400185c62f4410483371362229413686f525422e6432c874d0aaa228c428882d10c621744038675129625243a7873d0dd20d549db8bc123de2f3c2fd87250bb24f540f381ed14be1a7c17782d9241a122c248936d0eea000426584c90ec90b8eb33826d84120cdc13689e7069a33445858b6b1362229442e84cd2ce2332c2d8871905c6572c66142e384120cdc8c1426d8412279c1a688970d361c0419b89e913ca30845858b6b0d060bb445288a310a61eec409885d0f9a15d462b80af07ea117422c83a708fa120c9b48cc30d924e3c66581ef256a4f1c171826d0bfa0bbc44d538f8d0e1c6430685e68d9308241a68b0b0d06308439e86c9154a08b4ad253698dd255bc0538ccb0be21a1ca2d49e797aa1c045b5857518ae1a048cc8aa4912f279c1049369069a2c2c5b58cc30b5e4e3c66581ef112e1a2c62b93c71549225e8e7822b0aea225c62b538f8b5e1a1c2ba87190c1a473c62b89930456078444b49e784124da41a6832f0b56104434d870104120cdc37489e913ca27ac4f38b0b16d61a0c17688a510a61eec409885d2ade332c2d886870e3215d4abd91cf18ae2a94a0e822b048602bc44b93610cbe45cca4e83b903c207a414b83fb07fa0e9c07789930ec6116c2f888172b860e3c24e536984124da41ac92bd06561c045ea8c57271b0abca565369a6d21d3c1aa8208a6d34da4346866708062f545b58cc32d0616bc665867b2cf14da63a7820926d20d5293fc233055e1c0437484c711021f84436830d02ee05bc93f53698d1a082419b86e926d22dac20186670e0215d43aa88a122c62f5462b815d2d060abc3408ccb062a59e42fa86310dbe4c529b4c68d0e02082419b86d1239e08ac3aa88a122c62f540ae9363855e0c52919c5b7183a58fc32b9314909755bc42585f6a30750f414c8aa4a2571ba4b0c5105820204a2319c8a30c6621fa85ec6872c99331e374839128852dae104833716d6331a6efc28d03c20b8a663d3b71949314e9db8b6b905a58e2569c6f715a50c26343964084130c24104947f16e10c26104832f061121661a285ad2c890c2610491e30c960ac4191936506124d0c9f4885916152c1e11291dc90b308241849343068a2162550c06d0555291e158944686130824a3f830889b70264550439985da26c4583430984120cbc8f1864526ca0c241cc84db19b122260a781c290b31c7429d922b26c63292184ccd904120cbc9b2870109b60c2442c44db84124d94585834728c90c26104832f26ca1c0418386e906122c2c1a3960b2ace330a1ccccd904120cbc37b82b10646057ca4f85af118207fc9b487010732136c2b38b0b068e42f40f78cca87331bdca098b0b05da229442e89eb19964e341cc48598aea585c1049369293e0ac48f183230c96057c9ef86cf0ea2229442989e70772330c61085f719950c26104866705620c8c2a58209293e0ac419193df0d9e478c32593650e0248cc2ba850b2c2e52743a888a510ba2c2c661956f19950bb61a393be841322249978a4711120bb45b9857716ba145c263871d0a765a145b6926f16d617ec37e85ad04121cfc374862122560c2443f8859111e15e45a3430986120cd488b4ad38a2e1ba4af34a4791124cbc5234a7ba316542c5694a4791120cd44448c530ac6155438e8a7b0a760824157870105da5a1439f8a47198a327c93785170c4232fc2d694c324fe445c0bd818502de4254752950f2081291e4448c530ac6155453d8a4704120bb42ff8ca724de0cec38e96850c4214ec10491052256145c1968a92994f329c6118c59898e145c8c14c5391120cd453d8a4704120abc38082ed0e7e2224374956d198a329c2d585ff098e57da53dca4705da22242bb8cc5066a29ec2aa85631846570442a8809154e48342ba8c58953f08bc611832d2b8259441864a7b948e0bb4444956d0aea331462c95b5184629b637a92a0948f0bb4b4282090e3a334c93785770c42331c29d8ca12986145c19d912a918b5664ae042edad0a08241768b6d2cd6294a460c4cd271d13662ff86570df61ba4ae782ad0dea4c52176c2ed09b115360ae886c85db2224379833525421534b428209067a5a244518851114a218c42e82af0df61cfc3748c53153e2a8446288c114da16b433d872526da17ecb2a95f905de0bb426485d70d421c8c34f852101ae1204a9495048a9b222419a828f0de64a8433485af04120cf4b428c53154226c4450916302ba29b455082af062a21b41158a4725de1a4c25c8a7b0ca612042a6902e98a70824b42822f18a65a3c38e853b04120cf415786fb2d0a1cfc650968b1bbe1f82629c22f067a314cb47c6752d1b0cb4aae4c53845e3074330832d27c615d462944d984120cf4157968509b25a2445091632bea5a2e196955aad1326c49118cc689b3082419e82af2d0a1364afa5687846659d60ae831489b3222437a833525421362b2ec33d055e154c0ab96750ea9))))) (q (q (q (ReplayFast.packedGroup 6 0x228c0ec800f067a1c04157831523f6297cb45851f155e2c040b786630dee575a171c8a122c6003c19e82af179a17ec171840302ba0c54115822f16c62aba171c00f1142458c5e685fb0be2229c3b781d9067a0abc1718631045e29d455b855b091a0c3c541939f12962a6a171c00f1142458c5e681d9067a0abc8fd8a5f0a3e5a2c453876f1142458c452880714ea2c041714bcdad162af25b6c6750d3d2dae115822f239e16bc5574b638b5e19aca968ab6960329d42ab8a8e8c6b0a9434685f1114e1dbc45187cd114a204c0ec800f067a1c04157822b0c6a08bc5578a750b5e198c97786b9150611ec9668589014a1c846ef4af38cb229d2361c6812b490c3e2ad88a5100e465c23f88a70ede22848b186c30b1e05fc1874a9f890e30ca529c55714a52a2e35c84430be251a2538c47b0b11294e4288a52880f1a2c20342ed9362228c42894350b02234a0ecc2ed001e08e418381d9067a26c4450916314bf5a2c54742ed85da003c11c830703b231f4545800f192a198c538800f0e020abc604832d095e4f8452f4a8b8b5e003c64a8663151e104411c822f065a0264aae8e8d0ce2578253dcc8f2ade2bfa176c00f04720c1c0ec82ed14e3003c5474a5fa4762bfa176c22f001e08e438082af0e7e0c1c0ec8c7d192a321c2d586e70cbe297c60484af0cce100c2af923b2cba2bfc262931905d9297e007833d045e0cb49f1856b1885294e28f93950e4d291e0db848d0ab6163a4f3c9e70316060c72d49e7a0fe05fc74948d38dce51b2171c659091a107c2c9863b05c5107e246859302fe107a425c487091a2fda2a6c5f105a21b6c53d400f847229b48d689e7067a003c425854d272d003e11c8a6d235a279c19e82af0412147cb3386f50e921554425800f136257144538a6f0ede233e2468588801f0cf438082af0e7e234c4678a71001e2aaa425c32d1095003e0ae800f24d915365458a8714d2153454449e98d0250ea4f3c2390ac2279637a874893c30abc18a886d045e29324efd17d23f51b0e23f86c29297146c2c446c38ab61b0c8cb44cb895e132a4a4c68d051923062408c4284730cd411c832b151e212eaad9261115249b240bd33502191b0e0b3858e8a9b1234a1a423986560cd42a686c30aea0cd42a682388d871c0419e82af102e26c48b8868118d1153619a884b00021c04374851f06560cf4157946110a21c8c2f886c3098e131446088c50ace10242ba854d2cb923163458de091831c04157926d102f22848b1955b102d225e243858890d7199422a484b866a21aa11cc6e906560cf438082391362212c450486b8e020cac374856910960cf42b588a110561c048b88681276e312a425c33d055e458caee955b098e2a6a40bd4ad15051d9634187648e4b15d4634454d845e2a6a26dcb630fc9076610486cd03b10b8e0b4831483b307643a7873d06aa136c2a682391536212c171454d867a0abc39e87010dd226c46f288a3114222048b184c70a9a2c0a26dc74f03b20d5419e872483b30764152833d047226c426c81c689930fe465841d9855e076411c84c909b60b8c54d44db8e7a1c0437493c91536131c28b93b7023a16746ac44c983b208e439e86e909b60be440b835f0992212e2ce92f4902f15ac38082e32c42312a319c6bd2a2216a226dc1d904721a341ba81c10ad616642cf91e10d7a190c32286630b220b348ec8223051a077c01180ba8997199c91d44c9837e27444e992932d1648ec35e87e30cc6199c2f888531956029c60b4239867a0abc39e87010dd232dc26393b7105620b431941d989b6071e1fc8a9a801f16ac37488a511462284429888122c6029c9d884cb09920c5430281c703b208e4007477382e639923b2c68115f51c9619691068d9b15a410446c9845e5a322ecc35506d9136e19e89b109b322848b1968a893712bc35e44918d0e17aa171c33d055e1d3c380811d276e124441982eb05c512461ba848b86de120e152835488fb16ac1c8886a87f30d24629438b8cd61bdc1cc420984120cd41c5420987160004104833707f22dcc9a18351164e2b3c8d68a6d04662da459c815d08fa2db4ae0884d233a0c441968a5288fb599c1c543f9871600048d68b6907f2599c5b643f98716082419b84d913610e6637495e8871700045b842d98dd216ac46241dd8cc61bdc0ee426d84660cb404c8299061a1dccac441e787fe524a000c26d265e000410482d903cd0bbe08e8ff283cf08240f38351066e1c742bb853b16162f5439f8ca50a2e381c93f426d80020824177826d0cca19b41cc834f069a33146698c23161a157442586f505620e2a1ccc2ef04da19b433283990aee0e641048351066e1bd419a87490aaa0fe45e68b05153a306c64f873f02ba0cb404c8d0d24fd0fe610483370b560fe423e873f24fe3034650815d2b825944436447d97a22e6462c8bc087f316ac38086e915c6587c5798b010e7e0abc05384c72b310e660008209066e2f5c6628cd3154e0abc54f438b994e075c66642efa72e09b2171c7d305c909b6000820904da0b661a78cd884db08240f383510aee082419b8cc317aa2c2c65285ab0e7e49fa0f3ccd9000309b4000833104120d3416c86450dea0ac41938a4703aa1bd433686690cca19543808209066e1ba40f388a510a61ec417192b7276202646608b05045a0a6412942e3a466) (ReplayFast.packedGroup 6 0x343604481628b97198c30994fb25a6172c35a92650e6533862298ff099a70fbca814ccd88fe3c0a662c705247932e637d8750979b1ba4411885109ca234c3918387179a2f62659c6650cce2e8a656d1d5191b08640e7827103ed1176409845c98bf049c0908713284d31361e69242986b1bb43a24c2ba112425c2708f6281e704e4079881697f7395c0c38f5697ef026433091a496d70ffc25084429603146c2c492190e452a2e22495451515164e333859295a716bcb34439587aa0e52538c1792b45294e382964e94131bac9d845db8e06176a502c6672c05029e37580a6846319e411849e18dce4c524a5c5f10bea179c67948cf80de18aa446c6670d6d21b62fa8ce08f3b15b43ce47af8cba0e323cec68923620d44152845524761c54b3f877f87de4cca380c3ed097518e638a95fa8c6f12bc224844d280a1004a8b947a8b9b06dc0ae886d236646ba2c9c4af0d75095e2ae8c168003095c0078001015215642a6c56d041102a62aa855d0d9a30ea000c2570152156400040a98ada02a4007944b197a145c26380a90dd21c04157873f023a4edc415887f1c0e4d3c6b04523a7e2564212bc2570002147c38e80a90a76456c2a5815d2085107e10f837484af15b412b42d98b2e1ad212bc2d9098e164c12b42d98a9a0b6412b86e9001e1c04157873f0b26148c61d841f08fa18e42d68ce719e61bdc331860d0b9a462c56281d5070e0cb4657963309c9164e054800f2cce32f22a6c0a9001e145c65e8523acce095a20fc257001e1ba4380873f0a2e0abc16c8c3b08fa339c3318ad285b3107c2c982d904ae02a400787010e3a0abc29180010a76381c33386e90e7e22043bf95f9108a207c2f884e5070e100c53884470a9a33cc2fa8ad319cd15362d886872b261ae2291c00f04ae1cfc2658b210672157c706927e883f095c333939685b3145c2c942578152003c38e82d9000214ec28f8257098e148c20f856722b5107e12b84c70152003c16c80010a3e1c0465c85231832331c65686f70cb212345b58cb30cd20cd420f88512502575c6fb82eb0216153220fccb9183212345fb438b82da3a9a12bc25705b2000428f871d015214ec7034257883e0b64000851f0dd2003c38082af0e7e22043bf95f90f5e207c2f884e5070e18dc67c894b19ce095c33586f7071518de16c80010a3e1ba4380873f055e2204422841f2bf2003ca2589e10c6e1bcc334838a8c6f30ac4678ce0883f0b64000871d015214ec0078701055e32e465e873f0dd2147c4a58cad0dee19a452f8335186a20144228563183219641c58637083e375a1c5c51f0dd221fc58042d98152003c16c84c7197a003c0548cb90ac215ac9888c4d195a56d4a258c1885b30e2c054800f0e020abc39f82d90a2e1e7470685951c0d1e7639f82af0e02003c054838b05b2145c37488810efe57e43d7881f0be22784272838704ae173e2b086cc84af33e461d8ce70cb21bdc56285cf045e026419682568d9b1bd4a2642d9997a32e460c856105b24c44656438b8abe38342c985170dd2003c38082af0e7e21fc3bf888d103e512c67c894b0716339a2c9c0a9001e148ea258cbc89af0abc19d81950629106e4118851073102a62bb80a8823319a4a0940a98d9a02a40078ac5065a08bc2b480010a3e06dc08c925e871b0e4426b438989ba3e2a11bc15d18b232348b240a9acce02a208cd3bb0fc902b603684ba81531b3400780a919f215a4000851f036e15d463784870b26210c8b18c59065a2b12054c6cd14a615a40008bfb265e1c0424686590a3e331c00782af140a282419d815d036e15d42c98c5f108e211442188410cee0fd4403881310c621448b1879d259a106c34f8523062a06a405680a9071a0e24304823702324b0a5fdca53001e15a4000851f289606dc2ba8bfb090e164c421916318b20cb453b4ca78cda30d619a93f894a7294c366c5590d99294e2b48001001e147c19a86f525421c045298ce10cd2329c6624a53801e1bd49508c350dd21c0432e8a530fc2331662c832d157d33061fa91a0994f30d43f187e10f624a04aeb82eb02162afc166822f065a4f0a26bc47f09ad328632b85ff11a6517462b4b6b8ce617ec5b54c59855e0cec99d4c578cee121c34f4c338d1e17a4afd81e1074e09bc22d8c23a4ce1ef260ec7010bf659c498e8df697ef21142c44a5f8cd21bcc28f86e91046214452f4bcd8be24baa5b5d4731bed2d8e157920696031dfc446881f14bf57946fb49e18dd217fc23e8c34929716ac9ed88d28c6b08cc18644c58cee121cadb430f86f60e7a171c51b18e907663458478801f49b419e800f03b222848b1815d13c108e624686590d49076693681d9001e0cf438082af11462284428916305c608e4187822b045e297cae28df7179a17d43468ab70b62473a187c23908061cfc15788a305c616ac38086e711021314453876f1142458c42881d9001e0cf4b2e855514be147cae28df70b122f342f8847b0d1a0a94a42423991460b8c38086e71142458c0ec800f04720c3c318822f14ea294c52f430f855e22848b1833d2ce90b8e4509163114621440ec800f0e020b8c6fb8a5e85c722848b1800f0be20b8c34682a5061e199c35c84a116d60764007833d055e0c548fd8a5f2d162a0c0bb816913d10c3e17181d9001e0c3c1178b010c690c3e17188a122c6)) (q (ReplayFast.packedGroup 6 0xfd463581590ad633520acc55709d5045637886f5193203d437b8667022a079c2b585750aaa33543a98cba822b1bc437a8c6b0d8e2fc41188b1d08a203d43698633197647b437886f50ad233547c581b70dea1bc41188b1d015e1b1c5f8868308a21cf464c8a35146203d45f485ab0daa1b3c9cd930d114a229c8b5815702b605643dd87a104de06b456081e1040a197c14b886907f60cbc5c68327283a4f1c0f481150c9633bc3b1949d1f9e1d9c1d385f10a3a0e3c24283dc8c6731ac201874f09de1c1452988a50f764d8414a8633261a055c2a9855f0af918ce0d881b719aa12bc2af832f0c660dd2363c6f50de208c458e873d19322fa42d586e50d8e32ec38284c72736228c5f288808ea706dc99446c78dea1bc42288231163a05742b4857519aa31ac0db930d235e1b1caba879e89d7131c27542318de21bd41188c6b26ca2fc41a18ac122f64984454922c84631bc437a8ac126ca2fc48bd86f10dea03d411884a117d22b0432f83ff0cce4d945f886e50d9e1f8c3f288530f321d4c2f885bb070e281422180950aaa157c66a81b702ba0cb40c74753a4c222a43f087cd06861d4c9118cee84631bc437a936517e22b041188cef0fff1c0cb3044eb8a2a1392118c6f10dea2fa464c8451186e08c42758c6b26ca2fc439e80f50b561b9436787ff10a6029c2f8939f0ea62e3465d8be30f951ffe37886f517d232642288c3709d631ac9b28bf10b561b9439e8b8d0aea1c1c1578cbb098e1ffa3a9d39f13262e3465d81e126b513ae32e873d0b5613aa300c73d0d020fd43a944f588fe3302118c6f50de24d941188bf089d71a041fa8869114a44aa228c6f50de211445f88ac1045a4d9458e44518dea1bc41178ac0875735b427c40f58de203d437a8c98848f0cf45b740f58de203d437a8cd522fa37845c6939d0692229c3b78559048d097628a8cba848f06dc994858f1976121c2ba8c6a84630cf45c640f59bc245f48c18be90de21bd436982470aaa1144677856919761c1490884c7114620b42ae8c37231246840ab86f10dea4844451882d098e1c1407a84dd233a13d207ac3ab074e484445387a1114620b441188a510c6204c3dd88530dca2fa42d587050e7a131c44086f10dea28d451886750cae1b3c2dd85f10c02179c2f691970d26078427584f5163a03d4096834b015e08c412e826e88a317cc92c88a510ba223c2b48cba848f37848be918317d21bc437a856919764844452885d048e383467742479bc245f48c186f10dea2fa48ca8c370ad232ec90888a70f42228c41688a510c6214c26387050da6157c8c481570cea195c39e85ab0dca1b3c8d283a7233a13d48cb85f10d3e16f4350845110d2091c56051a59bc24844451882d0e0a1bc437a91a189f2467608e8b8ca32f1c142f385ed0d26078458e9553069602bc27881aea32b19d432b83912b8e20048b58f8b0ea1460e2b586f10dea31aa8bec6f10dea33d2895d38117193e2e3838b8c8eaf19d43ab4e57898e14547814e0d8be6223a6f0cde117d216ac37886f50dca32642b68cd51cae38349b2962917e232ec2638515171a3c0e39f82af023a1c349a94e0d8de21bd42bc8c6b0ada335464c86d5163a02bc7068bf1065e0c8cabf8b8d068a15642a58f1c9c1b1bc437a8e0c9caf1bc437a834f06a22fc458e8e0d971a38342bc8c6a9c1b15b42e68cd49c0f04748c64de581d612f26f0c6f10dea33ea6efc68d239d375e2cc916699c700c401a84ec995716342c4813b01aa1dea645c32f0645320e1a7832f2681320634b8760983b157c8c44a6f8cce29ba5f4c6f70de21bd46718c87190208246418ce70d9e322c7348cdf17d249bc5878c1d19b52fa634b876106a62fa2645c34f17d1307660e8b7a99071bdc37886f519c6321c640820919062c3c3418c85836e1564a1d4c838dee1bc437a8ce3190e2dec000936517bd320637b86f10dea338c6438be90dee1bc437a8ce30ada339c37d8c870daa2dec1979251161e4e6c451882d276e15a46554be996f600045ef4a5f914a228c429885114bd2f961578b8c97c7131c38282af10fd2f6637d93dd2cdd2f3e5be800117c12f366418c930bea322a5e2cc8119092ede64a8c990bfe321a5d4c5fb0be6338a5cec07500e6189439c45cb8dde172a595c47f07ea4c922e5c6890e1e172a573c6ed25f927a65f3966713d1297e37d912a93d32f8c52f8b9d15ce27a45e78be7176e158491c931117b20e8c9874a5f95ce297c5f489e9179e2f9c5db844517ca1becb3788a30ad22f14263851717992b9e4f48bcf14be2fa45f38bb70aaa15745ce844517ca1becb3788a51146214c428912b26222f624f4cbe713d21bb48da8b2a93d3297c5f48bb717ca27a45f1867515ce06dca1d4ae78ab22eda4f4cbb70ab22cac52f8be9176e06dca1d89e90d062ea4b368ae6965706dc5954d59acde333624684be96572e7452f8be916562edc6668515178a155c453876f1ab133365db855714be2fa42c68dd71081297e2bb8bc5176e15b45e7851517ce377c29d8a5f173a158c2ac915a94bf15dc5e28bb70ada2f3c6ef857917522f9437f84c717ce155c66683f508fe21149928a5e9bbf15b45e78577178a2f9c5db94750e1e2e742bc8ba9199a211c409935523622b9a52fca5f17b1375e8b58b2ba73a2caa6b0c3e3078135662ba91951751) (q (ReplayFast.packedGroup 6 0x156407a80ef0dea327405482ed17d217fc67c85f519e61a1c2f886cf04b231bc9cf88c5197a056461d425981ea03bc37a8c9d01520bb410486f70d9e2fa4301850b074e17fc67c85f10bea33cc4c9868708420edc12c86b50cce4c8461d4259889e03d407786f5193a0bb45f486f70de21b441348c9d0d6e199c12c8ac523b230ec1fb854507223a5c86b824b215909a623d844f03c20a5407584bb239e08ac1388b210d0a02bc22d8c2304d110861d386cf0d0e03bc37a8c9d01ea2fa43728cbd0dfe131c2798421105a206c2f388451116199c58044218a2e056637f921c81531b3c37a80f517d217fc0778cf90be217d46798c9d0c661af414a8687158a51ec37b86030a161b941528b21015217fc67c85f519e61a1c2f8947b187619740ac885510121cec9244159845a17fc67c85f519e61a1c2f8947b18760e4432e8a090c7a209440387b10d8e1cec0ac84208e770fd42b58c6e8d8f0cac12a463d872218f43638c6f273e4de465e46c7845a19742d583f510ca2004924463397d203bc37a80f50bfe33e42578c3b0cba1294637847b0dee1b3c301850b193a16ac319855d2bb2200431e86c7164208b443246c781de1bd464e80f5172200049b28bf48c7b0e446f6463381de1bd456246038bea17fc67c8cf30d0e252a2fbc001166d179e2f380f50dea30245d180011681179e37a86cf01de30ec347946b1875164e0578ed48a4b0d2456444f58df655ac46944c98bea518a228cbb5001e2d521fec5ff17b10c265c1830916cd0fee0078b5287bb2ebc0078b4e85db147c10442d997da003c5c441e3801e2d020e3c8c1181103be17680f501de078c1048be90dea071c16c83dd26ca0fea1eec6f517d203d40f180ef04120bb40e382d90df659bc3aa834b26ca2c6216ccbed0a3a145c16c41c7838e114216cc5691795071e07a80ef03c6082437a82d907fa071a16cc0f501de078c10493650dea0b6456b83f90a490b660f18be90daa1bd407a80ef04124d9419784c909ea0e4434383dd0df61bdc36786830ea2229445182d910a658d432280a7064217c42f3850b227e43c42cb835d0d79132607a86fb17d21bd439d8751114a21742648af5168255bc61844c981ea1bec37a873b0ea2228c42888a510a60f7407781e304122fa42fb96352b1e15a465842d9914a214c45180f517d21bdc37a86cf0d0e0c24b1284c90722029c89f85f105b10ff607a80ef03c60ff410445278a2e131ca9943fd8abe0ff21fdc0f501de078c1048be90dea149c45280f501de078c1048be90dea1a0c43183fb0cae17fc3508299038d149e4518851163217fc94785258ad22c0a228c2ed0dea03d407781e304121bec5f486cf0ad615a45d78bcb0d02590c28b84c72a66228c1848be687bb078c2ae8be901ea078c22882ed01de082437a83fb07ba2cc42b483f91795114652f966e87bb03d407781e304121bd41ee845109eb2d041fc84c98ad2305a228c55507fb03d407781e3041212bc3338be90cbe1bec37a86e50da61b442b585690806307491a84430eca0e1c3a888a510a62a2cae186870bea13245c143fb80fe0fe42b48cb687bb1bd407a81e301de08240e3ca5b0ad2071a176c34305da4ebc07a42ed9142458c8bd82ec877703e40b142ed8dea0bb407a43b9865a296a176c00f14b5078e37a80f503c62ef40f3c00f16b5078e37a80ef18fa03d437d86f526ca2bfc9cd88a510c61a0c5f486f70de22a3c32f81e3192a2edcb2c41e38dea4d9457f8a8f045a2fa42d580f50df60d2c9cd88a510ba2d6c53d87bb0d061cf4343856b188656949b08c09052a164a077c0ef0aaa13d41ee80f50df62fa437b86f5136e26ec0f18aff06960bb464a832f036e156c8b38c0902ae199c98681e71885078e9b283dc81df0f749b280f509ea1bec37a8aff069603bc0ab81e3036e4c320f1c6f501ea13d457f8c4303c6146c2ba8c7483c7114492340ef81ea0f7427a86f515fe491c452885d17d20d2c5ad8a7b065e1bec2d586d50d9e0c9ca0e8a8f0c96090c32f9173036e52741d38b5b15fe491c453876f136a26dc4dc86fb0b1a163c292851b0a4e31d41dd83b9188603bc244955307f60ff40f193b489eb03d42ac84f507ba1bd49b28ad7036e1a0ca1d451d8df659bc9e988d289eb156407a851f273a11468ba88a687bb03d437d8be90dea1b3c1ee939d0692003c45188a710a21dbc228851f18a637dc4698bed179617c42fa89e90d0e264c9cf85e703c22ebc1d3955315da0a942ac8589230211ec65986b888a303d41ee800f0dea2ef21eec3dd0dea2d6a1eec3dd114e1dbc22888a2890b1a1c3498b1888a303d45f488510df637dc30286030dca147c39388230dea1564671893319550f7607a86fb0eaa0d0c37a8b30871b51541c6438f8a2a4f3214bc22f109d08c619f831083d3092c86741ad8abe110a0adc5990aa50566127910a822b0e4432e855709e903d607a86f50de2045467d8c9917d216ac37286cf290615b42bb8b8d17e2335472b8cba822b1bc437a8231163a04541a38b8c822b2fa437886f5022a08c422880f502b232ec58e815b109a45ac923415b986e197458e86830e7a32642d580a70be215d463583f50c7a21a40f088a51f9e220c67741598de21bd45f48115186e197464c839104622c7434184510e7a16ac37287052736229445188691046) (ReplayFast.packedGroup 6 0x21260398aa0908b4ad44f440ef8dde183c07747a386964c32211c34906962b52186c2b1191509b621181b704da2fac57c884510920c341a7857918ce1e8c58b92c5015e3c741a28b868f4709b49b28bea861b33dc186826d17d61e8c9b28b169093108c2ac8c928f4733dc1368beb15f221140ab8b870d064e0c3d1930d196a15d46334845944628941368beb22ce0cc467a481ba2063a4c0c28f8489b70cb404c84db08b509b63a98cf7068609b4450916322f62aea3d6d2532ae609ba3b2c2af1c0d06a68d981a88ea715e42bb8cb5170e0abc19d8c670ea6078492987cf10ba1e54674881b24dd1d4e63387ad014a05743b28b170d2e15dc65a8b8726ee0abc19d881b24de0a4c674822b075e1d4c18a481b8eca0d4458b47ad8f5a08bc55d47ad8aee32d45c385bd823a0abc19d85bc8ea71f8441687528ecb15e463384230b9a2e1a3a9c42319264eac8f9445b865a4caa211c2170846158467a442399ea15b467b8569196a1c142b58c670d02108c5f5833313c9108e8cc8aba861b0d245c3430986764d6a172d3c906e509b64248b86842f085c5e9830904d9091e10b8bd3048e09b61368ccf2cce3352136caa304da335c33a821717a608bc196876484db0c341728b0908b6333c66a821717a62a8ca258c1f0ea609b2186c21717a60cb455142e58f5a085c5e9815d08461f843e687e30f620c343d0857716de328c157870d023a0b94175881b0351210e1f083c0903733540d8835123620dcc3678aa3052a46d412a8c1e8f5b085c5e9822f1545108e10b842317a5116e66a821717a6199440d8423042e2f4c3f187e10f5a2c24119845a9037335419593988f5b1f342bb8ca316de1c3410b8bd3055e0c343d0815d023a0b940d482eb03620d4493a445b8f76335434485771946199429d830d24ce1e8410b8bd304b61eb414a86bb08f615e40ae8c5524d21a140578f35035e13c422d47ad8af24d8462a479f8e0a45c23ccc11d23091e563848592884731645b74231846608c220ec4230c5e10723bec5b10b5e189a3b2d55d16dd1d8e19e9488861b1d8c3f2821717a62a8c117832d061a085c1848bd28ec7085c5e98753855e2dba37ec5ab0e7e08bc3be421b81524fc40fb821b059d085e10b93bd19a91bd611181de8a9b0adc120832889a339ec0b39066842f2a8c10b834d161208b41a78cd716de1c1c37a81d50a9a335460f96670cc20264667829904a61eb48b584d08deb085c18b85e982be02a4a22454da896335210bccd50662512ca4f86f516de153455189e3183e560c04c9365042e2c2466481ff0bd11bd65b786f519ae055c2a68ca3245604742a58fe30dfa333c33a87a30e77060c1978fd68dfb1bf4b298cd48dfb0cc466a46f5a6863352363cfdd03363c5a2f4c1ef1cd5164e33e92008a9b4d94584834516dd149e344923e8a47020c01644d1a6ca4e6c584430986762dba10bc0a9056258ac268400581520b3c00282d481eb085cac240ef8e2a1a3c31c85230bd102a618486cf0152153434780f50a4e15b4104875301dd153607780a90ada03d4293820917d21bd42bc8c650bea0fda184c54d0b2603bc07a852704121bc4277853b01de1b945f480f50a4e145c26484ef0dea1b3c3639097046a0c2439d46c7889e03d429380ef0a2e13bc05486cf23621b1c0578f35258a048cb0d454d81ea149c054854d0dca2fa407a852701de145c22786ff01521bd43678ca10dfa1a3c3a9d6410e772114394c55923ed1bf667584c918d104562d5811481df1bf437a80f50a4e03bc31e47239e263f540cd906e8dfb15dc054463d8c7a2d9a37bcb8900022fb2363c527015203d437a86cf23622b5c0008c8315d918f60008bca8c6715e42bb8b448c071a2492045e7836e425a2dec15d2319149e29385938ada02a2293c6f518fa03bc5de80a901ea2fa436785790aee310c63a86ff0a36328464a8e6916b60d442e68afe89931bfc1d7867d0991142e08e859281df320c054c0ef0dea02a464e44f38d0e5272274c3e5077d108620186670d76111c1c6c085260d09c632e80a70aae0e320c7c55f080606b422584b1260902a607a827105da08240c786f517d203bc67c8657015215640db83f7197a15d46378c57090e57f21fbc1b70ab24a3c99f93b284e31bd407780a901ea15a465e84c7251e222c40d937d1721063e37a80ef01ea1b945f480a9031e30ec1388209014e214c449928f0ad232f2138c0a710a6224c28f85571bee1b1494a418f81ea0fdc1c382710412063c2ac80ef0dea03d4104847b05da02a42c4884510a256ac6fb43b7839609120c7c0ef0dea03d41fb838704e20bb410483b70ca2199c0548be90dca110c2238555036e063c39193bb1129063e10481b70aaa0bb4362858d108e21144218853104621443ca84e90e52042c175818f059a07542de865f1589063e04a85550656063c0ae832f17e90fde07a83f705da082405480ef17d21bd43728ac52b8621544298827112637dc362855909c90fde05480ef01ea2fa437a86e50ad232f49478893158a214cae143b78da24c0407780f517d21bd463791cf0ce21a1c3468cf316420edc66c85690a4e32f21dbc0ef0dea03d437e80a917d237dc449885d2ade2e42138c667095e06b620181ac84d300045a84259865e0c9a0accb8b00022fba054c0f501de1bd464e80a90412)))) (q (q (ReplayFast.packedGroup 6 0x190422a923b1547087451a43218dae1b44667832094cf17d42f9826c90db2f940ca81971a410c8658d873284070124026829283ff080c6e681ff06420b6c2d885b515720c8419b820310da3844323864f0b5e16c458d828b054a299c310463585c2353a0ffc1ff15760cbc59983210c6a0cfc56c463583fe0a940ff820314ce18d20ffc321066e16c42da8aa303fe2c5456c4aa384060c8419b86d70c8e193c32086d105162c6c39986b70c690c861908aa3171e2c7c36b86d104061ccc39a83f1127216bc36f86410b621d1c1ba8151179e2e143124bcf8c8e190435d80e9285d2e3e55183210406191c36f86410da22c7c31a86b70d7628d45c2c223059d2c7e190833517212a8e1908aa31577080c36b86df0b5e16d43688b1f0e66089c55d4b1f8da216bc10186df0b6a18d41538abb83be0b3a31ac5b1170a16bc5be8abb171d0c8631a832115470d646f34a678dae16bc2d886d115461cca2ecc5b10b6a08640fd443388663612190c64f0c8e0c845e78321163e18d41908be7069a0d6c327864706424b5c10186df0da2509416994d30bb205745338c53032a059c6804be790da080c36b86470b5e19042da86d10dea1ccc35b8ad297cb352c0d08d24979f0a3458d886d1c212c7e4368b1e8bb32f3c6b882850bb12f3e01c85b50b66022407c802c963f191c327828b1636378a436c2030dae190436885f108aa1ccc436432186422c8419a8634963716c42da8b11843a07ea31ac63504061b7c3688b111aa2534c1684b118406371c36f85b10da20b7c6d491bf059d18d619086d10c8218d41968747158918d631a8cb315dd18d636886df0c824944533874718cd17666b38d4905be35aa219d4af1b010c862d885b504b607fc6db832103de0cbc2d886410da21d1c6794321886616c42da825b03fe0c846db443388660abc2d885d9065618d43f1885d256a33cc32093968bb3080c183825b0bb21b4410186df162e0b3a55cc1ff1b6d10ce2d885b504b607fc6db86d70da2080c2f8873304b616c455c800117c90c864f481ef15dd080e1018e110406191c3208b11044a10cc19081530406191c36f85af0c8216c436882fd2c5621b435a82a907da49cc5f38a0a96231adc17e886c8867080c7088ccf08660d5c1b1820319062c4458acdb71872379a588c5af0b622c5458d85f316210c8610186d70da21cc41908cdc957333c45c781ef163d10ce323864f06c60d5c14543218b6a16bc10186410c8e1adc15381df0dbe320c327835d06421b4435a86d70e62368c7088ab917ca37741278d1d179e0bec2198c5699bb21b47084cd58b5e16cc368856507452d4666a8d8c90db2d442d785b104da21b467643d999ba0f6c1ec8dfa99bb36c47024cd78b5e16cca594cd59b0217546ca4cb5996a3842667c5b10b6a528a664c5b10b660f042ba83be998333642ac8c9c979f2f3c6724cb989e254c2644cde90b72367a5f2c5af0b622f946444cb59b6e17546fc4cb38c9e1b7c2d785b50da24f7c1934c579c2237ac2dc8da297a72f4c6e04c3984be3712101c2fd0b6216bc3108229146a189c645966707e20f941e3869b18ae16d40fd86470c9e1b7c32086bb0dea0da41ae94b50642080a5a1cb43181630e40008ba48407080c655cac518cf0cb45fa42039b3a361c6ec8dd51b3636a46e9813d01aa0114101805925362074229849d1a5250946334ca3a9ea4702650c3f119212fbe5f78c9b82f2059c6984c93845228d2648c2270ef92ae62d785b115722ac2645c6470c820d8c35d4c838c8e190493d4c578b5e16c41148c5698cf343c6e884151ba9315e1f5862698ab52ec6a34c539a0a360c1258d7e983f3524691819b1ac92fbe9578d3297d70fc43be41f98b6216d415382a503f12fa66cc85b91b592ae656185f515712f9e51085f514752f9664885f519352f8e6c58d7e97b3562c6734bd39a6a13846dd4b8b9b4637141258d1c970f087490d4b6f8b5e16c45a9c07100de1892553c48d154d13a62d885b309d12d462d88b510bfe17cc6784b518b5e16c466e8ce4968b1a746e24b178b5e16d4ab04b098c9a16bc32085b307ce2c0622483a2957717d45694aa38e6a0fc48634aa181fe4a22545c3f10c4929eea798a5f87da13024ddc9bb042d28d61f7877c944714c49d449e38c8a192c35b49bb841231fa4dcc9b9201605d473249b982d60604728494b92963d8c0c08e34929705f44a5499387da4a4c2a2495b87da49e22edd259242a176a4a8d0531cca092c83242478412091a4a5c1871cc9251e84d915b0b0e45524a1cd1d1a8e05e46cb48c191823aaa49fd07903023a3249dc5850b06454a499c61d0c3e01e2460d09b02f2059c7ca93ed2089222e38985448edb017c031853c8b17162c49f888b00be018c3b648478d16013c02483ff2489162e4b0932f12c2113c031805d1116162c25d805f28ea15122c5c58b12c11ebe3408cb88b172544445894d003e012402580630a2623044ad86ed236a250c1d0893b0aae11fc3d783911e46201c7f3819b108e162a460c88b00be018c38e85449117166c2ca856b127e15a44a3805f00c61504445896091271c4430785ec9117250c027804d003e018403186ed236a4c443a2893b073a254431f86650722255c9c484810bd644cc1d789e890d31a3c38a95cc90cb1a2c20486b90b8e11e2427c6112ba9) (ReplayFast.packedGroup 6 0x33c1e28cf518223374421800b1b7a35340678dc109e202046c180c319ae033c0628d270186052c1c38d3517a605b404b8d6904fe113c968400b982233d466e88431a3a031404080c302960e1c2d785b118c610cc00585d906d2352c6928d911b2a36045a88d8d05c213c46c48ca904f62f8c98482c517dd002e2198d1d018a02040058b1506d23492005c4331822318c67a8cdd10860204028805500a6052c31a83691b2236045a88d8d06f213c41d987910ff6002c0f84635886602041b48d4a8867304467a80810866176436b8c630da21cdc66e8843162e52f42d785b116f22e045b28c8919e110ce2ec84330c6a358c16f8db68c6b17641b0863499bb1b5c36e8cdd0a2130466088d1c99eb0f140618cc919db02046cb43c59a3a0f142cd8c1181a238021e2cd1d01a21b5c36e83c50a2215bc1c08e00878b347404083c519da33d467e8c110b3e352a67ec59f1b2133d60a583870c9a190422585a51b2d30462bf80cf018a02040288055029616bc2d8859f1a4a360c6c68c63162a0de42788b510766304465487f5072220d42944ced878a3474068808102960e1c3268641088e363c6ab8def1bf613c42cc8dfb029637f420c84dd17f90f1668e80c501a216c42d98843078a11d46954cdd87c252fa66bc14903852c060a487aa810303340638081299a33f45808d012a9e06546814b01819a020458094cd18c6346c0638cfd162a342466b8d130baa33b40248aa119b933b60a585af0b6200ec4f885b91a0d337606680811602031c67e94cd1a060664688827b2ac502066b380c7010234ba66bc46907010206aa780809913052c1c38c890baa2fa2040c0810c9a1b74a688552870316c42d9838098c70fbc6874c4b86f20ec2580c0d31b892ae61e59242829737ac9938deb0b5e16cca8b814a87471b5c3688cf48297052c1d18cec893316bc2da8dc32ac236821ecc0dd15710e8e1d185af0b6a55846678dc28747333c6d0414b99da12641ec83a302964fb46bb819529a6356a1d1c3d91bd62c042d785b31a7e0e8c21e8d7f1a2d0f661ec8deb0b5e16cc62583a31bd62c0466b84990b0e10f46bf8d14989712641ec858719da37ac5808cd70b5e16cca6394cb029635d40b38d1487b337ac2d785b318c637ac5808cd70932342c5808deb19ae0f646768cdd1896350c69b8499027a0bac6a48d231a82347402c881d02ce347c69d95a11ae5347e66b8d1f02964fb46be4d1f889e34f4698849d08a61a7468f92f11a69348e6918dea9a932c046f585af0b6635fca658d1c9a8734dc24c813d05d637ac66b85af0b6652e41d18075087a53346a08059103a125c68a816702f235d26a0c031006600bc6a08cfe9a6f333c6a84d0b81863524a6680812a25312e6258dea99bb342c66e8d1a9a1737ac6918b0099db37ac58085af0b6633b468594cb1a35342e6f58b0119da1b5c36887370932335c2d785b3074610f468b8d151a161c842c3855f042d33b66768cdd893237ac0bc81671a8633746bd4ced893237ac676817902ce34dc66e8d6a99db33b424c86d70da21cdc6f58b011afe362c69f94b900ea4fb40b38d769b1737ac39082170b5e16cc2af83a29aeb34f49f68d7499db12646f58b0119ae33b4a638d7f82f21262676c4991bd62c0466b94b900ea4fb40b38daa960337ac6768b009a83341c1628d0a960337ac2d785b30c8235043268b009acf03540698d49064236fa6a0cdeb1ace52e40388499260a35fc6bc81651a8135fe0b5817d1a6135c6701817d1a7d359e6b393ed24a935be2d785b10bfe17ec4f94d6d9ada05ac0b48dda9adb35e40c18d6e9acf54f46f54d5d89e226826a8c047008a36ba67bccf71be5353e09d8dca9a930354a674d4798f217d463b4cf19c0a537c6fa46359b4e18d46e44c6388220e8a24cc4991b2e37ac6318deb1a8e166469794250c8219346784be597ca085a6a3cced1bd534a66ff84531be933962cf8ce49a1f16bc2d88d0e8ef30f343bc4d0f8d66431a678c44919e133de70184f11ab92c2634d8624893337ac32686dd1612343c67b84989a4716bc2d994ca8933359402080a50dae191c32685af0b661b44682802f17de05d40628173264e364c6c38d9119ae312c161908b1b1e11e46c683a32a2e361439b84530822365409f87210931343e5848d0e9a4352f41368b459c222d147004d0f9bd64954a5c807100ea1eaa67bccf1087a154a67ac7351923191c2d786410b62188464886ba99e316bc2d983a299df050c9d34523809603fc2914b099bd62c24676c3e7297133a66998d93030e341266ac0e9199305440e14b099bd6365c5848c4b87be3322584cc4b1612318e91894b896131664a5c80631612148c07f8d629897193432380a508f21b5c36e811329724c9c918851119aa37e470084531c1213c46254c5b81c2070a24cc5af0b62318c62d85f30bf2126266ec0f919b933960a4928a99bb52e4659c0750221319e36b86dd0096013c28848e985c223a2629c049271530e61f694d6886f10dc2b34be7829a0fb42a14be58b5e16c4a624b858c822e125e7d5bd23812e3e21b800c970f0084a0d4b858da21d12421c5b10b66210a58fc0db03852c6e29482ed0a59148e2da85b3006e148a58ac21904f2486a55dc5af0b6a1bd255cc27b26110c86040930683f3191c32081f906422e1c35b43218642)) (q (ReplayFast.packedGroup 6 0x15141ca817b09b1002619a803d221600dc746803b2152005c08c81e900ca0054034806b2cce512c31581f70556130c88f90b921a2444c20a800889b300e401e91c720c6417c7aa905b09c22f121e0c1e9002a01a40fb95ae872b25543a98925000226aa1c0c1dd0f5228e400b8119140e0194034806b2cce512c31584c3145a260c2ff8906802f0e0400b866515cd005e26c8381088a04640ee8065002e01a403583c1137a25a44d5870f0ae60e544c384bd134e0efc31284810be6288c8a283af13310f060ee81e90ada240c51684d9070211144c1806500d2237c155829907810e562b981e9002a005c035868f07290e061c084d982320774034806700ca01ac2b68a0a870307741c0856d14710f0601b803d07810e062b6966703ba046401c8037007a01a4035862b145a17fc48883811f123a640c2833522110f7e2ff85f5141d0e562b883bd29390e060ee8983072226f20eec4d907be0774341803900760cd418782cd05d61b2437d8395124a0e0445a86e70cae17fc14c945e872b0f7c0ee8347001e255445c965707291b2626c830f0f52077434188d512561b244ac44d9913213641ef81e900ca00ec03482ab214522661ef8a29109e077226cc3df1452077426c884f8532236a26cc1dd006e213c73c88db045a093c26c81dc909f01941ef81e900d20aaa3b1c039006e00ec7b2824f1c690f7eb3383df065600e401d80a9059a463c49882fd12be003c51943dfacce07741ef822d09b31a0c18789312aba257a1efd66711b507760f488ff2cce07740f488ff11ea19d445884d906660f7a26cc1e9116223d433a81dd015200e401d918f07bf239485d88ea83bb02a40f488ff007200ec195918f11ca23ac00787a911f1016e02d80130022005c0ee43c58d0e213a187c039007602a4197918e83d34d940f4830f0f52257a187c30f0ec624c21d1c8a510c62db2187c93d09b20c3c19e81e906560f14aad926111520e8c45f811913ea0f7c91189f087470cac187955b0fc6214c3f082af0e0e0e8c0f4873d0b561bac44084c70ec628a44e887130492199c4bf80a70be202a499647638f5207a21e2c4d9061e0e8c0f488db1192234443583df0be2233433d8899109a029c1e244d9926e0e8c0f484d911b6232437687470e9219b445e83910ac222f434d8065007a01ac46184c3091a44ea26cc30f0ec61364187493d83d200e401d92b8926f0c3c33a832b066a42ec46d48c991b604644644899861e0cf43838898923f00ec01e866b0ba1246e3328c34922f0cc491b47a5807200dc3d28ffd1eb200e401b95be8f5300e401d87a8922b078480848bf807a280494e8a2887fb059c0b28e3487bf184443543a3861e24549ce88a122c622fc4db830f22f607a44a083a320a90f1648888bc83d307a41e243a3866625020f4c11903d200dc01e83a312e219b4201856308950e8e18783a3066a245c373803900760b341fe966726ca0f7a48bd44b12d10ff617583fc922319b42b18037007a100c22543a3a89625e20f4c30f007200ec1e2891107460e4448b88d512564d9419a8959059a0cf41968037007600f485390ff1d0a0d740f449179222245c45a800126ca22e248bc911061e246c1c88119006e00f4034806b2cce0cd431589171249246e488839102320c3c01b803d00d201ac00093652cce0cd44aa862b122f19d42ff959b1d32093488443a3878a244408c89fb26ca0e8a488c30f135e2454007936512810f164db8a3326ca0f12483c037007a3ab48a0841522ad1fee8bf87ae8f530cd495c47a5807200dc95847919ffe3bdc7d8430f861e46dc187803900760bf41668335147d0f061c880991ce50c3e9b283c1061d1cde7178f5902ce3d2a31ac13b1ee90f069b283c1002600440b143c1a6ca0f044a0856d133a019c0358545122a0cec31a8887133118d60338013024224544d7851b023a0d447f043c1878218d42b682168c6b0f04033806b041215c42a08737000218d239bc0670026049401c8037120e251428b811d1e8639040b68fa68c6b00e401b89170a2e0e2e821838b1f250f06033801700d615fc2a283c10af218d427783bd0f220004488873725ce247a39bc51f0e6d1e46035801709de0ef428f893d06a249bc4a98737875e452a31ac635110e251231ac0010aee245a1e0c92b00ce0194009801700d201ac1a891b124de1c5c8dd8a15078204944e685150af2263c1d790c11fd60b848904433875e47ca1efc955000224921e2c9310002257a1d1c38100020e564a7811912bd0e0648d811912610c3e49b89bd147200044b141c58dd64a5208cc6f30231026e02680490ca219241494009819e092c0e287a90f4a1fa43c183950012026a0f8c3df061d015605480fa8017002c02a800d0186025e8e086472a8d0156676800b0186025c02a81f102960e1c32093c1035a222204bc0c302960e1c32686dd0c82110c9f5855280ab33b400593cb02960e1c32081ad19da030c0e180550bb2002c67680c30c8e193c320807500e60544190836107460a4c35a82aa80ab015400586dd0dbe025c028854b021101560058ced00aa0e0407c80c30c9a052436e815b03850e0636f85af0b6a1b4402880972ac20d9c167405599da002c02a805103e30da404bd4d51a4e032c6df40558016030ca8f405388ca0e02028c0370b6a16cc629400b9a3a) (q (ReplayFast.packedGroup 6 0xacc39986130de9216e3ca921514a507f60fe9347043a1ce240cc6dd0db21b4c4fe47d780120fb493147aba246069c0cf8fbc8ecb0cec3b244218c961082199c04706651de61a287d6872b05441ca4571808e1de2264c6e709911146104845081eb02a407a408f811e15c23d4c14303851e960a187aa8ec71ba49bc440b8792312a034c40b00d11d4e3318a6e8e6302a499c472981522062167c0a9059d0b5605482d485a302a416846c98e2a30ca361c6eb2af118de05489e088fb1bac23e462baa3a47422f2c6670c6d175e196966488df02a4abe423589de08d211bc32d046d0eb639e86c2800704cc00143a9806a2dfa1cfc00907e2089c943433381aa2ae218ac17302fe061481b90812abe3e1a009c0131d2907ae34584a10cce100c2b1857508dd0796004921324a900fe024804f062a0e7c01f81eb081211e4aa5868b0d220ccc47b89cb28660d2c44188a3114221448b18a2b03ca0cac118833112ad08c60ae823083cb079414789ad144a59244fc4333862a00fc0f5804f0092102423c86910ce2552c1d488f113ba27ac4e08885114a217438283ad066627621d6d56912310ea61d4803f03d6175c92c88a70ede0eb44b6872912d5175e01f8315009e01240f5840908f21a444e48cc5114e1dbc1d48977075b12342ad87a887530c54027804908120e7c2f2844883d715d418a41e58dda1d3208dcff51e6e066c84d41179fea068479b40ab832e3b4a01fc3150aea29040278049062a175c324839f007e261422186910d1602ac61a89d5144228bc4f6805f00c2018c51d91770a8617ec28d9158815702ac2eb86490092013c18a839f007e2614221869114421a2c51789ed00be017403080630b02161408b8a3b22ee150c2fd81c32129045e0278049062a0e7c61a40ab8bae1924024804f062a0e7c01f898508861a2c3488c3513aa288451789ed00be01840318a3b22ee150c2fd851b22a100fe18a85d70d2228843458a2f0d32241445789ed091a15d44ea855b009e013401f804900963fbc86291431e62045c08d81eb03ca0ea41d680ab22dd175e024804f25ee0c521cfc63f0c8611e218ac31514820c544cb89ed073e28bc24387530bae156c4c245d780ba00643368730873f0c5402e80190cca0e7c3988984873f0c544cb89ed08fe156c3a943158bae1e943648315090e0e7c3b18403003e018c515866727a10e7e1cf85d70f4a017c02e8049038606dc4b585590c563bfa427c19f034e3eda364c84f00be017402581c30d923fc2427c0491e650e7e2eb87a5062a007c0318411073e11fc3a9841129923a8c20c913a8ea701243a947a5862a175c00f8063132a1d8c1cf87a48f5301240258fef1e62066c2c747a592ce017c02e81c3299206dc2ad8e61212210548434763803e018c201866d27a11d4e798862b809e4554229914c862b16bc2eb80a92622265418a82b10c56260423f83f526ca24041a580af0eb215f437c94368e634704af54315a6222654340804f12c20d0c49a800f27020abc51b88a51142295c8b18a1d0b5a15f4266831502ae46244c0967711b90c5618a822f11b91b260cd90928baf262c2eb899e86670ccc4a69199118d0cce199828e8c5719acaf585e580ba00648e045d7848e017c02e801f00c2018c4f5947512de0e7498889d707221574027804922723c9422991368ae30024120922e89fb231425083ff0d1616cc2d8814b2a2a0e1c23c9425140913b60a694d709da1c4c29e44ed829a4fea273c47708e2194a169c0a905a51366280934e828b0514261c121024e143ca1343df801246aa1e0c463017e02ec26084bb01161a3493e43978012334a1cad2310a850e063908ea6861f0de41e4839684931054a73423f805e03143b341e980e201bc31441dd8dfe19dc1d785fb039b175c42d84568233002436c8731078608a49764055829a015205bc6ff0a36234a049cf7f02f23a32035c0a9056a0b52034c23f016e024a033c48d09022e9a032d0e52b2e3aaa02dc4ed0d82139a01ec00900f2452411387328073198c3099550806f02a41ae82cd05a2087c00ac1cd03bd004e9e5959706e1004675b8f6704ca3db2004c30f001200544bf81e911fe257c1198931007a2d8c3f187b111b6095400488db03d223fc4af8931007a2d8c3f1885d002a077451f82991452016c50080110e2a1c3c50d956f1465004600488db0012257c0338013024200440f48065017200544bf88ff03ba28fc01b8299145239a401c835b02c602640ae8e47007738dc0cd8e14807300f401c8013002200ec166835f02c61e9201ec00912be0cb446d4015801202a448f80151452199c187895f049224c45198001136d005600481e911fe213c0048a010d3601a4035803d0c5600240f488ff0cf2077451f801500d20c3c4af81f7126208cc19c95af240a286a01ec69b03d2019403482ab001224c40ee8a3f0e1e280434d81e90026004400a806900d600f4312868f293a0c3c9bf895f0bca13f40b189d1023a05747cd403d801224c403481e9002a07dc47f81dd147e56bc50d85f303de42ca00bc651088d002619a803900764ae400b80090ec60e0408c803900d201acb33862b11aa23241e083df1f2d005e0048335061e0e04054962b0db64e5c31f8761007600e4166835f00d201ac08c96670c560f0403280172896130c0f482ab00ce) (ReplayFast.packedGroup 6 0xf96053889d10990cc62dc83d50c150c5614184630ca5004e54483e5156229543838013066e0c5454e833115561d5c451882d0a7e210454a4331acce2aba18ac5cf155d004e55784fb0dda29541f28ab10662298419e86c106560c5495080128d830cc453083e51562295419e8335220d0cc627d8aaf0dda0cc43a391910c8a15541928a5507ca2ac41a4854b225d13ee54486c1155a0bb452a83e51562003c530834907f2379c8968a9509fe13ec39446c194aa0f945588aad15120fe42b48a948cef07040df867711d614dc2d386be8cef07040df88cd11d612d4a464455896e12d41ef87390d660dca1f2c4550e2e0f948d88a4888ab0f945248a950ada15e454e8a7d08aa2aac33b8753155a146c8d8871515520ebc98f85fb0d82292a3a9c3e5236e292222ac3e5149223e454a8a550af229f42b68a9d0e1a11542f8888f10be20c429f8a8888ab2a541f28a4911ee15e453e83af14aa04742b68a9d0e1a0f94524851b09ee20bc409871f0ea611521f2c3e5155229540f7870b0cfe15dc2bc8a9514fa04743ca83af0756218436587d30ef10f9612d8a5524de0d3c5308233055e240c2bc857711fe29f454a81e1015e0474ad783e5077a009401480c102523b52481ca5514c20abc119868f0e2a17bc0f088ff94aa0d142bc857714fa2a5434280af0f5923f603781f691f34b9c55448f7a36e2ab2420c8f70ab2496c420916b273a295247bc4870aea29f2002c005015201cc11080fb05a123ce0ef82f9083d236671d819b1c35232e5538a76915b152c193487394ce21cca1f4895acce2be436648658662279442dc54b277920962ab8d58903f01d499e4815844608a4169480bab9a285a1bfc3eb06fe0e82404d1c9059d1fae06d87ea900f04cc1e684f116351fce2d683af23351ece2ac82468f370534a84453f823a14fa3c9c341277d1dae1b686f3843e0b3a307c7110c1e1bbc399446987c211a4991469f8662483a2c4c5892be61a7a33dd2e308f1170614c9594880310041c245bf8142028c01093a08b270d3c959418d865e063419a832b12ba23642c98a3d0cf642ec4974593a36e23dc47e44a78e1e1cd2222ce451d4e13c474e41eb8106058a0c9c88f242a484205ac18d0b9e064c05a8a3d0ae646dc4c888fd26fe144c29889b5139e1c241d791f3105e21740f540b5832606342e787030cf64e444e780b5136a131c289892f04a3047491291a88323038c15540b5831a173c0c9819113fe09d49c889cf0dde17c430c861b0c26289c17e87350db624bc33d88ad005e00cc1a491a9114a22843d8885d22c6205444792b503c2264447e80b5037e111414a88d90cb60944129832b24a208bc4ae444586e60dd41a6832b18b2257205ac69900f20a8c25380b5051a19448ed427585fa1ce20c8c191031a173c49782750dd626d213ac65d006a00cc2e0884d22d615b451e867b235106460c685cf032625f42e782750996289c8db8a3d0e06195c0c8884d22d619ec8b88349125d09d613a88fc83d707ac2c942758ada28f42b489cf069615ac4c8885b03d707bc49741938b9e28c20c8c033006a17cc2df418d806628640c689db0ac2064450986ed088a25d43a49311065627bc465876b134906460c9819112e9064e50c818d13b6158498889ef032615a44e341938dce00d4019865d0b82215441389a50aba145c6714191943206344ed8561194d06360c68559134906363cd8a1f143206444ba866d0ac6064c4c6818d0f2645ac3d78c35142506360c689c703d626920c6ca19032225d42b1802f006213340c6918883d7064c4c6879b143e00d4018851500b654d440f4193943206444ba879b143e00d40188575138e1c144d2851500b6207c8b5923d03d628320c8c79b143e06445098193131a102437d84110afe286401a814b005e00cc4d28905104a209c4298807112a282420e8df713de11ec24685f10de619a48c58a0d2a161a2c23c886504ea1ae20c6c157036e06320c9c02f006a11fc3d791f10839064650c802f006a064c3cb8191065651e4506848d083a20143f9832b143200cc4d28a09235a27ba0c9ca19005e00cc01a8853100e107423d848d08fe28344c686650d161ad44d28613141227ba0c8c02f006600d401881930322055c4658bf71046202c65787b3101210742c3805b1349202e50c822f045a27a448b88f28f3728640178035006215b44ed88f9065623fc509947512ea15e42ad898d08fe1074405879b036e064a47fc56d13b623fc4ba855b12062694482c03500620bb402d49038ada276c2ad88f9065600cc01a882317ee232a47fca1911fe555c4f748ff8ada276c019803500621b9c2bb89a5138e15641c7882510a6170432f88ca91f328642b689db235a29b44ba857913de26342bb89a51656271a47bc02f00620574b318230801300244ad48f580122a82478c009132523ae00489328b9700242e546bf80121afa472c0091bad101e00484068477002411d48df801255da46dc0092525235600494f691a300248d348cd8012522a464c00927dd231e0049476918b0024a3e48c3801251ba267c009099d0a8e00482a2917f002492e48bd801245a245cc0092531227e004889e916b00248b048b1801249ca457c00922cd22660049216805b00240164079801201e2442c1331ab9220e054835b06be557c8bc82cd0db6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3edc77d81a1200927fe4ff901c9637183c8df4af3a07a3e3c0b2909092e305f40b58f4e923f247c849493d95e64192055c971127a02ac95f487990f2426a58ac1a31e312bce7b8816520392b9e8e3906495b305f40c1816b1e952b2e7dd81a71dfd2b2683d8fb703464012554cac903062aa2564ce550316418255cc027139d005e322801695634c9c9b34a6fa64e2ab2530ca6114de3a240b3902694c305a40c18a60928346fc4a082d2955f060c0c08e8691a7234c557818102fa38aa0e8c5ef2ab207448e24a3194623af2557ce7702f23dba556c6410c9a110a225c6410c9a112a00ac2d1002a0b32555d091222205fc7504aa982fe39da553c17120092a8646a82d0953b354c6c449a58086269254ac06300be1502544c2b305a529f602380431f6929de038806d0a8125c649e8fa890fb1b84169487990fa3d440b38e328e6f21e439b89712bfe3d1a538cbef1a0a326c67f81651a0529be0c0816b1c9529860bf8e4e94ab39840b990089497536c524cd931b0e05dc6b248d3a0c2234c7aa4a3f8276479a135c26b0d49212e4258c4f1096120460d4a3d947a28fc74581831d5128fe0bf8181223528f673190770316426251cd537013d28ce51e8a331472389c0c58f60947b28f40bf817b030638ca51ed5a902fa06047174a39831229c47304a339cb229c47ac49f58bfe17ec61249d193a227d2518c17902fa3882517c0ed29e9023604680c091a7061c72a4313845e0c4a373c6570dce51044694a2d8046022ca534a2b959212345674a2996e2121c5a74a278cb62bca512cba92b3e336a50dc047008a010478349e193c2286a511c19d03363c62510d069041a413a4d2c047134927d64fa8f3d02623d5a50fc04700863fa24f0c0d313c1286e4f080d7019e397a50cc031006600bc7144a158be617fc5c043e387c6474a504c3ff08f125be504820d042a42ba3c8c96f0f21284e772819b1f41213e767884f1fbd282e0218a0a939b034c4e6496b8d2e4bca3c8c79112d63b5c0d38f98935b26b44e649d1826a2742507c20b0422412a4d6c0d71359283650690d907924372506c3d5079e435211fc23f0f0a4f9a505c047008a3f12504d0a5041e43e2502ca052032069c7cd4a079e2240740d08fd0940b06940d08fca94034194788819b1fa127fe83281951fa127c63d58f1f2102066c7f249af93e226ba4c7c215131d18d609c863493fb3e9c0ce903093f708bc3b249f5826e04d40968fae91b3236472a492b809224aa4f8c9f1032e065475749f19e7a0684759496f92d625bc0cf819d1d8127be19d8ad893db0b7c17949eb843e089416649e193c2033406a8e7493c33954068905c938f271c77980c51ca9275e4eb8efa93b7402c78081a11f79275e427907a93ab3ccc0cd8ff093a304ec0978f3e939f077c16949cda7b24f5c78649c7819a031c70d49bd926e45c24dbcfd52046068478949b5a07e424c0ca8ff0935f3ac47a3819b1e750a6e3e2829a935b032477d49ab9c7e09347ec49a783363e924d2c0411d99267606480cf1c2d2666078811e910b010c44249979fee066c79c49938b6a190436f81db05a526461e3877a931f0f6ca6c498d84be098c75a498b8cce2daa4c3c4f113911dae17c876a930b19043268446930742dc10290cc9033565c8e0866b29dd1426284881892ff083417b497d843207da4bcd4fd05e1094638282508a4b0d2c29248798e6e05fc43c49758e3214424b8c16f02e6389a39bcffd0e6d25be7cf8fff03363b8a4b5c96b034a06640d18ec292d71e440cb81951d9125a61419312882b25a420a8eab08263a6a20ac415082e44fa4b4d13b1d4610648aa44539d7e114c7c64963841a0844851445d83de0ebc22e495f823a3f0244fd09b031639923e7d09b02e23d8a22ac455096a12dc44f83df054e0dca1cbc14f01d20e5a3d6c0a9220118ee9b7922888bb02bc34292530f5a1f3c31d845c801301240044139827204f409f8f5692bb1934323847892b717248ec489782a214f210ed3f1043a20223fdc7fb112d189619a862492b316ac2638f0292af3b747fc819b1f352556013802104890e3e2ac8cc510420e3a4a9c515199a33120e2c55d0389253e263870d26e525367a68fff02f239324a2d07f1f0a0594819494183a207ea49ec113257e06540cd8eec926f1c1c381870516c124ce2c3903e926340ac81784151c9924be0b681671eb524ae06e8078924b3d8c7a981951e89247e81f81651f21245e83790f70b0e43d226dc55b02ba06dc26d491181b603741b9469187fe1a4423c490786822b2a482c04d043a01e2481c7110e6923fe88596012225175e04c85d691f308bc9b14759815e1d62312c2fd0dda1d1c32091ad0e92599c47b88ff05a223e49c387390dea088c3128027196523fe36d82b30dea439a47cc8f729ca01540a680270e26077c47980770b4614f247bc2fd28920b3402a93748ef30d0c3bc48cd82fe394244ec07100ee0aaa42fc067274a2f42033c0671732121c5c94841a03a40fc34e9046905f036c444477996e60cec5eb42038c8a18fc101433d806a00cc0178e6686730cf45eb8b7306722c3219ec33d15c60d1c593433d86820cf45674753868a0cfc1a58b328d832bbc1a48ac68b730cec1a48aee835304740d4453f8fc6589a27dc07700e614f2231c68122e2294c911870716c1) (ReplayFast.packedGroup 6 0x18a40a394f316ca10a41408969017e0a1c5584281a4420a0427345d1993610d418c92e90d360fc403986290e3256e431a8d090ace13343a087430f5a1742684c66b0806111a64dc3191a690ece1bc83c907650a061408c9a96d715d49ff4925924a3b9c0cd8fa2924b065c0ca8ecc863310d43968d0b086a1c4c3968925063229eea128b648633020c18c49258c6a249451cc54b16c9249638984350e5a345c4928089063100ee0b2803a945f0c640418319011228ba18cd3f302c60c64a1b44358d3628e421a8a7a963f05b44204a398c6a10d4a798cc90a96343a21ac535086a4a2c21a8a391a822e9a51cc6350e262dac5c0816d0a962102512c535163d10d6280843513b7152c31a44358d3610d45738c2913b510d634d8d0f144a06540cd8c291ddd0c5621a8314944b1a6c7d5819718523b5231ac69b0c6a28945a28b6f02960e1c5568b851c1e49549f594f902061b92512c6351a122e142d785b10d36289456946358c6a28e46a183f12a45352675181871f21350e6a186351a9253cc9824d49947218d4974814d0f9d350e51c863525d205343724d4181c2332269ed4d30dc934ee7288e4503463a5269bcf871ea6068c7a24c2988da30a251cc63529e633242808d37147234dc31a94f319922e9c553818115cd34de31a8d358d3629ee2ba8a7a9a5f13348c446358c6a34bc3968d0a8c6b18d4697872f06e6189429a81030386036c698d12f1fea069c79b4d2f9a122a9c31a862502060bf41b94d0f8a022f4231ac35b0e26133402a86350e5a50b46978d0f0dc934be5b294250dc918d61ad8d0919a500de1ac8036826b04d431a497f826e25fa2e0c65b0b8134ae04483ba9a4f04b4a0f4cf581c233d2425c10510952666096899898b7052462d4d258db2015247ac04911e91b2634286c88d87157436140f3806203ca68bc14d04cd073633e81cc9a1314cc34d8d170aea12e4a048d089a2f15d468b4d239e6e426c0cb90449a3f3c2c76281a31db9346e18b83729a2f14cc34d94091a0e345a68cd0571f92066c7844d178e2601543724d1386960d0c36049cd939a449a688c16b02ce3462687c6e327e6212a685c53518bd09fe846827f21113426993844a9a0f0fb4680c0e90981114610b8451137530a606f8a5e95e7385c0c38eb2955f3c9c1e78f2095570fc43958540941f283c824820d20b127d64fa8c28851718fc322828a8d232aac5578af2863b0c741aa43ff8d220ffa67fd545146510e621c8cfda9de4702464c8c91b291f7601887dc989f19d449b920b0d4930be32b865b002519ee0b88c4e87ff0ffca02867b089926e64dc909b1d56059c8224c29985e30a267ad4c1283533b61f8949b0c41338e17e83749473509451c4cd395ce2e040be8aa693ab1bb43a3495992b227547b1495982fa2562666c5a3038530ce5d38b81030e2a9a18ac31522d9024e049907887fb4aac1fe8c331ea51db63b690c2807705e401d40c181822d924e3c0d3138d32ce0bf817b1c6932be8228f9502da3aaa629c3ed0899019e03394f918a51b1e3639078981b19acaf54997932e4272033c56d0a7615b40334a3995ce265c500869d198927560c18f7e92b3062483c406780ce1a6c8d1857914bd252e06380cd1c451db616f8fec80cf314c03391a32609019e629854b00ce0fc444b86e59296583215bc2b70059019e629854b0eda1b941a791a300ce1c3c6298a6f03d628e437793f28edb468c03393eb18a51b968d1876d00ce4e8c3878c530ec2152c65992c707d20f7c1d2d54506e5019e3878c530a96019c65795eb089a0d3c335895880cf46dc2bc8c5327fa468c984854b27461c3c28983a5181a0d3c66686e50dde019c1ac8a3280cf2b9c553806713a93336387932c981b46dc2bc8c5327fa4e8c96289f088bb0d1422e4a39810628e44acd5b32035212e041831902c5019e0338415109616144ac8c0c998b27548494cb3a3464faa657c7610a965012654cb41169e2d6c5bd8b2b16cd30d68378fbd05be415a4b5d26f12d51f3e61a87cf1f2a05ac7a94c538ada314a64dc1cf03ed32260b2817b2051314e9d1853b269e46dc8d18579017e2d9260fc3ff2a952f4e08e9430917b1b4436f86dd117921b64368c1e933b383c6cb816b1af9034e069899c95b31f3c56c8bd2986b1f3c0b2817d20891f3e3e7900a924b249461a92a8989f061c0c48e4a989705b40b78e8c986b24940b28c3382f2394260dcff71fa21a747f849cd8d3a44c24d6c9cd1359304617082df21dd0b6e7f28fc905b63f525b0c2fd059d269e5b08c11032e269a608cee9032a3b3a58acb151f4a3ba40d3902e962b304458a8ece982306940d08fde874b0fa41d2853d0dde4a0a5fbcf33207e06847f84117822e41125f7c27b23252bce72f818b20e525c64b88af294c3298444f907897a744740b4904494ab298452a9074807b038c01e4bd195ce21040ca89b513fe1a747fb4ba99726402c7de81a321012e9e73c8ead0d3a3a8a5c9cb93206e06747d54b9383324c2a5c0cf711f2e1a747c84b39832e3c7a4accb3912b22ffa5b5c0a905861cca553d15521ca1a748af4a139f66284c0cb81951d9525c64b88aa71eb92d964ed8b6516d52dfe312856692e325c45794b6b9dde066c7d54b65832e065476a495792ae2d940cb81951d892d9677981a11f5921e64a5887896c3)) (q (ReplayFast.packedGroup 6 0x1002557c403081212e2518c46b0af91d5e2ac8c9487470e8c3ab4a0981ca4faa467c071119d27be1a18a648a7f50cc136853f25ca160c87949db985e313a439ce7d1c820b7c73646738ce621ca360c9ef0d81263e09f898e8bd304c47dc41f3913a503a002c91103e6001445788c30afa553c3458a0908ca28bcac18a332b421ca42f489db2cfa1c6a517c23d069a387a002c005122108ee547832d1779001600281f3894215f2002c0050af901a69ba86db22f1001651884090d16128c25485532472028c23684d5000a0a9411d80690c8a00b41ba81f323ba2b62002c6d90dc212a4251800500f20bec5174a31946215f252fc3e707c20e12518c4a927d61a2c51995a101f20dd4358965a941312a42518a08945f0d541b74a258ca653bc1db4a0987be276c39c4a0586860d2459849df986e155c64c49db8d660dd20f1cba303c630da4c6c28d06a92616322828c92d3383c70485831b2d251e881893b830241c223ec4c708f924ae2a984090af9241e483911c922324444a34331896612b403c40ad80ea02b2107c20f0661249e07c965a922324ec84b8581212517b630e85ec920f44642c19078917b085c1048c7c91532ebc23f8ba282b3056464b4877801e000464b48558c86192435d458b8d1612842c592bc909b28c477f48278e3213ca12fc82704be098c76d48279dc6098480947ff931a3dac1308eb88833052c20c84131a291e4e323864119221ad21e0c0df07810f5655783d507923cb23b4cfed1fee17547e447258d1a5a02381cf9d1dbe066c7fd46c587e20fb435c46c38d8606740cd8f1c8d873f8c0cf8ed28ce33b541308fc88b770fc41f686bc83e707cc146442587d2314a188c14b07aa0f246fa40398c8e16bc32085b5162e1bd435c40098c4a0c4429980392972193436885350e2616ec399861f084a164c28085750012079402e803f1946538a004c6470c9e1b7c320854b06520d641ad86bb001221b2212c3110e2600e436885bb0e66187c0fc86470c9e190429a85330aee109435d8009051a4a2c300c35506e516ee3978c8286230c4401c8647293216ec0f2857500ba297c01f43118aee00e429985b10b6601442dd92550aea055ca7c83bf03fe1b7c389832b05fa0b4c55d83108b77159c01c85330da214d438982fd0aea1ccca5c86df16de2aec26082d3179e26122c5c9c308f114fe8a69439219113963458a08884b0d9c1ac88b1009601244f84039807214d4299836706b2109415082a31256012c4f8442580720d9c1ac85010aea464c4f843e58cce1aea15ec4250d7500e62bb8038838b036c2e14039865e1c9438982bd0a660cac2728039038a1c4c05482fd0e6618443128c09151e2ef464392cf045e197c1a186010aea310a0e2c4e50a661c4c15e80390e4a0cac38980a905fa1ccc2f886250a260f946108aa517aa330c11786c3068614fc0e243e58e2602a417e87330be218942c583430aea1c4c05482fd0e6618442f886250ce24b3c1f2801318ba08bc2dd43e584e20f92338c71301520bf439986110c4a30c43ff8a748b77198430043e587ca31922c5cba317be15d41388bae89cb0af4389872509ca02a417e87330c26199c95192bd0e7a18941958a8f177a310c6478c870b1608bc381865f096648ec57f8b5b120e1da2272c2bd0cce4a8c39286250a6a1c4c19580a905fa1ccc2728a65156e237438188eb096648ec5268a5b0466277c3c944e5857a1c4c31280a905fa1ccc309861f0be2199c95192bd0e4a14d4299832b0b1612cc91d85bb09ca15540818a2f1a5d16ee5ef8cdb16f62c3c946955a89cb199c25986bb0ce2192491d87130e6617c431285130cbe1bac1aa837326960e1c2dd884d10aa45ac41384e50d8a45c408492848b1714d44758995143a162c94896208ed307bc3b4955a8e4b0cbc3924797804621da392c2bd0c4a14d4389832b193a33645fa8a4101520bf43998ac50c2623ac1178ce7036e05743928c3b0d861e5c8b247258cce4af42598c6f24764f3c5904635866e136a15ec32f057a18940288bed157a45ec93088a917124e0439242bd8c4a014467c41158d02045201cc0390dde4a7415e89268bdb184ca9c88ea86232fb46688abd0c6a31a411783110d021f8c93087bb1152488c55985ed26620784ae88b188c6b0d0c5f64347996a27ca140c2dd1ef101462ba805084fb159c0d5405180a20d641b3836304fa244428092d124ae4f9401094e5172634dc9538d3a84fb1404028835906ce27c2139c27304fa194a084c33b068e1b02028c6350a96140434d828100a22d1461485751a0e21b2028c69b05023ca41f88b6f295601e436f805129f22052028c69b0c6a0a0499386d10c8216c467686250ace1a6c140932707e23ca45b794ab00f201445e78b6b1309014631a8281264e1a6c5b78cc90a021b7436f8109117a2614028886c917b0fc4a5586d7281630a445e474398c2097c1318f08850318d42a582808e833e1c74a816d206d10d68178e8f02da3e02140c435050205449748a250a0217461ad85c38b8617440d181a51da9174677781a71f55170e78f8fe5034240da18cca051a3d0a064ed843505020c64974814714f510a610b820917fd0a0621a831907e24ba40a394f30ba20a041ce8575004a02ee05d8b64850310d41f8863506321a6c2e895b90b864ba40a9837300e6) (ReplayFast.packedGroup 6 0x6848124d5ba84a17426a6c1431a9919ee33d8e2f02ea3d2a056c0ad2515356633395ea83c7078c61d4d57820634c26a9c53b00090c76072831d00192c3eb038b0e84ff30ac96e827e9a9b143ca524d4ba4760d526a1cddf06a91f0eb1d8cc48bd31784a8a40bb80da02ea097c401025e17a48354781850a001e19e89e1053a1f243e18781000d350607c81ea80a301440334d3b81ce335a5ecc36106b21cda3b9c77317b134de07088889a6b0a0c1aa483b90763bfa393c6fb28ae1c9a34ec69d22a5347e80f8f7302de43a268bc20d042a42c24eac7130dda27540048734919b0b8485b4773919a1dcc80548cd82d2233268ad06f2046059c7404d0fa1f63de40c38e809a173dec812817122052f5e5eb8d0f0316062471a4ce79a16339c0bb81891ea5343e74681871efd342e8148f7f02e24472684d2c920dd32ceaa089de991332240b7900a93bf024c6598e65030a3d8a4a5c94b13be3992683d1131d4605cc81f4ced82d23d4a34ec69d22b9339e7ca904502de4472663cb8f0f9d330e2c3965f2085329e7b8906502fa439264dc1711dad325e2a586e48d0f48ec3434c918c8a47f2343c6bb0d7a1a1cb394c87a086059c7534c7380da547a636c7871a4d31ae0c0817d1c2531861058211040a427a41cc211107131762c383d1079644d2547c64d151d31267448c49204d09267ff81711eb5001e0228043000e3efc71c8fc704923f0a41cc2051ed104e609c908f07a6420a09cc3d707a2421209ac135027220e2200c13d08012ec6243826984d22ec241cd06b026f04dc09d8f5e8a5b0f341e99132892f0f5c24b88390a59314e10995de989f536c6c346f78dee3252296c3d70a5911060718440989305b47be4b899ef2408c0b68e80945328a45c444338e1210ca622d15b1f263a9c2a5816d20852a7e5ca800f1669276e28a89da83cf079c5de447f88fe2a7a2fbc5f7172d3106246809922a600347534c3d91620db25fdce6f20b20604865417997f63ddc83681791cfd2fee5fd817d030238b2617c879062e4b02414c5fb105130a633186ba889312bc33384488dcf17fc3734c218a2e331a032c55d00c90e961d2912e97b341e47468167205118f665d863d18e92f5e755911d030a3e525c9ce95225e061c7c345f78bee2ff20f3c1e7193109a6636826918890fee1fd8c72966f30540078b3687bb0f746354829ace220a42e04b818db61cd20e6c3af0399064e2f881928a871c443779450887f028c8e08431085a10fc333808708850f8e0a683e2884b10940a68542874b4204883816b02fa060481b8f871d2a0b0c1d248818e1a0abc4404b6b9a72361a58fcf7f20f205948144959a596419214dc21105351d2674687492239253642394c8925f25344978e5b02ca38c20f9c95903e64472587c40329c12bfe0718ca295cf21045738167174d2b2e020823e816747ac05946438c86192435a4ac981520b4436d8732956f1a748a74ab38da61b643994ab1a04a3dec0b68e82955f0fb444b49cd939a434a554c0a30883110467e4a9397022c7c5d34a8f8c861924201959c94ab30f428f8c48947b081c10890b493bf252c0628f00927f24fc7ad42e3918e154a12ec2e30a3e0972171c2e31931276e620851b1879155e2f5855718ea146c4ef45eb8bd6276a518c07500da13024fecbbb0a362eca245c48b1591276e5fe851f182924fe75981a51e8d07960f2900720fa068c7dc4907920e24fc7f081a11e3524fe0d181a51da124ce499900a913f227c82146178446005230ac6170c2a01e20b0c16120fa058480381a51df9241e7759031034e3e9a44fd11902de3e4a41dc19f034a40223fcd1270b0244ba3a6c2a52a8517ae28d8515180d14fe8058f01034a4202245c48b033206547ef448ba05e06747d241e5a6be27f20b0c1612062065c78d41618332067c7754005800a1b44320874d24aa07940b0848b093e22fc6ed448b82960e1c29f844a82c325a400240d585fa122c67140058d9a001406a85eb284a295206ac0050bd624ac26a8129015500169158005113e17ac2be847502c2113ca12954f120e445483a8fdb22223a2488683d701aa13c44038a93107602643fc4907a84a4d94aa18aa9154a32945b8824d023a390a45fcaa5065a2f5244fd22b0bd6046a3bcc6c3159658122f5c5eb000a127c8c488af08a21b649ba45eb8bd609dc49f4749830241e2337c77917ae0d2459345eba60a55944ac453f83d6041407c917908a1127e610855d18f910e62718f92877703ac1dd400385ba000a200c133080110c607283ba880304fc7d7412f827604bc7e943bb887200320afd15b1fea13c48a6400582be0eec0028911155e154c3698748877724440af88af000a2abc2a986d30db22b6407d807500da207c260846b063a295466085590eae19d45de8a8f24d631d218ed547238109de44f817f03063aaa0afc15f120e56840f9c959213605ec7ca41d38cda57aa0afc15f122105660ac826c82bf00140af958d14664fb4653881e82bf057c4884161a84a02241dd8a3282bf0dbc0028aaf02c20dd407591cb0a9e28c40af82730cd6207c9f68cfe82c356340028aaf08f60dd414a80eb2396153c518857d02be0a8413982770cde127c9c487390bd614fc4ed8bd91479057e0758aaf03e60aac1aa831d043e08640b0815f063e22fc0e9802d0862))) (q (q (ReplayFast.packedGroup 6 0xc18a80db284a0e543d48cd707461d0412e866e8747410c7f981a322590c56079835b00060a469e485c284ff35cc5c4400381e60d941b3835b065e0cd4a9f854b19de15f41ca844f048a553c3f58d2b0206343c5c98c4521ca0844001424581e60d6c19a8cef1acd04e626691892c6103d6a10940128210236344866701ea4c4c04640f588e21a2c23689c30d7503ce07994d3027203d45d4413984fe03d407982cb057e0b0c122832f06b20e94a698a7b0152151c371875d1a86534caf783e316ca1d741aa8287062a27841428d1519da256410880a90806194c335843b067a0e8c0eb85070c4204e45738290874724cc68a8ced0afa1c6c22784750ba604e41d180590ef61ff43b68c35076a059c222431581be0c521f1c75d08a10e961d280f501e6534c53d43a581ea26e21d1c0470086287c53e85871fd504e609c8c5d0a5a361a13fc0f501e60cd42b3827e870326d41eb961c85230d5412d878084ff16fc4dc423f85b60b7446640f581e60cbc69582bf0152152c2a786e301ea1d74a69832b0f560e920ecd4d313e103d60ec80a901e60afc197854f0dc603e40b1801929a61e5c2a58d411a560b0c07a827f03ae13fc2ba82912b0e24443358621047d0a4651893ec84ff03cc1978d2b066a03d40ec80a9057e153c37194d30a963504161857d084a0a4413f835913e109fe4e3827f06e50a4622683ff12224b8c2f0823e84ff0cdc212857d058e534c07c847b08d618ac32a866b27da56ec11f82910ab21d5c6608bb7074503d60ec8245260203d42be41d9865e07642ba80a901e60afc2a786e309fe534c2a58d2b066a03d425c89110f8503d619780a901e60afc2a786e309fe03e42a8854b1a560b0c122832b01ea0d64579866f074903d605481d70f2e0dcc1aa868d051a03d40fd41d981e60cbc695833503b2534c2a5838129f209fa1c0c81f27d90a4675590fb22b6263c8af423f842e43cc391811b132e06041c041d98afa0cbc07994d30aa2152c6958245066a08fca4781d907c609fe488827e847f15f4197879701e603e40b18019048a101c15f8d2b05960b0c19a857d0152153c37185512b6608fc0ec85e90d7908fead98d3506e6113ca69854b1a821ab423289a527da04ac13f84c306aa096c11f427f893e046a079cc97284a03cc13f854b05220d64acb93070882367401086971092362a148c27f192e03cc12280a9052216e4216875b06e60aec5a545b984fe0cd42b3453f8d1230a2148c27f0a96325c0799425048a1d7c21680a3014215dc0368021024a2d9213fc7cf01e6325ca12832f015207ac07f93f30eba27c2079cc97284a03cc1ac95450a7d03ce64b9425065e0cac0798357057609fc2a5853e84ff09fc2dc83a50f9e19bc982958d052224422dcc0a90afa366cac691df1b1109feac187ce81e7325ca1283350b722e3c2a589ad0ace10f449e8d090422325ca128335058e104419780f304fe1142079c53b01e622f22dcc7cf065e4c14ac68c8685e34d3403f42bd8cce0af432942638d36234c9609271109a098c2dc82f09a6b198c33393f729621af2661c0270221321ea798d8898570aa432586451162185435a83e72c8d29561eb852c944b321c84b498f805e263a261ccc10ab2079a122c32f14aa509412294d31a822d92122ca550c8a192cac980a9098628946d68a55048a130c5128cc28987091452a92ff00da02a461584c3198750943c84c2b94aa5094325843125fe1914af082451a6a53cc21e9593135a0cbc1ab893d1a120b1c108845101e7247c4998cc31ec630ac09c80f3212d36b60a283729a6b09143e74a258c961914a778651065e0d5c1a88a251a69091652a92ff00de192c3228431284a564ca77832f0a961e5c12294f31b1236ae1a8896a9b4311e42be4a558ca2192c322832f192e534c52a89271b42270c3c84da1992e29541618372924f192c322892694ab295464b82bf0c96191419780a90eba5844371854713710ede1db8d359512091252ac6510c9619146d082c31a6a29544e1837294ab34d452a8dab1b410bc6108829d252e0bc26d5d4d30a961e4269aca551b420cbc69a94d3147133b609d8cec9b53008409447c78fb21f1c14e4da388da0f026d0ca551b3f152c1fe4a5593720cbc32586452a3a058c07c86e493b7276c52a4a3d82960e1cac1958d1559260e51e89829b1704843c8453f9b16143629f819f03323bba13fc4ef16ca06dc26c850d04fd367634486670862564c35d4d9b9a5e15f268ecd1d1b2e059c6be408d8ca6139c0464d9995aa2b3428d8ace99db04c409f8fb899d3489c2be44d189a2407a230c68b0ca6118435d47038e0633a477a81a11f5d33a60cb81951d8d3226a548ce898d71df435b496f81d2472a3a4c2770e91000e7558ff522aa45340688002847f25bc89f8eab1e6e45341e4823e95e70dcca478910852315d4148484d909a31ac57949339266410a608d0bf18223f922c0d11d223216048894b1f963e32246768f629b1b152c0f94c97992e0ff23a2d1870e89109e5c784270355362e8408f8702ca40da6c4c91108a1361e74f8167207536062a5953f17ad35fe5d3818b154d35ee35e94170d7535de1e483d31be135d607087a9284a170a6b9ca9304da1c84756904702da3e5a3fcc7f9225935ae2358d009ad353cc6644d678a96355a6aecf151fae) (ReplayFast.packedGroup 6 0x37740b48d7c8527152c14942c1807a16bc2d88bcc85270f940c8c54b1a3a00f4323864f05820b0c17f832101c62f3c2ec807500e61e4c0c8835905250bfe01e86470b5e19042d886bb0c423482160c4e30dbe0b0458b836305a50b0620881f705fe15fc01e814b070e191c2d786410b621aec3108b4504da52f41608ccf09320ffc02289f717d236d21ffc03d0b6216bc32386410d7618845a283ff029600d402c881d093a3802271c03d0c8e16bc32085b12b2e4f0435d854b0ad218845a2826d297a51c443644cd88263802261c4dd1c1111c626e88848847108c0a5434782960e1c2d785b118ae0d1a21dd1e524a9002629880088517052c1c385af051510de10382051b7110b60408d83019e3412211c4dd09c634fa203c14b070e19042da822103b50ffe0408d8f01ae360a1f6c14b0b5e25b44cd839113890f466bb814a827b04f46a78d9085ff052c1e883d31bf507dea6e90a0807b07dc211803d02a24a2c01e81f705fe34ec32086470d760bf41f684230dae1b7c2d785b10da210ec39942ff8dbe108c1f6814b070e19042da82d105aa1cbc17f81da87db108c01e81f700122abc323803d0c820d9c35d803d084607dc36b85af0b621b449a2836515161cca01ec42307fe0fb401e94f9084900f601e83ed171e101caa283ed19c5101e6b68a4887db108c1ff814d007a0fb40fb80090a790ffe2168407171e00f636b86d1265a10dc211872f03ee052c1c3864d0c8200f4223847113aa00242b383ff149511c62118437029a0fc40fb853c807b108c0a683f10e5e07dc36b86470dbe16bc32085b10da204e429e803d00121aec21dc2cf04462a2a21bc943084652dc0fb86dd086e1404004886f07ca10ec2a58a6e8877108c1f886d70c8e190436894c9278200f435d8b6f27d6027c01091f510d910de21181f702960e1c32385af0c8216c427d8a8b0d7610dc556958324a910de36b86472b2e13f42be854b0ec20d641f2443184460b3a216cc89147a495209ec13f027a3612213cd711b21101e2a58a7087cb2dac69c8d6502de34ca0fbc42703ee0f944ce41f783ee152c51e41f787ca101c0fb84278b2a108a212d4db189e34140b98d6488471b5c9ba41f783ee34146c981751ac9101e1f2854b19120ffe36b86d129f2568439a43e58b3a4b6c36886d70e6a0d941f286df2abe16bc2da86f505a90f9632686dd02b5021601c800301520214a6981450e610216001803929a6021458f83e381fe07aa042c08529a61cda042c54b29a628ca01cc039010a1a241f180e30146199cac943e3810a15dc1f180850d120f941f180850072000c34480a300e201bc1b88d7b06a2028401280232ab215e41de43e3810a00e4344843083ff085c1048d468273006c0ff408587fe00e4001813905620c9c325808508624c1c6484139807250941ff8791000602a49278139007210dc2b386671a9504e601c83e302720ffe01c808307fe4fb403691c087ff152c00181f287c7000c2be894d1aa50ed61768ade874b000c1b84245848a1de21d1c5d513910bc617689fc8073000c01c877284ff085c4ec85f513b909164f3893b1d0500e62a58749000700e413f8149000603845e74003800600e413f82cb048a16bc2d8862102960e1c1b3828b98ae2e2c009427f800616bc2d882450c4200e49a2814b070e0d944c94263a5161aea122c0030072191c320836724624d1463541f58c8e19040fa86b683f3018c030877c83ef34446bc81811a0504d62a58d1c8073000c01c80f39b2e2b4c0db8be48073000c12286df03ee07e40798039026907e636f8b17026b534c16940f383f207dc28080030dae03cc734827f048a0cbc09a842729a629c209ac64f0a46152c47a89c729a604d4131817883ef000c36b827f03f2091432386dd0dbe19040fb803905a60a2c35a8ca109d21442145c6d70c8e1b7432086b909d214440a692e883ef03cc00186d71cd209fc0fc814b070e193466e83ed0516152cac681f70552538a145c3ed084e535c538427f8aea07e600186d701e639a40fc857c83ff017c08841f9800609140ff81f8848b322c6498c8283ff52840a583870dbe19042da82d3157653ac0ed41f980061b5c0798e6903fe0cbc32386df0c8207dc1b18b17054a13f4169962f03f21ad465094b50cde379a0fcc5d918c6210c2368be706222694a5e8423153907de00180f30c8e190435b837303eb324c35d40f380061b7c320864706b21adc35d8a35102a0fbc03980f329a6151466e40f380061b7c320864706b21adc35d8a35102a01cc03794a101e654049f6886c81e715e42be80030c8e19041ac864f03f21aec236828d2605000e079832f06b60d9c1b28003048a036ca129231268a1ea46648cd71b4607d41d180db19ae33243d49345246207dc13f828b05e218a21d1c5752a7509fe13f83a285e34884a11808b2c790a2e98480bf05e2488431441f781b6335c66487a9268a25042ba84cd2a7625d41d18b890bc635ca0fac1f503ee4f14145923a83ef11dc9108d7a83eb1af40fb86871282178c0fa866312ea077c43e41f7a7e22a240fb4245800603cc0548d4d01e60cd41ad8d570a96170a001c0f306ce0d6c001926f048a4d142bc93c52c7a1a5c51642918fe21c92122c0f306b6091414842f195260bc43a043159fe63cd40d3912c800703cc1ad832f066a)) (q (ReplayFast.packedGroup 6 0xd1e00583730f221aa435789c28623152c94e83108643002c05494d318be51c4094807315710c46005832f11ee5074479427f8be62dea134c31713e1001e0ed8269000e09fa160cb5710ee2ee213fd4d30a9615a464a81ff2c39001e0ed800729a6152c2b5827e8527269c5f7848a8517534c13fc0b517a109a6003827484c71d3c68940b38146565c03780b2816b0ffc5b2400783b602d40fc856b0ad215b42a3854b0b7e001a0ffc7a704d9001e00580a929a628943b982c305960afc2008d150dc607fc5b289b507022ea41ac895912c60d5412d8285000e09a42408b4283ff1be44da838117522d9419b8755114621441aa8d150ee60d644b18959067a289420085f104b60a14003871b0bc207fc0e3928f0c7902d605a81da841f2cc452d815d08b502d62a580b50b7e1dca05ad4d30ad2152c2b6856b03f202a438e82c305961cd438880b5280e16fc5d481ff944a295468a8ced06aa0d6412d89e112b22d944b1829b050a25445058a3e83f3152c2df832f0ee502ce9e080a101460a2401180b283ef33ecad38c9c83a7074c1fe41db83b6367a0fac6d51701076e2b4854b03a74f045b28191824e5724094414b866e143209ec51f104904de33b8454826b441423741198b3e35aa01ac131006903ce09f8136812f158c0e940338066083a040c7090755014e3698118807b33fc56c4035840e27b2005c0f3026a00d40058b85020500d601a800b01e6052c1c38aad0b4e12bc0ed4035826a002c0a586470c8200f42d380350d6a13340c8403d81e6002c32692550b22543c2cf829317ad00d601e85b10b5e188400585a707e21e4a005c03d02960e1c2d785b10b6a00d4030804d009e07e40058b511b2a27cc0ef8be2801700d409c803500be018c00580f3007a15141458423084e160c4cf4035806a03cc0a58387155a112c0728096806b002c09a8035007a16bc2d881ff0ab6014a01ac135006a002c01e853b29e64d640408d95027a37fc2ba8700827b00f40a584130b0a10a2040c03d17d5014e2ac81f4806b03cc005803d0b6216bc01a896903fd00d601a80f3119100d6079800b007a052c1c385af0b6216cc310803508222ab4256898b18c6324c55183bf12d204f421b8217041231e461f8df906f20ea41d780811d76364201ac0f300162e144b4849f0269002e02982630b3600f40fc804f009615fc079814b0b5e1b44633800b095e09fc1f68cf1006a0e44b168a02806b006c00c803d0b5e237c4d985f51345002e145803d03f2013c026804b02961b5c32381f70932002c1608d6f09ba20fc405400b8622002c0a580351c0a357c2388df48517319c01e81f9009e013402580f30b62382c6d98df319ee0e8a131c05301e6052c1c38aad026a098c14594c908310a2e01e85af0b6225ec4bb85f512e509fe027804b007a07e463383ed19e201342d8897b12ee07d428b883e84c70124027895d01e6052c1c38aad007a07e46ff8d2d082634a44b3405381e62e140294191807a098c56940538322166c0294263807a16c42d789f5184e299c616419180a603cc0a58387155a00f492a856914ee53e40c841f5807a16bc2d88c0283b7052c09a84c3007a101a09ac0f31c1d014e07985a900a604d40fa84b5007a052c1c386df0b5e19042d885b524aa56849f68073059e189c0ed41f581e616a425784b701e649540c8d3eb191104d6212826301e607d4ad0925480a703cc2d4805307a200f42d785b1026a0b0ca698d5504c607d434d84b524aa4fb403982cb0c4e06420fac0f3007a16bc2d886211c1e52f40fa426381e619342d786410b6610ecad841f5986e157464c413581e616a421284af026a565c6444135884a00f432386410d6e07d451a8223093903ce079805f026a017466680f318ce00f40fc804f009a012c2d88e091ac632d44c38df8826b03cc00c826329a204d2131c263007a03cc031800304fe535c1f2427f807a07e4027804b0b5e16c463394b5138209fc67842638b2e00f407981f90b2a018c3c981f7168a013c0268b17068d07de633803d03f2013c02585af0b62272c4fc8a1114ce33c20c8d4bd027a052c01a83871b2e37347088c570102345c30540f381e607dc0c8836909c61b7c69d82d083ef138c2a5832081e703cc0c886410da210b43a340f383ee03cc0a481912516098c0fb80f3032200f4145923129ad0a2e32086470d6e00f45a2826d297a0b1462d828a886f10dc6d282111b4d098e0fb80f3032200f40a486470b5e19042d882630c4103ce27181f7032200f4323864109d230e435d80f289d313a41ba82c509fa2e3c14544fd8c82191c35b8b45296a3342274c03d0b5e16c431081f506e90bfe236950083ef07dc27e81510322191c32082ff0d8a13a494586b889d300f49a2877c85ff138c01e85af0b62188427486df05fd13f627183e489d31b7c16a43e58a960f92271c191085b00f400141f78c82191c21681910c8200f432385af0b62188435d8a3500a62e3c9a281f6893b1b7c169442d8d6e10920fbc42d007a16c42d7862103ee191c32086bb146a088c1008aa30d36052c01a83d11aa237145c5889a8323165c2ca8190884b00f40a5838718aa101e56982c1807a16bc2d88bc505810bfe20382d0832316640c8429386ca0d9c17f41918a960a4c0c8842487ff2fbc5d4429383220a4c8f283219b2e) (q (ReplayFast.packedGroup 6 0x2c9c5988625235a2cbc594822d165a19e432b85ff0d4221d443888510f6a203405b8b250af62c8c057848723f24d82116c625010902862e5870f07b100de050835d0e1e02a4399937f08820d4442485f106b20d3c1b08295066e11441688037055a183c4f4822d00ce2ba45e98bc6845b18942bd822d256a2bb2116c8610ee22bb40f7822c88a31c3c133422d8cfe2244228822d015e2972220c0a10e1e0ba41ae835905520a9c2e583d981524dfc00a8733029a23aa149d4d316c9086610c852281431d7405042098412085a050c0a10ebe534c149857724550a4e1ac836115b22f6406ec4412b2d02861ac8351069e0d8405089e905262fc4231868f01ba15dc1368541042e512c5d0848d198a503c1f783e10c710a4e1b0834f06a20d641ec850b0aee1504536857910be12e4149854b0a762444104c20903a915062b984ed241e227442485411bca16a2285cbed0aee15b40338bcb17aa047496f43d986c20d3c1a88359014227a434780dd07b2118c2bb85791796142c5d74463aca613b401c43d995da599c8d68ae515d62ba42ff8997044e233c15540dda326037405c847500465272050c35906a20d3c1b085d301422bb457591ad15ca17d4b338ae90c42265c1ec91930af615cc570806715c6146cb0e40a183de174c8de835106c20a5419b80a1014a0f648c988910be211d482b8769032a405a174c351069e0d840258049009a21a417489e911da028448442e986ba0d641a88361066e0ba423184d78c4a24d2231c86905d22484024804b00c2018c4968935235a189c48e85f5132d0ba643484d708c60ba447d800111dd118e50b800113510ba611982af0e1607bc33f84510f721edc3e6916305d24bec026804908c5135e1578869009a01243128a1d12021c2c0f7867f046611443dc87b70f9a458c17492fb08c7135c0d08ef088a30dbc1ba8337255910861d1812883ab075463f8451176a4d0c63e43ed868a257a0eacc7d03aa1144b048bb484a712841f686670806521c23184210aea4b8a0eac5af18f62ffc2d38afd0696555492388a50f62218c63e8625042e2a1c116809905321704129943d0be207543ef8c768b4f11449b28bb488a30c1c2d385b308a1169e54385a715fa221c8d8871518f215e4638822f0b5e31ec39f8c3f0fe62ffca258c7c8b4f169c2bb8c708b4f2d54543822f0af2169c61f45b38c4a31f22d8c06726fd16beb338c7c8b4f02bc2de4597a35a004a2c5c4e70b51161e60b858594d6599c6098625182a161c60c865b066a4cbc60785850bfe1beca3f82b1066e18dc4d845878c4a30549a185f68b0b2e5c59b8625182d160e9e98df684df2184a188771034209ba2a4c665236248ec36785972c591516119870903de1e62148c665054a21ac1a8923b0efe0a42296c533001214d461e4235823a3fcc11a85792456048c84b9043032e3cd2291d3f11011145e1b489f08a23228c9ce450d81521c4c17e93750e6614d4475450799220a3227fc6bd2a220dd2131c26309fb1d4c36044ed8b2a139a139c2730d7507f60fe935689d3051439a42c1858209b2273c561000d138e6598b1e800f165c00341cd8e12073226ec34b0eb1133638980a90e6a0aec20c44c39a360dd2256c32f06e1002e00586a6857b002c15e449d801633a2046c00b0119126600589268073002c01c408580160212230c00b08c10c6e005831a8883002c220447180162aa221fc00b087d11be0058dde8777002c1dd44638016162a22dc00b2cb509ce005827288ab002c67e444b8016584221dc00b0f5910de0058818885b002c47b414580160512214c00b09cd0f0600583c0884f002c6924425801613b202ac00b00a9108e00595928833002ca1b44138016584a203c00b0b8d100600592ee87ff002c8e743ed80164c021f2c00b0e510f4600594ee8757002c9f940fb801603ea133c00b04cd0ea6005948e8747002ca134381801650a21a3c00b28550c86005916c813b002c04e428b8016477a0fbc00b0c55076e005865281ab002c37140c185f20bec46d40078abe001a05ac94f23fe223a051c54b201502860f78d18800f15b40034029a7820352003c029000e152c060856b016a0ff405080a3004a373a060c2a524761af43319452816b534c05a86bd07d60e7401280c08323002c19040bb8dee09b2014c0070ad615a40c8854b070e155405d81f7005209b464a8bed196e31a437d83430ec61a044109170805315ac2a581db29a600a414541f799f22fd461d81f718de0574240903a83f356cc9f68075073902ee00381db0ad6152ca69827500530fac1ce8025005202ec08841e7865e1cc20c8c5690a9607e40e940078ada001a053c6cb0101001e2b480a7000e15542a585470322074c08594d32c3a07dc1a3863d0a2e079a1a3cbf1186e175c56043219b5a1e420c8c00b065e0c3439482b1283a1c6c193945903210c4e5f8832d15810c4691589f0832323cc648835d059d029e2b480070622029a06ac1910f21029e2a4856b0a964a749ba82fd270e035436d86f90e724b3c19583210be20d1c19b835524762d9432a80a506260e8c1c080a716824e345d143a399622a6cb308bca814f0e0423188a510a6217444780a687032ebc5a78a8302ba27ea189cc3b19e62b145c88c6f17ea19f415783f502ba0c4a053cc8f014e336a188c311000d) (ReplayFast.packedGroup 6 0x47040248039145e240402f804f009a012c1e28593143a290449a803b84064f1c4ca88471302026470c8e390336394c2b581c28073599c46e96670072240402e801923822584196823300360124025816302ba0cfc11887e30f621eec12a8981108e265405793611dc23854771824b06b63b6476b82cb00763ac212ac05d0032470402680490132095470a82611c9100e615b83530072599c4b0435391c2237445b862506a500e615b8039148224e43128a3b000226fa01cc04f00721c7431283c50826287438396608073017c02e83ad0386012c01c43ad80920a94026868d051a1944322801b0032058c1d684cd0ac21d121d6c2a500920134346828d0c8a4a941158463066e18941d68994899b24d44b0800f146d12fe25f875086a722ec00788d681370d4c04d449b809e013424d415f809e012c0af449b8c1a1242101c2031201104e26b892c840728740f789348137026c1018412891f121c8ab4489809200d4027804b19c23fb21d6c04f078a28742d680e30ad226044e983ad114a294a239c68d0a0d118e02680492c951166b3786fb0b05083e024820e856f1a24434804900c20a941a892f2820b041415b816288a31beca3389b083a31c540e844498152235406a44418d120ffa215d355067e203c8b192fa834754940d143d98b3213b21d1c9d71446213a0b4d03f2226341c0b493cb21250dfe492904c8667420459c90368637036c66b42c580121332144c31b08b5093e99b93c90e2e0e8a05bc0b70a0a4d3a11cc57700cd08b619782b116c105ee129857c8243050ca698121056a0b4201ac22d1e2e00d4780817b02723afa01ac0351e260134784804b1daa0da41af80f71e3e0a243a188e8845b00d478983651e0208b401a8f1300963b5400d82c31d7e06740b28f1f10ae3bba116c22d006a3c4c025823906ae27c211cc22d1e02388c0bf8f16845b388c01a8f13009a08b475f82c505863c1478b824f06d20d7c07b82890e8622ca116c0351e260d940c28f16806b04e475f804b1daa00d402680a1133204c4784820712f100d60258ed5009e3cbc2788f3509de0134784822d04721f6401a871d152908e60278f2f1e660f2c026804b014222ac76a84f11e6a3c241038131058e0ccc9218f010b3a24642448495091e244c49484e5121d08b60258ed5009e3cbc2788f3509de017c031859b0a79068e1eb813f0eed044ea12877281ef08e483280f71fa2044c1bf8a07203a068c86980db06b6335c11690d086ff08e4832854b21ca044c366810286f3008ca8342e981520512164c5df08e6501a15fc2bf01a909fe369918884d711b41e040f78286044c0e180f706b6434c491901d01b6069478840f7a1a2248c80e80f7045b05bc7b840f781ee506a089c1131fa208b413590e502e24074174827e84d709ac87185a304fd09ae289859909cd044e13f85990b3e0ba4872859d21c60dfc7b883d90226436c870901d04d60b242c3844108561642164c411082e33d473c4113a1c204cc80e811305920de450390df2a5611021ecd01d07b211060ba8e7887b313c486f81132a56281a1bfc2e9203a05c487242e9aabe3dc42cc90e5030e54fc73c427f84724192135c26b04724194aaf8113140e15bc5c3963c84d7534c7e84239836209ac4ff8a01284a39e40c0823884d706c4a698ca70a9624f211cc54b21c908b6a698f70843f07040df807883731acc2d4413b993a488c64740e38abe199c25780e3035a06e42d480e1027606fc2f640e3837204ec30984af0cce14c429c8403035a157c1bf85ed292a154c1a380e3109613fa107c04b16c900de38780371cd106e609d86130abe179209dc13b0cee126c25786430abe112402f806100c62bfa09dc49b095e190c2af84490b5214e429b813b00c22bfa09dc49b095e157c2d485370c861124333844301c622e410f95510742009498340a19e120b7c76a40378ada00dc9bf835106b20d741748577234613ec38780a90e660fc429e80a11091037638a85ee806f0d641b0875f006e279406e854b0ee500de1a880370ada15dc104834f0a7618f412e8234816f0e8c8fa4037806e0d441a78337016e599c14a8ad7046615e45a793610f6e458c10740b7806e0d741a88295066e01fc05b862515ae08cc33c870f0af22d3c05793610f7a1dc4933887b0ada28a422c862f0d4617c439986c90dde09fc5c140b78ada082403f803706ba0d641a88361052a0cdc05b86310caa18b431786590cae04ec2bd81b915ae2d3c51480af26c2308c22c41b9a35a1d2c2b18b3a827701fc19b836106a20d641ae8037016e195c033813b235a08b45bc8b4915a22d7c8c980af25f104ee03f806706c22e340dc8b66816f0a5405b8579027508b62bd8067235a2de45af81b98a36179a09dc07f027646b45a48ad10d0a02bc243826a827701fc56b8b4f145208cc33c936124121a9205bc07f052a04ec56b8b8d046619e42ff86a110ea21c442887b5016e4d845b3857b169d04ee03f813b15aa19e414a81b90d421a9411c85f1142a121c59f95af169a19b465641b995aa08cc14a88710f6a4d842bc8b4c827716dc03f85ff045a238c4738577159a366403386ff22ba425c87b86e70f1a04ec0dc820d132108b62ff82950cf21a8443a887110a21ed414a80b704664d84319403786b20d441a78361052a0cdc01b8ac70ada))))) (q (q (q (ReplayFast.packedGroup 6 0x36c22940d7a4621c742e180db19ae070c4448cc9025609ac21a8199008606947188e7b1d2200c40b783d715620d9c738821101ae067c3ee41a5808600bc0b9816d01a22ac47c18f7306ce0f5c7b690fd0422067e08e953083333d040b68e3c832f35d4a1281970f2205940938c730251065ea698c5b0f21059620c87910a020584229845d02ca18940cb8199033e3ac40be8eed03aa159c270843d1dc9065e31287910a02058449f81d509c2137c41d8567087a40040d28ef882cb1064840846302ca065c75c44638832092422e84530f2214040b0850f1e9a118c37684e888c707542b384e1087a40aa22ec003163d114e20c83fc886710cc1a48345161910ce567834b16e5106620c850f0b8510660548419056a4cdc2e143a58e2602a417e83a50e69029e22e811d075e029a1dace451c46066c732439989aa00b2148c5a509cd08ae2bc91b7175e2fb4344828f05222e8c0718bd50aee0ffc5e5822b177a1a143878e69066e145426383990be21844a2789e8873302bc344888d0c060a5423d93610d921ee421989e8852315dc5f6818f17be15b45e58baf17aa2cac5de41dd8ab6496a059c0b308a60e64208835124de15b42bc89e917aa2ebc454851b07ea0772059c41101660d44937829081671b342b086cd08a60e6420883b506a2000c937854b235a188405943b588a6000c8d68463076902ce27780b30ac20824001851b0a76445c75281732081118e2fa85fb17b5114e22985791759114e229856d042e200c9268a6288a715b410b8b2f073220ac9a88bba876b4b9c4f44399910e2f242b68bc117662f2c00180a9235a493c5e195f1178d077626481dd17be2fb4331879c851f02a41da8ae108a6118c571851b0dfe2bb4b33833515d211e4577923d0a3a228c572882310a219a4147855507322b7a23cc45308c62b8c576966715d20ed4570851b00ce512c5218c4115b5118e57680a908a60ed457086ff2cce4cbc2b28ae915be2b946108ada876b11e4231856915c60ed40db855508a61a04a1d8ade876b15a41da8aed08a61c740019652876b118c57484530ad22b8c3d788a510c6131457284810aaa0ed43fd4481a6222bb223cc57715dd118e2ba8adc88a72bac3128aec84070e9400485330a6a1cbc01a9497040509264a2924b049111261d581ea886720b421941158e7a04520e9c4631816074c2bb858683a7112422981d508c6302c277806703a62cd49bf847888a7118c22941239e664f1409192c5136911e62f5823483a711e40e98bfc88f3118c4438c0a83a7118c605835109de30244328b95166a047419d8fe529a64f2491581d288c7118c5788479180e4d9454f44798c4a3022231cc0908c611243128c070bfe4cbc600446388922cd491488a510c6170453442918a920a42229c56d1815112660296671811104e15b86bd0b520aa4153805c87db32441cb89e287bf192c32280df06410416154820e8033006408243ad8032112210fc019043d0e9600c852c8747006428640c1803203021d0c01918550e5e00c8396873f006430a42e380320b8a1a9c019160d001600c800486630064198433f80322a8209bc019026d0ade00c867680a70064029408f8032023a151c0190fad09fe00c952084d300641cf4261803223c2107c01911d5080e00c86be831f00642e5415f8032239209cc01911b5027e00c94e88137006446840978032231a03cc0191189018e00c88c280c30064267405f80320a8a02ec0191171013e00c88b4809b0064458404b803222ba024c019113100b600c802c807f006403c403580320f7a00fd2b30005007632884788037138c0f940198032006c04d805f00ba007c0e1801d0092012c03082ab006a1e442a783e50e1e0e9201ac01b00321d74027854f07c9006e02f805d003e070c024804b007e00d400c801f003a0174026804900c2018c260846b0776006c98b82aa806b017c02e806100c6328c01a403f947200fa01ac01900be017400f81c3095a006e027801f00ba006402f81c30a960c5c3a4401980be017400f81c300360064024804b0069013e02f805d003e070c107401f812e006c00c80490096007c01ac16316c9007e00f8595012e0124025803516ca53e40f94035812e01240258269013d007e00f8097009e006c00c804900962d9498d803513e2058c2a5819b062e046c0c18fdc803f025c024804b16ca025c00f8202813f025c107401f803e15a44e9401f8aaa007c04f809700be017403080630272328c43c409f812e007402e801b0032012402581630ad215ac4c489cb02be027c4b6848107460c5c348415f8036006434f8162803f155400e805d003e018c988856b097a057c33683a1031d057e00e805d00c612f413f8564812f167c2cc859d0ad215ac1308097132a24d408e8488812f04e402e8019003e018c98883a12382025c02780490096057c20a84451a92259c0c3845284c31b344e9425580aa0b42123c24703a908c638d83e48407152c024804b023500ee265930280731a240ed401dacce012401c8a2f12020134025801d10d2520c1a78203126a1c5c1f689d2803b29040248039145e24041a58231146e1bec34188dd009e013400e803b0922126c41384f30be2280c4e986db0cbe1e7c1978636807724d446e805d00324704480805f009a0124025803b143908c646e805d0032) (ReplayFast.packedGroup 6 0x19ac1cd8443089a021ca8640d1995608ec4f78a6502ba0344255866b073606b2068d3cb14ea157440d93ed2065032e30c873881930a840df836706d246b406240c786ce006a062c0150222009cab0816681871c348c24059a84a32bc02c89b8817b1c4c004873481270fc4482405981b6335c2b592d90b21006e00d8057018e41e202bc01b00ae3c5c06580c50192444c74690d10b3e016418e92310231016635583ba80af509400d8e8d01a2444c021c46d0b3e48c41e0401b832a015c00d858100b23c5c0c18fdd0342065a00dc05903061b1c02b857f023e02f4049910f07c2065488c81831fba03f47bf80f1025a03a425d8411003613bc28c91e9077a442c1bb83930fd21e24086401b80ae15fc049910f12de03a405e81831fba03f47bf80f1025a010c00d81cb111243ac108821521a21acc88f4093823e016402b857f032a44640c18fdd01fa3dfc078812d00860f3405e81cb018603a4049910b015a104407a40bd88f6065488c80fd1efe585426f84e1223a10bc05e88fe823f016478b81952232060c7ee80fd1efe0684814811f09be067a08fc0590306065488c8fdd08ca443c278844f01fa3dfc08f86c701d203c409680430396024c885840b0fee1e1c086411f832a44641e68465221d024e1f3816c80b3015c0ca811f221e01642c0854b205250940498e8c82db08040bf814f007d01660ca911903063f742bf80fd08da4f941358e8d07ce0fbcb0a8058823f015c0ca81831fba066483c919f2a9e066a049c0fd02da3dfa02bc195223203f40c18fdd00ae13c4887811f0126066607e8f7f2a561fac0cc411f8306030c78b8fdd01fa06846c090288187060c363405783063f7402b80c31e2e1b1c0d381b4818703f40e4942501b62f5c2cc888880af006c0ca911903063f7407e8f7f025a00c40218057134254c426f82ed07b2447202bc1952232060c7ee80fd1efe04b40bf910b2c2a14a441b87872841006e0ca911903063f7407e8f7f01e204b402b83d707a60f6c1e691132216447c887801b072e43ac061811f0f1e1e2c3ed87871a4e148417940c383063f7416f80c3217106d61af9106832b06542ce81b48127509404941cb8062205a0dac183036a1b1c0e4c0fd284a277a0dac1831fba33246b480db0c4a3c5c08181a1032e44720cfc54b223903f60ca81831fba067c81480fd01b6068478b40fd81fa2c040ca40fd81fa3a3488e819f02ea40a207ec19f032a316c67a941b01fa30720d2c5a52515067eaaf8195832a060c2a58749284a1b1a0cad02920f2060c0ca8fdc8337065481440cd82c200fa063c0cd018e3a320cccc4b2051060e0cc8923030506660c194d31efe40a46738c4b01c21e920bfd0eb041a05fc85441978a9640a20c1d4d30267363458f40bda35a159a02cc13309e2442c88f83cf005e010c0c190d1032e0c3c28187ed0fd21fd41d9840b0ba617542fe844f217202f402c41978086447c88584f10266060c8688513079e00bc0cb87f5106a14acb1b86050ece03341b49078832f060c86883cf005e0ecc20585d30baa17d42fc844f21724eb405ec0bd018a3c5a0c1c3cf005e033c10987750ece4eb43f787f5061e17d41d940c7818e509478b40498092576a0bfd0eb040e085485c895b223d059e15a82ce82cb171437a416185f2107c167414383961bd2094c2230b9250349fa40d7911614f2061c37b08ce5064a8d85e3039e117c0ed409f8b46332204ac5530c921024ab8857c80830104840802929a6010404a809f0336030c2a580d7284a279c1978e8281af1b0c0c1832f1e29030e07c8d4102c6022470e409f9c7a50942a58d410e761b0a04ac02929a6010404f80430a96420404a802f03021de4aa7912529f20b0c87681b50e3a44a41eb82cb147e08348554095812a279c4a3409f9f6206042a58fe28083557c014c2090e3a035c01480411f3e010c04f8c5b19ae34ec72680c301d2036c80c802f162a050c483813307ae04a4277953104220bf480f4129841200a404f80d70082050c9bf8cd701b603a458a890707ae3e7c0998ee318b6393469d901901861c742be844f025240b40b08711239a404c12f8205159505863788380828748c421241298796393401780430266201c27888352a62314c24b87f5041640d42088931076240341bb94ec813f035c0208f9f005248c49a282090e3a3d3404f942501c234dc13f901f120e05945478129205a201c278883d16ba1f6c16f897f202640349f881c9063a552ca7f412981c250940b29231268a09fc69b8a8f0e720f0c16484710aa5027e06b80411f3e3d340968031008600a491882090e3a39340c28187204a40cc1b28367203e406410880cf013e036c66490310e7204a4816814320260b7c17a83d707a640bc815842f08d1050ea8d85e3005611d41df4129825a00c402183cd1971027e2e18041805248c49a294d32792050c0e1809f033100a606b82090e3a3ffc0da81b302ce534c7a6892f049200c4a128ee30082059426c802928e2049c0948161087a01cc0368027004240ac238930709c20f4c8f59019107214ba0b3cfff036a1c743c88f9f284a3934497802f02fe409416184d1032e059c1e3826b084a122c1eb81e4832f0834165900c82cf010c51f40d781ae065c49794d3210206540b38e3c81af065c10480d729a64f240a181c30333)) (q (ReplayFast.packedGroup 6 0x2d6a05ac555021101e62aa891b01c615a415b810900f217c430880c50b52129405a825682130adc2b483050606042409c95110b15049626f8388816b15745a08bf9016a30c2084c3050272104a062c0c5006e030a062c0370189025e04b83e4818b14e410784b710aa184439582670ad2184c07194530b2a15ac2ce940702f61f3c2a79583068e03b404480188187166c35e40958e2e520a046c1bf0382015c1cf86bc80cb19bc014405da8a6580435e403585fa00dc01a8375020a220c15b802504b60d540f382b102920c9c9458c90806b00dc17e825b065e00d435e8739006e00941aa8373026e335201ac32f05fa00dc012862504b617c4308835506e60adc02e84fd006a2e440328cf280bb0cbc12d803705fa00941aa8373056e00d4341832b065e0b14312834100ba2d9c9358a5a80bb184449b8683011a01743f38b62811b1a0c90188a3137900d601a808d004a096c1aa83a5004a2ccc12d835504c600dc2be80950c220f1423286bc812b096c0fe89e8811b1a0c01a8625166246a4452885d00ba09d201ac02504b60d54131862504064d3c5ea8b31179606dc08e93a31f6100ae01b832f19c500962c980350c2218948db92b3066e009415b85f100560234061809514b6025426d8b7081872c2c26d8a4c812b05741578065199610ac2bc8c64806b1a2401b888d012900ae2c986250d3608ac01282b70e1e1a2401b8035005501961578233018900ae032802b0c4a02542f886110185031633f81ef256a09bcb3d40c382ba59ec61840658c4a01945a04095804a0adc959835f006e1af439c85bb29e215ec44b4065804a0adc3878689006e00d2015c025056e1c3c3448037005600d633386bb01d233249ba402ba36e189457a4025a36e1894012806515ea00dc01a8095004a15dc0328587005618945a08125186101960158095236e15dc2bc856d00ca03140618c4715ee31440928b4681870194062802b012a46dc2bb85790212291453c8a51024a29fa032c037006a00ac04a91b70aee15e42b68025031e18940618ca500ca2c2c0928cca82f7134c1c2402ba36e15dc2bc856d004a1a2401b86112baa404435e83e1077a12ec01588fc81870254061865d0b5605ec1fa91b70aee18945818b130cfa1c7c93386fd1499030e0c780c3002505ee1fa873f04664d5434288668187031404a873f236e15dc2b692b3066e063c117866102122da464f8b0510b204740618915197d042604a86352565031601b8034812b164c312808d8d3608aa02ec5f10c22211201ac32b19c5009638791b7011a00dc34486670d7612cc446861d006a11544e392a32ce64af42c98577280e286c0c783ff0286187c198812b0d361c749bf952f269e1cb450c844b12ae1c0c630805d076e0bdc01287d9018a38949218a1307920dfc492824b1cb901763e2829e806f00dc084809500ae0aa415382fd00ba2dfa084c2fd0212015c15482a700ba05ea02fc14f00bd05b639f8880828f1a3c0e8412d86ba145a092c3450a89037e06f82fe823f036c58041198b420a42082c36d00ae0dba080c69b0ce503165878d58812b025415482a70232015c17e805d021204040a6879b0189040615382fd012a026e00a86131591025608c82fd02120a9c04d8095028e013409283e9004e040494e89ce812b0414345805706b227c41ac82a9054e015c17e805d02120a9498484070d5e0252082c2a9054e015c17e805d021215f204dc119054e0bf40a6810501362acc32194f90aa5046602b82a9054e0bf402e8109054a001439c83590d521acc357891102320ce421180412581046602b82fd0e721acc48886af0d520aa4153805d021200141ac82a5084610cc0208c2e80bb017427381b90e7104362b3800482130aa41d140e78cce110a063c247137501966548b7080bf05445ce405786ce015c03280c701ea0da4073805f19ae0d9c39840c781ce017c66b836706d227ac06340f587722cc2078cb1b23b1019602f80e719ae0192062d29d0189025655980948137026c1518738819308fc60840c7a35a0052032c36706d20d840848065018e015c6088c8d064a54fc06440c7924603c2032c065054a042402f836701ce0d840e1923101ea0434063871d2b764b843498057086e0322086c367235a18943c640c7821a031a07ac0e700be332403282a102120d9c1b483610e7203d400a91ad018f0c4c063406582120da41b090ef02120d9c1b4836104320484032410d86ce0da4564826900d104261b380e706d20d8408681190212006c08f8923266e008408080b9064642dc8118f1306160994147411f86c20da41b3810d023204244668fd4821325f48dc949f24de042427e4119821a0d9c1b481211faa0b8485b8279034e3c4a086c0c7021a0da41b3812105ba0464a9f81851c8904661b483670232048416e836906c20b6c13c85c282330da40f3833b068a0a3a086c10d00be039c3d4410d86c23e1c7a28369050103f697f843e80cb01947f240f5a1de44b4390913081e30c8c15c933681a319ec62440c99d2a06147c3405f86c203241b383690242017c0df80e701a2044401080b90b850346064836707b2339a064c36707b206fc9f6954517ad019616f90be80bf0d9c00d81bf00be0a841b48367018a0f640648361052a56040df856d01e203441968bbd1746026403240f18956) (q (ReplayFast.packedGroup 6 0x186c10f40c185b233e2059c0c900fd02660ef8cc3002900fe1f780e9007d01cea8693cb00464d241e8406181520afa02dc0a905760352009c073112a004c03080730c4a0824054833525424d941588675013214940e989b105da1ecc37488a309ea1c9c228882305d617c42fd873102160e3c02d8585070e075c9758c248133189410480610132004a039c01300c21894123966701521beca2580b30f660bb403980c7019e04f4b37851d11462e6c334841b0aea0302067c0610026599c3128247289602cc0398b2d019e0fe45e340cf80c2004c37d9667289618943d982ed0aea031e42f84bf0cea1a045d540c180c2004c2c2813d178d01ce0098061001e1894b33944b01660bb43d9824700fe004c03080a90cea04f422c966f0a3a50ec485890d0c12181c4518073037a06ec334877b250102ce3a782c103a6091c04cc48d2cde229c3b781dc80c31b342b08061013218940634061acce02640598abf016602640308013066a165caf88a90816702cc03080130afe02644328625000646b400d832d17c257c45df40b3813221943128158813302642b686250412018436684110006152c2bc966700fe12e424681688133026403086cd0ac2155443280130c4a0cd4b3382090aee14ec09a80b3000208dca0182ef150902ce059828f05e203045dc8bc7165615e45d540c18cba17fc33c848d0b11026603088650026189419a932f0b2e01cc2e782090aee14ec11b80b305e208d45e1406190ca026419a932f2896165c0308b9a8133219404c80c128962e92060c0132896599c5cf85ff0ada2e642bb81d307ee161a04cd44b066a004c0e9800100c2293a04ac0cf049a0a6a009d44b0b9e025431282170026599c99786cd04da155442d8bbb17422f7404c848d0dd60e4420e88051002208c8b584eb179215d42bb8b2f175a4e045f940958c4a004c4328a62802718943668561042e004c00191ac802702543128a730182025439f86250ab6004c5468ac314b20abc2bb940315321c3423e40c1812a189453986250182599c13640c18ab602543128a8d12a62a6400986eb091a15fc32c869b0722040455a8575150212e408a82712276188c2f881f103d9025619683350035023e12f900f04ca3b72039cb7b00e6599c5bb407380e62df411c807316fa4dfc0398b7d16f2023c2bc8b48811f01cc5be809506a22b440478b69089e121c057857716be048c28d92691e6902560478b6900e62df434d926f16ea02545bc86210bf6457428d8b5f0af6221c5a48ad1015e123c9348f38812b01cc9bf8b7c811f01cc2b68b7c80e72dec3128b790b9e2da4b3788a70ede512c5238b3a80c30cb400d4007800e00ac00294810b16018448888bc80c300140068c91056222b2003c00d0562001464883270d7a02a4a7c82d105165442002c0a9011e01840bd81530562001c16882d505f60be40608073000a152c193941d03be151c11883a1217901ce02b835f07da478a003c2b1000e01cc0b0809527da057a003c007029204e494540078152493c0a980eb0182001c09c810506ea012c08786ab0d6207da075c0eb00c2023c2be40eb8152493c047806102a612a425284a3012a00fc0a4810c812b0ac404a40cd85f60be401f4095a68a0582047c2b1069e520c293936b020a1daca4b86d90ca20bec01f8a5f011d018604a82b100c20c9c06682f902c2557c39840cd828205ec09c928b010901860a082b101521944121824100c203340758175074200fc0ef8a5f059e0b54016835d01f24daa066c2b10c9619140a08185031e0334074835f007e10c44f140cd8562050406681610271033632581410c8a06140c7819300de03320c9c64b0c8a063c054924f063e1944198803f095209f20c7c3ef0d6d03361588141019906160a0818502724a2c1b84185828201bc1b581c3018204120bfc0cf0539050617d810502fe08f41ef831f05f6079c0a0814916c905fe158832705f6079c0a484c30aa20ea2086c4a1094a04320bdc17b06021cc40a4802a82f70bf40bd8153041e1ce20bdc0e90055054e158817b22f20ac40bd82d102a60b54110826082f705340bd817f04c1060e114843082ff0ac494f816082f74a7c0154175844a1bca089c11316c9052e0a5833282ab534c3e7413b82ea05c471a40ff8c7e2612026c59f251500f612f9018801b00dc02b813b001a02142cd803d029a109c9f680ff009900f601e813b00ae1b9207fc3f10c86154a01ec2a925fe565c8e084050cce00e401e83592a8a04ec02b800d01fe092415282e304c503fe0a68bce807b003409d82a700ae00f40a6804d05460fa41f8864301fe039cacb40ff801a015c09d803d29f22982006c13b054e0aa401b8057010a16a435884af096a0034355813901fe0d4c087817b054e015c01b8085027616a409c86b1095e003435580ff021e0cbc22d89b881ff015c01e887906c6055407f8551051105ee1b781f714c104ee02b8037024904de4aa845a824b0f640424109806e0dca062d50f17ad030e0929622816b10540e940798aaa01e430880370212030caa4407980f2155448d80b50ada327205ac56b0aaa246c03c8c8f0ad231d462181930aaa104c05a8555123615a403c8c75191e1c2407181d308f6129462183f5075e19f42b681cd08ae17c440888130e7220b490188a50a261e5409d84f705c2) (ReplayFast.packedGroup 6 0x1a0403f91a9005a029c1a481571142458c04740a78102061c0098575032a01fc383802d02ae15a40ef81b70f460372016c0130aea06542b481df0102061c0538af9005a06ac69783f3044601fc38384dd069a064a053c081030e004c2ba81950d0201fc8d488a122c605ec1a1824702ba05ea047c24702f502062bb801380fe02040c3801302d609041a7926f0ec21a5405340138ada077c0bd8227002609b2040c1990e1a0d240478193273622848b1808102f608d4b434081815e0664386808f03264e6c451882d023a056426384f90ad60202057c1990e1a023c0c9939b114620b40ef935102b1023e9b2817b0a2220b40474081815e1d3c0cc819501020ebc0ba40af815e09b49b28228815f066413681930e1a4e6c451811d105a4dec0ac4081832a061c9c088a3105a05643888199023a065438684c7010213e41d38a570bde065c2d586eb015d02060cc819502b2131c03f811d0e1a078404081750176065c077818706924e0434088a304a21f3428981ff05ce0bac2a140ef8176065c0cc807f023a0564263819503c202040ba816b02be06bc136921f01dd06be0f0811d26f620cc3e99253055a0cbc9b2834f293e086a05dc07f0176057e1a280dda6ca064a05dc19902b2065437585ab00fe047426381e1010205d438680bb24a61f2c3e8887f10621cf49a881870ada077a040c3af0cfa020205dc0a9055a02ec0c391c5065e018a05dc07f015207840cc819502b2131c08e870d27021a0445182510f9a144c0ff82e70e224e4a057c4c700fe0474386864b0d1e081c0c3939b069602bc39e88a1114e21fc3d082ad035e055c12c408f80fe05640cc935103be0c1c05d856b032a1f3418481e1105a047438684c7129e023c27c8175032e0e9c449401380fe0c1c0cc851b0026057408e870d049213dc06e819304661d940578579032903761d3833b0d2e057c47c87e10f9a15e4184819503c20ebc06e817484930cec4159163048f23e40af424182d6487a113c0bf06a201fc0bd81930af206542b685cd03bd089606c81048443079c1aa420b87b2012a0ddc2b1059d03661ac805703761dcc06c8293163d06ee02b83592a8a006c2a5827681b309ec06c40bfa6fe15dc05f41b9820a00a41b940bf83b61c3c3b08695190215b48d180bf029506761628238817b51c417240b984420d140c981bb090e06e2059cd0b1f0a05bc819404791120412022c045008e27a42ed896481471b541b981f5017a076a014c32f005202cc1058057016600a40cd815d008206dc0e840418146426a014c32f00ae0d640018225210206dc8408029008255143df40b3816646dc00140b386b202cc6a282a900ae06743a680b91b522ea2059c00306b249bc1b1822700a213648dc80b2829727c49fe814a844f129c39c86ef044e2d4c155423f83b616740048d6883b716749d1418f831e15740ed423d8b3a05440e182fd29e508ee4f0954f138d07f617e832f020907de67a841482cb1af40b286ba83a7156c2ac81d283df0d24118408f8b56023a0f2c57f0362040c2c641bd813210b20d6c35901ed069e0b5834f012d029e0538198800f0c5c00340a780fe064c0ca80a702e90676188814a82d715b438782090e1e05ac0de8003069e1b6c928819c82d706b40b5870f0a3614545ac419d8e2e4d7436d8323225a3fcc0ce81a7212e524479a41bd8e2e1c3c29d41ad8eba05ac3878717035a000c08e81351fc906b638781ad068a4d940de41ad8db615e40b5870f0e2e146c0d69471065e4944abf811d0f560e547f941ad8eba1c3c001810482d71c5c0b58715035a07f438781e526ca07dc0f78829033107be1a78b3d065e0014648814106d2041201bc03729f5029e0f7867f014d08e617e8104846f048c9e587ce8247048c657423582f60abc03f408b802e022ca9340c187320eb2009c013018108c60098caa81eb004c07a40bb802602ea117c013062508ae00983dc8453004c16c41ff802607fa112c0131409078e00981e28447004c23f4221802628a210fc01304b908660098556842f004c11d42158026127a109c013117d083e0098a26841b004c541420b802633020e3c013038d081e0098484840b004c12b420380262cc20fec01316cd07de0098b0283e3004c5d741ed802630da0f2c0131975077e0098cd083bb004c5e541db802632720ebc01316e107460098cd8839f004c56b41cd80262e420e5c01317a907260098ca4837b004c58e41bb80262c2a0dcc01315f506d60098b20835b004c658419f802632f20cdc01317e906660098cb6832f004c66f4195802631a20c9c0131631063e0098c3a830f004c67c418580262b120bdc01317d905d60098cea82db004c2b3416b80262a6a0b4c013154905860098a6482bf004c55e4159802632520a9c01318e9013e0098bbc805b013c2a682e30652103420782b90059030e56c8449146502d606180b482870e34648413b827605f464d4141865e001a055c059015504f6aa7953b0b5104ee759816b1d61045e02c8116827339140d08e50824704ec7a981871ca104560098a5a8207040c009c5cf0025043e0a182d2821b0aec0fa41018f8e0bda047c4c70dd605b201ec08f0079029608e84f9035e0e9c0528c1e81cb039453b85a881d71aeca0a82908187030cb1184392279033e346827280bf053c481805e818f)))) (q (q (ReplayFast.packedGroup 6 0x35040f94063803e069cad9854b000602a423d857900ae4d1491883bd00c61d741a8801b0756051c0f581971afd018e00f857900ce08249a280572a76152c23d87f912d602e201fd37f0411005e03a801d06b6082c00e834d007e4fc41ad941d002e0d7c06c81a7268a48c415881e702e2316c0a4831b0c961944121928b0452006c025819700c617bc1f283830181018e38c85e11b41012e4208173174d00fe00e835b06be06ea00bc01d06b60d7c03a80170e722acc9dc81da802f00741ad806300ea012c1a6941d25aa17c4047871d06be03640d382b102424ee4aa68183045a0f940b883470afa047c62d8149160200fc37a87110c8a06bc2e480171a0e03dc00d89b7012e28ac050817d027204fc04a4097853219c408a88cb023a18ec54b408f803a0d6c1058075aabe00741ad8d80803b07f4056830d003a00a40829039025a4d94aa1401d895a0cbc00e80750209007605a80ad095a069c04780e901b604ec0f480970bba1c642f08b3d003a15f205ac0ad095a0cbc02340ada6ca0f64186808f0ad248ac05680572a8655141978244815b0c341ec808f065e02b4982801b1d2a062c89740ad83820dc2047d365034e023c0da8345039901f60068033005901d6006825f06be2cf2019c5a92a22057a017c59f07b200bcac686e480330c5cad9801906ae0b4a017c56900ea00cc18b95b32a32553c2cd859f07b2534c1618d41059606b405683b501a60a5409789a50afe00bc0c08a0f2c1e1c8c4a88f01263642341e6857113421e0c2ae807c815b167c08d407985360bdc12587d920a2313482640338b3e0f6400d82770066282203ad54f0b3e0f64ac6805d83b21b92019c3d909624c143a4400b80ba01d416380ad0ad213b402d8551016a046c03c80c312961d2437283b5058653e40fc82cb09320604097858b0016414c84e90f300664222061c0e527d502d61f18d3c80eb0174276807500ba13b42b593e5027a26e203ac05d0ad64f942b4807514ee4b444dc40ad80e2050203ac07100f215a42b5807480ef00341b940758a7201d49f288c080eb046c9d38d2280e315a42b6856b0b3e16742cc805d00e254ecaaf8cef2a1e01d405a91e900ee015c1078c330be202b4698831717ad02b60c780ad038e3522056c675040a11143828751114a228c431885116da4a3c20b81ec80ef01c4a87955f00ba16642ce859f00ee1ce41b48c3280ef167c2ce859900e2543caaf80b528a60fac063407580e2543caaf805d0b3216742cf80b500ae56cc1ce83eb186501c60e081bf00ae01c405685990b3a167c2b4856d0ad64f2403b805305fa056c0fa87390ca2192496c890502e226342e1407180ba16642ce859f0ad215b42b5807100ae01d407b93c900ee47a41f58aa718361a740ac84f1040a054a03bd3c900ee0cac13293cb25b2164405a40778096078c0fb823680eb01d403b80710b3a15a42b593c905fa032c1e1815b25b2170c1ad81bc815b0b5c1be815a80bb01742cf8599046e164402b822280bb16742cf85992abe543c006808d00ba02d2047c34b0692073a02dc15514f626e200fc56d004a000c0d3801f0a96153c135805b0186003400f85792abe0d7c09b80ad011e057c30b82cc826f030c1a8801f034e05ec0ba813704b9030e0128209003e15dc915800d0a9615e4135817b020a0dc4136953b03be34c410c831480b702a404284a70e1e016cad080c2803f15e42bb826b043e09bc00f8104843f009405482090eba0d44210821f034109be2bb947104de2d941af85c284df00342bc826f278a0d7c13683792c7909be0128084834358747f99043278a068479a426d86d2097a135c577004a14ea0bec87302e6405481082df1f4d0406108810082e30ca41ad832682df50941fe412786be0d6c090410b8b62009201ec06d024e0712018c10b0061004601e816f002104ee4e6815e806300c40be81710276470c80142698e560152133cae702bd09962e8801a84c30a64196828e81f703ec9f692768027252400940b98d3602e20b2c1650025039e0738012800f001c00941418282004a0a1c1430025017e34d805e81d703ac00940a7814e004a12fc3ed002501e603c8012800b0014009425d8882004a01cc039002504260848012824b0494009405d80ba004a012c02500250236046801284b357b4009409b8136004a01ac035002500ae0158012803f007c009403b8076004a071c0e30025094e129801284af0e8c00940cf819e004a128c473002502be0578012801b0034009424d9a6a004a005c00b0025023e0478012849335640094247857a004a120c49d002508d62418012810b0214009423388c2004a114cc910025089e34d8d0081fb03f40094037806e004a112c46f0025088e42a801284370adc00940818102004a0f4c69b03d108564418012840f132c00941ffa476004a0f0d5ad0025077e1ff801283a71a6c9c441afa576004a0d5d2bd002506668f08012813b027400941978d3618a20cac6130025064e3088012830f1a34009417b8d12004a0bac667002505ae331801282bf1af40094159956e451a077c1d3042903761af81db0e69017e0a8805e80231ffc00840bb8b3e02b203fc2c500fd007e2b6801e815f003467140a7856e13b2047c00d0a7d020600689e280ff067406c8ce2805b08941ba4013802615d40ca8081030e) (ReplayFast.packedGroup 6 0xd52002c64b0002001418e8142800b0014004c01907f9001600280190c960004004835b001a0bf404080370146043a004c0090002086a004c001268a09b404d400580320004006800903623cac01580030452097c23d80050086048410482650246040c0b6822f0b1e007c0d5917f009100ae0048001001a192c322819880130004006864b0c8a006402380eb001208a200cc03f009e534c5d480190002013c092802700a200ac13d82870506091c0b6402b800200ac1aa4051a9a62d94027c017003205240d2811f29a600042e1801f00020d5404a816c809308c43d780488033000400c814900ae0134111859080330064022c00102810066a698019008a50943c88001003e0d5410385be808b009c02294a1008e0004055857d04a603ba023c00101090116a6980ab1a5e03ba013c001003d0066000801903c2009c020c00104b1009e000801f1b35006600c80ef29a6045a00cc0010015003e68580b302ee06247a640018002003c2b483d9008201142c5804703e61b94aa28083284a009c0a588570032041c982843b00da2aaa023c001001e01142c594f900810116020955f008254fc000804107b2003c00b80572b6630cc0478070808300042b483d900b64f240208ce71ab6048a020c001007f0f6402d80a9037e03ec038402780020f64669800f8002167c0008119005e016a004c31d10f1000600480030002009c007812724620d4401f8579278a089c5fb854b02064552000c00f001200040d3822f0035000600d8009001e069c1048027008215e4024953f124603d40008161090e015c0d39231044e011408e857703b901164d58fcc8003003c0d380f50002085a020c00f004e02a4127802c801f0024001800e807b02a40a28120801f009c00b800900360824117823101ea19d4642800f009d00b6082882f0b85009e0048003005a02a401381450a96044a013c0270e92002400140278012000c02d81f32aca4c12004c0090082009c01e805902060104004805a804f01040138051017e01141ad850907860b0c02f403d804e0b140048041004e24ac2848b65005348c41ad803d03b6014a004c041004e0024918934505fa0d6c02b823f014602fc0ce80bd270e1ce401e857d1612335c16985c50b9205b42e19425011610a2004c04100aa534c5b2802700820154a69854700ca018438782fd03720d5412d87130aaa1c440c6857d059600a438e942501be11d4142826713c2282c134812f02da011c00481b701ee245c51080791cbd0196197802680ab01041fe8b8f123e00240b640458e1e01d2020c157004e0cac02a8337062e0b14085804103a2067c0c2819b039a06dc0d4829680830114013805506b60d5c18b82c52456274401481570e3a19d403281b71f7a41bc7b180f70082084417b855918da1f52032c1c9039649ac0b44055803a0bf405f80270052011405182c506e60b4c05e823f01e24dd406486f9022a073433a9199040501160138045062e0072022d4f9004e0b0c014804500aa018e9bf93870e7203e468695b30f2e12640b19515162202442be954b08d60a3202ad4f926fe009c01482c32abe1802022c2c5004f009c17e802c804f01140a4934500ca018c088802703f64e1c388805480cb1bc4387838080c7011437880630e260e02031c0450636052402b801704720d5407f8c5b25160bf4a6981db0afa113c200849904b6006c4c18bf7136e084c07a849302fa028409f8acb027101160998017008a006c10980f504624e74453876f00d2144c0f240458aee042a004c045002200fc23d8063001a0022031c2fd015201142a5801108f600b401480b700be09a45e8405f82de2d92004c25302be15f43978009005901160088045010a00fc129807f0af901162a5803f08f6017c022804783aa000c195832f00ca19bc1aa938526ea15f437c81cb03ae057462c87e10fca20b43d081c9098e0292022c05f000600a42a580110aaa00fc03182fd092a06dc38e847b12664e1c07b891702ba06340238211212e01140d14063865e017e2a5801100950126024820c809700b4174811280930cb40f8404799da534c079401180c6015c201803f08f64d14008835b06be15f42a581ab008e506c0a48c5b02ce026433584470252012c00d404786be0d6c00b934503b6088403482cd0d32082400d8073045e08c41c5851b0a3e0fec178401180c600442a58003007a011a008c2fd00c64f2400b80a924624d140ed8403007e11ec2be854b04a600f403284951602070c0958011021a4e1c2e1873900be0b4c8eb94252bc5004617e871d002e015c8bc82cd056a0accae980110d3204a400a807300910046131821d1a3e004423b8475064219ac0e940118632357413080110535018e23d806300ce4e14104406788f6018c9c2847b007e15d400b806706aa0254243822b176102560ba81fe80cf018c03392310a960414054814506be07140664067a70a000a031c23f047a054404f9345246235a4070842501ae02a412a82cd056a0acc39980150252012201fc577003e019c031803e811f1134606951680c7007c243806309aa151c2a786d90da6019c23d857912224cdc8d893c50b8603744ed81a080eb02a408680d480c7042c00f80670af2000c09a80630412121c0db89db212e015c9a2889f03420c6c6d54063834e000c2a580630e92)) (q (ReplayFast.packedGroup 4 0x1e2768005001203e4003800f1a82343402e400f803a001e002800901f2003c0038d0c801f00240028001000e35041aa8235005e09440af80ed0b1605340494007800a00040034009800a00bc2b486e5000200340029583006601f401d8076800b004400480190002001410d80a710f100160008009004a003c002801502ea0b14120401580020024012800f002a0bf41628109005205b44954015801e0d6c00c83fd002300040048025001a00140089425003202a417e954d03220d540c3809d00260c7403789410326057a008c00127960384a86817501c6021c01c8257048100260078009000600641ec81228013002400780030b3e0004006800f02be543401193cb06ca006404686f505a60f6437091888013003c00c8001001a0024a128011002a15fc0af858b003625c47a4856909b226bc3c880ab06ae1c0c4e8821100620b2407280fc80370f6400ac003001d00460048019198d003e00c80110e6e00149b88001001a003c1af82d1059a0acc013802b06aa061c0b2859f01764d14119816b0029003e000801f001e0f6400d400f802200149b8801901a2003c0f780f4803700640088737007a00b2008c00526e20064000942500964f2ca8681750042021c99b8039003603d411883490056003c1ec8b8f00222c52015c001044a) (q (ReplayFast.packedGroup 3 0x14ad985510a960004006816301f201ac19f814f009a057c9fa80e70189001e0008045001e08d4002800901f2343424c8355002635040c3845b02d647644e3825b02c601eca6995b30f2e001c042854b0a9e0bf405782c5049a01842be8063067a1c4422782691ac207ec4d282010022236414e87c10f0a02c41ea8e1703661f22008c9c700223c3c5fd8a0d03023bcc7d68131159500464d2800102fe1f043c280b107aa1f240d98ec302623bd2007c0070002003c0424009800e00040428009001f0bf40844009800e0004042871d000a01142a5823505fa00d405782c5245615f44e882532b0608ec469810102f1) (ReplayFast.packedGroup 2 0x402280170003000400f80070012000c002800105fa08540824009800608fc1b28001000a1e5c0868739032a1bd4aaf82d2800700140008009000654fc020800a801300140048083011256cc2a8854b12460004006801f17ae3394124800b03c608242ad84151a62093406783548013)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33015 : (runProg 6 (evenMask 217) (s33015,get4 s33015 0) p33015).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1.H1 := by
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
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
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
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
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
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
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4193 := (m.poolC true [22, 26] [1] 0 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 37] [1] 0 0 (by decide))
  have Z4323 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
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
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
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
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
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
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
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
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6165 := (m.poolC false [9, 63] [48] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6229 := (m.poolC false [10, 63] [48] 0 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6627 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h14 h15 h62 h64 h78 h86 h90 h91 h96 h106 h109 h111 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u79 := (R u15 Z705 15)
  have u26 := (R u90 Z1288 90)
  have u32 := (R u96 Z1606 96)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have good : Claims4 f s33015 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3671,Z7299,(R u1 Z4 1)⟩,⟨Z970,(R Z4686 u62 62),Z970,Z970⟩,⟨(R u117 Z1903 117),(R Z5666 u106 106),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2679,(R (R Z6670 u64 64) u128 128),Z2679,Z2679⟩⟩,⟨⟨(R u65 Z202 65),Z3837,(R (R Z7460 u64 64) u128 128),(R u65 Z202 65)⟩,⟨Z1166,(R Z5145 u86 86),Z1166,Z1166⟩,⟨Z2033,(R Z5774 u106 106),Z2033,Z2033⟩,⟨(R u53 Z2820 53),(R (R Z6838 u64 64) u128 128),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4248 u62 62),Z7736,(R u65 Z427 65)⟩,⟨(R u90 Z1436 90),Z5278,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u111 Z2222 111),Z5962,(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨(R u57 Z3003 57),(R (R Z6945 u64 64) u128 128),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u14 Z667 14),(R Z4508 u62 62),(R u14 Z667 14),(R u14 Z667 14)⟩,⟨(R u65 Z1698 65),(R Z5500 u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2465,Z6298,Z2465,Z2465⟩,⟨Z3373,Z7139,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3708,Z7348,(R u65 Z28 65)⟩,⟨(R u68 Z1010 68),Z4708,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1949,(R Z5691 u62 62),Z1949,Z1949⟩,⟨Z2713,Z6727,Z2713,Z2713⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),Z3882,Z7494,(R (R Z279 u78 78) u86 86)⟩,⟨(R u96 Z1213 96),(R Z5174 u86 86),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2059,Z5798,Z2059,Z2059⟩,⟨(R Z2881 u64 64),Z6870,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R Z4352 u91 91),Z7777,(R (R Z540 u79 79) u91 91)⟩,⟨(R Z1495 u125 125),(R Z5312 u62 62),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2256,Z6034,Z2256,Z2256⟩,⟨Z3072,Z7009,Z3072,Z3072⟩⟩,⟨⟨(R u15 Z716 15),(R Z4567 u106 106),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R Z1762 u106 106),Z5529,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2491,Z6394,Z2491,Z2491⟩,⟨Z3465,Z7180,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3758,Z7390,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1067 117),(R Z4732 u62 62),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1970,(R Z5714 u106 106),Z1970,Z1970⟩,⟨(R u117 Z2738 117),Z6759,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R Z333 u79 79),(R Z4161 u86 86),Z7613,(R Z333 u79 79)⟩,⟨(R u90 Z1325 90),(R (R Z5190 u62 62) u86 86),(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨Z2081,Z5839,Z2081,Z2081⟩,⟨(R u57 Z2917 57),Z6901,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4382 u106 106),(R (R Z7817 u64 64) u128 128),(R u68 Z574 68)⟩,⟨Z1568,(R (R Z5452 u62 62) u91 91),Z1568,Z1568⟩,⟨(R Z2292 u106 106),Z6154,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3203,Z7044,Z3203,Z3203⟩⟩,⟨⟨(R u96 Z804 96),Z4596,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1815,Z5552,Z1815,Z1815⟩,⟨Z2585,Z6474,Z2585,Z2585⟩,⟨Z3545,Z7218,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3792,Z7430,(R u68 Z162 68)⟩,⟨Z1135,(R Z5109 u86 86),Z1135,Z1135⟩,⟨(R u111 Z2005 111),Z5743,(R u111 Z2005 111),(R u111 Z2005 111)⟩,⟨(R u53 Z2763 53),Z6789,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4188 u86 86),(R (R Z7677 u64 64) u128 128),(R u68 Z371 68)⟩,⟨Z1358,Z5226,Z1358,Z1358⟩,⟨Z2151,Z5859,Z2151,Z2151⟩,⟨(R u121 Z2944 121),Z6922,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u109 Z645 109),(R Z4416 u62 62),(R u109 Z645 109),(R u109 Z645 109)⟩,⟨(R u96 Z1640 96),(R Z5476 u91 91),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u109 Z2377 109),(R (R Z6229 u64 64) u128 128),(R u109 Z2377 109),(R u109 Z2377 109)⟩,⟨(R (R Z3259 u125 125) u128 128),Z7078,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z917,Z4659,Z917,Z917⟩,⟨(R u68 Z1851 68),Z5576,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2647,Z6585,Z2647,Z2647⟩,⟨Z3593,Z7260,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3677,Z7303,(R u1 Z14 1)⟩,⟨(R u4 Z980 4),Z4691,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 (R u109 Z1911 109) 117),(R (R Z5670 u62 62) u106 106),(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨Z2684,(R (R Z6686 u64 64) u128 128),Z2684,Z2684⟩⟩,⟨⟨(R u65 Z212 65),Z3854,(R (R Z7467 u64 64) u128 128),(R u65 Z212 65)⟩,⟨Z1176,(R (R Z5151 u86 86) u106 106),Z1176,Z1176⟩,⟨Z2039,(R Z5778 u106 106),Z2039,Z2039⟩,⟨(R u117 Z2834 117),Z6844,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z436,(R Z4316 u91 91),Z7746,Z436⟩,⟨Z1448,Z5295,Z1448,Z1448⟩,⟨(R u111 Z2228 111),Z5978,(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨(R u57 Z3013 57),(R (R Z6970 u64 64) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u14 Z671 14),Z4520,(R u14 Z671 14),(R u14 Z671 14)⟩,⟨Z1717,(R (R Z5504 u62 62) u91 91),Z1717,Z1717⟩,⟨(R (R Z2475 u47 47) u64 64),Z6314,(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,⟨Z3420,Z7150,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3716,(R (R Z7361 u64 64) u128 128),(R u65 Z32 65)⟩,⟨(R u68 Z1016 68),(R Z4714 u62 62),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1955,Z5695,Z1955,Z1955⟩,⟨Z2717,Z6734,Z2717,Z2717⟩⟩,⟨⟨(R u15 Z290 15),Z3886,(R (R Z7530 u64 64) u128 128),(R u15 Z290 15)⟩,⟨(R u96 Z1228 96),(R Z5178 u86 86),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2066,Z5802,Z2066,Z2066⟩,⟨Z2892,Z6879,Z2892,Z2892⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R Z4356 u91 91),Z7787,(R (R Z545 u79 79) u91 91)⟩,⟨(R Z1499 u125 125),(R Z5425 u91 91),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2264,Z6062,Z2264,Z2264⟩,⟨(R Z3078 u64 64),(R (R Z7015 u64 64) u128 128),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R (R u15 Z728 15) u47 47),(R Z4572 u106 106),(R (R u15 Z728 15) u47 47),(R (R u15 Z728 15) u47 47)⟩,⟨Z1773,Z5537,Z1773,Z1773⟩,⟨(R Z2506 u128 128),Z6410,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3496,Z7184,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3762,Z7399,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1087,(R Z5067 u86 86),Z1087,Z1087⟩,⟨Z1974,Z5722,Z1974,Z1974⟩,⟨(R u117 Z2744 117),Z6766,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4166 u86 86),(R (R Z7629 u64 64) u128 128),(R u4 Z340 4)⟩,⟨(R u90 Z1330 90),(R Z5210 u91 91),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R u57 Z2091 57),Z5844,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z2927 57),Z6908,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z583 68),Z4393,Z7825,(R u68 Z583 68)⟩,⟨(R u15 Z1572 15),(R Z5458 u91 91),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R u111 (R u109 Z2323 109) 111),Z6170,(R u111 (R u109 Z2323 109) 111),(R u111 (R u109 Z2323 109) 111)⟩,⟨(R (R Z3207 u125 125) u128 128),Z7056,(R (R Z3207 u125 125) u128 128),(R (R Z3207 u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z840 65),Z4604,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1822 4),Z5556,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2602,Z6498,Z2602,Z2602⟩,⟨Z3550,(R (R Z7226 u64 64) u128 128),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3806,Z7438,(R u68 Z166 68)⟩,⟨Z1152,(R (R Z5128 u86 86) u106 106),Z1152,Z1152⟩,⟨Z2010,(R Z5748 u62 62),Z2010,Z2010⟩,⟨(R u117 Z2784 117),Z6808,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4196 u91 91),Z7688,(R u68 Z378 68)⟩,⟨Z1367,Z5231,Z1367,Z1367⟩,⟨Z2159,Z5863,Z2159,Z2159⟩,⟨(R u57 Z2949 57),Z6926,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u14 Z655 14),(R Z4474 u106 106),(R u14 Z655 14),(R u14 Z655 14)⟩,⟨(R u96 Z1649 96),(R Z5488 u91 91),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u111 (R u109 Z2428 109) 111),Z6246,(R u111 (R u109 Z2428 109) 111),(R u111 (R u109 Z2428 109) 111)⟩,⟨Z3331,Z7096,Z3331,Z3331⟩⟩,⟨⟨Z928,(R Z4667 u62 62),Z928,Z928⟩,⟨(R u68 Z1859 68),Z5580,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2661,Z6602,Z2661,Z2661⟩,⟨Z3613,Z7272,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3683,Z7321,(R u65 Z20 65)⟩,⟨(R u4 Z987 4),Z4696,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1924,Z5675,Z1924,Z1924⟩,⟨Z2697,(R (R Z6710 u64 64) u128 128),Z2697,Z2697⟩⟩,⟨⟨(R u65 Z219 65),Z3861,Z7475,(R u65 Z219 65)⟩,⟨Z1180,(R (R Z5156 u86 86) u106 106),Z1180,Z1180⟩,⟨Z2046,(R Z5782 u106 106),Z2046,Z2046⟩,⟨(R u117 Z2844 117),Z6851,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4326 u91 91),Z7755,(R (R Z488 u78 78) u106 106)⟩,⟨Z1471,Z5302,Z1471,Z1471⟩,⟨Z2239,Z5994,Z2239,Z2239⟩,⟨(R u121 Z3027 121),(R (R Z6981 u64 64) u128 128),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u14 Z677 14),(R Z4545 u62 62),(R u14 Z677 14),(R u14 Z677 14)⟩,⟨Z1729,(R (R Z5508 u62 62) u91 91),Z1729,Z1729⟩,⟨(R (R Z2479 u47 47) u64 64),Z6330,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3430,(R (R Z7162 u64 64) u128 128),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3722,Z7365,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 Z1036 53),(R Z4721 u62 62),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z1962,(R Z5700 u62 62),Z1962,Z1962⟩,⟨(R u53 Z2725 53),Z6739,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z304,(R Z4122 u86 86),(R (R Z7566 u64 64) u128 128),Z304⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z5182 u86 86),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2071,(R Z5809 u62 62),Z2071,Z2071⟩,⟨Z2901,Z6885,Z2901,Z2901⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4362 u62 62) u91 91),(R (R Z7796 u64 64) u128 128),(R u4 Z554 4)⟩,⟨(R u96 Z1530 96),(R (R Z5429 u62 62) u91 91),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2274,Z6106,Z2274,Z2274⟩,⟨(R Z3099 u128 128),Z7023,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z758,(R Z4579 u106 106),Z758,Z758⟩,⟨Z1787,Z5541,Z1787,Z1787⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6430,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3531,Z7193,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3778,Z7406,(R u4 Z152 4)⟩,⟨Z1097,(R (R Z5091 u86 86) u91 91),Z1097,Z1097⟩,⟨Z1978,Z5733,Z1978,Z1978⟩,⟨(R u117 Z2751 117),(R (R Z6778 u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4174 u86 86),(R (R Z7651 u64 64) u128 128),(R u4 Z347 4)⟩,⟨(R u90 Z1337 90),(R Z5216 u91 91),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u121 Z2125 121),(R Z5848 u62 62),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2932 121),Z6912,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z590 68),Z4400,Z7835,(R u68 Z590 68)⟩,⟨(R u96 Z1588 96),(R Z5463 u91 91),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u111 (R u109 Z2336 109) 111),Z6194,(R u111 (R u109 Z2336 109) 111),(R u111 (R u109 Z2336 109) 111)⟩,⟨(R (R Z3232 u47 47) u64 64),Z7064,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u65 Z851 65),(R Z4614 u62 62),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u4 Z1831 4),Z5568,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2611,Z6538,Z2611,Z2611⟩,⟨Z3578,(R (R Z7237 u64 64) u128 128),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3826,Z7444,(R u68 Z170 68)⟩,⟨Z1156,(R Z5134 u86 86),Z1156,Z1156⟩,⟨(R u111 Z2018 111),(R Z5754 u106 106),(R u111 Z2018 111),(R u111 Z2018 111)⟩,⟨Z2806,Z6820,Z2806,Z2806⟩⟩,⟨⟨(R u1 Z389 1),Z4228,(R (R Z7711 u64 64) u128 128),(R u1 Z389 1)⟩,⟨(R (R Z1415 u26 26) u32 32),(R Z5248 u106 106),(R (R Z1415 u26 26) u32 32),(R (R Z1415 u26 26) u32 32)⟩,⟨Z2198,Z5867,Z2198,Z2198⟩,⟨(R u121 (R u90 Z2976 90) 121),Z6933,(R u121 (R u90 Z2976 90) 121),(R u121 (R u90 Z2976 90) 121)⟩⟩,⟨⟨(R u14 Z659 14),Z4490,(R u14 Z659 14),(R u14 Z659 14)⟩,⟨(R (R u96 Z1656 96) u128 128),(R (R Z5492 u62 62) u91 91),(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨(R u111 Z2433 111),Z6258,(R u111 Z2433 111),(R u111 Z2433 111)⟩,⟨Z3339,(R (R Z7117 u64 64) u128 128),Z3339,Z3339⟩⟩,⟨⟨Z941,Z4674,Z941,Z941⟩,⟨(R u68 Z1864 68),(R Z5584 u62 62),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2666,Z6634,Z2666,Z2666⟩,⟨Z3637,(R (R Z7282 u64 64) u128 128),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3691,Z7334,(R u65 Z24 65)⟩,⟨(R u68 Z1002 68),(R Z4701 u62 62),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1942,Z5679,Z1942,Z1942⟩,⟨Z2706,Z6718,Z2706,Z2706⟩⟩,⟨⟨(R u14 Z248 14),Z3868,Z7484,(R u14 Z248 14)⟩,⟨Z1186,(R Z5162 u86 86),Z1186,Z1186⟩,⟨Z2053,(R (R Z5786 u62 62) u106 106),Z2053,Z2053⟩,⟨(R u117 Z2848 117),Z6861,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u15 Z505 15),(R Z4344 u91 91),(R (R Z7762 u64 64) u128 128),(R u15 Z505 15)⟩,⟨Z1479,(R Z5308 u62 62),Z1479,Z1479⟩,⟨Z2247,Z6014,Z2247,Z2247⟩,⟨(R u121 Z3039 121),Z7003,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u15 Z708 15),(R Z4554 u106 106),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨Z1744,Z5525,Z1744,Z1744⟩,⟨(R u111 Z2484 111),Z6350,(R u111 Z2484 111),(R u111 Z2484 111)⟩,⟨Z3456,Z7173,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3727,(R (R Z7382 u64 64) u128 128),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1043 53),Z4726,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1966,Z5706,Z1966,Z1966⟩,⟨(R u53 Z2732 53),Z6751,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R Z328 u79 79),(R Z4134 u86 86),(R (R Z7596 u64 64) u128 128),(R Z328 u79 79)⟩,⟨(R u121 Z1280 121),(R Z5186 u86 86),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2077,Z5813,Z2077,Z2077⟩,⟨Z2908,Z6892,Z2908,Z2908⟩⟩,⟨⟨(R u4 Z561 4),(R Z4368 u91 91),Z7804,(R u4 Z561 4)⟩,⟨Z1564,(R Z5447 u91 91),Z1564,Z1564⟩,⟨Z2287,Z6130,Z2287,Z2287⟩,⟨(R Z3103 u128 128),(R (R Z7036 u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z4583 u62 62) u106 106),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1805,(R Z5547 u106 106),Z1805,Z1805⟩,⟨Z2576,Z6450,Z2576,Z2576⟩,⟨Z3539,Z7197,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3786,Z7423,(R u4 Z158 4)⟩,⟨Z1102,(R (R Z5099 u86 86) u91 91),Z1102,Z1102⟩,⟨(R Z2001 u47 47),Z5737,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u53 Z2756 53),Z6783,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4181 u62 62) u86 86),Z7665,(R u68 Z361 68)⟩,⟨Z1343,(R Z5221 u91 91),Z1343,Z1343⟩,⟨Z2138,(R Z5852 u62 62),Z2138,Z2138⟩,⟨(R u121 Z2937 121),Z6918,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u15 (R u14 Z600 14) 15),Z4410,Z7844,(R u15 (R u14 Z600 14) 15)⟩,⟨(R u96 Z1634 96),(R (R Z5470 u91 91) u106 106),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R u14 Z2361 14),Z6213,(R u14 Z2361 14),(R u14 Z2361 14)⟩,⟨(R Z3237 u47 47),Z7072,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R Z885 u26 26),Z4652,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u4 Z1837 4),Z5572,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2635,Z6550,Z2635,Z2635⟩,⟨Z3585,Z7251,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3830,(R (R Z7452 u64 64) u128 128),(R u68 Z174 68)⟩,⟨Z1161,(R Z5139 u86 86),Z1161,Z1161⟩,⟨Z2026,(R Z5769 u106 106),Z2026,Z2026⟩,⟨(R u53 Z2810 53),(R (R Z6828 u64 64) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u65 Z418 65),Z4242,Z7728,(R u65 Z418 65)⟩,⟨(R u96 (R u90 Z1431 90) 96),Z5264,(R u96 (R u90 Z1431 90) 96),(R u96 (R u90 Z1431 90) 96)⟩,⟨(R Z2215 u47 47),(R Z5871 u62 62),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z2999,Z6938,Z2999,Z2999⟩⟩,⟨⟨(R u14 Z663 14),Z4502,(R u14 Z663 14),(R u14 Z663 14)⟩,⟨(R u1 Z1663 1),(R Z5496 u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u111 (R u109 Z2441 109) 111),Z6278,(R u111 (R u109 Z2441 109) 111),(R u111 (R u109 Z2441 109) 111)⟩,⟨Z3353,(R (R Z7127 u64 64) u128 128),Z3353,Z3353⟩⟩,⟨⟨Z966,Z4680,Z966,Z966⟩,⟨(R u53 Z1881 53),(R Z5661 u62 62),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨Z2670,(R (R Z6650 u64 64) u128 128),Z2670,Z2670⟩,⟨Z3647,Z7295,Z3647,Z3647⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3672,Z7300,(R u1 Z5 1)⟩,⟨(R u4 Z973 4),(R Z4688 u62 62),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 (R u109 Z1905 109) 117),(R Z5667 u106 106),(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨Z2680,Z6674,Z2680,Z2680⟩⟩,⟨⟨(R u65 Z206 65),Z3839,Z7462,(R u65 Z206 65)⟩,⟨Z1169,(R (R Z5146 u62 62) u86 86),Z1169,Z1169⟩,⟨Z2034,(R Z5775 u106 106),Z2034,Z2034⟩,⟨(R u53 Z2821 53),Z6839,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z428 65),Z4250,Z7737,(R u65 Z428 65)⟩,⟨(R u96 Z1438 96),(R Z5283 u62 62),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2224,Z5966,Z2224,Z2224⟩,⟨(R u57 Z3010 57),Z6946,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u14 Z668 14),Z4510,(R u14 Z668 14),(R u14 Z668 14)⟩,⟨(R u65 Z1700 65),(R (R Z5501 u62 62) u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2467,Z6302,Z2467,Z2467⟩,⟨Z3375,Z7140,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3710,(R (R Z7352 u64 64) u128 128),(R u65 Z29 65)⟩,⟨(R u68 Z1012 68),Z4710,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1950,Z5692,Z1950,Z1950⟩,⟨Z2714,(R (R Z6730 u64 64) u128 128),Z2714,Z2714⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),Z3883,(R (R Z7511 u64 64) u128 128),(R (R Z280 u78 78) u86 86)⟩,⟨(R u96 Z1216 96),(R Z5175 u86 86),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2062,Z5799,Z2062,Z2062⟩,⟨Z2882,(R (R Z6873 u64 64) u128 128),Z2882,Z2882⟩⟩,⟨⟨(R Z541 u79 79),(R Z4353 u91 91),(R (R Z7781 u64 64) u128 128),(R Z541 u79 79)⟩,⟨(R Z1496 u125 125),(R Z5420 u91 91),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2258,Z6038,Z2258,Z2258⟩,⟨(R Z3073 u64 64),Z7010,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u15 Z717 15),(R Z4568 u106 106),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R Z1763 u106 106),(R Z5530 u62 62),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2493,(R (R Z6398 u64 64) u128 128),Z2493,Z2493⟩,⟨Z3467,Z7181,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3759,(R (R Z7391 u64 64) u128 128),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1069 117),(R Z5059 u86 86),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1971,(R (R Z5715 u62 62) u106 106),Z1971,Z1971⟩,⟨(R u117 Z2740 117),Z6760,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z334,(R Z4162 u86 86),(R (R Z7617 u64 64) u128 128),Z334⟩,⟨(R u90 Z1326 90),(R Z5191 u86 86),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2082,(R Z5841 u62 62),Z2082,Z2082⟩,⟨(R u57 Z2920 57),Z6902,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4384 u106 106),Z7819,(R u68 Z577 68)⟩,⟨(R u15 Z1569 15),(R Z5453 u91 91),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2293,Z6162,Z2293,Z2293⟩,⟨Z3204,Z7048,Z3204,Z3204⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z4599,(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨Z1816,Z5553,Z1816,Z1816⟩,⟨Z2598,Z6486,Z2598,Z2598⟩,⟨Z3546,Z7219,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3799,Z7432,(R u68 Z163 68)⟩,⟨Z1137,(R Z5112 u86 86),Z1137,Z1137⟩,⟨Z2007,Z5744,Z2007,Z2007⟩,⟨(R u117 Z2780 117),Z6791,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4193 u91 91),(R (R Z7681 u64 64) u128 128),(R u68 Z372 68)⟩,⟨Z1363,Z5228,Z1363,Z1363⟩,⟨Z2154,(R Z5860 u62 62),Z2154,Z2154⟩,⟨(R (R u121 Z2945 121) u125 125),Z6923,(R (R u121 Z2945 121) u125 125),(R (R u121 Z2945 121) u125 125)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4418,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u96 Z1643 96),(R Z5477 u91 91),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u109 Z2382 109),(R (R Z6230 u64 64) u128 128),(R u109 Z2382 109),(R u109 Z2382 109)⟩,⟨Z3317,(R (R Z7081 u64 64) u128 128),Z3317,Z3317⟩⟩,⟨⟨Z922,Z4664,Z922,Z922⟩,⟨(R u68 Z1853 68),Z5577,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2649,Z6594,Z2649,Z2649⟩,⟨Z3594,Z7261,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3679,(R (R Z7306 u64 64) u128 128),(R u1 Z15 1)⟩,⟨(R u4 Z982 4),Z4692,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1913 117),(R Z5671 u106 106),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2692,Z6694,Z2692,Z2692⟩⟩,⟨⟨(R u65 Z213 65),Z3858,Z7468,(R u65 Z213 65)⟩,⟨Z1177,(R (R Z5153 u86 86) u106 106),Z1177,Z1177⟩,⟨Z2042,(R Z5779 u106 106),Z2042,Z2042⟩,⟨(R u117 Z2835 117),Z6846,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z440,(R Z4321 u91 91),(R (R Z7747 u64 64) u128 128),Z440⟩,⟨Z1450,(R Z5296 u62 62),Z1450,Z1450⟩,⟨(R u111 Z2232 111),Z5986,(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨(R u57 Z3014 57),Z6973,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u14 Z672 14),Z4528,(R u14 Z672 14),(R u14 Z672 14)⟩,⟨Z1718,(R Z5505 u91 91),Z1718,Z1718⟩,⟨(R Z2476 u47 47),Z6318,(R Z2476 u47 47),(R Z2476 u47 47)⟩,⟨Z3424,(R (R Z7151 u64 64) u128 128),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3718,Z7362,(R u65 Z33 65)⟩,⟨Z1023,(R Z4716 u62 62),Z1023,Z1023⟩,⟨Z1957,Z5697,Z1957,Z1957⟩,⟨Z2718,Z6736,Z2718,Z2718⟩⟩,⟨⟨(R u15 Z295 15),(R Z3914 u91 91),Z7535,(R u15 Z295 15)⟩,⟨(R Z1231 u86 86),(R Z5179 u86 86),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨Z2067,(R Z5805 u62 62),Z2067,Z2067⟩,⟨Z2895,(R (R Z6880 u64 64) u128 128),Z2895,Z2895⟩⟩,⟨⟨Z546,(R Z4358 u91 91),Z7789,Z546⟩,⟨Z1500,(R Z5426 u91 91),Z1500,Z1500⟩,⟨Z2266,Z6078,Z2266,Z2266⟩,⟨Z3086,Z7017,Z3086,Z3086⟩⟩,⟨⟨(R (R u15 Z729 15) u47 47),(R Z4574 u106 106),(R (R u15 Z729 15) u47 47),(R (R u15 Z729 15) u47 47)⟩,⟨Z1776,Z5538,Z1776,Z1776⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6414,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3505,(R (R Z7187 u64 64) u128 128),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3763,Z7400,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1088,(R Z5070 u86 86),Z1088,Z1088⟩,⟨Z1975,(R Z5723 u62 62),Z1975,Z1975⟩,⟨(R u117 Z2745 117),Z6769,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4169 u86 86),Z7639,(R u4 Z341 4)⟩,⟨(R u90 Z1331 90),(R (R Z5212 u91 91) u106 106),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R u57 Z2093 57),(R Z5845 u62 62),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z2928 57),Z6909,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z586 68),Z4395,(R (R Z7826 u64 64) u128 128),(R u68 Z586 68)⟩,⟨(R u15 Z1573 15),(R Z5460 u91 91),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R u111 (R u109 Z2325 109) 111),Z6174,(R u111 (R u109 Z2325 109) 111),(R u111 (R u109 Z2325 109) 111)⟩,⟨(R (R Z3208 u125 125) u128 128),Z7058,(R (R Z3208 u125 125) u128 128),(R (R Z3208 u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z843 65),Z4608,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u4 Z1825 4),(R Z5557 u62 62),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2607,Z6514,Z2607,Z2607⟩,⟨Z3574,Z7229,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3808,Z7439,(R u68 Z167 68)⟩,⟨Z1153,(R Z5129 u86 86),Z1153,Z1153⟩,⟨(R u111 Z2011 111),(R Z5750 u62 62),(R u111 Z2011 111),(R u111 Z2011 111)⟩,⟨(R u117 Z2785 117),Z6809,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u68 Z379 68),Z4198,(R (R Z7696 u64 64) u128 128),(R u68 Z379 68)⟩,⟨Z1394,Z5232,Z1394,Z1394⟩,⟨Z2160,(R Z5864 u62 62),Z2160,Z2160⟩,⟨(R u57 Z2954 57),Z6927,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u14 Z656 14),(R Z4476 u106 106),(R u14 Z656 14),(R u14 Z656 14)⟩,⟨(R u96 Z1653 96),(R Z5489 u91 91),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u111 (R u109 Z2429 109) 111),Z6250,(R u111 (R u109 Z2429 109) 111),(R u111 (R u109 Z2429 109) 111)⟩,⟨Z3333,Z7098,Z3333,Z3333⟩⟩,⟨⟨Z930,(R Z4668 u62 62),Z930,Z930⟩,⟨(R u68 Z1860 68),Z5581,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2662,(R (R Z6626 u64 64) u128 128),Z2662,Z2662⟩,⟨Z3620,Z7273,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3684,Z7323,(R u65 Z21 65)⟩,⟨(R u4 Z989 4),Z4697,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1935,Z5676,Z1935,Z1935⟩,⟨Z2703,Z6713,Z2703,Z2703⟩⟩,⟨⟨Z225,Z3862,(R (R Z7478 u64 64) u128 128),Z225⟩,⟨Z1181,(R Z5158 u86 86),Z1181,Z1181⟩,⟨Z2047,(R Z5783 u106 106),Z2047,Z2047⟩,⟨(R u117 Z2845 117),Z6852,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z493,(R Z4328 u91 91),(R (R Z7758 u64 64) u128 128),Z493⟩,⟨Z1472,(R Z5305 u62 62),Z1472,Z1472⟩,⟨Z2242,Z6002,Z2242,Z2242⟩,⟨(R u121 Z3028 121),(R (R Z6991 u64 64) u128 128),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u14 Z678 14),(R Z4546 u62 62),(R u14 Z678 14),(R u14 Z678 14)⟩,⟨Z1734,Z5521,Z1734,Z1734⟩,⟨(R Z2480 u64 64),Z6334,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3451,(R (R Z7166 u64 64) u128 128),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3724,Z7366,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1038 53),(R Z4722 u62 62),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1963,(R Z5703 u62 62),Z1963,Z1963⟩,⟨(R u53 Z2726 53),Z6744,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z310,(R Z4124 u86 86),Z7576,Z310⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5183 u86 86),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2072,Z5810,Z2072,Z2072⟩,⟨Z2904,Z6886,Z2904,Z2904⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4363 u62 62) u91 91),Z7797,(R u4 Z555 4)⟩,⟨(R u90 Z1533 90),(R Z5430 u91 91),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2276,Z6110,Z2276,Z2276⟩,⟨(R Z3100 u128 128),(R (R Z7026 u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u15 (R u14 Z759 14) 15),(R Z4580 u106 106),(R u15 (R u14 Z759 14) 15),(R u15 (R u14 Z759 14) 15)⟩,⟨Z1789,(R Z5542 u106 106),Z1789,Z1789⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6434,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3533,Z7194,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3780,(R (R Z7410 u64 64) u128 128),(R u4 Z153 4)⟩,⟨Z1099,(R (R Z5095 u86 86) u91 91),Z1099,Z1099⟩,⟨Z1984,Z5734,Z1984,Z1984⟩,⟨(R (R u117 Z2752 117) u125 125),Z6780,(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4175 u86 86),(R (R Z7659 u64 64) u128 128),(R u4 Z351 4)⟩,⟨(R u90 Z1338 90),(R Z5218 u91 91),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R u121 (R u109 Z2126 109) 121),Z5849,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u121 Z2933 121),Z6913,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z592 68),Z4402,(R (R Z7836 u64 64) u128 128),(R u68 Z592 68)⟩,⟨Z1594,(R (R Z5464 u91 91) u106 106),Z1594,Z1594⟩,⟨(R (R u109 Z2346 109) u125 125),Z6198,(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨(R Z3233 u64 64),(R (R Z7067 u64 64) u128 128),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z859,(R Z4616 u62 62),Z859,Z859⟩,⟨(R u4 Z1833 4),Z5569,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2613,Z6542,Z2613,Z2613⟩,⟨Z3579,Z7243,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3827,Z7447,(R u68 Z171 68)⟩,⟨Z1157,(R Z5135 u86 86),Z1157,Z1157⟩,⟨(R u111 Z2020 111),(R Z5758 u106 106),(R u111 Z2020 111),(R u111 Z2020 111)⟩,⟨(R u53 Z2807 53),Z6821,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u1 Z392 1),Z4233,(R (R Z7717 u64 64) u128 128),(R u1 Z392 1)⟩,⟨(R Z1418 u26 26),Z5251,(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R Z2210 u47 47),(R Z5868 u62 62),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u121 Z2977 121),Z6934,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u14 Z660 14),Z4492,(R u14 Z660 14),(R u14 Z660 14)⟩,⟨(R (R u96 Z1657 96) u128 128),(R Z5493 u91 91),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R u111 Z2435 111),Z6266,(R u111 Z2435 111),(R u111 Z2435 111)⟩,⟨Z3341,Z7119,Z3341,Z3341⟩⟩,⟨⟨Z944,Z4676,Z944,Z944⟩,⟨Z1871,Z5585,Z1871,Z1871⟩,⟨Z2667,Z6638,Z2667,Z2667⟩,⟨Z3641,(R (R Z7286 u64 64) u128 128),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3692,Z7339,(R u65 Z25 65)⟩,⟨(R u68 Z1004 68),(R Z4702 u62 62),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1945,Z5687,Z1945,Z1945⟩,⟨Z2707,Z6719,Z2707,Z2707⟩⟩,⟨⟨Z251,Z3875,(R (R Z7485 u64 64) u128 128),Z251⟩,⟨(R Z1203 u32 32),(R (R Z5163 u62 62) u86 86),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2055,(R Z5787 u106 106),Z2055,Z2055⟩,⟨Z2859,(R (R Z6862 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨(R u15 Z506 15),(R Z4346 u91 91),Z7764,(R u15 Z506 15)⟩,⟨Z1481,Z5309,Z1481,Z1481⟩,⟨Z2248,Z6022,Z2248,Z2248⟩,⟨(R Z3050 u91 91),Z7004,(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨(R u15 Z710 15),(R Z4556 u106 106),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1750,Z5526,Z1750,Z1750⟩,⟨(R u111 Z2485 111),Z6362,(R u111 Z2485 111),(R u111 Z2485 111)⟩,⟨Z3458,Z7176,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3729,Z7383,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1062 117),Z4728,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1967,(R Z5707 u62 62),Z1967,Z1967⟩,⟨(R u53 Z2735 53),Z6752,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R Z329 u79 79),(R Z4136 u86 86),Z7600,(R Z329 u79 79)⟩,⟨(R u90 Z1315 90),(R Z5187 u86 86),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2078,(R Z5814 u62 62),Z2078,Z2078⟩,⟨(R Z2909 u128 128),Z6896,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u4 Z563 4),Z4376,(R (R Z7807 u64 64) u128 128),(R u4 Z563 4)⟩,⟨(R u15 Z1565 15),(R Z5448 u91 91),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R Z2289 u106 106),Z6142,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R Z3104 u128 128),Z7037,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u14 Z771 14),(R (R Z4584 u62 62) u106 106),(R u14 Z771 14),(R u14 Z771 14)⟩,⟨Z1808,(R Z5548 u106 106),Z1808,Z1808⟩,⟨Z2581,Z6462,Z2581,Z2581⟩,⟨Z3540,Z7198,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3787,Z7426,(R u68 Z159 68)⟩,⟨Z1129,(R (R (R Z5100 u62 62) u86 86) u91 91),Z1129,Z1129⟩,⟨(R Z2002 u47 47),Z5740,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u53 Z2757 53),Z6784,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4182 u62 62) u86 86),(R (R Z7666 u64 64) u128 128),(R u68 Z365 68)⟩,⟨Z1346,Z5223,Z1346,Z1346⟩,⟨Z2140,(R Z5855 u62 62),Z2140,Z2140⟩,⟨(R u121 Z2938 121),Z6919,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u15 (R u14 Z601 14) 15),Z4412,(R (R Z7845 u64 64) u128 128),(R u15 (R u14 Z601 14) 15)⟩,⟨(R u96 Z1635 96),(R (R (R Z5471 u62 62) u91 91) u106 106),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R u14 Z2363 14),Z6214,(R u14 Z2363 14),(R u14 Z2363 14)⟩,⟨(R u111 Z3254 111),Z7073,(R u111 Z3254 111),(R u111 Z3254 111)⟩⟩,⟨⟨Z887,Z4653,Z887,Z887⟩,⟨(R u4 Z1838 4),Z5573,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2639,Z6554,Z2639,Z2639⟩,⟨Z3586,Z7253,Z3586,Z3586⟩⟩⟩,⟨⟨⟨Z175,Z3832,Z7455,Z175⟩,⟨Z1163,(R Z5141 u86 86),Z1163,Z1163⟩,⟨Z2030,(R Z5770 u106 106),Z2030,Z2030⟩,⟨(R u53 Z2817 53),Z6830,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z421 65),Z4244,(R (R Z7729 u64 64) u128 128),(R u65 Z421 65)⟩,⟨(R u96 (R u90 Z1432 90) 96),(R Z5266 u62 62),(R u96 (R u90 Z1432 90) 96),(R u96 (R u90 Z1432 90) 96)⟩,⟨(R u111 Z2216 111),(R Z5872 u62 62),(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨(R u57 Z3000 57),Z6940,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u14 Z664 14),Z4504,(R u14 Z664 14),(R u14 Z664 14)⟩,⟨(R u65 Z1689 65),(R (R Z5497 u62 62) u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u111 Z2444 111),Z6286,(R u111 Z2444 111),(R u111 Z2444 111)⟩,⟨Z3355,Z7128,Z3355,Z3355⟩⟩,⟨⟨(R Z967 u91 91),Z4682,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u53 Z1883 53),Z5662,(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨Z2671,Z6654,Z2671,Z2671⟩,⟨Z3649,Z7296,Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3674,Z7301,(R u1 Z7 1)⟩,⟨(R u4 Z976 4),Z4689,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 Z1907 117),(R Z5668 u106 106),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2681,Z6682,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z207 65),Z3840,Z7463,(R u65 Z207 65)⟩,⟨Z1172,(R (R Z5148 u86 86) u106 106),Z1172,Z1172⟩,⟨Z2035,(R Z5776 u106 106),Z2035,Z2035⟩,⟨(R u53 Z2822 53),Z6840,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z430 65),Z4252,Z7739,(R u65 Z430 65)⟩,⟨(R u96 Z1439 96),Z5292,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2225,Z5970,Z2225,Z2225⟩,⟨(R u57 Z3011 57),(R (R Z6958 u64 64) u128 128),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u14 Z669 14),Z4512,(R u14 Z669 14),(R u14 Z669 14)⟩,⟨Z1706,(R Z5502 u91 91),Z1706,Z1706⟩,⟨Z2469,Z6306,Z2469,Z2469⟩,⟨Z3382,Z7141,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3712,Z7353,(R u65 Z30 65)⟩,⟨(R u68 Z1013 68),Z4712,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1952,Z5693,Z1952,Z1952⟩,⟨Z2715,Z6732,Z2715,Z2715⟩⟩,⟨⟨Z281,Z3884,Z7518,Z281⟩,⟨(R u96 Z1217 96),(R (R Z5176 u62 62) u86 86),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2064,(R Z5800 u62 62),Z2064,Z2064⟩,⟨(R Z2883 u64 64),Z6876,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4354 u91 91),Z7783,(R Z543 u91 91)⟩,⟨(R Z1497 u125 125),(R Z5422 u91 91),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2259,Z6042,Z2259,Z2259⟩,⟨(R Z3074 u64 64),Z7012,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u15 Z719 15),(R Z4569 u106 106),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R Z1764 u106 106),Z5531,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2495,Z6402,Z2495,Z2495⟩,⟨Z3491,Z7182,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3760,(R (R Z7394 u64 64) u128 128),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z1070 u86 86),(R Z5062 u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1972,(R Z5716 u106 106),Z1972,Z1972⟩,⟨(R u117 Z2741 117),(R (R Z6763 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4163 u86 86),Z7619,(R u4 Z335 4)⟩,⟨(R u90 Z1328 90),(R (R Z5192 u62 62) u86 86),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2083,Z5842,Z2083,Z2083⟩,⟨(R u57 Z2921 57),Z6905,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z580 68),Z4386,Z7821,(R u68 Z580 68)⟩,⟨(R u15 Z1570 15),(R Z5455 u91 91),(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨(R Z2294 u106 106),(R (R Z6165 u64 64) u128 128),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R (R Z3205 u125 125) u128 128),(R (R Z7052 u64 64) u128 128),(R (R Z3205 u125 125) u128 128),(R (R Z3205 u125 125) u128 128)⟩⟩,⟨⟨(R u1 Z814 1),Z4600,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1817,Z5554,Z1817,Z1817⟩,⟨Z2599,(R (R Z6490 u64 64) u128 128),Z2599,Z2599⟩,⟨Z3547,Z7220,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3801,(R (R Z7433 u64 64) u128 128),(R u68 Z164 68)⟩,⟨Z1146,(R (R Z5113 u62 62) u86 86),Z1146,Z1146⟩,⟨(R u111 Z2008 111),(R Z5745 u62 62),(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨(R u117 Z2781 117),(R (R Z6792 u64 64) u128 128),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4194 u91 91),(R (R Z7684 u64 64) u128 128),(R u68 Z373 68)⟩,⟨Z1364,Z5229,Z1364,Z1364⟩,⟨Z2157,Z5861,Z2157,Z2157⟩,⟨Z2946,Z6924,Z2946,Z2946⟩⟩,⟨⟨(R u14 Z653 14),Z4419,(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R u96 Z1644 96),(R Z5478 u91 91),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2388,Z6234,Z2388,Z2388⟩,⟨Z3319,(R (R Z7094 u64 64) u128 128),Z3319,Z3319⟩⟩,⟨⟨Z924,(R Z4665 u62 62),Z924,Z924⟩,⟨(R u68 Z1854 68),Z5578,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2659,(R (R Z6597 u64 64) u128 128),Z2659,Z2659⟩,⟨Z3595,(R (R Z7264 u64 64) u128 128),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3680,Z7311,(R u1 Z16 1)⟩,⟨(R u4 Z984 4),Z4693,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 (R u109 Z1914 109) 117),Z5673,(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨Z2693,(R (R Z6697 u64 64) u128 128),Z2693,Z2693⟩⟩,⟨⟨(R u65 Z214 65),Z3859,(R (R Z7473 u64 64) u128 128),(R u65 Z214 65)⟩,⟨Z1178,(R (R Z5154 u86 86) u106 106),Z1178,Z1178⟩,⟨Z2044,(R Z5780 u106 106),Z2044,Z2044⟩,⟨(R u117 Z2836 117),(R (R Z6847 u64 64) u128 128),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R Z464 u26 26),(R Z4323 u91 91),Z7750,(R Z464 u26 26)⟩,⟨Z1469,Z5297,Z1469,Z1469⟩,⟨(R u111 Z2233 111),Z5989,(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨(R u57 Z3015 57),Z6976,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u14 Z674 14),Z4533,(R u14 Z674 14),(R u14 Z674 14)⟩,⟨Z1723,(R (R Z5506 u62 62) u91 91),Z1723,Z1723⟩,⟨(R (R Z2477 u47 47) u64 64),Z6322,(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,⟨Z3427,(R (R Z7157 u64 64) u128 128),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3719,Z7363,(R u65 Z34 65)⟩,⟨(R u53 Z1027 53),Z4718,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1959,Z5698,Z1959,Z1959⟩,⟨(R u53 Z2721 53),Z6737,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u15 Z296 15),(R Z3966 u62 62),Z7541,(R u15 Z296 15)⟩,⟨Z1235,(R Z5180 u86 86),Z1235,Z1235⟩,⟨Z2068,Z5806,Z2068,Z2068⟩,⟨Z2897,(R (R Z6883 u64 64) u128 128),Z2897,Z2897⟩⟩,⟨⟨(R u4 Z548 4),(R Z4360 u91 91),(R (R Z7790 u64 64) u128 128),(R u4 Z548 4)⟩,⟨(R u14 Z1508 14),(R Z5427 u91 91),(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨Z2267,Z6094,Z2267,Z2267⟩,⟨Z3092,Z7020,Z3092,Z3092⟩⟩,⟨⟨(R (R u15 Z730 15) u47 47),(R Z4576 u106 106),(R (R u15 Z730 15) u47 47),(R (R u15 Z730 15) u47 47)⟩,⟨Z1779,Z5539,Z1779,Z1779⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6418,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3527,Z7190,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3775,Z7404,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1090,(R (R Z5071 u62 62) u86 86),Z1090,Z1090⟩,⟨Z1976,Z5724,Z1976,Z1976⟩,⟨(R u117 Z2747 117),Z6770,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4170 u86 86),(R (R Z7642 u64 64) u128 128),(R u4 Z345 4)⟩,⟨(R u90 Z1335 90),(R Z5213 u91 91),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u121 (R u109 Z2121 109) 121),Z5846,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R u57 Z2929 57),Z6910,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z587 68),Z4396,(R (R Z7829 u64 64) u128 128),(R u68 Z587 68)⟩,⟨(R u96 Z1581 96),(R Z5461 u91 91),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u109 Z2330 109),Z6186,(R u109 Z2330 109),(R u109 Z2330 109)⟩,⟨(R Z3209 u125 125),Z7059,(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩,⟨⟨(R u65 Z845 65),Z4610,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u4 Z1827 4),Z5566,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2608,(R (R Z6530 u64 64) u128 128),Z2608,Z2608⟩,⟨Z3575,Z7232,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3809,Z7440,(R u68 Z168 68)⟩,⟨Z1154,(R Z5131 u86 86),Z1154,Z1154⟩,⟨(R u111 Z2012 111),Z5751,(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨(R u117 Z2787 117),Z6813,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z384,Z4200,Z7701,Z384⟩,⟨Z1403,(R Z5233 u62 62),Z1403,Z1403⟩,⟨Z2162,Z5865,Z2162,Z2162⟩,⟨(R u121 Z2973 121),Z6928,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u14 Z657 14),Z4480,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R (R u96 Z1654 96) u128 128),(R Z5490 u91 91),(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨(R u111 (R u109 Z2430 109) 111),Z6253,(R u111 (R u109 Z2430 109) 111),(R u111 (R u109 Z2430 109) 111)⟩,⟨Z3335,Z7109,Z3335,Z3335⟩⟩,⟨⟨Z932,Z4672,Z932,Z932⟩,⟨(R u68 Z1862 68),(R Z5582 u62 62),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2663,(R (R Z6627 u64 64) u128 128),Z2663,Z2663⟩,⟨Z3632,(R (R Z7277 u64 64) u128 128),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3686,Z7327,(R u65 Z22 65)⟩,⟨(R u4 Z990 4),Z4698,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1937,Z5677,Z1937,Z1937⟩,⟨Z2704,Z6715,Z2704,Z2704⟩⟩,⟨⟨Z228,Z3863,Z7481,Z228⟩,⟨Z1182,(R Z5159 u86 86),Z1182,Z1182⟩,⟨Z2050,(R (R Z5784 u62 62) u106 106),Z2050,Z2050⟩,⟨(R u117 Z2846 117),(R (R Z6855 u64 64) u128 128),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u15 Z499 15),(R (R Z4330 u91 91) u106 106),Z7759,(R u15 Z499 15)⟩,⟨Z1473,Z5306,Z1473,Z1473⟩,⟨Z2243,Z6006,Z2243,Z2243⟩,⟨(R u121 Z3036 121),Z6992,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u15 Z706 15),(R Z4548 u62 62),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1735,(R Z5522 u106 106),Z1735,Z1735⟩,⟨(R u111 Z2481 111),Z6342,(R u111 Z2481 111),(R u111 Z2481 111)⟩,⟨Z3452,(R (R Z7169 u64 64) u128 128),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3725,Z7368,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1039 53),(R Z4723 u62 62),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z1964,Z5704,Z1964,Z1964⟩,⟨(R u53 Z2729 53),(R (R Z6747 u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z317,(R (R Z4130 u86 86) u91 91),(R (R Z7577 u64 64) u128 128),Z317⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5184 u86 86),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2073,Z5811,Z2073,Z2073⟩,⟨(R Z2906 u128 128),Z6888,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4364 u62 62) u91 91),Z7798,(R u4 Z557 4)⟩,⟨(R u96 (R u90 Z1539 90) 96),(R (R Z5444 u91 91) u106 106),(R u96 (R u90 Z1539 90) 96),(R u96 (R u90 Z1539 90) 96)⟩,⟨Z2278,Z6122,Z2278,Z2278⟩,⟨(R Z3101 u128 128),(R (R Z7030 u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u15 (R u14 Z760 14) 15),(R (R Z4581 u62 62) u106 106),(R u15 (R u14 Z760 14) 15),(R u15 (R u14 Z760 14) 15)⟩,⟨Z1790,(R Z5544 u106 106),Z1790,Z1790⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6442,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3536,Z7195,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3782,Z7412,(R u4 Z154 4)⟩,⟨Z1100,(R (R Z5096 u86 86) u91 91),Z1100,Z1100⟩,⟨Z1990,Z5735,Z1990,Z1990⟩,⟨Z2753,Z6781,Z2753,Z2753⟩⟩,⟨⟨(R u4 Z352 4),(R Z4178 u86 86),Z7660,(R u4 Z352 4)⟩,⟨(R u90 Z1339 90),(R Z5219 u91 91),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨(R u121 (R u109 Z2128 109) 121),(R Z5850 u62 62),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u121 Z2934 121),(R (R Z6916 u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z595,Z4406,(R (R Z7839 u64 64) u128 128),Z595⟩,⟨(R (R Z1605 u79 79) u91 91),(R (R Z5466 u91 91) u106 106),(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨Z2348,Z6206,Z2348,Z2348⟩,⟨(R (R Z3234 u47 47) u64 64),Z7070,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨Z864,Z4620,Z864,Z864⟩,⟨(R u4 Z1834 4),(R Z5570 u62 62),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2623,Z6546,Z2623,Z2623⟩,⟨Z3582,(R (R Z7247 u64 64) u128 128),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3828,Z7449,(R u68 Z172 68)⟩,⟨Z1158,(R (R Z5136 u62 62) u86 86),Z1158,Z1158⟩,⟨(R u111 Z2021 111),(R (R Z5759 u62 62) u106 106),(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R u53 Z2808 53),Z6823,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u1 Z395 1),Z4238,(R (R Z7722 u64 64) u128 128),(R u1 Z395 1)⟩,⟨(R Z1419 u32 32),(R Z5256 u62 62),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R Z2212 u47 47),(R Z5869 u62 62),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u121 (R u90 Z2979 90) 121),Z6935,(R u121 (R u90 Z2979 90) 121),(R u121 (R u90 Z2979 90) 121)⟩⟩,⟨⟨(R u14 Z661 14),Z4493,(R u14 Z661 14),(R u14 Z661 14)⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z5494 u91 91),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R u111 (R u109 Z2438 109) 111),Z6270,(R u111 (R u109 Z2438 109) 111),(R u111 (R u109 Z2438 109) 111)⟩,⟨Z3351,Z7123,Z3351,Z3351⟩⟩,⟨⟨Z956,Z4678,Z956,Z956⟩,⟨(R u53 Z1874 53),(R Z5586 u62 62),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2668,Z6646,Z2668,Z2668⟩,⟨Z3642,(R (R Z7289 u64 64) u128 128),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3696,(R (R Z7342 u64 64) u128 128),(R u65 Z26 65)⟩,⟨(R u68 Z1006 68),(R Z4704 u62 62),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1946,Z5689,Z1946,Z1946⟩,⟨Z2709,Z6722,Z2709,Z2709⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),Z3880,(R (R Z7488 u64 64) u128 128),(R (R Z275 u78 78) u86 86)⟩,⟨(R Z1207 u32 32),(R Z5172 u86 86),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2056,(R (R Z5788 u62 62) u106 106),Z2056,Z2056⟩,⟨Z2878,(R (R Z6868 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R u15 Z512 15),(R Z4348 u91 91),(R (R Z7765 u64 64) u128 128),(R u15 Z512 15)⟩,⟨Z1485,(R Z5310 u62 62),Z1485,Z1485⟩,⟨Z2253,(R (R Z6026 u64 64) u128 128),Z2253,Z2253⟩,⟨Z3052,Z7005,Z3052,Z3052⟩⟩,⟨⟨(R u15 Z711 15),(R Z4562 u106 106),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R Z1760 u106 106),Z5527,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u111 Z2487 111),Z6370,(R u111 Z2487 111),(R u111 Z2487 111)⟩,⟨Z3460,Z7177,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3730,Z7384,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1064 117),(R Z4729 u62 62),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1968,(R Z5708 u106 106),Z1968,Z1968⟩,⟨(R u53 Z2736 53),Z6755,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z330,(R Z4142 u86 86),Z7601,Z330⟩,⟨(R u90 Z1319 90),(R (R Z5188 u62 62) u86 86),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2079,(R Z5816 u62 62),Z2079,Z2079⟩,⟨(R Z2910 u128 128),Z6897,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u4 Z564 4),Z4378,(R (R Z7811 u64 64) u128 128),(R u4 Z564 4)⟩,⟨Z1566,(R Z5450 u91 91),Z1566,Z1566⟩,⟨(R Z2290 u106 106),Z6146,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7038,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u14 Z773 14),(R Z4586 u106 106),(R u14 Z773 14),(R u14 Z773 14)⟩,⟨Z1813,(R (R Z5549 u62 62) u106 106),Z1813,Z1813⟩,⟨Z2582,Z6466,Z2582,Z2582⟩,⟨Z3542,(R (R Z7201 u64 64) u128 128),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3789,Z7428,(R u68 Z160 68)⟩,⟨Z1132,(R Z5104 u86 86),Z1132,Z1132⟩,⟨(R Z2003 u47 47),(R Z5741 u62 62),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u53 Z2759 53),Z6786,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4184 u62 62) u86 86),Z7671,(R u68 Z366 68)⟩,⟨Z1347,Z5224,Z1347,Z1347⟩,⟨Z2147,Z5856,Z2147,Z2147⟩,⟨(R u121 Z2942 121),Z6920,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u15 (R u14 Z602 14) 15),(R Z4413 u62 62),(R (R Z7848 u64 64) u128 128),(R u15 (R u14 Z602 14) 15)⟩,⟨(R u96 Z1637 96),(R Z5474 u91 91),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u14 Z2366 14),Z6218,(R u14 Z2366 14),(R u14 Z2366 14)⟩,⟨(R u111 Z3256 111),Z7076,(R u111 Z3256 111),(R u111 Z3256 111)⟩⟩,⟨⟨(R u90 Z899 90),Z4656,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1839,Z5574,Z1839,Z1839⟩,⟨Z2644,(R (R Z6566 u64 64) u128 128),Z2644,Z2644⟩,⟨Z3589,(R (R Z7256 u64 64) u128 128),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3833,Z7456,(R u1 Z176 1)⟩,⟨Z1164,(R Z5142 u86 86),Z1164,Z1164⟩,⟨Z2031,(R (R Z5772 u62 62) u106 106),Z2031,Z2031⟩,⟨(R u53 Z2818 53),Z6834,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4245 u62 62),(R (R Z7732 u64 64) u128 128),(R u65 Z422 65)⟩,⟨(R u96 (R u90 Z1433 90) 96),(R Z5270 u106 106),(R u96 (R u90 Z1433 90) 96),(R u96 (R u90 Z1433 90) 96)⟩,⟨(R u111 Z2220 111),Z5954,(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨(R u57 Z3001 57),Z6941,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u14 Z665 14),(R Z4505 u62 62),(R u14 Z665 14),(R u14 Z665 14)⟩,⟨(R u65 Z1692 65),(R Z5498 u91 91),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u111 (R Z2452 u79 79) 111),(R (R Z6290 u64 64) u128 128),(R u111 (R Z2452 u79 79) 111),(R u111 (R Z2452 u79 79) 111)⟩,⟨Z3357,Z7133,Z3357,Z3357⟩⟩,⟨⟨(R Z968 u91 91),Z4683,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u53 Z1887 53),(R Z5663 u106 106),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨Z2675,Z6658,Z2675,Z2675⟩,⟨Z3651,Z7297,Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3675,Z7302,(R u1 Z8 1)⟩,⟨(R u4 Z978 4),Z4690,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 Z1909 117),(R Z5669 u106 106),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2683,(R (R Z6685 u64 64) u128 128),Z2683,Z2683⟩⟩,⟨⟨(R u65 Z208 65),Z3841,Z7464,(R u65 Z208 65)⟩,⟨Z1175,(R (R Z5150 u86 86) u106 106),Z1175,Z1175⟩,⟨Z2038,(R (R Z5777 u62 62) u106 106),Z2038,Z2038⟩,⟨(R u117 Z2833 117),Z6842,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4314 u91 91),(R (R Z7740 u64 64) u128 128),(R u65 Z431 65)⟩,⟨Z1447,Z5294,Z1447,Z1447⟩,⟨(R u111 Z2226 111),Z5974,(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨(R u57 Z3012 57),Z6964,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u14 Z670 14),(R Z4514 u106 106),(R u14 Z670 14),(R u14 Z670 14)⟩,⟨Z1712,(R Z5503 u91 91),Z1712,Z1712⟩,⟨Z2472,Z6310,Z2472,Z2472⟩,⟨Z3413,(R (R Z7144 u64 64) u128 128),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3713,Z7358,(R u65 Z31 65)⟩,⟨(R u68 Z1015 68),(R Z4713 u62 62),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1954,Z5694,Z1954,Z1954⟩,⟨Z2716,Z6733,Z2716,Z2716⟩⟩,⟨⟨(R u15 Z289 15),Z3885,Z7523,(R u15 Z289 15)⟩,⟨(R u96 Z1226 96),(R Z5177 u86 86),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2065,Z5801,Z2065,Z2065⟩,⟨Z2891,(R (R Z6877 u64 64) u128 128),Z2891,Z2891⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R Z4355 u91 91),(R (R Z7786 u64 64) u128 128),(R (R Z544 u79 79) u91 91)⟩,⟨(R Z1498 u125 125),(R Z5424 u91 91),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2261,Z6054,Z2261,Z2261⟩,⟨(R Z3075 u64 64),Z7014,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u15 Z722 15),(R Z4570 u106 106),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z1765,Z5535,Z1765,Z1765⟩,⟨Z2498,Z6406,Z2498,Z2498⟩,⟨Z3495,Z7183,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3761,(R (R Z7397 u64 64) u128 128),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1077,(R Z5066 u86 86),Z1077,Z1077⟩,⟨Z1973,Z5718,Z1973,Z1973⟩,⟨(R u117 Z2742 117),Z6764,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4164 u86 86),(R (R Z7626 u64 64) u128 128),(R u4 Z339 4)⟩,⟨(R u90 Z1329 90),(R Z5208 u91 91),(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨(R u57 Z2086 57),Z5843,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2922 57),Z6906,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z581 68),Z4388,(R (R Z7822 u64 64) u128 128),(R u68 Z581 68)⟩,⟨Z1571,(R Z5457 u91 91),Z1571,Z1571⟩,⟨(R u111 (R u109 Z2322 109) 111),(R (R Z6166 u64 64) u128 128),(R u111 (R u109 Z2322 109) 111),(R u111 (R u109 Z2322 109) 111)⟩,⟨(R (R Z3206 u125 125) u128 128),Z7053,(R (R Z3206 u125 125) u128 128),(R (R Z3206 u125 125) u128 128)⟩⟩,⟨⟨(R u1 Z817 1),Z4601,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1818,Z5555,Z1818,Z1818⟩,⟨Z2600,Z6494,Z2600,Z2600⟩,⟨Z3548,Z7221,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3803,Z7435,(R u68 Z165 68)⟩,⟨Z1151,(R Z5114 u86 86),Z1151,Z1151⟩,⟨Z2009,Z5747,Z2009,Z2009⟩,⟨(R u117 Z2782 117),Z6798,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4195 u91 91),(R (R Z7687 u64 64) u128 128),(R u68 Z377 68)⟩,⟨Z1366,Z5230,Z1366,Z1366⟩,⟨Z2158,(R Z5862 u62 62),Z2158,Z2158⟩,⟨(R u57 Z2948 57),Z6925,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u14 Z654 14),Z4472,(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R u96 Z1646 96),(R (R Z5479 u62 62) u91 91),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R (R Z2400 u78 78) u106 106),Z6242,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨Z3325,Z7095,Z3325,Z3325⟩⟩,⟨⟨Z926,(R Z4666 u62 62),Z926,Z926⟩,⟨(R u68 Z1857 68),(R Z5579 u62 62),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2660,(R (R Z6598 u64 64) u128 128),Z2660,Z2660⟩,⟨Z3596,Z7266,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3682,Z7320,(R u1 Z18 1)⟩,⟨(R u4 Z986 4),Z4694,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 (R u109 Z1917 109) 117),Z5674,(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨Z2694,(R (R Z6698 u64 64) u128 128),Z2694,Z2694⟩⟩,⟨⟨(R u65 Z218 65),Z3860,Z7474,(R u65 Z218 65)⟩,⟨Z1179,(R (R (R Z5155 u62 62) u86 86) u106 106),Z1179,Z1179⟩,⟨Z2045,(R (R Z5781 u62 62) u106 106),Z2045,Z2045⟩,⟨(R u117 Z2843 117),Z6850,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u90 Z469 90),(R Z4324 u91 91),(R (R Z7753 u64 64) u128 128),(R u90 Z469 90)⟩,⟨Z1470,(R Z5301 u62 62),Z1470,Z1470⟩,⟨(R u111 Z2234 111),Z5990,(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨(R u121 Z3026 121),Z6978,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u14 Z676 14),Z4542,(R u14 Z676 14),(R u14 Z676 14)⟩,⟨Z1726,(R Z5507 u91 91),Z1726,Z1726⟩,⟨(R (R Z2478 u47 47) u64 64),Z6326,(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,⟨Z3428,Z7159,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3721,Z7364,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 Z1032 53),Z4720,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1961,Z5699,Z1961,Z1961⟩,⟨(R u53 Z2724 53),Z6738,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u15 Z301 15),Z3970,Z7562,(R u15 Z301 15)⟩,⟨(R u57 Z1248 57),(R (R Z5181 u62 62) u86 86),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2070,Z5807,Z2070,Z2070⟩,⟨Z2898,Z6884,Z2898,Z2898⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4361 u62 62) u91 91),(R (R Z7793 u64 64) u128 128),(R u4 Z551 4)⟩,⟨(R u96 (R u90 Z1527 90) 96),(R Z5428 u91 91),(R u96 (R u90 Z1527 90) 96),(R u96 (R u90 Z1527 90) 96)⟩,⟨Z2268,(R (R Z6098 u64 64) u128 128),Z2268,Z2268⟩,⟨Z3098,(R (R Z7021 u64 64) u128 128),Z3098,Z3098⟩⟩,⟨⟨(R (R u15 Z731 15) u47 47),(R Z4578 u106 106),(R (R u15 Z731 15) u47 47),(R (R u15 Z731 15) u47 47)⟩,⟨Z1782,(R Z5540 u62 62),Z1782,Z1782⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6422,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3530,Z7191,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3776,Z7405,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1093,(R (R Z5090 u86 86) u91 91),Z1093,Z1093⟩,⟨Z1977,Z5732,Z1977,Z1977⟩,⟨(R u117 Z2748 117),Z6775,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4173 u86 86),Z7644,(R u4 Z346 4)⟩,⟨(R u90 Z1336 90),(R Z5215 u91 91),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u121 Z2123 121),Z5847,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2930 121),Z6911,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z589 68),Z4398,(R (R Z7832 u64 64) u128 128),(R u68 Z589 68)⟩,⟨(R u96 Z1583 96),(R (R Z5462 u62 62) u91 91),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u111 (R u109 Z2334 109) 111),Z6190,(R u111 (R u109 Z2334 109) 111),(R u111 (R u109 Z2334 109) 111)⟩,⟨Z3211,Z7062,Z3211,Z3211⟩⟩,⟨⟨(R u65 Z849 65),(R Z4613 u62 62),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u4 Z1828 4),Z5567,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2610,Z6534,Z2610,Z2610⟩,⟨Z3577,Z7234,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3823,(R (R Z7443 u64 64) u128 128),(R u68 Z169 68)⟩,⟨Z1155,(R Z5132 u86 86),Z1155,Z1155⟩,⟨(R u111 Z2014 111),(R Z5752 u62 62),(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨(R Z2805 u86 86),Z6818,(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨Z387,(R Z4216 u106 106),(R (R Z7704 u64 64) u128 128),Z387⟩,⟨Z1404,Z5234,Z1404,Z1404⟩,⟨Z2189,(R Z5866 u62 62),Z2189,Z2189⟩,⟨(R u121 Z2974 121),(R (R Z6931 u64 64) u128 128),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u14 Z658 14),Z4488,(R u14 Z658 14),(R u14 Z658 14)⟩,⟨(R (R u96 Z1655 96) u128 128),(R Z5491 u91 91),(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨(R u111 Z2432 111),Z6254,(R u111 Z2432 111),(R u111 Z2432 111)⟩,⟨Z3337,Z7114,Z3337,Z3337⟩⟩,⟨⟨Z935,Z4673,Z935,Z935⟩,⟨(R u68 Z1863 68),Z5583,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2665,Z6630,Z2665,Z2665⟩,⟨Z3633,Z7279,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3689,(R (R Z7331 u64 64) u128 128),(R u65 Z23 65)⟩,⟨(R u68 Z999 68),Z4700,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1939,(R Z5678 u62 62),Z1939,Z1939⟩,⟨Z2705,Z6716,Z2705,Z2705⟩⟩,⟨⟨(R u14 Z243 14),Z3866,(R (R Z7482 u64 64) u128 128),(R u14 Z243 14)⟩,⟨Z1185,(R Z5160 u86 86),Z1185,Z1185⟩,⟨Z2052,(R Z5785 u106 106),Z2052,Z2052⟩,⟨(R u117 Z2847 117),Z6858,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u15 Z500 15),(R Z4334 u91 91),Z7761,(R u15 Z500 15)⟩,⟨Z1476,Z5307,Z1476,Z1476⟩,⟨Z2245,Z6010,Z2245,Z2245⟩,⟨(R u121 Z3037 121),(R (R Z7000 u64 64) u128 128),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u15 Z707 15),Z4552,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1736,Z5523,Z1736,Z1736⟩,⟨(R u111 Z2482 111),(R (R Z6346 u64 64) u128 128),(R u111 Z2482 111),(R u111 Z2482 111)⟩,⟨Z3455,(R (R Z7172 u64 64) u128 128),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3726,(R (R Z7369 u64 64) u128 128),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1041 53),(R Z4724 u62 62),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1965,(R Z5705 u62 62),Z1965,Z1965⟩,⟨(R u53 Z2731 53),Z6748,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z323,(R (R Z4132 u86 86) u91 91),(R (R Z7587 u64 64) u128 128),Z323⟩,⟨(R u121 Z1279 121),(R (R Z5185 u62 62) u86 86),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2076,(R Z5812 u62 62),Z2076,Z2076⟩,⟨(R Z2907 u128 128),Z6889,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4366 u91 91),Z7799,(R u4 Z560 4)⟩,⟨Z1553,(R Z5445 u91 91),Z1553,Z1553⟩,⟨Z2285,Z6126,Z2285,Z2285⟩,⟨Z3102,(R (R Z7033 u64 64) u128 128),Z3102,Z3102⟩⟩,⟨⟨(R u15 (R u14 Z762 14) 15),(R (R Z4582 u62 62) u106 106),(R u15 (R u14 Z762 14) 15),(R u15 (R u14 Z762 14) 15)⟩,⟨Z1799,(R Z5546 u106 106),Z1799,Z1799⟩,⟨Z2560,(R (R Z6446 u64 64) u128 128),Z2560,Z2560⟩,⟨Z3538,Z7196,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3784,(R (R Z7422 u64 64) u128 128),(R u4 Z157 4)⟩,⟨Z1101,(R (R Z5098 u86 86) u91 91),Z1101,Z1101⟩,⟨(R Z1998 u47 47),(R Z5736 u62 62),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u53 Z2754 53),Z6782,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4180 u86 86),Z7662,(R u4 Z353 4)⟩,⟨(R u90 Z1340 90),(R (R Z5220 u62 62) u91 91),(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨Z2137,Z5851,Z2137,Z2137⟩,⟨(R u121 Z2936 121),Z6917,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z599,Z4408,(R (R Z7842 u64 64) u128 128),Z599⟩,⟨(R u96 Z1633 96),(R (R Z5469 u91 91) u106 106),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨Z2359,Z6210,Z2359,Z2359⟩,⟨(R (R Z3235 u47 47) u64 64),Z7071,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨Z871,Z4650,Z871,Z871⟩,⟨(R u4 Z1836 4),Z5571,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2634,Z6549,Z2634,Z2634⟩,⟨Z3583,Z7248,Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3829,Z7451,(R u68 Z173 68)⟩,⟨Z1160,(R Z5137 u86 86),Z1160,Z1160⟩,⟨(R u111 Z2023 111),(R Z5768 u106 106),(R u111 Z2023 111),(R u111 Z2023 111)⟩,⟨(R u53 Z2809 53),Z6825,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u65 Z415 65),Z4240,(R (R Z7726 u64 64) u128 128),(R u65 Z415 65)⟩,⟨(R (R Z1420 u26 26) u32 32),Z5261,(R (R Z1420 u26 26) u32 32),(R (R Z1420 u26 26) u32 32)⟩,⟨(R Z2214 u47 47),Z5870,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u121 (R u90 Z2981 90) 121),Z6937,(R u121 (R u90 Z2981 90) 121),(R u121 (R u90 Z2981 90) 121)⟩⟩,⟨⟨(R u14 Z662 14),Z4496,(R u14 Z662 14),(R u14 Z662 14)⟩,⟨Z1659,(R Z5495 u91 91),Z1659,Z1659⟩,⟨(R u111 (R u109 Z2439 109) 111),Z6274,(R u111 (R u109 Z2439 109) 111),(R u111 (R u109 Z2439 109) 111)⟩,⟨Z3352,Z7124,Z3352,Z3352⟩⟩,⟨⟨(R Z964 u91 91),Z4679,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u53 Z1877 53),Z5657,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨Z2669,Z6647,Z2669,Z2669⟩,⟨Z3644,(R (R Z7292 u64 64) u128 128),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3707,Z7344,(R u65 Z27 65)⟩,⟨(R u68 Z1008 68),Z4705,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1948,Z5690,Z1948,Z1948⟩,⟨Z2710,Z6726,Z2710,Z2710⟩⟩,⟨⟨(R Z277 u86 86),Z3881,Z7490,(R Z277 u86 86)⟩,⟨(R Z1208 u32 32),(R Z5173 u86 86),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2057,Z5796,Z2057,Z2057⟩,⟨(R Z2880 u64 64),Z6869,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z517,(R Z4350 u91 91),(R (R Z7768 u64 64) u128 128),Z517⟩,⟨Z1487,Z5311,Z1487,Z1487⟩,⟨Z2254,Z6030,Z2254,Z2254⟩,⟨Z3068,(R (R Z7008 u64 64) u128 128),Z3068,Z3068⟩⟩,⟨⟨(R u15 Z713 15),(R Z4564 u106 106),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨Z1761,Z5528,Z1761,Z1761⟩,⟨(R u111 Z2489 111),Z6374,(R u111 Z2489 111),(R u111 Z2489 111)⟩,⟨Z3462,Z7179,Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z88,Z3756,(R (R Z7387 u64 64) u128 128),Z88⟩,⟨(R u117 Z1065 117),(R Z4730 u62 62),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1969,(R Z5710 u106 106),Z1969,Z1969⟩,⟨(R u117 Z2737 117),Z6758,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R Z332 u79 79),(R (R Z4150 u86 86) u106 106),(R (R Z7604 u64 64) u128 128),(R Z332 u79 79)⟩,⟨(R u90 Z1320 90),(R Z5189 u86 86),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2080,Z5838,Z2080,Z2080⟩,⟨(R Z2911 u128 128),(R (R Z6900 u64 64) u128 128),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u4 Z566 4),Z4380,(R (R Z7814 u64 64) u128 128),(R u4 Z566 4)⟩,⟨(R u15 Z1567 15),(R Z5451 u91 91),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R Z2291 u106 106),Z6150,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7042,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u96 Z803 96),(R Z4588 u106 106),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1814,(R Z5550 u106 106),Z1814,Z1814⟩,⟨Z2583,Z6470,Z2583,Z2583⟩,⟨Z3543,Z7202,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3791,Z7429,(R u68 Z161 68)⟩,⟨Z1134,(R Z5108 u86 86),Z1134,Z1134⟩,⟨Z2004,Z5742,Z2004,Z2004⟩,⟨(R u53 Z2760 53),Z6787,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4186 u86 86),(R (R Z7672 u64 64) u128 128),(R u68 Z367 68)⟩,⟨Z1349,(R Z5225 u106 106),Z1349,Z1349⟩,⟨Z2149,(R Z5858 u62 62),Z2149,Z2149⟩,⟨(R u121 Z2943 121),Z6921,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u109 Z644 109),(R Z4414 u62 62),(R (R Z7851 u64 64) u128 128),(R u109 Z644 109)⟩,⟨(R u96 Z1638 96),(R Z5475 u91 91),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u109 Z2376 109),Z6226,(R u109 Z2376 109),(R u109 Z2376 109)⟩,⟨(R u111 Z3257 111),Z7077,(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩,⟨⟨(R Z913 u86 86),Z4657,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u68 Z1848 68),(R Z5575 u62 62),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2645,Z6581,Z2645,Z2645⟩,⟨Z3591,Z7259,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z188 1),Z3835,Z7457,(R u1 Z188 1)⟩,⟨Z1165,(R Z5143 u86 86),Z1165,Z1165⟩,⟨Z2032,(R Z5773 u106 106),Z2032,Z2032⟩,⟨(R u53 Z2819 53),Z6835,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4246 u62 62),Z7733,(R u65 Z424 65)⟩,⟨(R u90 Z1435 90),(R (R Z5275 u62 62) u106 106),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u111 Z2221 111),Z5958,(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨(R u57 Z3002 57),Z6942,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u14 Z666 14),(R Z4506 u62 62),(R u14 Z666 14),(R u14 Z666 14)⟩,⟨(R u65 Z1694 65),(R Z5499 u91 91),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2454,Z6294,Z2454,Z2454⟩,⟨Z3359,(R (R Z7136 u64 64) u128 128),Z3359,Z3359⟩⟩,⟨⟨(R Z969 u91 91),(R Z4685 u62 62),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u117 Z1900 117),(R Z5665 u106 106),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2677,Z6666,Z2677,Z2677⟩,⟨Z3652,Z7298,Z3652,Z3652⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33015 ok33015)
