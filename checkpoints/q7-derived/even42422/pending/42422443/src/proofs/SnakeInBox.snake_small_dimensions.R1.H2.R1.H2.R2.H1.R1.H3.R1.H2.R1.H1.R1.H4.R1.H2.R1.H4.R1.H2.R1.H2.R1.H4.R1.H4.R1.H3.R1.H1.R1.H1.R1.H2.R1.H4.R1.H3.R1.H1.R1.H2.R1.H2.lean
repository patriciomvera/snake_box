import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1
import Mathlib
namespace Q7.Orbit012556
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
def fstPort (b : Bool) : Nat := if b then 0 else 26
def sndPort (b : Bool) : Nat := if b then 36 else 56
def common (b : Bool) : List Nat := if b then [4,32] else [24,58]
def exclL (b : Bool) : List Nat := if b then [1,2,8,16] else [10,18,27,30]
def exclR (b : Bool) : List Nat := if b then [37,38,44,52] else [40,48,57,60]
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
    (degree : ∀ p ∈ [0,26,36,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012556
namespace Q7.Orbit012556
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

end Q7.Orbit012556
namespace Cert012556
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
end Cert012556
namespace Cert012556
open Q7.Orbit012556
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,26,36,56]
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
  if b then [7,11,13,14,19,21,22,25,28,31,35,41,42,47,49,50,55,59,61,62]
  else [3,5,6,9,12,15,17,20,23,29,33,34,39,43,45,46,51,53,54,63]
def which (s t x : Nat) := if x = 4 ∨ x = 24 then s else t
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
end Cert012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 26 36 56 = [0,1,2,5,5,6] := by decide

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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,26,36,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012556
open Q7.Orbit012556 Cert012556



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
private def s38538 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277077) (lf 8117261024846317568014) (lf 57349)) (node (lf 3288670217) (lf 878304193461829676) (lf 3288670217) (lf 3288670217)) (node (lf 8486430125394151096454) (lf 8412490002516081475612) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7584129065) (lf 891811142040076302) (lf 7584129065) (lf 7584129065))) (node (node (lf 900812294652502148) (lf 3342667) (lf 9445669795834234535956) (lf 900812294652502148)) (node (lf 106114751783085) (lf 1080971125838446656) (lf 106114751783085) (lf 106114751783085)) (node (lf 1513271053890756680) (lf 9371972902526925963304) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 141303419347153) (lf 891809487940640816) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 14429708439) (lf 3441023) (lf 140753327095916) (lf 14429708439)) (node (lf 3825541145) (lf 1135032459752079460) (lf 3825541145) (lf 3825541145)) (node (lf 1117015867253129368) (lf 7379535397975390371892) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 2056315) (lf 7674485120582419595272) (lf 2056315) (lf 2056315))) (node (node (lf 12684861589) (lf 1134990678310223896) (lf 12684861589) (lf 12684861589)) (node (lf 7084401006900703232156) (lf 138550143057966) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 53332690051153) (lf 9372026976508780085344) (lf 53332690051153) (lf 53332690051153)) (node (lf 70927023743041) (lf 81373255860236) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 1204363) (lf 3162411) (lf 8707655914397899292686) (lf 1204363)) (node (lf 1417261) (lf 1008901983371526190) (lf 1417261) (lf 1417261)) (node (lf 13490512009) (lf 8855464061865049227292) (lf 13490512009) (lf 13490512009)) (node (lf 68726792429613) (lf 990873288056397844) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1215997190170861574) (lf 3277149) (lf 7305703371390492999706) (lf 1215997190170861574)) (node (lf 434227) (lf 1035937878545055816) (lf 434227) (lf 434227)) (node (lf 1744981) (lf 6862999537914772619308) (lf 1744981) (lf 1744981)) (node (lf 2007267) (lf 1112497972228702268) (lf 2007267) (lf 2007267))) (node (node (lf 12416393365) (lf 12080734260) (lf 8707755018878469062716) (lf 12416393365)) (node (lf 138001394393243) (lf 1135043458626453624) (lf 138001394393243) (lf 138001394393243)) (node (lf 16846119067) (lf 9371810782835944980538) (lf 16846119067) (lf 16846119067)) (node (lf 70926889607261) (lf 6493947543058389352456) (lf 70926889607261) (lf 70926889607261))) (node (node (lf 10551960982613777367054) (lf 1008892087766876188) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 12953575611) (lf 131953878499386) (lf 12953575611) (lf 12953575611)) (node (lf 17248821471) (lf 114361222750288) (lf 17248821471) (lf 17248821471)) (node (lf 141304358969585) (lf 8707556834106585333772) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 10000375941) (lf 3408183) (lf 9445795893325266255886) (lf 10000375941)) (node (lf 129754989985965) (lf 1035926879670681652) (lf 129754989985965) (lf 129754989985965)) (node (lf 1925339) (lf 8855220874082240544808) (lf 1925339) (lf 1925339)) (node (lf 8855504637150434525356) (lf 1112497969947000858) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 14161191059) (lf 3195245) (lf 8191345245313766752282) (lf 14161191059)) (node (lf 9002857885867424759956) (lf 1117009265149542484) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12618104422856248573974) (lf 9298113870836938735660) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8121131093) (lf 999913472794427443) (lf 8121131093) (lf 8121131093))) (node (node (lf 10404369013426501156891) (lf 16107266160) (lf 9445795929609149972560) (lf 10404369013426501156891)) (node (lf 68723570860061) (lf 138548935098396) (lf 68723570860061) (lf 68723570860061)) (node (lf 123709890977949) (lf 9298185939426093072448) (lf 123709890977949) (lf 123709890977949)) (node (lf 141304224719037) (lf 7305703361494888349704) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 12953313437) (lf 954849991749959710) (lf 12953313437) (lf 12953313437)) (node (lf 11806492703664705568816) (lf 138552693194836) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 8634112179769926238370) (lf 990890333439754248) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 9482770506746634698944) (lf 7305757406889440149516) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 13356032135) (lf 3178821) (lf 140747421515796) (lf 13356032135)) (node (lf 96768768655502) (lf 1116999922454822970) (lf 96768768655502) (lf 96768768655502)) (node (lf 647239) (lf 8412616109902717845544) (lf 647239) (lf 647239)) (node (lf 7584194609) (lf 16577511494) (lf 7584194609) (lf 7584194609))) (node (node (lf 117108525670533) (lf 3252619) (lf 129754989428796) (lf 117108525670533)) (node (lf 1466519) (lf 1144031966183538774) (lf 1466519) (lf 1466519)) (node (lf 14430052505) (lf 8855337970971087274030) (lf 14430052505) (lf 14430052505)) (node (lf 16443416757) (lf 5682227753418909384712) (lf 16443416757) (lf 16443416757))) (node (node (lf 51131384569883) (lf 878304192119652376) (lf 51131384569883) (lf 51131384569883)) (node (lf 106115557187741) (lf 98967589650476) (lf 106115557187741) (lf 106115557187741)) (node (lf 52232909938719) (lf 8855473093253559795784) (lf 52232909938719) (lf 52232909938719)) (node (lf 141304358985951) (lf 8191345235418162102280) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 3154452519) (lf 878304193193394216) (lf 3154452519) (lf 3154452519)) (node (lf 1630403) (lf 8264916047727113371672) (lf 1630403) (lf 1630403)) (node (lf 135255434215590) (lf 891811141905858572) (lf 135255434215590) (lf 135255434215590)) (node (lf 3227913) (lf 9445795892225754628108) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 286727) (lf 3490073) (lf 96766553096206) (lf 286727)) (node (lf 101166882300070) (lf 1008900883859898412) (lf 101166882300070) (lf 101166882300070)) (node (lf 5436416071) (lf 8855220867485170778140) (lf 5436416071) (lf 5436416071)) (node (lf 8121098313) (lf 990890333842407438) (lf 8121098313) (lf 8121098313))) (node (node (lf 1155085) (lf 3260753) (lf 8707863083279293595668) (lf 1155085)) (node (lf 132504104607919) (lf 1135014321366990912) (lf 132504104607919) (lf 132504104607919)) (node (lf 1080978823360118984) (lf 9150666016837537234984) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 140753663525072) (lf 936845484885434416) (lf 140753663525072) (lf 140753663525072))) (node (node (lf 13745439023113) (lf 3309953) (lf 8191246178216592326704) (lf 13745439023113)) (node (lf 12416622745) (lf 1080990367493259366) (lf 12416622745) (lf 12416622745)) (node (lf 6241869851) (lf 8486340042399976734772) (lf 6241869851) (lf 6241869851)) (node (lf 8523833403) (lf 9445372551661757775880) (lf 8523833403) (lf 8523833403))) (node (node (lf 14832607389) (lf 878288799225069596) (lf 14832607389) (lf 14832607389)) (node (lf 9298010295745849426076) (lf 109963242962996) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1585337444088922204) (lf 9150666049822886068324) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 70926889590849) (lf 7674512144379207122956) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 1597587) (lf 3309867) (lf 8117459183229922230286) (lf 1597587)) (node (lf 4094009357) (lf 1080971124630487086) (lf 4094009357) (lf 4094009357)) (node (lf 22146662478) (lf 7379454321087469649950) (lf 22146662478) (lf 22146662478)) (node (lf 1639378441399468076) (lf 1153002877057654804) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 9961593105864873598982) (lf 3211615) (lf 8707655920994969059354) (lf 9961593105864873598982)) (node (lf 1482931) (lf 1135017070347386952) (lf 1482931) (lf 1482931)) (node (lf 12544308438262509879316) (lf 8855247897879028072492) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2023651) (lf 1062952878165819452) (lf 2023651) (lf 2023651))) (node (node (lf 12416393353) (lf 12886040640) (lf 8191291226307494019142) (lf 12416393353)) (node (lf 1126003273486450842) (lf 1144052856904466556) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 68725718605909) (lf 8855446063959214129210) (lf 68725718605909) (lf 68725718605909)) (node (lf 68726792364093) (lf 8117261021547782684680) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14966579355) (lf 1080971123422527516) (lf 14966579355) (lf 14966579355)) (node (lf 12819325103) (lf 123158187999296) (lf 12819325103) (lf 12819325103)) (node (lf 141302345474257) (lf 806222407751811080) (lf 141302345474257) (lf 141302345474257)) (node (lf 141304358772929) (lf 108861046964236) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 4764803079) (lf 3359035) (lf 7305604288900155785236) (lf 4764803079)) (node (lf 1062952877965025420) (lf 1135014320561684532) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 14832771277) (lf 7084360464600666636328) (lf 14832771277) (lf 14832771277)) (node (lf 8523751527) (lf 999883785980239898) (lf 8523751527) (lf 8523751527))) (node (node (lf 46731190509587) (lf 3342701) (lf 9445795899922336022554) (lf 46731190509587)) (node (lf 466967) (lf 1144030862913814612) (lf 466967) (lf 466967)) (node (lf 14967038103) (lf 8486529189186280128556) (lf 14967038103) (lf 14967038103)) (node (lf 8389566517) (lf 1112518864292118608) (lf 8389566517) (lf 8389566517))) (node (node (lf 120407194837147) (lf 16912572540) (lf 120407194837147) (lf 120407194837147)) (node (lf 35738221912093) (lf 102265856147496) (lf 35738221912093) (lf 35738221912093)) (node (lf 139103053717661) (lf 9372026958916594040896) (lf 139103053717661) (lf 139103053717661)) (node (lf 139104664527069) (lf 8707655911099364409352) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 12953297049) (lf 1026927928028200990) (lf 12953297049) (lf 12953297049)) (node (lf 141300197744817) (lf 139653010145376) (lf 141300197744817) (lf 141300197744817)) (node (lf 958565) (lf 1062947927477813256) (lf 958565) (lf 958565)) (node (lf 3195139) (lf 8191246158425383026700) (lf 3195139) (lf 3195139)))) (node (node (node (lf 9740205152082650513412) (lf 3293509) (lf 8191147083631627206676) (lf 9740205152082650513412)) (node (lf 1450033) (lf 900825487919087680) (lf 1450033) (lf 1450033)) (node (lf 647183) (lf 8265096200508301541416) (lf 647183) (lf 647183)) (node (lf 8657969233) (lf 16577593424) (lf 8657969233) (lf 8657969233))) (node (node (lf 7822230220957885309074) (lf 3449251) (lf 122059079008326) (lf 7822230220957885309074)) (node (lf 1368215) (lf 1035951072684589152) (lf 1368215) (lf 1368215)) (node (lf 15101239449) (lf 8412670156396781273134) (lf 15101239449) (lf 15101239449)) (node (lf 974951) (lf 7305541231908302716936) (lf 974951) (lf 974951))) (node (node (lf 51131384569869) (lf 900827138058944536) (lf 51131384569869) (lf 51131384569869)) (node (lf 139100906021037) (lf 117659287601196) (lf 139100906021037) (lf 139100906021037)) (node (lf 105785658228184424664121374) (lf 9298239987019668127816) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 9445881521099733975230) (lf 9445732839631948070920) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 11745435815) (lf 954870334661230632) (lf 11745435815) (lf 11745435815)) (node (lf 178127595274312) (lf 9297996766251510611992) (lf 178127595274312) (lf 178127595274312)) (node (lf 7584145509) (lf 990868891822161932) (lf 7584145509) (lf 7584145509)) (node (lf 3244301) (lf 6936642382528994508814) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1138821) (lf 3244315) (lf 120955809267726) (lf 1138821)) (node (lf 101166882300040) (lf 1080971124496269356) (lf 101166882300040) (lf 101166882300040)) (node (lf 44535120453641) (lf 9297969746852769595420) (lf 44535120453641) (lf 44535120453641)) (node (lf 13282160192310947151912) (lf 9932529684) (lf 13282160192310947151912) (lf 13282160192310947151912))) (node (node (lf 1206988891270258692) (lf 3490133) (lf 103364428267546) (lf 1206988891270258692)) (node (lf 132504104607913) (lf 954873085252239432) (lf 132504104607913) (lf 132504104607913)) (node (lf 1728595) (lf 9372062974519473537064) (lf 1728595) (lf 1728595)) (node (lf 140753663295664) (lf 1112510066051481648) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 10330428896601853558792) (lf 13087506460) (lf 8707800048277673082928) (lf 10330428896601853558792)) (node (lf 12416524441) (lf 1144040758518464614) (lf 12416524441) (lf 12416524441)) (node (lf 8255135771) (lf 7379562419573154644020) (lf 8255135771) (lf 8255135771)) (node (lf 16980598971) (lf 6936642379230459625480) (lf 16980598971) (lf 16980598971))) (node (node (lf 121508719730829) (lf 810733704162213916) (lf 121508719730829) (lf 121508719730829)) (node (lf 4362592303) (lf 136351522422836) (lf 4362592303) (lf 4362592303)) (node (lf 123710025212113) (lf 9372026979807314968678) (lf 123710025212113) (lf 123710025212113)) (node (lf 70926621089889) (lf 9445399575458545303564) (lf 70926621089889) (lf 70926621089889)))) (node (node (node (lf 872488965) (lf 3244337) (lf 8117504219226196017166) (lf 872488965)) (node (lf 59927477755949) (lf 900818890849321012) (lf 59927477755949) (lf 59927477755949)) (node (lf 1925325) (lf 8264916056523206393896) (lf 1925325) (lf 1925325)) (node (lf 132507057873069) (lf 12013748250) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 927828394254614662) (lf 3375457) (lf 7674737332057157451802) (lf 927828394254614662)) (node (lf 1482805) (lf 963886881576763476) (lf 1482805) (lf 1482805)) (node (lf 16443482325) (lf 9297996777246626889772) (lf 16443482325) (lf 16443482325)) (node (lf 2056403) (lf 1112510067527876678) (lf 2056403) (lf 2056403))) (node (node (lf 1269787) (lf 14228217940) (lf 8707854103567829532742) (lf 1269787)) (node (lf 35738222026797) (lf 94568469331996) (lf 35738222026797) (lf 35738222026797)) (node (lf 53332555767837) (lf 9372026955618059157562) (lf 53332555767837) (lf 53332555767837)) (node (lf 114852565098911132447113276) (lf 96766150443016) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 14966579343) (lf 1144021518205829148) (lf 14966579343) (lf 14966579343)) (node (lf 17114325167) (lf 139650862661696) (lf 17114325167) (lf 17114325167)) (node (lf 1843409) (lf 9127223304) (lf 1843409) (lf 1843409)) (node (lf 141304224686305) (lf 129751768203276) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 9597689991) (lf 3309885) (lf 9445426601454356086804) (lf 9597689991)) (node (lf 3288719399) (lf 900822189384204346) (lf 3288719399) (lf 3288719399)) (node (lf 14832738445) (lf 8855274917277769089064) (lf 14832738445) (lf 14832738445)) (node (lf 1648379043114500142) (lf 1153019921233346586) (lf 1648379043114500142) (lf 1648379043114500142))) (node (node (lf 46732801187861) (lf 3285391) (lf 120958090969136) (lf 46732801187861)) (node (lf 93696104730989123072213014) (lf 1026938375871692886) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 15101255893) (lf 9372026947921477763116) (lf 15101255893) (lf 15101255893)) (node (lf 16712114405) (lf 1062970470351863900) (lf 16712114405) (lf 16712114405))) (node (node (lf 8043618171440365453450) (lf 878287699444989976) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723570810925) (lf 123156577386536) (lf 68723570810925) (lf 68723570810925)) (node (lf 9298167940976811278492) (lf 8855392028460266979400) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 9445872513900345131196) (lf 8117459179931387346952) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 105563720745112) (lf 1116999920575774750) (lf 105563720745112) (lf 105563720745112)) (node (lf 12953559217) (lf 136355548954736) (lf 12953559217) (lf 12953559217)) (node (lf 16376439010) (lf 639588116323221516) (lf 16376439010) (lf 16376439010)) (node (lf 3318163) (lf 8191291194421656813580) (lf 3318163) (lf 3318163)))) (node (node (node (lf 92919001325701) (lf 3227975) (lf 7674737328758622568468) (lf 92919001325701)) (node (lf 62125695688745) (lf 963875882702389312) (lf 62125695688745) (lf 62125695688745)) (node (lf 14966972615) (lf 8486511172588747358248) (lf 14966972615) (lf 14966972615)) (node (lf 7584194609) (lf 14899634270) (lf 7584194609) (lf 7584194609))) (node (node (lf 2080579607) (lf 3219847) (lf 122059750096976) (lf 2080579607)) (node (lf 1515577) (lf 1117015865977405536) (lf 1515577) (lf 1515577)) (node (lf 16711950537) (lf 9371954891426951331886) (lf 16711950537) (lf 16711950537)) (node (lf 2023655) (lf 8707493781512778776584) (lf 2023655) (lf 2023655))) (node (node (lf 12684861595) (lf 1008913529116033048) (lf 12684861595) (lf 12684861595)) (node (lf 139101174472885) (lf 139649520484396) (lf 139101174472885) (lf 139101174472885)) (node (lf 140202699579551) (lf 8855473099850629562452) (lf 140202699579551) (lf 140202699579551)) (node (lf 70927023841401) (lf 6493893502061884063756) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 15503515811) (lf 1035935127954047016) (lf 15503515811) (lf 15503515811)) (node (lf 1630279) (lf 6346391615862070296604) (lf 1630279) (lf 1630279)) (node (lf 8121098343) (lf 1112518859728715788) (lf 8121098343) (lf 8121098343)) (node (lf 3162383) (lf 8191020979543525720078) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1138823) (lf 3375389) (lf 7305703364793423233038) (lf 1138823)) (node (lf 163830319906850) (lf 1144008872681259052) (lf 163830319906850) (lf 163830319906850)) (node (lf 598025) (lf 9298023790048298139676) (lf 598025) (lf 598025)) (node (lf 137454793089250) (lf 891794094777851924) (lf 137454793089250) (lf 137454793089250))) (node (node (lf 918828892453707914) (lf 3490135) (lf 122056126218266) (lf 918828892453707914)) (node (lf 1080969475564880044) (lf 1008916280780783688) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 14698586323) (lf 8264925065921484406828) (lf 14698586323) (lf 14698586323)) (node (lf 1007667) (lf 1062947930162167856) (lf 1007667) (lf 1007667))) (node (node (lf 84122774184073) (lf 13087604776) (lf 9445795912016963928112) (lf 84122774184073)) (node (lf 4094124059) (lf 1135039060579942512) (lf 4094124059) (lf 4094124059)) (node (lf 14832853147) (lf 8855446060660679245876) (lf 14832853147) (lf 14832853147)) (node (lf 16846250171) (lf 8191020976244990836744) (lf 16846250171) (lf 16846250171))) (node (node (lf 34636696870927) (lf 900805696709787676) (lf 34636696870927) (lf 34636696870927)) (node (lf 8523341883) (lf 109963645616186) (lf 8523341883) (lf 8523341883)) (node (lf 17248821471) (lf 9372081032898448162936) (lf 17248821471) (lf 17248821471)) (node (lf 116061638510497148122693696) (lf 7305604284502109274124) (lf 116061638510497148122693696) (lf 116061638510497148122693696)))) (node (node (node (lf 106501) (lf 3424565) (lf 8191345238716696985614) (lf 106501)) (node (lf 130304812916909) (lf 1008905281906409524) (lf 130304812916909) (lf 130304812916909)) (node (lf 1925327) (lf 9297933724652820332584) (lf 1925327) (lf 1925327)) (node (lf 139104396091565) (lf 846761396367941658) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1204243) (lf 3539297) (lf 9445624763136495632410) (lf 1204243)) (node (lf 103916265447573) (lf 1026937276360065108) (lf 103916265447573) (lf 103916265447573)) (node (lf 1098999269653364884) (lf 8486403088396713525292) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1728691) (lf 1153030368271532102) (lf 1728691) (lf 1728691))) (node (node (lf 50031738724379) (lf 15033983072) (lf 9445795924111591833670) (lf 50031738724379)) (node (lf 33539064504349) (lf 123155772080156) (lf 33539064504349) (lf 33539064504349)) (node (lf 12839366271999406669852) (lf 8855446067257749012544) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 139105067180253) (lf 120955406614536) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 122606218076303) (lf 878300893987373086) (lf 122606218076303) (lf 122606218076303)) (node (lf 11806208975238779568176) (lf 131954818023496) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15504023779) (lf 1112492471180820488) (lf 15504023779) (lf 15504023779)) (node (lf 141303419248833) (lf 8117360102938608271372) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 10134610055) (lf 3408193) (lf 114359142055956) (lf 10134610055)) (node (lf 97318524477583) (lf 963872584167505978) (lf 97318524477583) (lf 97318524477583)) (node (lf 6376005711) (lf 9150449844055423057960) (lf 6376005711) (lf 6376005711)) (node (lf 1974385) (lf 11812134960) (lf 1974385) (lf 1974385))) (node (node (lf 117108525670547) (lf 3391859) (lf 108864268189756) (lf 117108525670547)) (node (lf 1515671) (lf 1117010368419266646) (lf 1515671) (lf 1515671)) (node (lf 15101255881) (lf 8855301942174068244526) (lf 15101255881) (lf 15101255881)) (node (lf 16980549845) (lf 1112518865231642718) (lf 16980549845) (lf 16980549845))) (node (node (lf 33537051025429) (lf 878296495538143256) (lf 33537051025429) (lf 33537051025429)) (node (lf 95509714830349899919622172) (lf 136350717116456) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 69825498701915) (lf 8855464086054305038408) (lf 69825498701915) (lf 69825498701915)) (node (lf 9445872510601273245884) (lf 8117504215927661133832) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 123158188507288) (lf 878296496611885096) (lf 123158188507288) (lf 123158188507288)) (node (lf 141300197695665) (lf 139654620758136) (lf 141300197695665) (lf 141300197695665)) (node (lf 6913024071) (lf 12013633548) (lf 6913024071) (lf 6913024071)) (node (lf 3547567) (lf 8707854071681992327180) (lf 3547567) (lf 3547567)))) (node (node (node (lf 900803497552822404) (lf 3195211) (lf 9445624759837960749076) (lf 900803497552822404)) (node (lf 11216124826914795126824) (lf 1026927930309902400) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 12396716473473078771784) (lf 9371954888128416448552) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 8657969233) (lf 16577822828) (lf 8657969233) (lf 8657969233))) (node (node (lf 14429659287) (lf 3441021) (lf 129757136912476) (lf 14429659287)) (node (lf 8120639541) (lf 1144037463741677664) (lf 8120639541) (lf 8120639541)) (node (lf 1117015867253227720) (lf 9150620984139798331438) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 17249018101) (lf 78074452492296) (lf 17249018101) (lf 17249018101))) (node (node (lf 121506572230805) (lf 1035935126880305176) (lf 121506572230805) (lf 121506572230805)) (node (lf 103915996946589) (lf 123156980039726) (lf 103915996946589) (lf 103915996946589)) (node (lf 9371954918371161129118) (lf 9298185957018279116896) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 70927023808625) (lf 8117206980551277395980) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 8486285992611741450374) (lf 1144006673658003496) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12027736546106405347334) (lf 8855193845887406506012) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 8121016361) (lf 12013649934) (lf 8121016361) (lf 8121016361)) (node (lf 3326223) (lf 6493947546356924235790) (lf 3326223) (lf 3326223)))))) (node (node (node (node (node (lf 155653) (lf 3375385) (lf 8191048001141289992206) (lf 155653)) (node (lf 3825541129) (lf 864785695783780396) (lf 3825541129) (lf 3825541129)) (node (lf 8486466154191170060422) (lf 8486276978811053899804) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8121000009) (lf 936826793187762190) (lf 8121000009) (lf 8121000009))) (node (node (lf 1155211) (lf 3178833) (lf 8191345242015231868948) (lf 1155211)) (node (lf 132503030849709) (lf 1116998270033264704) (lf 132503030849709) (lf 132503030849709)) (node (lf 132506252353737) (lf 8855473075661373751336) (lf 132506252353737) (lf 132506252353737)) (node (lf 141303419347121) (lf 891811144321777712) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 14429642887) (lf 3506559) (lf 8117414165925346115632) (lf 14429642887)) (node (lf 8120639513) (lf 1135032463510175844) (lf 8120639513) (lf 8120639513)) (node (lf 1117015867118911640) (lf 7896044232040197341236) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 8523849851) (lf 8117206978352254140424) (lf 8523849851) (lf 8523849851))) (node (node (lf 14832345237) (lf 1135014318682636312) (lf 14832345237) (lf 14832345237)) (node (lf 9298023808194401697964) (lf 139649654702126) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 70925010329693) (lf 9372063005305799114848) (lf 70925010329693) (lf 70925010329693)) (node (lf 70927023611969) (lf 6493920523659648335884) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 1335435) (lf 3195179) (lf 7305757407988951777294) (lf 1335435)) (node (lf 4094042157) (lf 1008913530592428078) (lf 4094042157) (lf 4094042157)) (node (lf 14027399305) (lf 9371981903129110954012) (lf 14027399305) (lf 14027399305)) (node (lf 1639378441600868452) (lf 990873289868673044) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 1216014782356905990) (lf 3293533) (lf 7674638252865355120666) (lf 1216014782356905990)) (node (lf 483379) (lf 1080973874818842696) (lf 483379) (lf 483379)) (node (lf 5704933397) (lf 7084360466799689891884) (lf 5704933397) (lf 5704933397)) (node (lf 2007251) (lf 936852081955274803) (lf 2007251) (lf 2007251))) (node (node (lf 1253525) (lf 13087703092) (lf 9445624781828193304636) (lf 1253525)) (node (lf 855787295844221082) (lf 1144050654123114616) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 9224371956933029675162) (lf 8855337977568157040698) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 70926889492573) (lf 6936669400828223897608) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 10671579287) (lf 1008913529384468508) (lf 10671579287) (lf 10671579287)) (node (lf 12953575599) (lf 136351925076026) (lf 12953575599) (lf 12953575599)) (node (lf 15101305041) (lf 135805524607027) (lf 15101305041) (lf 15101305041)) (node (lf 141304358969537) (lf 9445426597056309575692) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 81373256810629) (lf 3424567) (lf 84672327663636) (lf 81373256810629)) (node (lf 129754184654988) (lf 1080971125033140276) (lf 129754184654988) (lf 129754184654988)) (node (lf 1794187) (lf 9150368779262130241576) (lf 1794187) (lf 1794187)) (node (lf 9298240007368015970476) (lf 936833390257528858) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 10403111059) (lf 3244397) (lf 8707854079378573721626) (lf 10403111059)) (node (lf 1098979476296319124) (lf 1117009268907638868) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 14967038163) (lf 9150593961442522431532) (lf 14967038163) (lf 14967038163)) (node (lf 8121131061) (lf 999913478498795600) (lf 8121131061) (lf 8121131061))) (node (node (lf 10404369013426366930962) (lf 16107724912) (lf 8707863122861712195676) (lf 10404369013426366930962)) (node (lf 35738221977645) (lf 92369580261406) (lf 35738221977645) (lf 35738221977645)) (node (lf 121510733455517) (lf 9298194946625347829824) (lf 121510733455517) (lf 121510733455517)) (node (lf 141304224653533) (lf 7674638242969750470664) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 15100797085) (lf 954870333990141982) (lf 15100797085) (lf 15100797085)) (node (lf 11806492703664571351088) (lf 131956428636256) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 1876069) (lf 990866692798906376) (lf 1876069) (lf 1876069)) (node (lf 9482770504547611443392) (lf 8117414146134136815628) (lf 9482770504547611443392) (lf 9482770504547611443392)))) (node (node (node (lf 1122313) (lf 3195205) (lf 7305703368091958116372) (lf 1122313)) (node (lf 104465417232526) (lf 1135009370007896122) (lf 104465417232526) (lf 104465417232526)) (node (lf 5302181903) (lf 8486403086197690269736) (lf 5302181903) (lf 5302181903)) (node (lf 1056881) (lf 13959299123) (lf 1056881) (lf 1056881))) (node (node (lf 117110136348821) (lf 3375481) (lf 140750105870396) (lf 117110136348821)) (node (lf 1564839) (lf 1026943869671735392) (lf 1564839) (lf 1564839)) (node (lf 16711868569) (lf 9150485876150976970798) (lf 16711868569) (lf 16711868569)) (node (lf 2023543) (lf 76974940848136) (lf 2023543) (lf 2023543))) (node (node (lf 33537050976269) (lf 864774700667502616) (lf 33537050976269) (lf 33537050976269)) (node (lf 139101174472891) (lf 102266124582956) (lf 139101174472891) (lf 139101174472891)) (node (lf 69825364451359) (lf 9150620998433449492552) (lf 69825364451359) (lf 69825364451359)) (node (lf 141304358756543) (lf 8707854069482969071624) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 6912548903) (lf 864783496760524840) (lf 6912548903) (lf 6912548903)) (node (lf 1728707) (lf 8855220865286147522584) (lf 1728707) (lf 1728707)) (node (lf 1108012517094375590) (lf 1112497969007476748) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3326217) (lf 5682263785514463297550) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 286739) (lf 3522841) (lf 103363622961166) (lf 286739)) (node (lf 96768366002312) (lf 1008913530458210348) (lf 96768366002312) (lf 96768366002312)) (node (lf 598087) (lf 6862999529118679597084) (lf 598087) (lf 598087)) (node (lf 8121098281) (lf 1062927584633184270) (lf 8121098281) (lf 8121098281))) (node (node (lf 147336437276676) (lf 3293521) (lf 9445732846229017837588) (lf 147336437276676)) (node (lf 106114751766697) (lf 1144019867797536832) (lf 106114751766697) (lf 106114751766697)) (node (lf 1080987069898670284) (lf 9298239969427482083368) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 140753663525040) (lf 1112503468981616688) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 31337759285257) (lf 10201686040) (lf 8707755012281399296048) (lf 31337759285257)) (node (lf 16711622837) (lf 1117019164512288870) (lf 16711622837) (lf 16711622837)) (node (lf 8255168603) (lf 8855274923874838855732) (lf 8255168603) (lf 8255168603)) (node (lf 17114833147) (lf 5682263782215928414216) (lf 17114833147) (lf 17114833147))) (node (node (lf 103914386137229) (lf 756690508633669660) (lf 103914386137229) (lf 103914386137229)) (node (lf 9298023808193998979228) (lf 125356405981236) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1585337444088922192) (lf 9298240002412830916708) (lf 1585337444088922192) (lf 1585337444088922192)) (node (lf 70926889525345) (lf 8117234002149041668108) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 1597603) (lf 3326251) (lf 8191246159524894654478) (lf 1597603)) (node (lf 7315365933) (lf 1135002772938129454) (lf 7315365933) (lf 7315365933)) (node (lf 1695949) (lf 8855193846986918133790) (lf 1695949) (lf 1695949)) (node (lf 13429788193594314358828) (lf 1153019920830693396) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 96217938911367) (lf 3277151) (lf 7305757414586021543962) (lf 96217938911367)) (node (lf 1532083) (lf 1144024265844047944) (lf 1532083) (lf 1532083)) (node (lf 14832804051) (lf 9297969755648862617644) (lf 14832804051) (lf 14832804051)) (node (lf 2023635) (lf 936857579513495603) (lf 2023635) (lf 2023635))) (node (node (lf 1253513) (lf 13087801408) (lf 8707800060372300988486) (lf 1253513)) (node (lf 1126004372998078618) (lf 85772107743256) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 51133398294557) (lf 8855464078357723643962) (lf 51133398294557) (lf 51133398294557)) (node (lf 114852675792889672658419804) (lf 8191047997842755108872) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10671546511) (lf 1116978478823964700) (lf 10671546511) (lf 10671546511)) (node (lf 12819325087) (lf 131954281152576) (lf 12819325087) (lf 12819325087)) (node (lf 15101305041) (lf 666607515064238088) (lf 15101305041) (lf 15101305041)) (node (lf 141304224751857) (lf 114358605185036) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 1543626759) (lf 3506491) (lf 7674539170375017906196) (lf 1543626759)) (node (lf 1433647) (lf 1144013270727770164) (lf 1433647) (lf 1433647)) (node (lf 15906513101) (lf 8855247895680004816936) (lf 15906513101) (lf 15906513101)) (node (lf 7584145455) (lf 1062947928685772826) (lf 7584145455) (lf 7584145455))) (node (node (lf 29139004497941) (lf 3211631) (lf 103365904662576) (lf 29139004497941)) (node (lf 516147) (lf 1144030866671910996) (lf 516147) (lf 516147)) (node (lf 14430036119) (lf 9150611975841031946284) (lf 14430036119) (lf 14430036119)) (node (lf 7852564565) (lf 1153035862406725683) (lf 7852564565) (lf 7852564565))) (node (node (lf 6862900449933387776138) (lf 16913031292) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 68723839311917) (lf 105564391079976) (lf 68723839311917) (lf 68723839311917)) (node (lf 9298167940976811344076) (lf 9298276011418640646208) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 139104664395965) (lf 7305757404690416893960) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 15100780697) (lf 1035914785042776094) (lf 15100780697) (lf 15100780697)) (node (lf 17248559295) (lf 126459138850916) (lf 17248559295) (lf 17248559295)) (node (lf 134156258156770) (lf 1112518859460280328) (lf 134156258156770) (lf 134156258156770)) (node (lf 3227907) (lf 8707754992490189996044) (lf 3227907) (lf 3227907)))) (node (node (node (lf 79791760605869319544422404) (lf 3342661) (lf 8707655917696434176020) (lf 79791760605869319544422404)) (node (lf 26941189365801) (lf 900827140743299136) (lf 26941189365801) (lf 26941189365801)) (node (lf 14027448519) (lf 8412670153098246389800) (lf 14027448519) (lf 14027448519)) (node (lf 8657969201) (lf 14764703795) (lf 8657969201) (lf 8657969201))) (node (node (lf 7822230218758660702340) (lf 3506553) (lf 129755660517446) (lf 7822230218758660702340)) (node (lf 2023591) (lf 1080987065200279648) (lf 2023591) (lf 2023591)) (node (lf 16711852233) (lf 8486466139891008454702) (lf 16711852233) (lf 16711852233)) (node (lf 974935) (lf 7674476113383164837896) (lf 974935) (lf 974935))) (node (node (lf 10478164998020038606868) (lf 954870333587488792) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 139100906021021) (lf 123156845821996) (lf 139100906021021) (lf 139100906021021)) (node (lf 105785658228184424395685918) (lf 9372026963314640552008) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 1153061708849987774) (lf 9445795890026731372552) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 11342766215) (lf 1008898684836642856) (lf 11342766215) (lf 11342766215)) (node (lf 178126521434116) (lf 8486511163792654336024) (lf 178126521434116) (lf 178126521434116)) (node (lf 8121016421) (lf 999897532962947084) (lf 8121016421) (lf 8121016421)) (node (lf 3260685) (lf 7305577264003856629774) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 1204357) (lf 3277083) (lf 122055320911886) (lf 1204357)) (node (lf 3154485283) (lf 1116987274916986924) (lf 3154485283) (lf 3154485283)) (node (lf 4899528713) (lf 7084387479601361141788) (lf 4899528713) (lf 4899528713)) (node (lf 13282196226605658472488) (lf 12013699092) (lf 13282196226605658472488) (lf 13282196226605658472488))) (node (node (lf 774704907278172292) (lf 3359063) (lf 108861986488346) (lf 774704907278172292)) (node (lf 864788446912544936) (lf 963880280748900424) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 5839167571) (lf 9372080988917983051816) (lf 5839167571) (lf 5839167571)) (node (lf 1153054011597390000) (lf 999895880608145456) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 1261038683667218440) (lf 10604339230) (lf 8191345257408394657840) (lf 1261038683667218440)) (node (lf 16711622825) (lf 1117024658312331376) (lf 16711622825) (lf 16711622825)) (node (lf 14967087323) (lf 7896071253637961613364) (lf 14967087323) (lf 14967087323)) (node (lf 17114816747) (lf 7305577260705321746440) (lf 17114816747) (lf 17114816747))) (node (node (lf 8117414155484147122316) (lf 878300893853155356) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4362592287) (lf 138550545711156) (lf 4362592287) (lf 4362592287)) (node (lf 141302345490653) (lf 9298276037806919712880) (lf 141302345490653) (lf 141302345490653)) (node (lf 70926621089857) (lf 84671790792716) (lf 70926621089857) (lf 70926621089857)))) (node (node (node (lf 1409359877) (lf 3309873) (lf 8191291195521168441358) (lf 1409359877)) (node (lf 59926672416781) (lf 900827139937992756) (lf 59926672416781) (lf 59926672416781)) (node (lf 1679499) (lf 8412490009113151242280) (lf 1679499) (lf 1679499)) (node (lf 139104127639725) (lf 16577151002) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 927837190347636870) (lf 3440993) (lf 8117459189826991996954) (lf 927837190347636870)) (node (lf 11363716799950966136882) (lf 1008922874092453972) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 14832803989) (lf 8265006130714777223212) (lf 14832803989) (lf 14832803989)) (node (lf 2056371) (lf 999907980940656710) (lf 2056371) (lf 2056371))) (node (node (lf 17044376608787) (lf 14228676692) (lf 9445723866517553774662) (lf 17044376608787)) (node (lf 35738222026781) (lf 102265050841116) (lf 35738222026781) (lf 35738222026781)) (node (lf 68725987057693) (lf 8412616123096857378880) (lf 68725987057693) (lf 68725987057693)) (node (lf 141304224768237) (lf 103363220307976) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 14966841503) (lf 756691608145297438) (lf 14966841503) (lf 14966841503)) (node (lf 17114325151) (lf 123158724870216) (lf 17114325151) (lf 17114325151)) (node (lf 2105569) (lf 12013600776) (lf 2105569) (lf 2105569)) (node (lf 141304224686273) (lf 140746884644876) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 10134560903) (lf 3326269) (lf 96766955749396) (lf 10134560903)) (node (lf 3288719375) (lf 900827140340645946) (lf 3288719375) (lf 3288719375)) (node (lf 15906480269) (lf 9371783751342576058408) (lf 15906480269) (lf 15906480269)) (node (lf 1648386740366983214) (lf 1153057304628690970) (lf 1648386740366983214) (lf 1648386740366983214))) (node (node (lf 83417800140907063963435012) (lf 3309935) (lf 122057602613296) (lf 83417800140907063963435012)) (node (lf 1515699) (lf 1035945571368353878) (lf 1515699) (lf 1515699)) (node (lf 14430150857) (lf 9372062976718496792620) (lf 14430150857) (lf 14430150857)) (node (lf 16712114389) (lf 1112518865097424988) (lf 16712114389) (lf 16712114389))) (node (node (lf 8043618172539877081226) (lf 878288798956634136) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 68723570810909) (lf 125355600674856) (lf 68723570810909) (lf 68723570810909)) (node (lf 9298154428528259072156) (lf 8486511190180933402696) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 9445872513900345000124) (lf 8191246156226359771144) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 123155906789528) (lf 1134993976845107230) (lf 123155906789528) (lf 123155906789528)) (node (lf 141300197728433) (lf 138554572243056) (lf 141300197728433) (lf 141300197728433)) (node (lf 134156258156770) (lf 806222408020246540) (lf 134156258156770) (lf 134156258156770)) (node (lf 3326211) (lf 8707800028486463782924) (lf 3326211) (lf 3326211)))) (node (node (node (lf 110512261111941) (lf 3293511) (lf 8117459186528457113620) (lf 110512261111941)) (node (lf 62126769446959) (lf 1008911878976176192) (lf 62126769446959) (lf 62126769446959)) (node (lf 13893165199) (lf 8855446054063609479208) (lf 13893165199) (lf 13893165199)) (node (lf 70926084186193) (lf 15838576691) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 5838675991) (lf 3375485) (lf 129756331606096) (lf 5838675991)) (node (lf 4362543157) (lf 1135030260728823904) (lf 4362543157) (lf 4362543157)) (node (lf 15101141145) (lf 8486529190285791756334) (lf 15101141145) (lf 15101141145)) (node (lf 2023639) (lf 9445363544462503018504) (lf 2023639) (lf 2023639))) (node (node (lf 14832345243) (lf 1026904287253135384) (lf 14832345243) (lf 14832345243)) (node (lf 106115557073053) (lf 98967723868206) (lf 106115557073053) (lf 106115557073053)) (node (lf 9371954918371161194702) (lf 9372026969911710318676) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 70927023841393) (lf 6936615359831718608908) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 11745419399) (lf 1080971124227833896) (lf 11745419399) (lf 11745419399)) (node (lf 56630687899719) (lf 7084306414808068325404) (lf 56630687899719) (lf 56630687899719)) (node (lf 7584145481) (lf 1153057303689166860) (lf 7584145481) (lf 7584145481)) (node (lf 3211535) (lf 8707529813608332689422) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 1204359) (lf 3359007) (lf 7674638246268285353998) (lf 1204359)) (node (lf 163831125229612) (lf 1144021519279570988) (lf 163831125229612) (lf 163831125229612)) (node (lf 5436416009) (lf 9298113862040845713436) (lf 5436416009) (lf 5436416009)) (node (lf 1941613) (lf 936830091722645524) (lf 1941613) (lf 1941613))) (node (node (lf 7527046286980775231620) (lf 3178845) (lf 129752707727386) (lf 7527046286980775231620)) (node (lf 1080969475564880040) (lf 1026930675532202056) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 14698602707) (lf 8486285994806401679404) (lf 14698602707) (lf 14698602707)) (node (lf 111830139851395718072385586) (lf 1062946277069520944) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10268893321) (lf 11543863340) (lf 7674737350748855124028) (lf 10268893321)) (node (lf 4228341787) (lf 1144046256076603504) (lf 4228341787) (lf 4228341787)) (node (lf 14967070931) (lf 9372026952319524274228) (lf 14967070931) (lf 14967070931)) (node (lf 16846119099) (lf 8707529810309797806088) (lf 16846119099) (lf 16846119099))) (node (node (lf 52228882915343) (lf 900827138327379996) (lf 52228882915343) (lf 52228882915343)) (node (lf 4228243487) (lf 123157785346106) (lf 4228243487) (lf 4228243487)) (node (lf 1843423) (lf 2023475) (lf 1843423) (lf 1843423)) (node (lf 116061638510494949099438144) (lf 7674539165976971395084) (lf 116061638510494949099438144) (lf 116061638510494949099438144)))) (node (node (node (lf 172037) (lf 3506485) (lf 8707854072781503954958) (lf 172037)) (node (lf 130304007577741) (lf 1008913530995081268) (lf 130304007577741) (lf 130304007577741)) (node (lf 1695883) (lf 9371720700947792756776) (lf 1695883) (lf 1695883)) (node (lf 139104127590573) (lf 846775146571595802) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1812111379) (lf 3178857) (lf 8117504225823265783834) (lf 1812111379)) (node (lf 134702859460757) (lf 1035944471856726100) (lf 134702859460757) (lf 134702859460757)) (node (lf 1761367) (lf 8855337969871575646252) (lf 1761367) (lf 1761367)) (node (lf 9224480056518695862450) (lf 1153057307581481030) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 50031738740763) (lf 15301959780) (lf 8191345275000580702288) (lf 50031738740763)) (node (lf 68723570860085) (lf 125354795368476) (lf 68723570860085) (lf 68723570860085)) (node (lf 12839492374438441861148) (lf 9150593972437638709312) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 139105067049149) (lf 122054918258696) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 122608365592731) (lf 864777999202385950) (lf 122608365592731) (lf 122608365592731)) (node (lf 96718788228421268288241712) (lf 139651399532616) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 15369789603) (lf 891811141637423112) (lf 15369789603) (lf 15369789603)) (node (lf 9482770506747171700960) (lf 8191147079233580695564) (lf 9482770506747171700960) (lf 9482770506747171700960)))) (node (node (node (lf 11208351879) (lf 3440961) (lf 120956211920916) (lf 11208351879)) (node (lf 105015240155279) (lf 1008908580441292858) (lf 105015240155279) (lf 105015240155279)) (node (lf 663631) (lf 9371810772940340330536) (lf 663631) (lf 663631)) (node (lf 925805) (lf 12616958003) (lf 925805) (lf 925805))) (node (node (lf 99516339658901) (lf 3424627) (lf 114361826410556) (lf 99516339658901)) (node (lf 2023609) (lf 1135024763170685014) (lf 2023609) (lf 2023609)) (node (lf 16711950551) (lf 8265042160611307880494) (lf 16711950551) (lf 16711950551)) (node (lf 16980549813) (lf 1153057310131617900) (lf 16980549813) (lf 16980549813))) (node (node (lf 51129237069845) (lf 878297595049787416) (lf 51129237069845) (lf 51129237069845)) (node (lf 95509714816837451367415836) (lf 138549740404776) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 69825498701911) (lf 9150611991234194735176) (lf 69825498701911) (lf 69825498701911)) (node (lf 2089087) (lf 8191291192222633558024) (lf 2089087) (lf 2089087))) (node (node (lf 123158188490904) (lf 810740301231980584) (lf 123158188490904) (lf 123158188490904)) (node (lf 17248559289) (lf 7379400274593406222360) (lf 17248559289) (lf 17248559289)) (node (lf 843847) (lf 9396215820) (lf 843847) (lf 843847)) (node (lf 3383707) (lf 9445723834631716569100) (lf 3383707) (lf 3383707)))) (node (node (node (lf 900812293645844612) (lf 3244363) (lf 8117504222524730900500) (lf 900812293645844612)) (node (lf 11216124835161333678124) (lf 1035933476740448320) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1513262256791076936) (lf 8486529186987256873000) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 8657969201) (lf 17181335680) (lf 8657969201) (lf 8657969201))) (node (node (lf 10671546515) (lf 3539325) (lf 140752253354076) (lf 10671546515)) (node (lf 4362543145) (lf 1035953271707844708) (lf 4362543145) (lf 4362543145)) (node (lf 1008923978503880856) (lf 9371981913024715604014) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 16712114361) (lf 6493893499862860808200) (lf 16712114361) (lf 16712114361))) (node (node (lf 121506572230797) (lf 1080947482781679640) (lf 121506572230797) (lf 121506572230797)) (node (lf 139100905971885) (lf 126455514972206) (lf 139100905971885) (lf 139100905971885)) (node (lf 9371954918370892693662) (lf 8855473106447699329120) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 70927023808609) (lf 8190993956846249820172) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 1384489) (lf 810742500255236140) (lf 1384489) (lf 1384489)) (node (lf 127008023060679) (lf 9297915703657241051164) (lf 127008023060679) (lf 127008023060679)) (node (lf 6912811049) (lf 806241099852414990) (lf 6912811049) (lf 6912811049)) (node (lf 3178773) (lf 6936669404126758780942) (lf 3178773) (lf 3178773)))))) (node (node (node (node (node (lf 286725) (lf 3408153) (lf 8707556835206096961550) (lf 286725)) (node (lf 97318121824393) (lf 954870334929666092) (lf 97318121824393) (lf 97318121824393)) (node (lf 8486466157489704943750) (lf 9150359765465805717532) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8120999977) (lf 936847138313863182) (lf 8120999977) (lf 8120999977))) (node (node (lf 1171595) (lf 3211601) (lf 8707854076080038838292) (lf 1171595)) (node (lf 106114751783081) (lf 1116999922857476160) (lf 106114751783081) (lf 106114751783081)) (node (lf 8855446076609906966728) (lf 9150620980841263448104) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 132507057660081) (lf 891809491229130800) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 7895918115861830975622) (lf 3178881) (lf 7674737344151785357360) (lf 7895918115861830975622)) (node (lf 12953526453) (lf 1144039659006836836) (lf 12953526453) (lf 12953526453)) (node (lf 1794139) (lf 8264979113515059462196) (lf 1794139) (lf 1794139)) (node (lf 8389615675) (lf 8190993954647226564616) (lf 8389615675) (lf 8389615675))) (node (node (lf 12684861581) (lf 1143997877564981272) (lf 12684861581) (lf 12684861581)) (node (lf 9298023808194401697948) (lf 102266661453876) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 70925010329681) (lf 8855473108646722584676) (lf 70925010329681) (lf 70925010329681)) (node (lf 70926889590897) (lf 6936642381429482881036) (lf 70926889590897) (lf 70926889590897)))) (node (node (node (lf 1597579) (lf 3244331) (lf 8117414147233648443406) (lf 1597579)) (node (lf 3288702989) (lf 1026916381881040942) (lf 3288702989) (lf 3288702989)) (node (lf 114362699792520) (lf 9372026939125384740892) (lf 114362699792520) (lf 114362699792520)) (node (lf 1639371844329701420) (lf 999880487445356564) (lf 1639371844329701420) (lf 1639371844329701420))) (node (node (lf 1216014783430647814) (lf 3342685) (lf 8117360110635189665818) (lf 1216014783430647814)) (node (lf 417827) (lf 1117002671837872200) (lf 417827) (lf 417827)) (node (lf 7852499029) (lf 7822230229749414133804) (lf 7852499029) (lf 7852499029)) (node (lf 2007219) (lf 990895278289027123) (lf 2007219) (lf 2007219))) (node (node (lf 101715094446217) (lf 12483387450) (lf 8707854098070271393852) (lf 101715094446217)) (node (lf 1126004373065261234) (lf 1144050657881211000) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1810525) (lf 9298059835337991585850) (lf 1810525) (lf 1810525)) (node (lf 70926889492541) (lf 7305604282303086018568) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 10671579279) (lf 1026927927893983260) (lf 10671579279) (lf 10671579279)) (node (lf 12953575583) (lf 139650460008506) (lf 12953575583) (lf 12953575583)) (node (lf 17248821469) (lf 806221308240166920) (lf 17248821469) (lf 17248821469)) (node (lf 141304358904033) (lf 96766418878476) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 1105927) (lf 3506487) (lf 6493947549655459119124) (lf 1105927)) (node (lf 1062952877965025420) (lf 1116999922052169780) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1925259) (lf 9297942731852075089960) (lf 1925259) (lf 1925259)) (node (lf 9298226494919463764140) (lf 1112503467505221658) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 7748434236364146507923) (lf 3260781) (lf 9445723842328297963546) (lf 7748434236364146507923)) (node (lf 1098981675319574676) (lf 1135023663659057236) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 14430134471) (lf 9298167914032467279916) (lf 14430134471) (lf 14430134471)) (node (lf 8389566565) (lf 1112511167710609488) (lf 8389566565) (lf 8389566565))) (node (node (lf 10404369013426501148690) (lf 16644137080) (lf 9445795936206219739228) (lf 10404369013426501148690)) (node (lf 35738221977629) (lf 131951999451166) (lf 35738221977629) (lf 35738221977629)) (node (lf 139103053766813) (lf 9150666030031676768320) (lf 139103053766813) (lf 139103053766813)) (node (lf 141304224653501) (lf 8117360100739585015816) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 12953313433) (lf 1008893187278503966) (lf 12953313433) (lf 12953313433)) (node (lf 12953575613) (lf 136354475212896) (lf 12953575613) (lf 12953575613)) (node (lf 827491) (lf 999897532694511624) (lf 827491) (lf 827491)) (node (lf 9482761497348356702400) (lf 7674737324360576057356) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 40134926082057) (lf 3227973) (lf 7674638249566820237332) (lf 40134926082057)) (node (lf 855780697969049742) (lf 1144016569262653498) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 778319) (lf 8855337967672552390696) (lf 778319) (lf 778319)) (node (lf 925777) (lf 13960110160) (lf 925777) (lf 925777))) (node (node (lf 6641530511650192507012) (lf 3408249) (lf 114362497499206) (lf 6641530511650192507012)) (node (lf 1564823) (lf 1026943873429831776) (lf 1564823) (lf 1564823)) (node (lf 15101239497) (lf 9298059828740921819182) (lf 15101239497) (lf 15101239497)) (node (lf 991351) (lf 6493884492663606050824) (lf 991351) (lf 991351))) (node (node (lf 51129237020685) (lf 878307490654584856) (lf 51129237020685) (lf 51129237020685)) (node (lf 139100906021045) (lf 105564659515436) (lf 139100906021045) (lf 139100906021045)) (node (lf 69825364418591) (lf 9371981927318366765128) (lf 69825364418591) (lf 69825364418591)) (node (lf 1153061709118619870) (lf 9445723832432693313544) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 6912598055) (lf 900827139132686376) (lf 6912598055) (lf 6912598055)) (node (lf 1859779) (lf 6862999526919656341528) (lf 1859779) (lf 1859779)) (node (lf 135255433986214) (lf 1112503466565697548) (lf 135255433986214) (lf 135255433986214)) (node (lf 3178765) (lf 81373390077966) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1161947396767268868) (lf 3162395) (lf 108861181181966) (lf 1161947396767268868)) (node (lf 101166412513416) (lf 1026927928967725100) (lf 101166412513416) (lf 101166412513416)) (node (lf 4899528713) (lf 7084360458003596869660) (lf 4899528713) (lf 4899528713)) (node (lf 7583899689) (lf 1062947927880466446) (lf 7583899689) (lf 7583899689))) (node (node (lf 147337511018500) (lf 3342673) (lf 9445795896623801139220) (lf 147337511018500)) (node (lf 132503030833321) (lf 1144021520621748288) (lf 132503030833321) (lf 132503030833321)) (node (lf 1080987069898670280) (lf 9372026945722454507560) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 132506990543024) (lf 990888681219186736) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 1261021641035644936) (lf 13087473688) (lf 8117504237917893689392) (lf 1261021641035644936)) (node (lf 12953526441) (lf 1135033559263707238) (lf 12953526441) (lf 12953526441)) (node (lf 6376087579) (lf 9150422829054728552500) (lf 6376087579) (lf 6376087579)) (node (lf 16980599019) (lf 81372987424776) (lf 16980599019) (lf 16980599019))) (node (node (lf 121506572181645) (lf 774704907143184412) (lf 121506572181645) (lf 121506572181645)) (node (lf 1564735) (lf 126455917625396) (lf 1564735) (lf 1564735)) (node (lf 1585337444088905808) (lf 9150666050922397696102) (lf 1585337444088905808) (lf 1585337444088905808)) (node (lf 70926889525313) (lf 8191020978444014092300) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 7158066364012550996100) (lf 3178801) (lf 8707754993589701623822) (lf 7158066364012550996100)) (node (lf 7315234829) (lf 837768496066019380) (lf 7315234829) (lf 7315234829)) (node (lf 1679555) (lf 8855337962174994251806) (lf 1679555) (lf 1679555)) (node (lf 132507057873125) (lf 1153057304226037780) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 113811198828687) (lf 3318163) (lf 8117414153830718210074) (lf 113811198828687)) (node (lf 1466531) (lf 1144024269602144328) (lf 1466531) (lf 1466531)) (node (lf 14295916693) (lf 7084387488397454164012) (lf 14295916693) (lf 14295916693)) (node (lf 2023603) (lf 936857586157355078) (lf 2023603) (lf 2023603))) (node (node (lf 1515673) (lf 13422911560) (lf 9445669823322025230406) (lf 1515673)) (node (lf 1548349) (lf 131951596797976) (lf 1548349) (lf 1548349)) (node (lf 68725718605853) (lf 9298194943326812946490) (lf 68725718605853) (lf 68725718605853)) (node (lf 114852675792889672658419772) (lf 8707556831907562078216) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 14966579351) (lf 1134992877333479452) (lf 14966579351) (lf 14966579351)) (node (lf 17114325179) (lf 136352327729216) (lf 17114325179) (lf 17114325179)) (node (lf 17248821469) (lf 806225706286743560) (lf 17248821469) (lf 17248821469)) (node (lf 141304224751841) (lf 120955675049996) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 2617368583) (lf 3178813) (lf 8117261028144852451348) (lf 2617368583)) (node (lf 3288719375) (lf 1144021519816441908) (lf 3288719375) (lf 3288719375)) (node (lf 14027432077) (lf 9297969753449839362088) (lf 14027432077) (lf 14027432077)) (node (lf 8523669551) (lf 1112518860668239898) (lf 8523669551) (lf 8523669551))) (node (node (lf 46731190542357) (lf 3244399) (lf 108863462883376) (lf 46731190542357)) (node (lf 417815) (lf 1008923973604081750) (lf 417815) (lf 417815)) (node (lf 122609976631495) (lf 9371972904725949218860) (lf 122609976631495) (lf 122609976631495)) (node (lf 7852433461) (lf 1153035862407045200) (lf 7852433461) (lf 7852433461))) (node (node (lf 8043492070650799079562) (lf 17046790270) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 68723839311901) (lf 109962437656616) (lf 68723839311901) (lf 68723839311901)) (node (lf 8265136760400524181660) (lf 9372062987713613070400) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 139104127525053) (lf 8117414143935113560072) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 15101075613) (lf 1080971123556745246) (lf 15101075613) (lf 15101075613)) (node (lf 106115557171377) (lf 131956697071716) (lf 106115557171377) (lf 106115557171377)) (node (lf 134156258156770) (lf 1153019920025387016) (lf 134156258156770) (lf 134156258156770)) (node (lf 3252619) (lf 9445624755439914237964) (lf 3252619) (lf 3252619)))) (node (node (node (lf 9740205152083657170950) (lf 3162439) (lf 7305757411287486660628) (lf 9740205152083657170950)) (node (lf 62125695688749) (lf 954868683447631936) (lf 62125695688749) (lf 62125695688749)) (node (lf 14966989007) (lf 9298113868637915480104) (lf 14966989007) (lf 14966989007)) (node (lf 7583965233) (lf 14765416540) (lf 7583965233) (lf 7583965233))) (node (node (lf 7822230220957683957892) (lf 3539321) (lf 140750776959046) (lf 7822230220957683957892)) (node (lf 2023575) (lf 1080987068958376032) (lf 2023575) (lf 2023575)) (node (lf 14295834777) (lf 8486511175887282241582) (lf 14295834777) (lf 14295834777)) (node (lf 2040055) (lf 8117197971152999383048) (lf 2040055) (lf 2040055))) (node (node (lf 10537361557) (lf 963853892469833752) (lf 10537361557) (lf 10537361557)) (node (lf 106115557138605) (lf 125355869110316) (lf 106115557138605) (lf 106115557138605)) (node (lf 140202833862871) (lf 8855446078252865290324) (lf 140202833862871) (lf 140202833862871)) (node (lf 1148555360443547838) (lf 5460875833932270125068) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 15503532199) (lf 1008913530189774888) (lf 15503532199) (lf 15503532199)) (node (lf 178127595175940) (lf 8855446045267516456984) (lf 178127595175940) (lf 178127595175940)) (node (lf 6913040457) (lf 1112511163147206668) (lf 6913040457) (lf 6913040457)) (node (lf 3293453) (lf 7674512145478718750734) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1335429) (lf 3293467) (lf 129751902421006) (lf 1335429)) (node (lf 3959808045) (lf 1116999921515298860) (lf 3959808045) (lf 3959808045)) (node (lf 663625) (lf 9297996768450533867548) (lf 663625) (lf 663625)) (node (lf 15906726115) (lf 792714901700608020) (lf 15906726115) (lf 15906726115))) (node (node (lf 918820095354028164) (lf 3408215) (lf 114359544709146) (lf 918820095354028164)) (node (lf 8855301943827497320616) (lf 963880284506996808) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 6107603027) (lf 6862972516317008347180) (lf 6107603027) (lf 6107603027)) (node (lf 958547) (lf 999895882286219312) (lf 958547) (lf 958547))) (node (node (lf 1261038683667202056) (lf 13087522846) (lf 8707854091473201627184) (lf 1261038683667202056)) (node (lf 16711622809) (lf 1117024662070427760) (lf 16711622809) (lf 16711622809)) (node (lf 14832853203) (lf 8412580087702768582708) (lf 14832853203) (lf 14832853203)) (node (lf 17114816731) (lf 7674512142180183867400) (lf 17114816731) (lf 17114816731))) (node (node (lf 1302559) (lf 837755301926486044) (lf 1302559) (lf 1302559)) (node (lf 8523358271) (lf 139650057355316) (lf 8523358271) (lf 8523358271)) (node (lf 15101321437) (lf 9372063014101892137072) (lf 15101321437) (lf 15101321437)) (node (lf 70926620958785) (lf 6493947545257412608012) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 73733) (lf 3375413) (lf 8707800029585975410702) (lf 73733)) (node (lf 59927477723149) (lf 954870335466537012) (lf 59927477723149) (lf 59927477723149)) (node (lf 1695939) (lf 8486276985408123666472) (lf 1695939) (lf 1695939)) (node (lf 139104396091621) (lf 792718200235491354) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 927837191354310794) (lf 3490145) (lf 8191246166121964421146) (lf 927837191354310794)) (node (lf 93091568025198314593337364) (lf 1008922877850550356) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16443416725) (lf 9298023798844391161900) (lf 16443416725) (lf 16443416725)) (node (lf 1859795) (lf 1062958375723958342) (lf 1859795) (lf 1859795))) (node (node (lf 32437673631771) (lf 14362894422) (lf 8707863110767084290118) (lf 32437673631771)) (node (lf 68723839311931) (lf 105563585773596) (lf 68723839311931) (lf 68723839311931)) (node (lf 68725718556701) (lf 8855337980866691924032) (lf 68725718556701) (lf 68725718556701)) (node (lf 141304224768221) (lf 108860778528776) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 87421577519247) (lf 878296495940796446) (lf 87421577519247) (lf 87421577519247)) (node (lf 1581121) (lf 125357748158536) (lf 1581121) (lf 1581121)) (node (lf 17248821457) (lf 806241099449761800) (lf 17248821457) (lf 17248821457)) (node (lf 141304224555201) (lf 7305703363693911605260) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 11208302727) (lf 3350935) (lf 103364025614356) (lf 11208302727)) (node (lf 385039) (lf 954865384912748602) (lf 385039) (lf 385039)) (node (lf 1695823) (lf 8265006128515753967656) (lf 1695823) (lf 1695823)) (node (lf 13503584177087937364014) (lf 11811577904) (lf 13503584177087937364014) (lf 13503584177087937364014))) (node (node (lf 83418980732527781374738436) (lf 3342703) (lf 129754184122416) (lf 83418980732527781374738436)) (node (lf 1564857) (lf 1035945575126450262) (lf 1564857) (lf 1564857)) (node (lf 16711868629) (lf 9372080991117006307372) (lf 16711868629) (lf 16711868629)) (node (lf 16712114357) (lf 1153042459476590643) (lf 16712114357) (lf 16712114357))) (node (node (lf 1286173) (lf 756688309610414104) (lf 1286173) (lf 1286173)) (node (lf 68723570745373) (lf 126455112319016) (lf 68723570745373) (lf 68723570745373)) (node (lf 9298167940976408625308) (lf 8855446071655795523656) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 9445872513899808129212) (lf 8707754990291166740488) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1008911880251736216) (lf 1144001176099864606) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 17248559293) (lf 139654083887216) (lf 17248559293) (lf 17248559293)) (node (lf 16376496357) (lf 639588120886624268) (lf 16376496357) (lf 16376496357)) (node (lf 3416479) (lf 9445669791436188024844) (lf 3416479) (lf 3416479)))) (node (node (node (lf 110512261243017) (lf 3342663) (lf 8191246162823429537812) (lf 110512261243017)) (node (lf 62126769446957) (lf 1008913531800387648) (lf 62126769446957) (lf 62126769446957)) (node (lf 14966972559) (lf 9150593959243499175976) (lf 14966972559) (lf 14966972559)) (node (lf 70926084186161) (lf 15839158380) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 5838725143) (lf 3391869) (lf 140751448047696) (lf 5838725143)) (node (lf 3825639465) (lf 1135030264486920288) (lf 3825639465) (lf 3825639465)) (node (lf 16711950489) (lf 9150611976940543574062) (lf 16711950489) (lf 16711950489)) (node (lf 2039929) (lf 5460875831733246869512) (lf 2039929) (lf 2039929))) (node (node (lf 86322065875085) (lf 1026927927625547800) (lf 86322065875085) (lf 86322065875085)) (node (lf 139101174472877) (lf 102266258800686) (lf 139101174472877) (lf 139101174472877)) (node (lf 8265145767599913156766) (lf 8855446079352376918102) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 70927023841377) (lf 7305550241306580729868) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 15503581351) (lf 1134999474403246120) (lf 15503581351) (lf 15503581351)) (node (lf 12027736550504854519879) (lf 7822176177757792567324) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 7584145449) (lf 806225706689396750) (lf 7584145449) (lf 7584145449)) (node (lf 3244303) (lf 9445399576558056931342) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1335431) (lf 3408159) (lf 8117360104038119899150) (lf 1335431)) (node (lf 163831125213218) (lf 900827139535339566) (lf 163831125213218) (lf 163831125213218)) (node (lf 14027399367) (lf 8855446047466539712540) (lf 14027399367) (lf 14027399367)) (node (lf 68727060930661) (lf 936847138716516372) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1171471) (lf 3195229) (lf 140747824168986) (lf 1171471)) (node (lf 1080969475564863656) (lf 1026930679290298440) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 14430134419) (lf 8855220876281263800364) (lf 14430134419) (lf 14430134419)) (node (lf 2023669) (lf 891816085010481203) (lf 2023669) (lf 2023669))) (node (node (lf 1253527) (lf 13087637548) (lf 8117459208518689669180) (lf 1253527)) (node (lf 94905178124558541550665754) (lf 1144046259834699888) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16846151899) (lf 8486367067296275890234) (lf 16846151899) (lf 16846151899)) (node (lf 9372081034554964132026) (lf 9445399573259522048008) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 52228882882575) (lf 954870333855924252) (lf 52228882882575) (lf 52228882882575)) (node (lf 8523341871) (lf 125356808634426) (lf 8523341871) (lf 8523341871)) (node (lf 141302345490641) (lf 135802302988339) (lf 141302345490641) (lf 141302345490641)) (node (lf 141304359002353) (lf 8117261023746805940236) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 9463472261) (lf 3522869) (lf 9445723835731228196878) (lf 9463472261)) (node (lf 130304812884109) (lf 1026919680415924276) (lf 130304812884109) (lf 130304812884109)) (node (lf 1794243) (lf 8264925063722461151272) (lf 1794243) (lf 1794243)) (node (lf 9298240007368016167116) (lf 1112492472388780058) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 10134659219) (lf 3309929) (lf 8191291202118238208026) (lf 10134659219)) (node (lf 846777897163571348) (lf 1035944475614822484) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 12618104422856248672278) (lf 9150485875051465343020) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2007157) (lf 990906273405468723) (lf 2007157) (lf 2007157))) (node (node (lf 10404224882845128286226) (lf 15302418532) (lf 8707854109065387671632) (lf 10404224882845128286226)) (node (lf 33539064438813) (lf 131951865233436) (lf 33539064438813) (lf 33539064438813)) (node (lf 12839492372788973043740) (lf 9371954901322555981888) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 141304224719085) (lf 129751499767816) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 8191210140077751713934) (lf 900806796221415454) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 11806492703664705601592) (lf 123159530176596) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 15772475619) (lf 936847137911209992) (lf 15772475619) (lf 15772475619)) (node (lf 9482770506747171700928) (lf 8707655913298387664908) (lf 9482770506747171700928) (lf 9482770506747171700928)))) (node (node (node (lf 13355835527) (lf 3522881) (lf 122055723565076) (lf 13355835527)) (node (lf 855780697969049742) (lf 1026927929907249210) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 5436465167) (lf 7822320299542938452008) (lf 5436465167) (lf 5436465167)) (node (lf 8657969261) (lf 12617932860) (lf 8657969261) (lf 8657969261))) (node (node (lf 117108525703317) (lf 3506547) (lf 120958896275516) (lf 117108525703317)) (node (lf 1564851) (lf 1135024766928781398) (lf 1564851) (lf 1564851)) (node (lf 15101255833) (lf 8412616113201252728878) (lf 15101255833) (lf 15101255833)) (node (lf 16443547861) (lf 5239505895649074839560) (lf 16443547861) (lf 16443547861))) (node (node (lf 33537051025421) (lf 810731505138958360) (lf 33537051025421) (lf 33537051025421)) (node (lf 106115557187765) (lf 139649252048936) (lf 106115557187765) (lf 106115557187765)) (node (lf 53332690001951) (lf 9298185943824139583560) (lf 53332690001951) (lf 53332690001951)) (node (lf 8658083935) (lf 8707800026287440527368) (lf 8658083935) (lf 8658083935))) (node (node (lf 124256760676515) (lf 878300894658461736) (lf 124256760676515) (lf 124256760676515)) (node (lf 17248559281) (lf 8855139800492854706200) (lf 17248559281) (lf 17248559281)) (node (lf 127008828350631) (lf 16577036300) (lf 127008828350631) (lf 127008828350631)) (node (lf 3178761) (lf 8707863078881247084556) (lf 3178761) (lf 3178761)))) (node (node (node (lf 7379454317793297612932) (lf 3260747) (lf 8191291198819703324692) (lf 7379454317793297612932)) (node (lf 11216124835161333661736) (lf 1035935129564659776) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 1513271052884099144) (lf 8855464068462118993960) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 7583965233) (lf 17181892736) (lf 7583965233) (lf 7583965233))) (node (node (lf 14429642899) (lf 3359103) (lf 129757271130206) (lf 14429642899)) (node (lf 4362543129) (lf 1080989267981631588) (lf 4362543129) (lf 4362543129)) (node (lf 1117015867253227672) (lf 9372026949020989390894) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 17249018041) (lf 6936615357632695353352) (lf 17249018041) (lf 17249018041))) (node (node (lf 121508719730843) (lf 1080971123154092056) (lf 121508719730843) (lf 121508719730843)) (node (lf 139100905971869) (lf 131953073193006) (lf 139100905971869) (lf 139100905971869)) (node (lf 9371950412022486253726) (lf 9371981940512506298464) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 70927023808577) (lf 8707502790911056789516) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 2751782921) (lf 878300894926897196) (lf 2751782921) (lf 2751782921)) (node (lf 8486466157489772093634) (lf 6641602571436743295004) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 8121098341) (lf 1112485874513608718) (lf 8121098341) (lf 8121098341)) (node (lf 3195157) (lf 7305604285601620901902) (lf 3195157) (lf 3195157)))))) (node (node (node (node (node (lf 155655) (lf 3424537) (lf 9445426598155821203470) (lf 155655)) (node (lf 101716705222793) (lf 963877534184423468) (lf 101716705222793) (lf 101716705222793)) (node (lf 1646665) (lf 9297933718055750565916) (lf 1646665) (lf 1646665)) (node (lf 6778593321) (lf 990869989521514510) (lf 6778593321) (lf 6778593321))) (node (node (lf 1269899) (lf 3244369) (lf 9445723839029763080212) (lf 1269899)) (node (lf 132503030849705) (lf 1135012668542779456) (lf 132503030849705) (lf 132503030849705)) (node (lf 1008921229322191048) (lf 9371981909726180720680) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 141303419117745) (lf 1112497971423395888) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1253401) (lf 3211649) (lf 8117459201921619902512) (lf 1253401)) (node (lf 12416622761) (lf 1144039662764933220) (lf 12416622761) (lf 12416622761)) (node (lf 6376104027) (lf 8412553066105004310580) (lf 6376104027) (lf 6376104027)) (node (lf 8523833435) (lf 8707502788712033533960) (lf 8523833435) (lf 8523833435))) (node (node (lf 14832345229) (lf 1144021517937393688) (lf 14832345229) (lf 14832345229)) (node (lf 9298023808194401632412) (lf 105565196386356) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 70925010313297) (lf 9150621013826612281444) (lf 70925010313297) (lf 70925010313297)) (node (lf 70926889590881) (lf 7305577262904345001996) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 1335443) (lf 3260715) (lf 7674737325460087685134) (lf 1335443)) (node (lf 7315267629) (lf 1026927929101942830) (lf 7315267629) (lf 7315267629)) (node (lf 745551) (lf 9372062967922403770396) (lf 745551) (lf 745551)) (node (lf 1639378441600868396) (lf 1112518860265586708) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 1216014783430770703) (lf 3162463) (lf 8191147086930162090010) (lf 1216014783430770703)) (node (lf 417811) (lf 1135017066589290568) (lf 417811) (lf 417811)) (node (lf 6241820693) (lf 8264952087519248678956) (lf 6241820693) (lf 6241820693)) (node (lf 2056439) (lf 999902477677985843) (lf 2056439) (lf 2056439))) (node (node (lf 10268876937) (lf 13087752250) (lf 8117504250012521594950) (lf 10268876937)) (node (lf 9224227824150620029082) (lf 1144052853146370172) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 68725987057755) (lf 9298122885732774887482) (lf 68725987057755) (lf 68725987057755)) (node (lf 70926889361469) (lf 7674539163777948139528) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 12819095707) (lf 1080949681804935196) (lf 12819095707) (lf 12819095707)) (node (lf 17114341567) (lf 109964048269376) (lf 17114341567) (lf 17114341567)) (node (lf 1843421) (lf 1112466082901360648) (lf 1843421) (lf 1843421)) (node (lf 141304358904001) (lf 103363488743436) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 1006706695) (lf 3522871) (lf 6936669407425293664276) (lf 1006706695)) (node (lf 129754989961356) (lf 1135006071473012788) (lf 129754989961356) (lf 129754989961356)) (node (lf 8634058124478226382986) (lf 9371729708147047514152) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 9298240007367613317292) (lf 990876586591281178) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1220629) (lf 3309933) (lf 8707863086577828479002) (lf 1220629)) (node (lf 516153) (lf 1135023667417153620) (lf 516153) (lf 516153)) (node (lf 14967038151) (lf 9371954890327439704108) (lf 14967038151) (lf 14967038151)) (node (lf 8389566549) (lf 1062963873282097232) (lf 8389566549) (lf 8389566549))) (node (node (lf 102815008792731) (lf 16644595832) (lf 9445795937305731367006) (lf 102815008792731)) (node (lf 68723839311925) (lf 95668786282536) (lf 68723839311925) (lf 68723839311925)) (node (lf 139103322218709) (lf 9298239982621621616704) (lf 139103322218709) (lf 139103322218709)) (node (lf 141304224522429) (lf 8191147077034557440008) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 15101075615) (lf 1008913529518686238) (lf 15101075615) (lf 15101075615)) (node (lf 12953575601) (lf 138553498501216) (lf 12953575601) (lf 12953575601)) (node (lf 893029) (lf 1112511162878771208) (lf 893029) (lf 893029)) (node (lf 3162371) (lf 8117459182130410602508) (lf 3162371) (lf 3162371)))) (node (node (node (lf 9740205143286557491204) (lf 3260741) (lf 8117360107336654782484) (lf 9740205143286557491204)) (node (lf 104465350049934) (lf 1144021520219095098) (lf 104465350049934) (lf 104465350049934)) (node (lf 6375989263) (lf 9150485872852442087464) (lf 6375989263) (lf 6375989263)) (node (lf 925745) (lf 13959618640) (lf 925745) (lf 925745))) (node (node (lf 7822122132367603810436) (lf 3424633) (lf 120959567364166) (lf 7822122132367603810436)) (node (lf 2023615) (lf 1035951068926492768) (lf 2023615) (lf 2023615)) (node (lf 16711950549) (lf 9371846805035894243374) (lf 16711950549) (lf 16711950549)) (node (lf 1040503) (lf 6936606350433440595976) (lf 1040503) (lf 1040503))) (node (node (lf 51131384569877) (lf 900803497686532120) (lf 51131384569877) (lf 51131384569877)) (node (lf 103916399599773) (lf 109962706092076) (lf 103916399599773) (lf 103916399599773)) (node (lf 105785658228184424664186958) (lf 9150666034429723279432) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 1153061709118619838) (lf 8707863076682223829000) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 11342766243) (lf 954855489308098600) (lf 11342766243) (lf 11342766243)) (node (lf 6778691657) (lf 7379508360984463310872) (lf 6778691657) (lf 6778691657)) (node (lf 1108012517094375590) (lf 990868890009886732) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3195149) (lf 6493920524759159963662) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1106053) (lf 3195163) (lf 114358739402766) (lf 1106053)) (node (lf 828759099802173576) (lf 1035935128222482476) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 5436416071) (lf 7379508363183486566428) (lf 5436416071) (lf 5436416071)) (node (lf 8120770601) (lf 1062927585371848718) (lf 8120770601) (lf 8120770601))) (node (node (lf 147337511141389) (lf 3391829) (lf 96767358402586) (lf 147337511141389)) (node (lf 132504104607917) (lf 954873081494143048) (lf 132504104607917) (lf 132504104607917)) (node (lf 1080987069898653896) (lf 9298275998224501112872) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 1153054011597390000) (lf 990888683031461936) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 1261038683667218452) (lf 10470121500) (lf 8191291214212866113584) (lf 1261038683667218452)) (node (lf 16711688377) (lf 1135033563021803622) (lf 16711688377) (lf 16711688377)) (node (lf 6107586587) (lf 9371783757939645825076) (lf 6107586587) (lf 6107586587)) (node (lf 16980599003) (lf 6493920521460625080328) (lf 16980599003) (lf 16980599003))) (node (node (lf 121508719730837) (lf 878296495806578716) (lf 121508719730837) (lf 121508719730837)) (node (lf 4362592315) (lf 131953475846196) (lf 4362592315) (lf 4362592315)) (node (lf 15101321437) (lf 9298240003512342544486) (lf 15101321437) (lf 15101321437)) (node (lf 70926889394241) (lf 8707529812508821061644) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 1089541) (lf 3211569) (lf 9445624756539425865742) (lf 1089541)) (node (lf 33538393350157) (lf 864790093830291508) (lf 33538393350157) (lf 33538393350157)) (node (lf 1794253) (lf 7379472340983537303592) (lf 1794253) (lf 1794253)) (node (lf 139104396091627) (lf 10335182874) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 783713206178758790) (lf 3342687) (lf 8707709964190497603610) (lf 783713206178758790)) (node (lf 1466515) (lf 963886877818667092) (lf 1466515) (lf 1466515)) (node (lf 121510330785941) (lf 8855274919476792344620) (lf 121510330785941) (lf 121510330785941)) (node (lf 2056419) (lf 1112503470458011718) (lf 2056419) (lf 2056419))) (node (node (lf 12416393353) (lf 13423370312) (lf 8191345269503022563398) (lf 12416393353)) (node (lf 35738222026805) (lf 92369446043676) (lf 35738222026805) (lf 35738222026805)) (node (lf 68725987057749) (lf 9150666026733141884986) (lf 68725987057749) (lf 68725987057749)) (node (lf 114852675792889672658288700) (lf 9445426594857286320136) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12819095695) (lf 1144000076588236828) (lf 12819095695) (lf 12819095695)) (node (lf 12819226783) (lf 138551351017536) (lf 12819226783) (lf 12819226783)) (node (lf 17248821457) (lf 666607519627640840) (lf 17248821457) (lf 17248821457)) (node (lf 141304224751809) (lf 122055186694156) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 4764852231) (lf 3277117) (lf 8707556838504631844884) (lf 4764852231)) (node (lf 401455) (lf 864793392365174842) (lf 401455) (lf 401455)) (node (lf 15906611405) (lf 7084387486198430908456) (lf 15906611405) (lf 15906611405)) (node (lf 1648386740367179854) (lf 1153006175592538138) (lf 1648386740367179854) (lf 1648386740367179854))) (node (node (lf 46732801155093) (lf 3260783) (lf 114361021104176) (lf 46732801155093)) (node (lf 516119) (lf 1008923977362178134) (lf 516119) (lf 516119)) (node (lf 9076798001593970114710) (lf 9150620983040286703660) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980582645) (lf 1153057308252569680) (lf 16980582645) (lf 16980582645))) (node (node (lf 8043618172539944263818) (lf 17047249022) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 33538661785629) (lf 117659019165736) (lf 33538661785629) (lf 33538661785629)) (node (lf 9298167940976811344028) (lf 9372081002112122585152) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 9445872513900345131228) (lf 7674737322161552801800) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 15101075609) (lf 1116979578335592478) (lf 15101075609) (lf 15101075609)) (node (lf 12953559225) (lf 136354743648356) (lf 12953559225) (lf 12953559225)) (node (lf 15839568098) (lf 1153057303420731400) (lf 15839568098) (lf 15839568098)) (node (lf 3260675) (lf 8117504218126684389388) (lf 3260675) (lf 3260675)))) (node (node (node (lf 9740205152083657170948) (lf 3211591) (lf 8117414150532183326740) (lf 9740205152083657170948)) (node (lf 35737416622121) (lf 954870336271843392) (lf 35737416622121) (lf 35737416622121)) (node (lf 14027448463) (lf 8855401018067335692328) (lf 14027448463) (lf 14027448463)) (node (lf 7584194641) (lf 16577691740) (lf 7584194641) (lf 7584194641))) (node (node (lf 7822230220957885309060) (lf 3187075) (lf 120960238452816) (lf 7822230220957885309060)) (node (lf 9076653869361316282518) (lf 1117015862219309152) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 16711852185) (lf 8855446057362144362542) (lf 16711852185) (lf 16711852185)) (node (lf 2089207) (lf 8190984947447971807240) (lf 2089207) (lf 2089207))) (node (node (lf 10537361549) (lf 1008889888743620632) (lf 10537361549) (lf 10537361549)) (node (lf 106115557138589) (lf 126455380754476) (lf 106115557138589) (lf 106115557138589)) (node (lf 140202833862815) (lf 9298185950421209350228) (lf 140202833862815) (lf 140202833862815)) (node (lf 2105473) (lf 78074720927756) (lf 2105473) (lf 2105473))) (node (node (lf 11745419427) (lf 1026927928699289640) (lf 11745419427) (lf 11745419427)) (node (lf 178127595274244) (lf 9372026936926361485336) (lf 178127595274244) (lf 178127595274244)) (node (lf 6913040425) (lf 1062947927746248716) (lf 6913040425) (lf 6913040425)) (node (lf 3326221) (lf 8117234003248553295886) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1597573) (lf 3326235) (lf 140747018862606) (lf 1597573)) (node (lf 1342104577880981538) (lf 1135001673426501676) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 5436416009) (lf 8855301932278463594524) (lf 5436416009) (lf 5436416009)) (node (lf 16846266603) (lf 846758097833058324) (lf 16846266603) (lf 16846266603))) (node (node (lf 918828891447050372) (lf 3424599) (lf 120956614574106) (lf 918828891447050372)) (node (lf 1080961229026328744) (lf 1008916277022687304) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 14430150867) (lf 7379481350381815316524) (lf 14430150867) (lf 14430150867)) (node (lf 958515) (lf 1062946276330856496) (lf 958515) (lf 958515))) (node (node (lf 10268893333) (lf 11275427880) (lf 8707863098672456384560) (lf 10268893333)) (node (lf 1531963) (lf 1135039056821846128) (lf 1531963) (lf 1531963)) (node (lf 16846135515) (lf 8486367063997741006900) (lf 16846135515) (lf 16846135515)) (node (lf 17114816699) (lf 8117233999950018412552) (lf 17114816699) (lf 17114816699))) (node (node (lf 17044242358287) (lf 878304192388087836) (lf 17044242358287) (lf 17044242358287)) (node (lf 4228341791) (lf 105565599039546) (lf 4228341791) (lf 4228341791)) (node (lf 15101321425) (lf 9372081028500401651824) (lf 15101321425) (lf 15101321425)) (node (lf 70926084087873) (lf 6936669403027247153164) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 1409392645) (lf 3391797) (lf 9445669792535699652622) (lf 1409392645)) (node (lf 103915728511117) (lf 963869285632622644) (lf 103915728511117) (lf 103915728511117)) (node (lf 1794255) (lf 9150359772062875484200) (lf 1794255) (lf 1794255)) (node (lf 132507057823917) (lf 1112485875318915098) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 7600842271574514024582) (lf 3514795) (lf 8707755000186771390490) (lf 7600842271574514024582)) (node (lf 11363716797751741530132) (lf 1026937272601968724) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 134705007206549) (lf 8412616112101741101100) (lf 134705007206549) (lf 134705007206549)) (node (lf 1859763) (lf 1112518863621029958) (lf 1859763) (lf 1859763))) (node (node (lf 50029859676187) (lf 15033524320) (lf 9445732873716808532038) (lf 50029859676187)) (node (lf 33539064504365) (lf 109961632350236) (lf 33539064504365) (lf 33539064504365)) (node (lf 12839492374438441861204) (lf 9298059838636526469184) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 141304224768189) (lf 114358336749576) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 105014032031887) (lf 810734803673841694) (lf 105014032031887) (lf 105014032031887)) (node (lf 70922862567473) (lf 126457259802696) (lf 70922862567473) (lf 70922862567473)) (node (lf 6913040483) (lf 846775145363636232) (lf 6913040483) (lf 6913040483)) (node (lf 141303956250817) (lf 7674638245168773726220) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 13355786375) (lf 3375425) (lf 108861583835156) (lf 13355786375)) (node (lf 3154436111) (lf 954870335869190202) (lf 3154436111) (lf 3154436111)) (node (lf 5436465223) (lf 8855301938875533361192) (lf 5436465223) (lf 5436465223)) (node (lf 1648386739695894574) (lf 12013928496) (lf 1648386739695894574) (lf 1648386739695894574))) (node (node (lf 83418980840616371454885892) (lf 3359091) (lf 140749300564016) (lf 83418980840616371454885892)) (node (lf 1515687) (lf 1080981571400237142) (lf 1515687) (lf 1515687)) (node (lf 14430150809) (lf 7084387489496965791790) (lf 14430150809) (lf 14430150809)) (node (lf 16980549861) (lf 1153042462899437660) (lf 16980549861) (lf 16980549861))) (node (node (lf 15944730714125) (lf 774702708119928856) (lf 15944730714125) (lf 15944730714125)) (node (lf 95507501207548606221221916) (lf 131952670539816) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 1826911) (lf 8486529204579442917448) (lf 1826911) (lf 1826911)) (node (lf 9335178535360133824700) (lf 9445624753240890982408) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 123158188507292) (lf 1144021518340046878) (lf 123158188507292) (lf 123158188507292)) (node (lf 12953526449) (lf 138555109113976) (lf 12953526449) (lf 12953526449)) (node (lf 1892455) (lf 9395658764) (lf 1892455) (lf 1892455)) (node (lf 3514795) (lf 8191345237617185357836) (lf 3514795) (lf 3514795)))) (node (node (node (lf 756688309476966532) (lf 3162443) (lf 8707754996888236507156) (lf 756688309476966532)) (node (lf 62126769446953) (lf 1026926277485690944) (lf 62126769446953) (lf 62126769446953)) (node (lf 1712209) (lf 9298167911833444024360) (lf 1712209) (lf 1712209)) (node (lf 62129722499121) (lf 15838666860) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10671562903) (lf 3416479) (lf 122060555403356) (lf 10671562903)) (node (lf 3825639449) (lf 1144037459983581280) (lf 3825639449) (lf 3825639449)) (node (lf 16711753881) (lf 8855473078959908634670) (lf 16711753881) (lf 16711753881)) (node (lf 13872528070710259515448) (lf 5682236760618164142088) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 103914386186389) (lf 1035911486507892760) (lf 103914386186389) (lf 103914386186389)) (node (lf 139101174472861) (lf 105564793733166) (lf 139101174472861) (lf 139101174472861)) (node (lf 9371954918371161194654) (lf 8855464099248444571744) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 70927023841345) (lf 7674485122781442850828) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 15503515783) (lf 1135014319756378152) (lf 15503515783) (lf 15503515783)) (node (lf 12027664488512367419398) (lf 8264898035527627112476) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 8121016393) (lf 9529876494) (lf 8121016393) (lf 8121016393)) (node (lf 3293455) (lf 84671925010446) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 1597575) (lf 3490079) (lf 8191147080333092323342) (lf 1597575)) (node (lf 163831125229602) (lf 963865987097739310) (lf 163831125229602) (lf 163831125229602)) (node (lf 114912455614601) (lf 9371954881531346681884) (lf 114912455614601) (lf 114912455614601)) (node (lf 62129722662957) (lf 1112503467102568468) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 43433863667727) (lf 3244381) (lf 6936768489915630878746) (lf 43433863667727)) (node (lf 1466419) (lf 1035937874786959432) (lf 1466419) (lf 1466419)) (node (lf 8043744303020015894674) (lf 9150368781461153497132) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2056437) (lf 891816092325429308) (lf 2056437) (lf 2056437))) (node (node (lf 10268876937) (lf 13087653934) (lf 8191246184813662093372) (lf 10268876937)) (node (lf 105016045559963) (lf 1135043454868357240) (lf 105016045559963) (lf 105016045559963)) (node (lf 14967070875) (lf 8855301948771138011194) (lf 14967070875) (lf 14967070875)) (node (lf 2072701) (lf 84671522357256) (lf 2072701) (lf 2072701))) (node (node (lf 10551960982613777399830) (lf 963877533110681628) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8523341855) (lf 126456320278586) (lf 8523341855) (lf 8523341855)) (node (lf 15101321425) (lf 135802974158899) (lf 15101321425) (lf 15101321425)) (node (lf 141304359002305) (lf 8191048000041778364428) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 10000343173) (lf 3359031) (lf 8707863079980758712334) (lf 10000343173)) (node (lf 103365905588364) (lf 1026927929504596020) (lf 103365905588364) (lf 103365905588364)) (node (lf 1925315) (lf 8486285992607378423848) (lf 1925315) (lf 1925315)) (node (lf 9298240007368016167084) (lf 891797393312735258) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 10403094675) (lf 3178861) (lf 9445669799132769419290) (lf 10403094675)) (node (lf 1098981675520925874) (lf 1080980471888609364) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 12618104419007622332438) (lf 8265096202707324796972) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 8389599349) (lf 1112510068198965328) (lf 8389599349) (lf 8389599349))) (node (node (lf 10404368998033204142098) (lf 15436636262) (lf 9445723872015111913552) (lf 10404368998033204142098)) (node (lf 68723570860077) (lf 136349911810076) (lf 68723570860077) (lf 68723570860077)) (node (lf 12839492374438441811996) (lf 8855464081656258527296) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 141304224719069) (lf 140746616209416) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10671595673) (lf 900827138461597726) (lf 10671595673) (lf 10671595673)) (node (lf 11806492703664705601584) (lf 131955623329876) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 15504007331) (lf 990866690986631176) (lf 15504007331) (lf 15504007331)) (node (lf 9482770506747171569856) (lf 9445525676248111906828) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 13355901063) (lf 3547567) (lf 129752305074196) (lf 13355901063)) (node (lf 104465417232550) (lf 1080971125435793466) (lf 104465417232550) (lf 104465417232550)) (node (lf 6375989319) (lf 8265042157312772997160) (lf 6375989319) (lf 6375989319)) (node (lf 7584194641) (lf 13289021510) (lf 7584194641) (lf 7584194641))) (node (node (lf 117110136316053) (lf 3539315) (lf 122058407919676) (lf 117110136316053)) (node (lf 1466535) (lf 1144031962425442390) (lf 1466535) (lf 1466535)) (node (lf 16711868617) (lf 8486403089496225153070) (lf 16711868617) (lf 16711868617)) (node (lf 16443547829) (lf 5460866824533992112136) (lf 16443547829) (lf 16443547829))) (node (node (lf 51129237069837) (lf 878300893584719896) (lf 51129237069837) (lf 51129237069837)) (node (lf 106115557187757) (lf 95669054717996) (lf 106115557187757) (lf 106115557187757)) (node (lf 69825498701855) (lf 9371972920119112007752) (lf 69825498701855) (lf 69825498701855)) (node (lf 115457138711704186634616894) (lf 9445669789237164769288) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1368103) (lf 837761898996252712) (lf 1368103) (lf 1368103)) (node (lf 9445602264933595545776) (lf 7084324427007554584600) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 135255434215622) (lf 806241099718197260) (lf 135255434215622) (lf 135255434215622)) (node (lf 3211529) (lf 9445732841830971326476) (lf 3211529) (lf 3211529)))) (node (node (node (lf 900812294652502150) (lf 3293515) (lf 8707800032884510294036) (lf 900812294652502150)) (node (lf 97318524526761) (lf 1080969473014235200) (lf 97318524526761) (lf 97318524526761)) (node (lf 1513271053890756686) (lf 9150611973642008690728) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 70926083956785) (lf 846773490995847216) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 10671546503) (lf 3383707) (lf 140752387571806) (lf 10671546503)) (node (lf 8120705081) (lf 1117018065000661092) (lf 8120705081) (lf 8120705081)) (node (lf 1117010369560772760) (lf 7084387492795500675124) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 1153058410315284664) (lf 7305550239107557474312) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10537312397) (lf 1116999920173121560) (lf 10537312397) (lf 10537312397)) (node (lf 139100905906333) (lf 136351119769646) (lf 139100905906333) (lf 139100905906333)) (node (lf 1843297) (lf 9150666047623862812768) (lf 1843297) (lf 1843297)) (node (lf 70927023743073) (lf 5682263784414951669772) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 31339370061833) (lf 837764098019508268) (lf 31339370061833) (lf 31339370061833)) (node (lf 7896134315035445444742) (lf 6862963500321660567580) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7584129097) (lf 846754799298174990) (lf 7584129097) (lf 7584129097)) (node (lf 3227925) (lf 7674539167076483022862) (lf 3227925) (lf 3227925)))))))
set_option maxRecDepth 524288 in
private def p38538 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b3406791fd14d2259c2cd81bd137a0e4c4dbc2f5054207f48b982b692db1f6c41f82d092cf03cc16c82d50dd6021c04281111dea3c2c40187db1126455c2ab819b037a26f2178c6ed122e10ec0128021003200444b386ff062a0c2c17884e709b613c40758aaf146e25b41ff8a9300fa25de06791fc85e31bb44b386ff061e0b5417884df12ed0bc637689670dfe0bc418a830f05aa245c00c801100fa26dc26a8976936f1bb437f830b062a0b6416a8087010a008400880eb09f626dc51c8ab312de2a5c06780f100ca2b344e249b78dda1bfc18a84fb06160c3c16c82d5010e02144e989bb145e25743c180f11496475c4db49bb8022008437686ff06160c54075830f05b20b54043808515a629b44b18a69019e03c40328acd13752b4e00880210dda1bfc185831501d60b6416a8087010a1e0c56980f115be27048eb8ac895bf021c04280f1019e470c55589d500ca2b360de84c723f5274e010801101d6110c2198087010a47442a580f113962b6c0678acd150e274c3c181bd0ae22c9a566c78f0a5e2b345344adb958a1e3c53649cb948e1e3c5174967922e1b4436a8967146e28f426f86071461259e36a80110da21b4c3678917088610cc01080191396137c26d84e300fa152c07591e112ce2ade55b8607151d2b360328f1692cf2b344b9860712cd2b36067905b1e1a14bc0328aa694e326143ba898093971b3c34f86ed122e2b6c4e58acd0f1e1dd45388adf1b5f0e9c3b349cb8da62abc36a80110042006427a84f101d625b403e8a93019e019478642f18dda0b5418782f109aa139c4bbca71159a1e3c3c18adb23862b7a178c977061e0b5437682f1155e29b426d8ab30f1e1e0c56291c3159125de185830f05aa1bb45178a3709b628e43c78783148e1f5e8e18a4a85e30084008830b062a03ac187891700321b344bb8ad3019e0bc426f807d238e36ba178c2a105e229c43eb89ca943f20dc3ea8805021d25de18782d705aa245c042897714e2272c8fa81e104ce287a4bbc91712ee1bec18784df23ee29a43038a7723ff16e42e851f7922e25dc16b86ed23ee47e635785e094a31e3c3c188090e222c9a4bbca5100420044185831501d60b6416a8087010a47e40de8976a3ef0b5416980870656136c48b8ad3019e1b3417882d7010a47dc4048a5b23ea07841338a2090130a843c18a650faf043c1978809056a1f5c41d51f785aa1bb43b34ad3862a0c3c16a86ed12c625b426d8a5992de47443c191c3130929460f191f723ea29444e5c2d505a6021c52c832b0e2e1c4456f877715b525de00c801112ee2b4c4e580cf09be01f454f806523c947e6010801106160c54075801923f225dc56980cf09be131c03e8a9f23fb01948fdc40b1e2547e60f191f723ea294416a82d3088610ec0438a5906561c5c2cd857294a30b54169808709be136c2fd8a9714a21e0c1958717155547de1878a7109be17ec53451f58d9a0a84178838f065e0b4441f87db106a0aca8b8c10f05a245c440151f383ea17928f8c6cf0dfd47be1d3870b23d347a43b451ed9262242c0108011121e039c066859b038e479448951eb8d660bba8f4c443087607142ba51e78dbe0b0a42bc8570771479604380851dea3c640cd8f0aa3c71bbc1d8876aa3c32acc57183e7152d477e2048dbaa3bb2a0c3cb8aeea3b71f5c40451d988123cda8ebc5710379454e1559152a3ab0aac37787170d75474e15482be85870aa416151d192de26043c78962a39f049c03e51538e2e454a8e6c083239743548e4c22d1f492c7e3c78b1ea38f019449651c591fe224a8e1c70b0ecd098e77584091dd1098613082e304c5313e2d381230306076a400c8d11001312628c814c857b0aa415e47598eb21a7c3aa4bf397e6312419c8c4ea3830aac3888328a37f0aac19145d58db21d5a2dfc2d122e2215a0f8c6f103e216fc2f045cf8b9e1a842ea4c5998b631543bd8c58a37b34f46c087931b0546ee16a82e30419364e6a28d930eee36528dcc6dd0b951ea63d483a70ed146de0bf91b58106010404a43d987b20f2417751b388aa119422d902720660f848d8c4c707fd22f643486110fa31f4445e51afa31246348d6c8c32357238443251a9861a083c8d3c2e307bd130637584c0a34b1144020818d012910061f08400a3472c8c577878315054686186831103b1467e0f685e48417082c16b821081670214059519d83ea16e42f0519b811a466613c91978fce23c44175195810a02c4059807b00f204041d7831122a945e62099178a32719c48c4515d810645728c8c8ef1041463e1008278a31b171c01a83eca31702343e6c7e90f9a21941f651898b8e18928c3c7eb230b234445051838fa220a28c0c11f01c945fe342848aa2fb11bc133482391e2208a8bdc253014945868b08822a2f301240345177849e086246cc8f711b121b6477886ca2eb1984312517385a220d48b8c8ff107d45be41088ef0fc945b602780a4a2d71f948b4c8ef0fe1459e08d82eea2cb23bc4065163901e458647887f2a2bf231c45687eca2bb113404b515b88de02ca247c4310872121a246c48d0856123a8acc2c9059e0ef245ac8b71169455e24984bca2ab1bc40f682eea2a70eb419543c187260f028a8c1f50bcd453e8a78d8d0c0232128a7c5e90bde32228a6c1ed0bc1452e26780f90a054526179832f0775) (ReplayFast.packedGroup 6 0x26544fa854913222b144c54995810628f44c890cb044a3e9a3eac08705561f524c8c0870a9247044ca8a2d13210d3e4ab898d010e0f1c8df8a690a92285c4878ac5069e28b619e8a2c958b021c04190552122055c7d34abb93d625bc52d8a39066e415451e80cb0a9226824c6ca510a9207544c68a730efa2bdc559c6ef0e1627fe1d98766931b1e443bd87951516278c53f870b0ea218d43028a7692af24dc22184330f221e1c4d38a17131a05542a88957123627ee147894092af021c8e08a9f12ae27fc4fd80cb0672415254fc083047d291e0418b1b156e28624c6cab31319285e15483050581269e54f8a46931b020c50b8549134e263455bc6390489285e041823f142d2ace5598549142e0a3c58b4ab3934e0a3c4c64a9f8f221dec3ca8a8b140629fc38586390ea12a6e31a8750932b0d3c19b89949527280c3ca8a0894e318142e78ae294d328f452cc9eb0f0e27d24e0c9c111c929465238af30f1229ca523c7870f2a2a1a520ca090f0e285a51ec5f90c0a28f43c38ae323fe2b9a51ecb0123fe2c324e5c6ef23dd26ee36b86350b961abc3a7472187661c824bbd04702be41ba41fc6db0ea520de3ec885c906b048c07348078b4e1532402c12b00ed1f6e2d1854c8faf23a440347d587420c8a390c087010a04048eb431b860a1b84178c2a905e1008e011894485e30dc415f402380460bc448b831b056228e437687210dfe0b541878a2f13961e0c3eb47218dda1a7c36789cb148e1dd46d78a4a86370ac425d843b004a006427883ff146217ec52082f50c0e28f217ac6ed0da22abc16b86fe85631bb436a830b0dfd008e17884bb0dda245c21d80250042006400882b100461bfc35086d10da60bd427a84f101d601f41ff8ab7063625cc4bb8a9a8637181c2f785df153d0bd637680230dfe1b4436986cf0d7a1a7c48b82f106361c8417a8ac50eea36bc56442f5922e0bc437680230dfe1af436886cf0da61c8418d869f05ea2c043ba8daf16090bd621984430a9612ec376860705ea13dc553877515560e9c8f442f585ea0ac4010801101d61f546d78a708fab0a8437580f3019e0adc82d88350b061f6c52847218866110c2a5801105ea0ac415086eb00422acc5718af30926181c54b84f701d625bc06782b720b620d439085c510110c6e17a82a1063620fc5598ae315e60d1c15988370faa20143038a9709ee47440798967819e043a41fc31b05ea1e3c56d8b01107e474427b8607154d20fe15080f3019e287c15b449f91ee201218dc4330886152c00882b1004229b45398a77150e14bc1f38a6909ee03ac8e880cf20b5008e48b82f505620bc437586ed0042004416982d5061e1bec18a896709e213ac07589bb004629b453989630d9a033c079849f149e20fc545831b0e161da42ab915714ab224c3ed88d79006043a18dca6d0d9a29cc2218433010e152c543852f209a0c6c4db483f8dd60e644db449f810e0cac3888717150e1dd45454023897600940108443093e0b5416986eb14b203cc0118ab30d9a033c46b86af107e296c38891d515e61ddc57b483f8d9a1bac41f48d7810e0cac52d883f871e26da404c7db11ae1a6a011c0f305ae0b5416982f50dd612ec0438783004620fc1958809151e2b22404c0f30dd61b34067810f1012200c3b487db0aae29464499156907f03cc37586af107e178c24980cf07e2043c25f8445a38a200a011c783004a0084221849f05ea008c357883f0d9a033c22291d514a120fe56d870b159111163c782f505421b34067810f1012200c38587db161a298c41f81e31599008e21d8025003210140108443093e1114043802306561aec2e0878f00c629545318adb071e1b3406789b694ab10ec2198a9314aa1d42549c43b086627143a78a558c6a122c21249c5888610cc52a49bb85e212ec01280210886259c275849f09e20c5437d830f05a6245c17a86ed088a10ec2198023003227142028a93137647444b787970f0625ec4c2870b0d76170431a874f0ea229560c4854c93770b5c16a82d305ea0a84375808701e62aec55989bb15b61e0c0898ac910061c2c3ed832b107e2954566c38f05a12aee07982a10dd6021c24986cd019e044440188050fb61f544498837111e455c15a84a9065a0cbc2c191bf14b52a4e3758a6d14e6258c24986cd019e03cc0888803100a1f6c3ea8893111e455c2c184a8938b259c27584f1062a0c3c16b82f10dda271421085e4946f270440249c58976008400882b101d60b6416a8a3714b22714547c2d705aa47e43b349c5888610ec04380850ae606f4549878315662a3c4e24a9395922754547c0cf23c928de0108011056203ac5368963019e3c324b3c30f05ae0b5417884bb0dda245c21d802500320ffc4b384e7146e17ec5478a7b155e181c53b4a8f8876006401283ff05ae2a3c5498aaf15ce1e0c5884aaf8b72178a549c607160a1e0c5714a8f85ae0b542f28ae70f1e470c5864a3794d22a5c3c78783154e470c555496785e212ec00c8011062a01f4187891705621bb401080eb09f6259c485485990b2270647b883692cf009425d843b00320ffc16b82d505ea0a8437580f312ce2a3c53680651376044c40187db107e0b441ca838f07262b2452a89c10ade274e38b87689377078c2f28aba92cf03cc25d843b003200941ff82d905aa0bd43758087010a)) (q (ReplayFast.packedGroup 6 0x26bc560895d139d26be0e381cf0b36008400881cd01da1de4564895d13a926ae4de894492df26ac3bc89ae85e31b5c18682f092bb021c4ae85b1137625bc334904a92df066c4b749bb8cd241f24aec0cd01a225724b7c08501063db42d3815f1fdd1d9e3b3821100462524541877912de2a2a3b3c21112de1d9a2b6c6ef0ada1da417284ce9263287c15a47678f021e4c01189491645084601182110ece2524498476784221d9c01149b3825601e23b3c30d12821d9c487c6ed23e11d9e3b389448423008c487830d05221a44108843b887610cc4d3c423090d26862638574930304ac0ea490f921e26024c5c423041d261625586ba9303008c4a4894492f70ec44b1c1e904cd25363588752857f0aa418386db057d2526376831323e124c64988aeb16261e5453f4931a3ba24c43c88a7292631e4c3ca8aea925b1b5c54d492185c60b54107490f926e1e54494436186c2468a485c2e30411224e19b90de8dff1bb418986fe907b1bb437f47d5824603923b3c791126d1c8606f854c84d71d544494023907a242c011826b06c21c2c39089eb0dde17e43028ae70faa2b8a390c0230f2a09ac485883d06c21c2c4d34361931626ea135c26b024620f44858023144a07240e2876706c6243c4968123088610cc26b84e10a9a0d84390476784d6072441e890b0046110c21989211342272c1d3870b09ae1d9c2a68752924309ac41e890b00462484496c9cb126e1dec4a6492184d60724091890b088610cc26b854d12411c8604389eb13ce276c4d9872113bd24860438083158a25ec0ac8163122f059c7ce483d9216008c5288a5914420e9c51e87678dde1a7c3b347d98fb220f215ac2a10569242e13584f31216008a489c6ef0e161d92485c91706c3183c496431b91ee223a135c02304d60d8418d891312161dc44a4490b921627e45938789151627145648921019a07344d74921839a2b2459384430866021c0428553135e14d48268fef0b36071c841819b13a9244e0118361063609ac0108011122627e45938789151627144904925924a0442489c023063609ac3be8771150e0084008891312430734073491393ea13943078aa6921726043b889848637242c13589ff039a0d8401186e512620c6c51281c712421b0c48b890f129a244c065839f12c50c6e13589ff039a008400880e513fe09ac0108011039a0c6c073493193fe09ac00c8011126212840e6807723d928961548371060a1b6c1604931922e09ac4ff8931004526f63bc894c926300640088077038e07342cd80210c1e24c4272831b146226f44cc80e5019647924ffc361004624a44fdc77d1299278e3788aae938b13943078aaa86c309ac1b0896f8e161bbc2cd87648eab23fc47143618eaa252413580230f12278c377896f0bf21abc53d85e105c60d824b9c2ab0e2e0caa3aac26b074e1bbc1b0c59b0ed509ae49b836100461e443bd826b0eaa25cc4ff8a1906ea291a4d6c6390eb11d56011878712922644135472181a214c409a904c84d7008c3ca877b0f220d8413586f514a2280c53f8a8b0c721c2c3aa874f06fe1b6427e872103a90d860118361131626b44ddca8b0f2a2bda4d6c02306c2294413589ad13d629cc3c98aeb0c0a26ec57149b790b6239e47488e6935b008c528870b0f2a269e4f1896f8dde17e43028a7b14ee1f562dc85e105c61d9a1b0c26b00461f544d38a250f0e27144db89fb14561f544b789ad06c208545314a258046269c5108a590dea18145128ae309fa1b7451e49c586ba2712512c6ef0c1e17e43028a9715ce2b8c2dc83fb0bbd28864ff8af70ee22bca4ffc7870ef62c9a4e2c9b7138a1e1c53189fb042a28aa4fdc085051209824e2c08514b60f4410a8261144126de4db8aeb0f0e2c5a4dbc7850f222bca4b7c1550faa08841c4896f07421bbc38b8766934f008c13587d506ee0dc44c8896f8022008407289a1136e1dec4b789a7147126de4c28a4b134f032c4bd49a193421dec4d7497b810e020c82d904302be3e023eac9370f0e1dec3ea897b14c629944c8c3a7132925ee49b87870ef625ec4c883a71292265637791c29323021c04189af067a4374848815f1f4d25ee4a68083010e064c4a4802100221c2c3a986d90db603aa1a7c6d70ea509ae221843304d615340c1834e92e71e443bd8b1b051e28621a7c0230dea09ac27e84330886152c2a6834f12e625ec49b8791123627ec54f497b931625ec57b872103b125ee0418795134e280c3a4824692e70ddc1bf8a92869f008c135834e92c703c44db434f869e1dec49b434f8866110c2a589c5069e24da4aac113124b476c475434f810e47043c88795069e1a7c38589851516299450b8a4b066e25ca1a7c08723820d3c3a4892512c60b1615482c4924b255450b8087238225cc4908337124925ce82a8931019e24824aac95512f618d44b9434f810e47043a886db0dae0d3c4aa89738c0a25ca1a7c99113be276c1a789e69323181449d496394da258c5278a2f069f033c19b905484d7008c25984b1069e0624534873b0e9a09ac0ea898b13221e544c68a8a9323008c4c58af7131b1bbc4ff498b8ef61df4539426b80460dd41e883c504d628243bd8957143109ae011826b0ef629c44f5426ba39a262c13580850c0a173c1308a24931727e44abc6ef0ecd0d3e4ab898d142e0d3c3ea8abb0f0e) (q (ReplayFast.packedGroup 6 0x480e2c8851308921c7c2a8818302aa480c2348f7514c7171c5315207866a0d1c903920981ae1ffe47087fea40f109c3f48811011e3e64902c0bb0285480e2348feaa403239c45951ff901a23bc430489791d2225a8fdc1e904bd47b622a91d701a61c7c2c884490a26152c2898591036215d426991c2864b0aac19251d781a609a48eb845b23da471e22891c6a3f344bc3949134a3ef0144059519b810609a4228919a947b144c51e51f580a200f403d51f18b4a15428f7c7250e4e44c28f6d12b0e52449a8f4d02d0e5240a28f2cfcb0e523f1a8f0c183096615528eec71f084e15442a58155030605cc250808f20ea42d401b80bb0fca1fa447788e1101a1ffc0a1833b01ad475e823845b22563f1401c88c70119474626a87be911f116c2329128893f127c44748c78fda22b4463918895c746dc836808302aa056c04a90ab002606a457151cd844e189a8e3c0832335470e22485ab090d034e06984692019466e0c3919aa38300a4223409f813e09ea8d1c6a10d5e1d5a8c7c4490b56269a591c71106492c6e2238b0187ca1aea54fc16f153e0252569c5830a752b3654381d8905f464445f40d3810a116c1348acd01a6446c22691c101a62b3422d911b089a46dc8369121105e06540d290ab13b62c0440b862710aa2322417c08508aa02c4007915d0442189c46088f1105e2c6a069cacd010a116c134845501a605548d18ad2963f119483a4ad3810a2b4c0d290b102c2056489391a520e12b4e0aa8085162e02c4893801b001e058404a90b1153f10bc0a640d381a606c454f846515a52a7e566845b20de034c0ca81b1034a2a7c226808508aa2304478882f231e2c8c028803d0166025412581bf163e09e28c7c44d010a1dbc1db827b0496456c0078adf012a1d640e08bae9647119459149db884e276a841c5b509152c8e46088f10fbe22fc477880d08aa109c85a8f53226e463c09f85b50006001c8414a9f884e44ac54f90b081a7116c566906f010a11542138ae7162e02c405a800f0496034c226809502fe05bc5918627216e41dc05d8b1110520c6445688150285463e1008f529647109c46088c511e2234441788a104f208047898f51094e14f2069c455162e2b9c837842722562c8c7a791270c4e0ed445f88c3118a23bc47088d1101a1ffc450853b0afe075c0ec817f02de041c83890b1017600cc0a1832f01a52b3656691211f8208cc8e34acda08e463c56681a523863e6485b91c7807229da8e1c15d1f512bae7e4815d21692b3622d9047231e05548e19047010a11540d88acd15de23c44178aeb0b3e02d40eb824b076a09ea575d12b1f8a2bac7a751c388aa2bbc23291351f922bac7a951c182aa466a8d1c44d2337090404c4b23a0de021422a8b232255463e823918f208e231c45687ed011e3ea28c7c62721d52c6e0428ae7016a2c6c7a5508380d2101c243506f846243aa591c627016a2c8c460484f91a2213a823c231045e3f2a6d7c8550fdd2c9e0838066953f2a7c3134b2391e2092c417827a90432084477882c953f2a7c45f489d91e2227258fc1fb00ed2c6e125918e962f021456f800f01612c4e46291850a752c461258b0d8632086a582c5130af12c06111822722412bde36c875095cf020c5734af3817e3122577c08515cd2bae0188a76959b021422a8acd15cf01440584ae38a3e0532569d13515a6447a56fc451010a2b6e0c3809495a708c43134acd8fce23043138f551f962b26018808c958b1bcc377857295830b7c35b85e0917b22f41f64abb81161f943f388ef11e220343ef813f000e01a2557c18903b52aae0ab89da954f00c403440b9827e02e4073481391a2204a54fc8ef101a2a6e18c8140952f131c2b947378e6e1d0435d4a938dfa140253bca7701192a2e219842b0161228e2bd88a2950f0f2c1ed82ee950710b42198a7f855e0ab40164a7b811629de8af862694e708045a64a71806208048cd4a6d8df21aea534c8ad1065264601c8990804300840098453013529960d581af05dd298e01b809122be18922bdc8ad118d15de2bd84370aed296e21c84410ae9274e37783ad13a51da6377876894b30da4388875081b70aa406d830905810c8e155832285730ae409080e494a316cc0ed4a4f80ce1fc63f888ef0fb9292e09181da93cf279c5288b1f15dd291e16c82d5037928f62ca8550910322042144a39938a2212518c039011a28be23d8a2d8fde21544464a2b8b4e1542191c3ab064528863f488fd80d21f8647087e08eab1d5447e4a1f8fe627fe47888c080231dbc008485990b20ad24fdc50109f61e844fcc6d30dfd0c761518135063927d6151831c93d723fc47e49e794a22a0a4efc50d033604fa4edc0bb027d27564a2808c939f000c09f49cb8fe627164788862937b46b41f649bb8e9a15424d7c13f135745943f2499192ba022a4b7c4b30a9925761f589458fde2154435494190e223843fa48fb8312154242ed16b0145212642e885f11f520e609380788ecf23a441c45e3819e0ad2108c8ff10910046011821100221d9c2cd89491226178a494c2d512151d9e2d882910d21178e49489fb128907b60f685e28023250410887670022139c4c889aa80231d9c10880110dde1c2c2cd87a88023008c3b38211039a0084008894912ba28940e780e692bb008400881cd01da25bc2cd81cf038e) (ReplayFast.packedGroup 6 0x23c6379914a91df00dc4d748e988ae4832040c457010123863ce891291bf1bbc54748dd88e246c225ec6eb0979236e37591568def1b9437b44bf8dd612fa3afc6e70ebd0ace15082b2856f0a8415b48b7871e452243dc16d15e5217e1558b229017217c405485591d221ea3e7c8e90f9d1f4e42a87d290a72154429482b90aa20aa40bc855102d1fe642a87f890ef23c443b47c991e21f2244cc8b71131224645b8890915b23dc47a481b91fe206a453c8ad1211214645688508f9723843e5487191c221c2421c8ef10851f1e47787c690ff23bc453469b91be1a6a43ec8dd0d3521ee46d869a885321f4214487990f610a243bc8790851211643f8428908721dc21442d1908a0b423e7c84305a100363e7800c8f931f2400647d38fa600323e5c7cb00191f1e3e3800ca47f10648d751f382de0254217814ca2db118c8b6443b8b6210ea0f6c6f103d9467e37891f28f531bbc3d44c49810e31228cec6f123394636378919e829f021c0a7414b810e052a0a8c08702a1054e0438152a2b710648c6440587c210121fec3e107f902be04280ae816f021405b47658dde1d92195c2ab06550ca615583288edb1bbc3b6414d810e053204cc0830131026e041809a8127020c049476b8dde1daa062c2af01890b0615482c0a2a31bc48a845e78de2179a2efc6f10bbd4536378914c8bc31bc42f045e58de21792201c3e108050ffe1f083fe8b830f942e041dd855a077205ac085016902c604280b0958302148ad40978106025a04ac0830129133e37984ce8d5b1ab4560523d88de2bba91dc7ab1291008e3b78022a34b020c8d248d189421532467c6530ad222ae46788d1115526be0ab80bb135e024291cc057023e00fc91bc42100f148d64e287dea3df145c8f75233840e08140d381a305dd48c62898595245f11c44d05227823e447c103820514ca489c0e84af3810a2bca916c42b086e1532061c085034a31240eb801b01860f1c1eb80af2457096417748d3915a234a914c75d0ca5489e5328085078e0a141778059015d489609581daa42f047c90b522387ae4872910c22d13b5487e3ef87f300ce028c083819503a54876029805505dd485e90b80e695b7020c2288adaa437041c0e9486590ca23843f49219845a024290bc01b00ed48561f691ad0c49484e0418451030e00f404a5211881200e4907847c8fc721543f1520f910a1f9c045520d881e11f2040c41108f901fe03f800f0101482e22485a90915481e394853a91b30124553484185a21a6c46c8840a4071b5c3ab51f9860e039224cc4990a4547be28a86ba911f118444751ed843647a68c18814908f0b4442f8846901f23c4407406d840201b28f2c7df0fcf23c43f351e187c6111a8eec59709092a7e0188a9ea3af00ec21384a70a7a0fac450c8a111a2219a8cdc5130a99465e18681daa18343047eb81611f3d43060ae816921812bce0d28af2a2471ca4313427d80620804046919704f92aee0188aba991f323c63b877b192544861d8825ea23f014488dc03f00ed41be5918550864f0aac1d5832695c7109c3948ae2a08f2ec45d4877b17593a8615583269d3f12cc2a5480d901a035447787fa963f04ac0ec4b1382fe048c0e94b11876e0d62573c12d03b101ae230806a92df163c4b74ae39626189a54fc20122f1207e0a180d38016087204fc8b7103d01be8b2884c80d71154069806f22423a8474f809f1622447439191230b6a2c7c7e08083089a121c8db840720da129c2328469223e408c0d88ae315ce02c47a5801b001e011402d80590066080454f8a872156076405d810700d52c7e58f846920452c7e1198b1f08ca447a58fc08508aa06c457780b510523d2a588c09f00de44841348b11238e3f02588c4552386101c531c23313b700e42e3918a939f007c22349bd8a72230644e888490c7230447888848ffb12842a9409f80de116c88d406f81a6027c037846923d101be8eb80d3013e01bc8f787fd0e5216bc89c47fda3de16bc899406f81a6027c8f791d708aa26f4226848700de44c4431913880d701ac06a87df11e21ff2431c44d08aa119489a8eb51d6e121c2038085036246dc57380b120ee3d54022805b00b2129c01d8201150e0fac0ec8863020e23c43ef806a80df101c837844d0e5211944e791f880db01bc000806c939f021422a84272312171c8d788bf11863d4447788e115ce00f44068865032a06e404a83ed216605544e749bd81a6027c4de846523f126f6069809f23ca26f4823808508aa06c457780b510523d524dec0d3013e1ca44de8465225d26f6069809f0e524794823808508aa06c457780b51ea220a61258a70813f466c04f47efa312171c4de409f813e1fbc232846920551fbe8eb85a314c63f2c042904723ae1124069871f08aa00e48e1840715d6146485b815d01221fb43f787e5115a2154477882910d6203458883eb016a12840ca855513b6060c83b4aeb807215442a58155094225764ae809094c7475c2d180d3208e027c8eb871f23ba1464531846515d5298e2248a6323c22c7a8eec44908ca47747e44a6388ca298c7e4409fa3ae1124069871f0b22144c2a88187013d20ce45f9188813f47b4069871f23ae164422485130a9612842a89047240640b47e58155208e023c3f288ef101a1fb44568833030605cc83b90b7006e02ec4ed9207013d)))) (q (q (ReplayFast.packedGroup 6 0x19949f4d3a901014f9e1d9876ca7cb161c3348478a7c716949d553e182aa088404853df808a02c29eec2550fe645b2956c16f25594f6e0bd8098a7b315342aa85050e3e4f5e42188bf0c4d296e21c898d94b626342b9535da6ba495a9eac1b103b1030e0b980c2a7a7110432053d182e614642a653cf888215321ddc9b707754f36020818d01354f2e25584b1261905d60ba9256a793061c98e411d825a047417752ad8352074a3eed2ad0fb9496641187e7045a21dc0468505000a49640a8413990461f9c1168877011e023409c800504394f1e21491850a6d4f160b681a924ad4c2e28f930aa7871f2c3f453c188ea06c405853bf849602d29dec1a903ad4eee1ee81daa2d745ac96553b987ba0a729dbd2ad11054ed63fc888ca76714249d8c84311054ebe9bd9262a75b1f8c446539da73a0fe29d5c7430a954ea64388886a74f27fc31253a5a2be02329d1ca2d01194e862848876a57b02ec95e52bf83624afa9cfc03701194e762f79178a73745a4416539980124dca9cbc5c70ce248529cac7f911014e4e36f91d2a72345a49b0526ba4d621129c7d2c102854e36338923ea7171c447505389824e447a9c3c881102e20ac9b75193844e464a9c2c46110ed4e0e3f18068a7034ad41f65285844e4a129bfc80f10464dbe9b7813ea51b089c9468624a6fb013c23180a2a6f721c443c537989960ffa4b7c513031a25ba9bbc253014d4dd61268216a6e7089c10c532782a24c9c0a648ff88e6015c20088ff07fd4dc602b83e1084223729b7c00b04314db6234917aa6d7094c8b687f510e2498a9b4d2dd26cf21848b4936584aa45b29b1c5510a9a1b6438686ba875b1c5c1d68956a6c30654928535f876a0a6a9aec3ab02a14b7601d92dca6b708ec04b5359a30a10a29abc7dd26ab21b493153538ca24d4646987f6a6970144915914926954d3e2c7854aa69b0bbc9a5c125223d2c6e289844f0b1e15342a884b109561ce49868b1aa6931194421522b816248ac059534786120b029a2c7cd01214d0e0049176a683144c99fc58f0a9948ae1d7922aa67b05e405f8150a677144c2a553398fbe1f9c92a5337845a36bc04653358fd246ac8ad53338a1a04fa44ac5a50a95224602c805b05dd143e2878511095221f6448887c8637124c25e84a906362252998c1950145473e01f91cea65f0184177532d817e00fc259812701cd4cae051916b01154ca62a98151264f0eac42f5325808e019a991c0390b8e4c863e6808aa63f00f404a531d88a608ec04c531b928a49b298cc19b11dd4c3e987916ca62f119c0cd80a6a62b039437080e6a62706c423a8aeea62311842ed83f4a61f1fcc3f3808ca61b185c30a86baa5ff113c97f52f98072093497c916ca4d3039493480e6a61706a40a653098176055c4ef53078d061d0c3215305844a2b246d78880a60747bc35d8617088d4c0643b88a8a5d74bac54f52ff8c8219143a18690900f128440352fd89de076a972c46725c94926234924881df118c2ed825507f225048b640e981de004c07452fb9592479455352f98fe64bde3f392f5844a0232979c12d03b54bc60d280b6a5d71f7c3f392eaa3c31d2439c91ef23c21aea977c1a524ed4bb61d4885ea5d34ba454f52eb844a2b22974d1e515914b9e0b284a713214b960cd80a2a5c7194446588cd104621c48bb800907f14b868a48076a5bf113c3a1863c951f1fb43f2918322d22a3a96ec4a707d54b6e4d787f30fce023a2a0c5450a26145c2a0876d0f814b663f28090a5af00c4965916b01214b562d992d38f8a1f0c385876ca5a30eb438b876ca59f093c966c66714e14b2e234924aa4c7118493152c9885610e432052c794ca02c405a805904b60bba962c0b100b20bba961c03d012d49fe234927ea583204c214523584021064034923507d54afe23a8578a57b14344408817027d459e2848142825304a48b352bb90d636bc04552b9880e26ca95bc3f707d64ad64368860a5671b643a952b18482024a952d2a5255d4a1e01d9286a55f02ec0ad813ea55b45a405152ab834e0544954c85f14554a9e0c3845101314a968ff926ca547006c03c52a1a4ce218294fc05700594a76062802ca5371c8c33a8626a533131c1fe5297849a21dc94ac7f301494a4e2158094a52310341f5528f825601fa946c843117d4a2e00780b0a5074a0c10c5289a43a01da943c625235a49b2942c843117e464a941c82b11014a063af8855120149fe023917aa4fb0f740e8527b87ba076293cc5ff0c0201a293bc16d24ad49d62cd8574a4e7096c19252718a0e2202937c165006e0242921c16d248549b625383ee8237046c8a4526b91a61942934c6e123a5499e2848842a4cb142490252638bb60fe2930c3f924bf194492ec8d310e5496e2eb875b0c9d496618b821ca4af02fc0a65223878e488a92ac0310115446e08f911aa4a714344775251808e028a927c2331591045e08b812105dd49361ee81d6a497011c924c2550149491e02380a4993b093c64e524588e6017405b5243817e039a920c08d000202928d9c717075a0c928d8c19b13be001c051519584a6194a8abc2210539452e00480a8a293081410382eea0df11cc02e80b096470bbc573c3d715cd2bce02387e522d20292547c0a5001208624d7c24d22d92426155906e91ff01448ca48f788d246ca47ac0392315) (q (ReplayFast.packedGroup 6 0x11ac20f954b80ae1002a86c46b2a195526083857f03b1551e20d954588ba011c23e9543a75a01a2aa0c42b012d54fe0288ac0a6af00f48ae51798092104c9ab9178aa7b0144103820514ca02baa9dc2532332023aa9cc72706b12abe1e88aaeaa6f069c0e85535a3060872a99c185046e024aa98c31902c2050aa97c307057954b60c28092aa57461c04748cf816202cc0ca824b119d54a6a159424aa4f070c83755258362131c05b84050aee092c32ac5d70eb61952a91c58108b211fa9e9c42f27a529ee3948a7aa73b116c96e8a3927c9470601a88851106221c4e2886d0fc24e741f64321810e148419091c0963f16c458f552188b611f2940c707073e158c940551f92021d7aa47c415291e5292a8ec22b29f30c6421488451026460c40f54cd88a608f404c54058b2e53329dfc423007a11aca0294f8842f45948c88141042e06549df551b806a105c1f5551980720faaa8bc4490b461212a8ac25b04b20474a89ca6503b1544622784410c5e154aa87c46b0b46543620e8486aa1701241fc55098b22121aa83c233011923460aa88d0aa0b02c40ec805900b62a1aa81c8690af6188aa80c5af091953fe35084b8a9fb45cc2f154fb834a41baa7cc44d083e121aa7bc42f090d23761f088dca9eb1d1431f54f38a264f8e22793e2a75706c48374967889e4eaa08ac2f712cd03d607a88da821b0454164810ca9e30be437b532f889a4c7a02fc05f265d53be07494ed8daa53ae18591d2a9d346c43f254e788d611b426754e58eba193aa71c659294d538628984710ae5537e20b804708ba1f943f491690fc202940518069296a03c41cd81e129bb0c048b854db82ba46c2a6cc027002a03aa254c4930951535e44294d6945f28bc04554d7882a11eaa6ac04708ba49443f894b4908316dc42054d380ba11cc1ff547188c651c28e0d1c102a1534620b847aa99f237c2b954cd88da121aa65c45b299319b423e49c193820adaa63c5a728152e1e1988b86a887118ca2154c588ba11eaa61c19b24a153060b1808aa97f11bc05854bd8d821bdaa5dc56f29730ecc3b554a98b8e4052a4fc4510322026aa44cb8f17560cbc5d04d639ac6319c2f88c629963011c3ee8068995702ec01b949f028532861548ca1196232ac1a08bfc9963328419d8339180d328615582a9196232841a98bfe99833304a54948899834724a4d8fbc994b52e466086c9194952e636686c7195552de0c48386995b328c65682291f6132b61158ca3994632d4655832f1961328ea5b8cad0676328aa5bc335068e328218dc55d063552d620b803500cd52ce01c808ca96311740524a4f88ba011c52780a4a95f37e40238db2a95b0624a55c7470a9d52a6119949aa36345948b48467236122264098888a94f1f9c442847ca94b171c20a83ec9d434ffc75081d8a94747fc09f54a1808e013c774532180724c8207ec0fd0059527e40987eb0121527611a90caa937435411790e0a91352247d840fb81f600b2050c04701411f663ec869aa933156c46d549793d622c2a4ac45d014d524e02784630151524622e847ca91f28e423e548d80760faaa3ac47d007650826add4751ab5522e1008f3ca91308cc1188fa6a90f08cca414d638c1617d46b154858be618243068c84a90700e44ea83eaa903115c23e547f808e01a2a3ec05f080148d601a9234a8f7058c4c8547984f64e6c8b65477a2c6277aa3ad47528ee18342ff8c7ea8ef51d464486071b1151d6304860f0c0631f26add4751ab635643028d669ab718043058d5aa8eb319463385fd18c151ce009800f020951c622f903e87f7133c1fd8502a8df116c421546d832a12ec2b5546b846619843135469832a15d2a33c7e7283d519601e8078a8c70594a1291870a715186442945f938a4b72a2ec50708b221da912c3dd2449516e26a83fea8b31fa43f391ab110a0fac23d84a10afe153a2aac04f07f1153e2a7842f0aa9515e1d7825ea8ab113404a54278fce45a4a13808aa8a700f4323545188de121aa27c75d0ad151360c882370131512e0098094a8930c44106544787a20a62a22c1731891510e02783f6a45311949145441a4ca035c19d853ca87f1ca429e52af8a124aba452c8a10a79214e42988a4a87b16cc1ea81daa877205c452543983660762a1bc319110220ac10d412182420f5c0ed543587d650ce4508538983f1d7460f5431823e00fc1e383d107ae49a490e80bd25c150be0d280b0a85b069491e542b945a11fa955d2ab029950a61128216a84f00040515425806e0594045542380920fdaa10ca3907d5507e0af941d8072022a9adc07900f603dc8a45293807a4a4c8fb464788a64d6a31fc63f0862191aa0dc1f50bc150660f48208a82f044c2c59415901622e2a09c51f029d07be0168a7f03de0bba387c70d0e1e111aa08c1af0169503e127821aa81b102423d540b88a2061c2a65409889216ac2454ea187423a82a03c05d08e602ca2f1c6c705fa0d1c2f1540580ae0ffc26e8078a8070e541de540187260ef206dc37d01b50eee360877d07761bda9ffc147064d4ff69fe8c6718c617ac63053fda7fa18142fc8d56a7fb358c2f78d5aa7f71e2417f86f7136f26dc1de53f98cee02029fbc45d08fa4ed40524ad38a0e2b4a9fac19b0a1a4e5405153f388b64fc6332847ca7df4ed48b653ed8b0211e29f5c04924c6) (ReplayFast.packedGroup 6 0x58ee411821eac730a8c152821caa9f11a415182a504aa553c10f563780720a9c15287c7278621840aa87fd07dd58d68b181449d573aac20a9633ac5a11f2ac7c44f2b1d58c62059262ac5f035c721562d94720fb2b15ce5b007258a615182a50452589e0469535aa6a1fb2b12c2a3054a08a410e532d82f24cb2b0cc5a30919581e236917ea6eb11b42cf917e935726ac09e52098a3205cc2a8516780720a9c1509209283900360068e6a9c230894a414db18072581c3f692f49b3f0e8c13241a39c36035e20a83ed14724fca006c1a3001a219c40080d71c21068e01c82a7054a003443087c7009e45948b38db1034648e471f41a3801a21a48c19375017e36c401f800d10d636bca0e816902aa00e415382a510c21f1c0278045053e58647408d9f1d3a047c1e8811b25c2068c0e85619a47236c2b0bc41527e5492629486229d4711ac20f95c8801b36c40068ea3084600e415382a52c2e1f2c3fa92489d47580c708400d9b623a8c00693712c32580c70d561988d2580c71294d78b025174a6b400d801a5864b018e18801b00e470d8eab02ca013c006562384aa087a751d6231b6211a401c82a7054a049c91c8eab009e1f2c9e187f502aa05a49b680a31d463a240ca83d103a1588e6d881272a6e36c401f80390cca10541f59491094222143f3941d02aa039c05f8e2e9b6300e415382a51b62011c3e587f52595035e25380d6983f160c60f544f8b06513aae5c41d2b95459e0af9166ac4305b40d395b507420752b0fc3cf03b5587636f85caac37107c41c561988ba00e415382a5009e10243e393c310c2220c1f5853108f5585e0228838aa6f057ca0f89ab22cd014e01f8839023e05b402992232a6d585601f811f2485459e15382a322cd4f0e15382a500724f0ca0e561390c20fb2b08c1a7078e075ab07c46b083e470ab06c5b92299035e15382a1006e059406b560b8b4e04ac55751cf8842473ab01c039054e0a84a1284a72c054c6e01c931b2849523e337948eac13161c23f5607a3064dd61129374ac070594904d2090fd12346a8c88d128391f4e22e82a7054a011c20b803508fa1f4c446400d854e0a94b0188010019581601e8092ac070a9c15084a701ad5806020817f01254dd615182a526e957fe02494b4abfb115c208950aabf711242d19450a69f144c9a755f98a3205f42a955f7947211e208dc171063e069c0a5405380a601e408d807a80a701540298129229201faafac1a90a3e05c40a655f3847a025aa87c4492a1d572622595c8a6d7013c9b555f1a47a515ca9f55ef928a49baaf6c03925e9485e01f9216abd711ac1ff55e9807a579e02889b2a6874d0c9b65399910645a44428823049a4e648bd55e5a70a2212af1c14d2bc310dc058517f889645fa90fc047243d577e227854cabbb49e423e55db88b2160423d55d9806a537c04655d78c024ce2aeac22514e1574e20c8a62aba3111c580c3e316014e0e01a822d266a023294cc41925314ca62f7950aa53308049c1915a82eb11440c680bf0a324ca40ba4be781a22f9a92dc471098e4a6492d8576ab9f116c32f847cab9b141c22f8842a4e7148405a92732b694ebe20993aea78b147c9e255cb88d61222ae4c6850911571e430886b235645a43f18887014a01a4138847cab8b131c27d55c388ce028a04dc04101354e0e9c1886aab8311b424555bf8b6212329a4c507269156f62079262ab7719bc474436986d24bb2adcc45301354e3e18c938eab6f5154237928aab6b02fc0a555b382ca058c7a655b18ed6274c1d38386a68f157407a40df8dc2037c9a355af860652f2ad6c063041956ae08081bcab5316c424555a789de0392424c0f3021d1cb619583a905290ad636482b4877b0bfc35f83350e0a0ef4424872cab4b0c14ad1c6db23a556860c49592a9e31b0ca78559f8eee5676381875eab37464410d555788d2555a9fdc6bf27f5566639b87beab2f16540ea55958aa6170c25083eeab271d1c2a847098e121d7a99cc031008e4ce403447cf860e479a026c5c32641012e025804d0f9d564618582c0909f02441ad884f0fd5285e37080e3142d10ce22184330fb5563e3a68642937706244dd52db844a4b6a49bc939126e00b28f9c1a502de47cc04a801b1515563620e848c907300fc41c558b8ec606cc2bc55898da21bfaa98c509063254c48f4940ea7df09349f75587876e1c9c3cc552d807a54b29f7d3ef11d1561613c82fb04f5560e0bd809aa5ef4bdc44251d18e8e4744a56474b8e961aeaabfc51308da55faac0c1a502e2052c05a831f04bd55fe2c88578a987119ca61557d849a4e6e8bd939b04f155ee2d381daaaf3106c23e5577889a46da10bc509063254c40058216921324240a8557580b6097aa9cc3b72a71550e02484112a8555ce2269404aa87550c040556f88ea55baab8c7b303b555be0d88b16aadb093413c556b86120af2ab4c88b2acf234c327556588e24a62aabd5570149538626394e0aac7013c93155618a1254c2460c8c10a75557e2a984e50aa1537692381e1008e028c018806701e20e6ca6e555da76211e23eec047020e06543ee8066aab7096c08e5559808e00c423e88851106221c3f391690fc24954051806702aa065408381d4aaaf1fdcaaac8d30ca5554e3c18652a4bf118492f950aaaa321d43fc80a4aa9f194441588d4aa9b))) (q (ReplayFast.packedGroup 6 0xe44274b8b9c6a4bbc70a484f845e05a44274b7581fe0a8c15280392c4e2dce11282291cfd209631f93d30e9a209475e95372c062e52412c63f0e8a4f4c07f8b752a6e580c4128e4f16e638d2412c745054205c40d292ef029e385471483650cfe20925bac63f0e8a1d347468ed516e719fc11282a3054232a41b28cae904b089465441a388d6502207fc00d1bee068c07f8685104a501c6d886830cb21ff45b9488d905622325a4d42b01152a2e26286ba904b068c07f86851b62092c15182a52c2e58ec44247fd88ea06c405a41a381fe068c3428825280e109434182a32c8a170c1e88293231a46ec712805b015e4f040d2876b0ffa2e945ba864d173d209607f86830d0a0a1c12c825b0512591c15182a11b3620943fe8b48904b0a7c0b881a5023a07423fec32b1c5e1c6438895370c8a113c73542f1885610e432240ff97161ff414b8299061a03fc21584392592190c17888250742217a412c2a305422e1207fc2a7053e0a9401c80b501660e9407f804500b60bbc3e588248ffb2e2c14f825904b62e748ce8d07053a0f741eb8a8b0ffa1bbc3b5847517192a2e42f8a8a8ffb0a8c3fe4d0783462e7412d82591716341a545ca8b0649341e15182a1041a2e44183832517092e7612d825917160a7c0d1863f2592341c14e83d7171a1aa45ce4d078c7e096412d885f05460a8410683070626342c68685fd1a0d2a2e353871914ca0bbc3218059151538fe0b8832a97231a7c35785d0971b29949624b8ba88e068c5c58259233a0f445c6829c9717068c31f962b0e8a38fc14c825912920a841068307171e2e2c2fe8b90973b0a8c12c825b0bc2217c5d08b9d0bd22e7a5c6c2a1041a0c1c1898b8f171a17c45c84e3f85460a84b114d9d8de604041774825904a58946ce4e2585420f44149820d060e0c4c5c68b890bee2e4270cc44f0e9a062451e4d9188160fb25d1c5db0cc61d746c840fb80a202148a4807301f50f361e6829c8233046488f41a3801a37dc0d188e188de590a3fecba1174a19245cf41a38ffa238432c8683034611cc23a8db116e7585c442888b1046234cb1290e31d3a3a9c2ed94e4925b1d745b841a391c21a0c02887fd03460a8c15080b101660ebc1438db116e61ce4496885f16932e745c28b49056218145d14db1807258a486d48e18346113c4708455087211cc23a86410c86170c39c87430eca36c47658ec11c07198c6ffc75d17a936c601c86651bfe3aaa470c1a30ffa014415182a1016202cc1d7824b11c21d0c4ca885f174a2e145d082b1174619943bc8eca91c3113c15182a50c8618fc22085c32c7a087a3fec1a3089e003401c874d11c21a146d88e032c2e105406b88850b861f9c4e2864501160fac22087fc9b63238434186850cb2068c3a6844f007236c422a8437087211cc23a86450b863aac6ff8ecb1d82102c3ae932102aa15442a995b109ca2eea6ffc03911d21024b164db180a2238434281a30e9a02cc7318b738496113c15182a508b62dcc32285c3043e460cb1e850510892dce1258659089e105415182a50882087c412918323561fb444588d10afe1202470c1a30e9a113c00686430c7e11042e1963d2c6e01146fb874d089e190c21c82a3054a02cc125821e8347003401c88e11cd6068c3428b731bfe380c0b4920f2c2d2dceb0195372c8210dc5b98b959c864bbc70d4b73ac0654dc01c9617082a22143f389c501160fac0b484a11c72585470b41a3801a37dc73596032a6e23846d880392c8210d421c846f0c82190c2e186d72c5e068c0288085007e02fc01685bb0ba123860068df71b6239acb2486852c0654dc01c963f0872238432285c32c5e0f440b881a502560742470c47508e61a1415088e1172a2dcc70d8e191c4a585cae6888296e7014401f8b72972b392471f95cd1106381a5b9c437086a02140bb80bf24ae00b40a880ad03e20d945c68b730c9a2e52b24d649001a37dab24d63f087211bc32096478b865916731803901ad58feb1f964388465722b20d53705460a9401c8051016202cc125821f23061fb40468229034a38e26d8c44b085600346d88df72c7f54dc15182a500a202c4059824b043e460c44581a51c0f585c7214db188560a8c1528db11c0e014420a93f301662214125963aac570a8c150829d2c470d8c1b88b8494f708d453d53f588ce4fd21ddc2ff07754a9601d92a4ab63244cad8524188ba4902a98c2232a610ef63c483bca9cb1194a7253198a1a4c62655c15719554fae20d93eaab17116c9f251958cc2465247bc46111ed420e2269082a9831684ac5549d807653029c6c22727195216119949c9ac752146b155f386265062936c03b24d9567e22995f28e130e54acf455588c615521ccc3990e1152b62d694aca89b1144a2655f9889a02624b7c45112dd49960ad9264a79b11449e64a1786de285aad2c3712b49036e36d80daaa9f10e43214db18896113c75e400d801a36c472a400dac560a8c1528239001a113c3a695f90882553c31f85c32c4658f601c8825230646ac3f683ef0ffa5072aa7d5f9088258ac3a6844f00720a8c152865904aa553c10f8825230646ac3f6941d02aa154c25083eb0bda0fba3fec1550ff957e6b15874d089e08e401c82a3054a191432185c30d0a11a412a821f104a460c8d587ed0fee21141f7941d014e04dc25095f92c5d) (q (ReplayFast.packedGroup 6 0x430c28395e527d959a633e84570a1a176cb34566d89ca076ab35c45707e219f4346966b1ece10949e085db00b617946b0566ba62600f4909914323e6176c86385092cd3093c935566790ee232ab2ec50708b25972a9ad5351f4959960c180e6acc71ca40b0853aacc31424770565f8a0e59769d893ecacb7116428393b12bb559669d8847ca7db11649f656578f3e2652b2ac1a52889594e4e283e8abef57dc96e5651a5ba1604afb55359f62171c2e786772a69593e431862aac9b3674b25c6ed0a0159262e786932b01591ead180e8ac8b0e8c12f564387da46b431440bd817a00b2b20c461108558fe1d3876aac7b444c3e390a4ac7741a43e39044842f058410b563990c2456ab1bc66f247d58be01a948eac5b1c6419455ff82b24812711d5ff21d538867118e210a1e4132b15c22322ed58a602e84c7080921f6249887d0951589e01d9396ac4b093c111827aac470124b1145618ac221dab11d1c10101580e4e2951aabdf093c417c671105d3b062e3803b1d820fb2af6c50928dd0fd6a52886910c246ac469886d110e193c1fa855b08f1560e283951ca6e746449b955818b8e2f329c7c50d271d557e8f6813caa9f13cc276854aaa6f115c22c9108aa6b1a345e654c98076523aa2bc5c70c5550ce286942981764e3a9efc18b01254f0e3028bd0a697176c731533d82ee0542994c0f705dd20be2e38227105e001490a530391a6398a976c509258f0584a8e482fa32620bc9b952c590c6464a954c3a904bd495e2b887bea41f483c92283a507661efa907c3b107461efa70bc4731c2d461e1189122826311d40dc813102a5459e20c8f42a23f089c3124e55882a395276ac5ef04f13b064348ebd8af6464a755c40b1d5913762be84dd0af13a9e12786529d4b19849eb4175896605d274ec4512b053a4ea3788829d1314640a74e7fa6c6111a735d06f28ae501a731c24f0ca1396e20584191e9d39562058fc49c9f15442a784b123dd392628c933c9c8f10dc215955e9c87461c0484e3987c210944974e3587a20e2a717c42f0882190a714d2c705d2389602d922a9c37017483781ab2455385e37886f300ba101270ac1a5029d381e227863f2a2219126fbc4a728664b726d8c4211a1536ae0ae81631e15366e0d2851902e631240a7801b1a0e4aa2686c03902ba0c64a9a80909a1704ac6574d0784b606bc0574caf80e601fa654c5090a0e3caa5d2d2dd23fe4aba5cfc2872a792e7611c874d0c7d2e2eaf792dc96eb00e447fd3a308f90496039940704b60964837847307c20144042803f0232447c53f81252696367407dc6f1080901cea03825b20de11cc028820701f601cc20083ff0d5a04048aa40fb840e501c12d825920de11cc1f08051010a29fc47f8d9d080a1bc40f880fa96e708e4ac749ab889e4c0a496c44f0c7a11042a5484f8856553a414c45b0cca11e2412c4612845207602491c0900f11643e3c50d10851cae3f487e10fca21b422f932911b114fe0249630884f142428390bc86b714ec29f842707ce11ea166c2af05560542165c85f02a10a9e20a94c881ff161423d400d801a088401c808d0fda460cb1c400d801a03fc6fb42a582e606946248131803602c207fc2cb08de0b34a04868101fe0d6c09882a7054600e415293c1016206540d281af0ed61cac3e3822f02ba26ac04647c781fe3a9c5b9892d21c51cae71c8e4f1c9208bc49642cd81fe0b2c237835b173a1caa152c35b054e0a9401c80450f961fa4166472b9cfe3a345d28169034a4f7c9e1435b8596112c23782a705460a9401c835b0b561d340c491c30a9e154420384a10a0a14641f5886122ca1f1c02280b1032a05147174699880e1a5e2d8945086b732a4165846f01fe069468380b1017e016cac043578e9a112c0be85190b461542165ce63082a0b2c2e1835b00720d5c1f6435b81fe39521abc94525e90b2e5cf82cb01fe04c416687ed23062dcc1529176859b03fc01c82cc8263113c01c8e7f026238d40ae808b0fda460cb124131826205cc28c8b8b02c6201c8b342cd96e60232165cb9f01fe0b2c74490db1d7a213ca9b96030e3e390c70d8b9525dd0b2e5cf88250cb203fc01c8b75059654dc1668e39045e02343f388851c0d0b36b018659034a0b3470b822f02d2213c9e1871f008a0bc405b8aef049629c46d542cda5de10bc22086450e3e213c72d42cb801a0b34153869905961a5c15182a10c3600e4752822f011a1fb43f2885122ca20a4723815d027a050c1ad83570a1a0edc0d0872b115a2072414c039054a0a9c752822f011a1f943e380450fda214432c82a3054206946578e2102c60d6c38f82f115de02dc4148dbe995f069401c82a5054e3a94117808d0fca1f1c02292ef02da10dc21784412b6a02dc976864496eb00e473f8e8d174a32bc0b493c516ea022a5cfcb9f089e1d340c48645088228aa51cc3eb147212025cfc8250cb203fc5cf8b9d1d112e7e5cf8d0781fe2e74657ce152c063a325cfcb9f195339aca9b8e2e974b38d4a9b8e8c973f060407f82a705460a9401c81a525de4f14ada8437085e110428286450e3e0d945cf95ed0fda1f948c187c7008a02dc1259428973f3a3474985812a46221444e81230a6e12840744b9d85460a9401c82252a6a4bd25cac42f088219125bac7e71d262214a914825904a2dd2427c2a30542) (ReplayFast.packedGroup 6 0x482a325d16d0c961552242c41d09095c563ad90470efa1e0c5e25713ae2644b42068f5eae27102420b8f569d571054755571188163d5ab87c1a502a55c360b881d0ae1705a40ae90baa42b171c32d9214ae0f5c1c1525709a69205a496c57078856366ab82c3dd0b665452b81c3dd0d0e0a62b80c41d0801189e3928626a7ab1ff412d859b036259ac9e0805b08ea04745c683d727a95bfe29583eaadfb11645ba56fb8b0a11e24a2d26f128a49b2b7cc1a9245d5bde12a9228adeb119c42156e988ca5ba2b79c7230c4d5bc614581daaddf07642d390eead8715ecb61401d803a005403c56ed88525bae8c2853ca58314349609308add31c8c2c1850726924f1c45f83e72dc902868b487e101414a8695092dcadcf1c7cb714a4b8b62292ab72c65d0c455b8e2d584490aa15b8632d86228143011c9928aa7020e07ec0e880a105255b7e28385369d273a4cae756dd8b4e5a32b6dc2a905560e02b6cc16302d2421ab23c123030612ccb2396ac8597004c165485182ba21429afc59f0919214604887ed10a2566c18c824b26be0d62313c65d0c4d5b5e0b18090a317170c8c556d58dda1bbc3e156d388ba23fab68c5c7045a48529d2c22d2d6200e49d240f781ee076ab67c05f11b903de07b81d6ad9b1a1ca8056cb8cb648fab64c0392d8f1174a4756c5894252b299bc0392d8a4cdc43556c580725292b61c65f0c4d189632f8624ad8311a412a8a8f951e0232b5fc4a12843508423e4a7b82d229eab5ed3e703a902860ca824b01415aee0ca81d4ab370c640ae959b25b15ae63f389c511a15ade21a842d09155ad62a58985896226120bec51902fa154274fc4490b463a7a758ce171d614cee224859126755ace0ab808aad3f197cb44c45b11fd52ae0ab95ef25b1459e18c959a91eb1654582418f831e52aa308c6112d125a7c888822d11ea5a24b4f91110c225acc832805d13b6101c41c9166ad6723d4b44969f22221844239805d13b6101c8b388dd15de443c0ca81a524a6428ab58c65b2311143e284850e9b2300e42e38d9091eb5a24b4f91110c2208b4b44969f220a444447a86109d1305cc744543f894e141ca1f56af87aa05c40ea56ad8b4e12cc2a7436387420d8c42f56ab8306153ab54c1230b4e060c2a781d52d4f56940744e1582e6146470a5665824612ccb3248d9881a2362b52d0bb24a644eab51c45f0f8d5a861009178ad3f1844b4f82330b9e171c044824316d95a7eb4490f2ad3b4c0c3f648f58b8e102c47a569b855203aab4ccebd0fd9142e2858842a8e71324a395689882a5a22b4bc5a703a546668cc9506ad2b418c0ab90a0ad2708b4b1b56898c225a2491090d4a7474e8ca405691a22a5a3e973906aad1b06242a7559987aa5662b45c04522055a263089687844a00e4b4252f7a5ee11f2b42c08d0fce2214a6556838d3a1aac37684b909fd5a0644282a6acff19bc3f7567d8072523ab3cc03925ea59ce51682a691df065447752a58a124a92a1dc05d08e61004593d40703ea39aa308cb270c2250ec20395e908323cdaaf1c47315dd47ceaf191f2abdf11943e3543ba8761844af790ceac7b0c64a07563b824605fc072563983623b147618a64aa6b002c941543b8c2243ca881c475036202da423c4650f8e58e2084c109108d2c9e7d58611882a1842451c5d724d52096a9b943b255d18ae451862a8c2354d43088825164e440c00780412bc64f0486984592c7a160432f8479110a220c4e292dd2c7558f6869865f21a21164b395103964e2094b1e91f3164e2094881865f08b659e423c857f21a611d40d893c10ffa016c12f83b10af210bc04b967b844248fab3cc88511062714af692dd214e41140d8859b1625440e56f91f32226429423a81b10b364f043fe845b00b6097c1d883a30af2075c2828155030a54748814b27a71a20965938824acef160488cd2dd114254da412c45b104a445c33296770082578c83590a9100e2184441951b25ba11e425091150b0a4a9c88c94ad048159de8f98adf21524454403888327d920960d8956f2756166c9e087fd222a442c007805b23e6097c85483b10a1215dc43c84bb10e22092593c67d164d59d61ea8e2389da076a593cb272bc6003c9e090fd1c4659d2af1c00f002606940b795e29c472c9c00793c121fa116423e8885138a546c25088870fc24a9c2d38187245a09042a780b1016652b41ba81af0d1e076c12f8bb9020e13840fa84051c452c9e8f98adf164e19f4b3ac45908fa220cb2e87c721852c9e01a8adf23e659d433e8b26aceb59d48a14b278362166c9e087fd08b6011402d825f08fa0e8c44381d90fc22c9ab3ad0c708b64ecca655673a54e11442d3818704424f64250908f2a36201c430563d8cde2b7c8f9965d2c7959a60bf81daac7b42944039638aa6f1424253815b0a712b362d98acc8c2354d4b348f312a6a59a4b398051262604ac01e921323e6579c03b842103f6184245dc5cf17991846a9b866f1176597c884866f214e57b430848bba20e58f4308c5c70bb622ec30856739e924c4c01e9213222e579c88a85810a0e108441495e5221559c643b88850cde11e2b34d6692bde59c29cbc227272d59c679e9313007a484caf3867d084244d4b2e9130acdf4d244415669abde59a2b35c6f30dde15da946c5c7251959a6b358f3d007a19f48f992132cd2))))) (q (q (q (ReplayFast.packedGroup 6 0xa4405980af2592213c61681c117224acc07440ad8fbe04ac0ee80ad2e9e0f44b058e07007243bc82c81652a924252056c12b015a0f44703807126260144683812b015a0f442dd960b1b621f7c4478e730cca418482e905b2cde5bea739c88f23d64b74332909721ee39cc87d51eb90c246ac4438665105215fc0ec8195108647ac84c8ba521ed47ae28396fb21f502b60ee812b26261f7c8f581a5015a07440ec81730afe20a4114888521be517486e51eb83ba04ac9898db1111e01c40288d070fbe02242a091258cca08a4871909121be39ce3e388832df507763ef81dd1ce6582c8778b8b20b139ce0ee905902561f7c5c58e73034a02b4b774e73a1b6058c9898db1111e425405d938f21e102b602881a5015e02c4683828905020a14427880510be004c0564e07834a5c322ddc6830b75150634183dd0a8107763ef93131b62223c01c81dc9acf04ac2d9927a929b1a8c4a64d518de613f24b3c5a71b0115062d981db25a6064c2a084eb12cd342e1ee85ad03b525de4bb815d02d2413265ec75d1791046608c934c997300e43f389c501160fb41f581551c0d1ef622793408b771d14a7a8b910eda1f0427887bc817b10d4964884f0dae174435485bb017a0bba616d3932b4618fa40cc239224902b621b80ad02a51aae25993e283bb199447f40718fbe342c947918d00e20a1c0ee8e650cca35842ed8e5e83bb01443ef8d0719724a3c103820500e20a1c142812b00f2004c685918d262620e413488191ce6169c2d9876b03ba0414b41914883bb08a426d84d103ba19946168d511ace34d46b583930775077682c90ef21ea439425385db0cc635c2038c7df19724a3c102820700a220e46839221010a02cc057842b086a10e40ca81ab034a0774038881904421a9435b85d11cea38c411486451cba1d347368ba51c25077653f935b0d521aac0ee929c9977054c0a68171064932e668580511072341c98987df02564a3c1038205231a47ac143827f197632e42f885e9197a32dc37686d10ba2562435b9704a3d700e405781a51032384c73894ab1c6120660d5881905de36742d3964aa24b1a0cb90417d8e9a05f23a5c73b0e951a9e35391eaa15f50ac0464e77886e10ac9168af70aa102e611680b89ce70a140ec964d2a2936ae0a981929963105420590e48fbf1f7c20384150816342c872481994ca3674b4147df880e4e9423795c91a16102c875459d8b3a581a3eecd631ace35842fc8c648fb736ac79181571e211f2e3f987f522d227143f088832bba0fb209ec1810e9a5ab2069c0d30279028665880a12d811f2682f8b8b21f10de61bc815d02d2430a1bcd0af02be44920ddc41d0a3e268446e81bb00bd04ce1bc80ea81935ca41f640a181920284910905f25ce04cc910960b21f1155633c90e28193028491090152442032479e905f21c24b9ca4e816321f21f943f39321267221b444286010bde52442aa90f32a1e43aa064d22100720324990808b0fd21f9c82f8f3d0fc22214973804724f243e4a4881890fba43ca064c3d1244200e40aa8f3d0192417c87992e70fba43e2064c1550072011cb5d905f07d603240668a4f264a1f243ef418f8966063a109c4490a32080e25987da82d7575c99040a1814204ca09bc41d2b8904ce91080b984524382050ccb1244206041e880a1007e047c0e88195026604dc05c89910942585484d41378072488409983d10302047c0e88195026e5cc49be923921d504ce1e88c4f21f102861e881811962088491080390266022c3f287e901423cf2099c13302be0f440c0922121364f1487e965b026f292c8794133a44243e40c08cb1018e488479e83d1065a488401c80470fba43cc22e96bb04060fb440c816b026e1804a488883110e45a492380a3042604cc3e547dd87a216ac55781d708d21f72101ce771ce6011c01c845d2d760fac25094ad220219e423e95451106221c10191690fc2028cba180f126495cce0c09732aa934b7443391851002129c5d280bb2a6e0654aa480d4abd7168c8bf441f80ae107caf5575987da0fac703c5c30942381aa06c457281907ce0f781f305dd5d5e2d8917eaeab08a480557538e8616b449657518452438a14ac29522e30b5c8b8404d889e18fc717804d0aa15d3e11490daae9b4dc489c47c984261f22b5dc04710c221ac8d591690fc6221cb5d574b938a03341f5574988465862b0dc0572c355d1e2d8842309195d1637f8502890b11ac242517185aa099a180c301008e491c05181e122e15d0e0239247014607841cd896cae8302fc0b68150a67f144c0c1933e9c8700e40b48e432e7d12a60c083d103b5127e25480f3093d5cfe3938ad2ab8b166cae2573d8e8616b43e054f5847253d2b9dc4410aa55ce61d0829a9343165c23589a0a2e303c41cd9170893f127c087404d82aa01328cdc59123355cde05f973582da0392b99c3d1149502e6284815f283e26443f284a122ca02e2b98c7f322d2271444183eb0a625312b5dd32508ba531405181070afe5aeab97c74d089e1912658d221202904de02380690fc632c409b8880ae5b19a4a90572b8e9a381ab94d35510c1473e02b91ceae4f458410d572584b2096c094569b855e5a6ab91c42309115b0601c96c0ae430f4c14e571f832a4df2b8ec42328095c6e87792e720b15c664429490ae2f128499d516d8d0e) (ReplayFast.packedGroup 6 0x1d340c48388904345dc127882104f10f3615582af07994b861128e56a483221444187e722d24902963c24d16f94a7e3b687baa53b00e4990808d02aa5162949c0330cfa0804aa1522b8cfa4fba913c41501410ab604182aca3ef00c420d866f11fd47d6442942711050ab601e82aca3d71d141c151e984525b028efc41723bd28be01b8a2e855b0ab415783e1253d30660bd90ac8263147c0984c1398320cec6095125847a56e2856c5190599343601c8229012234343f2800b22ca5582764c2292e113aa601c80910fda15ecb584627846a189a406c80d255d17862de85e09cef1f9c44295789ce7116cb174e6f87b24b4a719d5ed110536c66d7808e9b474854b58800126aa22fa664d56710e503fe02080fe99775b0c4344caf910a573a2bec57909a215f24c6c4390b1e130c4c6450f8a1e1fa2650c03100ce47949cf4b9f8d062e7a619c22d2d3d30b63a1892c984716943a1844f125a4f2c31e417d889e05f2431d58b10c65bca5cfc7430c7d2a0e3f2886d0a7d238646994e4919b02fc99e48bd8a1221460248461275d1f260249631256a456a371c7232dc90fd62059220879b0694058843702a50bb68f4920483bb06549294125a4a642c208cc43908564c1a049d4812752498a039c239079901c6039809300e103fe11b93de812700fc9c4817f252609fc04940bd8a520fa2038c1dd00e6049407f953f04b2179405e85cf04b601c46ee8dd91f5204642ed85c70cb60a1c6c241dd817a01c47d840ff80e23eac0399389024a02f42e7918d00e23ec432f8ddd1bb23ea45cf85db0b8e3612039c2ed01fe101c8fa807303ba32c207fc0711bba37641fa953f04b2096c20580ff1f510fd620380711bb2377472a94072e4a32ba176c3f50dc647cc01e953324264c4c05e885105da416422d905d2086416c82a850d258d0bb605e931307ea484c8f986e310a200f4a99803b1b62223c17690ef21b64254878815b2b050bb601e8051100a0bb432f87c90856025c110967e85db0814103803d00a2341c17082ed2a7a2e3413f954090a343cc82f90fd213659dc87c43f5a62602f40388fb11f023ebc01d83f51f5650b47c995ef0b8e584a1fad31300e23ebc232803b017a3ec432f8db11f52176c1fa47df919623344e2887107da000493147c9a3ee00f402881fb040e09fc04b8a830b8e48ac45e85db1cc11b8e01e805126ae4cbca9f923d04fe06fc03b41dda6ae09fca9f4129882a102c89540ff8252077205ec07100a20214a298d0701fe4e246ee8dd9040e081405e40ff8f92514c03880511b6204ac72a8f811bba37647d48fab0076176c33287df00ee03fc00981a50dc602c23efc0511a0e07ec10382052a7a2e7c45e8b8d04fe15062e192c881ff514c98980710f9204ac7d78f930a1a3eac6d88fa91caa223c0288d07251e15047d995e501fd1f26a298071247a11bc34295c9032a50242038f811f5a2e94a168f92817b54f405e8b8c8a8320642a046e3887210dc21580511a0e0694057815319762e4438882f1050618f22ddc0bb02b24e3a05ec03f086a29fc103827f050e02f2287d1ab07dd07762108cae815b55ac03f40718fbe4884038953f247a096c0d581dd015a4e2473a8e79229102b605685bb03ba01c4a9f825b04b21f7c910850f1cea39e409445bb80e201442dd8423107116ee0ee87df244202b43e44297999230cc2fc8cca850b055c85641dd91c201c2056c071084657ea038c7df244202b40ee8071017239d473c8181244d01c60ee80512712081c0928071052e047c01f80c7015a341c98987df244200e42dd809102aa0a141e884a91c0e07442bf84e503565a6c9708ec91b4630b2142c0390fbe488498980ad03ba4e2410382970b76024408f82851ce60de22ddc7e7110a43cc87e95db21f10a160ee80512712081c09282972626223c08f803f015a341c3ef9221010a0f7414280b3015e10d40d581a514fe4b847378ec8852f582cb2341dd815a1f7c09581dd052e143e91080390172417c87c83d102ca381caa4909a852f1f7c91081dd015a1f220eec0ad2c1602e4b0580ad0fbe488401c8089048e5c1c0ee829704964384acd909a852f1f7c91080ad1cea0a4c73c953c83bb582c044812b015a091c2d380511a0e1f7c91083d707ba1a240ee82590a1e39e414b450f815a582c2d38089048e0f7434481dd050a5c1c3ef9221007201440e080b1085610dc575871f21c2214484d429783a606ac53286a70d4a3aa43a88ca083bb0f741eb80511a0e02cc05782970356070410286a71ced02b60288d07262601c40568125023e4e241038205231a077428783d10472582c0c085bb1c0e5b6c0e892270ed658e47578e451d7e3b3c3ae85db02be308a287c1dd015a4e24103931321b65d3cb23803921e25c2487741dd815a049408f80c7001a1f7c01c81dd07a208e40c084a91c0e5b6c913857f0dc6143a616c6e30072143e4148885138a0fb41f585c50b9238cc730850f27090776056812500e24e241039313111e047c3ef964703ba30b473991251cdd39ce0d2816d03a139be33293130fbe00e47378e73110a562c9f690fe9cdf4e2486e90971cde39b4acd824b2a7939ce01c87e7138a21dcb7f8090985b4e241028207023e00fc0288d0726261a0c2d98d672daa4b4c53284eb2d3507769c4820700a2047c1ee82850516)) (q (ReplayFast.packedGroup 6 0x12cc99f576388322642577c1a515dd5d8620e8696aebf0ac428152b5a56a5462baec16d03a55be60c18123079a5ab42d38c4f03a60dc418283a507bd53169d49490a2c74c248b194c2981f166c28f96f897cf011c20b845d10c221ac8d591690fc6221c05194b5298a0654083857f03a52f6e5ed80cd17cd2f6e5ed80cf181d5a5e0959696aeb7102ca8c574383a60614871562389624d3a2dec5bd0c31584e2e3850e8137114c11e809aabe715d42bb851d29351b7636e84b90d6a46e2a01c27f2be50f0e0f49612877f0f0c16383be90b30bcc42c94029b27351c6c996231a915c1605c8fa6a207017488156b384023cca979c5b325e5351e3ad8d46a3e3113c8f842cba89a0b2ab54c0372d65368e2058da2aa1312ccb544e5b882a396a70dce171c350ef61c783bca32b11a48ca535d8b2a5c129a6c18526991b3605f935c856f1b3415b51eb889254221e9c3d323d553d634194f4ad5b060cb564ec786b63b1a467c465119d54962389524aad31194ab4536388824d8a9bdd37b0a7d238629f85db11c221cab9ac7e1235649e41f6573184ba54fab94c41901415c9620c92e6ae4316c4a86570d88160282b84c16f28a933861308ce0abc301440d295e125dd52c60238255296159a60919668ae0b144ca0552438082490aa22c19528894ede22e8047276e5342b7fc55d21bd4e1e126846703364e1ab7ec59f29015bbe9519268a5e70f6c97956e5882a436a9d1c03908124e8ab6dc407251d57f62fa95fca75b1d0c71791f0a64b11f49d69324ad871174b1748218cce208292fc5db049e497ab5dc4390c795ac620392e6ad3f12849ec55d5849657529bbc46926ed5a6e34280a080db1064036568b88de0a9240ec40d103902f62e389ff138a21dc05e96e0ad1300ec90a554980765522951c01325454976ab1925d2d07196c2ed84610ca15a060ca815503a5526e1d88956a90b5214a4d566f88162e2a1d1c3a3075e07626ccd6231b26352eb118d989a8f352c6c996231a8d352e3bc87810ee6352ab26c3af04c936663c68d98ac471e4c3be96229a8f1de43b88d46ac471e246cb5613875e36721ddc3950775097609584230b6201fcb1182d90626140c280849729ce470c12e931300a220e4267840109721a84a0d425d8b62108c095807f091a0a1c0f4961304b9143e01c850f01214aee01c92bb07dd58ee2058ba4ac73171c7d856238256108c03f85b12c221232b09c3a3075e2c7ab08c2872831581e22993548bc301842f055ed8a3205e42a651f18e8647c2af2cc4f03060f34ad296aca87f059ca1f55dd862e503a547c233049a2a3aaebc5c30c7d527e11e949eab872e4431e55938072142442187e5295546d60c591b4a553016c95480b4a30f19848c3550988da54220dcc1b90af1560e09195c4a4ab057c92a55798cda116c23f4f978062024215bc2f7019e0ada69ec15d02c63f8a69dcd3d1f2e34ec3c08d829f2f1dfc3cb8d4c9a7b1e4c3c887791a793e167e18f8502b63e5aab3d7151791558630a85c0a8b713aca2d554587ba438a8e0c04908ae105c8e082a6aa8308b4b60553d88de45b2a8ac0b3075e02c2a63c17f263d386e2398e1aa957057c0455481889a5702165c17b0a3211442d38adb0aa25844165545d8b4a564aa2cc4510b4650b6237848aa7d3011cae14b4b885e56a2415cb57169609cc5a3481f902e20ac40f5259a7d257f209cc35b055e37e422e86652922221492c81391c61087645f80052322087292cc7e708ba08b4047815524b1203e02e847308010f360c18123079904fe407813ea60f00fc15482af023e5cd28c0c5d71cc545de15482af0fa93b5e00291769c1300fc8c043cd896603a21adce75079a0d6c72e8e75079a382411484151c1200e404687e7110a4fca1adce09082a00e4a16815501161f9c442818104720aac15483d107061c7c98391eb06b65cb476b435b8072022c3f491ab07da1f9c44287eb230a4b9c1ad85871c5550b615582a907a208e41c0530784724c1a704cdd9263a05fc9e48e0902de105c22d8e131cda4a847184e09a8a636ca1e6c3cd0cfa395a6d6c74d2d190f361e68e751c1236b2a15c2a9055e0104b1d4e099c1250ac6ef8dd8a857105401c92e12da637e2704cddf082a395c6ec8db325c2080453896fd25f6092cb458e709bbf114c8db4dad879a377c20a82df05ba097c6d694071cbe116cb118db29bbf10549c98e091b4a377c9f582011bc255149d78dd29c134e4c20a8e57044a5a226fac185299936b69c98df51b6a36b4a65845b110a220c42189c50a0a0fac96e84a1298e37026fac45b2a42221444189c522d20fac250924b1bea4b7470488430b4e1414a055427882e532c9da927ea7970894b6053af85be39aa9c9c035007636b21e6ce752796003c017803f079a37e49d79392a7df05cc8565393a72637621e6d3931cae37641e6931325c202343f3888527de2bbc0ca8e131c62494c73853ef88aa0a9a9e5d3cb05be0b4c1048df900a220129efc41513214f2e73a93931bb200e49d7d2e1011a1f9c442845d054e395a9c9d21308a60ab48db8e5f0812395c73684572d02271496e8e12a6b701c4308534d85560aa411b934ca6ab05bc98f51eb85560aa411c91ea97132e645c4832f174d4d361e88380a67b181c30096d282970aac15781a502e2052a983c2ab0552) (q (ReplayFast.packedGroup 6 0x30ec0a4813900e20b7c169820d0d4a1a1c41e86ad0ef60a5c631848317790a5e16986a5107a0a5a09cc13916fe3992579caf315912dfe0a486851cea052416986ad0d4a1a1c41e86850d6e1734bd942ad82921a1c3418dbd2d963b1a09cc35b055a04e4a1584152726485209cc659055a0d6c09c8b5fa47e3692156c2ad06b618969d28dd8855b0ab41ad85c70c4a22fc4368e011cbe180e02795bc829305249d7860282930b7488f860305be2dfc169911f02921a04352883d0d5a395c16f820f2f4a2e0c5af97a69707395c88f814905a60b7c10797a50d021a9441e86ad170618dc6174b838d6e0b7c7bf4b5f85a60b7c88f8149041e120c20386a50d0220f416e86b312ae395c31b8635186230e46238eb924be37324e7cc59191e1ddc3c4878f1b05052616e82df04be052472b824f04862d7a0a4d11f0c06021435b86b305be0b74226825f0c322b044e7800f15be180c88f846f05ba0b7c12f80b51582003ca2a81490d661ae40d8852296ff097ca9f4b79883a203a46cc03111b20232301c65916f2180c5bf8b82987f17bca3f4b839b6a48fc74c4b7f992e2de43018dfb23ca0b7c16e8265223e196474c86ad2a9a3a0c64f925d2d0630fc30393a71195180e5bc82df05ba099488f86b30d4a0b4c34086ad12ae435c41e8c970c052de688f86ad19c6553412782df05ba099472f85db16f5180e301848316f22dfc3bd8b8299c71964bd28df9295e4e6a64fc5db1d05325e12782551bf5180e3018c9f192e338c31b85eb19b9327e2f685f7193e18dc67a460399be326c67c86370c0633ca700cda31c014e6e12984692735479616f82d3041123668f288d8a23f5eb43464e0985520abc7044c1b8972306a50fd11f143e45eabd9c5c717962db45e7828d0bf25e9abd8c94f2f5f1df44a34139882a04e2bd6c61b2f570d6c73257a98bd6251a1fdc4b907f55e9e5ac8b550bd62d4abd2c2011b655e8e286955c8ed315c41d981010ed21ac4267439b873603c44b64c35882e2fda617cc35185e17dc61b57a18d0a213c8bf579f9e8a3b940b28f0e993b089c64e49d5807227541f7579da14e055c834579b87c610b42a884b8af331c7458048cd8a3e2332992c77116b9472e7d6822521a13efe027963099a711d49fe4c6d9f7e1c8c7de4c6982b63e52629c22723952fee22e94c897ef11749924bf597f62fdc299852f17e92fee6368c770a622fea623c7870eea334a5fbcc6917ed08566298215188d031628c851501895da611291caae77066c41252c188ce4b024d3c44b134d38961758e2483df016c17182eb03dd5ce6216843f0c8907be04281ef01654ff602d80b0a40343fc87b905d273a43c25bac41716e90c761cb831c873f157c1cf959c934b48042c4493b934a24ec01649999332266c016514f80a202ba860d0cb044e4382666c9eb073130ee61d86051999309e3c38775184d3e161118fbc9eff179c6314d8d8a32152a3aac75507313626229863c993b198464e4bc18bca318a2fac1550bea2f026c3d0db02ce05848254d8582c6419a6b1cf291dda05747a64cc3a19605a40b08f9498d331a429a8c76990b10ac217857898ff430486f4c7da1c6437c2c290da92ef08a4acd49178d0e122a3eec123050b245c3ee897702ca0a123eec9171f091eee218973a81eb159407a460f8dda1bbc3dd45fb8bf61f746b185f70c1e320a63dc6350b9517ee3ee8d631b1a17ec644491798f6245c7bf81611f15245e0ac891698f7058c4bb4c658ee231e2631d3fd180b30142f686070c063212602cc050bee17ec63f4c0598f6183c6c34c03980a17ac6014bbd98621814661460dae72453c6c497691b0d17fe29a8533156917d629a8533177917ce2f985f50bfe320c2f68c648bff17bc3038d608beb17cc63e8d590bf636122f9c5ff0be617d43068d568be717fc63085f318f517fe2f486010bfe318abcbc3a1064952fe02d94bea9bb016c12c80ae97832d045e08531178d306e3948167094e306a0f5c4e10802133a0f3c1eb03cd4ce601a846726724b9c04587e90fc21f948b494dcaf1b27ec2b9523780ae04ac91b56ef8a0e1604bc651f980fe4a8c8fc96eeaf2b4b74ae68860af2704ac02b842128c95e463918ad2ab7301040bf95b8af1f1d0cb56578d82ca00dc20484a728694cd699a94aaaf171d748715469a2d2210c051850528d15e262379408a98b013c20795bd0cca5312bc3c68121c15e16250935caf07198c47047cd806a1f34564578188de45fa23dc45d10c246ac8b4886d110e4df4a21855d08f5024e3328092aeff2114aae88430af62184311852f07d1079e0f3802caefb1c4c3b2577b889e144c3a194f30aa212840aa8990aef31a042425463894e518abbbc58328c551ce0f48264a447191c229823b0132003c237917f038602c28a4c15b2a9136762d687430a9d06b6095928f040e081491181b3035a3674b259148a4474a3c095966b03b2488c1e3807928e64522bbac763075e15e29e7c431279d5dce86882011e715dc62d7950caedf095492e56ebadd62312bb6c69f0d5e174abb5d1bb05355da62fa8c7e939f11bc4e78ac0ae735ce4bb48c7d0bd6320abb4c6050bf23612b9cc60b0be217f463d418ba37e0ea4b9c409b8316026a94cc047006a4a62bb3c81f1191497e333925eaecb1134b8e55d18e7218bc3a495d0a67f) (ReplayFast.packedGroup 6 0x36f479991b720aa105c6e092dd2016218443591ab008e11748b487e3110e028ca5a94d1032a041c2bf85872a8a07626e0cdb721b636d486e8e5d236e4f548f9905521be59dc8484dbd9b6a43746db90db00e2402c22e8dc121be4dc486c84091b7a210c2849355212136f66da90dd10c24b746de4dc19b825e4c86c4dc19b6a43746db90db08125e546ded1b720a936de6da90dd089a36dc799807128a64d5cb8e8423277e402c870822121be5b3486c84630a0e438c422857b2de536deabb9055089a36d486e80331b6e438411d8099094e10640aa83eb10c221b46de937521bd36de2268dc121be501420e8db69b8355dc82a8db521ba129c019844d08320fac430886d0a0e36f40ad909123e65bd48054dbd8a0e1064a1a857f2a1a436422f85db2a1518ae32e862a9b6b4f249098db521c23ccc86d950f1b6f1f2486c4db59b6a402c22e8adb030e484c0178f33082e011c16585a72122487c9fa89c521be5e141f54db588a201c479991a520aa00cc6d990db254e4f240c391f32ade0884870909121be105c22c850d10ee21e444291ab0cbe11e41f5857f2d3d36ce2378adb2f124a9c6ccc00f050602ca6c1c51f029935be01a80492bfa01a2315c7230c565e420d6c59b0359357e1199175117e23248b48daf26da0004a834149a5961fdc46987f50062011c12a846908320524b9a86508127103c0494d578cfa19bc865945321c10f4e3a1804d0442520c1e9929c911b2234a654d4f808e117401a84172b8d33ee97781a502da10dc9394cf98f46255a18ec705063933d60cd94c30a1a58d2679d477298533ae1009546827f530c0cd850d017604fc3f9451b88da146c2234ce988d601742eb9700968f08045a34ce38b265dea66ed461054d20be126882e937b26f423c4a63882a298a667c67d08ba4e6423e4ccbad3a4bd264fc5c325bd1fc6023947f0fe24db264bc22911fd250611591228d834b2c4a0853e8567089476b92f484d70a841c99173056503d636080f504d61bda4dbc795136d310e187883c936f0bfc4db94bc8e13156c3848c4309810ebe1d7932885671b241a382b2946f0adc51b811498b314742b9483f8d9e0dfc31d91a30b9512fe1be883e8923200c8e284bf092212e2623c0f30225310e44c8902987f1e7c1b883de98771b54ac84c39828e0c8a081c6d506160b0a07ec10301f911161b887af07bd04460798493019e12fc222811086d70dac9c54119823245b261bd77d1226190a618c41b27e530be22d86692c1130b6111940e98370644a664c19884604ac03f825d1fb2553420f961b229a58342628f8f0d42129cb1c84b919d12ef6283885097070ddc3a94b7b8b862752312c46111010abe312835b055e39921e9c4a10b865d4a157c3d30c4a395c09c85b12b1a12342038b83177a2dec0508eb508de5e245a58ed1055e22f47254b7b8d6e0b7c2f382dd2f0245fc8be8df904aa05245bd4bbd8d6e0b7c2f386b305ba1ae41708def1bc25e049ba917f22fa374c2678deb0eda09542ed8ced19d6156c67d4b839cae189409c86b70d4a11342e8848b1cea08ec964459d8a1a4dea1e9c6b70d4a174416982df16be08345af86251b920d6c6de8e57177a369401c8b5f1cae0b4c16f8bbd1b4a112c09c86b70d4a572c2f3860d107a2e0c27884eb0b3a0f4c6168dc51b6e3b246e04bbd889604e435b82df0476572c96485e722fe5724278860c8c4b2d7c6d98bbd0c4a113409c95cb0f92397a602c46911012ef673293a51bb2395ca15934d16be0aac6d98e5d1c26105c5de8e31063205646028e6d030e2cca602c1590e52475c9504bbd9c26397430d86b30d4a1ae460c816f0eae306c7364b8382721a94169950110792dfe211935e96bf2c145af8dd9274a5eaa5afce5728a63b1c359934d0d4a00f456d875728561ae425c86b70ba6171c5bf4b0582725d1a54bc46d23b91d3e2cf95c08b9b166454b42af85560abcb8742ad8be2250a10acd471b32353a09cc139055a4b8410a8e75055a04e41138e56842b08541568e56842b5eb46ec82d30d4a1a0441e82dd0d66255c156813904420b7c12f82ab26ae083c73d97a5049e0854621875d0ef639c42cb8c3c855b17345af86870d0a04e4110874f1bde08a415690e08e9f1d3c2e6cb5f05a61a94343883d0d5a1a1409c82210d6e0b7c9ab820d0b9a2c146d98c630f92107472f4b05960a2d7ebd6813916be1a9435b85cd1d8e088435986b9269a4a9c2e3942b09721d5c5bfce5d1c2639b439484a71add2d7e763874f827208b46ec42ad87a20ab20a4c03508324b2c3f987f5138a1f8461f83ec8273052409c874f160b1a1473a474f82725eaa156c6b30d4a0aac1548383070206243a7429788ea16540d88b048273052409c82970506501c72f8149052e0a0c09c82ad1582011416986a50d0e20f414686ad0c36196435b85cd180a498c43789ff23110ab630d86890272052414b8283280e1ab403886b70d661a9416e85cb055a477c21287fd0eda171c6af8d570c9a337214bc61b029204e403886590d661a9415582a9052e1a241568b5f269a4a9c1ee8757194639725afc41524422d7a156c149027201c415642978c361adc35285cd05a61a940a48687107a04e4356807105be08345bf82971cf52dfe6658c370bde333a14bc149027201c416f82d3041a0b74359868712ae)))) (q (q (ReplayFast.packedGroup 6 0x314c8e186a1099e07b40d4868b0df2140c25a82850326300c60041138b62108c246865902565cc471e86812d9a079c37e87ab0f6e076c0aa81130986069c2ee948507ee00e446380908bbb04ac211807f087755348a685dd04110fde01c90e1011204ac0ed815509aa040425d84cf0d624ffc12294851946024461d87ed0fca585441c918310da01141fb90b72c7a442a0d3c4230b62384c71e81e709aa12343d5843b0986044c3db86fd2d9a1a04080812b00fe0974b9881a70fae11347de8f7d04a630648c68fcb0816176c66f47d7898616c4211848d1c7a1a0408096cd03ce1bf426a87ab0f6e044c709843b034e4384095807f04ba5cc4bb8918d0fae09049ab8fcb1f7a3df412685db19351f5e11093571f0910ee2248894834f04ac21192a3034e00fca7680ea834f04ac2d881db0846123409c807f0fae069c0b79155048a3304aa68fa90b9e10ea3ebc1550b62108c24686592e62064c9ab93bf089a088424384550fae368c82490b30b8e4a1a3ebcda30fae44bc81491070a1a4e1a3ebd2671065130e089812b0b6238f4211848d03ce1edc0ed86fd2d9a040403f973102e2242c0de4497892e42da1fbd47108160fda24bd13524a641da21dc40b0b8e32da1cec12b0b62076c0aa8195073a3ea421d83679fb23e841b38f8e8877089c7dc8f9506ce3e0a1cec22d044a41ac88a90a92c76442a1b3c40b2a91044e09585b11c7a108c24681e70f6e076c3d087ab09aa1bf4b6686810ede04e42478e13003a01fc71a847700c6155c236957326e247ac0d494c10986463490e85cf1072170416181930d760cb4380871d06ce044c1ccd76918a63ec2089cca516e20e642c588b311621f5c4f5875f058e0b3c1ca811317bd0e665f08ca7196632fc067885883cf108c71e96cd0b621234340876f020204e4709812b00fe4a8c71a825d087611dc0318503092e539c8e184871c7612e4216844d099e031c01f88390aae06a4a60857103ce487454392f30f7e06041b582490baa1c04660890316e21d7c1cc839d1929240e48089030fae22d4086858b17c138f608085b10846123409c812b00fe1bfc281849729ce269c71d84cf035a1a2a71dd60f247212e2566c5b11c260b8c16e82e705ca076456683a713f238ec35184972e8938ee26794e70af127e627d89f90a012c7e1d083ab163d38d6379964a9c630ba41044e13886e53da700c5b12f010ebe0f483ae9bf700e4a834dbd849e48a23e7c1b103a91cb62e194f482af117485740438086055c78f80c51b7a1cb40ab873b02c6582c848472d8f9e298c0ab872d0f9e03143088037200a19f420a8df988ba4bda5edc45d28412dee2c29578949f1db43df47cf8e5a03140ab803721524d6c3e748d18cd2435a396c15502c6055c39d803711a21cb486548d1949e2342532c4a116f5293e01b872d882a1cb2468c037082a19f446890df08b24bda468d31311a25c647fd41f7818e12845ed8c3b0a0503160ab8165018a425a07bc8cb245103169d281570086058c0aa8f1f0b560314870812b0846582c0ed848d07aa1a2a062d60f0b56463c21b922d2dc61b643a687391c7a38ec0958423095601fc246801d0d76463431a956080cf17948cf81f71581010e0ab803702c6031c0aa873b0292019c2d5844900863feca8690ab274a4384bc096a1213d010e02180c5274a4012062c5ab2bf65e2406280f683df2e3408e961e81ef293c34596752d190316bc48139089216aca86846f07a22abc0eb80f7025a06bc7128b8d1c821f2472640439fee16ac3a6968d2dc610dc8bf843d0892018c04495fb2a1a13b40e981db03560f3c06280431c824bac71b404383565e2409c8a65008607ba033c0671b7b055c84a4c338832520a5cec40d01412dce8f78e7e96cf1bcc37883fc949f1d343a3868a932b4e94870473b82ca055c84b406782ae059484b815702c6424420d8157006e0554033872d9c321d3422785a72d1a15442508441033e1964a108459213109b644282211971019e2d3806702ae00dc39681550e7609b485487cfad8e3fe2136c03702ae08cc8028d4f2a3603345fb826d149d1cee396808d0fce36f44ed90048e5b11dc308406782ae00dc063815504d20abc396873b044202343f487e10836169c0508aaf020e04b40338e1b009230cc85b473b8e5a1f3c3a3873b08ee1a2239dc7cf0e761d1c39683d108ee018c20d80a1053a0a6412d899506560e041838e1b084a2d9c5dc8ba717761e046fc47cf8836199422d96bf2db91cb61e882390e9a38d4a5b872d0cb2106ca908cb911091cb611c8b73173a185c3e7872c9bf308b486448d1938a1f9c22785950a2623426f7c31106261402099c13301cd378620593969bb31ccc39e8b0097ff210c430462390d215ec394862297e31b6c1604af783225caa4fac0bb0a12129c96e886110ce459440091852881212e3878af683d72fc41918bfe833f00e43a6958f0c7a08848c540f981f207aa04fc39713ea067c04f884a9ba70e449fd4dc9acaa069400d80ae9b83144cad04dbd88ba487a6dbc4152cfd36d628396f49aaf36dc86d8dc11e6601c4805845d1b7a114c8708db521ba04acbc98cb10b8e355cb2f90df0b365dfc28492ad212137066de8db721b6114c8708db521ba456c01a84171cba46ac44395db21be4f54b63900a9b7b36dc86d8db521ba) (q (ReplayFast.packedGroup 6 0x13b434f86e11d42082c4e5820113ba27dc19d89e093973c7479783211ec9242601a803b1de655dc78e485d830a51523a5c5c70c450c860ac89f4818b12841908029002e599406290e310ba00741f080390e9624a4bb180911eae1fa48d5975a90bb055442e474b8b62007421a83e122fe4e9489c8f6b08324ad429f40c5887a0f941f181892dc61d3406282af274a3b6c3a540c5887a0624b71874d003a0f941f183e1018a1d2c75d8dcf1db61034a4340c5831200748568dcd1c560314bb143219212007460a8c1921f605540b2815f213a128421f843d085a007c21a802907c20b340a6942f0642065461c90791fea10349be89cb2a3130e625a8e7d160130660aa843f085a10d47b28dcf1b9a05940af8f1d1e5e12d41908b00982b1284bb18c151321242660c890921c530662d880890942007c21a81551832064ca1790e3003a5d8c7848c391ed608d4b094c39803a0f847ab8039086a45fc86b892904a64c3a60cc1550b62128421a816d007230643ac917f125202443f491ab2ec63054a8c4c19a1c616c425083e5086a30642e1850f125245fc8dc4c1980720074bb18f651e5e142460a951910ce21ac8c28daf0a7a024439482212e723daa60ac01d07c25c42609d0e313eb00ec4fa4c078dae172a601c5db226d2426488885d865a10f421a802907c2058c0ae816918062424603814d032a304c899804f08c6217486b93a52eae451242ec039045e21740464c13805210f40b1815d02d2301c0a882cd085a005cb7185ab0e22153436c8b012cca38b2603c01700524314b329050980705a40ae843d085a009400f8435285e394c8628e512dc65024ae893a52191242621e842d005240f47fa90070b561b34484492581e60c0c49286f698030954a4a4bfd9f363e240ad8fce97d3304c5f2c32f068e30525f0c58917bf50540864b938b2e5e025b6c1a928252b36225868115992c7e2c090de959b16d4a164a8f97463f1a4fdc4592df5020620d8d6f0101269e29f8fea92db22949364931991a156c63744f98dda13e2494d0e3045e435a485d3d126123c92481c24f2b35231e2338507252d226633082332736094c0009198912b3b8c9108f3c912318e43d5875890b3118493043af86220eba167c55b13d64714ace82cf29311cee39d8c691f7121262a492b29067033c1b64277876a196413b882a8faf1c443ab47098da2172a0dcc51f08ea06e234ac0f1072625b22eec6bf0f0e1bda1a9c2f701961b241a989308bab1ebc621411581e604522e0d3010ad115c631d9202898715242ea44bd828e0eac1b544ad86f60afa24bc03f23f112462898550891f529c047443b86061dec07988491006202c8e288ed097a1a5437b441fa20e056c83143f78da6310a168c6eb05a22264260439da09a010c7ce409f826a027a1cdc891016d0db617b82b486cf14d482642f181a203344af425d8dd20972160ccf90d3e310a12ec1e507350926182836d07bd08665c893e6842734d46b483351a4505e60bc82128407112410141eba4fe094c234935283cf08cc1268a8f000a000410c916122f5069e66688b0822754fc0f495f0803b044c09585b1084638d403f801d2342123409c81a7159a4874a3281d9052207ac0f397691f6107ae095842300fe16c400e91a1091a076414881a7159a082417481d30896269c340940513f20f7c267837306ee1a8c35a85d105e1079e095842300fe16c400e91a1091a07641488e350272069c566921d022651940e981552e62173c1218b6d295258e487592db21a9044e09585b1084638d403f801d2342123409c81a7159a4874a3281d90522186c6298112834f16c4211848d025601fc00e81d90522468421d41138b6204ac00e8423091a01fc0ec8291234204e471a8acd243a519430d85cf0486171c5b6401d8b62108c246812b00fe044c27d8def0a0227e425087b70d025b340ed8155003a082402a946518a6584c089801d083e368c7d4401d884604ac03f85b1022612344fc841f231a1a04247801d03ce069c2e785c083cf04ac2d8842300fe12340898e1303ce11b4bc641e78b62108c246812b00fe044c4fc8681083e14043db81db02aa06140c481710302079c01c96cd09f612840ca839d01221fa48d595190816125a0f3c3671f95069e2d88423091a04ac03f8113083e27e48c696cd0d0214043db87ab09f61b4c4fd8def0272123c7098e3504ba018c87081a7163e1c7435d84ab095a172c16081e7172607ac19782f31a4e34b46928be9188e0fcc079849083d7350469b85ed1a85079e0f381eb066a345468885ed1a2d07ae6818d0119fe34145f28d0f1a120fcc079870883cf0cec1a38d211a3a193466b41a783b648748e99465049230e46564113832a16c4211848d0256040408986a30d42539c8e18487134e11341fb81a70486079c26781a90ae21a2c37c85030dc21b6425a87bf03820f5466090e1050a07ac603833b17f9079e095842300fe044c35081e687ef16c4211848d027204ac03f81ad03ce133a0d3c5b1084604ac71a807f091a04e408986a30202539c4d386a11252069c1fb84cf0ae21a2c37c959887ef04042d88423091a04e4095807f2e6255349b891552b560c340b881da834f044c095842300fe1a840d381e7a29a55320d3c5b10202044c35194e7134e108c095807f091a173c243844d0486) (ReplayFast.packedGroup 6 0x1ba40f283e7153213dc18e8970822b34841da83e507c2072c278811504420d2c601973909ce078415881ed09ea0d4c31090e1070609ac1f381291596165c4e9426b943a26fc5508a3312d21ba40f282f301e209aa1a9cab9144e272457d8a3f12ea0e4437481e505420bcc18ec5e301e245ca0f0c1cb022a08846908c032e720d2c27883b5085a005c00f83e109ea0ac4273807d03c218848708383063a0f9c72d8acb280a274a18ec9e5194e27c20f0cab9139225d451f80f1146d072e69080c50f1a0f941f18c531452273427384db07222afc56b86eb03962bf4ac486d113e613d48ea82fb03c209bc4be8a5f05460cd434a8856839703143c683e709e22a8a08ac1151a4200ac00b801f005213c40e5898f13360c7449d83e709ce267218ec6370e1109764e483e71385072e69084f1002e007c0e5807907c224bc2d88e5a84230bf41f283e10d2a09740f0893f03da246208ac11502aa005c014835304220ac4ad3421186a6031c1a680c50f120f941f18b21165212d427484d123aa25fc56c8a6105fa03cc087880304220c7466b89d086a7055400b8029106904560aa80c50f1e1e243c683b5087a10b41f08cc1022a2a045908b290ade0d4c2a98ac30a6a1b1c6539073141e102c2ec8b15090641ec22b8e212ab90d4e06287891642169c37084d1148a13a456c897f01e60d4a15acafd07ce2afa08ac2b519820ac40aa8a8d07c220ec27881150816106420a8f871e264cbc838483b82aa337c54685ff20b50ad6660815519be2a346a7905a822b0d34062878f153228cc54884f505e60ad426d896910762a548ed81149a9f05541f085ff0a6a057c56584f10ade2a442059048998333041588d208dc30f8c37084b899830554062878f19822a3417884f51a8728ec0688ab499831e241da8b21148a032c0688cc109d22b0a178c2f1146a032c4b54d41957e03445214a8d89ce3472544ccff151a2a243ba8a749a6f569c0764cdf887a10b42a884e70aa515be21e802902a215bc0a64b2999be1e243be8b289a6b1bbc3858139160134b6afa89d29a4f26e406889c29a4b0f94b0e4d21818a1e244a3470987ca1c2268ec43d0da65e6a637c0c5002e00a407280ed039e13bc6374d17885a005c04b49d9942a27643028a0c8adf15bc4e94d15802e00a407284e901d9344621684352d6e13c42444d0f982624fa684c2851221341606286631285340e4fb8aa90c0e2c0a4f0c80513c134061f283e122a133fe67f8b290f062bd267fc78f0eee2be2666d15307092c866668b210f2a2bd266fcb250eee2c8266bc0c5199a1e243bb94bb164933363c4878f15e133064bf878912c932fe2418690996f0b5c8d34cad927e329e1f283e10bbd32961f283e115f607b44f74ca38dde1c2c5804c9b9292251a61cc94b0ee2251a609cc131231300e1f28c02961713dc03b4a7d887e10b4487883d0da218f23d4c59b0f51283e53e8b0e8bf3285450785f913b129f6585878914f92c565358aa50f122aa2540cc3916322c543c48a8098df31bc5788af50f0a2bb264ac43d005206fc6d54c6f98de2c643c88b2098df1e2c3c38b1498d3048c0754c5398a61e043c68b2898a72c743bb8b18987330e45448785150930e63c9878d1641306622b881d2419118e23181e6982b0c640694c138bf2251a26ec43d086a1372325d16910da192a601c6d10ba127c62f78aa0939708ac880495586620cbc4fe49098c16251a301c0351a9e0fb433b85ef24b103164f889551212435c06283e1139601c480b86652922220c436860321d927d6205832093e3031487a49b3894e51d24aac0c507c25c4c00b801f257124260628017003e24244ee89b3002e007c402806300ea13c426c84e5121a251c49a89332b5e0c0c079895493bb0f844f04909818a0f8448489dd13c3396c71c49dd818a10b41f089dd1faa44b49099355263e531c205913f217e05540c28c13210127760628269082a19f44a18693085a005c7d9921326aa4c7ca638097047a43ec84e815518264182484c0c507ca005c00f83e11396201448481ed128624fc2f485f1127a56244a349cb87c25c4c71c4909818a09a43498659002e007c40290f5002e00a400f802b126e09a41f08415125e01d448690ed0072005c01484572746508490889290942055429880cd1b5a039c84340c587ca0f8400e80c51eae177c4ee40c5818a242486b80390b6210b421a8487080e0f844e589f51829272e1f085b1086a0f942ef893f002e00a400f802b126e0f8c56080b1278206ac8f18c03099e253c2ad8934921303142d8842d086a121c203848b003a007c1f0917f2d364e94a1793c122723dac86491470b3b11842ce40c5885a10d42d8848b0cb2121c203801d002e0f8448480c521ae45fc4f040c587c216c42168435090e101c00e80c51f9a497c77940c5885a10d42d8848b090e09a434583e107ca177c20380c5003a005cabb970915b6457442e863921c6082c4e5820113d227b44f889f70a5e176c8994c15a05e1fc610087f093eb4bac86b49dd8bb624fa062c5b1018a00742168017086a0f8448489dd21ae45fc243848b080e19644f0c9e122ba08843f7910093c33f3477987c91fc1277600e80c512120f844ee8fcd2d423bca4eec269003a10b400b83e3086a55dca2a970915b6457442e8487091612e44d690e3080e))) (q (ReplayFast.packedGroup 6 0x77e28a81de888b110452d441b9c1250c21d3c34517c90b3e3ba82ce822701c4089439f844658f21cec18928b90e5e11e8af6871f0f8c28d436f874e30fa1b6c30b08890d9e2c98dc086bf11bc48b435d8826497a1a9c0711e650d06225977882531e04094433f80720fb218ec775073d0c6e235970085eb0e9c67c42f188de50ba168c44923350b0636785d4856f0e9cb2b407d8e3e01f215ac41b0f950a1601a94de84930174a924217886e2d2a0fcc465271d078e8b2821683bf1ac44c641cf88261caa0e2c43126c504d622b9210825319646a54115889e4eb2088c15d1a190416232850a80a74c1c02940c3a7de030a076c3e507c207b2073c93d125e0f9c499407d80fa027e08a892a80fb027c21e842d01da139c0e68553022201f407386b30f5101f603e894e81cf0f1419681cd0052139c0e7843d038e053418786ed003e136c08282ef03be25cc49382b10052005c073843d029a04a44dc895f132628d409a80cd06cd04a61518029002e039c2168095087a05340e282f103c614d44b589c315620bdc078836d072e04a20f1c39d026a24520e2c2a3133a26244a8899f072e0bdc078883302531bac8b94111839a00a400b81cf01ce10b404a843d038e05342bf828503c903b604f807d087a0f8c21a83e101da0b9416e83a7074a0e8408883c515f2299c4eb85790daa133c5268ae106765bfa076c0ed013e0c3c1ef826b002e00a40fc812906e6092469b837301da005c0e2912510ba1a4a0e2c373013e3474014835f087a0544601826b065a03b40158017003e090c30d81e3038a264c49d8997133a1b24382852f07ce1cc44cc88f909ee1d9c4198950838b088432c842d086a0f84299839d056a121c15b804305e23f3c7e381c50812349c09a8a52856f41cc7c593a320f50ad627b82f120b509ae21e842d11f504a604f80ed1a2e300cb9c801f086a04a40aa81c903820dbc0c080b10732282c4fe8a0d12b226d436480f104d62814067852f07ce0f847d6803901221f94436831b1fde510c839426b87c61b4c25c412980fa027c0768c032e7204a415883888253345c0148399143634b409441f981da07e468b80c504d610fc2168643073109ae505878b142107e6076809f061e0f7c21e842d06e609242a88c6f1a3a0c3c0628c4314fa1b440fc878b1352350457e85ff0b8e42120fccaed1346350c57285ff0c3a4212076c0c500fa03b40fc83c70582027a0fccb1d0f162be2076c269055e0f441e3809f061e1bb403e843d085a00ac00b801f0052300c147828905225ce468b94ed01da09ac0e082b5194e46cc0fc815305de041426a80eb0a96064a15aca1b149a0d44b82426b887a10b400b80290aa249a413591b3143626c41aa970484d710f4014815104ba09aa076c09f18060f4414794ed1a2e5ce41e381c50392027c21e842d002e00a40a681d30aa246fc277825d01da09aeb828285131d097612e898f0682280212ec355067e265a04fc115125603144a3878700fa00ac00b801f005224dc062878703ca055421e8029038e073c0a68915129e243404f8129124d027e07887050682027c2ab963e83cb078c0e6891083c700ac00b801f005224da0e5c3a1060a0d741ef4129874e25ca03ec0c500fa30e2088c43f087a0b9c1d0979880fb1d6c06281cb00fa04a427381e304ba079452483e109b613c427a8add1552260c1f382f71606562417a89f702222c3a12ec4e7055209720f2c0c50ee601f409484e703c60f8452184db09e213d456b8aa312fa0ad417b958905ea27cc584811180ca0fcc08841e3958e1dcc55f412982521dcc3ba8aec82532c643bf8af480fb01f409484f709e213ac4c184df15ea0ac45638add1492156c07980cf05ee295446d4129980601f40948aa880fb300c09c81cb0eb603143ba81e315ca139c12e84f5180628fc27884e7002e00a407584e7157225d406782f7153a136c568807d194a0fcc20c811080fb005c00f83e103f601f48fe41e38e0603143ba86e70d8a079427b84f109d625c426f82b1156a2b3c0f18a3a83cb03143ba81cb03ca09ac15b83f715690ade27383e507c2181c4f481ed0bda2af2135ca9909ce2a420f2c703018a1dd437383e703ca2a6212ec6ed087e10f400b802909ea1b54580871d06ba07340738c3a83cb0f9c36284f50562136c4b48a33152a078e24982a10b8a1f6415b41cb8eb604540628a8909ce29bc60184f114f20f9c5354115818a0ed408a875b0eee2a2459484f109ce300c5548ac707ce2c0a08ac115129504a6581840707ce2b1c36986ff1a050456062878f1a4204540948cff29361a7c37f81ca8253045469084e7180613c468081e109b60ec4a4d94bb0ed61a7c38087170aae13d437f812904ba0e4c0f289e9157a25ac55881e314ad07961f389ef15f625d45688a5d03c70bec0f180f307e60a8c168412993ca2a4454e8969152a294c55082fb03c61b1c07986eb09260a8c1c78840822b348408a812909ce52ec2788c0303c32ab458383e7159504a6062878f07ca0f8467f8a230ed20e4456786eb0396562415886ff03da2b9451d86d315d20a841798ab503ca0f9c54c84f712e203cca7e41159a4203143c781151446271c09481cb8396300c57241cb93da329c2f78ae882530e44062878f07ca0f84ac482b10dfe07b45728a3b0da62ba415082f3156a) (q (ReplayFast.packedGroup 6 0x25421f83e50056009400f84350052248c0f28547126e0c1c17b82e705ba0e848f08927048a0ce4860891c860f00ac0148017003e01d403e8933021e1b640f28547126e1494491876f0f3e253c07689a5060d0bde160807500fa24cc36c80cb018a0f7c169830f1946251c3bd894e858301d403e89330db2032c2168017021e02541b88375123a07943a6839883cb005c1f180290faa12e2065c3dd04d201d415782c10db2328c4a782f7086a09a4157807505821b6465181e5018a005c08783e507c600a43bd89470dda13bc26a86bb18b25694072890d01da248c48880cb20b90bde49c81e5821e01d41f182c10a8e1b6425c95a51a29037606e81e4858301f449941e58db209aa087c2c1021d07262068f5a821f07040e4807506ee055403e893303ca243448a8943142e1b6413580f11246031c17b810f101623b4183876f0efe2124385894e860f01d406294f10f5e251a160c1c1039a01d41bb815500fa10f421a87b31266079448a8849142e1524388870b124626b4493894f0af224742af889284d70f8c2a484b880fb01d415b807c821b1b3c4a3407d821a031403a894f00fa250c3bc826a80fb01d41f2807d0dae31ea03ec4a1021a0b0449c82f9128e01f4302893c85f3300c27880e68583031403a877b04d70b044a3410d80fa01d43d987af1212250a076c2f904d501f6250807512320adc076894f127e01f44a183070f5e0432183c075018a1de464d407d80ea0adc4a782910f6648ec03e80c5128e039c3bd8cbf12710c0e11490ca80fb18d4345407580ea005c00f880500f90976293887680fb09741f283e1129601f44ee86810bbe24fc03a89190bde304c384893c85f3155c2ad83ab12690b3e01c9344813f1b0c04f425d92860b3c12e8946859f01d4305891884d7157c48a425d929601d403e849309d227720a8d4851f61051e2b28c7e80eb01d407689430ade24fa086c5f1128d01e61278255203501d64a5807d00f216bc03a409f85f22704a784075885a01e421a84870a16027c03a820a813f142c03c842d086a121c04f830d087a01f43d3810d0af205441e5801f016251cc34087b707ca0f840f681470b9e0c1a0a3c30300fa11dc3b7826b028d05461f183e1068d0436285809f00fa0f5416781510f4e10fc21e871d0f6e10b403c84350d020f941f081ed0272005c1f18029038202542a8810d158a1aec98a8d08821b01f41ea81c106060f2c23b83ab048a09748fd90c121be281c086895887570f8c1f08101099d054621e802902a607040a842cf80fa027c1ea83cb064a142c03c807d013e0c3416787a70f6e10b421a84870d020f941f081ed07c61a7c2e583ab07860d1c18343c3887a10d40d48578875701f404f83cb07aa46fa1a3c4cf05d2262a183cad515b217ac56842cf80fa01e4340809f0f6e0c0c1e5850b23f60b3a181c3e50d7a1afc36285cb15fd0b3e03e8079013e1e9c1f283e103da11dc3db82cf04d704344c3855b12e10436181807d0ede09ac47588b5021a01f43b7855b0aba16344eb8533038226c2181cb250ab62bc2167c435003e02cc03e809f0f4e1edc03c84770ede0f941f081ed0a16051e4a3814712f2261c1a38970828f051c135c3030ded051e47588b50b1604365748af90c9a288a04fc07d00f211dc1f281390a160f8c00f81d9021a1efc37783b3013e155c9e08761035251cc35d86bd065601f43b782cf060e251c37b88eb116a162c49c409f8a1601e423b807d021a1efc0ec809f126a1a041f292d127ce1a7c38085cb028e0b3c183826b0d7e1b1457f430786060bf4542426b859e01f43b7826b0dee251a135c0f303b2027c03e876f0a16005c1f188e511d622b48ed88b5021e031c27e84b90a4a2b6c135858d0e5e091453a834b14150b3e4b2897f12c2256c19a8dd2828f07a4890410d80f201f409c850b087e10f41f283e30dda1e84086871d14d904360ec81db0756051c1958313085a10d4243843d0846137c107857305d20f0a03cc07d0ede00ac00b801f005204343ad830700f216cc3df84eb09be24dc49989350ab60b3a1e1c01f086a1a9c0de81e901650b3e29782cf1162162203cc10d07ca0f840f68139002e007c49f892f13ba01e41e184dd075e193448f44dd927e1d6c1f1801f086a0f8448a84dd01f224d41f98565082a44a21e1c6ed0bb10c1e03e83e507c207b43db85e300fa1ee43db830d021a0f941f081ed027200ac00b801f005210941838063127e251c49b890d0606177447188eb13d6476c18e864d122a247c1e18c4712690d1e03e876f07ca0d1c48088e729e217ac4af89750dbe17421a3c31d12a619342c9895a821b01f42cc810c860f0f8403a8424821b17544a7807d07c21e843d2897b0bd2109403a80630056005c00f8029128e24ac49b891f121a0bfc6e985dd065a0d1c475892323b60c1c15e80c7021917a603e87a107ca0f840f685e3927e24bc2ecc5f7128d17562858435003e02cc0f49121129d16663d3894e8b2707a4b26409f813e0f8c1f08101099e166492b450b87c20f9428581ed127e252c03e851b128615be2f885e9128e300c49e451b885a005c00f843507c21a0c3438287051a02cc04b85cf196224f405096388a17252c03e84f7128e13a44ee86871a2113a600b801f09d113de37a83e507c2177c68744e9961601ea249c5af2d6d) (ReplayFast.packedGroup 6 0x4ea41fc40df806a30d206dc2db05ce0f7a065c50720b9031682790e102c2421203ed71b1f5501d6a768181020500ae0158409082e3d4a015c1c9225100a61298039261d0096012840d08123d72012cf55082e44aa00fc3d50f89005e012801f002e24cc015813900ea1b64651810f00525ec4062401f89ce0be200bc10f0052031400b801f180601f200fc0250056120c25080e6802f128400b8025003e13d406580e6803f005c012801f09b6036c06584a1021e00a4062893d03c20f9c3be8aa481b700a4012807507c60f84385856c8197043c01480c500fb5ebc01580750dae051a00fc0170942009417c84fe802f009427884f300ea005c00f86d71279007e087802b0052031403a83e5003e1df463d8afe803f00ac09c8075194601f4583401787ca005c00f83e1084a01dc0f697a9127d01f6015833900e900ae6828029805232b401280750f620ab2014c02500ea1eb44a34025804a24ac03e80750056005c00f8029126e036c06287430195036e03a82c10f2a0432065c07d00ea037c2a4893307ca0f8c062873f0e6a036c49182f301960cbc49382ab097a475435d8915129e1bcc376893501ea251a065c07500fa1cd439f87470195037e03e8075087a10b4488854d0db20b3406287470e6a1d0c06d8923068a032e06590e102720abcb5b89430cee436a06dc07500fa1cd439f874707ca0f8c15486bb05b62fc406d84b301bb1bb46a840db887a10b406d8720813f1d2c96e407d80ea005c216807d012e02541bf8025087a00ac1f1801f086a00a41f0892b126e027c06e863911220bdc4a3876f0f3a1b9406f892301da0a84a788711097a0da447184c3122a15e448f91c512664d1c1088935121a138447840df80fa027c06e8075085a005c04a809705ee1e744a7802512560dfc44889470ede18e40158029003e24dc36d80db01c61d5c48689330e020c1cad740dd805600a400b801f126e0094495842d012e025403a96b712861e5c06296d501ba248c06d84ad00ee277206ec0251256250c3cb80c500ea005c2168097012a0dfc0f280dd0d9e037a0f2c075002e10b404b809506fe09cc197826b21b5037e012892b00ea0f941f182af21961aec1978711124d027e012892b00ea005c216807d012e02541bf864701be53b4367889112461f5cb5b8943013e249a03ec02500ea0f941f1807d04d224ac06f86ed0d9e0b3406287ab2d6e250c15786bb1bb21cdc3888927013e53ac49140df805600a400b801f126e0094495826900ea251c3ca80c501ba248c15486db19461f0c28d84f681bb0094495894705fe1e5403a94f111da20dc1e088b7122a249c25e8911068a0efa04fc32f21b6197c870407d804a24ac01280df018a027cb6a96b700fa01d406e837f03ca432c86d894304d719dc870835b1bb1079603a807d01ba009406f80c5013e5b540f2826b1bb201d41bf892712861c443eb85710d9e24f42fe894684e701d4493894306d209cc48f426b8556249a0f2c02501be031404f96d500ea0cbc0f28dd90552248a0f2c09f128601d406e832f124612b469289190c0224f206ec02501be031404f96d500ea0f941f18275055e1cdc6ec80dd0db61f5c0f240f98632428a06ec09f04ea0f8c01280df018a5b5403a83e5055e1cdc8658dd912aa037436787090fae03e450040dd84ea0f8c01280c52daa01d41f282af0e6e432c6ec87c319461b5c06e80f9142217f450640f986860544521861f147d037652283431429027e06f80c500fa01d41f283e10f561e74087809f03da09ac0128075087a0f8c00f843501da12f40ec857901ba03e44a3894f122a24cc1b6893481db00ac00b801f005224dc4a3894f124e03b4491875529e109ae03a837d057d027e18780df00ea01f404f837d00ea1b6c06287ab0272474c19c82db1bb20d1a04fc0df061e031403a87ab027209ac04f86d70e7a0d1a1b6c2ff01e90d1e1cc89d884d703141f283e30e8a1cdc1cc86f10bf1027e03e80df013e09ac00b80c500ea1e743d5801f07c2064c1e183470fae1a044f0434780fa064c21e8029192a054c1d584fc84d7005c0148c68813f031403a87ab0db209ac063809e86730f9463d409f928e027c491430f80ea01f41bf8ab681c7038c1354307872a238c4f580ed0ebd037e01283071256037c49c430780ea1b3c16642f786fe26b2166c2c1127109d648e827512850796865891d0662249a03ec02500fa076a087c025125501f603e8075087a00ac00b801f0052244449b810f058203143a281e502720abc16689432d6e3b1c8bb867717fa010c70e41e5805600a400b801f126e043c16080c5004a24ac196807507ca0f8c39b8ca30dda253c4a38395136e24cc09186e103c90b06012892b00ea1e5c3c18943028f34d44a7410f804a24ac03a87410d9e031406fc795128d01f603a843d00524c9c03e40cb805600a400b801f126e01d421e83e507c610d465186bb129e2b1407690de80fb1f744884025819601f403a802b002e007c01489330582009406f8a25060a0dbc48680c7129e043c1b683df128e1ecc3da8943126e03b421d893509a61824497410f819601d4012830506de253c51282c100fa24cc06f810f122210b400b8095087a0f8c21a83e105ca0e94366857d03a624542678547028e24d2012c2c100ea01f449986d9021e2444065842d002e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x142e0389014874356ec22b881c83ff164c86a408183fe020416084572992410a0ffc1ff01020e849e4909a83ff02040ff908e887b186c21e447b82b254720c8c5a703dd02060c8808108ae53220c8d4c50742020416084571fca55bc82e850d10ee32ba040c3a107e2061c9098477084a166404085d50b1902061d0921303fe11dc2ec90cb010206440c382c108ae306440e86590cf2503486b857f0e8e0f543e087c5020633320c8cdf50a1502060ff85d9219607fc86a83a1242607fc70c819110c221ac8d5847b10da1f8c44380811e8d17662cc84770742484c1f88425030e17560ac8b368b3307fc1d082c120be4f24829458da89a4f2487045898c2240822a9c2011e19127e2ed83be83ff16240ff849f0092115c33b847d110e1f8430d826908ee184401a8ff70c0601a224fc1ff0b12186c1d0921304d211dc3088ccf1ded07fe2c483a10a4a127c94981fe893f115c2c483a1030e484c22882c10cee11f444289c513fe220c24f91cd100e141438f8553147a3c64250948c8b1316341d092130b123c7c100803322f116361d092130b1a164e8e08f3c8b1b11dc1d0921307e21094134820b14e616241d0818708ee484c1f884251bea2cdc0ac8f328b1309a41d09213041611dc1f88425058229cc786457982b22cf22b8c15903f115be2ed83c08a8f0474a82449f8cee59621d0c3a108ae0b0424f94c920b5127e24f83a086db1ca4118836c893f115cb17845729920b0424f85472085159678680711fc9151e16084571e1a00f4976953320a9127e1608547093e410a2a3c61b08ee18447f2449f8a120b0422b804f252e414a1d0d3eb0742127c79c945321f1127e1d0835b08ae127c01d92dd094e21848d5942122d2221ca0695db0afe161c2a3856527aa15bca29812b200a4324b8f927a8adf21843258ef68acb3caca2990c68a8f0c848a483dd07a2438a24fc3a10582127ca29905e893f0b0478643a18582115c24f85470aca00f498990d1074241147fc803b25ba129c430864b28410e862b783a1064245242c390cb07aa435a2b7c2c120d6114c6fa80972196088417c456585823d247a28df50ac9151e24f82c10a8e42948228571214d151e868854707420c842c090cb1bea445a2a3c2c120a5127e24f856f2626151a2b7c477093e18442298df50582115c2a3931f25860554110856f2086337484b456f88ae15bc82d90dd21ee0c6428682a7111248122b7c56f07420c8458f456f85f241522a3cf3908ee18446fa82c10a8d127e2b7922b1df240447fb812b0b360b042bc8ff3174a0c8424f45799bea15e42bec321201515e61608fe48adf0b04915856f20723fc481f9003064237d486f456f858215bc8008fe30ae35184aed456f858240442c091191fc9127e0ca90e1030a074a1bdd3cd08a20f34b56837b0ad907fe01a804908ae19dc9fc9543284258cc441888703fe1b2c43687e12846127ca5a42c1a34a0b022b6d33f2a12291cb2345659e1e432c1908f208a8f3c3478f83211e6514ce0b7930a8a43218496e42c1881e0b0228dc41b03b50b0623b851b058214849ad94c5207619bcadd888513fe464c80e918901fe08ac81242c18a361484a62853301fe115c2a382c11aad151e23b843e8a67531428d852102fe5814110845708ee4d6c2e7843f201252a4add836d1676221429a96528a43146c22994c68a2319bc2e383e913fe144228dcddf08ee0fc428d843d21f1146e0bf8ddf08ee0fc421284570a3603fc21e8b3721c2058484d8f3d278a2074aed90fc8a37377c22b84770c22531428d8c19238219bc810451b88ee18442858f07258a0a9a288d24910ed038e027847707e210942e7820b1e7a3cc433785c727ee038c6ac8c6104de175c3498d330f6e318a285c6111df513fe28e83e285f3058417c44f9a7423b8227bc80911e61cc227ac7430c1e308a274c61507f11376289847507c513563bb8bd4898722144e28190897b1d24b1141918e9a08f4a4f8191005e5d62256c4510e9a06442484493860a0af2223cd57219510fe9ad9014887b171c2e78425176910ee33e8039082a23fa21ad55304f50f0602783c0802f005c5b9442d802e212a0f9c01703e503f600b80fc87f3005c4d543e7802e29fa1f2c0170e1d0f8e00b8446805b005c01643e19106548a1efd5d726410f0e44282b38fce208c15943c184aa21621dfc223049e4b8a056d52f01590e9633683a4858319bc20782c0875738ccae7436d8cee0db21d2c25327ed06661118253073e460c8c888230fee211441688cb26ee4db498b851104f65614329819900960edca8f43a1881244621cac4a700761054a10437fa76a576a1bec8851106208c8b4934286ef532c1b7c8851106208c8b4936d001258aa1b6c5c72c9e0a9a1a3c24f04460d16a9885092a690ce661787270b0e2302187c3190176557a183c71b06510bfe4658e6285f3142418c82f7903e189209fc159027d0bce2d283d285cf041443e42cd82d2481a160c47d110a27fc4a042ad82da56d2155c45f0553093c150d667245109d62208c9e84e7184480f41eb8cc207aa135d5b524ee1484bcb42118a32577a0f6ccb71b3d079617e869511ad038e22b80e311d107869e18bcc8393356c4f185fa828f00dc0218090821f0114995410d883a534a07ac20121a503b60188a211f2d039e37984f881c7) (ReplayFast.packedGroup 6 0x92247cc2e91c4923ce1388b768c0318045d348ed91d605a447648f18452390a476c1611f3123ae7e090ab02be4472474c1b124e923962cd92be91c73f0488e92e720d9236e8828585221117ee7da85fb220d1dde6638cb30eee3312449c49d11251f2e7e690d7044a1f2a449d0cb044a3f0224ec22304523ed207ec49d01f91f2e8968fcd226e1f2c86b47939f9216147e2478d9886562414e40fd81fa133a3c2c8930f0a1e343c98bd68f0b2eb43c28bae91af00d401d80391dbd230682397152ace1e545ec414d834a053245bc5811fbd202640485830b0e443a45acb41167e1e1459e4809a2261614886477f8efe20223c8cbd117aa1dc45e9478197522f0c3c08bc88eff1dfc5ea877517a51dfe3c8877f17b122b602f937905dd20264048bc6914b2eac5d0833517a513565d584d517a50cc619888a506920cf45cb48a596c60ccc5b2433196662cc41988b348f9b10643e645fd8bfa22943c9878117b1212e42590da914b2f443be8bd491272f4c5e88789175522465cd8ba9066a2f1a10ac21521c520ce19b883291132fa46058c11066a303243ecb5b264a2d621decb33167e2d041de8b3490af323c6328c7490a700e44ae47799682309c59c460b896a03a207dc6f301f50cde3058337170d182e5c28343172d18065dc8781177517f65d58bad0ef22ec20f0c5fd03c2182c3008bce90830174420880e8e231c4486d44d189a213941ff484b90963f3c0b38f88909705a40b1907a9093070414e4711ae161c447e746e59f9e1b947e848459a7646f46bf877d1a710856b6c8f9102ce3f6a094cd47042a364c09487851a990e269908fda870f0e241c3830523cd1006200884189a6101241dc71b064917c62f895da89b3017440784d908090ad615a8c54906b059c6fb483396c22d8c1978b64856b31dc3bb8c78828b00d415a4007828a001c054482d8cfa33aa051c04701460654918481f88ba59e240ec047082e00c43e6933d25f5202e091943c90132f0c3c28bc49007057c2848aba8fbb059cb9f47378a12058439b47d982c246c23ebc16920d91f5614292548f97116421d47bfa4723e0a3dec15d29d250720bdc17b28391ee6866822321b11ede1178e428f6b129c4b647ad882a4b9c7f247a982ca1d7a3d3c22f08751e960b48b488f3f434411790dc8f3b19f4468479782ce1d7a3c5c5d70c251e1e866822f21b11dce11f863e8ed3507c849476788b21174815474b86321d2a3afc5830a0e37da3abc12b28791d560c497588be3221444e85f08e97088c0b0953922ce21323a4c50702ce26f23a0c50d29451cfe0b4815f1ff51cf60218d3d1fd11cae22781730e551cde39388c127c91cd67fc901d1fce1cc619090ca8e5f5a9483d472b8a324aaa390c4a71fd91c7601b90588def143437b4717889e4cfa388c1611f351c3eb9f88532a711c2e021815d20951c2601b96d68e0b113c31e8a650a951c0e97c8e048e03169cb5683cd024612cc3a1975e8def0c6465546ef9c3e387435d46eb834a0ab2374c0bf02da49a2372c5831fa91b8620381ac8dbf057c84a46d9830a4c7236ac40b25cd1b4e358869f09711af635e8ee28d93417c5d2909a8d8f5acc86545fd96ae2d4c2fe8b588d8b0d3462646bf8d7e3cda361c4a70816229496e46bf8402433a35ec2011f491a9e040900e8d2b088c7b9469388a64b0a325c50525dd18d678881691e2d187e78f815f1ac518760af8f1e8c13075c1d781da85ff0acc17f460383120f140ea45ff8e4a2c422fdc169219517e62d3817c8bef4b9c7f344a58b9212941f445f18b025b7a2f4d3b52a4513fe2849662881f517c43741358c2e13fa049c67d1785020609a840f0102115c2ed866527d6024c9f98ee3009e222c7b788d300e2398c7d2450b8a163cf22b6c44f096657b42b645e3844a3cc22eec5c3067d17662d993ba860716cc9124127824e0f540c08a5085cf08941814135881e4fcc44287e701260004045888310da4c4422b93eb298a020417381350ac2271420783eb0a564e1209ac457298a4fac332840f0126000404093f3110621b498882e70bb204d486845d988ae199404980010bb6332a173d3f3110a1f9c045866511fe271444184770b4e1764b3e85250dd605541f583ed094217242e285dd001a1ef4108858d00860b9a2eec43f112917662d3808b02aa088423b967d07d60fb420884a10b864f3c97f45d584d2166615793d48b1b404c0388f3a8ac340440388f38892708e4a23413588124b9c829803908ae04d460c942102be3cc42508481ac2a423a208c61120290f869a483e0874305f486542c1ae5e432a0bdca2d2bb5038e3f294248103038c160817b081e0202071c0e30582114498f84770596020420891d883ff124c0ed40e3881e038a010c17b0a3211440be85510c66008499340e38582484c04091f30b1a0b0404080e3245605ec28c91f121ae07fc869817b0a3247c42288595147a4d7470c81a90e72053c1d697970aee135c0ea41ff8b0a07fc334848083ff013c22b8885110645a443680a30ac2510a071c2c1242607fc1d080e28b27184481d42c1881e0b04a62808123e64042160c593298a0204160845723e605bc7f2931d0076129c80a865f2841164ea62808108ee164c2cc9607087d166604082c12b7622144e291f325ba3f922c9c08123e6163680491c11df1)) (q (ReplayFast.packedGroup 6 0x3f5c7cf845b0b0e142433482ab882a5572154c0711dde105caae4295807219fc11292f50fda1f9c53488d3110a116c12784352af109ae22d80f72132564c87b4133a1a6480420b858c81ef0aa407b81330cd609ac3ae876f0bf2436c1db8269049e0a548f182aa855304cc13582130a1a425207bc13304d60acc86d83b701ee19ac134875d015a1dbc15491f31f9e1b9428395870e4e241c44e973f0a6e055442584a10dd6048c07483ad03963522159c0f7026609ac6fa8fcf0a0e084a155cd49196e09a4127964519f90aa618582138cd6119415440f781ee04ca0e3c66b055503de33580f6826704cc13590ce826704cc2278663055e09ac3ae80ad0ede01c41b98d9b21b6071c10942a18aba494a0e3c76f00ba386ca038d0707ae478c0e3413384d602b4150910d02663edc6fa91f31bbe0acc86d413384d60a84886803902663b2486d413384d60bdc150910d1012198c0568507220a11943ae9349270a218445488cb0ace15a4a72865307e6065412587a92a320cfc05a80af20ca12842e1801b001e048c09992c885430bdc331826b0eba02b43b7807105f60a8410990da8617109c28690ba8427109472d8d6b25a258fc4898212854311946fa84931f9e092c28382a085f702b413582f700720bec86d80711d923d64bc1912685f702b417b80710cc61d743b7849323c6109472d8d6a85ef198c135875d015a017423982fb10120bdc88642fb80ba1d743b78d070ed62f520e3cd4921b646fc0e38d310f020cbc1858d1a85ef141c46740f98452428c07c850d02ba0bda159d0a320ca361c0e6419d8cd2067207bc24f056603da0e3d527280e41bc61281c71a920d241a6833319a2365c1b48d30857f1084a1d426b815a1dbc15f8765172209aa151c32320dd09ae3b5891323c606bc48880b484af0d541a4879883db105c518412982da09ac0e840d1882e18042fe40ad81a243c406880ad04ae04a4335875d00f21dbc6fa90db076e0a548f181ed1a910a5667e963f19b1095e0688129201e4f2c7d54129815a433c068c0d1202604a4056866904a609845be4129815a434c068c0d10b0a11646fa812904ae402c1db866908fe09de445826f94d2589212bc75d0cd211642c2825308fe55544454129815a402405680d10252484c33484590b0a11fc441916924963cc2094c0d10252095c6fa866908b2161423f888b14d2402c1db962484af1d7433484590b0a094c6fa847f1116220c453916924fe4c5c22982572b0e425c9aa8f3884af3cccb039090825302b4868866907c103460688faf015a034409490d282af098460440d1815a034433484590b0a055c13782571edd09be33484590b0a0f0c23f41578eba19a42c2844f0ede3e94804803909aa055a0cfc19f09421eea068c0ad01a2434c7d78129a796404a068c66901a20f8480840d1815a1dbc3ae866908b21614068812904af094c0f2c47f033b222c4699228825343447d2850728c602048299239219903465e18bd50ed64b44b1f891323c652ec1c6892117422eac4528b7d168a2d5c13782a305f60ee412b819d1cb216fa056c0ad08a64f2498e91b702de034409441cd817607e2094d0f121de160c09440d1815a114c3b7823b186e4c748db94530db24f243b78d5701a23cec20b920081a31614334875d1b0233440e68d4904ee0d2c6cb40ad815a3eac05680d11f5e16143ae8669089e1dbc1c18966819f169c2b640ad8ede03442278383052a0dcc878900f0eba198c0f280ad1ad61084331856f21c902b686d84070e0204ac82c80ad17de058c68d8c25019e05cc6b990950a924c641a88d9689ab088461b89668717058c786429581a20dcc14a90df007219a422d8415192d0e0ebbe87651226570a14ac6690eba0a521b9c44f0e9a062411c8e2f1455034606883731fa21d74331829481a30dcc878837301a2436c47890ee852b0a545ea437386e60e0a13bccd1053a09dc6a44383852a0afc7d7437381a20a5415f90df0cd2116c01c90f70687161c3d242bf8cd237fa14ac76f2c7e1d9448991e30d3e1e1437f829a81a31dbc068427786860afc68d41e583ca3cda094d0f1201e43bc84a973b20b10346068891307a204a42fe41e59f56052480740f181e20792094c3d104720a54068c0d10f0a58fc331879081a304a426d82b104ee198c26a8bd3171e0fdc1b9812b01d22efc59e853501a2416a13bc2b10c7e2e44368883d18860b541c18e3f071504a6094820b0f1a1e14b1f877f10fa22d435f97730f3a2f4c13b8535177d1e3610584db0f1a198c26a8bd304ee2d5c5df83732ee614d459e478d8c7e1b44621866309a904a611c83d10c7e2e443b281290da21e323c0cd3b108a1e043ca87831b291e064228d3b1a921dec6a246018f0213c4300482b9faa1dc69e59036829f05c40a744e78cd22d2214ac949052a243a07dc0fb1516101213bcbd317aa1dc43ba8bd109ce2f0a137c82b04de09dc479426f975609bc5be483b907646fc04383e289b71dac3b282d50d3e20f21ffc4db09e20ffa488c42b2d751dfe0e6877e8bff08c42ff461f8112187a31ad5b30c692436333934a89eb169427a426b82da09aa474c47511d103f600980fc8b9b11c42e648f985be23e226cc47309b11d9e22b8766897b113c25e43418b5e0d02484c44f23c1067e227819e91f704e4ae842498b36) (q (ReplayFast.packedGroup 6 0xb3c25085c301d2568c31e41118e22436c2bc8f77206204447ff45798a5639547db936b1f8914aea0e87e522d246c485189af21610bde05f816d007e04aca1e92f324d107de1b9852b21a90546295837321ae0bdc32591110b5a3ef422c8589013a07dc7a4834302a242a42bc916320d505467de803902e616fc3f38151159107de040910b0b5a015c20a85f9219607dc3de90a883ef1084095923902e641ac86581f728f5192e17b837321ae14ac88891150b02141c7de8e971d361624a31906b024616cc3258f49082e4edcb4093388c9744547de85070b02518c83580812472442a295c52b05ee0dcc86784592c5e3cc2300c081219914ae17b837321ae1804295449782fe047c24b46018b66433cbc99213010218048834623830a1d5a300c5810cde2f0a2fcd4ad0bf2007a2fec1230302076a2fcd45b085610dc1ce44038de2100a2c9c65b14f514ae1b982f70a56164a2f7c03b02b202eca5291ff13bd14ae2958fa48b7f105c90f459386e64e947db40fd845a141c2c080fc8a571164b3e42b391a60aca1e1c233273d0aa6286819b05510dce30883c3202a14ac1e18373284e3cf22c6c0352a8d0bee04084151f9619f421d8039045e0beca1043738a560bdc1e18373220219f49098459082a3ec401c843b28425b140a845798b5a060cb5684b30246313c3d784fd03a60f2cad5456980024b922b1c7031d5914d62e39193049a287c45f800926e50fce353902681271604049437387860dcc2c9913d07e6509c7b143f388ba020489897932cf23f621c6c67d07e50dce17b852b078614d42c0867d06e60e3229ac3c305ee14ac1dc84210b0244042d9818b8cfa062a295c3c321e513c6a1f88a125b913560b387b4895f19c425744b78a0e4a32257cbd32346301cac044358b9e171c20a8d5887e710545dc43c38ce20c2a1a8c35110850ee604090ea871b082ca458c7287071f0c96983b303a90dce2d9910086a346542b1937686971bf496943438b5a06241ea801f25fa52b2166c2252ad903f60b4952b0599007e2d68747003d009e01380fc865f188c96e42f7a1a60bdc878867d06850bde8788081065e0d2417b432fa1e20d2c7ee867d065d0d2e87883498cee0c2a0f3c45d03cd0d0e1058b5701ea3cea197c611082a00e46fc903e8617171c45d4017896e12bc00b42fb894252b487042f7af2644d20c7c5a5031d0ace330825308d2357c44c82ab8bde1942154d3770ff23012151c9131c050a5622d843a84ef08a460a426f806a105cb19426ba83a1f9c0cfc8852c2d062e20a8d54829f14ac43b4133aefa1d9438a83e281ef1d7475340d3889e00e4a59941d0442055431f8e2f2b290346239805d0eba11642c28883033a55a443f824b0bae4914a368404805703dc01590f0815b08bc481402b8056113c07b80ad01a247cc43d85f901a604cc7dd845b1f1a19fc15585a727a21284a3a4133815a00ac068887b1c2a17e406980f702521dbc1d685f921be05cc22790690cd2058c61285a72412307439c87832f2e305a069c44f1b35034601580f7015a0344069814f21be19fc1db818b242604ca0c5d0df0316377c0c3819f1e5615e478c419fa1be105c13b94ca83173e7c777839f082e22320a7c0f70056034406990df0cd2053c7dd90a71bbe061c2bc9068829f03dc01580d10cd202b406990df0c360d6c03893c91dde3e7c18c8417029e3f2486f8f9f063210942ed8d611a4646340c5414f8ede386ca03906f07ae478c1918d311a3e348c3c1877d1a5213c46974133a1be3e7c18c808117420a8c7e440d39bea3eba068c0f7015a034409490df007204cc79d8071214e0574114831912ee024412587ed0fca453c8c19165032a034a099c45b0cd20a52068c0d10253116cb3c40d1805606243a68373089e03dc853866908b603447a381290afe15442828e2f027a5a5c11088ef20d104a60c4813d0cd25e742d38c1c81a300e43a68417033e5082015c0f7015a04cc8f980d122763f4401c814f21be05a4015910f076e08bc335809104de1fb2015d0df23e63f440d2807129f600ac1148b8b20fa048c094414fa3e63f4489d8ec51d860694135910f044a05347ad8aef086e4bbc0a7907d062e49bc8b7940e829b089496740d1815a04cc8f980f701a23f5c0a690df05523eec155958b273a22147c688230dd60c5c61642ab834a47cc20484171f92578c77742a9a3e619a42c3845b00e253ec015939d2aba192c7c6414da3e619a47eb858708b605c4155850525de05347c68013273a101c20b95e71ddd09ae0d283d109265374aad8e0681a302b407b8133034a034486f826b08b619a41549113045e02045ba912f2bc63d82154c0711ec20a561148b7484d700e4334845b0685034605680f7026603441358295222509ae14a826a81a305c40d283d101a215fc0eb426b815a03dc099858721a603460b8861b06b606943b7807104720f4424994dd2b62381c12d80d11b8e0472099c0f721e203dc135813321ee437c127874b213104ce07b90f7015a03dc13582b30cd21dbc2c3809d0552377c09942a988b63e7c7dd850905510ace86f808918fe0acc33f83b7045e020404787ed0fce29a4442827b049630bca03912e8567022463f90df0cd2116c01c822901222dd43f288430566444c0388f60856704446548071214d09ae07b8df504d6) (ReplayFast.packedGroup 6 0xe16005931326e20d14130859b0256155c0318385065a0f541ef8fd31eee198412982fc87bf098403c82fd0cc24f2c81a42fd99de33645f1858b05fa22e4a0b883722b10e16005931304c209141c28c9d1fa50e1686d816907090f6e88890db07b6419401b859287b708b4989901b278a428c2848db118090e16117937126260e1215dcc1d05762f721e5d0b100523ffa1c2c08f0fca45a43f6857b230e40d44d7912a86d341c40148fec868b435c8a0912d1faa118c81b42bb97be162a013c2bb0c15002e01397930015082602b826120de39ac0df81e900ed054e1278344801708240fb802708a600f404b8221263e06140aa94c72c0e002c0a990ca85f30c641764153911e484c20a81532226419ca1990a482a7054c82982f90586429a049c5810e91002e0fb888f0412009c229803d012e4c7c0c29213298e581c00590df21c616cc04990dc80170554909800b20b6020485981cd225d002e110815501020c9c127928321d2424c00581f8864f142428390b485ef020482b42c38b02141c2048df68413009c867979303ee03e4013418b817654c207cc453263e061444790db21ca199c2ed840b077d03069048042804f030486b802708420e3487a40c18b66009c210812b03ee186c104835b0182062c7dd8665082a35542c08fb9089e1d0c07c870109ea482416190cb1f06170c1938f951ee200ec250819b017605643a083ee8317186c104835b025616cc0c584f5064e128422d85c3082a0fa48d58887054d062e10485b3057e19b491c845b03163f5c1ca8f8c831719b42108415031616047bc825319c103060fb861b004e08241ad8421025616cc71a82f706d208242d980c1219608242d983850796444c8348169094e4f7a1e5c421082a1994b0b8d55110a16043f3949d20cd0e1601c84210256473c0fd841508b61994b0b80d711fe508444585c3044212843e892c90a06552c37a878a81830f543a287c50f821be437e92d1247203041c1c15504d50da6227874309ea170c19384a1095612c4986864304422752193c743089e108471a854b0a0610dc22185150df2552c2dc83f885ef07dc0138129041109d620a92e6841316cc21082091f6e443c13a83d50e8a1f143e086f90dfa4b4491c80c120ca50ec0b8901b2582428a13ad10f08ca3edc2d9842121b609d422787430e024824832870b2866428a13ad0db1f6e00e4764910c84133eac2d9842102560824227874301f21c0490490db04ea0b0e2109407101e46743b942758e1600e411780910fda460c8f4839f1ffd08262d9842100ae04941ea87450f8a1f0437c86fd0eb64b4491c80c102aa50ec01c808b0fda234c47b86671d4d049686d82bf045e0494b609030824b08bc01c96c11d9240ca013c125004e02043e5412583ee04940134153a212418c88396772141049630081250e8a16cc1ea87c50dfa1be43e092d1025603e44478127018205540b881111caa02047c38fc71f9259dc7cc4125824a16cc227874324125ab40a980811f923e1c7e08f99017615c20a9c5b3111e10541e94125824a105404091092cb6441a092c1251caa223c0408fc91f8e1604283867d2ab904964478039010200fc09282f70cda054c2c087a721bd054e5a495290fad049601f88ed022359cca0e403f8f4e4472013c1f721ea04ac013803f01f3113c2d9839d07aa062428b96bd2e7900fe01390db0b66113c3a19209007e3edc88780f9220900fe86d888f007e39540a9403f8b66113c3a192092d5a183c095870b045e00fc2038eab184604442e180510a1e5b6c250854b0a0610dc7179403016504462058208807f1d0c2278aeb04ea0b3a013c5b3025600fc013812507aa1d143e287c10df21bf419382c302210c9e72a8fcf1f3645247c442c38256049496880c102aa0b0c09581d9032a06ac9f386b10d5e133c25c85df09f6101c1b4832720e22e948584369844a1cba193c6670bb635c46bd852f1b1d0b0e03a8209a04e14ac894407580ea102c11083de824b064c86d81d3032a08240929105221a428c4fa9064841339547e78f9b06423e22092d0db045e1cbc1049129024a41c2104c03921b6102c5c58ec920f9009e01f85b30256009c1ea81710e8a0e0c3e086f90dfa4b44060c2c30709009e01f90db004e443c7e89129227641f4117966e804f00fc42585b3025603040d2805115de076405783db0412009c7db9105221a419428386c317161c7c110884e804f212c86d888f004e054e7e28667093d009e21b8087045e214c16784a10b86244496487af06d213f4013815284135064b6d40c19096030486d41bd88164da2060c0c11caa3edc7e2936b1eed03060608111a20a443436a9064818308bc03a9027224e41c433392e72636181ca9d4075a83a1f948b4840b10a626bc3909030807f16cc09582f700ea00fc87840759bca391475f8e8b0c1e037471a815f0e8a128420390db045e214a01fc12705ee00fc2d9812b21b61c440de81112712579c028918d041207640d792d300ea13ac0608b9127ce0c9c3e0883f106508261e581c123f602ba060c03f010a01441f393890b6604ac0ec81af25a601d437c86fd041203aca6c81e90182558405986bb0e6624422bcc7f9292506f601f85b3025638240e981db25e60f2c90e92891072101c7188a87037a07a4059842b08723eac86d822910a6)))) (q (q (ReplayFast.packedGroup 6 0x1084a0394d3101e48e403f96112836131426586910dfa1a842d983fa80fb012c11290ef01a632c403e40d3a9661f94989888f2bc2109c421404b9f56034c1a49371024a403c005800d0cb2089419694b30fda1f94534916904a64db49bb827b2b0a0e4ca00885b1cce012a069c68d00170e14069800b26e200aa1c2c3850c020e1486743cb88124e721c2c0d3001600ac98983850cfe09841278b7c82a740c47ff83db02a50e16069800b00564c4c1a4c3f321ca32c49b541e788ba11647bd418f88ba3dd2069c18f21aa4d6c0c7900903ce11740f3800b031e0d2490980d321a254b4110800b0b8e10541c640d38ce6484c3b790cb0eb21c94069418f8016079c1a497930cfe063a1a4c349070a43521dcc45d010253243df8fb4871b19cc391964f27c90e161a48fa526b6079c1a496c920110d260f38349077210841c6434983ce002c1a484210cfe10d21a4c34926b6079c72a8081199e3dd21a4ca6303cf079c8674345aa0649b2185c4a110a5079e879800b0cea0c2a0abc40b1d81034e2e385cf1b1500a63ae8c248017055c86b80d3242600a400593132f2604ac2cd92ad03ce40bc81e900708120d147fa8ba506420654ba14345a626484c81e859b02564ab480385092f2640bc22b90d7236e114c82086772519079e2cd812b255a5e4c909803d08ba020489990b903ce41e405d83452272567ca9890e2868b5e4c04094c920f1079ebc98081236e114c1a4913882af002c2d080d3242600a4989979302564ab4311815708a6531c13081e7082a0bf68088ff70afa3f920f3c2fd0cfa4b1a0abc00b262600a406997932426055c0f384150c46168409592ad01023ff48148feb0642408a0f3c00b01a6484c0ab80290b4204ac956979303ce0bf620a82fb810209d688390a120c60c848a483d52195079e014800b01a604ac2d0803d262619f40f38253074a2df402283a328e620120f3c12b00164c4c203807f04a62df41d19472831f0c2c1dc40d38052002c069808126e243b2069c0290102034c0c7800b26264dc480c8fb500721054332961701ae338cb6988850b8608843f3863f283a1d142fd40d380164dc401480d3022b02047d440d3805202040c7800b262609d417d81e70cfa034c9738ce32051034e22e808105f600ec09585a1022a23fca4881a92d5e08bc44288e30fce27143a180d285f7020498993cb1fd509d600593c5005216840c7931303ce09d433e811484eb02047fe8ce3299640a4a338884822b0204a48888511061f9c8b48253074a4ddc9208001032a0884117808b02aa04544c083d511d5079e20a8028831f00a400581e705fa079c0c7802900160204989937120321174a64906283cf00a4005827503ce0204989937122720bec8984275831e00a400581e701024dc483b82751f95079e00593710052063c989808114c63e1c5fd8f74831f063c014800b03ce0bf604093712215079e0c7800b0052020498993711f6a5b2480c418f831e00a4040800b2e9a00a40c7800b01024c4c9b88fcd03ce40ba0c7c02901020bf40058345070a4dc40c79130870b02045319371031e3f1a1a2c00b05fa00a404083450796047c2d0818107aa07540ca8081278a4c4c9b890b7205a10540af845d0cfa47d423e4345868a002c0148081278a4dc47cc85091caa3a4a1a2ca6300510bf61a2800b00520f7c17e838487bf0204ba643858052002c1a28081070a4dc47e64385868a00a400593c5023e155c031937121c608c4a5987e7110a19dc04080c7217201ac899815d08fe060c5f08bdc868b0bf400585a10052155c33e811f018e018c5968be117850bf600593c500520d1404082fd0a4a438411980810cee4dc4475806b2dca123a1a2c00b00520d14040838507974dc47e5438581024c4c1179371205a117421d43458e52149425742fda6e23f0217dd02d08ba0bea014c029219d055e2d0811f02fe076c1ea8074805300a4005931304c200f4bc990e50bb6199c03c8cf70bca463402a880480eb00f40bf92b08053433c7d58157001600a40aa80751c32144c86d91f1070901d6014800b26261dc41e585a107aa055403a81a9130101d636f90ee8053055c0059313005220ac9898e190b2a436ca79851326e212f425587430c1e08bc3828563261900a687a802900160d140ab85a107aa4c4c2ab812b26e21d1417e8075224d0bf617e90270daa3fb217ec32d00c6094c333826105f900a61128028868b002c1a290db26264dc438e822f01221f948b490e5135e403a1a2d0db045e00a60059371018e4c4c1a29371262600e404887e507b6499c893802920610f6e2348461204d0f2e38893c510950e160ae8163217e4f14840436983520d360b881d6868b0f2c9e283688577171c167415780164dc40ab91111f6e0fd48824157870a002c2cd937102564c4c2ab80630576055c1968261068a0f5403c866705f90aee7e98f771f8a094c72a925c82af436c117800b26e24c4c0ab9035005244aa0abc00b26264dc486d822f0b3604ac2ab81571b46409a0abc22f02ae055404782b385661fb20abc2530cc20aec0b181568577198403182bb02ba0d344d7907121624cb4893434d84a6198411787f30fee27fc534946b069a09ea1c2c00b0b364dc409593130aae018c1308345070a44447db807907b60cb41ea865b05f90f6e86d816907b5) (q (ReplayFast.packedGroup 6 0x377c20b931d0db205540b784c50b02141c6fb84af1fc5131686f8ff10642400a25cc45b006a105ca47965b207d12be9d994d0894b05bc9de448f88b600d420b84a5091e3f92252cddf278a40541d58ff6891f129c17ac665284103c607882af05ea123c01a845b082e585c44287e7138a50740a783ea891f0204873845b082e386ca0383d7049604b4332847d110a222c3f388d3283a05540ed84d90bae194217ac0f105ea105c15793d508b6199423e888307bf4d247d743c185ae0b642d986fd07bd0bd60408fc7091e220cb0b42678746099a0fec45d006a105ca10858d01be5564180857f019a28ba078c081006a105c22d80f103fa585c332888528421f9ca0e814f024e40a20fec081024e3dd2078c45b006a105c07896170cca2214a1087e7283a053c092c127202103c673984a505ea3dbc22d8035082e011c332847d2c6650842c680df0fa6049444584a7028a18140fe83c1114e376c7d98faf24a21d74078879a824b3ec4023845b006a105c23e96332842037c44185c3094e041c0a294f5024a3e04928816d032a49f217acf6f08b61994263859b006a105c23e942101be220c250810722d213f49288195245e15dc38a82f503b112960938f78893f065408394d4891f4eaca7d8fd72bde3e720e2c4cd038912060418471030e2c6a23fc1892681118e0408f54846b08ac6ab421f846a1c2209dc2550cbe1174ae793f7110a220c004882322d251bc10f813b014d110e239940704b20174a8a8e171c36061c1eb811d2af510ee0c48190886b163ca7044038cb2011c22d80312a422fdc441810722d24cc40e9413d8b4e04f42b643fb810242dc83b96a90cca39da1f9c0811f950f9e22d84e687bf1a0c73743db83523a221e1c6f308050ce6021815d20850ab619c90d6839705b40919277055a074c0e884370b66072cb9b80e9001e13421dcc0d11f750dfe1bf94c2874b155c7b88f951f7a530c2f484770cb219cc0a843959dce3b849768ef08703020479a437d88b632a42928ef121c23cb430f836d845253e21a4c66f1de10bf69a48f3a85f7011499841118e32044217cc3810612076a17bc03114f50afe192871910750ace8dd8962854f049c7b7411b87a2069470394dd023a341c00d811a8263147c09891b311c90a86a7a8192852b11dc01590e2847f142422d9395296107ee22e92ec82a714fc9d48828825308b422e91f6824f4b2c9da8c3082231c6c1f1407590861f9490c403f82b20e7c28682f880170acc1e1400180020afc00540018002180401f400b80ea00040938111007e002c3488001025210542299607298e5e4c17d4129807e000403a841508b63ee40058659010211f47da8885138a4b743df4127a4263e92088c03f0102000403a81112f264332088cf7107723ef2049c22d0b1101d600586910002196401f80750126432ca5684a100721054a1080f988ba4022049c00b0cb208a401c841500d501d60058659000200fc01c8089082a4024b69949108ba472c442942125ce1f9c2509053283e1202035d6d3201100fe00090ce800f14340cd8006800301ac01f921300160afc03a8fab08b61964348868d0b5a1d0c22792091ede375c6ed8f93082a585c0cc83a5110a0df47d38001138a08843aa4075825201ac15f93cb201d01ae01f806b007e484c03a81151f5501d601f9213047e002c34885ad0cb201d498986110e86223c093822521b6113c90495e501261c2c2038aeb059e170c5ca407586920204449807481a70b14a7682bd060a1a7c527409380724824b56870b01221f94436812b262601fc8c690e51962425482c85db2622354c15090f080eb00e48068cb12da501ae00581890eae1a42025c23313a900fe01f806b007a012c00586590c22114cacf8ddf263e05540a9820923e64c4caf4840700ea437c2c085071bee415203ac45b00ea129c1908093213101d6bc982f680d700fcbc9804b0412002c01f803d0096196403584532c0e567ca6382f70076129c20a8bdb05f901ae01f80750016012c34886590c4601ac1ca808120da0db483b403f81f2034c0058691009607ec22d8fad010200fc3ab8155022107ee07c80d307b63954005869101f24c4c025865903f63e0496e91ab110e4fb47d741fb8b6604ac9898063018e4e240fd918d1f523ebc3b786590b024fb4442888b110627143e8886d0bb64c442528beb124a184a07cc29501f2012c1ed8f8b00163de4095845d04a602047e393711fae00ec2108de71bd2196434885b3082a0a9c06b9475110617142e484a1094645a4082850326ee21543d087ab04c224046738cdb063a33921edc12900950a5607c804b052a116c00586590d220f6c1ef83951ed90f7e22d839504a610549b884210b663e34130858119b50f6e0408f871caa26ca1e0c587116d0e4e11982b301190a5602580f9103e1eb2093c0810f0e10ea07cc0f90016049c34842098102439a07cc04b247203e2092cfa71f5e3e4c3ec8f6e81f3020407c8893052903e6040845b1eea3f041b782a68097012c092931301f218420a9c209280d03e6bc980f8824b002c09286590096581c01e959f21b65e4c111815321ca0e162ed840b078109ee3d8957080eb002c348862300e904960259793201e43cc658882e8097002c025876f0d2101f62e192ba8097012c069807d1f55034e989812b0016) (ReplayFast.packedGroup 6 0x4a48318c0f01f904a60618035082e4f1407ec5870102116cb96866907ce222c0af88d304924282069c0c31f4a030c86880fd01a6105c97380c308b604a4a6b906882530f542d985fc81a7030c07e841701a63ee4b2d8fba81a7030c86580d3010204a4883826b02ba42946c284730b66048c97786eb2c4210bc220883a8253116c20b8169283a1f9c44293f081fb034c04080c3036216848668475098e440cb14857703ea4482069c0d30186105c07e83d50b6617f414080f9082e03c40b88129027903f607e8081082e432c0bd816b220e3ed47428e81221217ec99c417ba03a3dc480f816902f505ae865841702d600340e592e702d250743f38285110a576c74a41cb801a432c74781cb20ce058c13541cb818e1e7caec416b882e3ee47dd85810a0e0dfc9db88351f2a05460ca81cb1f0503f6040841701fa441c7da90191d0a3a049739063050a4f1492a90a081fb168407c841701fa0f541b485fd027a054480e8ff922923f9a0a8c417025303c4aac815502d503f660780fd203a3dc439f826a81fb303c26390cb08e203e40238129198603f4607823f1f2904a67dc90a502ba03f6a0e94690fc9034e06184770c22020407e80d31f6a442c094901881fb1dbc20b847702a2196407e83d504fe44547de85891d363a5c88b93ed276a07f213fc47701fa0f5430884170b6617f413f817101e20a0680e85f71ee109fe2d9847701fa0f542fe8611082e04f413f873b264503f623b8611082e432c07e91151f7a162474d8e97222e05a499c40fd806a5b1c865901d1ee203f480f40d38186105c2d080d307aa0da42fe813d1ce65a4213fc1291fcd054eb618fe6827b3ee47ca91491f0503c60eb849f03b5035e0af899081a711dc0618611082e034c06b91152d1e3ef206bc035082e303cb63873481a7030c23b80c7278a034c88a8fbd0b123a6c74b87d52151034e06191c92c6d030e07880c327920abc07880d7018604f4ab78adb030e003c683876b02a6169c06980b3245a1284a8d91ab110e105c880866913f643f2069c5a715b6003c68392a704b20a0c14080d30dda1e0476d4153a54e08840c3845102a610dc2d3922d0aa2128438f8cbb2a35054e56d800f1a0e4a9c0598259050609fc06986f10d3a1aa437685d30c1904f615780f101ae030cab7844308a22b6c0c392a70b5a0f740078d0b0442341c09e8437245a1544250871f2a3621a42bd84ef25a61964a2b951b10c221b487580492b7904f668383dd01660a0cb6a92d3062a38a2069c187254e04742d3828103b5030e06b80f1055e030c9ea847701a604f4212841708ee223c162844f0cca11f45ba888504421f9c65c941d0e9a1ce44898d9b06522eec5cc833d2f16437a09ec47727aa034c4478417084a04f4332844f0b4e3ebc0a9817d1b35054e179804902a656f42c2886f1f4614349c242f388ee3f343c997a31f310a9e0c18121245a38a209ec6830e8616b41ee83430f8a1f0496882a7187604f2153c5ad03065aac2778d0a833b096ca08413d81022e247e040d381a6386c1eb812d0b4e0e0c0ed41038e86105c1e9857f29a209b40f640d3a7aa105c069866508b600d4a1084a10cca53ec70d85a7280e41bc1eb812d1b5a092c0ca81db02aa116c7d7819d02063e8a069c05d1c2e386c68383c08187035c07882af027a034caf282a707e6020489a8eb708b2169c06183fa854f034c23b841708790a969d89616833b0674b9640d3854e5794239805d08ee0a9470d8d0705ae0f5c0c890e1048e46fc0694191831211cc70b8190854f5a4c2398417054a573c4418faf100e3e4a09ec59901af03c406b93c9027a035c07892a7044258dc80a413d81ae03c422e8451006a105c0c38be70b4e04f41f584a10a9a141443b413d806a11742df40d781e20a9c20b80a108b6113c01a80d70cca2dd423e94210442221425087e7197250743a685a727a204f439e42c58d060bca06bc4170142169c40e8221089e00d420b80d72c2e170c4428cb92d72151420193d283c31434a1b419fad72067a0a2cab3269d028e0a280a2824b580c442410388ee1434214955d10262a6c63e40fb8632430a078c477055e03c40928e7301f64f548f98103111e0204193841703c2377c98e815521d2020420b85811bee12bc82441e18102596c89a410381e20494a03824b055e386c1eb805d1a0e41bc2398e171ce603ec9ea841708b6040c229823b1bbe4c7436c82bf2a4e0f048f181e121be438c0ce95da83c300d420b883329da54bc16286db1182212444886590b025084253908a820711dc15780f1024a39cc07d803508b6386c1eb82d700ba341ca0384731c2e4f5420b8103065a061408e85d903de1a248f1866507fe2f54a108bab07762f42081ce1b07ae0b5c02e8d0720de501c2398e1723e611dc8708323023a0ef4069828304fe173c33281e102065222069c05d1a0e41bc41983312a5e0b1436d95271092034c34443bda1c258040bf82830bb2076c3ac83ff0f0a0ef40b090c881f74f5422d808123e603ec898912f2166377c98e86d90a1a41cc0aa9429223903eea03824b1c360f5c02e8d0720de11cc9ea845b01023ac4041841721f2114c98e81c3078219948f19521110a222c43b88d30a0a19441f185d70c2a185c07d86fb118243ea247c14526c248ba092c12501e2049c247845b0972))) (q (ReplayFast.packedGroup 6 0x37c0b781a916da360c00980952366166c64240df802e034c1578093004a3ce49ea80f301bd03e6115803b1b6d03ce77c845d25da3c7a04fc45b0cbe03cc976809f1e1503ceb00817f024608842ec88631e7d037e20a8f2d02c20c8478d817f0632166c5898323166500960698093002e03e4079802501be489c77781e70b02141c20a96711de1037e00b8093004a040c23b94fb01be3bc4777826309e233ec76f40dfa9f6005c9d28462804b11dc09880250102037a012d3a50142303c0124103932a3b9a079c0170126034c15780f901e6040c77784590729040e00b809301a60abc07c80f3002e4e941be40f99dda4e947b140f3a7aa10540508edd08ba0e52069c093002e0abc06980f31e72191c007931d02de377c11d8103082a03e2081c3dd0d064ee414c81e9020645c410641038b661a0c1ee96d51a0e04741e0951281e7034c04980171e72191c00780f301fb101c20488dd1e6903ce323800f27824c740b78ddf047603cc07cc45b1e7e562c9ce888324ce3c2a079c3dd0d064ee4159829881a7024c00b82af082a034a078d3b90bb25b5414c83af03ad034e06980f901e603c477640f381e63ccc0b4826a81f3034c07c94fb19f6235c07e8eed1dce3bbc76f8ee902ce0b0a07ecf3919f653ec07e90df1e225bbc7a540fda9f603f47648f531e320f2c7b440fd834a53741ee85b30d065b540ec811d04b6512414d40d381a603e6771861f04d503ce7a691e91e0503c6b2d8eee81a702049e280d301bf303c77440d38c6a09aa061c509054903066078f208127005c798406b824a0a5a00bc0c3002e01ac0a7803501bd01ae23b80170186034c289859500d6435c04986732c91024e04084770b12442c22e8047091d01ae3b780c308ee005c069806b0126053c0fb865904de171c86a409388ee184401a841726ba128407c82f480d7034c2d6876f018611dc00b8611006a105c035814f03ee1964a10847d09422214a5687e7219603cc3d980fd018203c47b8809316e9030623b8611018103f662780d281e711dc30896ab0a9e03060aa8173283a3eec7de8f711f0617bc7ca40a38306048c13d406b8186034c00b851308ee16b43088035082e03e405180c10cca11f40358883245e4e4404940c1810239cc88540a39ce63ef2049c0931ee1005e23b80c3014603f400b845b01a61d0c01a8417030e16b42a784a105e9005e06180a301a6005c23b80fd0182116c22785ad0e8648240818fbb1f063dc40798f948207040c0aa8128818311dcbc780fc802f030c051808101a6005c7da84770102116c01a8417027a418c2d380c121ae236c33483e72842055402184a1042104f623b808108b600d420b818310f6428408190d711b619a41f3813d03d9040e01a84170b5a1d0c081854f0cb25afa060c44f0e860304094413da84209bc110815d0942170c0a240178186028c22d80d3006a105c00b813d21ae19a4b96942104de034444283b90942170c83487e729665074a4e822102aa0516b9590ca827b01742398e17010a116c01a8417055e16b43a1813d0942516c25584b12842483c1fc86590d5e4a7a09ec44f0b5a1d0c904845b295a3674865815502523eec7ca81cd1f0504a620b810329c6507200bc0c308ee028c22d80d3006a105c157818310f6005c86b802b0cd25cb4a10826f01a222141dc84a10b86429c3f3941d296654440ae82210581005e0c184731c2e021422785ad0e8647c4b5584411082128400b94210b72196496f40a381a6030c0518513006a105c0c3935d2ade47c425080f921ae198ca1041278a26113c21a92310d5612cc0a240a381a61654289844f0102030c20b812701463ed467196b921ae2214b9640a388b638648658035082e04a402380a282533dc4671822921ae19a4035412788b6030c0698e192196020420b8297024a3ed424e8ce311a22dd2092c47522060ec412f81f52c51034e06180d321a103ce01a8417298602ec0cd87f319e65d2ca6a40dfa91e4352069c0d30186105cb2d90d281a7034c06180df08ee184404080f322165b0c80c40f388ee184407c8035082e303c07981250cca5084253815320d5049626384770c2203e42cd8035082e05fc091866508fa508444184a122d203a427e9251056206542bb87a303a903ce23b86110b120eac7fc40df8186105c06980df024e030c80440df810247cc6ef8df52756428413a90cb083e142415640d38186105c23b80d321ae037c40480f31f723eec092861118da0e947b880810be24edc7da84a702a10496061812881e7030c23b80d321ae037c4048035082e0494889845929a222144e283ed01e604a623b80fd81fa435a092c0c308ee034c86b80df101204a40a794d1027a04920a7c47708ba1164139413da9a222143f3814f283904a6061847701a6435c06f80fd8d2200aa079c5c72229037e06180d3006a105c06f8fb921ae161c2cd847701023ed42638c0f1f2a44647c181230d221e745f68d75147203cc2508a3709fa0ac468c40df8186034c86b80fd0102441c60790a51d1e3a3420b845b2e5a19a4442888b11061f9c46991692d52092480e80df0602163207ec0c301a6435c2c3841725ce02042cd80c3006a03f407c94d1110a1f9c4e29255283a0fac0aa81690942432c2fa812920c6303c822412982465a9c2fe40fd882e4b9c04080c3006a) (q (ReplayFast.packedGroup 6 0x5dfa06ec66f2c72173c00b847726b600940f395e5082a020400b8bb52c66108401d9056804b11dc00b8001004a045400b859b02564ab41348b5f035a101c01e95330b8e111c337832f01ba580409840dd84d2005c01e9533088e171c337832f0e5204ac1109457118646ac1f484a101ba04c40bf851a8263005c031856503f6410a08ac01726e20454104412987623212012c081002e09a45af8071022a06b49b88407025200947e3412988ae063a08ac01726e2005c9098114824b01c400040fd88ee000400b40e58eba024a005cf0500163c62049c68d03ed01ae8b4835080cb019459540258cde11f444289c50a21005e20a809300d6333c00b80251e7901ae0128477012609a43088ef9002f00d400b882d00d5030e0b98f9880d7005c0358035082e4e5a035c025002e11dc1348410805f065460040258186020479a806b01ca009420a84c32c2d009603580e5030e009422d80c3005e03f4092851923e200940988b7b1e7d0496799824f01a23c7a07ec06b01ca186c1ad812901f900be03580e5004a19b4134845b15be4a9c593802f0442203c203847d024a58ca072c0c31e720394049866d07c203f60618f3a81cb030c79c80e500d6567c017800f0136024c336845b018623742039421094e3c32072c09300d6030c9d5859b098e303c09e84072aca23742eb801b001e0114072866d08b603f4336845b029e4db498187f6829f3bf477a818b1ded03960bf812301ca53b4280413d812619b422d847d2756030c098cf3306de3be207ecdbf1b863c0c7a681991e51037e9e58f0481a3088c0f0406b81863b8c07e806b0e9a024c20a8039299609b4b42406b882a024c06180df00d63b741bb8ee680d7105406180df012609a407e806b1dde3b9c227866d2996221406888231de61d0c2d69209073e3b8206fc093082a037a07ec0930cda030c07e8eed02620f847774131882a03f40618eed0126532c442845b138a4b7476f93c509f103f620a96870125037e134803905ce5a12061c01701fa030c6fa808104d2105c22d866d299609bc4458a6911a61ee406f40c3810203f40618fa88253113c04184710a260f8c30a8135030e16548f88445158a071207ec0fd0a4a030c00b8269006a105c30d845b0cda532ca13826f2842221444585c309421b2c469813102520cb43a6839704c237446ea824f1d4e398c43b8b810b6e125438384f6825304c400b94270252088c8054131802e19b422d826f0b8603f420b803528421284098812904420624b95413180ba11cc20b80172996222c46988850cda00d422d9421094203f413484770262088c73188770bae141420293e3098e1a4414a40fd81fa005ca139011002e116c3368417006a5084a13813d01fa129c0a7809b1fc9053e00b942701fa030c7b7413d81fa04c40618017006a105c22d866d284e508409e84a70446409209ec2210d2a56e41118fe881fb03f46fa813d002e04c40a2c269239504f607e813d0136105c00b866d006a116ca1084a72996222c469888308e6398c9a485d72c52417209ec0170186105c336845b2996220c44588d304920f7a07ec131002e03f409e8453044209a46ef91f320de0264735832303820b5c15e833721b904f607e80170262030c1118fc281fb005c09884172996220c11180fd02774d2486f4131802e04a620b845b0cda532c1378125911629a446980de81fb105ca65888b11a6116c336805d08e6131c8c0840481bf093c76a8e6281a707a41cd40c3802e105cb4340bf91ba0184007801b08e22d9c4668177063e0ae445640938126005c1c04093804a024c00b80bf2a6600bc36c845b291e3cf205fc0250126005c05f8415112a105411c80c30e9a585c4428cb91dc5030e607961711060bf479c40bf855e005c0498025017e105406180d301423c7c76e813b1de1034e0c4874d1c3208e420a8f1f2c2e221444189c5197245a4bac8edd0ad23bba061c47300ba501ca8a8259032102fe00b8f1f017e3bb422d80c2817f09ac0af8f38804b024c00b8025017e034c165841501be5c1c0508ee281bf05cc28c8477089e47c46cd845b01be437c77e90e318fa095433481e481bf113c6cd8ee304d6033c1c540d3802e034c79940078632001a069c0170126009405f80d3234a4f2479d8f1f08b2005c28680df08f63c3206fc0171e79034e05f80250126005c15780d31e46437c0818ee708b2143444087f901be3bf4079c255262d037e20a90df1e4657bc44188610fca00e422c8db92a320cfc25085c301be02443ed82a70afe16b423c86590529037e1108b9f21c615544fd40d3817e005c0698ee2800f143422c825511021fe440b800681a7034c79d8f1f08b214341b640d382ba3c7a05fc0250b2a034c05f817303520f6c8d98c850aee4f4490484d706c6565a069c0171e6502fe0128017017e034c953845115b6061c9ae8221147a003c01784a10e3e03f465d83ea81a702fc00b93a504563b8418c861b069236dc10e9188817f00940498017017e4f2479e40bf8126005c15793d51dc647a477c409f8fb63b840ac8ede812b21849364025802e3ccc01280d30126005c04a809f1e723cf439480bf1e7611642c085071e1a129c9e340bf82de46dc05f842f264e5d0436683252eda3cec2c084150b8e35746bc84e509e6490a04fcf391e7a105404f4095804a) (ReplayFast.packedGroup 6 0xfec12b4411889a5c82204c2270807171c338928687ff08a442943a791120e9c3624307ac5a0c1c1f143e98ce2011c1f443e784d60f9c0e243fb88a2484ca2691b706660f9c14243e984020fa213bc19504ed0fe600081ec87e7000415243e9844e55f21f3c50d08ce11ea1f0d4db25b10f6e043851907c50f4e342948081eb03d47a3437f864a00e41bf43cf8a7e42da1e5c53f2261029e3fc80a6878319acb7b43bf84a62d1a1ded34910c1037e06f8f468777061411b95f886e7196433583728773461c39496ea86d3564c79042f988da0da208fc44f023d052e1e782f88237052c08d427782ba09da00bc40b002d0dce1348372875f155c015417588c2243204dc09b02e90b5e16b88f8875711841df43a5a2d652aa1cbc44b072d0e6e9e581ec805f16d4343802e872f1a043a74393a1f2197487d437f83da0e4c17e406b83ca49fc0ea400baa0e1fb43f288d322d211a48ca806b26ee1d6c1bf800a872b4e9417e438da5ae07521c5c86f104608a412a8b0c8463199c118923e870700d420c87f087031a04905437f832a55fa1bbc5c713fe27141bb96e086fb4d44b41437787d21c7cb8b436f8cb63bc21b6c59109210da62c882d1085a1242067c0cf0ae90d8e0c4874d2dc5001e003871086b7001c4254351800e1c2a1a4c0070d7d0d0e0038426867b001c3774079800e01e219cc0072e9d0cde0038da08667001c86d4331800e3f4a194c0071d950c9e0038ecc864b001c7754323800e3e6a18fc0071fa90c560038ece8607001c7624301800e162a17ec0071eb90bd600390f285e7001c89542e7800e41fa162c00722210b0e003910c8583001c7e742b9800e44f2158c007227d0ab6003913a854f001c7e842a5800e3d6a14ac00720f90a2e003907a850b001c78a4281800e3e2213fc007210109d60038e1e84e7001c887426f800e412a136c0071ffd09ae003909484cf001c85e4263800e42ea12cc007217d095e0038f268493001c851423f800e44a210ec00720e108660038f4e842b001c8724211800e3f12106c007224d08260039104840f001c7574205800e44b20fec0071eb107ee0038f5e83db001c7a141e7800e43c20f2c007219d078600390f483ab001c79b41cb800e43ba0e2c00720b1067e0038faa8333001c7324193800e39a20c8c0071f6d063e0038fec8317001c807417b800e40c20b5c0071e01054e003903482a311a412a822b06325c9c052414f8b8e053a077c04f01dd03c612a80f0829f456c43488610af6210cb7085052dcd04f6238851307c504c63439082823f021c28c88fb241103c623487f3119602a432981950eb623d2067cab30ae5020634091f1086e5022012d2131e79005e2e387de800f11dc00b8125019e020420a801700ae10841e180f1107211dc00b8001000e009403185610aca047c5c583dd0d0605448ab411f800e005c03185610aca4e7480b40cf8102005c02b842107864dc420a80f100721994003802508ee0004095960b019e04c495197550e561cf404887e72026405c44289fa81e311dc012801701e2514c00040f188ee005c09280f081030204003900c81fb385c6f140f1800e3dba045c6832771001e3328006805f0f740784007800e03f401c811f002e04ac23b80010102117420a94912842221425087e7011604f401792392c2a1da4873402f8072524444287e70116055444191691116229cb698477002e0004900814f07a200bc0e8414f811208542c2875d04ae43749739054827b055409593710b36439c73081db25ce05a41e8841b20a9047e23b80170002117404e80250d060f742d98d6706065b540ca8155265647d40229491080e20e40a8928e81fb11dc00b80012bca169cb058025089e1054135819f0a32010c19c9054800f199407e845d004a005c23b800128a6047c0039239029e04f20a8c01708ee0004102812b004a514c30d835b0d0616cc6b3830304ce48cc2498192829f3eb47c084152ca104f623b801700020094a298fae800f005c08f802508ee0004a29812b0842582c951872b000d04c623b80170002009430d835b0261001e7d78fa7000e3e4a098c68318460f746b382192e79047e23b8017004a0004a298e550ade3ea207ec01726e2005c01284770002514c7d48025002e186c1ad8477000206b4203856e804b005c23b935b01fa489c01241158b3650e2012c0fd002e009408a8130804b03f4098814f002e04f40128415025619e488085b31ace0c0c08f819502de1b2208fc017007a125c0bf96012de2047a0a7c0172f2604f40128415025600f48708477087e43ac22e814f20be125c0bf811f0606081c88086e90b0e1cdc84d414f802e11dc012843f08ba059cafb8321058615fc84d92ad21f904f60128017242643e2098c0251f61045601e9532804b4cdc01240f9806e25da06ec17324663122012c02501ba03f42e3866f002e00f4a9985cf01f2125c0bf9601023e04546ab411f802e047c90b911b09ca006c0909268822b047c09840f9822a005c01e95331aae005c20a866f242603e4b2e905a822b171c20a8017007a54cc86f921308ee4d6c91b8767022a41740bf96010606088487b838d21fd04562e384150cde0452098c2070516074414686e91a7e0c8c61083331a55045619790f681bb19bc20a8017004a11dc9ad963901ba3ebc0f38fad0a0e))))) (q (q (q (ReplayFast.packedGroup 6 0x14fc10e40a1801a00a4965828480bf0034014808f00be0a12047c00d03aa017c00680df278a09aa02fc0310749002eaa0800b017e003406f8029013a023c16282e705fa3b1c5ce80a105e6101c02f408faa82002c05f800d01be00a404e8449267e0d9478d405f8b1e12cc0738513098e2374917843509f601841d98116801702fc234800d00520274129805f04662bcc04782850072002a047c05f08d2094c1198af304d2003406f80bf0a2602241bf823304063a7c0aa871f011e457ca35405f817e003406f802900be0bf41688f1a817f0524060800d005202fc78d8f0f0aa6226205fd3cb021e003406f80c108d2395c7a48f45007207442c98f412196107405f8368821f0304006839a8183003404e80c12a825ca47b140c18716550400680df00523c6c9e280c1032a027400680a10c3a101c01c800d01be11a42058427021e2372060c09d001a0bf4050840701be165c20580c1084d014e20e88dd00c211b45b384c70b2e26842b983b312ae5b3c08b8a92801b003400e827508d211740c981cb2b26014c1354275803a04ae01481c481bb4e149ee400dabca0074014800d26e20a5401c845d01ba09bcb05833304520d441f040dd801a108400e802904ea1174095928f25460372006c01d0052087422e804f04aa00e4234809d2e1a102c2ed9631001a2164437887310ea198c4e2938511a61fe41f695190cae524c36585c5092a1b9c94043a184aa15e4312438da6a25bda0bac9af0fee234c0ba438b813a5ca21b2d72920d5037e0a480de820705cc28c8e49079a5ab4366836510bd03e6283944e81bf075404e810301be040c07c8f532a823d9c1b1c41d02f9040e1b1803901f216c4091810327963d04af284a91ea23b247a5410386c6048c2d89541007202241c593cb1e9257942548f631d92040a1c5c41d02fa4f2c7984363aa8203e40148f1b1e2610740be93cb1e1d074604e81d12e1a102c9b58f4881f3013c9b287f510e258c200cc8dd003203e204ac41d2aca11ac5b381390d0e025219cc90f09de0b36224854a8523108cb6642398cba48a208cc25726e2099a07cd56511ba178409e40e3a1f6439c47090f68053052401440c19c26268204ac8df2d9d017e023936d0fee29a410086670599015e32d88e08053027402b80c104d24e94157802901420bf46e584070b625b342058e131eaa11aca878f63012a3d9c4d084c711ba55940d9857311be017a04ac4a7018e155c28384768053015c07c80e30182025402b86850b6205f4ac6802902aa058c08c84a109da54640ed886107a221b4ab18f4a823300a40b1815501821a142d8844b091656349ba80f9012a015c08c922d10c23d3419f82390a8100a606086850b62112c245958d26ea03e404a80370052128408c87e510c2024419f82210a81046602b916510da558c7a9890b1ea100a62d880c10d0a5634225937501f2025402b951910a62184110916510da558c7a98f51261204647928f57186e05cc331802881f34b9c04ac0570182101c0be8e5b01f20ce423482910cb2095493588430bda025219cc5090a0e095c60782a485230304203817d01f2129c02b8e5b006e0a4412b84692b250a4660782a5005607ec9a48ec910c20ccc39683ee82fb1a14adf40f980ae038e0fe85a701c605f4199816304520e32071c05704aa031c07c825706664b0470c82a48183015c9e582911e8a038c23480c081c7015c9e5829125ce3d12060c0c11e8e4d2407140c18816564c0608f40854358c4205840e85234f2c1fc82910b620a84021816307410a8614893cb07f211a4a0e87e523d2210c865850506c50a469e580572a823d2202bc05708b907469b38d9080af00741c58057251e101c21083fe80af015c1c593a50112007413482af04d60bd40e581d107ba0f4414881e1066600ac370832083a300740e5826b025609a415780c72292101c0d681e72e76066c2bf8583254a076c0f085c30541015e095801d04d20abc19c83d102e2074402b81932465015e095833907a205c40e8805707160074947840707fd015e13482af0842015c94783c324650ce61c5801d066609a415784970842015c9b8928f078648cc6b383390396079c72181e0892f125c00e8cb0892f0e2c00e83ff83964da410a438b803a02742d3960b0666058c24b84070142113c1c593d109420ffa1c5c01d2c16125c2108333042a09ac027838b2c61125e00e960b0b4e04ac13482af251e06b49518e3501ba079c13583392631037613482af01b901f602184a100f9124e65b964489235e1c199448f8a1a0c6411491ed028103e614280f904ad0d1e232834688fb460caee447b800a4a0a004c201001200144104009849e199c1008279104220c400488fc8007093ca98800312ed11e62328507260911de78d8f6b2eee3d9a1f4cfd71f72119c1f444638ff249c2230c4a11865117600e800088b710647a8442788323d520d3c1a706010b460c184b305a1107e20f842688b33bbc4638ee4849b0a940f6825708ce066c126441b808e079446381e680a705b4091841b00a659b4b0a4457a5da09aa198d15b0661110e8ad8fd8849b089c126887725061fcc8a544159b6a105221fc4232a2d10f622695a8885b1284ae24429894211fa213d2991f75107e2838467082f2ffc8ad43e7859651341f38332882b22fc37143fb8596) (ReplayFast.packedGroup 6 0x43c2089577012a3d4c0de8f18811737d42d8823b0d0a45fc96497a10dae2e443a9808b05665c0a029c75d16b900be087801d005e02a4029800b22b60f7c43040a5825646b48ad40538016369c0738269055e02a408785c7032e11b42cb81a90a0a1424770805301be22fc4368fbf1dd210742639565299e06ea029c1a90a0a043c00581970b2e02a42e380a506de039c13482af0d0e05dc0958345117e3b7c4368fbf1dd217343b0805282ef142477085c70a4a1ca4294852d0a4e3b9c6b68c1d1aee05dc36e41a9821e002c0cb8597014a0dbc23480dd10ee3ba43f988cb083a237417d925a832f02a400585c701ce043c7778507082a03747798ee90b5e1a1cac640e781520294005802f01ce3b941b78eef08d212da073c047005e02a4005841f08b1037e3718ef2815302940058ef101520e0c7de40a9821e002c05286c11f96107420c80a5021e002c01785b12d9a3f745d985831fc1029600580a5005e3eba052c10f014a1174005809d0152094c06f868104161af413086671881037e08785b1014a11742ab800b01be002c7d940a9821e16c4052845d0aae002c05490d701bf1d742c1820b0d7a31e426d89132c7e31d463b878918a902a6052845d00163b9408785b101be11a404e876f0e8a02a410586bd04c2095429f8c3d188a097443740df81ce0294005810f01be02a4077c50701b9039e06f800b1f66002c052845d021e0d04a50936d0fea21c4771800b0a7e3ea206fc0df0cd61d74052845d01ce002c0478ee681cf043c2d8866b0b061d74283846900161c9cac38907120a22748b4887f0a761f7429b927f0ace055476f84a10976048ca7784fc81bf02940058fa48153435c1a08fb4814f007408740a584aa11a408786850896002c05385972e3a2a5c24294a1080e02943f987f70fea271446987e101de3ba401a947f01ce0fb2053c0a704aa11a4087800b01523f240cb85db05223f7c33180de8153002c0538255021e0d047518fdf1dde00d40238469014a1fd43f087f711a61fcc4e284190cc651fc15583ec814f029c023825508d206a423180a8835306a40878685001606540cd8bbd1f3205f410b9277080e3e1c07cd3490a41029e0d4810f0d0a029c0ca819b003a043c00594a11dd23b8410b927705423b7a053c1a90a0e043c00580a705220e8477440a784aa06a4053850700160e847e640a788d203e405388ae83530d8c0874197801652842348eef1f92554429f410f821e05fe005819e821f05fc0878ddf05e9043e087817f032e0ccc17a81c5005e4c740b381e702de073413541978db20bd20bfc10f02fe0ccc07f809503ce07149a488610b8e49b20bfc09508d2065c0e2810f2c0205fc09182210bb2079c9a488bf2de607820cbc1e7022f141c08b4149802e5a0a095c5c72dc10466129927f262e000412b4117a6b250fa087c00103aa025420d40e7a4f20aaa06fc25526a64d92060c25506fa4d92050c32526e20842017c095005e002c0508323278a0a0460781bd04210286005802f012a030419293710422013c05040c1808e0286234825527424a5204ac095005e0794050859b00be00bc13540a1805e0284060833301fe0712060c59b00be11a401780c11bbe115c17a40c1814200bc0e240a1812a0abc017859b094e00ec05083330642101c0d680c107ae0f1c72d847116ce5b3a060c095055e00bc2cd84a7007602841998321080e06b40ad80bb018e14242ab80c103b2041c06a87fb0ffe459444f9265255e54dc29e8197066a0cec39383011166225c72d855707e2131c260956b1a2503062848195255e205c60240a182b602ec0c283d103ae076c0ca81071019017e0d4816f00be2db401483ad190902561c18095181e00bc2ab811908d24e841298469012a131c238859b0fe6232c333936d26ee01140ca84050caa15da04ac26908ba00bc0ea8e5b018100be2cd801d005e55cc208844d080e00a404a80a1018300d43f840a181424b74430886d08d24a847df8f24814355dc7864095aaee02547869573080e4b74430886d1f7e3cd204ac44d005255cc20395772dfa025405083d31bea432c847832120a50286abb905f25ba218443683cf0642452487083d507761a2a04ac469012a142420b4095889a00a4abb80950f92412204ac44d005255cc20396fd0cb21f2485085c707760cbc855402f805e028401a84190fe2002c02380c11f2a142404a40c1a78a303c7c182a11f6902560508035083211a404a8bff07d50256017800b014200d420c87f10942129c7c1800b0246214409b8fb4805f02549ba80a1008e002c0178fcb05423e3c9e280bd917a3e82017c09501421f242348269055e00d4005915b0832171c4348861242a15ec42182212dc21b8c28487291f9a3e647e08171005d028600e800b08d202849ba8ef1012a3ba42058fbf017a21ba04ac46d0b361074263958d1c2648bc2b981b30129028600e800b1dca199c0608c0f2cc20282060c00b1dca199c05fc3851dd102860058ee504a611a420e88a32ac9023e02382532aad017e1ee84a4805305bca258532801b1074ab2400b8292002c00680df0052165c225950d0016003406f80290b2e11b48bf800d1e6a013c0068fbf10ea3cc43fc936c8053002c00680df005204ac0a4871703f900a600680df0052023c02f826f050a02843fa8871181e)) (q (ReplayFast.packedGroup 6 0x2cb8e806b294200cc205926306ee21ba019c00b004a00bc224806b294211b4774865b08320ddc078401988e204f42638435003200cc04a8444808f0204017c047005e002c02f8eed004a0954047813b1f8d023e012800b005e196c12a805f1dda0b040098fd708d200342eb9353248d017e017800b0582004c7eb8b7f26e219641c28fc6808f024c009802f011e0b0c156859b00be02a40fe8047005e098c1998151004902a6017808f0586004c15682af004a06b49b884072ede0832047c01d002600bc87b844d0b2e5434047802f0d82439a049c02f02ea0eec868401381260e0c0548013005e002c06180c10582040c19140c18186004c0918025018202a4049802f00165794b998f9d1f8605b432d80a50b8e10642ec923f0e4a0d541c440c18152024c0238013005e002c0c88fb902f24fd47ca40a9802655dc01781cb234a004a049c0f300260094017809303fa48e4060820c812703cc054809301c903ce09f80a98126004c2338025005e002c05480f31f723bb41488fdb2472196c3ae80171f8d03ceaf280128187143460287f901e502a6009802f00165794160409384d2004c00580930152030c0bc801d05523b82054c09304d2002c0544093802600bc09f817703fa12cc0919243012505de134845c827f55dc0094119896608849ec40e38b520e74a1e94ad09da384a019c1871a1613b4a0540138026046401980e3030e0094233814e8233038c0198013254e08849098411004a368c79a40e38066004c2268025005e046407197710f92439a071c1190066004c2ab80250c3600bc1c9841101c50466009801d011f00bc79c40138066023c0ba80e5008e004c08c93f504910466012803307ce05d2072d213004a0fec0f6408f84d2009430d855700260394047409384d211742ab802504ae1434126408f804a09a48ca88d50ff20462009c0330aae009430d8093027e1a3c00981f708ba009430d855706e61d7404781d4827f04fc0194175805e072a009c02508ce186c01783f90586435c02384510b4e4f4490484b102ea004c52c93311d11004e74e8013288a4fa20bac0250cba0e32049c55700661dbc012861b012604fe01782cb039500ce019817e825f1c7c052412b8b8e4f4490484a10e3e0fbc8d6812a813b013c030c03b025d00ce0308033013904ee209925c813b002c012809d001605d47d4409d81823ed2030c03300c211740058ee5008e00940618467029e4fd40b98f9480c3009422e800b00c2175c0f58ee280c3094c012861b0186068c34581390cb210742358b670b46119c04e831b07fa51f402280612aae4db4543875b0fe6474443b8559048a09841138c988187155c012802f001611741f48eec80670094017800b0066007477680c301bb1f247e340c3803a0094019865b005e002c77680c308ce037412a865281bb1074017800b0eba5b347ed40c3804a186c017800b1196271422140bf915615aa019c0250c36002c01982910d0e068c061836f017d030e012884708ce0094005814f0f92030a019c0dd003a00cc3ae80250cba119c005813b2a1e005c774413b803a00cca878467004a002c02b80a5029e1c940c48fc08067002c77980332a1e04ea00bc5db002e193a09dc02500163f34027812fac62171c205938081bb002c7c0812f004a0714a87921301b904be017905a821f110430a86170c5e5ad2010c02107b503e695381872816153c31c821680ff4a9c0c385a30c6e18ec21e8e47091901ee72787390c6624244c2922c80ab0a3403d807f00aa04bc19c8bc08143002c023804f0141037e6fa833281531174192409b83be0e3a03cc985059901ae20e8018804b002c012806b00f23ec404d8ee307064dd47d2409b801600bc7d6846d26e210fc0548fa880f30094035802f00f243e4040c5130b2e113423694052dfa061c9ae836d09a613b413d80ce80f311b401785972eca0f4cb7e813900f243441c18f3880f3020c2898187158a2c6a035c02505ea06640c9800b033e027401781cb090208542c784ad0666144c9e4818703ca01e48f881e10cd60edc1119478804b00bc005809d004a067c17a81e70396169c9e48187242607940ea806b0fee234c04081c5013609ac28c91f10782078204dc451027e02ec1998cf50e9a08f418b8551070e2e52040c09b06f5009600580251f623ebc00580df01023e9206fc00b003a3b8c023802f1f5a168c225817d2a1e101c7d4926310ea1fe49be802f00163eb40ca819b1f2605cc9e884ed03a50206005801d07063b8a012c02f01be020486a90f907060092040c02f010203e400e8f3881f300bc1c190d08103484c07c90d31e6210440c390cd01025e0c86b40f9a426543c60d866707063ccc79a80ef8816039e2ed83aa81bf037c87e802f21f2543c875944d1aae55dc82f92a70596102c110909b2ac609540cd850d02b24dfc43740df813a022ea2993c90115037678687c920ad032e2ed8f52815319641c240a7888a15cc04ac51d0e260f8a017c02f021e029c04a9577082202a406580dd01be44d483b841901f1037e023802f021e55dc150905e81bb02a4017809501ba02948ad87290276218206ec65b005e043c22681852cf60262065c0a9005e043c2089577012a149404e808b0416098402383bf219a037415080ca815302a4017810f082203bc79a40a9805e) (q (ReplayFast.packedGroup 6 0xb366bd8d810c9a33ba132c26905ba0b7c13286b30eda04e4169801d01261ab4107866704023234641864d18810b2e06480c101850b169d280a6856b49bc0724175803a05d2159c85108f203ca155c5db05fd0aa64288210822f10ac22a91b723e6045c1998185013208dc3084117a5da045c13742a1881a4b9a148c049054109ee6d781e7042a141c3124275845a03220a7c3f3029e0a92136c47508da017a130c777196a1e0c66a423b845608a40d9808b0191080e18c820281c7062422480e30d1508c623794bf016a59140eb41f9ad2a3ed20cccdf31bda378c02b8da682f73b9c87087c91f81037eb8697290376583c0e640a99bbe020e0e280a9005e022c0cc826b02b202ec04181cb2a6207e40f293d503cd020e01780a904d60c640ac808b2ade4a9c9e481e70442079428682ed281d00be04584530c36020c06f869f0d5e185c0bd8df50666437c23783e507c61c5411886451b1208ec24890e3005e082c363875d190209742498cb71886501c2f38c910bd6321a12ecc5b19261e3c2d88c7884632e4406f417b88ea04d206fc0df02f6306c199417b81be022c23795eb0116037c237918f01be022c60d846f0702438c0bd8adf2f122c5c95391c30b56061c007820b27ce18e456086c70a9e124c27589ce82f755bc04540df8116114c06f817b26ea2b34023417b9bea022c06f817b087208c486e802f21be10e412e820b0d8e022c21c8acd087a16c487186310c5e160c8ae82b5001e124c059425d8d0a10f2118d3e70eda0ec405a4217a1665e0c86241f584025e9a0bdc0df08a6022c237808307c605ec1c78df5042e4374118848903ea0062118d0df0d461a044a690e3005e1d9410586c70b0616c442b8c430569085e2298083011611bc1f18685042d00be017808a82f7114c041808b08de0f8c6fa817b0b62122c340808b08a647cc023852283eb120c10b417b811611bc229823b0d0a45fc32086430b5e0d3a054d1f30117017c04580a882df020c04280c8829f01c402f40a982a6017c00e8411028a0d7405440098832002209fc05f0183030412a844d005205bc1dd813f094e053c04e872902ce119428396ec82df030409f815304aa11340b780990442100a060c255018205ec11887290a12186c09f81f509a908c622381778776054a060c0c104a64e340c540c182ee094c0a282550462106405291490e46053c1ea80c082ef55dc12a850904a60394428841102ed09561298145004a543c3e480a884a7007402f413faaee04fa126c3bd22b5092635a94fe840f385c1034245810a137211ec2250011087622893da8407250428497668017002c28541fd801615920fbc00b134d07d600594a883db002c70741eb8016382a0efc00b1c1907460059006839b002c78341bd801640ea0d0c00b034106ee005902c8367002c81041ad801640720d4c00b1df5068e0058dfc8337002c7fa419780163fca0c7c00b1fcd06360058ff88317002c77b417f801609b20bdc00b1fed05de0058fea82eb002c77f416b801640a20a9c00b201105460058efc829f002c805414580163be209fc00b1fc904f60058edc8277002c802412f8016063a092c00b20450466005902a822b002c80f411380163c12081c00b207d03ce005901881e3002c81740e580163bd2064c00b1edd030e00590148183002c80b40a980164032053c00b208102860058f08813b002c8094095801605ea049c00b1b51023e005816a8103002c0a94077824a017e005818a80ab08cc7544051845a3aa2000c00108ba002c2b04001801600042b08f44808f11bc0d8859f280a1ff49fe95f304be59142708114805f48f4028932f007a06fc08980768027002c81c80191fad000679c80010026002c80881cb00a209a4237953f2a2a097c0fa954d1b46439a000cf39002643e41348001004a0144134846f2a7e545412f81f52a9a00bc5b785db21cd00be237844b005e18dcb91402f84d254fc028846f2a2a097c0fa954d0226439c2ed8b551796181c2118bb6804b002c808401988de113424540138016088479c801302f64d5c1128f788027004c112822100324d5c7d6401984d21842009c2210d260512005c00b004a11a433085348017009402380190026002c01782730b461144234865b00aa41a40c681192799015602380130032002c139802500aa3d1c9df809d2211015602380130032002c13980250f9210448844047801600bc953802f004a002c02f84690442011c0c3814e808f011c02f802f2a1e006400980251b463d4a023c0250c3600bc023800b00be173ca8785a308a200f498f935708460a44ba4854300a9011e017800b2426006401784690026011c2d182a5249600943f9804f938a456a023c04f086e011c02fc0190026079a023c02f0016114401284870916101c32c8047006a4a9c11087ee809f002ca05802e808f00640098f3a803300bc00c80810015006600c804f001600bc4b78047038a00ec20580c8808f171c0124033814e0f8a00cc0330032002c017896f004a020490992a7043a396c1109688803300bc289858f001611440418018806700bc0058451004a00cc1fc8187025e28f2019c047001700cc02f80250016084472a976e80bf00cc005802f00260a9c0129371064a131c238858f014211a430d946910c20cc2019c01300163ebc0178449004a) (ReplayFast.packedGroup 6 0x128425a83f7107a0fac29c853d2576237c303871f0eea0972040c033008e00a4045814d0191014600880470052022c06481290896167c23696b1090d00ce023803302a500a60288047006604a400e81a9005203cc20880c908320202014c0510066011c094801d035200a40c68011081a021c064957702ee1cc40c7408780a200cc0238129003a06a4206808180a200cc02381b3002200a40c6822d02be0aec0d94029802200cc0238051036604a49e28029031e0324253803b010249bc3f491ab003a303c0d4929101e50206023802904e901460238051005203249e281290022007460780870102065a043c233010e21ac6d7924f0569021e2e3915b24da0392040c14b054206ea014c129089a00a2028c129008e014409d938d003a062a028c087008e04a402895770192574c0404087808e04a4028957701920204119801102be00e404887e92356048c2e382bb1b22143c203842d02e902060238129010210640a54081808e004409480512aee03240af80810942052c09192eb026e06ea040d57713220322028c1290b3e00440238051032e129c01d815b017602040649573080e4b741908ba510ce43840ca8801030a486c06a40818252011c0288011032e5c940a54051a71a04a40238051003a0392028c409002100ce094803326ea011c0358051015a0322035c01d025101469d281cc806704a49ba80470596011c09493752e5100460948011010e011c01980c908a20d9c045846d0262471a019c08700221684023806b025211240408367006600e4865812b00a205740c6408f8832214a040c06b010e00440238449006602540d9406b808e029c040806b0296020400e806b010e0044040844906ce0894023815105a203940b18ea880d7029c04380810892089402395d325d201ac0dd4081808e029c04080772ba6023a053c0870a26004402391f11c3205cc0c1809502fe0ccc01b812e812b0e5c008408780221684023809508da021c06480a722fe06b411280470022025423680870192029c2d0917f035a000410088d9068205aa053c047037a011c04393a50191021e04a808b018206f2019c6870e9d00460238025008e144c2ca801102de0324045940b08a2061c2a892a7025255cc17c83751c4500460948011010e00cc06f80a7045a066a053c595025247ac23680330022022428981a1034e033c0538189048d069e22485132a9d0686094846d28120a3c2ca91eb034200cc008804703b2069c4f382c4834f2acc1b082c4833716548f581a1008e066c50941a1889211b428984eb09be033c2a5419b94120b143ca877b1482280c15b8a1881bf021c116803300220224121891a814f135c21940338b2a04a42248011280a11b4289803307c6037c30c86a1014e1d44269847e81bf112423683e5014f134c99d4087808e0044094808701be06ca043c0470022029c09484490cf6021c0a5c01d0399021e112827d08320edc708842921c100460948e1908da16548bf8513158a011c049801d05a212f4043809b002207440cd90e3006e435a008c02300221bfc8d489e6813712f4049844908da144c1f1809b09d1021e2898595158a021c0b98b1a8253011c02f40d38312052a023c5d501a61ff42cf81a103620b1c0948046825b00d420692b681a706c423a80d30baa4ff489087fc81a706842ea869101a617540f240d38baa4c4c1a481b10b3615dc26484c7034e0554069812d05c606e427084e3039106e60aa81b10b36074a096c5d5058d034e0d8859b2cd61754164931308ea2484069812d061a1f3a0d3c2970362166c2bb84c9257e14740dc966b0baa4c4c16481a108ea155c16681a71242468406942cd8cd607820d3cc2b18e62fe464682cd191612fc62582dd0602069c4598c5111ce0daca7882d5121e322216ec77b0f06322462b86cf17050b363ba831d292e0c020d0c1a105930abc13482dd058f06c423a82cc81a7034c17741a185fe175418d84c7062e16843b793130362155c19883490416109472d8c671852317c62e8301116622c4473881b297a0b1c16481a086630c6c0d885a12cd611d42719504863706c42d0966b08ea0c6ca82432f83ca4bac0cf431b836216842bb876308ea59ac9fe811c862f06c42d0966b08ea1ff4a82831b2eea0ec418b8576863716840d8966b297e11d42a3431789c2384a17fc2ff09ae06c42d0966b08ea541217fc5d5278216840d885770ec655d43fe41fb80ee07ea17ed113225e4bac7eb40ad8182022c0e6409f813e1f6c7734037806e02b217dcf3f038e3cd2176c5ab13750b86237843c85bf11bcad442d38b0632f2166c0b519a6097a155c44d236909c62ed8d7c84cb4c7432381c325150136026822129662bac3f484412356177431e413d811604f2107c5af06bd077e9758144812704e4132846d0b2e122c157844b089a2c140ef80930191077e16f82d3160a09a410786a508961adc13285cb085e4eac2f381390c1a17cc26f88e88127024cae981de84cb0abc16f826905ba097c356826504d216c416e86b30eda04e416f82d32a7e083c15582e1059a09c4678864919d90b866398c710c9231e2155c1390b62099400c86ad16f254fc1558deb1b8a4bac75942ab84ca54fc35c82e10d5a2de426781390b62006416e86b30eda119416f82d304d2083c09c8667126208046d282ab1b75)))) (q (q (ReplayFast.packedGroup 6 0x90c5984047808e002c04d8f451ec65a6400280a72965012e0238005014e003404d804b1ece3d8c78d926f26921f92025c04b000a00e402380a70016015404887ed0af6171c8c989451e89015602580050072011c053800b00520594021979f034a589c6f0906f08b5012e0028039008e029c0ea800b1e2e3c3c0258de123123c4c464805d1b5e4864178861c8097002c3388f0e808f026c79e8005014e276c02381d4800b00a404f8ef3009601bc00294ad1dd9001600680291dde141c04d8ef1013e3bcc03780551dbe002c77282271b4a369c0ea846f0b6a0f540608ee10176056c06792af032a02d4837950504963ba4083845f2b9a4a0c3fd8005094e0352067c02901363bc40058ee51d7a2052060c1a50699027e01480551dbe026c778800b1dca089c0068eef03aa027c7768723253622fc46295cd230a3ba4569805d02b60bc4770409f83aa57ec203802900aa3b7c04d8ef100163b04772406f8052015476f81d501823bcc067968b00523b9c76f800b1dca0034777809b1de23b8404f850d01760c640a1806f0bfd033e0148ee701363bc4779872500163b9433a8227001a3bbc776850702ce160c57193d68183033c01480c11dc2002c04d80551dbe3bc4772822703aa11bc02584490b520f6c6c6870d11ae589c6f084071dd216f440740cf805203047708ee701363bc40068eef1dda141c394802901363bc40058ee5044e003477781a520de3ba422f8ea4818300a4773800b00aa3b7c772800d007e3bba056c81523060e7a02ac029015a015477640ad805207540bc8ee10892026c778800b1dca00347779193117e5a8c06740558052026c778800b1dca00347779193269222fa025c1d5015a030425080550466520c205804a80ab02b401c804b0942015420583ea80ab026c02a84b31e360734056886b1b5e029c05680552d16051a025c0c1015a026c06f804b1ea9037e0ea80e5015a030411280de81cb01542d5846b089202b4060800d013657eca8b81cd0226196411980391bf629dc3f2871f2bde48240c540df815a12842039482809712842e3804a815b015401480c9064a112405680cfaec23ba2056c02900aa12cc46b809b1de23784060405581363cf406080cf00aa00a405688d7019e12840608001001a3bbc76f850708ca0ee477381d50052032423780930002128400585b101be3b840d281710461037e00680291dde141c6d380c90f8e02ec95e96ed0ff603540ca8723020e541477940ad819e12840608001001a00a40568eef0a0e11941dc8ee70302000400680291dde141c25096ed0e46202c77940ad819e1284000800d015a3cea067c00103aa0034005802901be033c77781130196187206fc15500020754005802901be039c76f815b01ca3b82073c00101be05540ea800b0c3a03960d285b10461037e01480c902ca0392067c4650002141c94280c0819711bc37582f1034a4aa2060c00b1e6102b62838465007249c49a496ed1b5e2184048862107dd029e2f1800b8136002c014800d028a029c0ea80ad280e000412593a51dde119432d850719d249aa056c00d005202b477783f51ea502b6053800103aa02b491096e9080e5b341fa8f56815b00a477140a7814e02b412580c1013600a434484490b4654349d281491dd102b606080a70cb2051400680291b92501c0568ac12bf6011420393a51dde3bcc77484650eba176c6649262815b095c10c800d054a117c2868029064a03040fd9641110222fc40b8627066606241e880ad032a169c0eb40ad8a1a00a41928aab015903060a2953d03a9029e04d8029014e0e5419240ad989e0a12053d78902890286088832a813707540a2844b01360034237975705be1a5cbb08f310cb2101c05090df1ea6032c1d540a188de2b34042844b001a04cc2d897612eae3cc416f86590d2e101c03380a10136029c000968b2bca1f6c05690e3125200cc79740ad813611bc56680850896003409985b12ec25d5c79882df0cb21a5c20380670142029c000968b2bca1f6c01c80ad045e02443f688d31b7902b67a58f230a1a071a053cf31014e160c3db80811e95029e01c8ec921c5028604d80291dce039c774409b8136003479d409b83aa02842d5844b05da10dc8bf8f310a0a026c1098f3e8143075404d844b001a051479f8f39010a11bc2c181330eba05142d897611e6a019c138409b959a051204ac44b0b521d0c0264087810a11bc1f140818eba09c203cc09b0e86168c03c406b88ca141c23d8ec880a30afc0db83a90169011e20395fa80231d342378381010a112c00685ab2bf6062409980111b5900ce01c809112ee1fb43f2824b2306459413b80b4805300a40198f3080770994bc0403380663cf40ea8e01028900ce0148f31028a00a40ea803b077600ca01dc03b03aa55dc0a2846f000204c40a281fd1e7e08ac0b3865d040647cc78f403b828a36cc0ea403386a6432a014c029234a07540a28f0d2bf6101c01d8033272e3cf2019c02903aa0514afd84072a1e3cd4a2c865901ce00ba014c02903aa104422691b71e7a3c340ab8f3480530754208800d011204f456691f31e723cec65482fa802313ac3bc400d808e00a404580c900d60204008805101ca4f1430e941d0fd646143f491ab0316142401c80330252167c09181df02ea10741a084c7001a560c050850113f2) (q (ReplayFast.packedGroup 6 0x1741eb82db05b200cc13482af001a11bc16b8071000616c40368ae7013602ac189829a802700cc2d88005006611bc05882db05b209a4157800d05ae027c009806d2971004e0028033091a101c226861b013a0b6c16c8269055e003423782d700e205ec03680130e52015204fd58d0065027601985b1091a107400283d70066113400680710006027414e831325a6026a04ec00500661134bc4846f1f5a186c16d82d704d20abc16c800d00e2000c11081ef00da3ebc0aa96390c5601ba04dc76b0f0201ba02ac00500e2000c01a861b0b8e0154b214057800a00a403880032bde015c7cc4095800a00cc343802900e2000c7d18fdb117a3f32049c00500661a1c038800321fe3f5c045c723014902167d78fb300ae3ea203ec0050da6092424c8619010d0106a2c8004806701f417a800500fa067c042800d0082196413482af005201c4001819303ce09ac0e5808b066603fc1e881852a66071400781172292056c68382d70166101c08e8032811705840454085800a0034a26808515bd022e1158202808300a4135800500fa067c0208adf2a660bd404581cb000a0ccc00681e7046a045c0f1889b287e0712045c07d033e00140208adf0396580411080412a660ccc17a80050e5205848db842b0632078c426889b06b213fc1da857f2cd10106002800d04d20abc014800f00820214a2683d1030a08dc14c829d013210ac058819504d6064c0e281cb0c1215fc412408585ea021444783330082071404585bb03cd022e014826a810b0014a03824b20de06541998041005208d4042826b0632143410d8827102605040ac81c4810b099c14a8159061d01f6054819e805301f40028085012600a4032970706b601c4a7d800d066608a40454093800a021467d407d80fa0012045c003006202443f2886d04f614fc106407d80fa00a40388003001a47cca7d82a7063e5e0c1084085801a001401480850606046a042c005005201f40388003023600141039783062901f6002807d0b4a06940b9924c80fb00140148071000601f4341800d034a53ec1ee85b303ae03040b68333010a0ae4179829105cd01f60028269055e06941ee85b329ba5b540ec807d02390216002806500521964038800329f6021414582c1041a2a0c10f4085800a00a40388003010a141c17b82a6810b0014a7d802900e2000c154800500e20bdc001407d800a01c412d83c92ed501e6002807100064e0c06e4013800a11bc16b85e5281201e49108a8f002501e6002807100064e0c7ed4033850e00ca032d1f3000900a600291f30051014e10780048073001423780b1016a003c141915c80672cdc0328b2e80530014019809308de00e401482d700e2000c02982ef2706377202ac00500e2000c9c1805480df1f247e64055845605ea029c005034a16c45734033800a5a2c00280290066014c037809308de00e416b8ed300aa4514343800d00d901563b7805480df001403880030afe165c2d185af2286451433197830eba11948988b79021a41bc2eb84bb032a02fca724053801a001402a85af0d0e024c2378039006600a416b806d00a63b62036c2ef07b20d2a029c0050a0e0154b66841d00a601c4001803100663b2442890e11d6e046a02fc53f226901560028093006600a423782d700e2000c00681a529f616c45738b8d1db63adcbc18ed880a70014049846f007200cc01482d723e606942d88df1164500e60028059036a02c2019ce01000900a6002846f04b606dc05a40258b8e4402011c005089a51546cc8098803b00140048449048a185423a81350a261644562809300f1002e002822900650026042800580be001401295e50011001600e80048013017c004801d000a0092004c05f0012002c0458685019200e42d5961922fe101c2358023005221bc12980478a7e000a005c52500be0954061400982a6002402380530016017c2e387cd003a000a029c00b001a065c08181ed03d6017c0a5804d8cce2b243e6841904fa29c43f287e90b921714a41839104a204143f084a300da1a6c0858108808f0024064813f0185002e110800b254e0322005c225044206cc95382748013003402f808b0192002c1298003001204540298221009a011a029c1a300be16ac04580c90892014c079846b0832572ca41811f094206346d686f72195014e2068049273e3284a4180cd039e0b3a026c5ab08920bb43a68dad06ae01f45ca40098116032411282530012000a005c05f003a063c045800a808f08ec86540298d0a5d2400681190006168c04580c90892106404a804d054603c2011c7e7138a0cfca8c85c309424b249f0922c800b011c001824d00aa000c00280c90052011c02f844b041601bc2358341004611e486b40238aae008c099805302a501be28382b280ab01bc2038003008e017c02a841d08ca141c9a4887910c221c496e973303ed01be014817d00bd015602f804700520014064800300623b24283885108f2432c1b1812480a70804029404b845e4b32023c00d013900a60018005005206ccb9480c880530014005c0c9044a000c96780c8800b04fc04580c2800705140ea800b0096032c00280470016026c01480551e923cb400190e080ab00a400280470c3a029c01c80910fda15ec02a87290b8e18a202ac00b2326432a014c047000a18740258181000a029c014800b0136) (ReplayFast.packedGroup 6 0x4c17e407b80261172004c00900f504a600996f8824b004c249412180120c1a06dc01301b5047e0098348823b2b34002411b80260e6208cc1ef0009045e00481f2822b004c12f41138026330a088c2f10009043634b800482175e2400241098026432a083c01321ad0416b45800482074bc400240ff9c2a001207ec01328760012079c00500261842078ce170009039eafd800481cb56dc00240dfa8a2001206ed4070009035e4678004816702cc00240af815e001205bc0b70009035600990a680b7016c002405980b20012069c0132141033e0098fbc819b004c83540c980264452062c0132215030e00991128183004c34840bf80260b0a05ec0131c6d02ee0098e908173004c7dc40b58026419a058c00907c502ae0099068814f004c13940a5802642a2050c0132149027e0098240813b004c883409b8026442204ac01320c5024e00982088117004c74340858026082a03cc01321a501ce00981e480e3004c829402d801200b2037c0b5000901ae058800480cf2b04002405f834a001202ec1ab0009015e0d7800480ab004c7dd405380263ed2027c0130321011e2398004807711bc002403980ba0012019c0130d1500a60338004804b001402d81e91581008e0048132802700140098269055e008c23780552eae16c416b8033274a02e473c9733171a10ec57390f9032a00a482f84a70072209495280d70b06101cb6680248073001400993a5004611bcbab806e805300140098033004611bcbab93a505ae015405c8269055e39e421d90f907a25ccc006802900e2000c863908908324522019c013274a0014011846f2eae00340388003002600c4019803b01221f9443680392286543c02f4039807200ee002802308de0b5c2d8975700aa09a4157801300520554021803b21c20574726904f02422e3201dc005002600a40218155004611bc16b85b12eae015413482af2e66389c0f74039800a00cc009802308de5d5c0388003006200a404887e510da57bc861950f079d00ce0028013004611bcbab8071000600c4019815f01221f94006934921f900ce002802300661a1c2379757001a004c01480710006431c86484191c861ea48709733209d00ce002802308de5d5c2d8800d005201c400194092b1a00cc86390b7079e430c4378507270900ce002802308de5024bab8013005200cc021837902be5ccc8424033800a008c038800308de5d5c2d8958d2812004c006803101221f9443683cb00664d2489a4033800a01c402340238076001413482af0046386c02e8d071c2e0f5c01c8029001a11cc16b843b006641bc0ca940703ce072c0278313050e4b540f3846503c21d742c185c0809f001440c807303c219643ae8583119d00ee0028029001a008c23982d700ba341c70b8269055e00e421d803320de0654a03824b00260bd413581cb02be00140388003002600c411692190fda1f948c1916526dd00e6002802320de0654a03824b001a004c014833300760d4401c8229061e09aa01dc0050666008ca03824b04d20abc70d83d7001a313c00280710006004c0188029045225dc133806b04c500e60098029052a09bc1a8848e80670d0c156850d04c5008e002800d005201c4001826b03ce167410a4019a1c203140b381592185004e0028033005201c400180190046004c22586852f0200e47cf95cb0b463f2445e8fd6807300140198b930027008c00c8013001a3f72011c019002600cc011800d21f9008e911800480330014019846f009e00ec002804f0066004c237805300ae0064011803902aa06540378005006655dc00980710006417c05d9333102221c429f90ea80df00a484d4057800a013c019846f00ae008c0e1803880db0b840024057800a00cc170804e80a7013c019844d00a6572c002906f08de070c0114053809e00cc226950c809f001400980330052013c23280531f423f2c2868b79280e10742eb824b0b62123432c926a80a700147008032809f00140098033005201c4001804f0892112c05e8fd8809f00cc0298005009e00a403880030b3a3e8a027c00500e25e0c0014013800a00cc02a861b04d2003423780130cb21a1c3b5806d05120a0c027844d1b660eec01180390eb2070c243840700ae111c392823504c1015e30d90e3139601e2027c005006601540098687001a00a40388003009e3e8c4238fde809f0014036824b00e2000c02b8239009e232a02bc005001209a415780571c3600cc02a801300da0a0c006846f005201c400180a501261c9422485ab21be02840694057800a01b4019824b00aa004c343800d00e2000c037915b10d2218446980572d063f22036c005006601540098687001a01c40018ac1280e003c045806d051a4574042408b800a00cc23780b5280e1a1c02a8269055e003416b807107ae07045c68023033101b6002803308de02d402a80130cb20a4c110806d089a008c0e18487080e01e60028071235e000a036c00500da00cca03805500261a1c30d80710006026c03c8aaf02f601bc002807100061c940524079800a01c4001803300aa004ca038095011601e204dc5b1006501b6002803308de02d4a03800d00aa004c3438269055e0b5c03881bf0046066408e4055800a11bc0ce4013800a00cc16f8005006609a4157846f05ae01c4001844d00262e343e480fc802700cc2268013000a))) (q (ReplayFast.packedGroup 6 0xec006811d00465c8420c85b125ce00d40228991283a01ac25087e921fe437c3f0801b009241d2022c07b00ca01b400b85b100e20114037853100c62d42038c44b0266196403d80112baa019a035c07b0832112c032806d2e42005c01d9321283a1fa40e787e1154e01140358111032a200c8494035802e05a411780ed006a01a2032c44b2e42047403d8419002200348db8065005e01c403a834720861e5c84e4075a1320c8482e4071a1ee085c01f807520e501b6005807a8097186c03d93a500830064005403d84f22a9c01ac24b008a019a005c00b00963ea2012c0252b59006600c844d010a01ec036810d0cb2101c8d74019806a04bc01a844d236e0194006803d0022438400c90852186450c07d850d015a57fa00cc035089a46dc0328019001a00f400890e1010a0104844904f06321c3c846977100ea41da020c03500ca00f400890e1082210641908075216d00f6226803d012e027c01ac035007a217201ac03521f2038c0204035806a14940068011089a018c10085cf030a019408680e5080e065403e905f174a129c0388c6a810b03cc08d822122ba00f40088227023608848ae803d0022113404c8223030a4382001c00301bd018e03180848007108c001407b80f6000a01ec03d000500262278008809b01340084081800e071203fc1f500210006095800080f310c40874077874e2fca03ac66701dd01c62e3909a80df48d4008406994e20042028c05102410186127807280bf08f4008405b80fe02a202bc0570c050156003833c80a70454057404fa5d60042025c35d0021012654f8010806b0aac0034033801a053a016c26d1589009e00382948043001c140401d800e09fa00bc20100230014039800b883a03f2002c073000a55dc0054005800a004405c800d00aa141c4288052802301cc002800b234a0044083805300d25e0c00e8054802300140058073234a014c01d838100d1002e0088070800b00440398005012a0034055845f001602d42838017020e047420b80cc802f0044002800b016a003405585830ede025420680730076013c3ae809500e600a42ed8ba31aca120c040400b8022001404a800d015601cc01d802d002200140668073089200440028095081a00d401d85a309161964b684005801a005c005809b018600340398005117a0352005c01700e6002c08e810700425e0c04e4021801601cc2d8803b023a041c006844b00460b4a00dc123030217f401380e918860dc43bc400b802e00d403985b10246008400580d3013a4cd4062400b80e616c40918021006a00ec157840d08be002c05d80c90142143400d8057006601240ae8109023250f402d8107270a019c465824b0471012603a80c8806703240aa80748037048c03985b100760abc035806f03a6076400d800f00b20e8c08b8155060a08b418580ea8043017cbae400b80e600ec01080a502be002c09180730b6200340c085fd287a58fc60f81068043141c09180730b62022401d82af00420554089815f149650f405e83c5020e04642c1805b0cba1d7406b4021806a21946c8401780e6042c09480a32d59002e084815d00150046008800d00f100460248017013a01cc2d18465009200440298073002e027401d9409009600cc03984490076008401785bb01a50046039801700920274224803b2812012c083808b018e0abc0448061021e0f6c09e801101a5018603980170092027401d94090066012e0398449006a00ec2d4838101be1194062840722b6485443087c70442034c10e822d00a5012602580732f06041c08e806900e65e0c083811d0092005c0309783020e01cc08e840d0076042c082804301c6042403b800b014901de021932280d31f2406740118022002c084404fa972478c0374009aac20022025c049002e01cc0258061009e042a030c0610191013e03980e3025d012e039811d1bea04ec07385ab15b6061c07c800f09da019c09281da802f129c01a8063001a005c04d840d00924a4443587e301ea01a200bc073009e1134032801701a604dc0ad832122921d7c08483d5020d005e027806500e6141c00684a7006a00ec206804908be4a44096886100961d7c6fb81070aba156c08e9083174a029432c8016809f0a44b9280528097056c06995cd01a900b61c09783020d001e00380f28027032c0cf40078196067c03b80030026001c0498e5b0479001e03b8003008e00e4003818101660ccc125804b000e06041998077000600d40068127017e3b24053400780e6049c003802d0b6601dc08f8085009e08bc19981cb0e8a2fd2027c077000600d40068127011a1f940e5934903cd00b603b8003001a049c060802b056211e487f400780ee00340168007026900b625080cb0026055407080d9005a084472d8990805b00e402781f10059013e01c80470801001e250804f0b66048c0e9943d024e032c02f8007001a0ccc03b800300265d8c1088323054e0374232824b01a1013e03b8003001a049c065804f017e029c20c83bd2a31049e09380130429049e25980f3024e060c6ce8135818200ac0f040cb815203ca009c077000603cc6ef8134800b001400980ca80a3014400240f5802603d2008c011000904f600981f88277004c8684087810e0012071c01301c504de34c8004826b004c197413385be0012098c245000904be00991c68257) (q (ReplayFast.packedGroup 5 0x302001c00301e21bb4354869d05d60b6c378807b000a56b42e881f48007003c00480730006002c199822f001a01ec00380c108c23672004c081001a1d342a784a100f6002428c80030016010cbb1400d801215142a196dd0006002c03d800706661964039822f00c201a2004c07b000e04e403c844f010e01cc001800b001208bc4dd83328013001c09c8079089e021c001800b0022128400491f102aa023a004c0070006002c09c8079089e021c058804700221284006855102aa01cc7cb87e923561fb4469803108aa002432c9291047e03dc102400d800e04e403c844f010e000c005800d002200243a68639122615241998b6916d62dc4598855b02c6009a008c011000d00362278007027201e4043800d00234f8c060400d889e001c09c80790162011c00484ab099e016417282e90202014a004c0070272113c09885130b1e00b403c40038152306c227803b00a2001c34091a5005e04e42d1950f0006001401480630402016c953818715b618e400d801500ee036c004400b80f6002c0cf40078216001c196802f033e003400b8073002243fc112801c802f001c3a6844f002e003400f94ad073a16b427785170f82015c3b6401787aa001e08580170b860064003807301060ccc0068033054e08bc3e640178032005c31f82210216001c041833300e6003401982a7004e00c40b180370122099c3f6847d01fd00662d3810b002e113c003807301060ccc00c8021241200fc191401980e60ccc11780170032170c3e6807a803b07ec00e8329064e013200cc3af089e18f449686170c2a12ac258805500321aec27a831480330a7c19b804d00f5005e0858743000e01cc0418333002207ec18f801d2ea2058c7cb87ed14d2005c0278667040a09e401c80470496003408180b721fe077412c4011801a00aa007c07b000216ac08584490076004400c811d004646940c38adb254e306c0178025001e18e4028801b0402019c092807680470004073840700be002a00cc0110002039c203810b0cb20064005808515921fb43f48a690fc2005c01e401b857a0c240ff400180f6018c000807b002e10640258b4d083a006c00c806d283a1fa43f0804921d5006e000807b008201ec20c8017169a10742d88b510002012c00d9131010a236200dc4190a620214a41400180f616c4006844b2e42019400d803502aa0094000807b002e16c45a8803b0896003408e802316ba5c840148133021a156c2af8b4f1686137c02e807f099e18b424d8086804b00941889196806b01ec008841900ca01b422581330cb2005ca0e87ed0fd229a43f082250079006e03d801100ca01b422581330cb2) (ReplayFast.packedGroup 0 0x18001002601ec0a680728007000c00780f28007001c00185a30b4a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38538 : (runProg 6 (evenMask 217) (s38538,get4 s38538 0) p38538).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1043 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5898 := (m.poolC false [17] [24, 58] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [24, 58] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [24, 58] 0 1 (by decide))
  have Z5923 := (m.poolC false [39] [24, 58] 1 0 (by decide))
  have Z5942 := (m.poolC false [53] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6211 := (m.poolC false [9, 45] [58] 0 0 (by decide))
  have Z6213 := (m.poolC false [9, 46] [24] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6229 := (m.poolC false [9, 63] [24] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [58] 0 1 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [58] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 46] [24] 0 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [58] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 53] [58] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6475 := (m.poolC false [23, 46] [58] 0 0 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6669 := (m.poolC false [45, 63] [24] 0 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  intro h8 h18 h21 h34 h38 h52 h55 h72 h80 h82 h85 h108 h119
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u27 := Z1360
  have u91 := Z1361
  have u98 := (R u34 Z1712 34)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u53 := (R u55 (R u37 (R u21 Z2716 21) 37) 55)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have good : Claims4 f s38538 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3417,Z7062,(R u1 Z3 1)⟩,⟨(R u52 Z1008 52),Z4324,(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨Z1814,Z5096,Z1814,Z1814⟩,⟨(R u52 Z2660 52),Z6134,(R u52 Z2660 52),(R u52 Z2660 52)⟩⟩,⟨⟨(R Z193 u72 72),Z3670,Z7271,(R Z193 u72 72)⟩,⟨Z1229,Z4540,Z1229,Z1229⟩,⟨(R (R Z2037 u8 8) u38 38),Z5407,(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,⟨Z2899,Z6457,Z2899,Z2899⟩⟩,⟨⟨(R u91 Z557 91),Z3883,(R (R Z7565 u18 18) u82 82),(R u91 Z557 91)⟩,⟨(R u27 Z1402 27),Z4686,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u108 Z2274 108),Z5588,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3105,Z6740,Z3105,Z3105⟩⟩,⟨⟨(R u80 Z709 80),Z4114,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨Z1547,(R (R Z4824 u8 8) u72 72),Z1547,Z1547⟩,⟨Z2437,Z5849,Z2437,Z2437⟩,⟨Z3273,(R (R Z6903 u18 18) u82 82),Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3517,Z7115,(R u65 Z28 65)⟩,⟨Z1095,Z4394,Z1095,Z1095⟩,⟨(R u108 Z1853 108),Z5179,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2771,Z6209,Z2771,Z2771⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3746,Z7334,(R (R Z321 u5 5) u8 8)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4572,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2117,Z5431,Z2117,Z2117⟩,⟨(R u121 Z2932 121),Z6500,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u80 Z603 80),(R (R Z3998 u8 8) u72 72),Z7702,(R u80 Z603 80)⟩,⟨Z1483,Z4724,Z1483,Z1483⟩,⟨(R u101 Z2322 101),Z5662,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3161,Z6767,Z3161,Z3161⟩⟩,⟨⟨(R Z749 u16 16),Z4162,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u91 Z1580 91),(R (R Z4845 u8 8) u72 72),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u80 Z2471 80),Z5923,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3295,Z6929,Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3574,Z7171,(R u65 Z66 65)⟩,⟨(R (R Z1143 u82 82) u85 85),Z4450,(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨(R u101 Z1901 101),Z5336,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2802,Z6260,Z2802,Z2802⟩⟩,⟨⟨(R u65 Z441 65),Z3811,Z7383,(R u65 Z441 65)⟩,⟨Z1356,Z4610,Z1356,Z1356⟩,⟨(R Z2195 u44 44),Z5479,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u57 Z2949 57),Z6609,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R Z642 u5 5),(R (R Z4034 u8 8) u72 72),Z7816,(R Z642 u5 5)⟩,⟨Z1510,(R (R Z4766 u8 8) u72 72),Z1510,Z1510⟩,⟨Z2359,Z5741,Z2359,Z2359⟩,⟨Z3197,Z6820,Z3197,Z3197⟩⟩,⟨⟨(R u80 Z806 80),Z4218,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R Z1631 u16 16),(R (R Z4874 u8 8) u72 72),(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨Z2537,Z6006,Z2537,Z2537⟩,⟨Z3314,Z6983,Z3314,Z3314⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3632,(R (R Z7214 u18 18) u82 82),(R u65 Z130 65)⟩,⟨(R (R Z1197 u85 85) u119 119),Z4504,(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨(R u55 (R u37 Z1970 37) 55),Z5376,(R u55 (R u37 Z1970 37) 55),(R u55 (R u37 Z1970 37) 55)⟩,⟨(R u55 Z2863 55),(R (R Z6368 u18 18) u82 82),(R u55 Z2863 55),(R u55 Z2863 55)⟩⟩,⟨⟨Z503,Z3854,(R (R Z7519 u18 18) u82 82),Z503⟩,⟨(R u91 Z1385 91),Z4648,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2258 108),Z5547,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u121 Z2982 121),Z6715,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z681,Z4076,Z681,Z681⟩,⟨Z1529,(R (R Z4800 u8 8) u72 72),Z1529,Z1529⟩,⟨Z2395,Z5779,Z2395,Z2395⟩,⟨Z3240,Z6869,Z3240,Z3240⟩⟩,⟨⟨(R u27 Z941 27),Z4268,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z4959,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R (R Z2642 u116 116) u119 119),Z6066,(R (R Z2642 u116 116) u119 119),(R (R Z2642 u116 116) u119 119)⟩,⟨Z3353,Z7035,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3437,(R (R Z7083 u18 18) u82 82),(R u1 Z10 1)⟩,⟨(R (R Z1037 u82 82) u116 116),Z4342,(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,⟨(R u34 Z1819 34),Z5111,(R u34 Z1819 34),(R u34 Z1819 34)⟩,⟨(R u52 Z2664 52),Z6146,(R u52 Z2664 52),(R u52 Z2664 52)⟩⟩,⟨⟨Z247,Z3692,Z7284,Z247⟩,⟨Z1236,Z4548,Z1236,Z1236⟩,⟨(R Z2060 u72 72),Z5412,(R Z2060 u72 72),(R Z2060 u72 72)⟩,⟨(R (R Z2906 u116 116) u119 119),Z6461,(R (R Z2906 u116 116) u119 119),(R (R Z2906 u116 116) u119 119)⟩⟩,⟨⟨Z567,Z3891,Z7655,Z567⟩,⟨(R u91 Z1423 91),Z4696,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u37 Z2285 37),Z5593,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 Z3118 57),Z6747,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u80 Z713 80),Z4124,(R u80 Z713 80),(R u80 Z713 80)⟩,⟨Z1551,(R (R Z4828 u8 8) u72 72),Z1551,Z1551⟩,⟨(R (R Z2458 u16 16) u44 44),Z5857,(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩,⟨Z3277,Z6909,Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3524,Z7139,(R u65 Z32 65)⟩,⟨(R u21 Z1103 21),Z4408,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38) u53 53),Z5198,(R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38) u53 53),(R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38) u53 53)⟩,⟨(R (R Z2778 u38 38) u53 53),Z6229,(R (R Z2778 u38 38) u53 53),(R (R Z2778 u38 38) u53 53)⟩⟩,⟨⟨(R Z326 u5 5),Z3752,Z7340,(R Z326 u5 5)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4584,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2140 u44 44),Z5439,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u121 Z2936 121),Z6522,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u80 Z608 80),(R (R Z4006 u8 8) u72 72),Z7771,(R u80 Z608 80)⟩,⟨(R Z1498 u85 85),Z4732,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2335,Z5689,Z2335,Z2335⟩,⟨Z3178,Z6773,Z3178,Z3178⟩⟩,⟨⟨(R u80 Z754 80),Z4176,(R u80 Z754 80),(R u80 Z754 80)⟩,⟨(R u91 Z1590 91),(R (R Z4852 u8 8) u72 72),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2475,Z5958,Z2475,Z2475⟩,⟨Z3300,(R (R Z6950 u18 18) u82 82),Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3589,Z7179,(R u1 Z92 1)⟩,⟨(R Z1147 u82 82),Z4464,(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨(R u101 Z1933 101),Z5341,(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨(R u55 Z2811 55),Z6273,(R u55 Z2811 55),(R u55 Z2811 55)⟩⟩,⟨⟨Z466,Z3817,Z7396,Z466⟩,⟨(R u27 Z1365 27),Z4618,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2203 108),Z5494,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u57 Z2953 57),Z6620,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z648,(R (R Z4042 u8 8) u72 72),Z648,Z648⟩,⟨Z1514,(R (R Z4787 u8 8) u72 72),Z1514,Z1514⟩,⟨Z2374,Z5749,Z2374,Z2374⟩,⟨Z3201,Z6826,Z3201,Z3201⟩⟩,⟨⟨(R u80 Z815 80),Z4232,(R u80 Z815 80),(R u80 Z815 80)⟩,⟨Z1641,(R (R Z4888 u8 8) u72 72),Z1641,Z1641⟩,⟨(R u52 (R u34 Z2555 34) 52),Z6018,(R u52 (R u34 Z2555 34) 52),(R u52 (R u34 Z2555 34) 52)⟩,⟨Z3319,Z7004,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3639,Z7233,(R Z164 u8 8)⟩,⟨Z1201,Z4514,Z1201,Z1201⟩,⟨(R u55 (R u37 Z1974 37) 55),Z5383,(R u55 (R u37 Z1974 37) 55),(R u55 (R u37 Z1974 37) 55)⟩,⟨(R u55 Z2867 55),(R (R Z6372 u18 18) u82 82),(R u55 Z2867 55),(R u55 Z2867 55)⟩⟩,⟨⟨Z508,Z3861,(R (R Z7534 u18 18) u82 82),Z508⟩,⟨(R u91 Z1390 91),Z4656,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2262 108),Z5553,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z6722,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z691,Z4084,Z691,Z691⟩,⟨Z1535,(R (R Z4805 u8 8) u72 72),Z1535,Z1535⟩,⟨Z2406,Z5784,Z2406,Z2406⟩,⟨Z3260,Z6877,Z3260,Z3260⟩⟩,⟨⟨(R u91 Z967 91),Z4280,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R u34 (R Z1733 u33 33) 34) u38 38),Z5000,(R (R u34 (R Z1733 u33 33) 34) u38 38),(R (R u34 (R Z1733 u33 33) 34) u38 38)⟩,⟨(R u52 Z2648 52),Z6079,(R u52 Z2648 52),(R u52 Z2648 52)⟩,⟨Z3375,Z7042,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3445,(R (R Z7089 u18 18) u82 82),(R u65 Z20 65)⟩,⟨(R (R Z1041 u82 82) u116 116),Z4356,(R (R Z1041 u82 82) u116 116),(R (R Z1041 u82 82) u116 116)⟩,⟨Z1825,Z5125,Z1825,Z1825⟩,⟨(R u52 Z2670 52),(R (R Z6177 u18 18) u82 82),(R u52 Z2670 52),(R u52 Z2670 52)⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z3713,(R (R Z7309 u18 18) u82 82),(R (R Z272 u5 5) u38 38)⟩,⟨Z1245,Z4556,Z1245,Z1245⟩,⟨Z2064,Z5416,Z2064,Z2064⟩,⟨(R (R Z2910 u116 116) u119 119),Z6472,(R (R Z2910 u116 116) u119 119),(R (R Z2910 u116 116) u119 119)⟩⟩,⟨⟨(R Z589 u44 44),(R (R Z3980 u8 8) u72 72),Z7664,(R Z589 u44 44)⟩,⟨(R u91 Z1428 91),Z4706,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u37 Z2296 37),Z5598,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u121 Z3138 121),Z6753,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z717,Z4138,Z717,Z717⟩,⟨(R u27 Z1558 27),(R (R Z4835 u8 8) u72 72),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2463,Z5865,Z2463,Z2463⟩,⟨Z3281,Z6916,Z3281,Z3281⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3547,Z7146,(R u1 Z36 1)⟩,⟨Z1110,Z4430,Z1110,Z1110⟩,⟨(R u101 Z1892 101),Z5320,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2783,(R (R Z6238 u18 18) u82 82),Z2783,Z2783⟩⟩,⟨⟨(R Z348 u72 72),Z3758,Z7362,(R Z348 u72 72)⟩,⟨Z1307,Z4592,Z1307,Z1307⟩,⟨(R u108 Z2155 108),Z5452,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u121 Z2940 121),Z6580,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z618,(R (R Z4014 u8 8) u72 72),Z7784,Z618⟩,⟨Z1502,(R (R Z4753 u8 8) u72 72),Z1502,Z1502⟩,⟨Z2342,Z5704,Z2342,Z2342⟩,⟨Z3183,(R (R Z6794 u18 18) u82 82),Z3183,Z3183⟩⟩,⟨⟨(R u80 Z759 80),Z4188,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u91 Z1597 91),(R (R Z4858 u8 8) u72 72),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u108 (R u80 Z2479 80) 108),(R (R Z5973 u18 18) u82 82),(R u108 (R u80 Z2479 80) 108),(R u108 (R u80 Z2479 80) 108)⟩,⟨Z3304,(R (R Z6956 u18 18) u82 82),Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3603,Z7187,(R u65 Z115 65)⟩,⟨(R u55 Z1155 55),Z4474,(R u55 Z1155 55),(R u55 Z1155 55)⟩,⟨(R u101 Z1940 101),Z5359,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u55 (R Z2829 u53 53) 55),Z6290,(R u55 (R Z2829 u53 53) 55),(R u55 (R Z2829 u53 53) 55)⟩⟩,⟨⟨Z478,Z3823,(R (R Z7506 u18 18) u82 82),Z478⟩,⟨(R u27 Z1377 27),Z4628,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2250 108),Z5505,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u121 Z2974 121),Z6662,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z669,Z4052,Z669,Z669⟩,⟨Z1518,(R (R Z4792 u8 8) u72 72),Z1518,Z1518⟩,⟨Z2379,Z5757,Z2379,Z2379⟩,⟨Z3206,Z6850,Z3206,Z3206⟩⟩,⟨⟨(R u80 (R Z824 u72 72) 80),Z4244,(R u80 (R Z824 u72 72) 80),(R u80 (R Z824 u72 72) 80)⟩,⟨(R u80 Z1646 80),(R (R Z4898 u8 8) u72 72),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R (R (R Z2591 u82 82) u98 98) u116 116),Z6029,(R (R (R Z2591 u82 82) u98 98) u116 116),(R (R (R Z2591 u82 82) u98 98) u116 116)⟩,⟨Z3326,Z7011,Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z181,Z3645,Z7257,Z181⟩,⟨Z1208,Z4522,Z1208,Z1208⟩,⟨(R u101 Z1995 101),Z5398,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u52 Z2872 52),(R (R Z6382 u18 18) u82 82),(R u52 Z2872 52),(R u52 Z2872 52)⟩⟩,⟨⟨(R u27 Z518 27),Z3868,(R (R Z7541 u18 18) u82 82),(R u27 Z518 27)⟩,⟨Z1394,Z4664,Z1394,Z1394⟩,⟨(R u108 Z2266 108),Z5571,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6728,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u80 Z700 80),Z4096,(R u80 Z700 80),(R u80 Z700 80)⟩,⟨Z1539,(R (R Z4812 u8 8) u72 72),Z1539,Z1539⟩,⟨Z2427,Z5807,Z2427,Z2427⟩,⟨Z3265,Z6889,Z3265,Z3265⟩⟩,⟨⟨(R u91 Z977 91),Z4296,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1765,Z5058,Z1765,Z1765⟩,⟨(R u52 Z2652 52),Z6092,(R u52 Z2652 52),(R u52 Z2652 52)⟩,⟨Z3382,Z7048,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3451,Z7109,(R u65 Z24 65)⟩,⟨(R (R u21 (R Z1065 u5 5) 21) u53 53),Z4366,(R (R u21 (R Z1065 u5 5) 21) u53 53),(R (R u21 (R Z1065 u5 5) 21) u53 53)⟩,⟨(R u52 (R u34 Z1834 34) 52),Z5146,(R u52 (R u34 Z1834 34) 52),(R u52 (R u34 Z1834 34) 52)⟩,⟨(R (R Z2748 u85 85) u119 119),Z6197,(R (R Z2748 u85 85) u119 119),(R (R Z2748 u85 85) u119 119)⟩⟩,⟨⟨(R Z297 u72 72),Z3722,(R (R Z7315 u18 18) u82 82),(R Z297 u72 72)⟩,⟨(R Z1251 u72 72),Z4564,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u121 Z2096 121),Z5424,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 Z2925 57),Z6482,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨Z593,(R (R Z3988 u8 8) u72 72),Z7686,Z593⟩,⟨(R u21 Z1455 21),Z4716,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R u101 Z2311 101),Z5634,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z3149 121),Z6759,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z738,Z4150,Z738,Z738⟩,⟨(R u27 Z1566 27),(R (R Z4839 u8 8) u72 72),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u108 Z2467 108),Z5872,(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3288,Z6923,Z3288,Z3288⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3566,Z7158,(R u34 (R u1 Z42 1) 34)⟩,⟨Z1136,Z4442,Z1136,Z1136⟩,⟨(R u101 Z1896 101),Z5325,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2794,Z6249,Z2794,Z2794⟩⟩,⟨⟨Z406,Z3764,Z7369,Z406⟩,⟨Z1345,Z4600,Z1345,Z1345⟩,⟨(R Z2168 u98 98),Z5468,(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R u121 Z2944 121),Z6598,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z628,(R (R Z4024 u8 8) u72 72),Z7795,Z628⟩,⟨Z1506,(R (R Z4761 u8 8) u72 72),Z1506,Z1506⟩,⟨(R Z2351 u38 38),Z5734,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3192,(R (R Z6800 u18 18) u82 82),Z3192,Z3192⟩⟩,⟨⟨Z765,Z4204,Z765,Z765⟩,⟨(R Z1627 u16 16),(R (R Z4864 u8 8) u72 72),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u121 Z2516 121),Z5988,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3310,Z6976,Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3615,(R (R Z7207 u18 18) u82 82),(R u65 Z125 65)⟩,⟨Z1180,Z4482,Z1180,Z1180⟩,⟨(R u37 Z1960 37),Z5370,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2859,(R (R Z6355 u18 18) u82 82),Z2859,Z2859⟩⟩,⟨⟨Z492,Z3835,(R (R Z7513 u18 18) u82 82),Z492⟩,⟨(R u91 Z1381 91),Z4640,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2254 108),Z5538,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u121 Z2978 121),Z6680,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z677,Z4064,Z677,Z677⟩,⟨Z1524,(R (R Z4796 u8 8) u72 72),Z1524,Z1524⟩,⟨Z2385,Z5775,Z2385,Z2385⟩,⟨Z3210,Z6857,Z3210,Z3210⟩⟩,⟨⟨(R u80 (R Z828 u72 72) 80),Z4256,(R u80 (R Z828 u72 72) 80),(R u80 (R Z828 u72 72) 80)⟩,⟨Z1650,(R (R Z4902 u8 8) u72 72),Z1650,Z1650⟩,⟨(R u52 Z2597 52),(R (R Z6046 u18 18) u82 82),(R u52 Z2597 52),(R u52 Z2597 52)⟩,⟨Z3339,Z7024,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3663,Z7264,(R Z189 u72 72)⟩,⟨(R Z1224 u8 8),Z4532,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R Z2032 u38 38),Z5402,(R Z2032 u38 38),(R Z2032 u38 38)⟩,⟨(R u52 Z2876 52),(R (R Z6392 u18 18) u82 82),(R u52 Z2876 52),(R u52 Z2876 52)⟩⟩,⟨⟨(R u91 Z548 91),Z3876,(R (R Z7554 u18 18) u82 82),(R u91 Z548 91)⟩,⟨(R u27 Z1398 27),Z4672,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2270 108),Z5578,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u108 Z3090 108),(R (R Z6734 u18 18) u82 82),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨Z704,Z4104,Z704,Z704⟩,⟨Z1543,(R (R Z4819 u8 8) u72 72),Z1543,Z1543⟩,⟨Z2432,Z5841,Z2432,Z2432⟩,⟨Z3269,Z6895,Z3269,Z3269⟩⟩,⟨⟨Z985,Z4310,Z985,Z985⟩,⟨(R Z1788 u33 33),Z5084,(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨(R u52 Z2656 52),(R (R Z6114 u18 18) u82 82),(R u52 Z2656 52),(R u52 Z2656 52)⟩,⟨Z3390,Z7056,Z3390,Z3390⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3432,Z7063,(R u1 Z5 1)⟩,⟨(R u52 Z1009 52),Z4326,(R u52 Z1009 52),(R u52 Z1009 52)⟩,⟨Z1815,Z5097,Z1815,Z1815⟩,⟨(R u52 Z2661 52),Z6137,(R u52 Z2661 52),(R u52 Z2661 52)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3689,Z7278,(R u101 (R u65 Z227 65) 101)⟩,⟨Z1231,Z4542,Z1231,Z1231⟩,⟨Z2054,Z5408,Z2054,Z2054⟩,⟨Z2900,Z6458,Z2900,Z2900⟩⟩,⟨⟨(R u91 Z558 91),Z3885,Z7637,(R u91 Z558 91)⟩,⟨(R u27 Z1404 27),Z4688,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u108 Z2275 108),Z5590,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u57 Z3106 57),Z6742,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u80 Z710 80),Z4116,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨Z1548,(R (R Z4825 u8 8) u72 72),Z1548,Z1548⟩,⟨Z2438,Z5851,Z2438,Z2438⟩,⟨Z3274,Z6905,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3519,Z7119,(R u65 Z29 65)⟩,⟨(R u21 Z1097 21),Z4396,(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R u108 Z1862 108),Z5186,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R (R Z2774 u38 38) u53 53),Z6211,(R (R Z2774 u38 38) u53 53),(R (R Z2774 u38 38) u53 53)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3747,Z7335,(R (R Z322 u5 5) u8 8)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4576,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u34 Z2126 34),Z5432,(R u34 Z2126 34),(R u34 Z2126 34)⟩,⟨(R u121 Z2933 121),Z6501,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u108 (R u80 Z604 80) 108),(R (R Z4000 u8 8) u72 72),Z7704,(R u108 (R u80 Z604 80) 108)⟩,⟨(R Z1494 u85 85),Z4726,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2325,Z5668,Z2325,Z2325⟩,⟨Z3172,Z6768,Z3172,Z3172⟩⟩,⟨⟨(R u80 Z751 80),Z4164,(R u80 Z751 80),(R u80 Z751 80)⟩,⟨(R u91 Z1584 91),(R (R Z4846 u8 8) u72 72),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u108 Z2472 108),Z5942,(R u108 Z2472 108),(R u108 Z2472 108)⟩,⟨Z3297,Z6931,Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R (R Z87 u82 82) u98 98),Z3575,(R (R Z7174 u18 18) u82 82),(R (R Z87 u82 82) u98 98)⟩,⟨(R (R Z1144 u82 82) u85 85),Z4456,(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨(R u101 Z1902 101),Z5337,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2803,Z6261,Z2803,Z2803⟩⟩,⟨⟨(R u65 Z443 65),Z3813,Z7385,(R u65 Z443 65)⟩,⟨(R Z1357 u82 82),Z4612,(R Z1357 u82 82),(R Z1357 u82 82)⟩,⟨(R u108 Z2197 108),Z5491,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u57 Z2950 57),Z6610,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z643 u5 5),(R (R Z4036 u8 8) u72 72),Z7834,(R Z643 u5 5)⟩,⟨Z1511,(R (R Z4768 u8 8) u72 72),Z1511,Z1511⟩,⟨Z2362,Z5745,Z2362,Z2362⟩,⟨Z3198,Z6821,Z3198,Z3198⟩⟩,⟨⟨(R u80 Z807 80),Z4220,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R Z1632 u16 16),(R (R Z4885 u8 8) u72 72),(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨Z2541,Z6007,Z2541,Z2541⟩,⟨Z3315,Z6986,Z3315,Z3315⟩⟩⟩,⟨⟨⟨Z141,Z3633,Z7229,Z141⟩,⟨(R (R Z1198 u85 85) u119 119),Z4506,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨(R u37 Z1971 37),Z5377,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u55 (R u52 Z2864 52) 55),(R (R Z6369 u18 18) u82 82),(R u55 (R u52 Z2864 52) 55),(R u55 (R u52 Z2864 52) 55)⟩⟩,⟨⟨Z504,Z3858,(R (R Z7521 u18 18) u82 82),Z504⟩,⟨(R u91 Z1387 91),Z4650,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2259 108),Z5548,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨Z2999,(R (R Z6717 u18 18) u82 82),Z2999,Z2999⟩⟩,⟨⟨Z688,Z4078,Z688,Z688⟩,⟨Z1530,(R (R Z4801 u8 8) u72 72),Z1530,Z1530⟩,⟨Z2398,Z5780,Z2398,Z2398⟩,⟨Z3247,Z6871,Z3247,Z3247⟩⟩,⟨⟨(R u27 Z945 27),Z4270,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z4975,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R Z2644 u116 116),Z6068,(R Z2644 u116 116),(R Z2644 u116 116)⟩,⟨Z3359,Z7037,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3439,(R (R Z7084 u18 18) u82 82),(R u1 Z15 1)⟩,⟨(R (R Z1038 u82 82) u116 116),Z4344,(R (R Z1038 u82 82) u116 116),(R (R Z1038 u82 82) u116 116)⟩,⟨(R u52 (R u34 Z1821 34) 52),Z5115,(R u52 (R u34 Z1821 34) 52),(R u52 (R u34 Z1821 34) 52)⟩,⟨(R u52 Z2665 52),Z6157,(R u52 Z2665 52),(R u52 Z2665 52)⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3694,Z7286,(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z1238,Z4550,Z1238,Z1238⟩,⟨(R Z2061 u72 72),Z5413,(R Z2061 u72 72),(R Z2061 u72 72)⟩,⟨(R (R Z2907 u116 116) u119 119),Z6464,(R (R Z2907 u116 116) u119 119),(R (R Z2907 u116 116) u119 119)⟩⟩,⟨⟨Z579,(R (R Z3974 u8 8) u72 72),Z7657,Z579⟩,⟨(R u91 Z1424 91),Z4700,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u37 Z2290 37),Z5594,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 Z3132 121),Z6748,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z714,Z4126,Z714,Z714⟩,⟨Z1552,(R (R Z4832 u8 8) u72 72),Z1552,Z1552⟩,⟨(R (R Z2460 u16 16) u44 44),Z5858,(R (R Z2460 u16 16) u44 44),(R (R Z2460 u16 16) u44 44)⟩,⟨Z3278,Z6911,Z3278,Z3278⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3525,Z7140,(R u65 Z33 65)⟩,⟨(R u21 Z1104 21),Z4414,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u101 Z1889 101),Z5204,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R Z2779 u38 38),Z6230,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨Z343,Z3754,Z7344,Z343⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4586,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2144 108),Z5441,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u121 Z2937 121),Z6569,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u108 (R u80 Z609 80) 108),(R (R Z4008 u8 8) u72 72),Z7773,(R u108 (R u80 Z609 80) 108)⟩,⟨(R Z1499 u85 85),(R (R Z4733 u8 8) u72 72),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2336,Z5694,Z2336,Z2336⟩,⟨Z3179,Z6774,Z3179,Z3179⟩⟩,⟨⟨(R u80 Z755 80),Z4178,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u91 Z1591 91),(R (R Z4855 u8 8) u72 72),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u80 Z2476 80),Z5961,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3301,(R (R Z6951 u18 18) u82 82),Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3595,Z7180,(R u1 Z99 1)⟩,⟨Z1148,Z4466,Z1148,Z1148⟩,⟨(R u101 Z1934 101),Z5348,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨(R u55 Z2813 55),Z6282,(R u55 Z2813 55),(R u55 Z2813 55)⟩⟩,⟨⟨Z471,Z3820,(R (R Z7501 u18 18) u82 82),Z471⟩,⟨(R u27 Z1367 27),Z4620,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u108 Z2205 108),Z5496,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u57 Z2954 57),Z6625,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z665,(R (R Z4044 u8 8) u72 72),Z665,Z665⟩,⟨Z1515,(R (R Z4788 u8 8) u72 72),Z1515,Z1515⟩,⟨Z2376,Z5750,Z2376,Z2376⟩,⟨Z3203,Z6830,Z3203,Z3203⟩⟩,⟨⟨(R u80 Z816 80),Z4234,(R u80 Z816 80),(R u80 Z816 80)⟩,⟨(R u80 Z1642 80),(R (R Z4889 u8 8) u72 72),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R (R Z2588 u98 98) u116 116),Z6020,(R (R Z2588 u98 98) u116 116),(R (R Z2588 u98 98) u116 116)⟩,⟨Z3321,Z7006,Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z165,Z3641,Z7235,Z165⟩,⟨Z1202,Z4516,Z1202,Z1202⟩,⟨(R u101 Z1985 101),Z5384,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨(R u55 Z2868 55),(R (R Z6377 u18 18) u82 82),(R u55 Z2868 55),(R u55 Z2868 55)⟩⟩,⟨⟨Z509,Z3863,(R (R Z7536 u18 18) u82 82),Z509⟩,⟨(R u91 Z1391 91),Z4658,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 Z2263 108),Z5561,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z6723,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R Z694 u16 16),Z4088,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1536,(R (R Z4806 u8 8) u72 72),Z1536,Z1536⟩,⟨Z2407,Z5785,Z2407,Z2407⟩,⟨(R Z3262 u119 119),Z6882,(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨(R u91 Z970 91),Z4286,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R (R u34 (R Z1734 u33 33) 34) u38 38),Z5037,(R (R u34 (R Z1734 u33 33) 34) u38 38),(R (R u34 (R Z1734 u33 33) 34) u38 38)⟩,⟨(R u52 Z2649 52),Z6082,(R u52 Z2649 52),(R u52 Z2649 52)⟩,⟨Z3376,Z7044,Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3446,(R (R Z7090 u18 18) u82 82),(R u65 Z21 65)⟩,⟨(R u21 Z1043 21),Z4358,(R u21 Z1043 21),(R u21 Z1043 21)⟩,⟨(R u52 Z1828 52),Z5127,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u52 Z2672 52),(R (R Z6178 u18 18) u82 82),(R u52 Z2672 52),(R u52 Z2672 52)⟩⟩,⟨⟨(R Z294 u72 72),Z3716,(R (R Z7311 u18 18) u82 82),(R Z294 u72 72)⟩,⟨(R Z1248 u72 72),Z4558,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u57 Z2067 57),Z5417,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R Z2911 u116 116),Z6473,(R Z2911 u116 116),(R Z2911 u116 116)⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R (R Z3982 u8 8) u72 72),Z7673,(R (R Z590 u16 16) u44 44)⟩,⟨(R u91 Z1429 91),Z4710,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u101 Z2304 101),Z5600,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z3142 121),Z6755,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z722,Z4140,Z722,Z722⟩,⟨(R u27 Z1559 27),(R (R Z4836 u8 8) u72 72),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2464,Z5869,Z2464,Z2464⟩,⟨Z3282,(R (R Z6918 u18 18) u82 82),Z3282,Z3282⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3550,Z7147,(R u1 Z37 1)⟩,⟨Z1111,Z4432,Z1111,Z1111⟩,⟨(R u101 Z1893 101),Z5321,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2788,(R (R Z6240 u18 18) u82 82),Z2788,Z2788⟩⟩,⟨⟨(R Z349 u72 72),Z3760,Z7364,(R Z349 u72 72)⟩,⟨(R Z1329 u18 18),Z4594,(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨(R u108 Z2156 108),Z5457,(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R u121 Z2941 121),Z6582,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z619,(R (R Z4016 u8 8) u72 72),Z7786,Z619⟩,⟨Z1503,(R (R Z4756 u8 8) u72 72),Z1503,Z1503⟩,⟨Z2345,Z5711,Z2345,Z2345⟩,⟨Z3186,(R (R Z6795 u18 18) u82 82),Z3186,Z3186⟩⟩,⟨⟨(R u80 Z760 80),Z4190,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u91 Z1598 91),(R (R Z4861 u8 8) u72 72),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u108 (R u80 Z2480 80) 108),(R (R Z5974 u18 18) u82 82),(R u108 (R u80 Z2480 80) 108),(R u108 (R u80 Z2480 80) 108)⟩,⟨Z3305,(R (R Z6958 u18 18) u82 82),Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3604,(R (R Z7203 u18 18) u82 82),(R u65 Z116 65)⟩,⟨(R u55 Z1158 55),Z4476,(R u55 Z1158 55),(R u55 Z1158 55)⟩,⟨(R u101 Z1941 101),Z5362,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u55 (R Z2830 u53 53) 55),Z6292,(R u55 (R Z2830 u53 53) 55),(R u55 (R Z2830 u53 53) 55)⟩⟩,⟨⟨Z480,Z3824,(R (R Z7507 u18 18) u82 82),Z480⟩,⟨(R u91 Z1378 91),Z4630,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2251 108),Z5507,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u121 Z2975 121),Z6664,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z670,Z4056,Z670,Z670⟩,⟨Z1519,(R (R Z4793 u8 8) u72 72),Z1519,Z1519⟩,⟨Z2380,Z5769,Z2380,Z2380⟩,⟨Z3207,Z6851,Z3207,Z3207⟩⟩,⟨⟨(R u80 (R Z825 u72 72) 80),Z4246,(R u80 (R Z825 u72 72) 80),(R u80 (R Z825 u72 72) 80)⟩,⟨Z1647,(R (R Z4899 u8 8) u72 72),Z1647,Z1647⟩,⟨(R (R Z2592 u82 82) u98 98),Z6030,(R (R Z2592 u82 82) u98 98),(R (R Z2592 u82 82) u98 98)⟩,⟨Z3327,Z7013,Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z183,Z3649,Z7259,Z183⟩,⟨Z1210,Z4526,Z1210,Z1210⟩,⟨(R u101 Z1997 101),Z5399,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2873,(R (R Z6389 u18 18) u82 82),Z2873,Z2873⟩⟩,⟨⟨(R u27 Z522 27),Z3873,(R (R Z7543 u18 18) u82 82),(R u27 Z522 27)⟩,⟨(R u27 Z1395 27),Z4666,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2267 108),Z5572,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z6730,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u80 Z701 80),Z4098,(R u80 Z701 80),(R u80 Z701 80)⟩,⟨Z1540,(R (R Z4813 u8 8) u72 72),Z1540,Z1540⟩,⟨Z2429,Z5813,Z2429,Z2429⟩,⟨Z3266,Z6890,Z3266,Z3266⟩⟩,⟨⟨(R u91 Z979 91),Z4300,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1773,Z5077,Z1773,Z1773⟩,⟨(R u52 Z2653 52),Z6100,(R u52 Z2653 52),(R u52 Z2653 52)⟩,⟨Z3384,Z7050,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3460,Z7110,(R u65 Z25 65)⟩,⟨(R (R u21 (R Z1066 u5 5) 21) u53 53),Z4368,(R (R u21 (R Z1066 u5 5) 21) u53 53),(R (R u21 (R Z1066 u5 5) 21) u53 53)⟩,⟨(R u52 Z1837 52),Z5163,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨Z2753,Z6201,Z2753,Z2753⟩⟩,⟨⟨Z298,Z3742,(R (R Z7317 u18 18) u82 82),Z298⟩,⟨(R Z1252 u72 72),Z4566,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u121 Z2102 121),Z5426,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 Z2929 57),Z6483,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u80 Z596 80),(R (R Z3990 u8 8) u72 72),Z7697,(R u80 Z596 80)⟩,⟨(R u21 Z1461 21),Z4718,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R u101 Z2313 101),Z5649,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z3150 121),Z6761,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z739,Z4152,Z739,Z739⟩,⟨(R u27 Z1570 27),(R (R Z4842 u8 8) u72 72),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u108 (R u80 Z2468 80) 108),(R (R Z5898 u18 18) u82 82),(R u108 (R u80 Z2468 80) 108),(R u108 (R u80 Z2468 80) 108)⟩,⟨Z3289,Z6924,Z3289,Z3289⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3569,Z7160,(R u34 (R u1 Z44 1) 34)⟩,⟨Z1137,Z4444,Z1137,Z1137⟩,⟨(R u101 Z1897 101),Z5326,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2797,Z6250,Z2797,Z2797⟩⟩,⟨⟨(R u1 Z411 1),Z3793,Z7371,(R u1 Z411 1)⟩,⟨Z1352,Z4602,Z1352,Z1352⟩,⟨Z2170,Z5469,Z2170,Z2170⟩,⟨(R u121 Z2945 121),Z6600,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z634,(R (R Z4026 u8 8) u72 72),Z7803,Z634⟩,⟨Z1507,(R (R Z4762 u8 8) u72 72),Z1507,Z1507⟩,⟨(R Z2353 u38 38),Z5735,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3194,(R (R Z6801 u18 18) u82 82),Z3194,Z3194⟩⟩,⟨⟨Z766,Z4210,Z766,Z766⟩,⟨Z1628,(R (R Z4867 u8 8) u72 72),Z1628,Z1628⟩,⟨(R u121 Z2523 121),Z5994,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3311,Z6977,Z3311,Z3311⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3616,(R (R Z7209 u18 18) u82 82),(R u65 Z126 65)⟩,⟨Z1182,Z4486,Z1182,Z1182⟩,⟨(R u55 (R u37 Z1961 37) 55),Z5372,(R u55 (R u37 Z1961 37) 55),(R u55 (R u37 Z1961 37) 55)⟩,⟨(R u55 (R u52 Z2860 52) 55),(R (R Z6357 u18 18) u82 82),(R u55 (R u52 Z2860 52) 55),(R u55 (R u52 Z2860 52) 55)⟩⟩,⟨⟨Z497,Z3837,(R (R Z7514 u18 18) u82 82),Z497⟩,⟨(R u91 Z1382 91),Z4642,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2255 108),Z5544,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u121 Z2979 121),Z6708,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z678,Z4068,Z678,Z678⟩,⟨Z1525,(R (R Z4797 u8 8) u72 72),Z1525,Z1525⟩,⟨Z2388,Z5776,Z2388,Z2388⟩,⟨Z3211,Z6858,Z3211,Z3211⟩⟩,⟨⟨(R u80 (R Z829 u72 72) 80),Z4262,(R u80 (R Z829 u72 72) 80),(R u80 (R Z829 u72 72) 80)⟩,⟨(R u80 Z1651 80),Z4911,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u55 (R u52 Z2600 52) 55),(R (R Z6047 u18 18) u82 82),(R u55 (R u52 Z2600 52) 55),(R u55 (R u52 Z2600 52) 55)⟩,⟨Z3341,Z7026,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3665,Z7266,(R Z190 u72 72)⟩,⟨(R Z1225 u8 8),Z4534,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R (R Z2033 u8 8) u38 38),Z5403,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u52 Z2877 52),(R (R Z6398 u18 18) u82 82),(R u52 Z2877 52),(R u52 Z2877 52)⟩⟩,⟨⟨(R u91 Z550 91),Z3879,(R (R Z7556 u18 18) u82 82),(R u91 Z550 91)⟩,⟨(R u27 Z1399 27),Z4676,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2271 108),Z5580,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u108 Z3094 108),Z6736,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨Z706,Z4106,Z706,Z706⟩,⟨Z1544,(R (R Z4821 u8 8) u72 72),Z1544,Z1544⟩,⟨Z2433,Z5843,Z2433,Z2433⟩,⟨Z3270,Z6896,Z3270,Z3270⟩⟩,⟨⟨Z989,Z4318,Z989,Z989⟩,⟨Z1799,Z5086,Z1799,Z1799⟩,⟨(R u52 Z2657 52),Z6122,(R u52 Z2657 52),(R u52 Z2657 52)⟩,⟨Z3412,Z7057,Z3412,Z3412⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3433,Z7065,(R u1 Z6 1)⟩,⟨Z1021,Z4336,Z1021,Z1021⟩,⟨Z1817,Z5099,Z1817,Z1817⟩,⟨(R u52 Z2662 52),Z6138,(R u52 Z2662 52),(R u52 Z2662 52)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3690,Z7280,(R u101 (R u65 Z233 65) 101)⟩,⟨Z1232,Z4544,Z1232,Z1232⟩,⟨Z2058,Z5409,Z2058,Z2058⟩,⟨Z2901,Z6459,Z2901,Z2901⟩⟩,⟨⟨Z560,Z3887,Z7652,Z560⟩,⟨(R u91 Z1421 91),Z4690,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2276,Z5591,Z2276,Z2276⟩,⟨(R u57 Z3112 57),Z6743,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u80 Z711 80),Z4118,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨Z1549,(R (R Z4826 u8 8) u72 72),Z1549,Z1549⟩,⟨Z2443,Z5853,Z2443,Z2443⟩,⟨Z3275,Z6906,Z3275,Z3275⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3521,Z7122,(R u65 Z30 65)⟩,⟨(R u21 Z1098 21),Z4398,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R (R Z1867 u98 98) u116 116),Z5189,(R (R Z1867 u98 98) u116 116),(R (R Z1867 u98 98) u116 116)⟩,⟨(R (R Z2776 u38 38) u53 53),Z6213,(R (R Z2776 u38 38) u53 53),(R (R Z2776 u38 38) u53 53)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3749,Z7337,(R (R Z323 u5 5) u8 8)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4580,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u34 Z2134 34),Z5434,(R u34 Z2134 34),(R u34 Z2134 34)⟩,⟨(R u121 Z2934 121),Z6509,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z605,(R (R Z4002 u8 8) u72 72),Z7720,Z605⟩,⟨(R Z1495 u85 85),Z4728,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2329,Z5670,Z2329,Z2329⟩,⟨Z3173,Z6770,Z3173,Z3173⟩⟩,⟨⟨(R u80 Z752 80),Z4168,(R u80 Z752 80),(R u80 Z752 80)⟩,⟨(R u91 Z1585 91),(R (R Z4848 u8 8) u72 72),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u108 Z2473 108),Z5954,(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3298,(R (R Z6947 u18 18) u82 82),Z3298,Z3298⟩⟩⟩,⟨⟨⟨Z88,Z3578,Z7176,Z88⟩,⟨(R Z1145 u85 85),Z4460,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u101 Z1903 101),Z5338,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2804,Z6264,Z2804,Z2804⟩⟩,⟨⟨Z455,Z3814,Z7387,Z455⟩,⟨(R Z1358 u82 82),Z4614,(R Z1358 u82 82),(R Z1358 u82 82)⟩,⟨(R u108 Z2198 108),Z5492,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u57 Z2951 57),Z6612,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z644 u5 5),(R (R Z4038 u8 8) u72 72),Z7841,(R Z644 u5 5)⟩,⟨Z1512,(R (R Z4780 u8 8) u72 72),Z1512,Z1512⟩,⟨Z2365,Z5747,Z2365,Z2365⟩,⟨Z3199,Z6823,Z3199,Z3199⟩⟩,⟨⟨(R u80 Z809 80),Z4226,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R u80 Z1635 80),(R (R Z4886 u8 8) u72 72),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R u52 (R u34 Z2544 34) 52),Z6010,(R u52 (R u34 Z2544 34) 52),(R u52 (R u34 Z2544 34) 52)⟩,⟨Z3316,Z7001,Z3316,Z3316⟩⟩⟩,⟨⟨⟨Z161,Z3635,Z7230,Z161⟩,⟨(R Z1199 u119 119),Z4510,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u55 (R u37 Z1972 37) 55),Z5378,(R u55 (R u37 Z1972 37) 55),(R u55 (R u37 Z1972 37) 55)⟩,⟨(R u55 (R u52 Z2865 52) 55),(R (R Z6370 u18 18) u82 82),(R u55 (R u52 Z2865 52) 55),(R u55 (R u52 Z2865 52) 55)⟩⟩,⟨⟨Z506,Z3859,(R (R Z7531 u18 18) u82 82),Z506⟩,⟨(R u91 Z1388 91),Z4652,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2260 108),Z5549,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z6719,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z689,Z4080,Z689,Z689⟩,⟨Z1533,(R (R Z4802 u8 8) u72 72),Z1533,Z1533⟩,⟨Z2401,Z5782,Z2401,Z2401⟩,⟨(R Z3258 u119 119),Z6873,(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨(R u27 Z954 27),Z4276,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z4979,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R (R Z2645 u116 116) u119 119),Z6072,(R (R Z2645 u116 116) u119 119),(R (R Z2645 u116 116) u119 119)⟩,⟨Z3372,(R (R Z7039 u18 18) u82 82),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3441,(R (R Z7086 u18 18) u82 82),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨(R (R Z1039 u82 82) u116 116),Z4348,(R (R Z1039 u82 82) u116 116),(R (R Z1039 u82 82) u116 116)⟩,⟨(R u34 Z1822 34),Z5116,(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R u52 Z2666 52),Z6158,(R u52 Z2666 52),(R u52 Z2666 52)⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z3696,Z7291,(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨Z1240,Z4552,Z1240,Z1240⟩,⟨(R Z2062 u72 72),Z5414,(R Z2062 u72 72),(R Z2062 u72 72)⟩,⟨(R (R Z2908 u116 116) u119 119),Z6469,(R (R Z2908 u116 116) u119 119),(R (R Z2908 u116 116) u119 119)⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),(R (R Z3976 u8 8) u72 72),Z7661,(R (R Z587 u16 16) u44 44)⟩,⟨(R u91 Z1425 91),Z4702,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u37 Z2291 37),Z5595,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z3136 121),(R (R Z6750 u18 18) u82 82),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z715,Z4130,Z715,Z715⟩,⟨Z1553,(R (R Z4833 u8 8) u72 72),Z1553,Z1553⟩,⟨(R (R Z2461 u16 16) u44 44),Z5863,(R (R Z2461 u16 16) u44 44),(R (R Z2461 u16 16) u44 44)⟩,⟨Z3279,Z6912,Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3545,Z7142,(R u65 Z34 65)⟩,⟨(R u21 Z1105 21),Z4422,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u101 Z1890 101),Z5273,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2780,Z6232,Z2780,Z2780⟩⟩,⟨⟨Z346,Z3756,Z7347,Z346⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4588,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2147 108),Z5443,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u121 Z2938 121),Z6570,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u108 (R u80 Z610 80) 108),(R (R Z4010 u8 8) u72 72),Z7775,(R u108 (R u80 Z610 80) 108)⟩,⟨Z1500,(R (R Z4747 u8 8) u72 72),Z1500,Z1500⟩,⟨Z2339,Z5700,Z2339,Z2339⟩,⟨Z3180,Z6776,Z3180,Z3180⟩⟩,⟨⟨(R u80 Z757 80),Z4182,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u91 Z1592 91),(R (R Z4856 u8 8) u72 72),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u80 Z2477 80),Z5962,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3302,(R (R Z6953 u18 18) u82 82),Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3598,Z7182,(R u1 Z100 1)⟩,⟨(R u21 Z1151 21),Z4468,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u101 Z1935 101),Z5350,(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨(R u55 Z2824 55),Z6284,(R u55 Z2824 55),(R u55 Z2824 55)⟩⟩,⟨⟨Z472,Z3821,(R (R Z7503 u18 18) u82 82),Z472⟩,⟨(R u27 Z1369 27),Z4622,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨Z2207,Z5498,Z2207,Z2207⟩,⟨(R u57 Z2956 57),Z6627,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z666,(R (R Z4046 u8 8) u72 72),Z666,Z666⟩,⟨Z1516,(R (R Z4789 u8 8) u72 72),Z1516,Z1516⟩,⟨Z2377,Z5751,Z2377,Z2377⟩,⟨Z3204,Z6833,Z3204,Z3204⟩⟩,⟨⟨(R u80 Z819 80),Z4240,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨Z1643,(R (R Z4890 u8 8) u72 72),Z1643,Z1643⟩,⟨(R (R Z2589 u82 82) u116 116),Z6026,(R (R Z2589 u82 82) u116 116),(R (R Z2589 u82 82) u116 116)⟩,⟨Z3322,Z7008,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3642,Z7239,(R Z166 u8 8)⟩,⟨Z1205,Z4518,Z1205,Z1205⟩,⟨(R u101 Z1986 101),Z5388,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨(R u55 Z2869 55),(R (R Z6378 u18 18) u82 82),(R u55 Z2869 55),(R u55 Z2869 55)⟩⟩,⟨⟨Z510,Z3864,(R (R Z7538 u18 18) u82 82),Z510⟩,⟨(R u91 Z1392 91),Z4660,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u108 Z2264 108),Z5567,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6725,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u80 Z698 80),Z4090,(R u80 Z698 80),(R u80 Z698 80)⟩,⟨Z1537,(R (R Z4807 u8 8) u72 72),Z1537,Z1537⟩,⟨Z2414,Z5798,Z2414,Z2414⟩,⟨(R Z3263 u119 119),Z6884,(R Z3263 u119 119),(R Z3263 u119 119)⟩⟩,⟨⟨(R u91 Z971 91),Z4288,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R (R u34 (R Z1735 u33 33) 34) u38 38),Z5038,(R (R u34 (R Z1735 u33 33) 34) u38 38),(R (R u34 (R Z1735 u33 33) 34) u38 38)⟩,⟨(R u52 Z2650 52),Z6084,(R u52 Z2650 52),(R u52 Z2650 52)⟩,⟨Z3378,Z7045,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3447,(R (R Z7092 u18 18) u82 82),(R u65 Z22 65)⟩,⟨(R u21 Z1044 21),Z4360,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u52 (R u34 Z1830 34) 52),Z5136,(R u52 (R u34 Z1830 34) 52),(R u52 (R u34 Z1830 34) 52)⟩,⟨(R u101 Z2732 101),Z6185,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R Z295 u72 72),Z3718,(R (R Z7312 u18 18) u82 82),(R Z295 u72 72)⟩,⟨Z1249,Z4560,Z1249,Z1249⟩,⟨(R u57 Z2070 57),Z5419,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u57 Z2917 57),Z6475,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),(R (R Z3984 u8 8) u72 72),Z7675,(R (R Z591 u16 16) u44 44)⟩,⟨(R u91 Z1430 91),Z4712,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u101 Z2307 101),Z5602,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z3143 121),Z6756,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z724,Z4142,Z724,Z724⟩,⟨(R u27 Z1560 27),(R (R Z4837 u8 8) u72 72),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u80 Z2465 80),Z5870,(R u80 Z2465 80),(R u80 Z2465 80)⟩,⟨Z3283,Z6920,Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3563,Z7149,(R u34 (R u1 Z39 1) 34)⟩,⟨Z1115,Z4436,Z1115,Z1115⟩,⟨(R u101 Z1894 101),Z5322,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2790,Z6245,Z2790,Z2790⟩⟩,⟨⟨(R Z350 u72 72),Z3762,Z7365,(R Z350 u72 72)⟩,⟨Z1330,Z4596,Z1330,Z1330⟩,⟨(R u108 Z2159 108),Z5462,(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u121 Z2942 121),Z6590,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z621,(R (R Z4020 u8 8) u72 72),Z7788,Z621⟩,⟨Z1504,(R (R Z4757 u8 8) u72 72),Z1504,Z1504⟩,⟨Z2348,Z5713,Z2348,Z2348⟩,⟨Z3187,(R (R Z6797 u18 18) u82 82),Z3187,Z3187⟩⟩,⟨⟨Z761,Z4196,Z761,Z761⟩,⟨Z1606,(R (R Z4862 u8 8) u72 72),Z1606,Z1606⟩,⟨(R u80 Z2481 80),Z5982,(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3306,Z6973,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3613,(R (R Z7204 u18 18) u82 82),(R u65 Z117 65)⟩,⟨(R u55 (R u21 Z1164 21) 55),Z4478,(R u55 (R u21 Z1164 21) 55),(R u55 (R u21 Z1164 21) 55)⟩,⟨Z1958,Z5366,Z1958,Z1958⟩,⟨(R u55 Z2831 55),(R (R Z6353 u18 18) u82 82),(R u55 Z2831 55),(R u55 Z2831 55)⟩⟩,⟨⟨Z481,Z3825,(R (R Z7509 u18 18) u82 82),Z481⟩,⟨(R u91 Z1379 91),Z4632,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2252 108),Z5508,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u121 Z2976 121),Z6669,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z671,Z4058,Z671,Z671⟩,⟨Z1520,(R (R Z4794 u8 8) u72 72),Z1520,Z1520⟩,⟨Z2381,Z5770,Z2381,Z2381⟩,⟨Z3208,Z6853,Z3208,Z3208⟩⟩,⟨⟨(R u80 Z826 80),Z4250,(R u80 Z826 80),(R u80 Z826 80)⟩,⟨(R u80 Z1648 80),(R (R Z4900 u8 8) u72 72),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R (R (R Z2593 u82 82) u98 98) u116 116),Z6031,(R (R (R Z2593 u82 82) u98 98) u116 116),(R (R (R Z2593 u82 82) u98 98) u116 116)⟩,⟨Z3331,Z7015,Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z187,Z3651,Z7260,Z187⟩,⟨Z1216,Z4528,Z1216,Z1216⟩,⟨(R u101 Z1999 101),Z5400,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2874,(R (R Z6390 u18 18) u82 82),Z2874,Z2874⟩⟩,⟨⟨(R u27 Z531 27),Z3874,(R (R Z7545 u18 18) u82 82),(R u27 Z531 27)⟩,⟨(R u27 Z1396 27),Z4668,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2268 108),Z5574,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨Z3052,Z6731,Z3052,Z3052⟩⟩,⟨⟨Z702,Z4100,Z702,Z702⟩,⟨Z1541,(R (R Z4814 u8 8) u72 72),Z1541,Z1541⟩,⟨Z2430,Z5819,Z2430,Z2430⟩,⟨Z3267,Z6892,Z3267,Z3267⟩⟩,⟨⟨(R u91 Z980 91),Z4306,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z1786 u33 33),Z5079,(R Z1786 u33 33),(R Z1786 u33 33)⟩,⟨(R u52 Z2654 52),Z6102,(R u52 Z2654 52),(R u52 Z2654 52)⟩,⟨Z3385,Z7052,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3462,Z7112,(R u65 Z26 65)⟩,⟨(R (R u21 (R Z1067 u5 5) 21) u53 53),Z4384,(R (R u21 (R Z1067 u5 5) 21) u53 53),(R (R u21 (R Z1067 u5 5) 21) u53 53)⟩,⟨(R u108 Z1849 108),Z5174,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2764,Z6202,Z2764,Z2764⟩⟩,⟨⟨Z300,Z3743,(R (R Z7319 u18 18) u82 82),Z300⟩,⟨(R Z1253 u72 72),Z4568,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u121 Z2106 121),Z5427,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2930 121),Z6497,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u108 (R u80 Z598 80) 108),(R (R Z3992 u8 8) u72 72),Z7699,(R u108 (R u80 Z598 80) 108)⟩,⟨Z1470,Z4720,Z1470,Z1470⟩,⟨(R u101 Z2316 101),Z5658,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3155,Z6763,Z3155,Z3155⟩⟩,⟨⟨Z742,Z4156,Z742,Z742⟩,⟨(R u27 Z1571 27),(R (R Z4843 u8 8) u72 72),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2469,Z5910,Z2469,Z2469⟩,⟨Z3292,Z6926,Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3570,Z7162,(R u65 Z62 65)⟩,⟨Z1141,Z4446,Z1141,Z1141⟩,⟨(R u101 Z1898 101),Z5333,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2800,Z6252,Z2800,Z2800⟩⟩,⟨⟨(R u65 Z434 65),Z3799,Z7372,(R u65 Z434 65)⟩,⟨(R Z1354 u82 82),Z4604,(R Z1354 u82 82),(R Z1354 u82 82)⟩,⟨(R Z2193 u44 44),Z5470,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨Z2946,Z6605,Z2946,Z2946⟩⟩,⟨⟨(R Z639 u5 5),(R (R Z4028 u8 8) u72 72),Z7805,(R Z639 u5 5)⟩,⟨Z1508,(R (R Z4764 u8 8) u72 72),Z1508,Z1508⟩,⟨(R Z2354 u38 38),Z5737,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3195,(R (R Z6803 u18 18) u82 82),Z3195,Z3195⟩⟩,⟨⟨Z776,Z4214,Z776,Z776⟩,⟨(R Z1629 u16 16),(R (R Z4869 u8 8) u72 72),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u121 Z2525 121),Z5998,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3312,Z6979,Z3312,Z3312⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3619,(R (R Z7210 u18 18) u82 82),(R u65 Z127 65)⟩,⟨(R Z1195 u85 85),Z4492,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u37 Z1962 37),Z5373,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u55 Z2861 55),(R (R Z6358 u18 18) u82 82),(R u55 Z2861 55),(R u55 Z2861 55)⟩⟩,⟨⟨Z498,Z3840,(R (R Z7516 u18 18) u82 82),Z498⟩,⟨(R u91 Z1383 91),Z4644,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2256 108),Z5545,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u121 Z2980 121),Z6713,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z679,Z4070,Z679,Z679⟩,⟨Z1527,(R (R Z4798 u8 8) u72 72),Z1527,Z1527⟩,⟨Z2389,Z5777,Z2389,Z2389⟩,⟨(R u55 Z3219 55),Z6860,(R u55 Z3219 55),(R u55 Z3219 55)⟩⟩,⟨⟨(R (R Z878 u82 82) u85 85),Z4264,(R (R Z878 u82 82) u85 85),(R (R Z878 u82 82) u85 85)⟩,⟨(R u80 Z1652 80),Z4917,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨Z2636,(R (R Z6048 u18 18) u82 82),Z2636,Z2636⟩,⟨Z3351,Z7028,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z191,Z3666,Z7267,Z191⟩,⟨(R Z1227 u8 8),Z4536,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R (R Z2034 u8 8) u38 38),Z5404,(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,⟨(R u52 Z2878 52),(R (R Z6400 u18 18) u82 82),(R u52 Z2878 52),(R u52 Z2878 52)⟩⟩,⟨⟨(R u91 Z554 91),Z3880,(R (R Z7558 u18 18) u82 82),(R u91 Z554 91)⟩,⟨(R u27 Z1400 27),Z4680,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2272 108),Z5583,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u108 Z3097 108),Z6737,(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨Z707,Z4108,Z707,Z707⟩,⟨Z1545,(R (R Z4822 u8 8) u72 72),Z1545,Z1545⟩,⟨Z2434,Z5846,Z2434,Z2434⟩,⟨Z3271,Z6898,Z3271,Z3271⟩⟩,⟨⟨(R u52 Z999 52),Z4320,(R u52 Z999 52),(R u52 Z999 52)⟩,⟨Z1812,Z5089,Z1812,Z1812⟩,⟨(R u52 Z2658 52),Z6124,(R u52 Z2658 52),(R u52 Z2658 52)⟩,⟨Z3413,Z7059,Z3413,Z3413⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3434,Z7067,(R u1 Z9 1)⟩,⟨Z1032,Z4340,Z1032,Z1032⟩,⟨Z1818,Z5100,Z1818,Z1818⟩,⟨(R u52 Z2663 52),Z6145,(R u52 Z2663 52),(R u52 Z2663 52)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3691,Z7282,(R u101 (R u65 Z238 65) 101)⟩,⟨Z1234,Z4546,Z1234,Z1234⟩,⟨(R Z2059 u72 72),Z5411,(R Z2059 u72 72),(R Z2059 u72 72)⟩,⟨Z2905,Z6460,Z2905,Z2905⟩⟩,⟨⟨Z565,Z3888,Z7654,Z565⟩,⟨(R u91 Z1422 91),Z4692,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u37 Z2278 37),Z5592,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 Z3117 57),Z6745,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R u80 Z712 80),Z4120,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨Z1550,(R (R Z4827 u8 8) u72 72),Z1550,Z1550⟩,⟨Z2449,Z5854,Z2449,Z2449⟩,⟨Z3276,Z6908,Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3522,Z7137,(R u65 Z31 65)⟩,⟨(R u21 Z1099 21),Z4400,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u37 Z1879 37),Z5191,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R (R Z2777 u38 38) u53 53),Z6224,(R (R Z2777 u38 38) u53 53),(R (R Z2777 u38 38) u53 53)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3750,Z7338,(R (R Z324 u5 5) u8 8)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4582,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u34 Z2135 34),Z5436,(R u34 Z2135 34),(R u34 Z2135 34)⟩,⟨(R u121 Z2935 121),Z6513,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u108 Z606 108),(R (R Z4004 u8 8) u72 72),Z7770,(R u108 Z606 108)⟩,⟨Z1496,Z4730,Z1496,Z1496⟩,⟨Z2332,Z5685,Z2332,Z2332⟩,⟨Z3174,Z6771,Z3174,Z3174⟩⟩,⟨⟨(R u80 Z753 80),Z4174,(R u80 Z753 80),(R u80 Z753 80)⟩,⟨(R u91 Z1586 91),(R (R Z4849 u8 8) u72 72),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u108 (R u80 Z2474 80) 108),Z5956,(R u108 (R u80 Z2474 80) 108),(R u108 (R u80 Z2474 80) 108)⟩,⟨Z3299,(R (R Z6948 u18 18) u82 82),Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3579,Z7177,(R u1 Z89 1)⟩,⟨(R (R Z1146 u82 82) u85 85),Z4462,(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨(R u101 Z1904 101),Z5339,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2805,Z6269,Z2805,Z2805⟩⟩,⟨⟨Z459,Z3816,Z7389,Z459⟩,⟨(R u27 Z1363 27),Z4616,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u108 Z2201 108),Z5493,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u57 Z2952 57),Z6618,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z647,(R (R Z4040 u8 8) u72 72),Z7847,Z647⟩,⟨Z1513,(R (R Z4785 u8 8) u72 72),Z1513,Z1513⟩,⟨Z2367,Z5748,Z2367,Z2367⟩,⟨Z3200,Z6824,Z3200,Z3200⟩⟩,⟨⟨(R u80 Z813 80),Z4228,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u80 Z1640 80),(R (R Z4887 u8 8) u72 72),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u52 (R u34 Z2553 34) 52),Z6012,(R u52 (R u34 Z2553 34) 52),(R u52 (R u34 Z2553 34) 52)⟩,⟨Z3317,Z7003,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3637,Z7232,(R Z163 u8 8)⟩,⟨(R (R Z1200 u85 85) u119 119),Z4512,(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨(R u37 Z1973 37),Z5379,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u55 (R u52 Z2866 52) 55),(R (R Z6371 u18 18) u82 82),(R u55 (R u52 Z2866 52) 55),(R u55 (R u52 Z2866 52) 55)⟩⟩,⟨⟨Z507,Z3860,(R (R Z7533 u18 18) u82 82),Z507⟩,⟨(R u91 Z1389 91),Z4654,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2261 108),Z5550,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z6720,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z690,Z4082,Z690,Z690⟩,⟨Z1534,(R (R Z4803 u8 8) u72 72),Z1534,Z1534⟩,⟨Z2403,Z5783,Z2403,Z2403⟩,⟨(R Z3259 u119 119),Z6875,(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩,⟨⟨(R u91 Z964 91),Z4278,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u34 Z1726 34),Z4981,(R u34 Z1726 34),(R u34 Z1726 34)⟩,⟨(R Z2646 u119 119),Z6077,(R Z2646 u119 119),(R Z2646 u119 119)⟩,⟨Z3373,Z7041,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3443,(R (R Z7087 u18 18) u82 82),(R u65 Z19 65)⟩,⟨(R Z1040 u116 116),Z4352,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u52 Z1824 52),Z5117,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u52 Z2667 52),Z6159,(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3708,(R (R Z7308 u18 18) u82 82),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨Z1242,Z4554,Z1242,Z1242⟩,⟨(R Z2063 u72 72),Z5415,(R Z2063 u72 72),(R Z2063 u72 72)⟩,⟨(R Z2909 u119 119),Z6471,(R Z2909 u119 119),(R Z2909 u119 119)⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R (R Z3978 u8 8) u72 72),Z7662,(R (R Z588 u16 16) u44 44)⟩,⟨(R u91 Z1427 91),Z4704,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u37 Z2294 37),Z5597,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u121 Z3137 121),Z6752,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z716,Z4132,Z716,Z716⟩,⟨(R u27 Z1554 27),(R (R Z4834 u8 8) u72 72),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u108 Z2462 108),Z5864,(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨Z3280,Z6914,Z3280,Z3280⟩⟩⟩,⟨⟨⟨Z35,Z3546,Z7144,Z35⟩,⟨Z1109,Z4426,Z1109,Z1109⟩,⟨(R u101 Z1891 101),Z5317,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2781,(R (R Z6237 u18 18) u82 82),Z2781,Z2781⟩⟩,⟨⟨(R Z347 u72 72),Z3757,Z7350,(R Z347 u72 72)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4590,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2150,Z5450,Z2150,Z2150⟩,⟨(R u121 Z2939 121),Z6572,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u108 Z611 108),(R (R Z4012 u8 8) u72 72),Z7782,(R u108 Z611 108)⟩,⟨Z1501,(R (R Z4752 u8 8) u72 72),Z1501,Z1501⟩,⟨Z2341,Z5702,Z2341,Z2341⟩,⟨Z3181,Z6778,Z3181,Z3181⟩⟩,⟨⟨(R u80 Z758 80),Z4186,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u91 Z1596 91),(R (R Z4857 u8 8) u72 72),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u108 Z2478 108),Z5963,(R u108 Z2478 108),(R u108 Z2478 108)⟩,⟨Z3303,(R (R Z6954 u18 18) u82 82),Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3602,Z7185,(R u1 Z101 1)⟩,⟨(R u55 (R u21 Z1152 21) 55),Z4470,(R u55 (R u21 Z1152 21) 55),(R u55 (R u21 Z1152 21) 55)⟩,⟨(R u101 Z1939 101),Z5352,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u55 (R Z2827 u53 53) 55),Z6289,(R u55 (R Z2827 u53 53) 55),(R u55 (R Z2827 u53 53) 55)⟩⟩,⟨⟨Z475,Z3822,(R (R Z7504 u18 18) u82 82),Z475⟩,⟨(R u27 Z1372 27),Z4624,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2222,Z5500,Z2222,Z2222⟩,⟨(R u121 Z2973 121),Z6628,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z668,(R (R Z4048 u8 8) u72 72),Z668,Z668⟩,⟨Z1517,(R (R Z4791 u8 8) u72 72),Z1517,Z1517⟩,⟨Z2378,Z5752,Z2378,Z2378⟩,⟨Z3205,Z6848,Z3205,Z3205⟩⟩,⟨⟨(R u80 Z822 80),Z4242,(R u80 Z822 80),(R u80 Z822 80)⟩,⟨(R u80 Z1644 80),(R (R Z4891 u8 8) u72 72),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R (R (R Z2590 u82 82) u98 98) u116 116),Z6028,(R (R (R Z2590 u82 82) u98 98) u116 116),(R (R (R Z2590 u82 82) u98 98) u116 116)⟩,⟨Z3323,Z7010,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3644,Z7242,(R Z167 u8 8)⟩,⟨Z1206,Z4520,Z1206,Z1206⟩,⟨(R u101 Z1988 101),Z5393,(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨(R u52 Z2871 52),(R (R Z6380 u18 18) u82 82),(R u52 Z2871 52),(R u52 Z2871 52)⟩⟩,⟨⟨Z511,Z3866,(R (R Z7540 u18 18) u82 82),Z511⟩,⟨(R u91 Z1393 91),Z4662,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2265 108),Z5568,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6726,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u80 Z699 80),Z4094,(R u80 Z699 80),(R u80 Z699 80)⟩,⟨Z1538,(R (R Z4808 u8 8) u72 72),Z1538,Z1538⟩,⟨Z2418,Z5805,Z2418,Z2418⟩,⟨Z3264,(R (R Z6887 u18 18) u82 82),Z3264,Z3264⟩⟩,⟨⟨(R u91 Z973 91),Z4292,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R (R u34 (R Z1737 u33 33) 34) u38 38),Z5053,(R (R u34 (R Z1737 u33 33) 34) u38 38),(R (R u34 (R Z1737 u33 33) 34) u38 38)⟩,⟨(R u52 Z2651 52),Z6090,(R u52 Z2651 52),(R u52 Z2651 52)⟩,⟨Z3380,Z7047,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3449,(R (R Z7094 u18 18) u82 82),(R u65 Z23 65)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z4362,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u34 Z1831 34),Z5144,(R u34 Z1831 34),(R u34 Z1831 34)⟩,⟨(R u101 Z2734 101),Z6189,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R Z296 u72 72),Z3719,(R (R Z7314 u18 18) u82 82),(R Z296 u72 72)⟩,⟨(R Z1250 u72 72),Z4562,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u121 Z2093 121),Z5421,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2918 57),Z6481,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u80 Z592 80),(R (R Z3986 u8 8) u72 72),Z7679,(R u80 Z592 80)⟩,⟨Z1447,Z4714,Z1447,Z1447⟩,⟨(R u101 Z2310 101),Z5603,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z3144 121),Z6758,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z735,Z4144,Z735,Z735⟩,⟨(R u27 Z1565 27),(R (R Z4838 u8 8) u72 72),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u108 Z2466 108),Z5871,(R u108 Z2466 108),(R u108 Z2466 108)⟩,⟨Z3284,Z6921,Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3564,Z7151,(R u1 Z40 1)⟩,⟨Z1135,Z4438,Z1135,Z1135⟩,⟨(R u101 Z1895 101),Z5324,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2792,Z6248,Z2792,Z2792⟩⟩,⟨⟨Z352,Z3763,Z7367,Z352⟩,⟨(R Z1331 u18 18),Z4598,(R Z1331 u18 18),(R Z1331 u18 18)⟩,⟨Z2162,Z5467,Z2162,Z2162⟩,⟨(R u121 Z2943 121),Z6592,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z622,(R (R Z4022 u8 8) u72 72),Z7790,Z622⟩,⟨Z1505,(R (R Z4758 u8 8) u72 72),Z1505,Z1505⟩,⟨(R Z2350 u38 38),Z5715,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3188,(R (R Z6798 u18 18) u82 82),Z3188,Z3188⟩⟩,⟨⟨Z764,Z4202,Z764,Z764⟩,⟨Z1621,(R (R Z4863 u8 8) u72 72),Z1621,Z1621⟩,⟨(R u57 Z2490 57),Z5986,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3308,Z6974,Z3308,Z3308⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3614,(R (R Z7206 u18 18) u82 82),(R u65 Z118 65)⟩,⟨(R u55 Z1167 55),Z4480,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨(R u37 Z1959 37),Z5369,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u55 (R Z2832 u53 53) 55),(R (R Z6354 u18 18) u82 82),(R u55 (R Z2832 u53 53) 55),(R u55 (R Z2832 u53 53) 55)⟩⟩,⟨⟨Z484,Z3833,(R (R Z7511 u18 18) u82 82),Z484⟩,⟨(R u91 Z1380 91),Z4636,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2253 108),Z5521,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u121 Z2977 121),Z6670,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z676,Z4062,Z676,Z676⟩,⟨Z1521,(R (R Z4795 u8 8) u72 72),Z1521,Z1521⟩,⟨Z2382,Z5774,Z2382,Z2382⟩,⟨Z3209,Z6855,Z3209,Z3209⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z4252,(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨(R u80 Z1649 80),(R (R Z4901 u8 8) u72 72),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2594,(R (R Z6045 u18 18) u82 82),Z2594,Z2594⟩,⟨Z3337,Z7022,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3661,Z7262,(R Z188 u72 72)⟩,⟨Z1219,Z4530,Z1219,Z1219⟩,⟨Z2011,Z5401,Z2011,Z2011⟩,⟨Z2875,(R (R Z6391 u18 18) u82 82),Z2875,Z2875⟩⟩,⟨⟨(R u91 Z544 91),Z3875,(R (R Z7552 u18 18) u82 82),(R u91 Z544 91)⟩,⟨(R u27 Z1397 27),Z4670,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2269 108),Z5577,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R Z3075 u44 44),Z6732,(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨Z703,Z4102,Z703,Z703⟩,⟨Z1542,(R (R Z4815 u8 8) u72 72),Z1542,Z1542⟩,⟨Z2431,Z5839,Z2431,Z2431⟩,⟨Z3268,Z6893,Z3268,Z3268⟩⟩,⟨⟨(R u91 Z982 91),Z4308,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R Z1787 u33 33),Z5081,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u52 Z2655 52),(R (R Z6113 u18 18) u82 82),(R u52 Z2655 52),(R u52 Z2655 52)⟩,⟨Z3388,(R (R Z7054 u18 18) u82 82),Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3465,Z7113,(R u65 Z27 65)⟩,⟨(R (R u21 (R Z1068 u5 5) 21) u53 53),Z4390,(R (R u21 (R Z1068 u5 5) 21) u53 53),(R (R u21 (R Z1068 u5 5) 21) u53 53)⟩,⟨Z1851,Z5177,Z1851,Z1851⟩,⟨Z2766,Z6204,Z2766,Z2766⟩⟩,⟨⟨Z320,Z3745,Z7332,Z320⟩,⟨Z1254,Z4570,Z1254,Z1254⟩,⟨Z2112,Z5428,Z2112,Z2112⟩,⟨(R u121 Z2931 121),Z6498,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u80 Z602 80),(R (R Z3996 u8 8) u72 72),Z7700,(R u80 Z602 80)⟩,⟨Z1476,Z4722,Z1476,Z1476⟩,⟨(R u101 Z2317 101),Z5659,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3158,(R (R Z6765 u18 18) u82 82),Z3158,Z3158⟩⟩,⟨⟨(R Z747 u16 16),Z4160,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u27 Z1572 27),(R (R Z4844 u8 8) u72 72),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u80 Z2470 80),Z5918,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3294,Z6927,Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3572,Z7164,(R u65 Z63 65)⟩,⟨(R (R Z1142 u82 82) u85 85),Z4448,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨(R u101 Z1899 101),Z5335,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2801,Z6257,Z2801,Z2801⟩⟩,⟨⟨(R u65 Z437 65),Z3810,Z7376,(R u65 Z437 65)⟩,⟨(R Z1355 u82 82),Z4608,(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨(R Z2194 u44 44),Z5474,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u57 Z2947 57),Z6608,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z640 u5 5),(R (R Z4032 u8 8) u72 72),Z7807,(R Z640 u5 5)⟩,⟨Z1509,(R (R Z4765 u8 8) u72 72),Z1509,Z1509⟩,⟨(R Z2355 u38 38),Z5739,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3196,(R (R Z6805 u18 18) u82 82),Z3196,Z3196⟩⟩,⟨⟨(R u80 Z804 80),Z4216,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R Z1630 u16 16),(R (R Z4872 u8 8) u72 72),(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u121 Z2529 121),Z6005,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3313,Z6981,Z3313,Z3313⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3620,(R (R Z7212 u18 18) u82 82),(R u65 Z129 65)⟩,⟨(R (R Z1196 u85 85) u119 119),Z4500,(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨(R u37 Z1969 37),Z5375,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u55 Z2862 55),(R (R Z6366 u18 18) u82 82),(R u55 Z2862 55),(R u55 Z2862 55)⟩⟩,⟨⟨Z501,Z3841,(R (R Z7517 u18 18) u82 82),Z501⟩,⟨(R u91 Z1384 91),Z4646,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2257 108),Z5546,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u121 Z2981 121),Z6714,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z680,Z4072,Z680,Z680⟩,⟨Z1528,(R (R Z4799 u8 8) u72 72),Z1528,Z1528⟩,⟨Z2392,Z5778,Z2392,Z2392⟩,⟨Z3234,Z6862,Z3234,Z3234⟩⟩,⟨⟨Z936,Z4266,Z936,Z936⟩,⟨Z1654,Z4955,Z1654,Z1654⟩,⟨(R (R Z2641 u116 116) u119 119),Z6054,(R (R Z2641 u116 116) u119 119),(R (R Z2641 u116 116) u119 119)⟩,⟨Z3352,Z7030,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R Z192 u72 72),Z3668,Z7269,(R Z192 u72 72)⟩,⟨Z1228,Z4538,Z1228,Z1228⟩,⟨(R (R Z2035 u8 8) u38 38),Z5405,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨Z2879,Z6449,Z2879,Z2879⟩⟩,⟨⟨(R u91 Z555 91),Z3881,(R (R Z7560 u18 18) u82 82),(R u91 Z555 91)⟩,⟨(R u27 Z1401 27),Z4684,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2273 108),Z5587,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R Z3100 u116 116),Z6739,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R u80 Z708 80),Z4112,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1546,(R (R Z4823 u8 8) u72 72),Z1546,Z1546⟩,⟨Z2435,Z5847,Z2435,Z2435⟩,⟨Z3272,Z6901,Z3272,Z3272⟩⟩,⟨⟨Z1006,Z4322,Z1006,Z1006⟩,⟨Z1813,Z5090,Z1813,Z1813⟩,⟨(R u52 Z2659 52),Z6125,(R u52 Z2659 52),(R u52 Z2659 52)⟩,⟨Z3415,Z7060,Z3415,Z3415⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38538 ok38538)
