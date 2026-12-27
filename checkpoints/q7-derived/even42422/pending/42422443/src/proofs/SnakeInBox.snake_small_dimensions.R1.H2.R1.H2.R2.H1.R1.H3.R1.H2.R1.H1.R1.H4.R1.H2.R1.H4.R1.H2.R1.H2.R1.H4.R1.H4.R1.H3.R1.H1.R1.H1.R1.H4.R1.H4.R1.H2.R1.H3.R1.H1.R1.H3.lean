import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1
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
private def s45738 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3260709) (lf 90119) (lf 90119)) (node (lf 123705863938201) (lf 1080971125435793466) (lf 123705863938201) (lf 123705863938201)) (node (lf 106115557138605) (lf 1080966172667084858) (lf 106115557138605) (lf 106115557138605)) (node (lf 16175128805) (lf 8707709956493916209164) (lf 16175128805) (lf 16175128805))) (node (node (lf 221195) (lf 3424599) (lf 221195) (lf 221195)) (node (lf 128654538801314) (lf 756690508969213980) (lf 128654538801314) (lf 128654538801314)) (node (lf 565315) (lf 1112492471583473678) (lf 565315) (lf 565315)) (node (lf 132507192058031) (lf 129752707727386) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 5704458259) (lf 107214464483380) (lf 5704458259) (lf 5704458259)) (node (lf 62126769446953) (lf 1008922874427998292) (lf 62126769446953) (lf 62126769446953)) (node (lf 13758931085) (lf 891820490371940420) (lf 13758931085) (lf 13758931085)) (node (lf 8389566565) (lf 129756331606096) (lf 8389566565) (lf 8389566565))) (node (node (lf 2214830093) (lf 1144021518340046878) (lf 2214830093) (lf 2214830093)) (node (lf 2023575) (lf 1080949680529866780) (lf 2023575) (lf 2023575)) (node (lf 15034122392) (lf 8707556831907562078216) (lf 15034122392) (lf 15034122392)) (lf 17114833121))) (node (node (node (lf 1335443) (lf 3359031) (lf 1335443) (lf 1335443)) (node (lf 811043) (lf 123158389325896) (lf 811043) (lf 811043)) (node (lf 4362592303) (lf 1112477078017802248) (lf 4362592303) (lf 4362592303)) (node (lf 15906726115) (lf 8781713105571002810380) (lf 15906726115) (lf 15906726115))) (node (node (lf 9961593097067773902854) (lf 3178861) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 11879686285) (lf 1144001176435408926) (lf 11879686285) (lf 11879686285)) (node (lf 1026937276964839618) (lf 936833390257528858) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1657386792662171728) (lf 7674737335355692335136) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 84023517438318590189256710) (lf 878288798956634136) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 132503030833321) (lf 131951059992688) (lf 132503030833321) (lf 132503030833321)) (node (lf 16040714439) (lf 13289021510) (lf 16040714439) (lf 16040714439)) (lf 2089207)) (node (node (lf 18144022421519) (lf 107213658980392) (lf 18144022421519) (lf 18144022421519)) (node (lf 12953526441) (lf 8264916056523206393896) (lf 12953526441) (lf 12953526441)) (node (lf 8523571231) (lf 7231970428395444469768) (lf 8523571231) (lf 8523571231)) (lf 3195139))) (node (node (node (lf 4764917767) (lf 3506497) (lf 4764917767) (lf 4764917767)) (node (lf 1368103) (lf 1135024766928781398) (lf 1368103) (lf 1368103)) (node (lf 12819226783) (lf 16577003528) (lf 12819226783) (lf 12819226783)) (node (lf 13429788191944845590572) (lf 7305757407988951777294) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 114908697059469) (lf 3539315) (lf 114908697059469) (lf 114908697059469)) (node (lf 61026049777679) (lf 1026915282704957484) (lf 61026049777679) (lf 61026049777679)) (node (lf 1035945575395639430) (lf 936847139521822752) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16175177905) (lf 8781532981377116962864) (lf 16175177905) (lf 16175177905))) (node (node (lf 10330428900450345598984) (lf 878294296783290396) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1482931) (lf 7084306414808068325404) (lf 1482931) (lf 1482931)) (node (lf 8855446076609906966672) (lf 1112519963803762768) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 16980599003)) (node (node (lf 7010483411371519295630) (lf 107213927415852) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 16845856923) (lf 9371810772940340330536) (lf 16845856923) (lf 16845856923)) (node (lf 15504023779) (lf 130851011411976) (lf 15504023779) (lf 15504023779)) (lf 3260685))) (node (node (node (lf 1188989886728839174) (lf 3457353) (lf 1188989886728839174) (lf 1188989886728839174)) (node (lf 26940786663433) (lf 1144046259834699888) (lf 26940786663433) (lf 26940786663433)) (node (lf 106115691421857) (lf 891789700019830796) (lf 106115691421857) (lf 106115691421857)) (node (lf 62129856929895) (lf 8707583863400931000346) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 114910844690577) (lf 3359103) (lf 114910844690577) (lf 114910844690577)) (node (lf 16040452263) (lf 1026922979286351930) (lf 16040452263) (lf 16040452263)) (node (lf 12175328519692063621130) (lf 1112503468981616688) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 2007219) (lf 130854501072956) (lf 2007219) (lf 2007219))) (node (node (lf 102815008792731) (lf 878294296917508126) (lf 102815008792731) (lf 102815008792731)) (node (lf 516119) (lf 810733699665920028) (lf 516119) (lf 516119)) (node (lf 1761367) (lf 76974940848136) (lf 1761367) (lf 1761367)) (lf 139105067180221)) (node (node (lf 53330676293657) (lf 878307492533633076) (lf 53330676293657) (lf 53330676293657)) (node (lf 68723839311917) (lf 7084387488397454164012) (lf 68723839311917) (lf 68723839311917)) (node (lf 15906676933) (lf 6493974566855176880140) (lf 15906676933) (lf 15906676933)) (lf 3375385)))) (node (node (node (node (lf 286731) (lf 3424553) (lf 286731) (lf 286731)) (node (lf 106113677861009) (lf 107215269199936) (lf 106113677861009) (lf 106113677861009)) (node (lf 139101174472877) (lf 1080969471201968192) (lf 139101174472877) (lf 139101174472877)) (node (lf 16108011748) (lf 107761535320076) (lf 16108011748) (lf 16108011748))) (node (node (lf 1206988891270258698) (lf 3318163) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 1417261) (lf 864776900026302492) (lf 1417261) (lf 1417261)) (node (lf 1614019) (lf 1112497969141694478) (lf 1614019) (lf 1614019)) (node (lf 140203773255855) (lf 7305703374689027883040) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 5704491033) (lf 116561319952468) (lf 5704491033) (lf 5704491033)) (node (lf 11216124835161333678124) (lf 1008923973939626070) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 663631) (lf 1112503470323793988) (lf 663631) (lf 663631)) (lf 7852433461)) (node (node (lf 88521223397517) (lf 878304193193394216) (lf 88521223397517) (lf 88521223397517)) (node (lf 3825639465) (lf 9297915704756752678942) (lf 3825639465) (lf 3825639465)) (node (lf 745499) (lf 7231844327605877866504) (lf 745499) (lf 745499)) (lf 17114603713))) (node (node (node (lf 9463472261) (lf 3522871) (lf 9463472261) (lf 9463472261)) (node (lf 3557105699) (lf 13087211592) (lf 3557105699) (lf 3557105699)) (node (lf 4228341791) (lf 1112496869227397128) (lf 4228341791) (lf 4228341791)) (node (lf 16846282987) (lf 7231844330904412749838) (lf 16846282987) (lf 16846282987))) (node (node (lf 87420906365063) (lf 3342701) (lf 87420906365063) (lf 87420906365063)) (node (lf 15906218125) (lf 837761899331797032) (lf 15906218125) (lf 15906218125)) (node (lf 8412670172895966150788) (lf 12013748250) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16175194349) (lf 114359947362336) (lf 16175194349) (lf 16175194349))) (node (node (lf 10671546515) (lf 878304192119652376) (lf 10671546515) (lf 10671546515)) (node (lf 132503030800529) (lf 6641602569237720039448) (lf 132503030800529) (lf 132503030800529)) (node (lf 53331750412361) (lf 1112518863621029958) (lf 53331750412361) (lf 53331750412361)) (lf 1693419988264583224)) (node (node (lf 34636696870927) (lf 878300894926897196) (lf 34636696870927) (lf 34636696870927)) (node (lf 1531963) (lf 810740296735686696) (lf 1531963) (lf 1531963)) (node (lf 12913288357932333383710) (lf 7305793433487435923464) (lf 12913288357932333383710) (lf 12913288357932333383710)) (lf 3514795))) (node (node (node (lf 13355786375) (lf 3195205) (lf 13355786375) (lf 13355786375)) (node (lf 11342766243) (lf 123158389522528) (lf 11342766243) (lf 11342766243)) (node (lf 1581121) (lf 1071955126732570632) (lf 1581121) (lf 1581121)) (node (lf 139104396091565) (lf 107761669537806) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 97317584773263) (lf 3424633) (lf 97317584773263) (lf 97317584773263)) (node (lf 11142328850567662002190) (lf 1135001673762045996) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 44535120453641) (lf 12013797408) (lf 44535120453641) (lf 44535120453641)) (node (lf 1974481) (lf 8781541988576371720240) (lf 1974481) (lf 1974481))) (node (node (lf 101715631349897) (lf 878304192388087836) (lf 101715631349897) (lf 101715631349897)) (node (lf 1482805) (lf 9297915703657241051164) (lf 1482805) (lf 1482805)) (node (lf 14430150867) (lf 16577822828) (lf 14430150867) (lf 14430150867)) (lf 17114816699)) (node (node (lf 855771900802154638) (lf 878304193596047406) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 35738222026797) (lf 9372080988917983051816) (lf 35738222026797) (lf 35738222026797)) (node (lf 59930162520133) (lf 6936615359831718608908) (lf 59930162520133) (lf 59930162520133)) (lf 3211535))) (node (node (node (lf 84122371432581) (lf 3195211) (lf 84122371432581) (lf 84122371432581)) (node (lf 10920724719606218145800) (lf 702645114417414168) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 12953575585) (lf 936825696293617676) (lf 12953575585) (lf 12953575585)) (node (lf 62129856897071) (lf 8707655920994969059354) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 7674638256168252850316) (lf 3473791) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 131403384938639) (lf 1026926277821235264) (lf 131403384938639) (lf 131403384938639)) (node (lf 1925325) (lf 16577331248) (lf 1925325) (lf 1925325)) (node (lf 2056419) (lf 114362363281476) (lf 2056419) (lf 2056419))) (node (node (lf 837756402579759250) (lf 878304192522305566) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1564857) (lf 9297969746852769595420) (lf 1564857) (lf 1564857)) (node (lf 14430036119) (lf 5903597689503081414664) (lf 14430036119) (lf 14430036119)) (lf 139104664527037)) (node (node (lf 10625756967207516225564) (lf 1026927929504596020) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 95507501207548606221221916) (lf 1080958476085690412) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 1892455) (lf 7674566187574735667212) (lf 1892455) (lf 1892455)) (lf 3162395)))) (node (node (node (node (lf 9518817198302440800262) (lf 3440943) (lf 9518817198302440800262) (lf 9518817198302440800262)) (node (lf 7084274890716363292816) (lf 1026927930309902400) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 139100905971869) (lf 1135039055815114824) (lf 139100905971869) (lf 139100905971869)) (node (lf 16108011688) (lf 108861046964236) (lf 16108011688) (lf 16108011688))) (node (node (lf 95118293049477) (lf 3228003) (lf 95118293049477) (lf 95118293049477)) (node (lf 33538393350157) (lf 1026906486611935260) (lf 33538393350157) (lf 33538393350157)) (node (lf 1613893) (lf 16577052686) (lf 1613893) (lf 1613893)) (node (lf 9372026984762365821102) (lf 8781442900588476366880) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 1243039678521868306) (lf 126456924602470) (lf 1243039678521868306) (lf 1243039678521868306)) (node (lf 106114751783085) (lf 1026943870007279712) (lf 106114751783085) (lf 106114751783085)) (node (lf 7449731143) (lf 16577495108) (lf 7449731143) (lf 7449731143)) (lf 16443547861)) (node (node (lf 87971467575436) (lf 107213658587176) (lf 87971467575436) (lf 87971467575436)) (node (lf 4362543129) (lf 8855247890182446678046) (lf 4362543129) (lf 4362543129)) (node (lf 6510305367) (lf 8707583853505326350344) (lf 6510305367) (lf 6510305367)) (lf 16175079617))) (node (node (node (lf 1105927) (lf 3522875) (lf 1105927) (lf 1105927)) (node (lf 3557138473) (lf 1026937276360065108) (lf 3557138473) (lf 3557138473)) (node (lf 8523341855) (lf 1112497968739041288) (lf 8523341855) (lf 8523341855)) (node (lf 1941613) (lf 8707583856803861233678) (lf 1941613) (lf 1941613))) (node (node (lf 783713206245908614) (lf 3309935) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 130304812884109) (lf 1080956279210246184) (lf 130304812884109) (lf 130304812884109)) (node (lf 56630151012359) (lf 1071955127940530202) (lf 56630151012359) (lf 56630151012359)) (node (lf 1974511) (lf 130852622024736) (lf 1974511) (lf 1974511))) (node (node (lf 14429642887) (lf 963877532842246168) (lf 14429642887) (lf 14429642887)) (node (lf 8855234388183685070992) (lf 1080947481506611224) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1513271052884099144) (lf 13960110160) (lf 1513271052884099144) (lf 1513271052884099144)) (lf 8389615723)) (node (node (lf 4228112399) (lf 954870334929666092) (lf 4228112399) (lf 4228112399)) (node (lf 11585104751532957909018) (lf 9297969753449839362088) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6510223393) (lf 8781532959386884407304) (lf 6510223393) (lf 6510223393)) (lf 3211529))) (node (node (node (lf 13355901063) (lf 3342661) (lf 13355901063) (lf 13355901063)) (node (lf 11745419427) (lf 1080989267981631588) (lf 11745419427) (lf 11745419427)) (node (lf 35738221944865) (lf 806232303625043980) (lf 35738221944865) (lf 35738221944865)) (node (lf 139104127393965) (lf 8781541969884674048014) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 97316510998665) (lf 3539321) (lf 97316510998665) (lf 97316510998665)) (node (lf 11879702671) (lf 864790094165835828) (lf 11879702671) (lf 11879702671)) (node (lf 1477224663142154248) (lf 1112518861070893088) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 1007733) (lf 129754184122416) (lf 1007733) (lf 1007733))) (node (node (lf 828750302635278472) (lf 963877533110681628) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 103366442524850) (lf 7822194192156302082076) (lf 103366442524850) (lf 103366442524850)) (node (lf 8043744303020015894674) (lf 16577839214) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 68727329366077)) (node (node (lf 35736342749213) (lf 963877534318641198) (lf 35736342749213) (lf 35736342749213)) (node (lf 33539064504349) (lf 6862999537914772619308) (lf 33539064504349) (lf 33539064504349)) (node (lf 7852630117) (lf 78074720927756) (lf 7852630117) (lf 7852630117)) (lf 3326223))) (node (node (node (lf 6198790635083801870468) (lf 3211601) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 101716705222793) (lf 837753103238774808) (lf 101716705222793) (lf 101716705222793)) (node (lf 12953559217) (lf 9396215820) (lf 12953559217) (lf 12953559217)) (node (lf 69826438291503) (lf 8781532969282489057306) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 188435) (lf 107214463729675) (lf 188435) (lf 188435)) (node (lf 26941189365801) (lf 1144019868133081152) (lf 26941189365801) (lf 26941189365801)) (node (lf 1794243) (lf 882808893070671932) (lf 1794243) (lf 1794243)) (node (lf 1859763) (lf 130855037943876) (lf 1859763) (lf 1859763))) (node (node (lf 981886983952621714) (lf 963877533244899358) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1564851) (lf 8412580074508629049372) (lf 1564851) (lf 1564851)) (node (lf 14430150809) (lf 78074452492296) (lf 14430150809) (lf 14430150809)) (lf 8523735103)) (node (node (lf 106113677910173) (lf 107214464286772) (lf 106113677910173) (lf 106113677910173)) (node (lf 106115557187765) (lf 864786790799114286) (lf 106115557187765) (lf 106115557187765)) (node (lf 13208400242012120989734) (lf 7231916387398939181068) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3326235)))) (node (node (node (node (lf 1597573) (lf 3244337) (lf 1597573) (lf 1597573)) (node (lf 8265006124671624741008) (lf 1135014321366990912) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 9298023808194401697948) (lf 806221308240166920) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 7315742819) (lf 8707800028486463782924) (lf 7315742819) (lf 7315742819))) (node (node (lf 918828891648401540) (lf 3408231) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 7315365933) (lf 963857191340261406) (lf 7315365933) (lf 7315365933)) (node (lf 11953940565910847266882) (lf 846775146571595802) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 62129856946257) (lf 7674728328156437577760) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1237015) (lf 13087408248) (lf 1237015) (lf 1237015)) (node (lf 106114751783057) (lf 125353990226020) (lf 106114751783057) (lf 106114751783057)) (node (lf 7449731087) (lf 1112519962998456388) (lf 7449731087) (lf 7449731087)) (lf 991351)) (node (node (lf 103364831715468) (lf 1026927928699289640) (lf 103364831715468) (lf 103364831715468)) (node (lf 8120639513) (lf 6420241649148895789096) (lf 8120639513) (lf 8120639513)) (node (lf 6510272543) (lf 7674638242969750470664) (lf 6510272543) (lf 6510272543)) (lf 1144052859925168320))) (node (node (node (lf 4764803079) (lf 3350935) (lf 4764803079) (lf 4764803079)) (node (lf 1315079681447624738) (lf 1144030866671910996) (lf 1315079681447624738) (lf 1315079681447624738)) (node (lf 17114341567) (lf 1112503466297262088) (lf 17114341567) (lf 17114341567)) (node (lf 68726792429613) (lf 96766553096206) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 927837191354310790) (lf 3457393) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 61026184060967) (lf 837764098355052588) (lf 61026184060967) (lf 61026184060967)) (node (lf 98531217821735768159698950) (lf 882793495881351200) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16175194289) (lf 7305793455477668479024) (lf 16175194289) (lf 16175194289))) (node (node (lf 1677910025) (lf 107212585238552) (lf 1677910025) (lf 1677910025)) (node (lf 434227) (lf 9371657643955939688476) (lf 434227) (lf 434227)) (node (lf 123709085556881) (lf 1062963873282097232) (lf 123709085556881) (lf 123709085556881)) (lf 8523833403)) (node (node (lf 88521357582479) (lf 1035935128222482476) (lf 88521357582479) (lf 88521357582479)) (node (lf 16845873339) (lf 9297996775047603634216) (lf 16845873339) (lf 16845873339)) (node (lf 1843361) (lf 114358336749576) (lf 1843361) (lf 1843361)) (lf 3326217))) (node (node (node (lf 22541666164743) (lf 3342663) (lf 22541666164743) (lf 22541666164743)) (node (lf 8486285992611741450374) (lf 126456924405862) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 11806208975238779502624) (lf 882803942651101196) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 9298240007368015970476) (lf 129751902421006) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 114910844559501) (lf 3391869) (lf 114910844559501) (lf 114910844559501)) (node (lf 105015240155279) (lf 1080962876280012852) (lf 105015240155279) (lf 105015240155279)) (node (lf 647179) (lf 891811144321777712) (lf 647179) (lf 647179)) (node (lf 2023669) (lf 108864268189756) (lf 2023669) (lf 2023669))) (node (node (lf 85232590831888008332066826) (lf 1080971123422527516) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 134153036538034) (lf 9371720694350722990108) (lf 134153036538034) (lf 134153036538034)) (node (lf 1531287650685304900) (lf 5903588682303826657288) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 1711436586065690684)) (node (node (lf 53330676293663) (lf 1080971124630487086) (lf 53330676293663) (lf 53330676293663)) (node (lf 35738221977645) (lf 8412526040109193527340) (lf 35738221977645) (lf 35738221977645)) (node (lf 15906676963) (lf 6936669403027247153164) (lf 15906676963) (lf 15906676963)) (lf 3277077))) (node (node (node (lf 756688309946753158) (lf 3342673) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 828759099802173576) (lf 1080947483117223960) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 12953526433) (lf 806229005224329230) (lf 12953526433) (lf 12953526433)) (node (lf 110620845065368920025317422) (lf 8781541976481743814682) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10403111059) (lf 107212988088350) (lf 10403111059) (lf 10403111059)) (node (lf 62126769446959) (lf 131951059927112) (lf 62126769446959) (lf 62126769446959)) (node (lf 14027432133) (lf 16577429564) (lf 14027432133) (lf 14027432133)) (node (lf 8389599349) (lf 8781587036667273412678) (lf 8389599349) (lf 8389599349))) (node (node (lf 33537319477275) (lf 1080950779504255006) (lf 33537319477275) (lf 33537319477275)) (node (lf 1564823) (lf 1144000075715379228) (lf 1564823) (lf 1564823)) (node (lf 123159665344664) (lf 7231817306008113594376) (lf 123159665344664) (lf 123159665344664)) (lf 17114718399)) (node (node (lf 106113677910161) (lf 107214866546746) (lf 106113677910161) (lf 106113677910161)) (node (lf 103916399665309) (lf 8855446060660679245876) (lf 103916399665309) (lf 103916399665309)) (node (lf 16040911015) (lf 8707655913298387664908) (lf 16040911015) (lf 16040911015)) (lf 3326241))))) (node (node (node (node (node (lf 155655) (lf 3309861) (lf 155655) (lf 155655)) (node (lf 106113677893777) (lf 107214866939962) (lf 106113677893777) (lf 106113677893777)) (node (lf 106115557138589) (lf 8855464078357723643962) (lf 106115557138589) (lf 106115557138589)) (node (lf 15504023721) (lf 8781496932788888633356) (lf 15504023721) (lf 15504023721))) (node (node (lf 1155085) (lf 3539287) (lf 1155085) (lf 1155085)) (node (lf 128655344124076) (lf 774704907478728732) (lf 128655344124076) (lf 128655344124076)) (node (lf 581699) (lf 882803942785318926) (lf 581699) (lf 581699)) (node (lf 140203907735727) (lf 130852219371546) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 5704491027) (lf 107214867136570) (lf 5704491027) (lf 5704491027)) (node (lf 11215908654132681343016) (lf 1026937272937513044) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 15906480269) (lf 891820486345408580) (lf 15906480269) (lf 15906480269)) (node (lf 8389566549) (lf 130855843250256) (lf 8389566549) (lf 8389566549))) (node (node (lf 4093911069) (lf 878296496611885096) (lf 4093911069) (lf 4093911069)) (node (lf 9076653869361316282518) (lf 6346436652957855711262) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1794139) (lf 8781343808202534502408) (lf 1794139) (lf 1794139)) (lf 17114833089))) (node (node (node (lf 1597587) (lf 3408183) (lf 1597587) (lf 1597587)) (node (lf 1368227) (lf 125357412614216) (lf 1368227) (lf 1368227)) (node (lf 4362592287) (lf 806241099449761800) (lf 4362592287) (lf 4362592287)) (node (lf 16846266603) (lf 84671925010446) (lf 16846266603) (lf 16846266603))) (node (node (lf 9961593105863866925062) (lf 3195245) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 15906250925) (lf 774711504548495400) (lf 15906250925) (lf 15906250925)) (node (lf 954875284410613892) (lf 936847139119169562) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1657386792662171696) (lf 108862389141536) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 10671562903) (lf 878296495538143256) (lf 10671562903) (lf 10671562903)) (node (lf 106114751766673) (lf 1135039057157390448) (lf 106114751766673) (lf 106114751766673)) (node (lf 13893165199) (lf 13288529990) (lf 13893165199) (lf 13893165199)) (lf 2023655)) (node (node (lf 2214846487) (lf 1135014319756378152) (lf 2214846487) (lf 2214846487)) (node (lf 12953526425) (lf 8855211866882985787432) (lf 12953526425) (lf 12953526425)) (node (lf 8523538463) (lf 7305757404690416893960) (lf 8523538463) (lf 8523538463)) (lf 3227907))) (node (node (node (lf 9597689991) (lf 3522881) (lf 9597689991) (lf 9597689991)) (node (lf 3154452519) (lf 1026943873429831776) (lf 3154452519) (lf 3154452519)) (node (lf 17114325167) (lf 1062924286098300936) (lf 17114325167) (lf 17114325167)) (node (lf 13429788193594314358828) (lf 103363622961166) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 88520417992841) (lf 3252619) (lf 88520417992841) (lf 88520417992841)) (node (lf 61027123585039) (lf 1035922481959714860) (lf 61027123585039) (lf 61027123585039)) (node (lf 8486466157489704943750) (lf 936836691409895456) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175177937) (lf 7674737344151785357360) (lf 16175177937) (lf 16175177937))) (node (node (lf 88520954929289) (lf 878296495806578716) (lf 88520954929289) (lf 88520954929289)) (node (lf 1532083) (lf 756690504137375772) (lf 1532083) (lf 1532083)) (node (lf 1080987069898670224) (lf 15838576691) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 16980598971)) (node (node (lf 720663361889681550) (lf 1135014320024813612) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 9224227824150620029082) (lf 9298167911833444024360) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15504007331) (lf 8781713103371979554824) (lf 15504007331) (lf 15504007331)) (lf 3293453))) (node (node (node (lf 1188989886728962057) (lf 3490121) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 3825606697) (lf 138551552344184) (lf 3825606697) (lf 3825606697)) (node (lf 12953575613) (lf 1112497969007476748) (lf 12953575613) (lf 12953575613)) (node (lf 69826572574827) (lf 7305703371390492999706) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 6493974569610265067656) (lf 3383707) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 12819226767) (lf 1035930178541109306) (lf 12819226767) (lf 12819226767)) (node (lf 1695949) (lf 11811577904) (lf 1695949) (lf 1695949)) (node (lf 2056439) (lf 7674737355146901635140) (lf 2056439) (lf 2056439))) (node (node (lf 120407194837147) (lf 878296495940796446) (lf 120407194837147) (lf 120407194837147)) (node (lf 319511) (lf 8412526031313100505116) (lf 319511) (lf 319511)) (node (lf 5839052823) (lf 8707493781512778776584) (lf 5839052823) (lf 5839052823)) (lf 16980549869)) (node (node (lf 10625612834976808796184) (lf 107214463893556) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 68723839311901) (lf 9297996777246626889772) (lf 68723839311901) (lf 68723839311901)) (node (lf 16443547845) (lf 6936696424625011425292) (lf 16443547845) (lf 16443547845)) (lf 3424537)))) (node (node (node (node (lf 286739) (lf 3457321) (lf 286739) (lf 286739)) (node (lf 123705863905425) (lf 954870336271843392) (lf 123705863905425) (lf 123705863905425)) (node (lf 139101174472861) (lf 1080969471739166784) (lf 139101174472861) (lf 139101174472861)) (node (lf 131956832239784) (lf 8707745985290935238668) (lf 131956832239784) (lf 131956832239784))) (node (node (lf 1206988891270258698) (lf 3342687) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 4094042157) (lf 85771571232796) (lf 4094042157) (lf 4094042157)) (node (lf 1630403) (lf 936847138313863182) (lf 1630403) (lf 1630403)) (node (lf 9372026984762366017742) (lf 7674638256163890004000) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 5704687641) (lf 117660831580246) (lf 5704687641) (lf 5704687641)) (node (lf 11216124835161333678120) (lf 1026938372449140822) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 7449747535) (lf 13153894451) (lf 7449747535) (lf 7449747535)) (lf 16980549861)) (node (node (lf 103914654638235) (lf 864783491727163403) (lf 103914654638235) (lf 103914654638235)) (node (lf 3825639449) (lf 6420241643651337650206) (lf 3825639449) (lf 3825639449)) (node (lf 14698569883) (lf 7305631303900850290696) (lf 14698569883) (lf 14698569883)) (lf 16980517089))) (node (node (node (lf 13221568645) (lf 3359035) (lf 13221568645) (lf 13221568645)) (node (lf 6778331171) (lf 138551552344136) (lf 6778331171) (lf 6778331171)) (node (lf 8523341883) (lf 891787497708085256) (lf 8523341883) (lf 8523341883)) (node (lf 1958123) (lf 7305631307199385174030) (lf 1958123) (lf 1958123))) (node (node (lf 96216999387271) (lf 3162479) (lf 96216999387271) (lf 96216999387271)) (node (lf 103915728511117) (lf 864783497096069160) (lf 103915728511117) (lf 103915728511117)) (node (lf 1630279) (lf 10335739930) (lf 1630279) (lf 1630279)) (node (lf 16175194349) (lf 8707800039481580060704) (lf 16175194349) (lf 16175194349))) (node (node (lf 14429642899) (lf 878307490654584856) (lf 14429642899) (lf 14429642899)) (node (lf 132504104607889) (lf 810731500642664472) (lf 132504104607889) (lf 132504104607889)) (node (lf 62128917192777) (lf 1071965574978715718) (lf 62128917192777) (lf 62128917192777)) (lf 206716307161144)) (node (node (lf 2080595983) (lf 878304193461829676) (lf 2080595983) (lf 2080595983)) (node (lf 11584834534455804051482) (lf 8264952085320225423400) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 12913288357932064948254) (lf 7674728314962298044424) (lf 12913288357932064948254) (lf 12913288357932064948254)) (lf 3547567))) (node (node (node (lf 10134610055) (lf 3227973) (lf 10134610055) (lf 10134610055)) (node (lf 11745435815) (lf 1135030264486920288) (lf 11745435815) (lf 11745435815)) (node (lf 35738356162593) (lf 1071931486091722760) (lf 35738356162593) (lf 35738356162593)) (node (lf 139104127590605) (lf 8781532962685419290638) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 114909770817679) (lf 3449251) (lf 114909770817679) (lf 114909770817679)) (node (lf 11142328850567594819598) (lf 1144008873016803372) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 44535120437257) (lf 10738393120) (lf 44535120437257) (lf 44535120437257)) (node (lf 1974449) (lf 114361021104176) (lf 1974449) (lf 1974449))) (node (node (lf 10805780617) (lf 878307490923020316) (lf 10805780617) (lf 10805780617)) (node (lf 4094107701) (lf 6641602571436743295004) (lf 4094107701) (lf 4094107701)) (node (lf 14698586323) (lf 15972810803) (lf 14698586323) (lf 14698586323)) (lf 16846119099)) (node (node (lf 855771350710796430) (lf 878307492130979886) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 35738222026781) (lf 6641611587432091074604) (lf 35738222026781) (lf 35738222026781)) (node (lf 7315693667) (lf 7231763265011608305676) (lf 7315693667) (lf 7315693667)) (lf 3244303))) (node (node (node (lf 92918464454789) (lf 3293515) (lf 92918464454789) (lf 92918464454789)) (node (lf 97318121824393) (lf 711652313672171544) (lf 97318121824393) (lf 97318121824393)) (node (lf 106115557171361) (lf 1112503466565697548) (lf 106115557171361) (lf 106115557171361)) (node (lf 69826572574767) (lf 103364428267546) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 7674638256168252850312) (lf 3539327) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 131404458745999) (lf 1035933477075992640) (lf 131404458745999) (lf 131404458745999)) (node (lf 1695939) (lf 1062947930162167856) (lf 1695939) (lf 1695939)) (node (lf 2056403) (lf 8707800059272789360708) (lf 2056403) (lf 2056403))) (node (node (lf 981871590655615122) (lf 878307491057238046) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1515687) (lf 9371756723147742019612) (lf 1515687) (lf 1515687)) (node (lf 118211661586583) (lf 7231763262812585050120) (lf 118211661586583) (lf 118211661586583)) (lf 1139548161054703804)) (node (node (lf 10625756967207516225560) (lf 1035935128759353396) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 95509714830349899919622172) (lf 94566053642284) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 13208400242012121219142) (lf 87970325725196) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3195163)))) (node (node (node (node (lf 1106053) (lf 3522863) (lf 1106053) (lf 1106053)) (node (lf 8264866511433774596240) (lf 1035935129564659776) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 139100905906333) (lf 8855464099248444571744) (lf 139100905906333) (lf 139100905906333)) (node (lf 16107995304) (lf 8707754992490189996044) (lf 16107995304) (lf 16107995304))) (node (node (lf 112711552966797) (lf 3342691) (lf 112711552966797) (lf 112711552966797)) (node (lf 59927477755949) (lf 1080949682140479516) (lf 59927477755949) (lf 59927477755949)) (node (lf 55531042054213) (lf 1062947927880466446) (lf 55531042054213) (lf 55531042054213)) (node (lf 9372026984762097385646) (lf 103364830920736) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1243039680132481042) (lf 131951059927107) (lf 1243039680132481042) (lf 1243039680132481042)) (node (lf 106114751783081) (lf 1080987065535823968) (lf 106114751783081) (lf 106114751783081)) (node (lf 5302181903) (lf 1062957276212330564) (lf 5302181903) (lf 5302181903)) (lf 16443547829)) (node (node (lf 103364831715482) (lf 954870334661230632) (lf 103364831715482) (lf 103364831715482)) (node (lf 8120705081) (lf 8855401012569777553438) (lf 8120705081) (lf 8120705081)) (node (lf 8523620443) (lf 8781370829800298774536) (lf 8523620443) (lf 8523620443)) (lf 139654890127584))) (node (node (node (lf 1006706695) (lf 3195197) (lf 1006706695) (lf 1006706695)) (node (lf 6778363945) (lf 1080980471888609364) (lf 6778363945) (lf 6778363945)) (node (lf 12953575611) (lf 936823494652878856) (lf 12953575611) (lf 12953575611)) (node (lf 68727060930661) (lf 8781370833098833657870) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 927828394321764486) (lf 3342703) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 1062952877965025420) (lf 92368641392680) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 98531217821735768226848834) (lf 1112519960179884058) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16175194321) (lf 8781713116566119088160) (lf 16175194321) (lf 16175194321))) (node (node (lf 7895918115861830975622) (lf 1008913529116033048) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8855301943827497320592) (lf 6641539521041959993372) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1513271053890756686) (lf 13959618640) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 8389615707)) (node (node (lf 88521357615255) (lf 963877534184423468) (lf 88521357615255) (lf 88521357615255)) (node (lf 12819341499) (lf 9371756729744811786280) (lf 12819341499) (lf 12819341499)) (node (lf 193520556703776) (lf 108860778528776) (lf 193520556703776) (lf 193520556703776)) (lf 3227913))) (node (node (node (lf 13356032135) (lf 3162439) (lf 13356032135) (lf 13356032135)) (node (lf 15503515811) (lf 125357412778084) (lf 15503515811) (lf 15503515811)) (node (lf 35737953509409) (lf 806241099718197260) (lf 35737953509409) (lf 35737953509409)) (node (lf 9298240007368016167116) (lf 114358739402766) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 114908697043081) (lf 3187075) (lf 114908697043081) (lf 114908697043081)) (node (lf 16040468655) (lf 98965710766132) (lf 16040468655) (lf 16040468655)) (node (lf 1477224663142137864) (lf 1071955128343183392) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 1007715) (lf 130853695766576) (lf 1007715) (lf 1007715))) (node (node (lf 1269787) (lf 1008913529384468508) (lf 1269787) (lf 1269787)) (node (lf 1098981675520925874) (lf 8855211860285916020764) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 1744981) (lf 1071986465699643500) (lf 1744981) (lf 1744981)) (lf 1711436586065756268)) (node (node (lf 53328528793629) (lf 1008913530592428078) (lf 53328528793629) (lf 53328528793629)) (node (lf 68723570860085) (lf 7084360466799689891884) (lf 68723570860085) (lf 68723570860085)) (node (lf 7315693637) (lf 8707502790911056789516) (lf 7315693637) (lf 7315693637)) (lf 3178773))) (node (node (node (lf 684626317392527492) (lf 3244369) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 12416589993) (lf 864774701003046936) (lf 12416589993) (lf 12416589993)) (node (lf 12953559201) (lf 16577036300) (lf 12953559201) (lf 12953559201)) (node (lf 69826438094895) (lf 7674737332057157451802) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 221203) (lf 125357412614155) (lf 221203) (lf 221203)) (node (lf 62125695688749) (lf 123154966773832) (lf 62125695688749) (lf 62125695688749)) (node (lf 1925315) (lf 891816092325429308) (lf 1925315) (lf 1925315)) (node (lf 1728691) (lf 8781713136357328388164) (lf 1728691) (lf 1728691))) (node (node (lf 1286173) (lf 1008913529518686238) (lf 1286173) (lf 1286173)) (node (lf 1466535) (lf 8855301932278463594524) (lf 1466535) (lf 1466535)) (node (lf 15101255833) (lf 8707502788712033533960) (lf 15101255833) (lf 15101255833)) (lf 14093884496544902529086)) (node (node (lf 88521357598865) (lf 1135014320561684532) (lf 88521357598865) (lf 88521357598865)) (node (lf 106115557187757) (lf 1026916380605972526) (lf 106115557187757) (lf 106115557187757)) (node (lf 16040911075) (lf 7305703363693911605260) (lf 16040911075) (lf 16040911075)) (lf 3178785)))) (node (node (node (node (lf 1204359) (lf 3260721) (lf 1204359) (lf 1204359)) (node (lf 8265006124671490523280) (lf 1144021520621748288) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 9298023808194401632412) (lf 806222407751811080) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 8255283307) (lf 8781587004781436207116) (lf 8255283307) (lf 8255283307))) (node (node (lf 918828892453732493) (lf 3424615) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 7315234829) (lf 1008893187614048286) (lf 7315234829) (lf 7315234829)) (node (lf 1459221260487139394) (lf 882803943590625306) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 62129856946225) (lf 107762877497376) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 2080579607) (lf 138551552508028) (lf 2080579607) (lf 2080579607)) (node (lf 132503030849681) (lf 1135032460087623780) (lf 132503030849681) (lf 132503030849681)) (node (lf 14027448519) (lf 936857586157355078) (lf 14027448519) (lf 14027448519)) (lf 1040503)) (node (node (lf 1302559) (lf 1080971124227833896) (lf 1302559) (lf 1302559)) (node (lf 12953526453) (lf 6641602578033813061672) (lf 12953526453) (lf 12953526453)) (node (lf 8523620383) (lf 96766150443016) (lf 8523620383) (lf 8523620383)) (lf 139654084690112))) (node (node (node (lf 1543626759) (lf 3375425) (lf 1543626759) (lf 1543626759)) (node (lf 1315106069726691362) (lf 1008923977362178134) (lf 1315106069726691362) (lf 1315106069726691362)) (node (lf 12819325103) (lf 9127223304) (lf 12819325103) (lf 12819325103)) (node (lf 13429788193594314408036) (lf 8707655914397899292686) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 79724190736521) (lf 3482023) (lf 79724190736521) (lf 79724190736521)) (node (lf 34637904994319) (lf 864785696119324716) (lf 34637904994319) (lf 34637904994319)) (node (lf 1035945575865442498) (lf 1112496870838009888) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 132507191877809) (lf 7674728336952530599984) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 2214797321) (lf 1135014318682636312) (lf 2214797321) (lf 2214797321)) (node (lf 483379) (lf 6346436651858344083484) (lf 483379) (lf 483379)) (node (lf 1080987069898670284) (lf 1062963869255565392) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 8255266875)) (node (node (lf 105014166282383) (lf 1080958476085461003) (lf 105014166282383) (lf 105014166282383)) (node (lf 138001394393243) (lf 9371783751342576058408) (lf 138001394393243) (lf 138001394393243)) (node (lf 15101206689) (lf 8707800026287440527368) (lf 15101206689) (lf 15101206689)) (lf 3178765))) (node (node (node (lf 40134926082057) (lf 3375433) (lf 40134926082057) (lf 40134926082057)) (node (lf 1384489) (lf 1135033563021803622) (lf 1384489) (lf 1384489)) (node (lf 11806208975238511067168) (lf 1112496869495832588) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 9298226494919463764140) (lf 130851414065166) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 97317584773257) (lf 3416479) (lf 97317584773257) (lf 97317584773257)) (node (lf 131404458762415) (lf 98965711159348) (lf 131404458762415) (lf 131404458762415)) (node (lf 745539) (lf 1112497971423395888) (lf 745539) (lf 745539)) (node (lf 2056437) (lf 8781541995173441486908) (lf 2056437) (lf 2056437))) (node (node (lf 85232590957989897477251082) (lf 107212853674012) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 516153) (lf 6641611578635998052380) (lf 516153) (lf 516153)) (node (lf 14295916741) (lf 6493884492663606050824) (lf 14295916741) (lf 14295916741)) (lf 1711436585663037500)) (node (node (lf 35736342732825) (lf 107214061633582) (lf 35736342732825) (lf 35736342732825)) (node (lf 35738221977629) (lf 8855247897879028072492) (lf 35738221977629) (lf 35738221977629)) (node (lf 15369789637) (lf 7674539165976971395084) (lf 15369789637) (lf 15369789637)) (lf 3293461))) (node (node (node (lf 756688309946753156) (lf 3375445) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 12550791341) (lf 83572548370456) (lf 12550791341) (lf 12550791341)) (node (lf 12953460897) (lf 806232303759261710) (lf 12953460897) (lf 12953460897)) (node (lf 110621361578709332567638062) (lf 114359544709146) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 14161240211) (lf 107213659177000) (lf 14161240211) (lf 14161240211)) (node (lf 35737416605737) (lf 9664659528) (lf 35737416605737) (lf 35737416605737)) (node (lf 15906513101) (lf 1062952878165819452) (lf 15906513101) (lf 15906513101)) (node (lf 8121131109) (lf 129755660517446) (lf 8121131109) (lf 8121131109))) (node (node (lf 1946378253) (lf 1080971123556745246) (lf 1946378253) (lf 1946378253)) (node (lf 2023615) (lf 8265105201110486532124) (lf 2023615) (lf 2023615)) (node (lf 123159665344664) (lf 7305604282303086018568) (lf 123159665344664) (lf 123159665344664)) (lf 140204578824383)) (node (node (lf 123705863954577) (lf 954870335869190202) (lf 123705863954577) (lf 123705863954577)) (node (lf 103916399599773) (lf 8855464075059188760628) (lf 103916399599773) (lf 103916399599773)) (node (lf 15503777959) (lf 8781442889593360089100) (lf 15503777959) (lf 15503777959)) (lf 3178789))))) (node (node (node (node (node (lf 286727) (lf 3326245) (lf 286727) (lf 286727)) (node (lf 123705863938193) (lf 1135014320964337722) (lf 123705863938193) (lf 123705863938193)) (node (lf 139101174472885) (lf 1080966173204283450) (lf 139101174472885) (lf 139101174472885)) (node (lf 16175128745) (lf 7305793435686459179020) (lf 16175128745) (lf 16175128745))) (node (node (lf 147336437276682) (lf 3162463) (lf 147336437276682) (lf 147336437276682)) (node (lf 128655344107682) (lf 810733704497758236) (lf 128655344107682) (lf 128655344107682)) (node (lf 680003) (lf 1112496869630050318) (lf 680003) (lf 680003)) (node (lf 140203773485231) (lf 8781713113267584204826) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 5704687635) (lf 107215269789760) (lf 5704687635) (lf 5704687635)) (node (lf 91882494649641645491191848) (lf 1135023663994601556) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 1695823) (lf 1112497972765573188) (lf 1695823) (lf 1695823)) (node (lf 8389566517) (lf 8781713142954398154832) (lf 8389566517) (lf 8389566517))) (node (node (lf 33537319477261) (lf 878297596123529256) (lf 33537319477261) (lf 33537319477261)) (node (lf 1515577) (lf 6641584558137745408030) (lf 1515577) (lf 1515577)) (node (lf 745555) (lf 6493974564656153624584) (lf 745555) (lf 745555)) (lf 17114734817))) (node (node (node (lf 1597603) (lf 3424567) (lf 1597603) (lf 1597603)) (node (lf 1859747) (lf 126456924258376) (lf 1859747) (lf 1859747)) (node (lf 8523358271) (lf 846775145363636232) (lf 8523358271) (lf 8523358271)) (node (lf 1941739) (lf 8707556835206096961550) (lf 1941739) (lf 1941739))) (node (node (lf 9961593105864873598986) (lf 3244397) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 12684992653) (lf 783718703803252776) (lf 12684992653) (lf 12684992653)) (node (lf 1026932878448541828) (lf 1112503467505221658) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1657386792661942320) (lf 8707755003485306273824) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 10268893319) (lf 878297595049787416) (lf 10268893319) (lf 10268893319)) (node (lf 132503030833297) (lf 702645109585575960) (lf 132503030833297) (lf 132503030833297)) (node (lf 16040714383) (lf 16577511494) (lf 16040714383) (lf 16040714383)) (lf 2023639)) (node (node (lf 2214846479) (lf 1144021519011135528) (lf 2214846479) (lf 2214846479)) (node (lf 12416524441) (lf 6862999535715749363752) (lf 12416524441) (lf 12416524441)) (node (lf 12913288357932333449294) (lf 103363220307976) (lf 12913288357932333449294) (lf 12913288357932333449294)) (lf 3252619))) (node (node (node (lf 10134560903) (lf 3547567) (lf 10134560903) (lf 10134560903)) (node (lf 6912548903) (lf 1035951072684589152) (lf 6912548903) (lf 6912548903)) (node (lf 17114325151) (lf 1062947927477813256) (lf 17114325151) (lf 17114325151)) (node (lf 139104127639781) (lf 7305793436785970806798) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 97316511015049) (lf 3375481) (lf 97316511015049) (lf 97316511015049)) (node (lf 11142112670088899641358) (lf 1080958478233501740) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 44535120453701) (lf 1112503467907874848) (lf 44535120453701) (lf 44535120453701)) (node (lf 16175177905) (lf 108863462883376) (lf 16175177905) (lf 16175177905))) (node (node (lf 10805780631) (lf 878297595318222876) (lf 10805780631) (lf 10805780631)) (node (lf 1466531) (lf 8855193845887406506012) (lf 1466531) (lf 1466531)) (node (lf 1080987069898653840) (lf 15839158380) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 17114816747)) (node (node (lf 855771900802187414) (lf 1144021519279570988) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 1548349) (lf 1134999473396580392) (lf 1548349) (lf 1548349)) (node (lf 8634112179769926238370) (lf 5903597691702104670220) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3326221))) (node (node (node (lf 84122371432583) (lf 3539273) (lf 84122371432583) (lf 84122371432583)) (node (lf 3288670217) (lf 139651063988344) (lf 3288670217) (lf 3288670217)) (node (lf 106115691323553) (lf 936825693676134412) (lf 106115691323553) (lf 106115691323553)) (node (lf 62129856929839) (lf 7674638252865355120666) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 7674566190327676371080) (lf 3408255) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 16040583343) (lf 1080966174814896186) (lf 16040583343) (lf 16040583343)) (node (lf 1679555) (lf 12013928496) (lf 1679555) (lf 1679555)) (node (lf 2023651) (lf 108864805060676) (lf 2023651) (lf 2023651))) (node (node (lf 120409073885339) (lf 878297595452440606) (lf 120409073885339) (lf 120409073885339)) (node (lf 93696104730989123072213014) (lf 8855247889082935050268) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 12618104419007622332438) (lf 8781280757807751200776) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 16980549821)) (node (node (lf 10625756950164884652056) (lf 954870335466537012) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 68723570810925) (lf 9298023798844391161900) (lf 68723570810925) (lf 68723570810925)) (node (lf 134706081079493) (lf 7231844329804901122060) (lf 134706081079493) (lf 134706081079493)) (lf 3473689)))) (node (node (node (node (lf 548883) (lf 3522857) (lf 548883) (lf 548883)) (node (lf 123708011454617) (lf 963877535526600768) (lf 123708011454617) (lf 123708011454617)) (node (lf 103915996946589) (lf 1080987063388209224) (lf 103915996946589) (lf 103915996946589)) (node (lf 131956832239784) (lf 8781532961585907662860) (lf 131956832239784) (lf 131956832239784))) (node (node (lf 95118293082253) (lf 3490145) (lf 95118293082253) (lf 95118293082253)) (node (lf 3288702989) (lf 954848892573876252) (lf 3288702989) (lf 3288702989)) (node (lf 1728707) (lf 9529876494) (lf 1728707) (lf 1728707)) (node (lf 9372026984762366017710) (lf 96767761055776) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 5704687645) (lf 123158389719136) (lf 5704687645) (lf 5704687645)) (node (lf 11216124835161333661736) (lf 1080981567977685078) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 5436465167) (lf 13154803780) (lf 5436465167) (lf 5436465167)) (lf 16980549845)) (node (node (lf 103914386186381) (lf 864783491928686632) (lf 103914386186381) (lf 103914386186381)) (node (lf 8120639541) (lf 6641602572536254922782) (lf 8120639541) (lf 8120639541)) (node (lf 16846119067) (lf 7674566185375712411656) (lf 16846119067) (lf 16846119067)) (lf 16980517057))) (node (node (node (lf 13221601413) (lf 3391803) (lf 13221601413) (lf 13221601413)) (node (lf 3557138467) (lf 139651063988296) (lf 3557138467) (lf 3557138467)) (node (lf 4228243487) (lf 891811141637423112) (lf 4228243487) (lf 4228243487)) (node (lf 1925347) (lf 7674566188674247294990) (lf 1925347) (lf 1925347))) (node (node (lf 96217938927759) (lf 3211631) (lf 96217938927759) (lf 96217938927759)) (node (lf 130304812916909) (lf 1026913083681701928) (lf 130304812916909) (lf 130304812916909)) (node (lf 56630151028807) (lf 16577151002) (lf 56630151028807) (lf 56630151028807)) (node (lf 132507192107217) (lf 8781587015776552484896) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10671546503) (lf 107212584845336) (lf 10671546503) (lf 10671546503)) (node (lf 7084346957107568115856) (lf 810731503863889944) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 12396716473473078771784) (lf 1112519963132674118) (lf 12396716473473078771784) (lf 12396716473473078771784)) (lf 2056315)) (node (node (lf 4228112411) (lf 878307491996762156) (lf 4228112411) (lf 4228112411)) (node (lf 11585104751533025091634) (lf 8855247895680004816936) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 12913288354633530064926) (lf 107761266884616) (lf 12913288354633530064926) (lf 12913288354633530064926)) (lf 3383707))) (node (node (node (lf 11208351879) (lf 3260741) (lf 11208351879) (lf 11208351879)) (node (lf 11342766215) (lf 1144037463741677664) (lf 11342766215) (lf 11342766215)) (node (lf 35738222010417) (lf 806222408020246540) (lf 35738222010417) (lf 35738222010417)) (node (lf 139104127590573) (lf 108861181181966) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 114910844559503) (lf 3473785) (lf 114910844559503) (lf 114910844559503)) (node (lf 11879702695) (lf 864786795630952494) (lf 11879702695) (lf 11879702695)) (node (lf 1477224663142154308) (lf 16577200160) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 16174948529) (lf 8707800048277673082928) (lf 16174948529) (lf 16174948529))) (node (node (lf 12416458905) (lf 107212853280796) (lf 12416458905) (lf 12416458905)) (node (lf 466997) (lf 6862963500321660567580) (lf 466997) (lf 466997)) (node (lf 14698602707) (lf 15973376110) (lf 14698602707) (lf 14698602707)) (lf 9372081034554964132026)) (node (node (lf 1318945) (lf 107214061240366) (lf 1318945) (lf 1318945)) (node (lf 68723839311931) (lf 7084333445201925619756) (lf 68723839311931) (lf 68723839311931)) (node (lf 6778806341) (lf 7305550241306580729868) (lf 6778806341) (lf 6778806341)) (lf 3260687))) (node (node (node (lf 92919001325701) (lf 3342667) (lf 92919001325701) (lf 92919001325701)) (node (lf 11879653543) (lf 756688309945958424) (lf 11879653543) (lf 11879653543)) (node (lf 12953559225) (lf 9395658764) (lf 12953559225) (lf 12953559225)) (node (lf 61030076833839) (lf 7305793443383040573466) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 7674638256168252833928) (lf 107212852920331) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8781505959783715618958) (lf 1080969473349779520) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1794255) (lf 1071955129416925232) (lf 1794255) (lf 1794255)) (node (lf 2056371) (lf 8781587035567761784900) (lf 2056371) (lf 2056371))) (node (node (lf 981886983952629915) (lf 107212987498526) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1515671) (lf 7084387479601361141788) (lf 1515671) (lf 1515671)) (node (lf 1108003719927611542) (lf 7305550239107557474312) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 2089087)) (node (node (lf 10625756967207516209176) (lf 1080962874132160564) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 95509714816837451367415836) (lf 8412724198492798189612) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 13208400242012121219110) (lf 8707583855704349605900) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3244315)))) (node (node (node (node (lf 1204357) (lf 3178801) (lf 1204357) (lf 1204357)) (node (lf 8265006124671624773784) (lf 1080971125838446656) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 7084401006900703232156) (lf 1080987063925211232) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 1925227) (lf 8781541968785162420236) (lf 1925227) (lf 1925227))) (node (node (lf 774704907479523460) (lf 3457381) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 59926672416781) (lf 774706006990356510) (lf 59926672416781) (lf 59926672416781)) (node (lf 1459212463588810818) (lf 1071955127135223822) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 9372022478413690945710) (lf 8707709967489032486944) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1243039680132513810) (lf 131954482741360) (lf 1243039680132513810) (lf 1243039680132513810)) (node (lf 97318524493969) (lf 1144037460319125600) (lf 97318524493969) (lf 97318524493969)) (node (lf 909391) (lf 1112518863486812228) (lf 909391) (lf 909391)) (lf 16443416757)) (node (node (lf 846764701413228684) (lf 963877533915988008) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 3825541145) (lf 8855464062964560855070) (lf 3825541145) (lf 3825541145)) (node (lf 6510305311) (lf 7231916385199915925512) (lf 6510305311) (lf 6510305311)) (lf 139654890127552))) (node (node (node (lf 1543577607) (lf 3277117) (lf 1543577607) (lf 1543577607)) (node (lf 6778429481) (lf 116561319755860) (lf 6778429481) (lf 6778429481)) (node (lf 12953575599) (lf 936847137911209992) (lf 12953575599) (lf 12953575599)) (node (lf 62129722662957) (lf 7231916388498450808846) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 927837190414786694) (lf 3375473) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 1433647) (lf 1134999474738790440) (lf 1433647) (lf 1433647)) (node (lf 98530627489893313900199942) (lf 882793492458659872) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16175194289) (lf 103365904662576) (lf 16175194289) (lf 16175194289))) (node (node (lf 1253401) (lf 1026927927625547800) (lf 1253401) (lf 1253401)) (node (lf 8855301943827497287824) (lf 7895918118056491204636) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 1513271053890756680) (lf 16577593424) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 8389615675)) (node (node (lf 88521357615247) (lf 1008913530458210348) (lf 88521357615247) (lf 88521357615247)) (node (lf 105016045559963) (lf 7084387486198430908456) (lf 105016045559963) (lf 105016045559963)) (node (lf 1843409) (lf 8707754990291166740488) (lf 1843409) (lf 1843409)) (lf 3260681))) (node (node (node (lf 7305658333200028598407) (lf 3211591) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 15503581351) (lf 1135032463510175844) (lf 15503581351) (lf 15503581351)) (node (lf 11806208975238779568176) (lf 846753699786547212) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 9298240007368016167084) (lf 8707800029585975410702) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 97317584773261) (lf 3219847) (lf 97317584773261) (lf 97317584773261)) (node (lf 97318524477583) (lf 1026919680751468596) (lf 97318524477583) (lf 97318524477583)) (node (lf 745551) (lf 846775148047990832) (lf 745551) (lf 745551)) (node (lf 1007699) (lf 7305793462074738245692) (lf 1007699) (lf 1007699))) (node (node (lf 32437673631771) (lf 1026927927893983260) (lf 32437673631771) (lf 32437673631771)) (node (lf 1098981675520925874) (lf 774704905868115996) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 5704933445) (lf 1112519965682810988) (lf 5704933445) (lf 5704933445)) (lf 14020088513050675347516)) (node (node (lf 35736342749209) (lf 1026927929101942830) (lf 35736342749209) (lf 35736342749209)) (node (lf 68723570860077) (lf 810742495758942252) (lf 68723570860077) (lf 68723570860077)) (node (lf 7852564549) (lf 8781289767206029213708) (lf 7852564549) (lf 7852564549)) (lf 3195157))) (node (node (node (lf 756683911430455428) (lf 3260753) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 11879653513) (lf 83572547977240) (lf 11879653513) (lf 11879653513)) (node (lf 106115288670369) (lf 1062947927746248716) (lf 106115288670369) (lf 106115288670369)) (node (lf 110621361578709332567834702) (lf 108861986488346) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 1812127763) (lf 107212585435160) (lf 1812127763) (lf 1812127763)) (node (lf 35737416622121) (lf 125353990062152) (lf 35737416622121) (lf 35737416622121)) (node (lf 1925339) (lf 1112497972228702268) (lf 1925339) (lf 1925339)) (node (lf 9224480056518695862450) (lf 114362497499206) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 2214830107) (lf 1026927928028200990) (lf 2214830107) (lf 2214830107)) (node (lf 1466519) (lf 9298023790048298139676) (lf 1466519) (lf 1466519)) (node (lf 15101239449) (lf 8781289765007005958152) (lf 15101239449) (lf 15101239449)) (lf 17114816751)) (node (node (lf 106113677910169) (lf 1144021519816441908) (lf 106113677910169) (lf 106113677910169)) (node (lf 106115557187741) (lf 9297996781644673400884) (lf 106115557187741) (lf 106115557187741)) (node (lf 15504007367) (lf 7674638245168773726220) (lf 15504007367) (lf 15504007367)) (lf 3211553)))) (node (node (node (node (lf 1335431) (lf 3309873) (lf 1335431) (lf 1335431)) (node (lf 1335331) (lf 116561319460936) (lf 1335331) (lf 1335331)) (node (lf 9298023808193998979228) (lf 806229004821676040) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 8255299691) (lf 129751768203276) (lf 8255299691) (lf 8255299691))) (node (node (lf 918828892453707908) (lf 3457383) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 59927477723149) (lf 1026907586123563038) (lf 59927477723149) (lf 59927477723149)) (node (lf 125908377247941) (lf 1112496870435356698) (lf 125908377247941) (lf 125908377247941)) (node (lf 62129856716849) (lf 8707745996286051516448) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 5838675991) (lf 139651064135806) (lf 5838675991) (lf 5838675991)) (node (lf 106114751766697) (lf 1144039659342381156) (lf 106114751766697) (lf 106114751766697)) (node (lf 16040730831) (lf 1112503470458011718) (lf 16040730831) (lf 16040730831)) (lf 974951)) (node (node (lf 18144022454287) (lf 92367030124555) (lf 18144022454287) (lf 18144022454287)) (node (lf 12416622761) (lf 7084324435803647606824) (lf 12416622761) (lf 12416622761)) (node (lf 8523571287) (lf 8707655911099364409352) (lf 8523571287) (lf 8523571287)) (lf 138554573062336))) (node (node (node (lf 2617368583) (lf 3408193) (lf 2617368583) (lf 2617368583)) (node (lf 1315106070263595042) (lf 1026938375871692886) (lf 1315106070263595042) (lf 1315106070263595042)) (node (lf 12819325087) (lf 12013600776) (lf 12819325087) (lf 12819325087)) (node (lf 13429734148749317144620) (lf 8781442890692871716878) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 88520417992845) (lf 3359091) (lf 88520417992845) (lf 88520417992845)) (node (lf 61027123601455) (lf 94567664255020) (lf 61027123601455) (lf 61027123601455)) (node (lf 963883583311200390) (lf 891811143248035872) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1974509) (lf 107763951239216) (lf 1974509) (lf 1974509))) (node (node (lf 3825475609) (lf 1144021517937393688) (lf 3825475609) (lf 3825475609)) (node (lf 417827) (lf 6641584557038233780252) (lf 417827) (lf 417827)) (node (lf 1008921229322190992) (lf 1112518864292118608) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 17114833147)) (node (node (lf 87421577519247) (lf 1080958476085649452) (lf 87421577519247) (lf 87421577519247)) (node (lf 12819325083) (lf 864783495485456424) (lf 12819325083) (lf 12819325083)) (node (lf 6913040483) (lf 8781587002582412951560) (lf 6913040483) (lf 6913040483)) (lf 3195149))) (node (node (node (lf 1188972293469052934) (lf 3408201) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 3288670247) (lf 131954482544752) (lf 3288670247) (lf 3288670247)) (node (lf 11806208974138999439392) (lf 891789696731340812) (lf 11806208974138999439392) (lf 11806208974138999439392)) (node (lf 9298240007367613317292) (lf 7674566195271317061658) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 114909770817673) (lf 3441021) (lf 114909770817673) (lf 114909770817673)) (node (lf 131403519221903) (lf 1144013271063314484) (lf 131403519221903) (lf 131403519221903)) (node (lf 876611) (lf 936847140595564592) (lf 876611) (lf 876611)) (node (lf 2007267) (lf 114361826410556) (lf 2007267) (lf 2007267))) (node (node (lf 85232590957988797898440714) (lf 1135014318951071772) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 466967) (lf 783712101901647900) (lf 466967) (lf 466967)) (node (lf 16443416773) (lf 7231754255613330292744) (lf 16443416773) (lf 16443416773)) (lf 16980599021)) (node (node (lf 53328528777241) (lf 1135014320159031342) (lf 53328528777241) (lf 53328528777241)) (node (lf 68723839311925) (lf 810742498980167724) (lf 68723839311925) (lf 68723839311925)) (node (lf 130307497681093) (lf 84671790792716) (lf 130307497681093) (lf 130307497681093)) (lf 3326229))) (node (node (node (lf 106507) (lf 3391829) (lf 106507) (lf 106507)) (node (lf 15772016813) (lf 1134990678645768216) (lf 15772016813) (lf 15772016813)) (node (lf 7121298999747529801888) (lf 806241099852414990) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 110621361578709332299202606) (lf 8707800036183045177370) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 945853788618670227) (lf 107213927612460) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 62125695672361) (lf 138548129792072) (lf 62125695672361) (lf 62125695672361)) (node (lf 14027432077) (lf 1071960077420576828) (lf 14027432077) (lf 14027432077)) (node (lf 8121131093) (lf 130855172161606) (lf 8121131093) (lf 8121131093))) (node (node (lf 4093878299) (lf 107212987891742) (lf 4093878299) (lf 4093878299)) (node (lf 1368215) (lf 9371909845535072895004) (lf 1368215) (lf 1368215)) (node (lf 14363033752) (lf 7674539163777948139528) (lf 14363033752) (lf 14363033752)) (lf 1148555360443678910)) (node (node (lf 88521223381137) (lf 1008913531397734458) (lf 88521223381137) (lf 88521223381137)) (node (lf 139100906021037) (lf 9372026952319524274228) (lf 139100906021037) (lf 139100906021037)) (node (lf 131407143297191) (lf 7305757406889440149516) (lf 131407143297191) (lf 131407143297191)) (lf 3195173))))) (node (node (node (node (node (lf 548871) (lf 3375401) (lf 548871) (lf 548871)) (node (lf 123708011454621) (lf 1144021520219095098) (lf 123708011454621) (lf 123708011454621)) (node (lf 106115557073053) (lf 1008911876090298432) (lf 106115557073053) (lf 106115557073053)) (node (lf 16175112361) (lf 7674728317161321299980) (lf 16175112361) (lf 16175112361))) (node (node (lf 147337511018506) (lf 3211615) (lf 147337511018506) (lf 147337511018506)) (node (lf 128655344124066) (lf 837755302262030364) (lf 128655344124066) (lf 128655344124066)) (node (lf 811075) (lf 891811142040076302) (lf 811075) (lf 811075)) (node (lf 140203773452463) (lf 7231916398394055458848) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 3557007385) (lf 13087408200) (lf 3557007385) (lf 3557007385)) (node (lf 11216124826914795126824) (lf 1144030863249358932) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 5436465223) (lf 936856486645727300) (lf 5436465223) (lf 5436465223)) (node (lf 7852564565) (lf 130857722298476) (lf 7852564565) (lf 7852564565))) (node (node (lf 4093878285) (lf 878300894658461736) (lf 4093878285) (lf 4093878285)) (node (lf 4362543157) (lf 7084306415907579953182) (lf 4362543157) (lf 4362543157)) (node (lf 1007707) (lf 6936696422425988169736) (lf 1007707) (lf 1007707)) (lf 17114734785))) (node (node (node (lf 873787397950718084) (lf 3473719) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 3020234787) (lf 131954482479176) (lf 3020234787) (lf 3020234787)) (node (lf 4228341807) (lf 882803942382665736) (lf 4228341807) (lf 4228341807)) (node (lf 16040943843) (lf 6936696425724523053070) (lf 16040943843) (lf 16040943843))) (node (node (lf 81605370723245044522893318) (lf 3309933) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 15906349229) (lf 810740301567524904) (lf 15906349229) (lf 15906349229)) (node (lf 1026937276495052932) (lf 10335182874) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1657386792527724592) (lf 8781541979780278698016) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 14429659287) (lf 878300893584719896) (lf 14429659287) (lf 14429659287)) (node (lf 106114751733905) (lf 6346436649659320827928) (lf 106114751733905) (lf 106114751733905)) (node (lf 1712209) (lf 1062958375723958342) (lf 1712209) (lf 1712209)) (lf 206716307161204)) (node (node (lf 4228128799) (lf 878297596391964716) (lf 4228128799) (lf 4228128799)) (node (lf 864792845361676440) (lf 7084360464600666636328) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 12913153246644708950046) (lf 8781496930589865377800) (lf 12913153246644708950046) (lf 12913153246644708950046)) (lf 3326211))) (node (node (node (lf 11208302727) (lf 3178821) (lf 11208302727) (lf 11208302727)) (node (lf 6912598055) (lf 1080987068958376032) (lf 6912598055) (lf 6912598055)) (node (lf 9371810785588751483038) (lf 1062924286836965384) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 132507057823917) (lf 7674728318260832927758) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 114908697059465) (lf 3408249) (lf 114908697059465) (lf 114908697059465)) (node (lf 11142328850567662002214) (lf 94567664648236) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 40136939708425) (lf 10737836064) (lf 40136939708425) (lf 40136939708425)) (node (lf 132507057660081) (lf 8707755012281399296048) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10268893321) (lf 878300893853155356) (lf 10268893321) (lf 10268893321)) (node (lf 1466515) (lf 756690507358601244) (lf 1466515) (lf 1466515)) (node (lf 6107603027) (lf 15838666860) (lf 6107603027) (lf 6107603027)) (lf 17114816731)) (node (node (lf 855771900802187406) (lf 878300895061114926) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 35738222026805) (lf 1144006672785539112) (lf 35738222026805) (lf 35738222026805)) (node (lf 1876069) (lf 6493893502061884063756) (lf 1876069) (lf 1876069)) (lf 3162383))) (node (node (node (lf 92919001325703) (lf 3162443) (lf 92919001325703) (lf 92919001325703)) (node (lf 3825541129) (lf 1144052856904466556) (lf 3825541129) (lf 3825541129)) (node (lf 12953575601) (lf 936847138179645452) (lf 12953575601) (lf 12953575601)) (node (lf 69826572574823) (lf 96767358402586) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 7674638247921714299016) (lf 3441023) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 16040452239) (lf 102264246042682) (lf 16040452239) (lf 16040452239)) (node (lf 1794253) (lf 11812134960) (lf 1794253) (lf 1794253)) (node (lf 2023635) (lf 8781541999571487998020) (lf 2023635) (lf 2023635))) (node (node (lf 120409073901723) (lf 878300893987373086) (lf 120409073901723) (lf 120409073901723)) (node (lf 1515699) (lf 810733702887145500) (lf 1515699) (lf 1515699)) (node (lf 14430134471) (lf 5682236760618164142088) (lf 14430134471) (lf 14430134471)) (lf 16980484285)) (node (node (lf 87046201075363972919820312) (lf 1008913530995081268) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 68723570810909) (lf 1026915279751938092) (lf 68723570810909) (lf 68723570810909)) (node (lf 1099008066820260036) (lf 7305631306099873546252) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3490073)))) (node (node (node (node (lf 548899) (lf 3359023) (lf 548899) (lf 548899)) (node (lf 123708011454609) (lf 1008913531800387648) (lf 123708011454609) (lf 123708011454609)) (node (lf 139100905971885) (lf 131949449314376) (lf 139100905971885) (lf 139100905971885)) (node (lf 15436906664) (lf 7674737324360576057356) (lf 15436906664) (lf 15436906664))) (node (node (lf 112710479126669) (lf 3514795) (lf 112710479126669) (lf 112710479126669)) (node (lf 7315267629) (lf 1008892088102420508) (lf 7315267629) (lf 7315267629)) (node (lf 1859779) (lf 12013649934) (lf 1859779) (lf 1859779)) (node (lf 8855513644349823500462) (lf 8707655924293503942688) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1243022086335823890) (lf 125357412974692) (lf 1243022086335823890) (lf 1243022086335823890)) (node (lf 97318524526761) (lf 1144031962760986710) (lf 97318524526761) (lf 97318524526761)) (node (lf 647239) (lf 13154312260) (lf 647239) (lf 647239)) (lf 16980549813)) (node (node (lf 103914654638221) (lf 878307491728326696) (lf 103914654638221) (lf 103914654638221)) (node (lf 4362543145) (lf 7084324430306089467934) (lf 4362543145) (lf 4362543145)) (node (lf 137453652033690) (lf 87970057289736) (lf 137453652033690) (lf 137453652033690)) (lf 16980385985))) (node (node (node (lf 107761535877253) (lf 3440955) (lf 107761535877253) (lf 107761535877253)) (node (lf 6778363939) (lf 1008922877850550356) (lf 6778363939) (lf 6778363939)) (node (lf 8523341871) (lf 891787500996575240) (lf 8523341871) (lf 8523341871)) (node (lf 2056427) (lf 87970459942926) (lf 2056427) (lf 2056427))) (node (node (lf 113810124972175) (lf 3285391) (lf 113810124972175) (lf 113810124972175)) (node (lf 130304007577741) (lf 1035920282936459304) (lf 130304007577741) (lf 130304007577741)) (node (lf 56630687899719) (lf 1062947928685772826) (lf 56630687899719) (lf 56630687899719)) (node (lf 132507192107185) (lf 129753110380576) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 14429708439) (lf 954870333587488792) (lf 14429708439) (lf 14429708439)) (node (lf 8855301943827497320616) (lf 1026904285978066968) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 1513262256791076936) (lf 13959299123) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 8523849851)) (node (node (lf 2080563215) (lf 107213927022636) (lf 2080563215) (lf 2080563215)) (node (lf 94905178124558541550665754) (lf 810740299956912168) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1843297) (lf 8707745983091911983112) (lf 1843297) (lf 1843297)) (lf 3178761))) (node (node (node (lf 13355835527) (lf 3293509) (lf 13355835527) (lf 13355835527)) (node (lf 15503532199) (lf 1035953271707844708) (lf 15503532199) (lf 15503532199)) (node (lf 35738222010401) (lf 806229005090111500) (lf 35738222010401) (lf 35738222010401)) (node (lf 130307497500845) (lf 8707754993589701623822) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 88520417976457) (lf 3506553) (lf 88520417976457) (lf 88520417976457)) (node (lf 12819243183) (lf 1080959577745129518) (lf 12819243183) (lf 12819243183)) (node (lf 1477220814650114056) (lf 1062947929088426016) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 16174948529) (lf 8781587024572645507120) (lf 16174948529) (lf 16174948529))) (node (node (lf 12416393353) (lf 954870333855924252) (lf 12416393353) (lf 12416393353)) (node (lf 499765) (lf 7084324429206577840156) (lf 499765) (lf 499765)) (node (lf 14430134419) (lf 15972884590) (lf 14430134419) (lf 14430134419)) (lf 2072701)) (node (node (lf 18144022470681) (lf 954870335063883822) (lf 18144022470681) (lf 18144022470681)) (node (lf 33539064504365) (lf 8855220876281263800364) (lf 33539064504365) (lf 33539064504365)) (node (lf 64328745918533) (lf 7674485122781442850828) (lf 64328745918533) (lf 64328745918533)) (lf 3293455))) (node (node (node (lf 92919001391241) (lf 3178833) (lf 92919001391241) (lf 92919001391241)) (node (lf 11342766217) (lf 774702708455473176) (lf 11342766217) (lf 11342766217)) (node (lf 106115557105825) (lf 12013633548) (lf 106115557105825) (lf 106115557105825)) (node (lf 69826438324271) (lf 107762474844186) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1204243) (lf 107213926793227) (lf 1204243) (lf 1204243)) (node (lf 1450033) (lf 1135012668878323776) (lf 1450033) (lf 1450033)) (node (lf 1925327) (lf 1112519961656279088) (lf 1925327) (lf 1925327)) (node (lf 1859795) (lf 129755526299716) (lf 1859795) (lf 1859795))) (node (node (lf 981886983818403986) (lf 954870333990141982) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 2023609) (lf 8855274910680699322396) (lf 2023609) (lf 2023609)) (node (lf 15101255893) (lf 7674485120582419595272) (lf 15101255893) (lf 15101255893)) (lf 8523833455)) (node (node (lf 88521357631633) (lf 1080971125033140276) (lf 88521357631633) (lf 88521357631633)) (node (lf 95509714830349899516968988) (lf 1080958476622889004) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 13208400238163494748198) (lf 8781370831999322030092) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3277083)))) (node (node (node (node (lf 1335429) (lf 3211569) (lf 1335429) (lf 1335429)) (node (lf 8265006124671624773776) (lf 107215269593152) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 9298023808194401697964) (lf 9298240002412830916708) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 7449976939) (lf 114358605185036) (lf 7449976939) (lf 7449976939))) (node (node (lf 918820095555379332) (lf 3359079) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 4094009357) (lf 810734804009386014) (lf 4094009357) (lf 4094009357)) (node (lf 1459221259681833026) (lf 806241100657721370) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 1974385) (lf 7305793446681575456800) (lf 1974385) (lf 1974385))) (node (node (lf 1243039680132513816) (lf 9664659523) (lf 1243039680132513816) (lf 1243039680132513816)) (node (lf 132503030849705) (lf 1080989264559079524) (lf 132503030849705) (lf 132503030849705)) (node (lf 647183) (lf 1071964475467087940) (lf 647183) (lf 647183)) (lf 1135041811574325428)) (node (node (lf 103364630364300) (lf 1008913530189774888) (lf 103364630364300) (lf 103364630364300)) (node (lf 8120639529) (lf 9298185920734395400222) (lf 8120639529) (lf 8120639529)) (node (lf 8523620439) (lf 7305703361494888349704) (lf 8523620439) (lf 8523620439)) (lf 139654889996480))) (node (node (node (lf 2617319431) (lf 3309885) (lf 2617319431) (lf 2617319431)) (node (lf 6778429485) (lf 1135023667417153620) (lf 6778429485) (lf 6778429485)) (node (lf 12953575583) (lf 936823497270362120) (lf 12953575583) (lf 12953575583)) (node (lf 68727060930605) (lf 7674638246268285353998) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 927837191354318991) (lf 3441009) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 26941189316623) (lf 810742500590780460) (lf 26941189316623) (lf 26941189316623)) (node (lf 98531217785703672605851654) (lf 882803943993278496) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16175194321) (lf 8707709976285125509168) (lf 16175194321) (lf 16175194321))) (node (node (lf 2214797335) (lf 1080971123154092056) (lf 2214797335) (lf 2214797335)) (node (lf 8855301943827363070096) (lf 8264852999531353325596) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 123709085573265) (lf 1062963868517138483) (lf 123709085573265) (lf 123709085573265)) (lf 8523833451)) (node (node (lf 105014166282395) (lf 1026927928967725100) (lf 105014166282395) (lf 105014166282395)) (node (lf 12685107355) (lf 837761897721184296) (lf 12685107355) (lf 12685107355)) (node (lf 15101206689) (lf 8781541966586139164680) (lf 15101206689) (lf 15101206689)) (lf 3293449))) (node (node (node (lf 1122313) (lf 3227975) (lf 1122313) (lf 1122313)) (node (lf 15503515783) (lf 1144039662764933220) (lf 15503515783) (lf 15503515783)) (node (lf 11806208975238779568160) (lf 846775145632071692) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 8855504637150434525356) (lf 8781587005880947834894) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 114909770817677) (lf 3375485) (lf 114909770817677) (lf 114909770817677)) (node (lf 131403519221927) (lf 1035926880006225972) (lf 131403519221927) (lf 131403519221927)) (node (lf 876623) (lf 882803945067020336) (lf 876623) (lf 876623)) (node (lf 111830139851395718072385586) (lf 107764756545596) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 85231410240267290920763402) (lf 1035935127148740636) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 134152768102578) (lf 9297933718055750565916) (lf 134152768102578) (lf 134152768102578)) (node (lf 7852433477) (lf 5239505895649074839560) (lf 7852433477) (lf 7852433477)) (lf 1711436586065756220)) (node (node (lf 53328528793625) (lf 1035935128356700206) (lf 53328528793625) (lf 53328528793625)) (node (lf 68723570860061) (lf 8264952087519248678956) (lf 68723570860061) (lf 68723570860061)) (node (lf 13134604257418382426180) (lf 5903651734897633214476) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3227925))) (node (node (node (lf 756688309476966532) (lf 3293521) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 12416524425) (lf 1008889889079164952) (lf 12416524425) (lf 12416524425)) (node (lf 12953526449) (lf 1071955127001006092) (lf 12953526449) (lf 12953526449)) (node (lf 110621361578709332567834670) (lf 8707755000186771390490) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 5570256915) (lf 107212853870620) (lf 5570256915) (lf 5570256915)) (node (lf 62125695688745) (lf 126453501706312) (lf 62125695688745) (lf 62125695688745)) (node (lf 1053962173398220994) (lf 12617932860) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 2007157) (lf 8707800060372300988486) (lf 2007157) (lf 2007157))) (node (node (lf 18143888236557) (lf 1035935127282958366) (lf 18143888236557) (lf 18143888236557)) (node (lf 1564839) (lf 1080949679992668188) (lf 1564839) (lf 1564839)) (node (lf 15034138836) (lf 6493947543058389352456) (lf 15034138836) (lf 15034138836)) (lf 17114816703)) (node (node (lf 123705863954585) (lf 878307492936286266) (lf 123705863954585) (lf 123705863954585)) (node (lf 103916399665325) (lf 8412580087702768582708) (lf 103916399665325) (lf 103916399665325)) (node (lf 16040911047) (lf 96766418878476) (lf 16040911047) (lf 16040911047)) (lf 3277089)))) (node (node (node (node (lf 1597575) (lf 3326257) (lf 1597575) (lf 1597575)) (node (lf 319523) (lf 117660831105096) (lf 319523) (lf 319523)) (node (lf 4362592315) (lf 806232303356608520) (lf 4362592315) (lf 4362592315)) (node (lf 16040960235) (lf 130851279847436) (lf 16040960235) (lf 16040960235))) (node (node (lf 1171471) (lf 3539303) (lf 1171471) (lf 1171471)) (node (lf 12685025453) (lf 1080950781652107294) (lf 12685025453) (lf 12685025453)) (node (lf 125908377182341) (lf 891811142845382682) (lf 125908377182341) (lf 125908377182341)) (node (lf 62129722499121) (lf 8781532972581023940640) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 5838725143) (lf 878287699444989976) (lf 5838725143) (lf 5838725143)) (node (lf 97318390276241) (lf 1080990364070707302) (lf 97318390276241) (lf 97318390276241)) (node (lf 14027448463) (lf 13288128563) (lf 14027448463) (lf 14027448463)) (lf 974935)) (node (node (lf 2214846491) (lf 92367030345768) (lf 2214846491) (lf 2214846491)) (node (lf 12416622745) (lf 774711499716657192) (lf 12416622745) (lf 12416622745)) (node (lf 6107619359) (lf 8781442887394336833544) (lf 6107619359) (lf 6107619359)) (lf 3162371))) (node (node (node (lf 4764852231) (lf 3440961) (lf 4764852231) (lf 4764852231)) (node (lf 1315106070263595048) (lf 117660831383638) (lf 1315106070263595048) (lf 1315106070263595048)) (node (lf 17114325179) (lf 9127780360) (lf 17114325179) (lf 17114325179)) (node (lf 13429788193594314407980) (lf 7231970431693979353102) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 97316511015053) (lf 3391859) (lf 97316511015053) (lf 97316511015053)) (node (lf 61026184060943) (lf 1008900884195442732) (lf 61026184060943) (lf 61026184060943)) (node (lf 1035941177349128326) (lf 936836688792412192) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16175177937) (lf 8707746005082144538672) (lf 16175177937) (lf 16175177937))) (node (node (lf 3825410057) (lf 878288799225069596) (lf 3825410057) (lf 3825410057)) (node (lf 417811) (lf 6862945485923151052828) (lf 417811) (lf 417811)) (node (lf 1080978823360118928) (lf 1071971072536854608) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 16980599019)) (node (node (lf 105014032031887) (lf 1080971124496269356) (lf 105014032031887) (lf 105014032031887)) (node (lf 16845889723) (lf 9298023796645367906344) (lf 16845889723) (lf 16845889723)) (node (lf 106993846205060452603936802) (lf 129751499767816) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (lf 3244301))) (node (node (node (lf 1188989885655097350) (lf 3424585) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 2751782921) (lf 1135039060579942512) (lf 2751782921) (lf 2751782921)) (node (lf 106115691421873) (lf 891811141905858572) (lf 106115691421873) (lf 106115691421873)) (node (lf 1957999) (lf 87971265249306) (lf 1957999) (lf 1957999))) (node (node (lf 114910844559497) (lf 3539325) (lf 114910844559497) (lf 114910844559497)) (node (lf 11745419407) (lf 864793392700719162) (lf 11745419407) (lf 11745419407)) (node (lf 876635) (lf 936845487502917680) (lf 876635) (lf 876635)) (node (lf 2007251) (lf 129754989428796) (lf 2007251) (lf 2007251))) (node (node (lf 85232590957989897410068490) (lf 1144021518205829148) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 516135) (lf 7084360458003596869660) (lf 516135) (lf 516135)) (node (lf 134154714497220) (lf 7305541231908302716936) (lf 134154714497220) (lf 134154714497220)) (lf 16980598973)) (node (node (lf 53330676293661) (lf 878304193998700596) (lf 53330676293661) (lf 53330676293661)) (node (lf 35738221912093) (lf 9297969755648862617644) (lf 35738221912093) (lf 35738221912093)) (node (lf 16443613413) (lf 8781343810401557757964) (lf 16443613413) (lf 16443613413)) (lf 3227927))) (node (node (node (lf 122891) (lf 3408215) (lf 122891) (lf 122891)) (node (lf 102266259734690) (lf 711654512695427100) (lf 102266259734690) (lf 102266259734690)) (node (lf 1597507) (lf 846775145766289422) (lf 1597507) (lf 1597507)) (node (lf 110621361574202983892762670) (lf 8781587012478017601562) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1946361875) (lf 107214061830190) (lf 1946361875) (lf 1946361875)) (node (lf 62126769446957) (lf 139647641436232) (lf 62126769446957) (lf 62126769446957)) (node (lf 15906480325) (lf 891820483057057843) (lf 15906480325) (lf 15906480325)) (node (lf 8121131061) (lf 8781713137456840015942) (lf 8121131061) (lf 8121131061))) (node (node (lf 33537051025421) (lf 1135014319085289502) (lf 33537051025421) (lf 33537051025421)) (node (lf 2023591) (lf 9371954881531346681884) (lf 2023591) (lf 2023591)) (node (lf 15034138776) (lf 84671522357256) (lf 15034138776) (lf 15034138776)) (lf 17114833137)) (node (node (lf 106113677893785) (lf 1026927929907249210) (lf 106113677893785) (lf 106113677893785)) (node (lf 139100906021021) (lf 8412580091001303466042) (lf 139100906021021) (lf 139100906021021)) (node (lf 9076870067985174806694) (lf 103363488743436) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3227941))))))
set_option maxRecDepth 524288 in
private def p45738 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x23543f5509d874211f2822c62d20893de62c086131ef2182284dc6130c2217042ff5099891213e425150978f621ef646a87bca12b33dc67c8382a12704ec02f509182fa388a793c3431e4d423e2dd86b70a8542362dd8542a1173df418650899efa0c22843c2e3070542163bc82eb0d2141ee21b907b03910f0e1a1843d0785420e1738f24a103260c4d682f5134d41fe1a183c2a0fb0b9c3158280a0f70db423e50798fee078a3f4c7e90222234c3e9507788a20c2283ac62f0de9022628780889137232c44d50598c560a0a82ac1871c2d207e41c881ea093152437a48bf917e1b5a7f0c5c7114f17a430548a385ce18ac82a408981123b6240ec193012d1f1645188d510e1022682490590b6a41643e280888fab23543ea47c589fa14147f040899df6416428a8efd0d6e38443e2854301963a8c28a8efd0d6e135c22880890f862224453881d0c7a0c342e3907384b6184a838c6c909f214ea837c37908f941b6364853a90bf232c42f506b8d6614ea3ebc8c30fad41a63f488d3108d3f860608fe09103232c44050658c5e4192833c043018e02ca832c62d0de9418e3f488d30fe5418602180bb0169417e173902ea0bb010c01480bb00e91fe641c87f8a0b71ac43c946278c52189c37a50598a123bd282bc45103d14156143801d0171414e234879ca0a307e43cb504f87520a1a826c4890056129277cc5090a2a3be2825c0f3021d412628b8e4c9e9b3d34451504787520a12822c225050d410e36e86e90ed5410624786f4a07f0d3c1f7503d8276017281bc189206e025a419c8d5106540ee5dc83c7176140e61d1847ca06f139c0b55035802a05ba7e4c4f5050d22be02180c70a8920d645788348f8b0a4c1488e1289b320e43e2408989b2022226ac4d909aa3f22819c6b10eea1a423fbc8af0fed40c631582b3050540be3158690a05b0b9c05b502b8c5613da814c0b7204f02e4812c04301d9408e02180bb0165408602180c30165407e315828681130614044501d9fea21da80dc4e905be088c140501989d2138c2fb90178d6a1a3a80ac0c920270b7405a501188e61e5a3f7c8af0fdd403e0158076a01b1d7c3b286f4a017012425f5009a002021a803c6b10f3911a62348479070540162729003868e0d1401350019e6618fa7ffc5f7097d3ff609a81e100ee3fee12d830c9ff31e7434187969fef0b9c05a4ff5911220727f9c50301393fc603e818101093fbe0dc81bb07053fb60458f330c793fae44488a69fd3140404e4fe78056129a7f2c72f0e3619ac3b9435586820e7c1aa4fe380be1f1e3e388d30f5d3f86364854090db21b42704fdf909221c27eec0871fb714bc7ecc7c5107221e23d9c8c30f653eb61d0807691c33eb44704fd78f923f5646a88a29fa73af47e8c4cb1b350ebe19d8155075d3f3e19d83ae9f9b238c4704fcb8b1206ac0ac4fc981e605627e3cfbd010d3f163e4884991aa21227e1c1591f833ce43dd4fbf810a12547dec7c5107221427ddc85711861f2a784c71d1e11210e421884511bd20ae471882a9f73176437a4fb7829601ca7dac14b04293ece221868e9f631c3c1ab4faf84863eaa43ec8db10f9379e6f38de5098a37a27d6c8e311893eae1cb8fa38e323e8a0e3c1c704d1202e45d880a9f5320fc464c8cb11913e9e0a08fa58f52233a1acc34106b13e8e1348729038f202c45d88cc8387070c1bc81c69f43079445ec7bd11aa1fd23d5c7ab10851f8e46587e2913b22ec44e47ad8f5a22f436b48218f5a20841b24f9f907e20264658808912f238c44b48b9917622e23f2c39504d2050440588bb0fc93e7639e86f49f371c4c1ab4f99829601da3f3c4c518591ea63d487e69f2f0d0c39087490de93e4e38e85bd1f250d4e1a0835286af0d041ab4f958e6a0eb619d83ac9f2712bc2f747d9915e1f621a8c34106a13e465a08ba707a22ed27c7c70d0ed53e362108f8b88b63d261b28f4910753e2601680969f0f11dc23383829f0b2294425c8c310953c8e0168f22897f122c25f4f83805a140404c4f81851a021c7bfc3071efb1ef446a88169ef702cc05a807500e604bc2208f79874a3ca27bbc2d30d1d1e9604387bf0f4a212c24b4f758902174c24b425184a609443474f738c3e13da7b8c2250de93dbe15486569edb120424b823d1ed7213c401c88910053da61da81b702d13d9e15f80a29ecb147c29f4f2f9e5e021a7b1c51d0d6614fa043c07d010d3d6606c8f589ec31afc32b4f5f84ca3d762638f5b80720182051c07f01453d661508f309eaf0b4405a4f55803a005c7a9c27500e93d4646d88be90a7234c4294f4f8ffa3d3646a87b09e971a6c31e4f4991c620827a3c2b50d2e0cc27a2c025003a17dc25f4f35804a005c79a4f43807e028a7a0c4fb0d5a3cfe28e853e9e7b1eec79dc8d30f8d050e0a183829e73234c3f44f378fd623543e44f3589f21292799c8a711121f0a798c4fd01313cbe11d8f2d8f7e1ffe46187fe8a8b147c05a45438a86138c2a24f2b8e061d5a446c88f11193ca6391824f07053c9e21f874907853c9629280b89e4714042524f218846076422d4f1f8e421a1c78ec2550bfd3c6e3348247058d3c661c6839317ed3c5e2b681270b013c560468f1383fa0662788c31f1e1f02341594f0d84e609b41c14f0b870e0f1c22a4f098b7a17b2393c7190e4d2cb61c383911659) (q (ReplayFast.packedGroup 6 0x46fe2e38496a37b145c89551bb8b1a0f040b751b98546195a878c61f0a421aa487851b7a2d61f1c02e50df8a2e437a8dac51721b946ce30f90d2a3630a34132919d1eb53eee25b8fbb1e8546be1468265235b021c84b8060a35718941518280a353013c29180c91ef602d416a8fef08ea469e0a6821aa34b06d405c51a38b161bd2871c0c921c60b7485481bb03723fbc7868475066946860bd911ca33f0a347af919da12e021a8cdc7c90f961ef442487b322b7456c0435115851a021c79e9114a333140c01480cf232f0aa404c51958a4a408a8c9c2a304ea1b04198519189fe1784826518f8c4a0a8c8a6518d8f7a022a8a5c02b2295462e3b186f4a31316e43ce51878f76022a8c2c5b923071e748c0c79b0e7a1df28bfc7410de945f605a81ef017145ee21f87490ef93ee62ef8fb8a2f3125c8b2c69722c945de27184ef0cad0d9644e8364a2eb0ad418351738d7a195a8b8c61f0d5e195a8b7d07f0e861b0432c516d844a0a128b5c519222945a607991678f921fac44851658b8e195a8abc61f22ad458e2c4886d0fe205620a4c55b0aba1bd20a1c1490285458642884d90109457e3dd8084a2bb12544298846a2b7131c7ad91598466125a8abc6ab0cad3dc621d907e82cb05942c5858d1ee20a128aac85522a71ef40425151826a154c088514f90a61eba8a6c4ff0d82178432b514b809201ca8a4c5b90b01451e3a583c2825304a40968026a28b3cec05051438f9202828a0c74f0c8144fe388855ea27b03541509137002e025289dc6ef0bcd44e62248214a26f0a8485551358bee12ea899c5c71e4544c625284a3225f156c38885db0de944b62e384a4a2570ad40515129847e04542e385530951449e0248026a24b15c425e5123843a411a890c281050608741d487a30fda057288fc21d209d435e86b8496a23b03cc0ac511b829601e288cc0d5222d1f763ee88a89f1314047c4511785423e0a88ac0331ecd444e3be8794a22316e42bf510f82961602886c0db04ea0cd2885c5610971442627682d1016d441e291804f220b0ad405c48eb906223aa881c0170501440609f805c9f8706ac7e150ff8bd2182287ec8b10cf143ee079815ca1f317a43b68674a1ef3c3419a50f58c5643ce29090f18bee1a3a877c2d1066943b601980a0a1d70b7405b50e9852a021a873c5210979439615a9030a1c7032416e8525016d438601990df8356028286ec033014542d62778280a15f148c0278ff6a10b148c02780b8a0db1ef4043505f829615fa819c5f904b13fb615f8f429f9706ac448800301413efe30b82bf0cf509c6027883884d709ac13883829ef7148c02780b29e2f00cc3dd8f3b01453c2e0cd88e38b123f0a46dc86b0ead23661d488a38a4a228a46ac0f302e62242469c0431ef5232e03e8fbe918701f47f648c18e4a3c5a45fc507216922ee28390ae8f4b12043d248ab8a4a421244ac5b520d9224e3149032912302047e545ef8e3a17ba2f8c71d0be117ae38e85ea8bdb1c742f644958902125224cc4810931126e240849a892f120424b43b186760ec21d5c33b07551cae38c872a8e531c6439445658e3e15923b9c71b0ee512e624184b882bf02040af41578102055a0aec08102b9056e040815a8967120c25944b7890612da0acc08102b1029603f80a4814f01fc05340a180fe028225ac4830969223e20f8f0a810b01f4042408b80fa022a422c52520bd20e62908ffe906321144184813908a204a406c84510191f7e46587de8f4f20e43d34805907220123f8c8390fe11f7641c87dc8fa320e43e844e191aa1382008c8d500211ff646a87fc90c7223c431488991762252430c8bb10c1221646d88be90d7236c46c482d91b620b2407c8e3101d20de4448836904f230c4134121918604823d1c8c30f45215e46188569047234c411479f91a61e7a434c8d31155219e46988848daf230436b45bf912616fa413c8910b7d138643484e0904b21ac270482390ce13821b2c82706c91f7e41283648f43208c1b241218fbe0482008c7a100211e9e3d380108f471e8c008479f8f3e00427a1c51300fe3d0a7f3c4891fcd3f962178fe48987122c26144bb891612ea596c39316591df6390877c8aa312342a844a38912128a07ec34701f93c763918f1c8bff1c8c2ff44c18916130225ec48b0979171624785c48943122425044a9891212a2253c489094d129624484a49e8b14847a2456d8e4a15b2854c5252151419e28f90669e47122479150db8192436602785231ead3f0e03e817b01e63f0c04550d790921ec286ac6cb0f35434e29084f6a1a306cc1c150cf833602c2866c2d5070522c644488b0a197176c2f186f4845308a408750138a4a404a864c2b50cf1431e06d90ac8f4b0a6c2e987a4a18b1d0c14250c380fe1ec43e4805f014204d40cd8212a17b011485e50c188ca42fe16d8334914f096c45350b580fa42d285ec047070542ee30b867a90231d3c2e38642858f0d9441288cb10220b1a85ccf850c7942de0148096a163131485885308f7320e43dc50b5a16242ba859c561026a15e2858c8710f7a0212857c4c90a6142b60a5807b84ea01e603c801300f542ae31582d305013d461b286d71ea2208a854c04d05d202d2853c70b0ed542960de83829df3143c77c50a384ee0e0a850c2b5060520a61b288451051427e09a85808fd7) (ReplayFast.packedGroup 6 0x3f8e28680331fc6028a9bfc6b10c254df617082e507054dee2ed85f323cd3f2e79c8f3b0a2e3f2a43ac7ef10e94de63de88710a612b76299859b15b93e9635592e282833e940a053778bee18429bac12b004d4dce3f787c101154dc627a84ed0e461c8434a536f8e2a0d5a75bc28d052e3ada9b6c441087a407a472c72f25fa1d5c43588e49f3f108417a82431f3d4dae17a82431f194da628680a4a6cf143429853659fbe14c29b1c6f90ea949ce37f9272a6c31cd43aa535f919222da9aec82b11ad4d6e7e38494a6b3141c29853578e461c843455355806601829a9c4f509ce027400b8284a6a3014425f4fc59f8a3d0a9a7c5990a5d305e07991de980703cc0be91de97f7305c60183d317f5477e8b391dea69b324c7a18d26a69742f403b53498f76021a835c51d20d54d1e30b850b10454d1634f8532a28b00cc8a287baa6870a5434d863ea68300a40678072a67b11ec0a5933c900f203c403533f807e12da99ec0db04354cee0bb829501154ce62748286825b04b40918072a66f01cc03a824b249949960149264a66b147c29e5001a002022a999c46f06654cc601f84b4a65f00ac469532d85524cae3128284a653149481053279e4e407a992cfd90a654c8e27484e7076e4c860b7931f80420a1298ec03909694c6e7ef8494a4bf04ec0ba80f302221f4c79d8f3924bd3e7e1c78f9ea6330edc0b752658a06499298bc52520c1197637d87268cab1954274865ca62b016c7d54f9f84d23e7c22d53138236075c0a0473f8e7e1d0427b531183e602b40e4530f885e1dca986c2eb261706ec05b5309809220e2983c4c50a5d4c1639c8fcea60710cc83f5301838a072c0f792ff809e148c05a52fd8e5e1dca97dc049097a15cc0394fa59f4a1ca297cc42508ad4bde2118456a5eb13e482652f388220d52978c16107854bbe21192ed87261ca4975cfa908ad4ba62dc857a89af135c4398530a5cf1a7c45d52e58a1a14c495e80a2a5c7187c32c52e181b2026a96fc6bf25bb13ec29d529d80fe06ac2c4929d01414b6e06a809aa5b30a6c04352d78d5e149434752d5a56a22ea969c4450ef9438e35a90e2a5a313d432b52cf80963e1a966c7291f521152965d2b90a5d4b260a6814507054b1e8a287aea397197432b873f23954b162f09156a58711ec10d52c188f60cda95fd14510dd4af63e88878a577208c437514381e6450a402c80511514ae63dc8878a56f00e490052b590ae21ca959c63d25633ccc04352af9fb2021a8b1c0f322c54ab6439852ca5570c1c05292a99e762052953c517034a0292952cf3b24fd4a8e00d8076a543229445487b30ffe207c11d830d000a076c02e529f8c3e1a4294ec7d110d94a6e28984c721da3f1424b51c18e260d4a87ec62b2381209687e8824a533125c427885110061ee411d9297800a0182943c4c7250d4a563a1907ea5230a3c9484f4f9e9e08ea949c5e11e45465e2819196a523185c94192529ed73dac11d528b817e4a2a947c25b06614a2e150928aa51b1ee4030528b85a2026405a84e92513007414052879ebe174c86b528580060172941cfeb10494a062e9849aa4ff00fc28980a0a4fb15a425e527b84b601e293cc37d0391408e811844120c149de15f80a4a4eb02341404f51826e3d42469c523009212fc46984bca4af00a492b4f678a323d9a939c38d0e5149c60a79086a4df066c0ac526d8176010c0148072a4d70444001805ea4d306f40df90a2a4cf21ac3aa526581a23d2615780988bcb3d2422a45dd8bba179437a50eb817e43aa931c67924c322c43e7525f8066135292ec19d21d9496e150809ca4b300b4280925781a20a8404c51438102120c01f819d0022450a92ac5150cf1494e2e98f4aa4a3171c797524f84b608e27a5c6171e9548f6021923ca14709bc851524d829e051c1c1524b828e421a924c04300e601d40a7814704de421c1c181bf0161491e06282d12325433605990cd016949162498a10a48702143dd8f39248303cc91a523f85d20bac1c1508785be421a866c441219948f60628f56a477454c3d852398f7e021291bc6970c2148d60cf92338b120562114c2290f3d48060c09200a4630bac814522f809601341c150a5837e4292900d201010948a6039922900ed48b63dd8f3b242948ae1e08148a0c7418c0f2522984ea03a2913c821100e09a2912c6910c021a528d9c48b2365488e90581e524431fdc3e6521f8bc2128290ec0530705486e3dd92199e76482e28b920a89ab067426a80a0a42f03cc0885215807e144c9055213807e144c0ce817724230284907cf3d010948362f4860ea41706940505209827629a2903c03300bd47468e88084a40b1ef47f852038b8e4502900c7bf23ff1ecc84951fd85020a1412591fb88760bb28fcc5c722e547c628191f0a3ef00b41548fe8a3eb00a40678096a3e717dc30651f1855202728f7c50301aa0abc04d51ed8fb21f028f5c5fb098147a61468086a3cf08942e251e5a39e3d0a8f1c0db00f547861668280a3bf145c0d580a4a3bb1d0c1e147e190421f840a051db818614948548fef2041476606191d780863fde2928ff6a3ab16bc10950158a4a40528e9c08723a33ef424b51cfa0da1f228e6c6232397188437a51c98e260d62448c0f302f622428e3c4b7056a17a434751c588920c328e1c6230c4205228e0c2e7050d))) (q (ReplayFast.packedGroup 6 0x54163618542aa070edc98f8168aa0316dc07154fb853653eaa7fc2d327d93ece7d9868aa8e7478c366827528e6150aa7ec1b708ca085aa7dc33d067208f2a7cc481119553de35e8658a9eb00ac7f3857100ed3fa60168fe8a9e70cfc19c813b021d53c62a98112a9df00e49c254ed8a0e13249e95253851e494aa75cfdf0a593da60c58f68a9d318941d98282a9cf0ac404c4545818e1512a72c4fb0d8e14faa71c6070a7d538615f8f80a9bf493403b4fb78086030c7db54dd8376428aa6dc02b1ea5536628d84bca9af525ca6ac8752481534e464882ea9a3009414054cf85523cc2a66c4c51ee94efe06993bea99700a415080d1012953260b584ed0165413e10e82b5209d531e15a90dca98b145441254c3a12e018a861c033218553062a9935aa92f1424a4b54bf8066482aa5ec7ad11ae1d5a820c48d208149060ba92409657043459554bb8f5a235aa5cc0bf2025485e0ba9216a96f00e484954b5a7b222eaa59c265281952c628d853ea95f0174002823aa95b1ffc40c54ab8a161a64298528f856a4a3aa54c62b0d6a3ddaa53c56f097552962b784bc9e7f1aec79f54a38b8e1282a50c5e927a5527e27f949d8bc2129290fc4ff243d526e3128280a93300ac2515147908e21444258f3b0f7221cc051806105ee14c20b3c167228d3dae7b58496a92f16c42975331898e4cc2a4ac51701414a369468850a927010c0629012a4470a3404548eb834a488a2a2c04320ce4cdc2a2469388561ce41d688eb0ee51a3634984ef0d191a260c38da48d0b1a1434484f6a9231cd43ab548f82f63872a42c7012909523638a8354a917091c3348f08a9130f8431c8754a90f0e5c39454858c721cd41ea8754a9070e645f25481872e1caa0e5c12f039551fe4158f94a8fb0e3ca3dc6ff259951e637c8728a8ef1c3c1a9547582460702a39c20d066d51c639a8fcea8df14348a2d145010951b641d8fcd0ee551ae39494698eae519e43588c6a8371464a0d4fbda5b23ef49404f2d9e5a08f2976c6f925d948ee019923b00c148e61ce8f9a8f471e8c91c54658b8e4742a31d18d0f91518601d803d0fbd471e28991c6906b20d43e0545f8ece1962a2ec7b300b9516e4868026a8b306d40c49037012e006c27180b2a66f110499b412d80ea04b48514f3181a63cc2a2bc30d1efa022aa2ac25505d9514e1d28382a8a30294a27d2a90611407680e8308a62f0b9c98b520f833a05dc90780a4a89b0c1c1c78308a8970a2c83b54498a9215b2a23c265051a0c32a22c265060d510e0278026a66b032c99a544184ca40f2a1fc28b27c150f68b582bf287545a60be916921c3145c870543ba5520c1aa1cc0d7054a026aa1bc2a5013950d61d2827894db04ec536453d8b6e14f2a19c37d04f150c61cf8350a85f04ec9e1542da40a21c2a15c62b0d2950a61c1924d04ee01e29ffc04f10ee4ffc45884df0ce9506ea0d80a2a84f036c88d5425809201d2a11c13503d950860808010a83f13a414252bba57614b2945c2a12515068601d81a101414b1e963805ea83b066c09a8214a8371f3c458867aa833146c80554178a3614f2a0ac02102dd504e09a8062a823066c09a85af0431503e28680330a624ae4030540d899222ec95c8f5a8a8b010c2a24f3180523cc2a05c171004209faa04cfef0161501e15f8f7f011550160c782ab012906ce07c81b302d5500e1ce8350a8030a940c78094a7ff148c43b886f1162219c2d485a50336158405c84c3056a17a433e53fd817207ec05a53fb8a1214ca9fcc5090a614b4627392d0a7ef0cec2148828a7eb09149f9c5bd0bdd4fc60d28be2a02f149416e9016a7df142c34c8532a7db0edc14153eb8d7e4fa627d853ea7cf142c29851c7807e3cec42991c701454a2e05f82d1251602640098017216a02d2945c2d109c613a4881928aa7cb0a8428186250132005c8b7c281050a0b3c8b753e38a060ac404d53e188a20c329e5c02901a6146c97d93caa7bf00a49de53dd80520a9479853db830a022a9ecc7c50c794f5e2658494a04741848119336a7ab0edc14253d3807212da9e8c5c70aa64ed29e7c5b50a851b7636e855ea79b16d42c053cb89fa034c29e53c981c2150a9e3c6ef0dba4f1c27c855ea78f1bbc36e85c1094a157a9e2c0fb0aa14f0e13280629f833f0404253c18ece19529dfc4fd216d47ae02991eaa43b014490e53bd8a02128a9ddc06f074a05429dccfcb0f754ede28d856ca76b16042bb81271ef2184c1b4806f02a122f60f688bd1fe14ece1a7828b16953a560c381811d294ec60bf8fcaa75f00b425453ad80661434965d2cb00bd4eae4608576a75300e4263805ea74f0c641404fdb9fb60212869c48b21a54e960c081831c014e8e019850d21da1f1c9c253a182ee02129cfc04f0a4612f289ac52122694e761938612a73708cc11a83eea733132c29753978d9a184a9cac50b0d3a14c29c9c51326614e46286852ea6e7001411c4b11830e0212580c29701152a365458a8d09262a42579caf31602124c5884be58dfa1ca255fcabf0a562af2572cad915da0f1c5724be380664b1c0304be181e64dcc0ae4bdf9d6e37e25e8cbd117ca2f7c1e38be297a32f445f083d317a52f461e683dd17a14e3e7938690a71b048c0e5538ba1ae4e129c4c813113d4e1e7ef852ea70b132c02f53838a1a028a9c0c50926f1) (q (ReplayFast.packedGroup 6 0x1a749fd55918a462cbc81182cb04e2308e4258873184637ec6f095838d324fea611c84b10e6213c7f5869f27f6494c6f742cb859634c4597c4cb098a2cbc6228c23183e30b434f82712b223122597c6f10dc212440218b2f18be349c05d80292006179c630c5d3121d2cbe021848b200600a463a8c5318a21a7c13885d3051e31dcac18f4a85972cbc1658c612b25427e0f185af213d5686401959f8f6652baaced0351db94d4e9a98642ab273bd42638db8ab13002c08a4ec39b32131c7614c618596010c63080bb00524174811807304b609bc13b86d78a0a138c27785250c37026414480bb0086051c926835d1e02120430d8e8b1d9e1b5c732461b8c3608748438287087a02c230dc5d30c3608ec7568e7f0ff64a4679c9240a4630204744c58918d139e611190329cef49342c04c6989024a42630c2cb1c2d3176021852505ce18ac7928281037a06fc00b822321462fce634807690ff09bc43ac5f90c21204e07c8170859713142658b2f1b662cbc1658363817600a481184e301320a2429284ef0a0a417413b826f04b6010c03984c50902051c926835d06c63b1c7648e891cc61b5e30b959486c713141b18ea51dfe39dc2d8869d10ea49021b1c043098a1a7c1b19087016210f4143821d0c37174c929880504750d8e7538e7929aa4fea1aec02901764922165c4c5165e12446f38e131be61a7c9fd886f10ce21c47ea85b10a120b2c29292531c290b2e6f992531be6318462e809f1c2a0b9c315902903364a042e9958b0aae155426f86190c361b5c3d688850b4e16a440988c510fe15943b6836106c60d7491282cb0e522fca634c14f249a42949184b2fab122cbc63495931e01566e3f592408fd304ec920817501e61fa2ac9d5931d9540f611d80052079555e0409556ab33067cacbc5890b4d564e13884811e06185c28a959324a622845988e7aab2b02042c4886d0fe24902ac9cdb9206a3b74ac98ea880131ffc004823aab270a4c34d845104ca494c9a9d593061940d615283b7031a4c8c9a990350139564e7ea8816aaaf16244124c698a46013c25f85e904e203b470c8df51c364bfc34d861718cb0ad428a86792b0a22b2597d5890a46408c70c82710a46408c70d86171bea1a6c6f48057009e12fc2fd85e90956120428a85d324a622844348679056a0ae415e90291662376c85284d110b6218c4678b2e96630204aab4b2f98ca31a41c2814f10421cac09b8b310c022cbaac4c523009e12fc2f4827109965624a948d9b099636fc138804f0a4612f4ac78d8f0d3e56469fd958510e1563e34f85610a46013c6c985090b624fec438887710de3f547fa88672b16137c2d385a50336067c05c8d83056a0a3ca2583091b4e0744152818d076e1a4c5a6558d887a0712ac5c5d3051e18f2a94c0ed1aca356c6b18d5925fe1a6c28586172a51562629190232b0e37daa94c2b52a51561e29190231c3a561c30b850b0d3e148c811804f097e17ec2f484812502494c2a988a11fd621a443b86790cea0ad481493fb0a6616bc2c98581268e053c04090a51bad561e34f85232046013c25e856104e237bc28485b127f621c443b886f1faa3fd443392810ba60a3c31e864309be1c0c2d385a50336069c81482b528962392ac2cfd524a5408e02180bb0052408aac1c7c527f54f669ec93faab0321a440a55298cf254a49fd557f830a07a296bc61f25ad55f6754957ba48239eaabcc2d9016e10dc199557782f6060472f5575830a55aaab9c4e709ea1962ab8c0c9009e3dec0dc90ccaadf1c8c392804f098555b60da816caad7061c749556981920b640dd80b0aacf142c2838db6aacb11d41398336aac74abc29851b98c4a46e2ab0c50b0a0e3a9aaafc4cb098a362aaaec72309855476271951caab7144498e4fdf9fbe525aaacc5092aaf16244115555826a096c03155538276424c001810eaaa3142c2838efc82b716240cf815aaa9f18941688282aa9b189416893ecaa970d1c1a1816eaa9313142985547898a4d62aa2c6250ca5550e0cd876d0b5120d6045883507d14cd62db9334aa8316d429d4f6189f63d82a93c0c72a4d54fe3898354a34716348d14f71850a3dc4140553d8f7a21c49fdc5b127f5540e3129502aa7700840b45539a64a0212a9bc725025e0e0aa9ac41702c21072a99c7230c154b5e2fb92d6aa6345ec3ca4b6b96d62d943358b5aaa5f3c347c3832eaa5b189496b876708e21954a95c603065d54a6434886eaa4f147c9f555258a3e48f2a91c4c51fbe4d62a90c12321994dae1c7936aa53b145c94e51438a26450a26ac17509a9059627a8164a9131c04a44547d860251f29f8c51727e14e2e265938a9f8716247e14be182f62f82977c6f925dd3efe34d8fbea8e70374a3953318a264cc2a8fc6fb0e514b5e16e92d6a62311049884827890e209a2dfc4870b7d53a615394e8a9cf140ca73545989f252c2a02c0bd28b14f7606a9404a67f144c99f537b81a64f72316c62d26f54b8627e92e0a60b10ac982530d8a4a4c32875c52521d542e685c8496a77b00b49de53af8a024eba8f3c62d23cd4dbe1cf936ea5e71c3c979551d89de1962a8dcf3702bd21d643a8532aa333f7c298551788de0cdaa8ac79f0f5e01827efcfdf092d544e21e951182460722a87c17b1f81543628d93eaaa17037ca725509886a0bb2a83c69b0cf1) (ReplayFast.packedGroup 6 0x3dd2937ce0f223b3b44830911d255a41fc28480bd0a6221c443987eb10921ecc9eb8e8104ca3d7c2c480f300c63bec084926f1ef54ab60098015017a06d40c494c8a23b418483f85090a6221dc7fa88710fd6501405e8e810b1252cc77d8f7b25fe066c15a911d012a0a24a22511d82e6447283fc69d1e0d418605e95af017a5014ad9801d20c21a5c1739401264e2112830c5092b66013c025801d280a02f4854930d06ba0b9ca00901f068641fc96486eb0ada15f42bf85530b5e53ac9eb469582422f9c34a8d9b02424ba45f346958d2a56c497490608d2b1a548ebc0bd23ae0b9c97f8db28d2b56c4974869520c31a7c8308dc08d2b56c434f8507095602f4292930d21520d74173862b1fee02dc009801d0062012c0da9401203e0d0c793907f25921a5437585e90ada12dc2bf88570b5e4ab2ad9c0bd1fed56c69748dbeab5f004c7fb52e980523eda8ebc0bd23ad2f9e09092e917cd56b6851814300f14ba626584c51c223584291804f097a15a456a80c30296408403c81bb18de428a6edc2e70d1d2f9e6fb85091bb6013c708812117ce4ba470e4ddb8a122f9c0908e1d0d3e1204298887710de22c4ad692e91c3e185c5988e111bba56ac0da85e91bb556b697482711c214ba634f853110e221249eb855310e61ecc4378853263a53bc2b0813525d142ce3d98853216556ae29184bea9af1584974510787e60fec10d4be797ce35827b5c41d04f610625f3cc6f18e604840a58e1d0d3e030c7b582b3051e01e45f486070ba62f9a7b5c1210296387434f80c300f209dc1378fef0a1211cc10c85af220e14b2165c26f2a6e15fa090c2cb0242535c7b5504b82f204ec1a7904a9ed73dac76555a984e23c0a7b5cdb91ed63c02ad1c6170a22208a94bc6170a2213827b5cf750ba60a3c13288511ed61ee494b48d98336236240dc7f71035535e09082cb29ae568cab78e8cab4f0ad434655a3a9ae3b42ac9c5e904b65642a6bce0f29ad563e1be8150a9af3abcac794d6ab231ac4305558fa92e21cc3d9942eaa87149417388452a8602e2864c50921914f8634f829327c142ce98e90b329dd213e01c884eab0717a425f54d79c1e36faa15d03524db49046bf410182021e7a8ffc6d7292d227644e88cc9a7b0204aac45638f66158a427c8bb0daf47fc4394121859604849368c6b1a7a33847ba86d7109d49b609082cb19d2383c6a450b9a20e14c230dc76b0f290d7629287210e460b9ca15412182423b2c09082cb06ba186c98b9023a0461a6c7815023a0c23c0a57dc6170d36308a30dc1211c2d0d760908e191a7202ec01488d31dee00a405d8d3900864c5c782851120ba01cc811825b074a09bc27184ef0c350486165812115f60d72830c61718452bee0148043092249b40a7814720c22bec8435061805202ec02190610162138c27584ef0132400c144905d025a096c21e8287043a42e28b1c08122c542e62e98f6a9d0b10dc203847c9bd3174c6f44c238ba60a3c85c4afb8dc21bc480185e70ba6288a57ac39d081a0d421aec12118460b2c1ae8ea50a0e3a3c66780290176010c82e8073204609bc92684e30a4a026475982890d3a2bd21aeced10596048401480bb008641740399583120e09bc28284e30a4a400c926809905120d7457a869d29ae3a1257ac25b0a622be443b86070c0a3fd457a8afb15ee0c1c32e85bd056a091c46280b1112e11142f6867115fd561e28585071dfd560e01480bb0086408c48390028ac721cca4b44d78086420a090c4d71c3901060788041026e158c09044d78596135c6f0956f8ba63f7aa94c5c70c1d441e43888491ee9432630b8b30a0ef048c1c144d78d3e0b2c26b503d852641da62ec19f18b938860c190569847010c2458c23017600a480188d298470b2c6118c751bf24c24710939510e22124ac34c2385963dd49848c229c1f1a7c26bcf750ba60a3c42584d7217137a630b90b89bb743248424cf58612318e0cd910698bb05e482b4c3190de4fea1b1c363210a10dc222879686c7110c21a879685970b2c1b18ad5165f2cbc61c84c71a392cbe26584c518612b56291956e86c70b2c1b18d348daf3fac92993171a810d8e39287230086130437286d906de12442628c631a52336c05d85e706ae174c1478ad515820d3c1528cf485971b5c1b195930dae0d8c16588510f72213c4018feb1e023b2c13892531d5a36f413285d3051e40f236bc36300862cbc05d802920ba01cc12d83a504de317469c86d698bb2cbc1b1802900860b2c4278feb18ba337480184eb24a641841738d3e98bb2cbc82e836304de010c01480bb00e60e9412d86d78dae408a597c363165e383c6338df51c320b2c4238f39109e3fac240850f24a6386c62e8b311bb618ac5f94c5d98ce37a430a8bf32482376a5f9c52505ce40a40218c5d037e06f415990a3076e0a1c00b822317e52cbe021848b0a462cbc811802920052cbe1b182cb109e3fac70c8df504e2494c70d43638596212c43984cb098a0d8c597955f1b6a56946cb4b2f86c6132c165884b10e6213c7f5804f0a4612f459782712a5236446ce95a31b8554a6a948d9f2b063612a94d2532b1d2cbe291804f097e17a4138952886c72cbcac883632b221314165884b10e612446f38e131be6569634f93faab232cbc165884b10e6148c81195911bda37e41388e212b47)))) (q (q (ReplayFast.packedGroup 6 0x4fbc76945c984e216b610984c51d8a0b2e10984c509960b2c34e869f0b5a41846e145ad8b5a0b2c34e869f0b923c1a470c70b0bcd172629180431ffd16b610984c505961a7c77d436391c21dca165c12104261314265848106c60b2c2e4917521d21f0c3dd87bd116221c413885090a46013c25f85e9097a158429985ad056a4c9c6e045ad90ce3ce403e9085033606d42d68593268e46846c145ad8b5a137c2c486751b054ab630b934727024fba8bac4c5059656c22e7c589234117260908213098a0d8c16584cb1b6a45d487487bd10e21f0c4588feb0f760a546178c2b00fa1204ab38db70a66185c9a38f4b0c7e1ccc2e785c90b26161485d8675110a0ae444c93f28597030c0a5807904b60b2c97f8f7f856a3e02669cf7f21d10b2e12d814b0186010c669829521d21f0c3de8feb1fea21c418382b5016a02c42828525037614cc2d782770596494c6954cd384b6030c0218d271a523e041378277056a50221b1c1210426132c04192ad21d21f0c3de88b110e20d8c0768cd3009e148c25f92ff04e217a415a932727f6364a993c50b2aad334e1b18121255a43a43de887104264fecaaf436382424ab487487bd10e21efc42587c311623fac3dd829500fa120402193590a4612fc2f493270a1214cc9c385af0bf609c456a8cd30ba64a0432185530b021d3c1b1924ca70f185c9a393818b2619d29acc04302424ab487487bd10e21efc42587c31fd6084c2629359197a562c92992810a12185475385530a6616bc1738f250d6216042bb887f1156053ca9b535982424ab4993d53d21d14ab6090828d25594abea1693faa55b4ab409080870f7a21c4957850b0242021c3de88710a664c362d88eaea55f4fec75952ad84261314090828d010e1ef4438827127f63a92944c18103d149be2c095550c25084e09082130f4a3b42918c50b2ac542ce14d90afa55e4d625f8c08726b61eec3df8553216514d62f494ec842704849188121042614d45f88271215e09942dc91e9051a1efc9ad87b30aa6504c2c050af9b863ade34a939497e32fc4ac3926f051a558a5f8d2ad1b7e2fc43e187bf10061ecc42593c3092a099414680611cff0014085823897e3021c17982ff1d6e0b9c2398bf08a6b0484109808301da14d4857828d010e14b43de869d10e2525c75945359cfe14d4937c69d1dfe467c6e145358a6a47a273fce7f24de0a247fb82e70c564a22937c0870f7e1ecc9e1919f02763a9273fcdb51b22141c73f45358f861efc3de8ff50f6621c49ac85351b6a3a949e181e1288d35de08494ee8a5b1424ab14213a61a49bc6bb814b018604840418509264e01e41378277053614b434c8ced19de16e47f78abf0426086420382b28a5b052c061807904ee09bc248852d033606ec0dc81b523aa1b9e85195370db21b9c83451d591c6325a296cf7510a2212c26c8873011614b40b991d4a64f47646bb530d9da249be0908d77029616e414694c10b0139862e386129aef04849378121246204846bb930d0d3a3984759530d82424ab634a93f89aef09c40908d7724df1e947478e73830239ca6bbc1211aee48c634f938121d135de0908d7724623a9477f942d272948c66bb95870242319434e8e7f1d65475e0c09029a8ca184a6bbc1211aee3a94730c695292d35de6bb81210106141c1ae82e70c5639845f98ec386860d1480f4e619cc239fe146815c9aef1494090808305ce40a46bb8ea502ee39ce0428d7d8f7a21c4a4b4d7782a6141c6328697108a11140e28147025e15f42bf85530b5e4e1c24a4c65a6b21a5643883c38f7a47a20aec5b11fb904860908d77205a02f40ae869509024ba41e18c651d9a3b0c66e8ce11cca3b3c0278523097e3dec97f861704aa06ec28a8b312592211c9408553229131961e1812102ba35dc974902d017a1a548eb8e7d1afa39fc26386170d3639cc0278523097e4bfc2f48c64a3af0f0c090815d1aee1a548eb92e91b72131c05e84811dea013c29184bf25fe17a415a8f030c2e1a6c040858929890f0e0908d77017a56bc0908d77017a42a49868525205a12441ae82e71fee500405b92ff003a012c80f834307864b2437586db0ada41a62af857ca05b4ab4a0250238a2a2cc20aed1d70d2a057481150118b7240420aec1211aee02f40ae852520590576090869502ba06d473d415d82ba02048eb869524de48c4781858920d148c62409230a4df004c09095b31aed05768eb869502ba408a918cecf0a2a4c9a834c51518d1408e8118eca82bb475c0908d770d2a0b9c05e8525016a00742c480f32802407c76e83a91eea05f4834815ca3af1a547804d7b831613d40b64d778d2a385a5f3c6830d0e182a34ac12109022f9c34a84cb098a35ec05e9231002600a49568d971b3a35dcad5827125fe020428485890bd2367c15a91d6a4633edc6cd51d78d32185c4124d7ba3ae131426580bd090249bc0098029255a1424ad8869f299236dc9188d7aab63132c6df526fa3ae131426580bd090250147db850924de1a7c6d9804f2993148c97f84bf056a17a4a6455578c2e19e2a64cdc11afe185caab526f89963edc6df51d7899613148eb517584e236ca830c2711b691a560908be720c21a526f4c6991bd144768ba92fea0c3418488e926f2b624ab4a6455b1a4de44748309405299314242408ed31cce4c9e30b8b31108e) (q (ReplayFast.packedGroup 6 0x569ab12d3932c47166493f42d787060b5c19a962188721a42b0fc6cb05b7398424b42d785ae0b6ab0ec477065d586e2e3961984ea578ab0bc4710f3958562388336ac271b3c9e74f778c563ddab08c7230c21583e0cd960d856a029216dc2db0705582e35a82d3066158267a182b52bcd581e13a86b508e25712a90d521016558167a18669267d580e0c28da49b0f061c6c356018302363aaffc0cd23a957f67868330abf7146c25f5415876e4fb413f84f5282957e67868612abef16bc2a155f585a6407aaf9c6cd0a7d57c64248109092957be04387bd10e21eec79d850d2b5257b687681d7272140be169902eabd7060404555e990a61eeaaf3c6cb2bc157961689084abc71b2c30955e188e20cba8dfc849237d577e286887110de21cc3de8f3b0f66021487681cf240d577636595db88e20ccaaecce6123a5574e09181509e2f3c5c04345ad8b5a574c36585b92b9e11ec3cd879d0e7a03248c1917b25a655a405b801d09de0a1a886c47b0d96443230dc6d90dc61c8430d55d7836a05c2aeac343068a0a1aae9c2d10b59574668d84c71869573e80a801d05ba0d748718343203d57361bb85feab97174c31e52b1a562190a659ccb119660e0aae4c41b1f621052ae3c51710455716169829f065d570e14f90aa9adb4ab46b655c180060452adfc5e70c1d56f600e801700e556ee02484c0ab7317d48f355b7830e3b72963c033258d56d6390868cab6716bc9c855b186820d0c20a55af853e0cb29fcc46f27f156a60439097240d557e2e391d2aaab1c843cd53fd8436048c10b4c39856a477a2d6d0c727fa555414d85b90d9616ec61c8dbd0c2e174c23d80870f863fac2d64c398d9611ec31884910b7630e461a85b9200e557c3cd873d04da1de478692c90b0215fc3868549025e1bd410c8225063e42aaa64c6cb0a4217dca64935127923c32aaac6cb08f61e94aaa829b0a1a021c3e187bb0f7e3fac433884b0b721e6c3ce876d0e9e174c94086430c82154c29584df0aee15842d255878c2e1a6431f55678c2e1a6431e555f8b72555ea02879caaab1e9426293fd0d9611ec6b685d3053616e43ce874f255a35d430b92b10c8153263659376a98b4b248885203a406184aa61c5670aed53068d18170a8cb1d3c3ce531ba63614c2a09d0c71ae14ff69fe829b00661b2c23d86310922021c3df87b30b721e74a02825b00ba04d42c091110e1a50262a4855ea80b4f0c3858612a7fb1e9426592551ca54fe614f8332a7930b6c3bc868ca787184c30885c10bcd4e1e0cd8214a70311ec9b2c79b0f3a4d6639e84430ef94ab629085f72951495636585bb8b764f22918c4eb09ca15028ecc04f0979475636493cea3031c6c38e8674a2831b24309507595aa3492744c287208a41d272ec6990a164d9233bc6992461173e0bd9023230d084e13294c323d1048610981211d9516b68a0879c824304842d690e90f8622c47fa8feb052a3a242e7804f1cba185c34d93430e9e460415a8309089256ac2f486770eda16e43cb51818a46013c84292ff27fa07e4ad585e90a2a45d633a90618eda1e5a829c5b90f3539f6239818b042916b6090828d0242021c3e18ff5042616b42e78e8904e236ec56a8523009e39f4ad585fb097a15a469c82e31f821a5c2dc84692302414a7e0c2b5288939f6842819b036a238c73e4e898b9e16b41098121010603b497f82b51e0243a43e188b11cba185c34d804f2b5617a492a4e5d842656a42e7c2131dea173c94385ad042636e2080c10100bd1b9e2878b308b9f16b410981211b76467c77b45ad8426048424880430b9e030c0a585ad0a4612f47bd80790ad2066c0dd81b51cba0a5413886e71a7e328c2e986170d3605ec4614e5d9cfa0a3447145ad8b9e052c0618213024201f424885ad00f2096c8ec8ef91cba06ec0dc81b50dce34fc7448ca29cbb0a540a580c3008602c415a8f031f8239740454fc18d3605cc1088449060a561440b46e784ee09bc0a586e68b9f173c10981211f8216b27ffd0a521093f0687487c31fd60a541388ffe9b2f43a43e18feb052a3ffa165c1771f820b2a6c1cd830501173e10981210b5a365c2e790e91d5a39763e18feb24a52fce92988a909b247a22e7c12123d2365c10981210086331466080830f763ce4173862b1e4a2fcc0cd85cf1cb9365e09085ad052a084c87487c31fd6365c26b8ffe9b8715b42be4d97824216b487487c31fd60a541098d9720c2370c2e985aca0c343a43e087f70f7e212c2e9849b0aa606040cd86b110fe34d40a3813503ca078c2d784490aee1e6c2b687790de649326cbc1210b5a43a43e18feb052a084c6cb8fff8ba6370e7a58f029b2f04842d6821321d21efc42585d309361eec79c84912afa06fc0de835d1b2e34c48514d97837a154c2be856d0dbe1bbc2f3937e9b070edc159461d8c3a161c41145ad84263c02165c1772469084e09084810426132c26282cb0b5a365c6ce804f0a4612fc13885e91b3e142414d85c98c2e1a6403e80870f861eec3de88b1268e21c433a85930a6516b61658121008616b42918ad5097a15a42e480c30296408403c819b037606d46c190a3053647526c1cceb2145172609082cb0b9216b42408ed125b21ef443887c311621eec2848523008612fc2f4807d1b063a4434c92ac9b07048416585c91da24b643de88710b62) (ReplayFast.packedGroup 6 0x6d405991d789da05c286cc6170536173a796c2a32a9d198e2c4819f02ee01f428a82cb010a00343dd87bd10ce556443885a90cc64fea445d5990fe2222a700d24d00e52fb69458e0097af060c7964ba197ae2e8411a8bec9e5b0d3c0874e01a18e031402194db03ce3824062804329b6475c0f38ee90086031413a807900ea005470086cb008603140a78147219a13b46ec924d05aa02c41988335038a101c1f9816e9c03380434c86170d960a6c13a86130b8e230c72ec1812ad5384e23793869c03031402194db03ce491c7774ded869e08f25b5c187069e3cb404547c58f8a559a0f3d28b03cd201e14f828283cf201ca4981e71c3d201e863952504ea201a5b1ce5d1ee9201e0628ded00f2053c0a3804300ea005c92381e70922524c91e82d121b2201c27780b11bce0a7caea8287205250c48bd843d0706071412c816116d6131470c8b631db92dae7098dfd16c7174c1a7818316d618045b14ded83ce385c92381e70086031403c8f55028e48f4168880709de02c47538287051250c421e81c502c237a46f68e01274a4a3aa8bc2d12355542e3f588870b51539626f85a8a9b3212c24d54c7833205aaa58c57500f151cea1880789bb3010c06282d9016210dc19a4dd79bae060c6ec539782f639aa9c3c2d12b5d35566a98d550705444e1d383590db61c3c88950b5a38251dc32a4b799f36105a162c2ad05892d7615686c52bb52d0e09181c4900f48f416890b4858b1b14b0a41e7a18e0b4424881e70f4a031402180b509de02c413a8079028e053c7aa949300ae0bbc04f92472baa3a9c143902906a23a548bd843d07060714120816116c22de45ae8b43071210bc162880704d1079ea9281e6a4f7493493d51d7915e0b54062851f29ca524c13a86cd00f240a42a1909b0ae6476255fcabf1589079e16881e6a0531c8c36c86e52b7d079e06281e700863d5405a84ef1d4f0a7c14041e7818a43640f34ea5a64a021a0f3d247018a431c021949305a202d405884ef0d9640a40cd827500f204d47aa849106620cd41448449050e184c8bd85c7280a1e4c2d7808b0f861f047f587f703ce3aa42628ea52ace3a9a814d5b72aea3d062628ed8845f0124a6c410381be150a07fc22f0d8203fc13a810309f6037ca58950b1e8240a4144955f272d40a636083312c521764739cf1d0c21040e07f822f1ce6040cb2782750d8240a48eb8ea8a05309d436091d70a1a0a2414b86251d2659342e3849723a2211c0b995771e76540cb0793ec9ce703fc13a822f0d82431c7398e2720514a3e1a78b609ce71b048638e2f030239ca45ec507260d040e86380ff820608bc360928f01fe591c2e391d102e60604344817b1b1e0ab445e8d7e81ff120403e80332cba59649c385c701fe125a9c3d647045d4a3e11781030d82591c2e391d1030216ec71748bdaa2e11bc1db92390829089e1a78bda8207089c6dc88bd0206597245ece53044f040c04387bf1096125c2e387bd10e24d6c2a9822f0d82089cb2193910b5e597461e8c411b6615dc30986090ace15a41368f0d0bea3e1c167879d0f36189415182830ec63e5a113c103045e1b046b882270b5e14247ee4227810e1efc42584970b8e1ecc9ad855324dd016611c800300b2043a081c22f298e040c1138edd030e59646dc4227820608bca6386c11b7259640bd8e7b02e60a2431293230cae171c1138496820708bca6388bd02063f8c0199659240255aa6c3c1811b0d040e11781031fc70a5c6d2410388f6040a45ec22f298e0a240418fe301ca22f41448fe30d82143494784970b8e595c8dc8173264655da7f1c28908de040c45ec6c11ce618940b9817b28e635fa081c2890d82120403e8033117a05cc9c384950212040c9038fe30f620ad4008821d2935389e0c081871c4d531ea6382971c85531e36094c71ce739cc8e854c7851205cc0bd8e230d821894a39d32328bd39ce2e393c0917b143491d808504b61eec1978f3b298d08be11782751ce61b34aec86cd04ea037c144833700f211242a185af026a1e94a398181117951cea398eae9ce71e94780965f0f4a39cc757565fa18e08bab2ac3b702e108be3d28dbf045e59543d2803324023aba117d255045e59543d28dbf2cbb021c9ad87bf1096125c3d987bb090201f40199355020308ac080422facaa1e946df8f012cb21e94117846f2cb7061c76f422f82e6120403e8033270e125c24a81090206481c3d8822f002159668e89657846648ea113c033090201f407fc8510f72481c9aa822701fe1e9a9c3c033108e21444258f3b0f7221cc9c356558f4a3962862d0c51ee1594e28d853aac731b04b1c56518d824f02b27c0870f7e212c24b85c72c9b09d43608612ac970ab432a876923952fc62838bf0ac930c7c30956478d8213ec8dc4c89990e322437a56458bd218429e0c2ad27810c8619083170501590e04387bd10e21eec4298f3b2c4a4e42b20cf3b10a65892b1fc223050d58f628b92c685af4d5c16b563b8b8e4502b1cc5c7237158de2e390d6aa2f0384a8b56358b8e3f7ab19c1d303ba4b1a232c465066d58c63ae86f4a51f211c4288f3b0f724a3ab17c25b08f60cbab16d3670d2e4a3a9c3d2070a1a4e4405081350b5e4e1ab15c7670f394a3e9aa928f21b93d1e01993550a1a4d9c051825b1e8d58a63609176ac4f096c19755a78bd2))) (q (q (ReplayFast.packedGroup 6 0xd0c1a08a87150a0f1c54453c185623fca935c08d033148d60bb8e74a4030a6c8ecd2d918c73cccab3403782ee00da000c001000e4d1a43dc4cb0f4919fe2249182806f3ce4811800d246900d601b8511006a542c7084037806e549401a4037a92600d4a6c813b009e148c34c850b0c2e12fc2f485b127de19fc43b887902ea22c43fc93270cea0ad4842819b03d6112429191d9025e1db456a865f18de37740df8f0d006d19fe34c93ef10ee21e43fc88b103ca318c9934035818a00d46dc454788e21e5201ac0351c2d0e2638986f4806f1b2c0278523097e17d42fd91d90ad2159caaf85732a9d00d601a85111de900d628a949303023fc43df87d729e61f043fb87b30f763ce43e188b100fa04ec30b94b52402018c9359553000e00dc01a87090712208c2a3804f0a4612fc2f484910c2e19fc8c086750cf210bc410887b0ab119fe0278523097e17a430b865f0d2e4f040f2819b01720ad42d0867ea783148c8ec8569009e12fc2fd8ad5278152d60278523097e17a47f887c10fee1f0c45881810276185ca5a86750cf21db415a9085033607940f184490d9616bc3cd54b5a92606047f887bf0fae53cc09d94b4aabf0e0c3098795074e178c8068358aab70ad43b6867eaa9f2b547c3954ea96b124428884cd296a2172aa7d1830f360b64aa6c445210952d629191d90ad2013c34b84bf0bf617a456a8ff10f821fdc3df87d70f763ce43e188b109b2060403e86170cbe4f040f2819b01720ad433f871b0b421dbc4368487001a1214088810f0e1222129e0c5af2afa34c49e08f8706d2460aa49d493296a54960628d612a171a6495754b5a9261444a5a8ee509961e9470854b5a96a3824a6cc13b009e148c34c850b0c2e3fc40c087c30f821ef445887f710e214cc2d784bf0bd24c9c33a82b50eda42140cd81e308924352a5ac4cb0d32142c2988871109221cc3d9813b00c6096cb0f54938a223bd40628db91c2e524c1e28ee9030202143df884b0fae1f0c7f584d90f76013c29184bf0bd253cc240807d0c2e174c94085570aaa34cc28a861d0b7e0a6ca5e8640a9273b747748181010a1efc3eb813b053a174c5eb800b16d54f06852838305b202e295bcf8723054a3eac38feb10ee22ea8a6c5c7229947fe26287a4a29b185c8a64677853619da8a6c699296943661558f829fc711dc3ce4e71899236226bbc55327791446945851097e31d3c3c947a3a9b21efa330c87110e61ef442487b3010a35dc9eb45118cc2124473887a30a2219840628bf11ac1361e01c84c510e221bc439884910a61ecc24b94ed00c2171c4534d1584b6182a5f8c039098a47fa3d1cdeb0a2319843d18bf1098a03143d285111b7e1b04262818123a2171c9e08fe28a231314288815c97e3131495b47a38cc21e8c0628d8e8f4713143d28bf1052e3abc01c8483051201f474995172a9a087472f95770f452fc626285111fba16bc5f84b4ba43e470c8a64661969634546c390d90cc237ac14d92368f4703cc3d15237a31e3aba330d0d91bd616462648511090601f404395630f761ef426c885310e253b4aad852f0cc2164443650d9a1f248dc264803921b148de2648039246e424a923c6c10bc2184a91bc7af10a653b42f48e1d0d82178430451038d9617849e04d879d52361c70b50b38942129c2749102a0030b4414f83b704fd3bae05c8315016536ae0cf92410b12542a6c3cb4b1a2a463c6c3829b1e01361e09d818100fa00e428884830cbe022c3dd87bf10a61ecc3eb805d04b608a407784890956031436596110c26184484d85e906fa0dac0268253097205440138561093e15f268acb4b1a2a463c0628d61018a361c6d58dbe9b5f40343ce4dab8536363c34c86170302022c80087bd0e9e21c49f785af08e21b2c3ce4d87818a06646c38dbf0d320a6c04587c31fd6559c2e386cb152659245a94d5d89fe1784360921f0ab6592a5a5cb4b1ce2382487c8e9a969736ac32f86c116961d9c2388795185345ec7964b4b818a1b046c48d5d030230a4255865f0332368414b834f2a2e0a8c1118b4b21360e7485a4dab818a36ac6d78e991bca3a74705c699099242ca6d7c0c51b5636bc7758e0b21f3132495b4daf9b5e00e495b8e0721b31a6484992b927cd36be2648ee89b5714446d78dab1b12357430b86991fe20a6c0c087c30f7a400446188b110e21d3c2e393ef0b5e1b2c3c990f90c1139c69458e709e93140c7a44e719dd234547548e171cc3131c95b4d15818a36e2537cab7286229ba684c2ad2a9916fe11085be997717a464ec25b0c21316e14f93ec85ab1b2c73041e78e1e0d62062c2d5018a524c0f38e711a312fb60158fb6818b39c416a81e718b62fb416a81e7018a2b54682848300860b4492380b11a2a06d486c8c9c97db0b540f38cbb17da316e9458c5a97db0b540f395251a12079c13a8bed10e21ef4043829b248e34525f6c723246e4fea16ac1e70086524c5f682d5274a345a867c8050c79222e445924085ab0b54738c0c50086536a16ad49303ce2fb416a928b1c190b56a92949303ce2fb477682d50536491c77942d5a926079c16a8e9f0086031416880b1033606d46ecc8e31ce10b560c08ff10f821ef43fb8871008603142d893fb0d2e09d46ec8079026a49340f282d5219d2fb65f68043251e4e96244802b20054a3e0f38d0ca47b) (ReplayFast.packedGroup 6 0x2a1e291848b06860d040548ad115be3dec32883d109ee2a1c0b1819484fb0d0c1b8836708fa0d040748ad115be0f4413e4bf785122aea577c2a715770d141a1932a84fb06645434089970e2aecad7808901220bbc13e8cb71a26340434f850715de320c57581a5007e0a940508cf10f9e3fd481e834506860ad415f901f1a2d2bbe65b802905de0dc41b38043017640148018099054a2bba13ecabb2b5e024417785270de21bb437086f3024209f46498b27191109f637886e10112024455d95af265a179c177852702420dc41b3834506862bac14482a508fa2fdc262803f1c1e33ec228827d203e0ad47a187cf0f963fd442b83032b264cfa5fbc3430682349c67985d308a22fdc5ff954f15d14cb60488abb2b5e32f46678b27898a383a577c47d19e211444824abb95760a945774abb95762bbe04882ef15de2baa55dc09101122c9c55d82ef06e20d9c23e837304f20a24154932d04ca0d0c1a08aa715520f1c9dc532d99e233ec955c4cb1c1d2aee177837106ce11f41b982790de21b841a08c1f184a0a2c2288abb24ba02a45748c498c9a179a593cb2705520244293808905de03ac0908d0c973b0f6c5d24b2781220bbc29380eb15df2e1c1b3837301220bbc13c80890a4e0dd40908cb71a26309c147826502a204ec59340898a4e02441778aef01112d060c694d8909f13244274af18d3e5032577cc61054a4aac0218aeb86e60dc41a2834304fe0a1431582ec81530d0c1a08ad115be0f4c5774089970e024466482ef06e20d9c23e8c6100622e743158b41015256bc021827d1a9a1a7c04482bf191d09f61b9837106ce0dd46aa8c930d3a0afc04440a98122114431584f505de149c1b9836725560a2413e827927722b34054826518892b361328c4881530244228828906ce0dcc17782792772149c05480eb159a0afc1328c1a81531a7c2288c610de20dcc1a18341009e17fc0548acd15a22b7c5768aeb07a619c4577877f15e102a6228828906ce0dcc1778279277231841a18347015202340b884510682099460e8179069e2d7a64cc26518592d065ce862b0c2a2e1c0488cc918c20bbc2938cfb19fa1a7c64c92ab05122d02955cc61068a0d0c7c1827f015603aa5a0cc2501222d0413282bf281a31fc0278cf299331a7c67e8c6105de0dcc1b88345068656bc0218cf318fe0bb47f6827f0f920a247ea91330c792e765c3809119920bbc1b8836708fa2e7467b4b41812200c4177852706e60d9c612827904ca2d04183940d103233cc3d9804f00ba31fc0ea850d25552e761a28343050e0a141448c6105de0dcc1b38451173a09e49dc8451068a0d0c14382b500620994622869f207a205c40a8fd51e7632649c18c1a99330d0c1a2828505120a1c1a082e70156312492e9566973b0ad463080432b5e00c4044869f1a890226a258089102a3cec0518c8e970f0d141a1932c96830dc41b3847d06860d1c5ce8aab176a023407580a9168205a45c381551931553e1e8808d16e14ee61a18341173a3e440468aaaa4bb2aac11a8ad0a4330aa414240f78b8e4132048cce501ee3324aa7809098c3122401690028123323c0488c611fe1454e8a98870a1274c246804c6198c202440bb93b8a003131407f4fc981061434293805709920394aef90010a5e58cc0424c618122020c1b8834506ea0d0c1a38ca929b206640e4817109ea0a7c14240918de21b846379093012203440149127243200c401f93a52006349c2f38c611a01024692e8c6f2b7e424c2868345068e55f40c68fc9006200fc0198c2d188a30942458027005a02445ec8c269f933cec1a28343068e0284051819b056a3f240b8557da4ba31bcadf90931e7614341a28343183a00cc05182b503260aac13f509398de49743d787d32afa424cadfd4d91951424e0b98ca9187a06340198cf7212604ec2658d0d277a154c1a78116aafb211c6378029224e49646a2957d1a414e167c18f890556064a92ecc6f06e20dd40a981c11a8a067428693851e76497493f8c3d1a4256be0149126a70b05d40ce81530f5e211c9c28c3d01a200a48938a7f1a42064c1558f832afb53346865385806604ec92f93850aa64ef4686557590de4fbaaafc345068657d2aa9c0a518633cec618554fa1d63392a92c1a5189953661b8837506860d1c952c1c902d1456e95287ba97b318c437886e106820d3c14c85d30bce2f62875c34506860a8c99550018a1a1eec3df87bd1e761ecc438962c94d7132c07f40f781ee3322440c7bd10921ee48ad47e78e76309c2648d008e77132c3f3415b868a545a07bcce50a4e0dc41ba9001038a03dc05f90eb1ef6056c0cf8cb10a22327a0adcf7b2a4a03141b3837502a204ec53540f7818a32a407b954f068a0d0ca6c40f798de03d62c4819f0b62142433182cb02ee003407b80f5010a1eec3e087bd1e72219c59887f710e2056cacc85a90e7607a4a4b841f0ee6132447388810ac9553e2d88c490cc63062a92c0c51892144461654f385ba149430f86af0d1d536616e901ea003339406294d9200231bc05f8c3d06ce0dd40a8813b14e940062d88509068a14bc43887bd010a06148008cf6a9b3031461e8527068a13242658d211a1a122c02782712006353401680352a2e3512893c345068e122c8934b7580864e925b6cb7507a62db2a5ac7052921524e1ad83ac950f)) (q (ReplayFast.packedGroup 6 0x2241a080c317fe29b464b814b00f2232c2628c5f04e256ac63b860515de1a7456c834f18ad232e1a08ad314ea042c08388ca99630dd465e4c9797ee021c3e18ff50112030c5ff86f306ea325c0a5807904b632f413892ff19620ad434e8306992f2fdc04486f306ea052c64b8523197b15b48884c979e164082536c08901861bc4376837306e2314c64b8bf711c6066c8108f7b0a4a3364676877d0bfe131453645799a8a2e1c04485791f6e31f40448c4d17ee47a43de8871224e321c28384c5260e4d6c65bc5af0aa6443a0adc37306e2056a465c481119631ba2bccd4515de14346a28b87157631448938289056a15e42628c5f19e6021c1a781870f761efc79d87d7014600140018b6b195f124c08a4579811215e462f935b1933154c64ac14b229115e628680891e861f243e58f3b1092215c437849527264c1c2a985610b5e052c2bc4c93818a048263dc34306820aac63d4c8986860d1c0c48168812302446a24c758a02062485b40918122527a622cb8718a5307e64c8cd895d304d488840918122307c5748aef19252ba660f802b01120d0c1a0850d18ea2bbc6228ae921ba1f243de91e9010e0214675828902e631ee237841495d30d141a182b515d209fc15f829f19d531d660f802d15de31d260fc02d18de024460f8c8e80b3001402c4c1f983e0a3414b8cd521d633ea60fcc1f0a1a021c3dd8f3b21ba0ad463d8c5119f531ee60f850d010e1eec79d90dd056a1efc3eb87c310060d141a1834f030e31ec11c823f0016171c08a85532672128263dc187069e021c3df87d718f6002c08a810f0aa604d48a4808898f7307c132825b16d6171c63c95e319d531e628680870f763cec86e82b518a31894aea4c4f856a3b0a60fc091005600b40098c19188a309414b80870f763cec60f8c1b068a0d0c80f82b510723d0c6164c1f86e60dc4875815b8c4a0bb4aea409180560dcc1b38091188a056c13c85e115bd2bde1328f7e81232bdc0484bff86860d1c91e4b6d86ea15b257bc36700560dcc0ad8279243e127c56fc6bd0c2520562f0860c812300b400980890de21bb41b9837106ce0dd463a809119d640540648d550efa436c69385ff09922054536d0af15ee199c57f4815868a0d0c054c28905a209fa048c02d18ea004c14691e904ca1f0c3de8ff510e20244054869d026a354c10988390992349a054c02d18ea47a43de88710f863fd41b3802b06e60bbc13c8265051a022404886970b72184c24f85808123022445d83071a4e0ad4842819b036a238c65740898a4e0dcc1b3837501220bbc04480a915be048440a8ccf1a262dd40768c4504f205441328a6c902b024434f881523d21ef44388bff16da4b9c9fd8c1e96db2db456f808901220bbc2938bff01da4bfc40a91e90f7a21c434f93fb19792ffe40a809105de02a42938adf02422dd465b8b718d3e54f48f44b6d812220548f487c311621a7c17780a90a4e2b7c09086f10dc20ad47c0825b16da2dd42f382e71a2e48349934b6d8122205434f82b51f02213e1328c3c902b024417780a90a4e2b7c090808918ea316434f8b6d18ee2dd460c884f056a0a3c1328307281a205462f8869009e148cac19326909f2b7c044809105de02a4293812118b22dd404480a918ea024434f82ef0a4e2b7c62880ed18324bfc4278c5e96db2b7c575c345068643f256fc08901220d141a18adf056a2bac62682bf203e31da575c0a901222bac63d8c93052a2db443887bd01164cec0b994d918f12db604880a915d6324c34f93fb18f52bae56f82b501220d141a182bf203e3532574c3450686407c6a94adf8152022404882ef15d60a2456f8c75199e324c2868ae90d3a354c5b687c90f7a57aa5b6cc93269a43749848c4495bf33242d88b7101220bbc57582890d3e2b7c574853327de141c64a8c8716da0bbc5758289060e09949848c1a96e350b456f4b6da40a205a574c50d15d2021c05287c30f7a3fd4438830903b214ca574c7c90f9e3cec3de8ff510de022c18481df0a652b7e048869f01123144626850d2a4a554a054caef01512a1e3be879280db01b403380268ca314947929025016d09f678f8610815713fc2f08652815333dc6648183150e141c0488cc908a20d143128343050e0ad4177837106ce11f45fb80890a4e09f405480ed01d202ac17393a50ca231dc62c869d203a5522328cbf71992024404587c30f7a3fd443883090d3a345c262949684fb2a1c13e8091199211441a2862506860a1c15a8abb05de0dc41b3847d17ee1bc41b9874f0c9a19243288adf05ce17fc574808b0f863fd468a830295d3022404882ef0a4e31dc34e8aed01da413460484c518b12b7e044809105de149c1a080e915a22ba456f808b189a08d47a192a906052b7e3e18ff5106e4e6c1814a8784fa02446648451068a18941a18287056a2aec177837106ce11f45fb80890a4e0d0462f818501161f0c7fa830906061a7412d8d2b05ce03a4054925d0c9a2ba213ec0911992114455d83450c4a0d0c14382ef06e20d9c23e80890a4e09f454380ad15be2dc40cc834306822db45af4b7186860d1c0b9818502f205a46274adf81120244177852706e20d9c23e862515763324228827d150e03b41a28343050e02b4245804f200601ac1a3864d033205a456f818502f2375a56fc34306822d7c7c8823516e1) (ReplayFast.packedGroup 6 0x2cae01c92ca8e6f067428680f302ea16c49208fcb2b2a36ac8ef87ef0fe61cdc217866f0f9a0794987920b027a51844734b25964a04245954b25964a042c5b04fdb8ba64802441c50d010a220c7ed567785361e8a441d6410f75159641488230b56220c2c28564aceb00840b8567380f201d4023924cab9313a4ae442eb85d63c92b38c58d0b16432a92ed35f0d491d6e1ce94768eb3092c92e46d18eb21b443ad4f8b8e3a0e3c1228f8aacdf0d041ce838288b311741ad8458acdb083c23e566b87823a22b34c4ed09de1d32b33cfa924e55996024802b229601d42b886032b75598ea4b92bd241555f6281957caa2b120c01c84c92a295986618920aacbf02ec85b565d8d3a50327adc2651eb55966015953d809201da831c19f20c5469e2dc91a6a96b13f4a9e4e8587a652d263cc39118f1234e46588d28dcf120c3734e7985c239e20d1c1f11d0901060d18040aa070a9ca814add95aa2b727dfc5191f7d583e28e960eabb30304aec4c75819e31d263dc18f18f533ee27e8cfa99930604664565788562ea2689c5031a254cbe5ba932ea6cf18ac9b35479872e51e2988c123262133060448cc09a7300bc69c5121810244829ffc51527fd0f0e1e187c8a82f16d4a0b52c7834a04ec963564f8b6a3b72a2ec26523d23cbc3df800528b959363ba868aac9711ec8c4564981b6536ab23c1492291590e3e488552c4958de2849398ac67040403052bf8a1a00cc95f9398a2bb15842a9915d27253eee348868b056a17a47dd51f38b8e096c8f9562d856a43d2b11c0d923a9418e92085b102ea04ec83151a788f2469a993c699264d587e30b85152a0d568e24195a2ac1f122427c902aabfb1314b2150af898a42ba892d04d1fce138c89255f5819e052c2ad8073008a32f2af5d24d217f3e1c85f55df84ca0182aedc2a90cb5576605f8120a57309949aa52078a624ae4903501990721ad480c801321e657263149130ab7f4024ad5c74f2b2711ecac1c6cb231155e6809804b05ba1ad4abc95fca2b31ecc425915926a93d3e7a79354a73714949cd52cfa02642a4967557d8552189404c84f7002e059c1425571a18a196aaa9c8390026527a578c26515e14b2e28384c925954a0e30b92831e95553e7a58fd71fd954f6069853eaa4b03049f553438c2e4d0aa87c4ef0ca553fe26391c6a9b3096cb1d54958ac215faa21c51d112950ee28d8894a7cb156c25153b9a3de06249f2453d89f214f29cdcff70c560b9c00e801f09ee02dc0b3901ea4ef146493b5079a0f21f329c6c56d0afd4d9e14f94fea69b00ac039533b81ba1b24846532d87ea0a12995c44127194c1e00e801700e94b9e14d8eeea5ab10ec14252a988820bb292ec4412a6d48f643188cea41b0da4230843b2b911e8e3d1808aa2c3458424d4df19dde0a3c6f851a1a876028a887c5032039424e1528fe8a04b543c8d04fa183023e847f8501d831247d2801c69925c93f2615f83089e1704840734dd7819214426aac45103c5354e02484bf0c0601d2693c7c910aa21c4b0293669a2b1a6ca284d1385621d9c7d24cfb81b23cfa66cc69d0a1614ca66ac19d24fd333e06280fe992f033c7c44c7983aa4bda628d51d0d2131161458bd0824b048c09280b28c4318842e24c2785ce43c260dc0b5088202ca5d4c73907592b762919570959b13247e482892bdd04ae2a7812b01f92aae28f8540954b00cca4a4a7595622aac17c8aa48c170224683415ba5aa53b2048c04f2b5500be0488d4502b600bc305837306ce0bbc5c38aef18a2316467882b514ea309c13c82651f021a5c34e8c1b1a2d29d68f487bb1e760ad4177837306e229d464182ed1e86424a53ad1e90f7a21c43dd8f3901121bb41b883410086030c5758bff1a2e14243be8c9b0d3a16248d0834f15b900be0ad8d45012200bc5c38c58805f35145fb815b1a8a024404387bb0f7a21c40178c830a1a4e4453a8c2721d6335c9ca8d17261234044298f3b007e588c25a4a75812235140ad802f18f2320a017c0870f7e1ecc0418a75184e00bc4658d011eb609943054a75810e1ef44388089018a010c0618cd717fe4e5464d88e31a2e066c994460ba1d6335a2bcc2b50a6b143486e415b9a8a43ac6a280910af2056c61e84cb06ce0dcc13c869701120d0c1a085350c161a7430986110b8e17dc24b8acd10a22ea426c834f14ea33f463b876708e60ac420b460b8d2e132c62286128a6b30f4265836706e609e434b86f10a6a17fc64b860b188b171c24b885109b229d46224c978de20dcc2ff84cb0d2e1a746958f5f2c6e182a29acc3d0dc21bcc2af80890b720d9c1b982790de60dd42b6857b026a348401c94ef27161ebc2e388530a6a564260dd3770fcd29d65fb808682b715e46a2809114ea056c39d8b871576306c1449563215e142c6954c57831e4f8a0adcb8718ae056a63ec4cb272a4af48b54c57805e232a53ac5791a8a024453a8c5709962e1c5758c53189a0994a074c57970e306260dcc1918a652cc62f4a758106187c5fb802f010e1eec79d86a914ea558c3f384cb04e220e48798c1b185b00c48954a758a1a141c53a90f311960ad463e8c1b183f09947c04a7586ce0dcc13c8341185a336460f8bad0e764d6c085821291970d141a3848b288515e66a285790026232c04486f306ea056c984856d14db052c88848cb970e))))) (q (q (q (ReplayFast.packedGroup 6 0xd045ce8f9107a2109c1e983d71679109e1a18341174a0f9c59f430586860d044ce8305176a2e943c3878d17762edc5dc872f0dfe51a49394305933a00bc34b8ba7175e262c5d8842708560c1440b8fd50c7e5ae45de8787178d262e34b874f0f1a1dfc31f898d13164c145e04bb1933a2e9c5d78bb11f2a2efa5d8c7872cae3e545e44baf905e20c446488df24e62ef43c68e8517892e9e1a08ba70f0e1e345d98baf17862ec24cec089039a0d0c1a0899d174a107c5d783932ccf115c4cfc83f11921caa4cec089039a00bc34b83872cce107c22b883f1076232441592732d961d3c3bf863f133a267c5e393059142556498256cb9f2a2f12b33c449011207341b9837106ce0dd41a183412cce106484a5667870e1dfc5dd8bb72cce4be25cec34306825b2c1e58b9cad970d0c1a08b3d078e2cfab5cd273118e21ac7424bc38e6a1be4b5c875697131cbc3ab43d1878a0dc41b3834306821e1c3c6879108fa2f245dc8bb117860f445a481f10b362e22b62c34306822e9c1e98bb4a0770d0c1a0903b06860d041e683dd174955de6498b751a0d524e6498b7519ad523e0c78f88a8cf324c5ba8c588c5320e4009913509d218a425184a50a92432aa0fc42d023620829aec03327154c7e3668542a54b13a43179130a46b122424784f30bce1af45cb4fc79f8e126a7e4c48d0912157a628c74d20812e5e24484e50cb2179a5cad4672d7d071ea3c8397038d1a4e338869296f7519c3684b0b8dfa1c9a135c39f1f3609aa581cea3246a384257fc61f18a12bce5a68e08953b55dc6ee81751bd509ae9b7826a951b031c6494405a54a3872135ca8d28621004201839f16064c7cb65815116f63f2470485d304d64d74a18840308022c0c1cf96cb02a23f245468b7b1c1237ac98f8405153a2bcc2b98b95153a2bcc58587890b462bfa5cacb970c6e1e445ca4a9d953a074c548426ba6ba50c4201840116060e7cb6581511f922a34b62826b160e37da9aed6cb2862100c2008b03073e05445468b7b263e2b047e492a58ba63822135d43108060fc41cf826b018a0054952531f96062a34b6294310802100c1f88e1d012a2b8404d4fc980520252581c39f041205440328069277650c4309879116052c6ea339490960715dc30787230682118ca6f85fb06ae1b7c4604a8dad8a50c4200840307e210141e2839f151a082458193bb02a22dec309832b16352d360c08e9a963711243098787169a1a5c04181811d363a3458c80870d66031c3e18eb11c5e3fd47e44b1981da324c0744b03951a0824b6293bb0106184c1958b0716352bf621b843516a909ae1a0845f06ae1b6413596729573131c3d24a8da86210041f88405078a2ae4a1883f108025b14546829b1dde129c2508ae1802e507a546d6c52862100c1f88405078a2a3457e931f03ea4d7431c8b1916062b8437c87352d7e237446b88c91056524c5f2535dad8a0604757531f8802100c1f883c526ba18e4a47816d02d213d498f548f9d0205dc2398eaea6bb2c645708a9d0df21cd41d7935d2d7d2b26a478e8095732b045648ac715721c0446e88c90e4d5b3602b8150ad9711cca1852078a1a481ab64c1211d7d2c6e14d8ed0960f0a341478e1c95732b2455c8ac70df25242582d6c90c252bfe58e8b0709262bfa57ecb051636124c57e56c99e521822b63c0e900ca02e2b62d431080a1004b61c6bd0ca95b0626595628853245447f82f711f50ebe21483aead7f0f5ca484b5992aa009a5abc94d004d2d5602180b096a319ac9874b4d96ae2d445ac8b4d16aa2cec3819461118a521ab5ec021050d4e5e91e84cea6073a6c2d88ee8961f140c3294aa19dae3a6c0bc8e6e95371b24b29417f9afe35840bf8da495332a6c5878aa10b2e2a62587c5990b362c3a952c1f525492ce64a2824312812c56274828296132ce49cb8b391bfd2a6e58a8b090b462a6a952c43716fb4a940e04b7b9fce054259cc18702fa377259bc6cb0f252cd659a8b3716f6168c5bf4b378b3616645be4b35966e2cd42cb8b389ddb1d0c9814ec19dda3b0434c8eba9ddb1a7c34d8eecad7712fc2b65697849a5a5ab5cd35d2cad4aa612580ad25515ade1d293bb00de50cab5ac0bb265d5ace0a580492681220e262818111055ac68519672ad5f1dd442256ad89f22252b55c55b2cd605223e2c7c529555aa62629678ad4f147c44a56a5807e486e90d8ff08e6f120439b56a389fa2252b1ec1a52c795a868e7920aa58f145c96352cb807204ec2d892ca9f7700fc2898fbaad3f00a405d8098ad3b069493b54538a4a010c854807300ea306c0929452ad371434423884b1e76214c439927f269f4d3c9c9569985a64162b4bc249004d59de2e996768d5b1ab496e56958d7a4732b49c24b05d95a462e991d8ad1f0cf419f87a69ee714947b94c6398c6022ab46d0a300ed5a2e37f927324cf499c46356318c4a0a0a8e6d631239a1d8c2ef8654ac63195c32c85df0bb258c2b44c6db0dd2179ab41c48b2d05497692e8728ad0f182413685fead0b1ce43b956838a3613dab40c70f15b523a632f8f1c8d4b19ac3b986a5117223a2b3fc37706d209e2b3ed27f257a22f28aad155267d234e05d88d2acf706d481053a182ee4e82331c5b10cc555d69a39574a7433f2c3dd93a0acf300fcb3154619056595a79bc8911e6e43826d5c7c527dd) (q (ReplayFast.packedGroup 6 0x6ac87085892a3533f68b390e099e70a0414182250772052260cc4fb0d7e177c60c865899e3132c01991590f964e0a676cc1b038933ae86b935499bb1a443a3814899930da417645fd80a617f425f4cc1856a32ce154949a9947038c8ea4c9f89f650ea64dd1c72691321e27d889498ff125c2e382a922ad31ee28182a92d3d1f1e01993550f8e3d9a63bc69b2879318606984fd1ec5317e27c944298b303449c24c53a81e4b94298920704be099c4378f3b014210b408d82c6989b1494abc4c25872a0b1a60ed337016530663b086f497ff01fcae34bfb8df251aa5fbc1d125ed2f66b6380ec97a30e4c0ef92eb17c92f262209076978f078422b4bc1881a2efe102926a97771004a184bb982c202b40e1413182624dd25dbc3ff25291b5636a8756976309d4a124aab818e2aaa5d3cba7008e0114ad64ba780e601d41378142974b01541a38d0c966b131c07f46f3898e4f4a1a3c34719ca43ac6a24347868e2cd41a280550dc20d9c379837502a2157c9e64b419e7652fa59acce5068e0384036908c90db185c28c886c8de32a7454943479a62339404485ad068e2edc044805519ca31ecaaf82a117b233f21a3cce5011216b41a28347122630621a3c699011218c41a2805519ca1bc437686e118f6179c3b583471227132c5b1434780da0d0c1a08c250ba62fea1a2cce521d601543708ce500da09d49e1427f81be3cfa02acce500aa02a605490c7177d02a6015909900da037c2a18275296101560548ce504fe0154041806d06e20dd42dd8cc9039216d403684f90dda0dc4379837506860d1c29d906b09da4edc3be817103222cd213fc4f900da2d02054cce517620d141a180a904fd0dce2f4932684ff339402a8bb104fe0224064834506862eec1b980870f76557c168828721b61854373802f00fa01b46958699122655621b9cc1d005e02241b9837106ce0dd4aaf90db1966382c64f427f80aa020c1a2834321d6557c168827f1a7234fc1448087174a2e9c3dd8bb919460d141a182d121b60a1c68d86150dcd2ec6672805517822f1c61a8c8b1762463c69c4bb18a2e020c1a183471762021c3dd8f3b21ba2f445524bc780aa0d0c1a38bc9010a1eec79d8c3d191e2f1c28690dd17a3066c15a817109ea57525e4c343068e05cc0b4819b187a2f1e0178c8f25b22f1679e8aa49783339402a8bc102f632a25e0cbc119c92f0e02d823e9783015404287bb191e3f2c6544bbf811234c25ddc0c9177306d48848343068e575a5d9c47b21dd2d060668f6480ab2ee4637928b16823184280837306ea495c02a4b41805a0d141a195af11962eec87582a1222e3d6413f8c351916330418c8b41177a328a5a0cd390dda1b841a1834116821dac5d98edc977b35dc92f4bbb80da0354a2c8d30977331bc88c8088976f557c63b4bb589f6510a5d9c29917a101b63648bb50d9633740448bb319d601b4144829b0532314c75a818f08e656c25dac06d05122aec036828f0d9234e25d9cbf700d92ec614d8c66975f03547c14bab8c0202425d3c0bf01922e9601a8cc0973b02fc7c14b3f856a0a1a036c6cb00d92cc60438f331e9526760c7943880db1b24036498b857e14648d0406d80da34c2427c087212e3d721e8c37306ce09e2182c4cb281d01b61b9830506ce1a5c35886050c0e09e41b98371109e00bc12d83d10c2e142c044806d133a262c629969119ad262e0178b3113162634626498b805e021c3e187bb1fd622c44c54b319906538462c499d8c62524c090804301860244a3390e91a022ffc3dd84831662326a036c08925d20dcc1b882ed0dc21bcc044855f068a0d0c1a3828709e601b48a4498d8002494a4c5cb85167d0f461b9837107a2345c427cb75209a0bb427495d487a333b4017863106e60dc41a2834302420bb47078287098a13bc8058d2a860b1ac434b8ce51a6200bc318830507a2213c0908b751a2d213e017837306e20d141a182ed133a31dc04387c31fd60a1c30a84e90c7a171c826958b1a2d0f460178089109e262c4c694ab10e221bc3de8f3b07a126360178b9d1e7621a44c695af295621c43de8087170a31325cec86f27cd26360178de919063fb4680498b93160222427c089109e262e061911a909f00bc318808906e60dc4176884f114222a479d84d907a2000464184c5190e56bc043898a8003142c450886900010f461e88087189a3d9c01893a4909f00bc1a283432ace171c4ce898d010e1f0c3dd88b1170a213c59f4b858a16000679d82bf1f7e3d9c05285a100012cfe9298c82933b0f44044498d805e559c2e383450686494c62c884fa6724132182cce5109e0c12213d08503f24bfa1e8c0cf22350c1667286b10d2e1bb437083411a6202240178631060a109c1e2876b20760f44b6287870f2207c41a78bb31756166c5c243d1a0760f445df498b989a048462c4427931626342138d4d056a0afc647802f0c6204846868089031e0d141a1828716ea05cc04484ef09d245f4009804f187a00bca068c5f225a230a4c6c2b5005e18c40448cfd057e31fc09095d519e213bc5ba917d184a013c4c6498b93160dcc1b8836706ea42524c6d40d19e5262e7c08089031e31ba213c02f01120d141a186150c2e33f40c782871efe31da182c02f0d621a5c1a28343084e0c1430a861719fa0a1c14282b5054a3e0463b44278686) (ReplayFast.packedGroup 6 0x5522b67c00b04715b2e96483a6ad8f052c9a056c584ca5452b61c94b13ee0f5c50c56bd809212f2b5dc43f08860a1ab5cc625076e0a9cb3a8284ad230094142562b804605ac1fd8170a6430edc1539320a9471dd43a652218a1e00fc0d280a12442415a6f1d4a30306378aaebc013002a159c2a884ed0979571eb5e816eab631494173922e99a71a6c14a82bf19a556b6172862b050e0a041d982b297930e945e4557981ba37da5c4c6f91711559621b81f108f9557e3978f2aaab30e4ca8f951b9f525162a6ec435063252c6104903897eb0f8c1ed8bf494eb112434b830114e9528eab58deaa9271d0c3b543618df24bb439483611f4d378e6f181811bfd378eab58de29baf03346eb4d178626345a421c30108a9117631b82ff08ba210c368547fa8fe2312853c64d214d51ae1c9872a976f058421e8bb6a8d3103c3ad546787323e9a0ffc1ff207151761d0831d08f951662108454a8af0e6c200847ca8730e4c22d8fa92a3d50961228268a6f34de4045522fa45e02e20e9c10d0212249a0aac15503a6397aa0eca9d0562576474d81751cdd5046010901ea7ef1c74123941ea70b2324939533582364fda992c8c524e54b7639182550705489e2108243071e489a931c61f0d521a2a903c5d31e5d46a68b582bf0a32498a845c6bd0eba194a73cce7929bd4066228818528ad3ed639a968a9e7b00ac84c4ea58e4a15fa5e4c24b1791382e1538658995711cc8c44b858a1a3a92235d32523d11186097856c883b43a47ec934482f7446c0dc94dc81bb03740c0817b1cbe020c5848e7b083a399c230869f194e3a0220ec17b0302397c20e90c71afd11860bd81730302397c0418b09083a35fc06e8e7b195a32a46558ac9052a43a43e187bb0f7a3fac7fa88b11e7621c479e8e6f00562e1473a8507268a16bc0a58bed1c4649fc0cd8fb5089211ac230830d04b64d2a5c2d3091c163a0c5c28e229e7b0a5485792531cea4c247414caba32239bc8f4828d0f7a42bc4388e7526123a0c66c85af0d7a11ccb1540dd883a06040bd8e5f010605cc5848d7f01ba052c2db80790436150c12d844908de1a5c733828d211647a256ecf3b0c2e208c0038f668a7b1c9439184ba8a5b1afc28d92dc883b05ec296841d1cf6060472f8add1c4614f474084fb266914f6065851f0a7a39bc73390e90f863fac84686b324a63a0a56ec18102f6397c20e8e7b0b6e14b4733808300662b746558ac921d21eec79d8f671d06147483584e909f239bca7f8e75237a43ca655c17b0a5a399c132817b0a5a399c019841d1cf6060472f85b715ba13ec8358e831ece1f2c3d996531cea4b7c277808316123d7473785e1054e3d8256ec03302f6107473d852d1cce05ec04186bf0d662b247418661a1d23cf47b3452d883a05ec73d86cd030205ec72f841d0b7639ea20ec41d01062c2429682ad02f632b46548cab02f6060472f80831612107429686611cea2b7426590db1c461434903810926352b761568ca90d2e46a473784cb01fe0324ab28adc8cc310740418b090a5a0ab40c0817b1cbe11bc6568ca902e6132480c8697235239bc33088bd0b5e03fc06483372aca085c1368feea3530ab46568ca91695406620e8083161214b4156817b195a32a445d866119572d2c737452d82f6060472f80831612107465385090a59329e34b857988e61d9c8c4452d82f614b47378e67051a5b02296c17b1cce10740418b09195a32a47bf8e752aa6487c741869d04ca3e0415a91c3054e33ca243c2bf183d10760bd8cad1952020c584852700ae060472f818702e62b2443d8e6f0a5a132473a841d1cce1a7c87487bb0f7a3cec43884871c46039c2868033014243748b5853303360ad474185af1e8a18a480f821707e60a02243d0e90f8622c47f582950d3e329c655809104e217a474185090b924d0c30b8f4b090e121438086750ede52f220ec29b08de32b465480870f861eec3de8feb1e7621c42bc8e830a16561c9f795670e9e16bc2e391a91c4600cc05090dd03360ad410a829f083a4dbc8594579995a32a413890190af2388a296c17b01062b246568ca91612060472f81730a5a1a6434f8e831cce11c4a6490e31cea388c283829b1fba16bc9c2452d81062b2414d852ca81f1a7c01753b7851a51729d2c5e901214e1604387bb1e76143401995a9283a0282971c6af25c54dd63b396c2a6930db41b481c8a673048c2228f288c970e942bf46458c8a192c27b53378ece0a9c7d2532d85320d3cab387dd02294c16996809ca52b10cc21a82869c5b13cc27282b1252a1962715c4891c52122c71584e509d638b2975c2b5112538b626288951c594ba63ae876320814a563b087692081497e11182df29354276b3f909ca2f3132c7ac9179281d46c615486250a4a0b9ca4d8283003a009405c81671a551f1e13287c6a28f02f462b512d831a0aac7f4487d848e19c478446d5824e5aea2acc87d10d61b542ac5109886e0722877c42125d943ae27c84a09e8f212c43988510f72211c79d8f469fe70abc7f950d781a2431613a90778542582a5d3c6b504ea036c8608ba6a077154ca514b31852a2cc27cac28f1d693e46147826518ed3dfe26491b09ecb504402e4f598066143426591469e7f15342c74f33a18a1962705c0c3265d34ae312850309ed0ebe39a83ae9a2f0e8412582789a03))) (q (ReplayFast.packedGroup 6 0x2f7a5bdc3e516f649cab71c7210f295486482827b1c551a9631c86a4a917243c3198914a59b2a7447b523582423b0475f4971885619a639c836386c649ca106c63909d613cc334869126be09f448d891d11fe24544888fe511ce226c464948b121e1e543c989190df21ca49398399120223d41a08713041a48d462894568cd318e4334843912e2246a334c63912364b343c4801f004a006401188ff122a516c48c86690df2245427984eb0cbe1a3c3018727120e243c466852b0c6622e435046698df2123c244877d0db64d7c48886690e4e231446688971172522c48785e70c62241ca88c52b0d414d7e247848b2dc54b3648d863912e3241447f891505f2108427984eb12321be41c989710d1e093c301872926be54824b8c3930df245ec48183cd259924c64b8951112615d061cc8728ae7f0e641c88a16adaf1c1437c89f0983b307405a569389ca006404b96d503fd19c6338930ea8ff092ca844759942e0eb450146398c0e18e41d087910f0e2474302806d004a006400f802312222464487945b0cba231444b887d0b3623fc2cb88f90eb2242a31cc27d09ca006436486bd0d6218e404c88fd1be313cc24480251be204848fe46398d7a007c27589050c7202d413d891b2e6a38aa1d6c735083e0f341d64e2b9232240c1c98729083e0f34a3f4639920a1ac435e86070c0a09f40128019003e008cb49891b1222241c48c890f2e6a0e4c39488c5112e20ac31c88ff048e108443e8f0927e6247415f84af0f0a242ca2d846111f207649768e2b078a0f74b6b82188c73092c18b82ed0876247431c8902ad275a4c48356fd9d76174c76656938d7a181c13e96932e72243ab49c9050c0a244413e86b10d7a181c257891b1232243c485973507265bf423087292cfe23e446288d12d26225c3d588ff10fa3c8448e878512195cf61c9845b107e232439486f90df62952b9dc24b2cfe0bb2b9cc48909163ae42e98ec6ae4738d42628e3688c312342458460adfb181400c848d003e13ac36a80728c730f34b2b43218642270cb7e89be864318e431b863514a909f613e82ef091e122448d8321122a09b448c86f90e4e233446888b90f565484b9186310c6e179c47e8713063a0c3c480890511fe0e1c1ee9458ae4709f4177891b064209b448c86f90e4e233445c95210c06244448a84f3091e1a8c32f96e10cd223fc18784430efa1b6c5cb5521922a123c245890f0c1218cc2ff865f0d450c86279802506414a6e247848b06be090c122972311fe244448e8f1d0cbe4bf2188c0571f5509f648d88fb05de123c24586cb122a2464a3c88c5119a3f3445c929b04fa1e5448e8fe511fe0c4447e86370d46197c78e96e084fb1b2c247848b0f1209f419a529b92361b2c48c86f90f264a6c47a9521120d5cdeb44877cae47123c2458243048a23fc78f8910aa43246447d82ef262a5c8c12188fea537246c36587930e421e7423d80250046006400f945b11f6245448c82ef09ca13acaf98ba52a42241cb91852b11fe090ca3c88cd11720bbc37c8fab0912122c35386331ca63aa47748ef5034a4a6ab9ac48f09121bdc38086f90bce294ab99c1510326048c40951098246442245ac8b7116a23247e6947913b63f94532573187ba0f344ef4843871e107c1e68842ae5f107c1e68454ae5b261c1ee898e8d4b16d4918442f885e1a92566c1cd159942c603e90b098a310e462853218c4a4c82845c62321154ce61d29338977307bc5dc52c58d7e20521d7c3d7075d1ab628e86aca5530c549544cd789fe4b122fec5210bf91a0e1a38cd6862f0c5c341572b802e465a889c36922252b3604f8acc96d70a5c5b55729ac22426a858c507216100d60e680348c3b145430e529789064a5ab93c12101d55c9627980252e49548600f84eb07465482b92c32305015c8e247848b04f95c46b888a2e93af090c12289d6ae4306ac72f4b03891200642458ed916064f04b44571f899636ca584cb0912855c7612388fe840f5c74103820f11ed5c760128019003e008c4a9820328b5314627984f106f610cc628571b946e124c52a5719945a295c2498a3893ab275424989ceae2f25d4249896eae2b2894302899083ef11140fb8b42ae275c344f88575020e24e2b88c49314855c3e528849314655c36244848d2e171c542af570993ce043451741d383a62794083892eae0f28cc08689ee82ab008c0b984f102de2814525815512fd4c66278802326315c164b3810d12dd1a0e22186832d255b7e20980252dbd5c0e38985e6ae030bfc31a8ebeadff13cc2759621886a5882b7ec633136d5bee00c801f00ea082403b54d189e653426f8d2e71be15be658488f68c73294431c8a5eadef13cc01282a705095bd6386855e8d03123c24586811e395bce05a81f901715bc62198286addf1c8439e9040addb12246d696eb8912122c77484c91dc948a600c801f245158ae278962aadd30d942f656e787f605aab72c69d2ac5581679d88532c095b8e12785feadc32444333891cadbf0ffc14256dd8e2a0d62b6dc9e107a627da922d24514150f561ea83c9079a270a1eac9ad07aa2862b6cc3c9078e26a2b48c4f32d210f3e1e789ab07ca28121e7c3cf07a6270ab6bd43112015b5627280190132101c04b543789ca0064a1b56d392020f1c48156d1920a246c1ee8900a2f30aa48bc55498d3a) (q (ReplayFast.packedGroup 6 0x241448a8429025a00642728099012e104c47a83c712123b721cac683072923de418890e8d0700940118019003e516c17e82ef025a10a448083410e1e5bbc86a442985fa241448c8393025a49cc46887ab1e42223c47c8903176e23dc0ef83db08b10e5617e890505fa2decaaa9231085204b43418413072a3ad476e891512131a7c76f802f25d10e56214868316f624240e6839511ea04b420989030e862edc85388f9121e108ca1c891891eb240c48a827b05f223fa1cac2fd16f6555409683c711ea0e54974834112010e5609684290d06104c3b5873d07291a0e17e8b7b2aaa04b42478489091a2434341900d25d22eec387949312152eee5bd8909039a10a4486848d05fa5554096848f09121a0c8068eb52db24ba43cd96ef0e162eec5ef89b71bf2108ca1c4bdf87b22f7c4f7863513d137e64d58bb712c52eee4f883d913812df61eb92730e521bf44f24a07884a107c50349c5938a258c2d189b296f704b43bf8394923709ec4e9490d91fa0bfc48a490b9d6a23f41e48902921310a4096819909e65b7a483c2931d5d23d6096870f12010e561ca890c8c730bf44824429885204b4278848911ee1d9c31c806d0d06552c48a92311a721a7c06e8e168c7300940118019003e516c31c82fd120a23dc1e2812d2dde247448c842517a23f2448446398eca04b2214c12d09e25be4aa588f70c722404214870d021a2422214c0250046006400f945b085204b231cc0250046006400f945b025a1c3c214d6ef07290fc638696ee87af1c347e44351ae12254a17ec12d004a006400f80230f061e3c17e427d886e048c5be41a3872e09147d1412d825a23ec13e81a312360f5c47f8351120a0bec47e827b12321be45dd43518346009400c801f00460d421ebc0250032007c01182f5120a0d463c3879105fb24741a8945a84fb068c364891b025a23ec0d180250032007c01186bd12320e5c39588c5119a234444b8fcd10161eac94d826905fa516c13e8787072b24741a8c59b11f2165c230890a84fb00940118019003e516c09688fb12320e5c48d827d120a1e5c79088f92e5e240c1ca96d107c20d4447e43959d6a1164a2c81df11fe23dc13d83f911fa08c4480435189ca00643a483f725e2025c15942fd9236068c34b827d09121e443c28905123a109422a96d107c20f3441888fd1206243cb7e973904f623fc43e815a834704b4247848d120e068c17e88fb12362454482838f0f2a246439588cd11a222e43d5884312063e5c8bd87130cbe18e435142fd89ca13cc48382fd080219641f8802309e2100c0b796d5034609f4239891b16f623dc7478df902ee39a217ec90707360d420d1c12d11f6246c483812d08ba0e6c13e84f309ca006400f891508520bf421a88fd08024704329948b121e09ec76f870112060f5c39a88f7034607fc47c807111ea0e546df87531a8e098499a88de92e318c43684907920e246cb6b812d08ba23ec48a89191202521c17e88c711fa21ac4b883f31d0a240a4b8c12d11f62464483891b12024b3448a82fd11fa10a422e827b12061cd4b45869b0d3e25c476e891d0f1248c2966c907025a23ec48a82fd11fa10a4480891b07a609ec481490784fa246c48c89012dae241c47a9315078a4b34b6883d303fe10cc48153159232246c09688fb120208c4a3c88d10f5623f41cb827d091e122c75a8611262a1e544828f1f28b223fa98ac4f100465b5420383f311ee05bcabc4907825a23ec48d9479118a3f3494d9315120d5956353925d0c62197cb9b55218d3237ea966c91b12020f9c47b520fae5a268a705ca5513d20f745084e0191f6240411a890e8c73522c48d445d91f624541808904841b26fc1f289ee825b1174318891b041a139400c8e011a2e5cd40969521013104b631c891b04fa04b422e86311c153806096845d0c62246c31c827d1c02382e1598b7a9c031174318891b041a09f42728019003e026413d973500e62eec21a9692825b1174318891b0c72123c244812d0dc2179ca45412d9c02083468b96d508e610d422e863109e2123c2448019003e008c70585e70db204b4b2a81912599382e48d863929161172700ce011236117431897351775380610686391236117413d8b7b922a18dc47e4b59804a006400f802316b218cc4ac4831891e1224b8146a589e6123c1908713172d117631c84f309ca117432986a510620e748e04831841a139431c84f308ba196413d891b2dae2dec5dd46a58c7213cc2728e0b08b90e26247848d06820e2222ece01078a1a9431c891b16f6083415a827d09e6139424480250032122c4188099122a241447e82ff050a0edc7638ebf1bf23b3473481210a0e38ec48c920f07261172418ce01078a2dec48d820d04f624144818735075a20c446f97350ea938067008edf16f6246c106827d09ca00641ce8e2b04f602645ef96db935a0f744d44e018d4a34e47004e2bae625b6a700c01f041a092c13e82790c722decb7180190f2a110c7004bbb9c5624125bdc20d04fa345c48d863909e6139400c801f16f6196448c807317762404ba183c507e65a2c39a8902ae8710d400c801f00e65a4c278802303fe09ec0b796f896f70e8468b8435003e2decb6a96c708f92dee5bd82b3078a10041f9890112061cd4b45891896f713cc01288fd050a2f7c1f8890116f624625efcedf0516) (ReplayFast.packedGroup 6 0x2c62473c59703f6288427584e50a7619a404b848f0032123400f88f89087165c51681fb1442289c27584e50a7619a404b848f0032123400f884311ee239c47cd61125d2403409094dd086a01dc23c80ea91ef123c245865f0cce3c7451248e7874213cc247848d09d610d4806935719dd10d621a809708fa07e42cd896c9087165c5168a2709d619a4279848f09122734348866b19de4ba4421935f11c21822421c489280919a633480968b2f025c2cb86698632239a2cbc6690b2e07ec3c38721091e12342458843139a3c7c47b8775118215b41ba86f50e22182247bc1fb0b2e13ac27287870a76210c4e688f70916123c78f88f90496184247cc4f309ca542409096f704f6196247bca2b14521e1c245848f1e3e1be421c8097296224b4ba088c5105623dc23e83a10c21210e3348a2b0b2e28a437c8439012e210ca58892d2e82231441588f711ea11f247bc09709e2009400c801f004607e4101896d16ae05ac1d78f2713f123d6246848b06da15b2421ca2b0b2e28a437c8787144e10e41e2847311ea24b4ba08843118e26bc43586370da123d63348a2b0b2e28a43c38a2709d607ec272853b0872122c09a81270d0609ac4c889e305ee090c7628ecb046a071c01c938a8cd328ac2cb8a290f0e289c27581fb09ca14ec21c8721012e123c2458669144a3c7c4e6857f04121a0c4c882f704860d1c0e3805711ce03b407590391c5a0482473d725012d19a62cb81fb0f0e13ac272853b087219a4341857e9087009400c801f0046515c20389e30eb7041c5ab4683812e0c9c27984e500de082481c80eb01da048415886588cd317a42cb87870c21165e0fd8a21145a0c945168a210b3611844b643258b2e287a0fdc3250cd228a40fd8a2d0d060e4c1cc838d141224b44f1826b024e048c50f85a312d91a0e5148a27145a025c3418a09064e083c3c783a114561be43978729118a231c7e6886b1fca273421a847d078a1d5a341ca29144e28b422487950e562314468889710561eac34183c510861d6c4f14843908627e43a183c5145a13cc27583d9135e09ec8538691139a288c9af887d1449210e1e383c913c651a44d74683884a115417c82ff139a26bc13d8ba913f107ee3348a290f021e245158a090df20e4c39488d10f56210c3418097004a006400f8023040a07ec5ab896d07c62fda421c09705de0c7c18a89af139a0f84a2c46838d0619a4b5b80968d0728a41928a270cd21e2450483930f0228ac37c8843143a1ca446688b90d0628a43c08a2b0df21e2450483930e52231c435848f091a1c447cb89f9079a5242421c92d141228ac5148a272906233445c810b13c648e4341ca230c66289c247848b0c123c7c9af89cd0cbe0be4351466994520c943098325144e26443348a090f1e1e245158a2d0df251e439788c5118e3f344358fe5139a16d421a8097063228ac19286830eaa18c442187111e562872421c48927851a0e5158097041e0c9427984e5004a006400f8023078a52c4b368077073603ac07689e302420f9c32c808d16ad19a64c88397064a289c18083470cd228ac3c08a2d084a1cac46887ab08aa584497486831062278a341c3c50e160f1c1ec89f9135e1934a4946698892289c24780250032123400f80230e9e51e4b71879511a21eac42189f90e923e5c1c4871113c628741ee947d0462043421189af16ae25b41fd92f0864b239c4c88a29072e1e443c58785141228ac51684250df21ca446887ab064a288c3418668864b26442e383250c1e1a044e686bd05ea174c76848e9932223a45114325812e0c94474c233135d239e514825b2e2a025c3c8878b0f0a28245158a2d07261be439784250e5223144688fcd0f561dcc338865f139a4aa44b685a3143e15cc2b7892d143a31e408583c52806278a341c6970f1628ac37c87910f0a282451682fb0e5e10944d786471062278ca4383dd2d1623146118fcd0c2e1dca334c45507c20f744d789e30c73191c418436385fa28d2187c95b07b627c217eca290926294a096c92d092624d204bc097025a123c246878b0f0218e418785e912320e4c1b183410e1e0bf448a891d2dc210943348455078a1a0c97486f50e5a1dcc47388c92a3e23da341c36f28ed19a641f88c90c7251ac48c42fd86c618e409680970f160bf44744363812e04b43c0891d12320c3c2f48639012e04b43c0878b084a19a448688f50e72245448096e106c519a648c866912021a0c9c288e68d0718e4212891907260c3c2f48097025a1e043c589152dc2240c3b9927328f61b4c46283d9112e23f42f6827b2e3919a631c8425123224041c983c728f50c3e187891888bb0d0438786f4861f0c3c09680970f162452187c9110e461a0c1878639012e04b43c0848f091a247448088fb084a51f4b6983430e861bd43858e00861f1a0c22e8723012e04b43c0878b09e6123c24684eb26be180c3488ba5201a0c3c480890f046e23f2187c63904f60c3cb698eb488bb18e404b812d0f021e2c17e845d121a4d7c47a891d1202197c20f866891d31174a34890c8d07025c09687810c721c8c387848f091a0d0437a8743140e1cb42458683118a3f3448e8b510ee623a447f4683a8d618e2214c3c72cad0e5652b968513fd025e1ca8b7b004a008c00c801f28b60bf409692312aaa025c48083410e1e5bbc3cd409785fa)))) (q (q (ReplayFast.packedGroup 6 0x107c4ee827b14090ca604b81cd03c25adc49d41fb8672225c1c98097003e13ac1e2845107b60f1c4ae8a050e9209ec97889dd12fe02e417a89a30c0a296c12393f71e1224ec15f81fd1c5d07be03681c103de28641f8840b248907be50781c1142e1c640d180970e9e1be40fd8a110926197450588c7119e234443587a907be27dc19494850e2a52444d683c52d8610d41aa81ef1256500c4b5973f26264cd4130898e87bf28442498a0b091e12347cb871513c208dc1ef86498ba61b421efc9e1078a0f9c35e8097135a252c04682ef056507ee37c874f05de1c8404b848f091a1c9c463886b0c921d247cb83890e222784505810d129607ec1e283e50df626b20fdc2ef012e1b441478631135a0fec78741a380da070424581fb142e0f7c3008a130816286437c86070d96263c76284c703451bee3238f0e8c93286437c89f70c92524431c83d48c93278474289f687bf07ec50781c1142e01b404b848f091a284424986fb14160fc450c86b10cba231c467886b0f520f7c38a86491f2e27dca4289ad29220f14b61948d03de2bd4495896b131e016cb9f931287bf01b42498a0b07e20f7a324c06d07e2286450b86fb091e123438a8f9713ee52144d69491086b025c1e2926b2d850f7e50c917b065327844fb8e2b0e6a174cb4541fb8382123c24681fb039a1dfc1ef8a4914960e4c37c832914861ca424988d1145e1eacb9789fd1f2e1c544f383dd046e516448d89b4865329243bf8a4b0df20e4c0368721012e0ca43948a2f11a21eacb9789fd0e9210fc1c489e707ba042c22a945906a224cc21189d312e602b40b0947487bf07040fd848b03b20f7c4be8461147e10d43008a59095e1b2c762443587be07ec0ec897d03c224e409181df12b6073404b93bb012e13cc247802509161b2c35e86c90c1e2c6478f927487bf07ec0f081d9039a0e4c39588d10f56165c1ef8649086919a604b8019003e1b2c35e86c90c0e048407581c9024601da324c4450d961af436481210392048c2bf443587261dfc4bf972f12d21ac48bd43df88c215c449043258c925c5a0fdc06d038207ec5248393064a0ca451786fd0e5223443d583de88171c2cb7743df88b2116c3bf8421083e292c4e989fd07c209ec4da432994920e4c247848d07e21c445258f970df227f43948fa92e5d0c96524839300da290c24986fb145e0fc4b9e872906be108c21088c512e6274c44b84610d0228ec7c98a4483f71dfc0fd83932e7e0e1c531893913e20c945018735079a116441e886b1e564dbc51a43258e42123c24687491f2e0e2438a836283f71dfc0fd84591e42116c1e28421083e0c944ee896513920f8c3a492f112890c963bf81fb08b6107c79080971ff245ec4b48461262215fa18bc9db04f6280a0fdc1c1107e226c46488090e5607ec0e08a53091e1224245831714b2181478f89a10d961af436489db1f3e132cb7e4317864a131c9fa8316864b509418bc9a1012e0ca424486bd0d92048418b89db048e4fcc26296fc83f720fc464872b10822234404860114b2181c4d0824504d2132c2d941c183f628842058a09086a0c9451483930cd20f7c3bf8a2b0382267c0128019003e008cb9784591e4227e41e283e312da1d249788b56838328ac5048a290726025c27980250032007c01181cd03be07645ab896d088a048c39588d10f565cbc4fc874902c24bc40e083fb015a0a02334ca09144228a41c980250032007c01187970cd2077c0ec81e116ae25b449692f3176e278c5be89f91f52223a334ca2d084a28a41c9845b107e23245f283d714390c960fd840b086a0c945048a2114520e4c3bf8a2b07be165c39588c511a220ac3d5875b0cd225b497b83c507ba52344f1466983f6102c5048435064a28a43bf8a2b07be0e4c39588c51056048c04b81f30cd11d6e04b81cd03b225b40918669a776264417d82f5135e273413d83ad13f1192623085768b2f123424593aa87bf1604504877f1456123c24683df07ba0f344f189f90e2a3e5a1efca21145228243bf8a2b0df224b4ba088d10f5607841c98097091e123497790ef08ae25b44e6841f1ff227e49548f9704f61c44474432594122884516842514521e5c1c983df064a24b40f09666864b28845168597143a15c41924597872610940128019003e008c5f28bd1118a23445ab87ab25f207644b68bb728c227e21efca2d091a122c2cb83d707be4bcc4f183c713f22edc4b688c10b46287a1efc3c5004a006400f802316ae0f6c1ef83cb13c626bc4fc870f0c92524a2cbc3d70b0110d620581fb0f3610d420581fb0f3910d621a840b141207ec5108a2714520e4caaa84eb09ca14ec24780250032123400f80232dde4ba4806870b0e1e288c4f1927311a21eac11b89af0b2e27e413d89cd05f2556479083db12da2edc5ab4597a4e623443d583c7111e3b7c7078edc886b102c5048a27091e122424586e1068e0be417f89cd135e3c7c62486088817165c3c185970f1a19a42cb81fb012e13940128019003e13ac011853b0812102c1a0836706e2278ca58847d125a080c3ad440b8b2e28b45138a2909e613ac421840b139a1a4433582f705e626444d7935f28d228944f1824724e6231444b8fcd0bda1b4c5a8440b8b2e19a427581fb09ca14ec510840911ce0e8421a4409812e139400c840b08121d9c23988f9813a) (q (ReplayFast.packedGroup 6 0x26a431b828b0d4d0f3604b8019003e0c8ca58892706aa251c1cdc20307130234a2e807701d90d560ee85b2845308a420383f3128e5afc4ef422988e611c41e289ef012e13cc27280190cb226a458c8637013a1d541fa873513bd07be275810509ca07ec3c4853b012e13cc00c81ef073647020fdc1050e4208a40fd838913c107ee11481fb13e208a41aa81fb820a07ea1c4c48b07121dd48e0835f86d60e74b944355862e0e4c37c8729119a22e411481050e42070404b8489091a27bc1aa835f07c638ac4a383430e9210fc13d8fb9138e3c4417c89870486071c265965486bf27bc1c986f90e522314415809706be0c7c75a82f9138e09ec1e6435593de13cc2728659135218dc1f08ede8453041418b879d0452278408289ef13e25b5c1c98729118e21ac1e2848f091a0d7c1aa873513be3e5c38886d10e6a277c04b863713520c7c1fd894703a60f7e10596b686ab0f14247848906aa18c42f387111e5627921e6c3ad13bd0d7e4f889ef091e122c4c3861106023c7c19289c684531c841c4874904510d5637c839324ce1ca2192c6f90726546c3944317820a1c844f983890e9207ec114d6f7106107ee0fd91c1073a18420fdc72107121dd4247848b0bfe0dac8e041ef88e211cc20084030347196447c41058f0e1e140e081fb03de04141ee83cd07c60c5c1f081a3078a1dfc1929731135208a43a4843f04f623144e3889705ea483c30289eb048e0d5478486071c150d5632f877c864b12342458355064a1c541ef43558e4212241fc8388864b0704246848b2e2210d43a492f12e2e0c942498599118228f2192c9b104f6273c17a8af513250c5e390848f091a251c4a487491f2e0e2438a83d4820b07ec0e081ef03461a5c19296d7020a0d541af8953062e279a205c7111f910c5e939810d118e21ac18b435f83de07040d181fb064a04141aa83930efe5b5c34b847f09161cac46288c7119e225c435888d081623c44a381df25da43bc2d9875706be271c26285290da61cc43998ff90bde209477e440b838207bc0d181fb064a04141aa83930e56231c43596d70efe01b434b8721091e11fc246848b0eae1b4439687310e661bd417e958b0aa60434450871711da208c300852912ae1b242568ef486ab1dfcb6b8697091629244ad89f103be0e1c1aa8bf708ae25f4210846113b628fc3408a59095e3dac76c4355907a21ac0868316820b07ec19296d703de068c1778721091e12340828355149227c42058a031f2e1c4452984b1081a1922258c1ef0efe025c211842112fa276c7fc86812552183a205c41f0816294ca48840d870e025c46f87ab08ae103411a81cd12725adc4d0440b80da123c244848d0e220fe437a435583f60c94b6b81ef07261ca446381050aa607ec19281a310d65b5c34b83178eae1b4439882fda5023e14ac5410583f60c94b6b81c103de1dfc0d1848f091a0d5424981050e2e0bf478c8f970e562c6c21a4105834607bc0fd832506aa025c08288dd119208a40859273127207f435e82ef012e181c36489a105f627040468b18845351ac4f84105838207bc0fd832503460d5424986d10c621804b6b86070d9204144c382fb05ea52444d489c704f6277a082c697070e04144d082fb05ea3a1418b89c0820b05cc177809708fe1cac462810b020a225c74287570da21b4c3988733051e562c46188a1114a3ce43eb90fb081626e44c188ef048a08a441184b10bdd102e04682b31632062c6ee4355adae01b43bf82ef0e42025c00c801f146a27941c98729118e21ac1aa840b0c0e1b244c982fb1362023458c8f0b03fa01da205c0970c8e26c41188581132607f4b5b43f98d7a5a221aad6d7091e123438b8a310dea174c3968754864b07ec0e0806d03de0d54192840b2e2218e451a83930df21ca446288d110561eac1d684350e920fe231cc1c105fa1bf41c98729118a231c468882b10d61eac1d68f2b086a1cb41fcc3f925e25c5c0ec92f6886b27ec24989fe88171c84247848d0e2a3e5c37a872d0652294c38087570816235a206d73f178d0c961aa832505fa5c3451a432583de0d540fd83930df21ca446887ab07260704b8683d517ee0c921eac94f092625521aac1fb038207bc390860107121cb43a483550652008c278816f1492256c50181df083e0f5449c973f08690f5652c895b012e123400f84eb0daa28fc2578b0303e616644be435583de1c841c487490e2607ec0d183d50c720d5491c840d13420bec4e046399406107c52489392e7e078421ac4571076102e415875887ab1c841c4872d06530e4c5fd41fb838207bc3bf81a314c6292c1c9872b119a234443087ab03f6180452d832907aa281420f8457039a077c0ec81e112ba25fc49d8461148212bc17780972d6e268c17d826513861344323808d0a4e2c621eac77f05de1c8404b848f091a1d247cb83890e2227cc51b810d0216257449d81fd2d6e268c17d82f5138609ec4ee43298efe0bbc3908097078a0ca45028749071227cc1ec83db13861bec4ae4329878e0f5431c89f283f70704036877f14c6292c1c9872b11a21eac462882b0e42123c246848b14aa124c51b81fb13e61c547cb86f5140a1cb43bb8329078a0f7ea46835306da4e32194c41f1f9e115c0a981cd03b207844bf8b43127507ee1c9877f05de08dc4e181fb046a268c19484570842) (ReplayFast.packedGroup 6 0x5c4c4ad42298e021c9c46887ab06a2252c4ac8947128a2cb41ee822886a31c0439388c710d60d444f0810712550d461f186d0823b298c50c895d148224ec32e8393023a076c7d3420596b218cc52e8a15040a24da192ca551422294c49a8955040b0e4c1f181db06c105862ba970d012e08143c4810502aa07bc16484f309ca194c00f80230b6a15bc0908b19011a0c845828133038654d40b08edf1c560f3c4f942c98dc23f220f7c78103de1cf40aa81050e420704272848f091a13ac245853b05920e1c18b83f1201a5c3c1b1971124e614ac4688edd0f560f1c1ec83db086a0f5497897171e420be42cc88c1136609ec4e8431789d60414272853b02aa0704244848d09160dd4309856d062e022453687e6862f070404b848b1a36131c61a806f0afd0b260f787210e7a07dc0aa81050382123c24589e913de124c4f283f1068e0be43048f1f138d07de247848d08b907be0aa81c103de0fc43c1924483df07040aa86e10f063f24922415582aa1c2c246848b0f02068e7e493aa82ab122424681f702aa44fc51a415583ee12242468155227e28da0aac10503de05543c481a3078a07dc164838d091e122493988c711a221ac3d58971062e179c114871114650c5e93988d10f56231c43588c510560d2404b848f0912122c4b885e70e22273c78f8611062a0f7c49781d318f2253c4b78bb9075a27ea164c48f09122864505871124e6231c43589710bcd07de0d183c5020a07bc0aa87890e1207dc1648a17142a49cc463810d10d65244368894b13ee18dc1fd89ac859304140f781550f12068c0fb8709078a025c1648a5d24e6231c435810b021a24dc4ac94910da2082c50083fb137e08c4147899b064a0c5cb5b42c983de0e1c08281550f12068c0fb83c506920b241c4947b064a49cc211841f118e042c086886b0da218dc1a88401081a0fec7b58944881b025c4e4931112d1100604b89a72622258a1c4c3870e120f140858939080220f4435810d12b652443688a0307f60e22200c097045211544ed8423262225f2164c10503de05543c481a303ee025c17782f906020bfc16489db1342092c1e9810b12710f4e037943485931c241e2809724e6231c085810d10d6524416483df06a3248c48f83fb12510b264c1894107f626220fbc09714be298c50c8b0b11a2042c08687ab1276257410581f705de0c04b5b89a283ef0e3450c83c5069251ec4478423140a25fc1fd953503ed08a617c9458834704140e081ef02aa1e240d1835114be298c50c838d045249cc1e383db118a2344502895d101e1eac3a4827b25e227744bf82f90842116c0d2917b0cbe0b221a8c78906a2285c1ee8228879b122c1cdcf411db90d463828349012e007c275822907ba0f9c715894b0e9209ec9788205011a02e44e585b501d20394177831f00ae3ebc907422989163d04b2741a3820a07bc0aa878909e6139432c81a306a23b7c1c485b904510e2652e863713810d461a483e52db508a608281ef02aa1e240d184f3091e009424582290c223c7c140422989ca13cc32c8edf012e123c5cb8711045218dc1478a15064a3ad418bc31513b108a604b84f3004a26c408589232d6e083618a82808347025c52f8a631432270c1c982ff07b208c4a3d8eb51346108418a89dc82ab07bc08281c1012e13c4272848909d6008c29d879d0872068c52f8a4b0a5608342398317080e0fcc4ae822902de0554a0e827c862f1e74239847109d6139429d809709e6006432c89c3163208c404e89a307ea1a0c18b420d8872025c279848f004a123476e820d079e3e5c3888281146e5374085893a841b025c19194b1040f102c2c041fb812e0c8ca588019003e0e6a0d1c1050f3a10e427584e50a7607bc0e080970032007c0d18a49148e08341a88323296224cc0fd83e712a6081c1c441fb85120d242e3809709163b7408584c503f63f1c0468dfc86a3291c27984e50cb226d431b83e51dbd08361a483c503f6101c1fa89b513fa18dc7da41fb88160d420d1c1ef020a1e7427584e50a760d240d18a5d071a1cac463886b03f611c4239820d080e25642059706841b025c27984e50032196458c809d07ea3a1450041fb820a068c52e81c103de0e3439588cf0f521e741a484f309ca122c0fd84c509960f3432c89bf041a3b7c1188da313360a3c13a8eb4879b070426581050872025c19194b1126e4c4c4bd81f908fa23d42bf41a3820a1e7421c84eb09ca14ec0f781c1012e006400f852b03460f3476e83e707a60f944ad8a031382080c046874904f60c8ca2e80ed25e22f6403b43cd8a561e74278802308e60f3420383f302de256c75481751cf50f3627984e50cb2270431b8f008347070429581050f3a13ac272853b012e13cc00c81fb08e211cc1e683f307ea068a1e6c1ef020a070493988c70a5607ec435879d079a101c20584011d0a27ea200c10d1d0a25221e6c3c50da23a1431b89aa862f1e7427980250452101c14242298692102c0e9894f0216247a0fdc1050f3a10e427584e50a7607bc04b8019003e3b741f383d307ca07ec19194b104520e6c4a44229891e12347cb87110b0107ee04b84f3091e009424683cf1f2e1c4414089b129ba042c49141ef820a070427284eb062e07ec21c87890a7607bc4f796d713ce27c42958727119a231c46788b910d622341148edd079a))) (q (q (ReplayFast.packedGroup 6 0x25c2da972683f7047424784890e161d9c2f341ef891e12341ba83812019058644e865c825b0afc8f2411d823a1b24275811d09ca550208ec11d07ae04b4082811d0382025c247848b03f61e4c3cb832b0d7a1ac4090822902c207bc2b8806f0c1e44242ff837d04d6082c1a88325147a168c4ba435193ce166c4b34325846a265c2cd89608417295c4fa8235134907be0e08105025a07ec3cb8793045207bc0e0810503f61e5c04b8793065604b435886bd024208a4279802528fe5bc41054229891611cc1cd420b820a07ec3cb80970f260cac35886bd024251fc1d0860500da04b408e84e50032058458c847d00ae082c04e94571f921b6437b857f214604bc08c81d706a208a449c895b020e27c2114c727118a233c44b87a904520c921a8c925138e041c4a2420b80ae1e4c302879700da122424683f50abe1b6437b857f214604bc08c81d704161c9c46288cf112e1ea4192822913a6166c4b24325949a24f41aa8980845321f4522859b12ed082e52c8a6513b61a4c50141fb812e13cc2728025003216e419287910452194c30981211632082c0fd82a526090ce61fa809c864b04742ba81c1020a04742dc87950d96058404b86bd16320484358812d03de09bc1928edf286e5c34046835123f6105a192c7950d9616e40b080570672174c19243398f2a1af436585b902c215bc04b8b19024201b4b868097011a1224246801f00460ce4262835b1db90ce604b808d0912123400f802306720d6e0c684170abe070c36c81330766428a19cc48b1db104b6082811d038204b43ca86bd0672174c780848b098a3bea1a8c09709e6009493a4339ae1a382a18bcf05098a3bfa0f7c019003e01dcaf18160825b07bc09683c5023a13cc27287910ca608a42ba81fa84531e441a841fb812e006400f812101d601dc1d0847d2dfe05520f7c105025a1e4c04b8797065605841e284f3004a07bca6e96f1296107be3c980970f2e0cac00c848d003e122c03b83a108fa0de49c64161812e03b407586bd2bb104b608285b90f261e5c245848d0b72025c104857f0ada0df4096809708f20cac247848b0d6217fc13c860e825b025c101820909e2008c0fc816b06560f1400f96fb26821af435882b31be22c2208ec11d0b72165a08ec1c1020a5c6408e81ef0d965c6c1b180970032007c0b086c90d7a048458c80eb025a49143c897110cba231c435859b2e2e10dc5c483c520723eb423e412d8382124c37c872f012e13c40118393084a1ca446388d110d61eaca4489b1011a0f541f18bf708ae5c5c0ed81c3025a544c0b74161823a1b2408e86bd06c607040829719023a05840f786cb2e361be43978097024203ac39388c510563f34114860f0d022754987810503de0d8c0e0971b0df20474b8c81610d961c9c090809701d623144158fcd0452231c435872f03f61d4a114c72f0c0a09bc527867113aa0bb4a84843b248a0eb421a41fb820a07bc1b181c12e361be439388cd1016015c479971902c204742478019091a007c24589990c1e01dc1cb86810bfe04d44ea837d04820ddc339826918d216842ce856d126107be08e878b0b2d0586358811d820a5c641b181c109e613acb87811d02c249141c9842502aa197c9ab869103de124ca8f88c51f9a1dcc396873903ee10d44f2827b046e26c20f7c425072628c458588c51f9a1dcc1ca872d04f607dc4db89e905fe0f64a3d4161823a04143c784eb09ca14ec04b84f302aa1a4418c840929ba16020aac61326be182208ec60906c60704b8d86f9020a5c64397970f0f261e5404b861307420c9c9af865f2dfe59b41e2811d146218cc3aa88dd11ae23247e6951f06b64bf208ed71b1616231c435955e820b05840aa811d06c60704082970f03de1c8404b848f091a007c275848b0c26182478f935f0cbe07ec05c97170f121dd492283930846275417c83472e7a1bd40e681d50dee04b492e806f0a4e08a4075412d825a24ba105c20b00de03aa0fdc1610b6a118404b8155020a1824309811d0382122c2be806f26721cecae84161823a04140f784e509d614ec1c3879d08721a0c2c0411d82aa13cc08284e503de194c39081c1091e1234275848b023a14ec3ce831708720d84090838707421a0c3048b051e3e4d7c32f87750dea1bdc38a81fb02c215fc02b812f0712292452389e713a625cc49987190e4e0ce41c688c5119a507c45c86a10d46131415b8e4e87130e2452e89f112fa24e4a88838b26261f8c45b43898e4e233446788b90f52544449b897b06ab0e6498941d794a624d452189750732075c0a041fb8e4204740f78105062e123c246838702aa18249af87750dea1bdc3ce843909d6139429d868303820c842e98a5114a624d452197410a56233c446835512aa101c0fd438782aa04143094361820a07bc3ce815506a34e7404b411d89e600941a896bb02390d4604b85b50aea16e411480c501a248a2114c15509e6041427281ef0ca6070404b848b0c260c7c190816182c2131c2628dba82c336d42658ef6823b04140aa81ef059213cc27286530e42058408e4205a146184a0b0c36d012e006400f85b50aea16e4090968d01d504763c4810502aa07bc16484f309ca194c3908097091e0064246801f091605842da85750ade16e409080eb00ae01dc192811d040a18241378f1f0bfe1dd437a87150452) (ReplayFast.packedGroup 6 0x123c246870b201a07dc51189e3021a042c4a6892d1e2a08dc4d74321820e287404b8a2b06420f141c489e3021a042c1f2894d125a3c544d743898e260c96a018612864304140838a2b118e1bdc2ac8a1c820f04140838a271f921bdc38687110e2a28ac5148a2313c60e343948633119a231c444886b0bae0d3c3698754861f13942759540820f122c08284891dca041c2058612820f139427581070aea14ec04b806f0711041e08284e509d60e2c29d81072dd9075e082848909161f9c68341079f92006400f8077071613941ca826f04ee04142bf805709e6122437086f70e1a1c4438a879d0f26194c30484391e5254dc08c81d71dde1e7427284f30ca60c3c1908325020e14ac3198a4a820f27bc0838958872f13cc27587750c061a2a1cac4e509d60e2c29d838f820a1224774438b820a12242d785b507123ba427284f3091212342af870d0e22194c0828eef0032007c03b8097091212342af870d0e220c8418f830f0a0e5c3419084e509e6194c082809709123af434f8a5113de297c20e8405020e02345ac4389820a5bb21c3c84501d50c3e187893a86c7289c08284f3091213ac391872126ae289451686671a310d8608284891a0e503c5d243558a0e22f495a84b686a30bd44ec4339853237a2195ca37146618dc4d84325812e0c8c2038f0e862f099494c4311880e49aa187c9370c6624d208ec94112b2257c4ae8945023a22d433586a285930db4837420fa102083c4cd82ff131d09f64ac894105ee2512114c13529dd083e17d82f1139508362098bbe840f123c24488e083a727844c382f5138d068e52f8a190602268a08ec95d128618dc4ac410583a6047436581050e161e2c246848b0345041627284eb112a074c35e8104838306349e04105820a04741078207041a025c2728019003e2c64b938077038208a421994b107e60ce2114c20d0032007c03b8105012e1e5c2ba8229011a09f450589e1021a252a13ec27d13e228d4086895a84fb0834120838f020a0474103872b118e21ac13e89f513e627944a3872f07c63caa13ec1050f2e083437f81d3023a180413d89d706220cac17a810d128909064c38993021a2502114c20d0032007c03b81050f2e15cc08e820703a601b4272848f091202742f390290c021bdc114824106a210f433442418482270411889f08483025c00c801f04fa10ec5dc94df138a090417d83108453263c4f082311359070604b8105023a083c1039727041a006400f807716320484279802504520704142427d93ae0c4417d90808383041408e820703a6070404b84f1004602340b7827d0f2e15cc0e1835106aa0c3c1c7872b118a20ac164894712be10a44a442c9879a0f2c5fa427d891a122c3c8840b2755081e04b85b90f2e08241034229841e047408296912022025c58c808d064a1062107c11d10621af40e9420d83a6181c08e420b8782064a0e9c105012e13cc2728019003e074c13e820d0592184411487950f26196410781fb00ee082a114c2c92c2209f4244822928090b2618b8277012e01bc10681d3023a0414246848b06c20b241ad871106f2370a1b0c11d091e122438585e7062e025c037827d091a2aec974872520d10c5e08e820d03a604140e08097091e1224245967f06b61c2c2f383170f3616d459783d125d10c5eb3f8097213a52c418b435b8f2a1e4c1d0966c8593025c3ca87932cda0dc4628422995764ba2106c2ef068e139413e84f3045219649748025012e0834b08422986b6041408e836105de0d1c13e81c1012e13cc247848d09d608a44c189a1134a266c38996110c221bd41b1879513460c6431b8691130a19ac16443638e5a266c17780970e8626241b1878f0632265c4c2852b085d0d8e215898305de123c245832f131e3c741c983c90cbe51b422a4361812e123c244832711c21e52114c489130626844c3940513460f94114435b84fa041404b84f30912009412d9405274e1e52187c30f07990d565068a1b0b4625aa1a8c995134a168c4b0434185ee0c044e5432b9326282c17a89ce84fb0474247827d0e16122462443179f92452213ec1d3020a025c27980250f2a1e4c107827d252a517213ec09703a604143ca8793064609f410784e50032007c275848b0c2207ec03b9729108a2254075427d86d60ddcb3641fb812e13cc24784eb0916537481c86912b99074e08e810503f61e543c9827d062e101c04b820f08e2118ca2b832507e6008c278816f0bbe3f240e9432587e6008c278840702de123c244832b0bcd0c5e3ca8471012e13cc27284eb0cb2180c34594d128fe2a3468b42c989ca13ac2458895062d09f608281fb0f261e5408e84f3091e584419286e1172e0d0404b820f09e2101caa582c903a709f40e986f90dfa28da192c10503f61e5423884630f26025c107811d09e613c4247848d00460c94203945707e605bc3a686f506571bdc38881d304fb256ca1b8a9c83a70fcc20381d313ca27cc4ef8947172a2c2a0e9c407004613c41f9816f078a025c2449273118a231c415886b065604340e9941d13f628dc13e83af2e090cae4a4949112b90c9608281fb0f2a1e4c04b820f023a13cc272848f003212348e68831172e1c44b4883f5013a0c9498c8a9d128208c44a34325936226a4086894286230c441054229934626944c1898713361cbc31b968a8417)) (q (ReplayFast.packedGroup 6 0x6408284890d7a3bbc011810509121ac477840238cbe006434b8105012e13c424480230c2e00943658ebd020e39bc0b8816b22f607f4101914907ae1e5a083c48b0912041477285090a4e025c23f80810b12408c270886f0f9214c47f696ed01863922012c09703e61184888401f8912041474d4019820a025c2448019091a007c275848b020e07dc190830f0b72075c01287250ae615b4230811902de047405c81a703463624914807701a2074a0d1c1f7061e041419085b9004a13ac230801f023a02e4083857302de068c0d388c50e321234245856d0232025c2448d0b1b5a392491481a501a224844b28ebd07320adc15d8820834f0414b75411d83ee041418796eb020e07dc19080250ae605bc0d188cd10c20414267811d09a5068e585872b073224ba08ec10703ee0c3c19085b903ae00943928573091a122c2b6811902de068c04b831503a611840d38937125e248437e8b0b118a231c4688fcd10d61eac0e7892b072624840e8891f012e047417f8923011a49acb158190823b108c04b8489023a11540d283c52e4602ec0cc41cf8f1e1e24164893b127a0f1439784310eaa1a643b941a7820e07dc18783210b72075c01287250ae61234245856d023205bc0d18097062a074c23083990e56231c43581a712de073c0ea894f14160c443c7878905920cac51b8a39078a1cbc9b141a783ee05bc08283990e56231c4358107061e0c842dc81d7004a1c942b9848d091615b408c81a3012e0c540e9846109e6139424486fd0212042c0f781fb034e25ac49f896724722f0432b89752e02258a0d3c321020a16e4246848b03ee00942b681a3012e0c540b783990e56231c4358461020e0c3c0eb87250ae604640e981ef03f6233444488c51f9a0db427984e5091e12240ea894b13c248e45e08657142226b431a85d71d7e1b4c304869d034e0a2c3aa8f1f0ee63ec453341fb86f21e3c3c482c9078a07ec4a3895d12be515c352872f0ea907ee1e2809706220fd420189a913be27cc31b936083df25ec4ac89ef03aa285420182c883a70414244848b1d2e3a640e984c9146624dca339482834712342458321004a15b41be84610ae61c9418781d70b72006400f80772e520b4c1bc836d012e56c4075416f891a122c082832103ee00942b6837d08c215cc392830f03ae16e408380970912006400f897d1272068c0f78077134205bc02d97291b120b740e781d5033e03b44ad8a171af2063416441ef9272297451a8097062a074c0e781d512b6285c1648403021627c20e9c10509e61394244848d1d323a1c34f869d1d3a3a7c9748653072e3ee20d1c321004a15cc49c810508c225f452e848d091615b41bc8725061e075c2dc809709e6122400f84eb0172276c0b781a303aa285c3c78789064e0d6c532869101d238b43358ec11de5068e0fb830f020a0c842dc802508c225f42b9893909d6007c05c816f0346276c52e809709e212240118e29245209d40d58e871cbe0bcc0b5818d24d627020d1c105012e122424580eb064e285c0ea8e971ce23a620b7c32103ee00942b98939020a11844be85b90912006400f80771342016c6c481a51ad50096082830f03ee0094b764155a9a651c208ec1050912122c6ca8ebb09923ae2012c321004a1e24083857d012e123c245806f0c223c7c0aa811d2bce083c1b0411d812e041c2be806f0c26053c7cd81550916123c0128097020e15f403786111e3e015c19081050f121e042dc830f0912068cb15816f06c203445798191023a25020b7c09709d60bbc0b78bd9011a09020d1c155078a122c2478025012e041c2be806f0c223c7c0a38321020a1e243c08721061e075c2dc8489088a49340e4887f018a1df439683610346074c0b7899b13423b04b45416f86820d4450a41558916123c0128097020e15f403786111e3e0414309814700ae0c843c085b909e21224011953f29a22efc120811d15e62a8482e816f02d610fc0e4411d84fa25744ad8b39038d0096083857d012e00940379611020e15f4012809700de047418781d703f500961878321023a041c2be81d70b72025c278802503de081c1b6838102464ba4118820d2e66524c38581550c2642acb5b4231820a13c4244802302d62a8449f89510b46257a103c30f064216e40eb81070afa047404b815127760dbc0fdc61325d2081a0f7c48f091a40340f7836f02a10476083857d064216e404b8795023a0c9cb5b411d89160c3c08e81070afa1e541d183210b7207ecac7972883f7025c27984eb0d220c641c3411d8f2a041c2be830f03ae025c00c801f00de584430886130b8e04742fc96ff29bd047604b806f020a0c842dc848f0912122c78e811d03f63bc208ec1050f2a025c24482ef01a20c8c238819915e604720fdc1050f2a051c135809700de0c842dc830f0b5e12240fd83c506c23ba434e8a5d133627bc5308a5f04621cbc6d5968a86c304142448ebc83af07dc08381050912075c64a860a8643041c2cb41f7820e287451486fd144e07dc1b1830f0e4e0d8446290411f9a1cb419096ef0e8628b44fc8b510856273447b87728643289c08284f309ca122451583210ca6288c3198eee864328ac0fb848f0912179c0fb8363144e0c3c1b090410e5a041c50e8a290dfa1c9c463886b0c621d4a0fbca290dee1c9c1b18107143a0c8436d86e1012e) (ReplayFast.packedGroup 6 0x59aa217c74f294510ae20183f68853171c212c28f004510661a8852701d610648c8840d1d463a6c2628423ad3613142818c7e88330d4429380eb23220fda1e5d561079510361a88e2e87bf0d4429380eb07be102e1a88e931c5e140472f904d0bc6070c0c98359035605f41a78b3287bf3a341ef84099d463a6c5938eae88070d44200c501073638bc7588e931d5e0a4c82685c700450fdeab0835107970f2c75143df86a2149c0758029032647c21e5ce9b1c5e3ac41c3cfed257a55221a8d28b06a20f7c280838707963e0a1f8c0192ce2572427b438782560d441ef80bb00323084280852501120e1a1efc351262e0f7a0b1c019232a140c7b98163216d0f7e1ef83510256149c6c4839502410f7e1a8812b0a4e02ec6c481211a2646c21a8c3df06a23e0c15283e5005a0fc4666808924910fc60c98f8887cb04ac6c743518a4e0d4431881211d350d461ef812b06a200b47c19197054a3644747839b00863b7c0168501209a01cc03a86072a7e0d3c56c43518a4e0d4463d8c931d390d46ab0812b1b1636441a88d8887c71f543fe912887bf04ac05d8d8e86a3189415485031b0a364c34e84c506a10cd616e8525016e404c00e936d00961ad478692cf06690f2e152939a875f15741ac439585ce5cac659420b8c4a3cca095c12b072a3a8c01c84c904160ebc35a8deb020b0a6c0828cbb23590cc614d8330867f3cec429833f24fd0f261e78de486630cc408243af841604ac75183af099219dc6f543af8072141c2648def05360e8a105c395075e1ad40958ea307960f2410582ab225a3fa472f8081226e5a6410e83f52b8a096c079951484170f24016850105425a6492d8089199a082c89843c987be0aac71783c91d350f7e7499137043a3a6c14c84c90ba60d3c7b643d98e4656d21ebd4b90026149405f86b5189a02642749356879f5a6ca6643af82563a8c1e583ae87931324a6685d319d6211c12d8f3b2c110ebe28384c91d6252ac438886f1e76214c98e8e2f00fe49fc2cf9296866317a4a54432b90aa220442c412b9d5e0ebc1ca812b1d461324195833105120f246f580ff1d350f26a7985e929da21543de80871bd50cc626480570a4e0f5c07283c91e8e0f3c30f86c100721324b1491c71f761ebc030825b17ce0cc21ebc6c10072132416e852529e64a7c2f494ed10aa216442487b900c2096c19787830caa0f3e2e384971d350cae09583951d46132402b8527065603941e483cf05461b042648f47066e171c24b8de51a4e0f563de8b4d01090cde01c84c90caa0f54b0287af00c2096c1988337056a1e0c9c187cb10ae53b43338acb04662c721ead40d158a08cc58b43cf9bde03fc74f43c99b8a03fc714432b872a0cac758439790e221bc43988490f66125cb198494867f166498e412b872a0cfc09583d11d5d04ae19f802d0a023a8c1ca83cf0d2e00e428384c90112149c8c78cd11d66144471896050f5e21bc030805f0a5e096c09a85af226218442bf97290dd61b6c3748f1d04a6074cb35812a867f3a8c1ca83971d5e132419f438b803200e4264886f10e6471c1e487b309da1a141c58060867f0abc28191710b8e022474d8ccd092e0cfcb4d8e2e872f3a8c1ca83cf0d2e13242938e9b1d5e3ac428185111c5e0e5c8dc43d1855e335a1e7d2370992141c74d8eaf2a320f36281963887974a2c1ca43c980723cec42993832b4e53b21b1c08906c50ebe8c78394874746b4ab1810504b61a5cb224395872a3a8c7468265281a1a7c757439b8d3e1a747594395872a3a8c6f58f7f1d190e5694983951d46187c354839a85d31aa430f852524c61a3c1748be7286a15ea1cdc5070992015c74d8e8d1ebe1ec43d787b31092214c4398497092a53b498e88bd0b8e154cb2085e90ac216bc71785252b2215ec347824b28690e5e2e384972c0a211a1cacea31d623a34132965c87270d3c1ac8b6086c7006401695c90a020b742928362871f00cc2868c5287171e0cb1343898552335a1c3c2e70c560d8e27b83618a0200b48988f230e8e48921adc28d2dc90d468fc951886831604120857e867f02fc626432b8a4e0ca62888ea28647062c1db956c86430b9c841862b114600746c14315ac3e560418343118d0e4d62187c625050d0bfe0618b5485e70cf419f879e85931c541ce835684fb103c8e0426b885a046c7c542578fae5622120c711209108c6117941925ea3cf430185712cb1083e1528f82841b02f4a474207878244c20fdc34f2b1237b20fbc6170d3646a20f7d2bd2d39075e0c085b12a71075681380e883a700641298257004d0746193909c839f13247ad41a79d1a05dc73341a3876e062c0b7d53b050d047614383f705010416a7695e9010d025e0628eb8804b080c188401f85323e5200cc0190d920e3c012801f039a006404b8527020a1b2c07641058a4e009408296ed003e16c400c809714421e2c3c28791145628a45168a090e5e0ca41f083e3135e02344a640258032007c364848b020a1ac477c84890d7a3bbc3658097004a3b8c75c8ee70b624d14438886f0f7a3cecb4e8e45017647a470240258032007c364838f00321a5c9fd886f1e7648540128018820f061414e808a804b1a5c04b810509124fec43887bd1fe2009405d8e08804b04142448e488047185c000863c803f007c00c86c9071d007e00f85b9003e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xeec6898ed687770994228828b06060ad4347852527e239220abc0f907764644704812b011200a48c88ef11d7a1a741f28e491fda0afc3e487cf0fd63fd4a258ed70c4a0aa48f8903502e639bc0ce80f32286448c0ab43e5a322344401480bb00864174a73807304de500c76b924d08a20d3c57e8ad0877703e429383bb01da358420c84c909a90eee09592930a063af47788dad0d3a073c13287b71fea1894154943f1dae0c963b394f681f304ac1dd83e509e6131407c96791ba103e6262949718e61aa430f84c5011221c43f58849092e171c9208ddd064a15643b3865309ce22ac10280f9037a5b9c40943259bc606646ff834f064a2d822acc5c726e913ce26284f3292d14a6292935709ef00a405d945287cb0eec09583e5098a158c1e443e582560f9426285071b3600e4a5b813b0f621ebc595938b10923cec42985af0b8e1254b1294ed263a154c71c85e908b7158417443e5898a525c35485030c3e13144388873106621243d984970b8e455c587828905621d3c22d83e489e7140c2628871109231fa278c871109213ac24b43bb8256131428383bb09ee37dc20c954926365464438887710f21c1c2e385cd10663fd43fc84f3083215546fb8c6d18e213c42158dfe89ef13140959635086913ce2d786bd09e5135635e8af8877704ac1dd8e1f1da616c426a44f381124c6ca8c93d115f113566a78d4b098a18c445e88711066212424b84950baa17342aa84d51dc20a2c2288183069e0fa41f7873529761d4a26ac86f1e7621c43f580290a060ac49e0969f031a396c741803f09a913c6145845103060d3ca1f944b20ae0fa40f683ef04c6090c21687351ea10eee1dd812a89d7171c21ac5030c4a0aa48b943bb8776106421a84c5296e1ec442484ad892e171c22fc2a90d2e4b448bb848e88b711440c1903e886b370434e8d9a883337dc34e8e1e8777131428395472a3221cc2e387b307920eec158937487770eecaa388730f660f2443b8ff510e220cc26283e5296e366c228944b03060d3c15a83e907520aa4b1843e59d6a3d7c6d243bb898a141ca8c85c705124dd41dd43c99bee3d7c6b043bb898a141ca8c8233281a36941458d9a825704ac7514351877659a2164c7750f3104ae16484ad0d6a0f241f282752c220314015843506a204ac044845b0536117c04387bf0fae1eec79d87c31006378c717927f05de3a4c1a795e30b8e2dac11f81af0831117eae195c5003a117c73c445585120a5cb4c90ab08aa3b7a272c19116a511561d9801d08a913761dc8284895b116c1f2843505924b6414d87c31fd609d475882d52acd0c6e13a831b059a426a164ce8d08b61a7c21a828d095a0b24283841d21d21f0c3dd8feb1fea3cec42984dd0b8e190c3a785af0a0e38bc01f927f0b3212e435890070bd211247fd861089bb43a43dd88531e76141c20e85071c5e00fc93f859909721ac487f44b188c2163a256ce8d079204ac21a82c908b6363c01591e90f863fd47f5869f051a14940448ccd2b9212b47f386b126fe182412d85f3060e4bac0a444ad999a010c34f828d0a4a02242e3863d09be0b9c8419225033611148128e7924d2397a00cc0190c8904a600c812882630064098448f803234aa246c0192d2d122e00c8f7289130064abe447f803240aa230c0190e7d117600c84f6804f006401342c99d1a04ac1a883c9086a116c6c7869f051a01f428384831d62185c8f490090f861eec6658cc71fd6568cab387330b8e17442e58fe70b9216142f48885297a231c30783c5030e0d3c32e82c903322d9a22dc3c9025610346c7443f83322a4a21bc25b04de09dc18390a522090f561db963f21490f261ea83c923fe3a6a214c2b52341102e34f956287930f541a8812b1ab2149c6f38de50a4e18c464983c91b890f560958527086a10dc1ea84291d390f56095843f1b1210dc20583d50869115613a90ab002e39e21eac0c51c520ab413a86c107aa1f247a182b52bc110fe21a84c5086e333c1f244379d5e10d40958d8f086e131474d44379d3610dc21f861f0d2e141c0448ccd1d1a0a348e9935b1fba57f42e385530b5e38bc455861304de39da21fc5071d1a0d6c758443798ca3a3221ac3511bd510be2e3842b854e4dd2214cd911926400220cc00b043e1f94087440b9d360d446f581992ad61314044808523a253e485887bd10e222f42d786970aa6171c9da8a8a8813500ca3944038c4a45ba1efc69d07bd100601f80f30737459c86f43518736102488b835087ef4f7c1d7c3af15a50d461cd84091f060a941a883f708120f94746842f08150d4674683510c62102420183e486a30f94014839b232e10241f2835108023a3a206d1911d5d1026206839b07ca4314204440d87360f942048ea300523d2474d8eb11d5e13145b144099d1a10241fbc3e500520e6c8cb43878a1a0e1a1cdc12b073603446c743df857e4b921e5c2bf182d0e6e74683df06a2149c07583f70736102420683cb1d45003e00784dd219e08ea1e5d0351cbe00fc241862b054a16247f4817301e630e4890439b87ee0e6c1a88e2f1d623abc1e58501085241321fbd1911a260fda1efce8d07be0d4429380eb083210ac204842f881a140401480891d4633347498eaf120e1a7c79193bd0b8e178cae4855b226259c41e0842f0c8622844528f3b0ffe3d0c6f682b5043a) (q (ReplayFast.packedGroup 6 0x158c7af410981e60d2cb4d81ab27ae04249d140998132431c6bf80f31b7e47bc0b9834b251635c21a5c03f0735026604c8d9b019e00a48cb8ed08133149c04c812118f6149c0909147017a369414582a9157905663a783ec813305646b88029019e39642818c5723ea0264721834f22362bd45694159870e00fc1a581ab21be0564b3e87cb0a0616bc42b8dbf2726052ca4a434b9afe00a406791971d01056601f81ab21be16243e487eb02b223548fa41599b7e37040798d1302b205f46d2433d8f8e141c95c82651e9e1ec43d78be3067a088410f87fd1e76214c11f8f43263a53b41a582bb0e3e047cb7445638ac61ec2349c2a90c4a5cacab8468b85521894b958f3287270e4c45e4687851e0a2c76f468585a65a64793868c8d0738ec0e78d728d032c9c5788dac8ce716bc8614671810612ac02086992b564a3a334c4c9272a21bc79d8fed1cb1199e0908eee8c9303146e046478a06140477746379de21a7475e45b38eda1a322d1c19b0eda16aa257c34f17f10fc606890b684a31a74132943e845b2bf4a2e41fb8d3e548207cc29f076e502a020c12b01f207ec1288637045a12bc6368c710b46015c1f882ef04ea0b4c2d881a5242a1f243e587cd0fd61fdc9bf85e3248201046ee93671bfe378c0cc8359069e07a459e922716b50fc6095803f07e237da2d1c5a31ac112be70484050b6508b607c81fb0c6e094470f8699045a04aa1ead27f1e86066c15a941102e10b9682c828505ca0b84257431b876e0a7c9f6828506363d52128c63701f207ec283812b0a4e37443238d61018a324c6fb8e09160e0f54639802b011214940628df70d3e010c09585272b9216c49a288771fea192421b900f028e053c91f8651214a40cc35882508c9316c46ee80c51bee53549a243d58256387c0628df7160e149c6498e0918e619242d8802b0112492434f8043018a149c9f78dab10ee171c7fa904d1fce138c2748437201e051c0a7857526de421c5d081d507aa0aca21bc043086d19266ee85b10c2e4fbc373886e8c8f37443238e1f099218aca4b8039099221bc43988530f6653b4aef85e9202e37da323c527006a1a64a598df68c6f03e40fd8e1c89ef0edc9f68285015a59d2257d24d2b790d8e9b89670845b00fcb3041fb86c604ac25784f70c8e140482693bd0b8e154c92b8637045a48543e487d50fd61ff49208e67206a07ec75a422d8512007c7f4903502e6399c66a914301e61f2411687d50229191e27b86370c8e1a64b548ebd21ae3bc2323c029011218e46888ebd01a209d492b82a109d23d5403a80790502011c167924c8c73141c26290b88c6f00fc1f844f789ee1404826863724b23b4231bc5c7277a154c90a87c90faa1fac3fe863524823b7c81a8e808c6b0a2c0fd44f7807e3bbc2629662895f0d8c09580890c6a18dc280904d277a495c25784f71c7112be280812b209a171c9de828f0d3e12bc31c8e5b0b6236aa322c00b1bd918e6648869f051e140482685c700520224ad2887110f23f543fc86430e9e18e472185b118ba388cb38847f22621dd41e096688c7340d4acd8e2289ef03142578ce90d3213dc76944af805202ec02184ae8c6f18d404486371a2239240628ebd0d3e18e41528ed727f61a7c43b8ff5287e096c82e4639808602ec014969f09c6307231bc4c52add12be82e80730c06181c2b88b1f15f212bc5864635805202242938d491cb202ec062804319263b447778501209a13dc9de905d00e63c1c30385750d3a16c45894633a25a06340758f888c1700b42809131277a18bc67945d585ba0f622bdd28b1ae90d8e2bd812b06c617542d18dad1b7e140401693bd094a154c2e392150f921f543f587fd248235fc8968da5053207ee0c181fa8baf1a64b3045d5807e168c6cd8dbf07e31a7cb3043638af604ac29383f1259631046b88dad0a220d8c6e043f182564b2c6cd8d711b5a36fc34f93fb10e21fac0168501025602242ea8dc10a4a310425283f124d917564388fd5051e44ccab3457b825615ec2629679098a04ac945956f1cb1163e78385111cb115ee262967907150e4e0e796410f5d0e2e29381211cb22c9c71c435587f60cba19bc01525450b6e13a82558c225ca41298255235503e607c812b066e49940628dd10d82464401f8e09098a0d5470f84c5018a374401f82750a0e149c1c995470716211c16d439390e221bc4248853092e3f8425b438b8a2258146e8433781f204ac044838b18e635842648039066e0d54704921f1aba378c0cc855d072637fa1aac3552cc637421aad4f30bd216c41aa43379ac2149c70f851101ca374419b918f1c110cde70f84c90d8215ecaa39605108e125c2e382a3066d0e2e09582af0a06163c8b885c70b6602242cb8503055e4b8c357861f252616c46d68e4909920e2c9c845b3898a3f7a2cbc2af07ad163e157812b0a4e163c2cb92931b5a39242d1c4c90072598a2cbc511173a3bc22c7c12b098a1b04a4b84c510e2158e42485628af700e426286d68ac7125c20cc5c70777140c3128f6e82af17cc31040f981f2055c09583bb23221064704452985ce0a02279d0a52105106604486a90c3e14a48c88ebd1c9216c46898ed7030648821ddc6a907760f967048d611bee17840e787af10a643fca7643bb8d524a4c30f8dad1d7a13240e787b70f5e3fd442994ed0bd2) (ReplayFast.packedGroup 6 0x7c1a7869f07363e2456c8173031235fc079932d0d6237021cdc69f0022132461e8501005a3104898834f1e46171c04184ab008202f46b8954f1b8216e4358877517f2414c5fe81f90b362e421c5c76b08f61b2c39e9052867b5b1c0a5804504534524a2491108413020c2558041019e3e0c144850123ea063c0b98c75277a154c79185c70bc23b7c5f6834f04123892110c34f0c0e2b62104c0f32236045412d81098fb6200c11f40118212004404184ab008240b40c48209036647bc7248e5916c644f472d42098022020c2558041205a04241048d7118ea443c1c58e48841304240088083095601048168e3915e2073c72c87b10f66212443982091c9212b4aa34209810612ac1d780408367062406a8f888213020c2558041002206240d991ef01aa3e2408482091e0e3bbc11094cb1b7d088601f807f0a0e120c1cb85310a5e58142d7847b0f5e08a410d4109802206240d980d51f120824084822116c6532c6e04221a99636b2084c1b3002200fc283818901aa0a8496d809509ce13a400a801702d60a040cd82b517c64b9412d8108841300440c4913d03670cf41e7839b079e088419e801103123fa41448671002206247c4802d0a020f3c5d282210956197c6748ce719c60e3c34b91310b721bac2c687750f3606cc1048cbc87ab0f041ea43cf84422bc419e4221802208841e78c751b350f3e19e839b879e3af2110c01103120e6c7f4828918ea00b42808507067a1a7c298886f1e7649fc0cd8c8910a64e4c08f933f10ee3fd443887fd0faa21e401f92e505760adc1ef807f0906310411080ef237644c21cdc507067a1a7c298886f1e7649fc0cd80110d0200a406784a9206d0cf619e801103120e6c1fb91f71da10fde1fb803f0d450e6e2f684231da200440c48ebd007e01fc2838483072e14c434b839a884717b419e809f084619a41748ef2884717b40088189084517b600885ed1b36443c76845ed867a00fc2f686a387be3c1a2f6c03f0022443c1ef8dc087ef00441d7c18923ed0cf60088189075e0fdc0168fe9051240d48f88edf1da244cc19e43f7875e00440c483f708460ba47774423a3e2005c65982b51e861f2c3d992b887ef3b442118ebc85d300fc03f848305d10ebe00883af18ea00b40c491f11b7d0ebe1d784e309ce13a42818dbf019e00a400881890366141c1fb853110de3cec93f819b02d612a600d96c687ef00bc34b93571f761de4b5843af8022062480e8dad1b7e1aa41cdd1f10776005c2e38cb3092e0ad47e2434dad9238ea110c71d0f3e5a3c11085ed113e20a41a68263047e0c342e3839129e212a2174c3970725004604184ab0082004417480cf192e063c1cd83f71cd50e6e079801105d2033c64b818f02e60fdc1a58bed1c850ba6008911905d20e6c7338af11afd0e6e00882e9096a18c41cd8af11d6a05f420083ae8ce33b4c8a68f22873703cc2838d9b1b4a1a7c0be834f0a6221c43ea8d7702290ba6008911900220ba41cad2931d010ba600883951b7e3b4425a80f3002200b42808edf02fa0ba21cad29300210ba613281cf05160e6a008c0830956010400882e9072a19c401493dd1dae033c150925709d20d3c14c8ab72862500c1ac80710db600747b846718a0e004473782e9072a3af434f853110de033c01480f30906500476b817d0ce2392498b90c91de119c61a58e6e872b033c01491971ddd0ba60088dad072a1a8c06a803925160a84724867127ba063c00b92db227a13a477882e91d4d19c61508ed7069e0a6455b8671280641dc77846a380221a0475e439580223bbc323839501aa315c201cf49002e0abc2014395802239bc04080f31d7a5b1413281cf043a1edc3d78cb31fea3cec15a8f431c9202f48a383951dae18dc14583068c730b4c31591208c330ea4b1844b7854a5a7a1d7d3bd0aba0f141a78359075e2d8405e808d1c760a645ea44b5831e424a1fbc34f07ed0f8e1ac855d0e264eba1d7c3af27790e6e1a783e30f6106b630c96e88023020c25580110081026601480bb0a06539c40e4011802202646548cad164e2d8ca668e671d06438cb4d8e22813300442418099035a185ca558d3d10dd06b61cd82ef174a035425a80390a0e03cc04084830ba65334423885110963ce442987b910e622f42d7938b263a53b403082f30f3e04d409f81390e3e091411085ed113e20a40d6923302e64b0a25ac0d50352031413a90771cb506a66208dc121c635c204cc01116c6004431c8011073603cc177803f0102120ca6688471e76214c3cf927f1e864cfc110821f035202621cdc631079e0e2a174c2b52005042634b92c081333c6c9c485ec8023026408480d500223a04174928b1c450ba603f82e88023042406a809901020e6c079801125163962008c48300720e5c45e954705423d1c24b9643002208741158061226e1ebcb028f068737042404c80390102120c1cb95470d2e140c15780d518ae3d2400b820a85d30abc7a384970b8e00e4241839708be551a084c0990072015c28381091cce3a047af82650f621ebc3d9940d10923cec42988730d3a4f5c24b84b7096a22f474185530b8e58942f485610b5e0ba471141098132149c1cd8121021239621cdc0990212120c0408039072e551c34b8503073638e405e91470d15158e31282a91e650e6e241808100720e5caa38697070f))) (q (ReplayFast.packedGroup 6 0xd3c46382b3280619745ee45a5839e01342d285b323223c1a2d9c4ab0b662dc409545b3a3223c1c8c8802b23d21eec79d87c310060a340088507083a35446a68fb71cb600fc051927f056a066c952814b0b6616bc7e18e7d1d0516ce1598ee105020d3c10e801d0472096c80745a59efe3702279c74f1955073e0e784ad802238220e7c4ad09560104008850709e600bc6398e1d17da487c27f85e11ac2129426481cf002e1ebc42993d30bd218842d1d08b029113ce255804100222bc45f68d60895b013400884ad1c3e38746e88fed23221f2c6b087b3039d12b6008869f1c3e374430b8fed057e01fc01f87c91e76506c94b886f0b2633620d6c58917c22364471411f8a0e073c8a7931c809b013475e811f035a013425684f31c9114a62e3820489e7141c29384ab09e604ac04485b123d20a3420e87bb0f821ef433388670fee21c430f86a927f622ac5a686a91a22010c1739543210614a42c4859f1cde07a482b81bd05f20c0476b90a3054e2e62294c8450b46420a279cd111a1a0efa256cebd080f3dfc6d643a384b60c04a118076864343e4095404d835a047c026802f064233a471c83a31da10c8608f81ad009a00bc00884ab080e464401591e90f761ef479c8871095a04ac72c8d492b92010c6a4802f27f6490434b8e81115621fca6f8277214a0c82256d19117da3962203c11f035a01340178f7f1b7e31046b883a38c3e1aa490f84ff0bc202ac29283ae809b01341d1802b19ca141c2558e3917da010c09585b119d2572496c81812a721eec34b8f39248222ac733887f29be09dc27943a38a0e366c14d84c900720e8a026c5070956013420e8407095316c40954407a5b21f0c7fa8507083a12ac2d7814b1d4a2fb4015869f052a323c35891112292156c2b6836d06f24d2c12d830d0892414c3ba862d02910fde09583f38b621072026c69f09564b643de8871009a0f969fd812a809b141c20e83e5052a00441f985af0c6230f4620804d033606d44718d7e87e735c41f2c50709920f3a0d6c11f002206b470443bf8186476c13b911a835b00440d68df6875f118425283bf029106b60d683ae877f005c0ab43af805e004415b861f0d52487c27f85e1015615742ad84a5002e055c6e88c7322fe122a15bc0111c39013631590831146007402685292b5a0acc1f992c907f608520d6c4ab0082004457883f717da374208fc3af023e0f9475e91e90f7606b477786a91e7649fc4298d0d1a2200fc28384ab21be4854737812b07aa052c15b8599097244448a485e90a923ee430442b789563cec90a812b02961aa493f88531a1a344401f8507077e44448a4859f0a9212e47dc90fe835b47a43dd85070f863fd4146865f083a16bc34f8f3b24fe066c283803f01460aec15b8d0b1a1e149c86f81ad260639bc131814b061a39f42268ed687cb46442038ed125b21eec79d8507007e028c15a8853007e141c255921507c9101e01f8507095647a43dd8f3b10a6028c90a82b507cb04ac1efc5b902963a941f243bf807e141c79d80a3056a1ac401f850709563cec4298867242a0efc1ef812a880315242b084b90bd244fc30443d58b1a0f521f2c4ab0d6244448a485610a9212e42f4868d0c121dd45b690ca875f00446fb84ab0082047c0088e0923222c1c00891911c3a1a7c6398c6f007e141c255814b0c5a00ac8c885b9222245242a4856d0aba05241b683790eea4d2c82d825b201a524c87291a082df05bc1e08149075d0f7e2b08a6c877f12e41df85a4875f00ac2518fe709ce0ebc86543bf8bd216ca08fc11f1b360f7c08f83bf005e00fc2838c411b5a36fc8f484ff0bc2187c35487bb0ca63cec05182b50c5a1284252870d0ab6052400b87431d11047e01f807f0cbe141c24184c907be0f940b980852476455445f92110f761efc38e82451e76214c17987b301464c7402f842d05ee047c61243e587be13241df85270022027c073850709563dfc7688ebd19ae0a2420043df877e004470e86a907c90efe1df83df1b360efc1ef83f70c6200fc25582950d3e101cb30812a880f149c008809f01ce101a211d2c9081705242c044078d622b141598407082646221efc173007e141c26483df010a48443dd87bd10a621c49a74401810e57bc7ee87bd0ce604aa1dfc5270022027c07383bf0956100402096a5025510061fb8d9b0a0e149c008809f01ce1a7c96c87c31fea0a5420e85af0f763cec93f819b042e11241868263007e028c15b82bb00fe120c179865f187e06b6429803f090616542cc81af17fe06b425c43f7802235821dfc4ab09920efc0e68041053657ba1dfc4ab0256132428383df05360efc96c43df80222bc46fb43cf852a102a1dfcfdd0f7a19ca1d7c0fb02d509363338e58841303ec0b840118412004426284ab01060104264833d1b5908a60a582288413004404184ab00821324126839b192e05cc63a91911d021004104439ba52636fa126c0830956010488c80830956010425a84ab01060104791802d0736033c7c18289277a1c441ac85010a0e2fb40a596c722360ebcade8031049a011412d8277069e3ad47218cf919ee425434f91a122624a941df8b3e875f033c7c1828918ea171cb63911b0062096c303823f15b21fec34f8f3b1cce437c71c439b80223c8c9de871106b2154c2e38083095601042648da51b36) (q (ReplayFast.packedGroup 6 0x21c8d687bb04b6214ca508814820b00e42648104838f324417780550cee39642f08b4b051246b40b7c25b2bc504a60ae804d0a4e07740e681290a2205bc2f084ff094a005c90f86c1018a0bbc02a8c411b82470c29282dd0916055c66e416f809a0774293804d039a144406280111b7e370496c87c30f76200c79c80c518820b7417780550a4a224c35a83350c5a3ddc0a4816f2bc6171c2f181811b7e0a6c0e682ef248235fc9b38da506b206643b58b6b069e2d9c10f823f038e2da20b7c31f0c0642ca094c15d025246446b84129809a05740ee8d7105de01540158c911cb20a6c96c87c31fd609d4af185c72ace396cae486cb0c2217043dd8f39039a004416992411c464d9c1b18e4303322dacae3816f043a0ef409481c883bb12ac095918f03b90b6e23d918483bb431c17780550a0e120c0ee941284bf0d7487141dd819201f46df81a925b21a6430b87bb0f7a208c69e88711afe4fbc0da85950d962a7a0aec04d0a0e149c12f81cd02ba0b6c26480391c92144477894f30bd24f4c42a885910ae1ef43dc8873010a017c0ee852e85b70cac16d815d05de2e946428d6b1c960d3613a86c105460b4c8d59699065e007400b84331cf10b6e0ae86c1039a149c255865f0a220b6c6b5415d8a0e0d342648eef053605721a6ce49065703146d6425f809a12ac095834d04be0a5c14486c1065602d60648f2d2a2e0b4400e8333016a02c4237951d036a4772195c6c10af238fa12fc4ab02560d6c28384c9010e1eec42993d30bd21b0419584ab02560d6c2648039235a096c360859104bd0d6e8638dac869b4b9c8638dad0072132428380870f761ef44298871235a4f4c298825b0bd23bbc34b867704be0cae7bb85251c91097e72580c9176508ce2e3821d0479073e9168086834f1b7c9d5411f869e061c08b411b807e01f42838483010e558cad491ad0f765814133825f1e76214c1798f4324fe4cfc216811b0e3a0b1a08cc6b505de2e9413a802b2c222e9a026c119039e01340d38119095604ac87c8d9a809b013408c811f034e0cac14b8eb5194e08ca195c233098a141c34b8d9b0647021c17fc7bf1096125c2e387bb10a6213c45393d2846742bca918233281a366a0d3c11f0232013417f83230d2e13141958289052e3ad431293750ece171c32c91d102e64c8c0d3432b898a141c7ee935b010e16bc2a987bb0f7e15dc429884b0ac2125c25985c721fd0c8e255812b030242c217fc11f0232013426282ff0d2e15e464a8eb50aa60a5c9ad42ffa15e548c14482970b8e0ba69ba8eb4823f013426287a50232124429384ab069a57f4174812b023e3674195919b22b24e4c93f88730b3222f2174c527092213143d288830699047e26287a50a4e12442d2834c8233013408c840706461a5c2af82ff09560104008811f1ac21314174411f872613142d984970b8e12542a985b90c3e383c01780110a0e0f246398dd11ac21ebc455811f10a60d6c22d45b3802221443dc83c88727004470f42ff898a383c00885271ac60bfc6c383928abf101c02684ab023201042af85a5898a052c2dc8c9522ba15fa2afc4c51c1e00bc0088e1f0b4a21c4424855e8b4b004445e85af02963a941df8dd08abf326424a4323809a0464008954710e61ecc1e4804d095604641918040880f004402681190a0e552443987b30792013408c84ab00821a74191c507098a326498d42ff8242374a08cc04d0a0e13141468fdd095612a4026828d2bfa0c8c17f8507098a0f3c8f487bf0f66046414695630d2e4d6c2a987bb10a63dfc0178dc11ae2187c4558525188213142838ddb06b717a42fc84b32592535a191c04d098a0a348f487bd10e212ac19184c526b6141c65b8fdc8647525c09542ff8a0e0134262835a8233149c0908682809b046402681cf802237da026c119009a3b4c08c82ff039e0c8c76884ff0bc2129400b921f0ab615746728d9b19d2132401c91c3080e1a5c8e5828920e646b2203c4c90022141c45f95632af2061c14493d51d690c8e33b84c91b350bfe0e7811905fe12ac09591912a163b4217fc1cf023246447688bed00fa141c241829b25b2185c34c87bb104638e479d927f0b2a2e120e7c1191d7905661d4815882830604a9c4119880e073c2d2832323d21ef44388cd90f763cec7f6869d1efe12ac17f85af0a4e4fec9818e491dde052c06186bd229215fc5908a790a9215b41cc855f02321bdc0a042ff8d3a47a43de887119b21eec79d8fed0f8622c403e8483268e392430b85070a4e4c0c37385931cde42ec0da82b505fd101e0e78323080d1696191804d1de1100635e85b902964524200857e87cb1d743ca4323839e01342d291e90f7a21c434e87bb1e763fb42558323232216cc72c8bed07c916ce146850723d21f0c7f595670b8e3f9c2e885cb2b0e120c3dd807d268e1a74458861700561ef44388cd91e763fb440184ab0ab60f948c085af051a3edc0a5857f191e324464687330ada16141b68379026252f49a5821d069e493a191c3231efe47a43de887119b216bc34e8dbf0bc247a43e18ff5051a1af4309825b2cfe19fc1864323851a141c34e91e90f7a21c43dd8f3b1fda1f0c4588feb1efe004424184ab2ace561c6b883e50c2e46042e885cb0b8e01f49a387330b0630ec30b86310b9234f42c285e91afe52f4442860f0646) (ReplayFast.packedGroup 6 0x1c340a4874329810cd60088edd030e026415182d32356008401f851300223b743578297160248443dd819b10a60cd427184e7295205ac2f484b908f6158419981fd22210cd615182d30d5e187cb1783348647131c1914393866202621c5c52526ae438a0a1c14323c50cc635782d305461a14b4c8f27205e2bfcb148eed2a550bde0d2972081331aa430f801101323b2c17b8ee919ae46440558db90e9e0cc47298289002209941538edd030e0d3c04587c30f76200c41b8f3b04720fb48278f4286631aa430f801105ee3ba4055874f232236e466b828901323b2c13282e7054e3b740c3834f01161f0c40188370472447c1f642f780223b2c04c838b0022026476582f71ca6187c14691e923ca1eec15a8f3b0726071c76e81870022026476582f71ca6187c14691e5056a020c8f487bb1e760e4c0e38853007e144c24886a906610ec613182f50fbe0fa41f7882f0e6a0ec21c9c03f0022437c73d42f78132004476582f70717467c6dc42f78132004469a8d3105ee39ec06e80850f763ce41df92411d510d2e2aa855711090bde29280111a623b2c04c80830d52187c0828ea903020b9c0e3868f06963b740cc85df0c060d3c1ac8b3d16ca0bdc5ad4387a146537a198c40101d23b740cc834f15260bdc198434b8a4a4d5c32881bd037e081204cc01101323b2c70b834b07123ba21a5c011069636e4354861f1ebe131c3d887af10923cec42991c707763d0c998933f09da0aa42e385d90bbe0ad42b085e9093232cc82c868d0aa600842a88f968697004401483871cf603cc1a5817302fa4f0476e43878052004469a8d31007e1aa430f910f03823aa476e920b034a11440c1828b069e1f243e6922110661fdc2d783ef03c61d3c09a8b0f20b615fc2c085d90eea0902172c18b2641058e30f82a7076e0b9204cc6a900223b2c70b8e5325263ba404c8db9098e0e1a04cc163233202621b1cfb90775058e05d816286bf140c8f780d506b70624201433f831e47ba19ac2810cae0874928433181d20664540940315090cae9468496864302ec7c142d98a065a7a15bc29d052a3ad2135c1d30bfd099e34f829526f1091e0c28ee084570af43b8867c839f18940e3c2a727d906a611c867510d21fea0adcd65018a3752082c1b5265104062dc92c280bf16e499e404d8c92396a020c0f302fa0452008c1050352004403f80390992141c241969b092e010479d885305e60cfc7a1927f27a64c7445e81b1035e1c74123859f10e221cc27087b30cda0184784826706c90106264969b092e4f5c03f803909061ebc43794ef00c222f411594212c8500460d48105009a12ac0808041038e12b4177815b0d2e00e426482ef174a004428381cf0a5e0cfc63987af08f6592c829805f00c21cf409a825b229244bcaf141cf80fe00e426481cd05de141c241886f10e63cec42982f3067e1ecc7a1927f27a64eb4030847b0b7209ac60341c7838e463c25641c7838e004434c8e1c82b701fc01c84c90906056c45d871d10de0bcc1c741c780fe1324283848302b622ec4378f3b10a63d0c93f931d0cda16642cf92ba8353041425581010082013400881a9038e073c05a84c916c60ada0d4c4ab0202010402681a90642004419582d8839f0bbc5d28c73039d0b6636082d88657197c00880c90d8211ec2dc964b20a60b6c2bc917b26b255a40dd801b042e02dc8eb8196864300448c78dca835304040088e1d009a12ac080804103521b2c0e3801105b311ec1778ba50b7255540e7d0e31c3d071e0088dd083530414026869902b650342f4825b0d96184205ac6c1054602d20aec2d3232504160268011020212ac02090c71ac104060808ff1020a13146be4101820a12ac09581a902022c440268105098a03fc0438289038e021c14491ff02b90406262803900fa120c3dd87bf0f66212c7ae84950202125a0d4c04d020a131407f91ff199e06a4042817301ba06d46df95030d1106a608284c5009a03fc064809f23fe333c177834700fa120c3dd87bf0f7a212c4388495092e551c2ab85550b9a1a5c6df81a9187630fc30e85792c961eb46d28763118a0d3c1ac8b0b15b5071e36080b482370ab49994105809a0bbc0e38105039e132408d829b052e463c14484ab159a04ac76f82d906373cdc74042d988de4d9c0c583b7083610547d886cb06bd073e0e3804d020a12ac0e7829b05b204ac909829705360bbc02a8129232200ac6a48edf1d024a9422a831a85b3431c09441cf820a073c08281c7009a12ac095918f218e36fc04387bb1e7649fc24182d91b8218b435a90c71882021c3dd8f3b05de015401f84ab21be35fc9b383d50292592c2dc857711821b7c1c542d9810e1ef4438807d09b221b42ca93ee838f041402682ef038e132408d8297053612ac566812b1dde0b6476b41c7809a071c08242d98d8215e20eec5612989071e0088dad218e071c5798084838f12ac863922d025505760648edf08de0b449c3833304b61a5ca064129a31e36fa082c04d02ba04a40e3918f05de015425581050a4a0cc46a490e30641041617780550a4e077434b81050b1e3524064847b2c960b6c829956903761cf400982d9016e138c89841058d2e04120eec4c90a0e149cab1940d05360a5c12d858f1dbe032470941c78072132417780550a0e32440e38e5b0d6a041472c8b4b0512)))) (q (q (ReplayFast.packedGroup 6 0x4ce028813286c71c841b1438d98ae0e322bcc6bd0af1090639282408b9b132c675456395d6158a2e4c6b927910f2631783c883eb07d48844313862651fa2d9c5d91831169628485c88b3f01fc56e4597abaa33ca2c8c2f5244d163e14890188ad71b8cb35456386ba56c22afc07f10d9155673a8fcb1c99154677a971f1dc9153e14891d28a9704ac75044dd8e421d1c37a854d0a9615f2264c54f0261130e3bd8148826304c42b644b380923e62256c04909330f9422a44958a7a1152245c5b11d190fd60c883f52981115690e927d070504ce2b58132880f415476e40ab8bfa02aa1e3cb7316de0f1c5b242eb837e0baa1f2c7252ab90f461f2918b0f290e2622284410d210d8e3868f9c869b468c0b542e18b62363a055d537243a439a04cc0ab01320d32055c0ab1a2602ac5c3836308a904163b486f4813302ac68982e1020a02646d9840705c202ac04c861f07a23b14726848b07123b92245c2650a0645e21e8c09905c2101c0558503055e45c42e38e4d07a23b942658fdf092e04ac06a8f4688ab140c8d985210c3e17dc22a9263003a3c9c90c43638a0646cc2c5858d0a42187c354935706c50b8635482e10156140c8d98455003a158a22dca85152208d454044558a4217dc93184c30e8e3cfa170c6a905c1101e8d880aa85c302ac28191b30b1a148430f93570c6200bc2c58fb9077602ae04c80ab05c23bd21cec18723190b86055810505c2319c35485210c3e17dc9ab92ad1bea20e400e9135073a159c76e860907923ee21cec6a90a42187c2fb8fb324c64d5c8788839243a44d42b393770c123ee468b839d0e8e1cf43a490d30c9e3112170cc2705c202ac08292ad01ce101c1468eca880f1aa4290861f0bee3ecc9ab809915de0a9c2fb8ac30cbe20e490e8c9d154611541ce8897156e4c9456342e181563b742fb90f1056a041404c8631184e4ab40738b110f763cec20382e104ca36e2170cb110f863fd414b82b50cbe0b8418383030d4222dc44d8455155e2b0c13c839d04f62b5c1e38ae288ab17c42f5821f0b7a3cba203cd99236a38da1f6d09701150f0e02792ff234a03b21c5c2b522f9084e027901481570414055838b042631042908631005e187c87886a90bee0ad47d985090bfa09c425f9351070635c401880a326ee1f2413987bd23d2366a109c38b015618c4017821307da101c8789553056a3af41e18534880f148430f86af26ae53221f6d0f1056a0fb2109c0ab0426309c22a4213871602ac2658407042638e41d791ae88ab554c7244407a5ae29aa1f6c53519e2473a1d7c03110710e2e05581051ac2084c6e8803321e21aa4aa982b51c124e0c26587c90f9621243d9849723e64d52109cc270155058e00b84a282af20e40288f0d26ed02ae082809902ae11546d981631d8a09948f4828d0f861efc401884b01563b942658495042639fc8d640ab88aa02640ab81051b66058c76290750a4a47a43de88710f7e1f5c3e18803051a099405585b102561aac90f85790aa60e4c76c40ab8a1213fc318802f0c3e14cc34b80ab0bc20ebc90f416382c6132c3578631005e187c28483ed07163f721f6c29707da3b621c5c5b1071604aa0abc631005e041404c861f080e38448f487bb0f7e3cec79c87b31b663934692850d257243b4265819b0d523b940558157112239d2203c1050132384420380991d8a02645358db2885b096c02e440781323b1404c8163a31e3b92082d309069a058c63d93090209057667680b2820b05740958455020a026420391e90f763ce49208e74880f101c0b141c7a3223ae2082d309020a058c04c861f080e11548f487c10fee0b9c26b81c703363b642d88414880f02641f5c0c51d8904160b18105261204aa0b1d30902c60d3604c8ef482c7026472681630a0605741548fa5005247c40b992650132344c095874f1d8a0aa40d285b11db20a2c22890570fea1fcc4198f3b07d6101c9b44163813239340ae80990c6200bc3548455069a03a4216861f054e04ac318802f0132116c146933709c64d5c0b181c3034a2a5222dccdb02c64e84731442d825618c4017834d07d2021c3e087f71d8a3b640c2842c88ab0264708442d834a16c482b441588a255fa0aed19926120572203c2b50c31057604c919102ba1aa42bc8e111dca0fa476c80870f7e1f5c3e188030d5232542a98fc70b8e100e309825b07270d3c0c3839282bb036c0ae43e9852e0fa2200c34f1db10fa61468eb484af0d3c5888b6b04ae1efa1e4c2a709b90e4eb678114871b140c15483350312026a19ac5030d150cc61e08fb881330cc404c82ef174a0cd42cb80111ca50cc619a8d13066a02641e8801106623ba4008838d098e4b1c754438d81320cd493280111b710cc619a809923de062419843358726026419a9367066a0fa404c82ad19ae00441c683c907db1abc16e82ad2a590e361c6809887d30fa40088ea9242639ea1f4c0990d5e15e419ac3350727004470b43358132463c0088335072602641778ba5071a0f2435782d3054646ac1ec801d0446420c85282732c390f267238b351add0e361778ba5069b1abc13a961106990cd60088393066a0e3404c43bfa4163aa21c6c09f1dba0bbc5d286af0cbe0b4c15183d9069a0394b058333074242d414b8ac5156e2b1c37f838d24b9055e2f084ff243e129400a801702ae) (q (ReplayFast.packedGroup 6 0x232c1ef416d836e0ed40b642c98ab60524239900d05910f7e291939f012215bc2b885c109ba0d020ffc5010d4d009e57e81fe804b5264271802b1aa6129a007c025004e0f7c007420d9e063e4472941f19e46178c01680bd041a3e241ac81f087bf36e437b83de883f00b446586aa87bf34c4781828f04ca1aac63b8e5286cb47143ce4067891a09e2007c025004e3c8c2e385db277a156c0078db91dea34d4698828f04ca143c01c86e11dba0d3c11f87fb1006214c3db836515d20172007d3bd0aa63c8c2e380671b71002634d8265001e0022033cef51d52099401c87e9027639ec02e90350f62019c76e427d9e7645ac7294027851e009c2558025092236e41ef8c6718d610c41328e1b0d3631dc6e78091273e17ec2fa85670ad209f407685b908d21b848c182b32cfe2e8a13ecb2115f22b1413e923d09990f7e6dc828f083e43a43df87d70f86200c7f58d3104ca0f5421885531e060e4c1ef9342883f36e4874828f01da1eec79d87c31fea34c47548265086252fc7818e530d36447212bc36d029a32f2004cf4b250600244524027804e009412b43df89e63b721eac5b9229204d40a293b70b8e184cb3f8f7886cb15842b684b906da0df42f482790c21095e1478e171dea34d46988db904ae099487480391ca61eec3df8c771f863cec3d98f031cf6017431683d5026a591a12bce171dea36e413290e900721efc3d9805d026a4524888855b0ada0db41be804b037209e48419728804f009401341f582764eda013ce171dea3aa46dc90e900721a82012c025004e4c2437e86af2b5e4ef479185db00561b447548d351ca63c0c0d28149051e145c34d82bf28a2112432e9182804f009401381c9a77a00acafa4027804e0092033c7d50ffa18d2013d3bd0aa63c8c2e38d311a6a3bd475480271ca600fc90587c90faa1fac3fe92410c6a567473d40278a0200ac89893bd0176010c82e934d04de49342ba8afd0cb900960128067004d04be0c3825680cf1a6c9848f02804f385c012869b0056009c0a5814f025e03a478180672c2201d49838d312b5a42f2033c147029e052c03383650aea15c469881f506f61c840e48a9883eb15c42ba81470056428cae481f509c63ecc1c485f309862a620fac5710aea00ac898877b0cba07d454c436580563f9c251860309c613a4802868f26ae4df2097c147029e052c34d802b2aee010c09796111e0648fc32883650a4a5724348867322610d9627184e90d1e0e242fc8386825f00ac0378f0306ba514a013c0250056009c0978077003a32542ad8131222104be147869b04b632542ad90e90f863fd41b2904d09c613a478193570c1232c42f981490eea224c097905286cb156c12d869b0c063c0c2ed90e90f863fd42dc911106ca3a945b6834086cb1dd4829868d025f11248504027804e03a4012869b1a6a3c0c698802b00e60114ade95ad2d61009e015804300ee55dc14780250d36009c2be855b1e06149469a812f0c1217ccb578148825f180c1b2402784de010c01584c9004e0f7c7f386090ab6170c2b685ff025e135a1efc21d04b649421d5d5e925b100961d5802507be052c147841f18ce0fee1fd9110883f00ac259825b2612052c87487c322223fd41fd830719160afc69f43fb8b72325401584b304de01243928569070e11a48c4865d22623e3c27184ac87bf0eac012814b192a44442ad814b00561c942b6836d06ea0de49a5825b1c2e3bd47298f8125b2143c01f8cd3056a1eec781885307bd0eae5f68025851e015c248802515f22b1459084d3247a09f2012ce171d5247a43df87d700ae12441d584d317d2303c159818116ee0e6401283fb082623146048c01182220ac1d643ab9c2e3aa48f487bb0f7e1f5c79c8863119e0eac76e82b30b1e52045f743ab90c6233c42d882b1c2e3aa41e2818124820e645f78b8107f60eaa1ccc72b24e62c2c1cc811687572e0460280250756107c605465d8eee1e6a13ec65d0e561c9c93986f9162e0e1456c827d1645132601084c88e0f305432e872b24e6304c1c28f9b17f11c162fb93770c12096c2e385cc8dc311cc37046ff856a43ca37ec501019e1a9a37dc1450ad2444237bc5fd26ee09e41b3843083e3148c0278ad511964bfc7bd809118360b7c7f781f10c065b2a373c4692312414c8c183112a991b8680691888c1b334c12d82bf052a2cc42e3860d0bd24c9c36bd06d11591b563228bd68da7022421846d1809215bc2ba84c10c0654f2357c02911a51aae2808523277a3c8c02784bf0bea4e7c12085710bc61376230856f0f261d1426e845c8d530a3c6d546a7a09a5994a4c44ad8a7a5af480585670bf617d4806879d08c611b42564431907244d42fb852100261c942b3860906cb5724b2690ca848b0a5434d8617057e14645988cd31ece3efc7f69277289a19e412293f5007610c41b246a599324a02191c51306451a8e2a983928d431efc3d994408d170d3c76d468581ba387a341c4cb2a311a062b085e9098119de56a8d2c8ce71d1c22e4671a98200842b5466d81d22c4a0bdc17b1ef519a62658fdc8c930a44324466784ca50f2324d089010d18be8f6811e8c432f14043461f8b02502482f44bb8ace12ea0b6c18b02d9186615f8ace8be3138ca8745ed95aa3ffa115c515045517ae2658fde8ad71bac2b54247848e3ac2264c0150991) (ReplayFast.packedGroup 6 0x3c1068ee882631604098857e841b09f40908db91ca600cc10683bf0f921f2c3fe88490f66394c019828f0ba6099411f928102160172106c00f04fa04846dc8d311a6a08349438ef50bee14842fe9351097611a482991890ef24b24b7a91488873515430844298c5610a4879427d801e09f4774433dad660cf213ec0fd04fa10e2246c17523bd09f60908e532d663aa49848f0304fa3f5cb4e4439824203f477a833d1ca600fc1df87cd0fee1f2442487eb1d524a042a984391dba40d4abd4439834a11440c1909f24410f6e3ce84390f250c8e01485b9029632542bf95bd0263152409840fd801e03f4191842507b60c8c07e80111c221a7c28482952d8236ca1edc32301fa003c1ed842580223b921edc32301fa170c2848295010e10743df85b110961a9409543239c2e0a541ed8121064603f404387bb0f7e3cec4258e531dea00fc35283be8647385c1ed812101fa0a546dc8e5306463bd21edc00f1dd103f61ed80fd0d3e003c2128121091a10146e88b07004612be9848e1e891b109409083db01fa142420e85b1091a38bc984860d1d61123614a80870f7e212c3524425801e38241ed80fd0d3e142400782951a1e342c8f4846b0f861eec9818ff511623cec2128e49048a109e9848ef0884b148c810967b0336238c73743db81fa1a7c284800f07b63c2c21284050d063582212c69f0a120a5404396c1158a1f0c26e82b31fd611cc26b43db801e382400780fd07b6039c34f8509052a10745629303056611cc8f487c31fd6135a1edce09009e148c34f8509052a10749818dad23d209947c087c3056a3facb7984d681fb03f40078ee92612365c70b427da4a63c0a0e4c4270b3d03f607e8e1721d21eec79d8db91ca609f428b90dd2c5a3c0a07ec00f02423ba2007c1c901fa003c0f8c0111df5072607e800f039207c40ff80cf0a0200b4986930920fe09220f8c0fd001e1bdc83f800f01fa34e40e493bd0dee07c4986841f01d62c4c2ba8a791b7e04ec75741f1a77a3c8c2ed81f120fe36fc2ad8d491cb23c1c37083d580660994343898a839303f470e800f01fa0f540e4930920fe4c34284846a87ab072407e8d3907f507260e4800f0d3a03f469c84311e0d0d4e048939f0bea159c37041c9801e03f40e4850908d63872164c291010d07560c886f08393003c07e8d390b5e16c470e8dbf1d5e10c4783869d03923b7cb2d829101161f0c3df88030fae099435183d483933c1c239879d20a61d7c9ac92d3210a039c30c8e5881fb0b2407e81d5001e4ef42a98501209a171c34f81c902564fec008887110de1f543fe83530c6a3b621a9c501096e0a9481a8fe902e61552164c1d50a0203f482685c703fe033cb5a802d001e1a7c98482270493526482684ab00ae124436882c8844f1a7c2d88eb1084a38ba07ec22703aa003c34f80fd02564fec008887110e61ff43d98db3051e0994791813b0b8e52ba07ec00f03aa089c008802d0a021a7c6d98d211a4a09948988f230dd61b6c37485c704ae1b841a98ed907b609e41be8249049612342b580fc884f3efc2d09276844f0754007869f0a12089c25780eb1f060a2479193bd0b8e1c4426183590da6109c9a28dab10de3ac472d8b411b81130e31981c3153e0bdc7178d7120c6388a257c22703aa003c25a8f230bc6171c34f86f706b2109c1478dab1dc216e425744278b8e1a7c2d784c3084e0a3c1328d7100463702269c2930045109e34f822907b6109c6d243db95620a4c5d1808d07b5130e2e3869f04b659fc11484c3084a3702261c4270526460c1a78449047e52b418644279dc20a3c63b42299c86396c1a7828f047e2014ab34227883e075600782290b8608a41138427001e1a7c0ea80e90986452a0eac4270452089c0078509273e15842798deb265e4d1443788672b32377443b8ff5160e148c56a80890d3e15a426981d5033606fc2d384df0a524f62269d39f0ad20ad456a830704b649c4b2c44c381d200ac27984c30cd908a6113800f0a120fdc11384270092134c074914b004b0094b32822889a7109c04885e90a46003c113829520da0a54044869f0a1221c49fd93450b5e4c242568eb1056626f42d242298ae208a48264227884e003c11384d30b87004470842c9981a4e5c383422989c612f2113c509083a134c0a58bed00220a5434f85af1d4a348468f8d231c9a47a43e187bb1fea22c479d82451dfa3254114862d0aba0b241b683530566089c76c44d38056449c1fd4427801e109c269801101da38446b080890a1213cc9a2887710de22c479d8deb297e10c46e8809125fe17a415a961f1c3d13ce2d88dea89a7003c21380ed0a120fdc34f84d309bb1424170846a89a71a7c044850921d21f0c20e8ff50b5e0994a2384311562112426e4427801e109c0088e1100221a7c14a90e90f8636cc6908feb1fea511c1ea84490ab64624829874f06c6561c3168efc884f003c37d85b90d3e109c26982b3051e2afc0738ad504e202446b08c6f0bf609942348ba309bb59fc8c144d38b7211ccaaa918909a61d7c2ed8c6f0dc20524a6144278b721a7c14a80870f863fac7fa84d7089211cc18482b3056a2afc21380e689af16e48c4881109a7184c304967f0bee460a188c79d06221e6a1fdc14b07f5130e2ba92fb09c65262007c00f1e010f6e5d68b4507b60f9c9a943b595aa))) (q (q (ReplayFast.packedGroup 6 0x2fb406140cf819e030c015826302f5033e1fd80c3005605ec06782638966052e30286072016138c82640cf82f6030c067814b0b86385a067c0cf1e46181c88d414b81860cf4336814b0056098a19ec0c3232219b48f48f011ca634cc69784291e05098e00886188187030c75e833d04c6030c6fb86730186004476293091da63f6c768467381863b2a313c291052a3b7a12ec493047d08561a78187021d030e19e825d02f601b410a86270022030c772462782f6085435e8120842b05ec10a8e091c92189c35e8ef11a16343c3468eee8c4f097410a801126123b9210ac25d02f608546e886730d7a189c70e467380224c24708421582f61af4336825d02f61a5c10a8e5b1fb6093210acb07010e1efc42587d70f763cec3e18ff5170a16bc0a58c950aa619cc7e3936927060c1c184819b0006112410a8173046a0452346c2950852021a339c2bf0d4a3c1a30cce4d0022186477e425d867a0972214c7c308521eea12ec25d04c71af40bd425d9dd205ec3368c950aa61a5c12e8e1901fa386a12ecc9302f619b464a85530d2e015c33984ab1b2e34dc69d8e551e0a47a414694e10f764d6c131825d1e7613447b3927710b600ec0d888208ce719b46498d971caa3bdc1918f048cdb1ac40bd465d85224224045465185362e1471c45078a0e1314a7594cc8c6b3f6c71e4627931a387a106d3090419187e0088e4c8c330afc34e91e91f021eec12d8f3b00ee00c47b3460d856a4da2226c44d04c60c0a23cc62b271e40c2239c0111df909260088e1482f702ac8c8824881872b54061817a8863061c76b441f9efa0c0a124c24901550c8e146812c849302642dc814b2292187c36d870d07b62a1a0fdd15b011502ae0078ed103f602ac191800f08f2004420f8ec483f7003c23c8e3903f63a3424580ab064609246cd80eb006604ec7c4817311d5092600780111d8a07ec24580ab064600b428084d70d3209221f0c3e103d10ed62c495748647003c75e800f03f63b2c746812106460d4e2d88e390c1a366a191c121001e02ac0fd83fb1d963a3424085b11c7201fc26b86992aea4fbcb30858910e2001473387fd206a3ad42e9801f1bd907ee055800f06a600b42808ecb174a07ec2618d9b1e464ef42ae83b51c7201fc9de855d0ab63c8c2e38ce908620c8c1ac8ed31d6a007c1a786992ace36ac4f688a11e764d1c2ca8aa486a70d4c0078ebd07f63b2c28481211fa2366c71c84730d3252ac341931b10e6171c2a9827c87f7130c7654353867a02aa191c5db0dc107ee06781ff064502ae0078df7015611e40fd800f06a60fea306c1a5257d0fee07683fb0985175e027883924690fee2848ba509160fec74685d7009e4bfc56a85231ef64e7c0488c1b033615842b4856725ba11b42fa900d0f2a1db42d59205110d175e2188d9b1c723b4c294c0330bad0fee30683fb0d32366c75e8e3908e71c1476943fb9fa62be21a9c0ab08f2003c261848b1d1a06048a98528821b3f6496c40ab801e37dc00783fb021a07ec23985b92aaa2e941a98d9b08e616e4aaa8ba501ce38e479b8e670316469c10b81b70156460a306c1211d790fee23c800f09850436007810d08f100968a58049004904360868ba507f6130a2d4c29b170904360088ba5021a3b122cfc033243511e60078eca83f7003c0fd8478877f1ef443883bf27f515ae39184c088f311e4765848b1bee142475a8ba500223af47628e8d030a54e434c84311da514a69f784d688f337dc7658ba5056e3ad40088ebd1d8a021c3e18feb0b7210c437d8ed3030e561c631874f0b8e46241ed86130c1211e479444dd8996430a0fdc121001e07ec765848b09ba37dc28482b70cd2366a26ec4c31bee0adc71c84d70d322e120fdc00f174a3b2c0fd84c30922043226bd3091da507ee0078ecb0242130c26b84dd1b8e07ec3828d5a89bb3f443d244d79bee142415b96c11b35130e0088ec4896f04ac0c28ed488533fd44588f3b0489109e56a8d04877f4c2476042fd8b6207ba13dcd69033e359a106c0111b9903f630b82fc801f003c07e8eef01fa34e4007824d1e02004477d820d1b7e31f43828f06841b004477d820d261a3abc0f793091e0d0836008810d1df507be0f78cd8821b052c2dc91110df6325475285672dea0f6c89f820481fb003c07e820d021a09ec74d869f27f621bc4338f3b10ee3fd40088ee52606142414783bf1b5a52fc1328e4927c2013c76b9035054a39bc4de89bb0b124d1caa18ef0877f3a6c0088ee500520efc4698e48877f4fec4378f3b00223b94b4e842684f700447728d110d3e142414783bf1b5a09942148e49017a148c02792ff1ef62b145588c1b05be09ec68b81b9054a59bc5728ed688530044772869f18ee00cc2148ef0877f0044b598ee484fb1ecc113c5b924dd0436090820d0d3e142408680112556089c6b88db31b1e2634b3083af1b81089e008869f051e4aac61e8c411ae236cc4c68dc10b721bec41c91350bfa17dc9bb84690062159c304825b0f3a468438582b50c4e43ca086c121041a03f419e869f0a120a3c2e9810d2612089c9a28dab10e221bc72d8eb11faa1ff44248f3b10ce59840d293d90c864a049b4800509be1c0c15d85a91bda2392086c5d3051e004434f8ea31c9a16c49fd9661034a21c443c80050ffa21243fc823d2502042c08681e4841b) (ReplayFast.packedGroup 6 0xd6e30f80111dfa0d6c9498efa86b7004488c812b177a04ec73a912d1db23c8c9de81830b8e154c26f414581420e5432381450a4e3924777803306b63a6c1fa813b260623ac0c18529a06a3b5a1fac35b1d36418c737435b81aa315c1ad4395828a392477883951d3614a477843958d3203541ca8e6f03120a8481a92db012a3b5c2718013069e0a6425f8a6f158a2af4302805b15450e5607980d5054233f4680817307524b6c5708094828b05141ca92931cb10e5688c839507ea04ec8968501005a128c2a992931dbe0d3c0c185a6872b0fd45de839487eb4a4c75741459e46171c280802d0946154c0a28e5b07ea38bc09d90631c4644b4721818309bf0a641a795670fba045a1fac1b307ea388c72180f321224cb20a2c501005a128c88c8145225a137c7588ee10c2b060c09d8553069e169e08b8b410fa5137e34c80332cc200b48968e930a021a64251855d06b20a641a782a10d55051688c81451d620d565de8e82828b1a6488c80332cc200b42808e5f01e6496c0b98cfc81eb0a646d540a1814200440a280f504e23b9207acba50142137c0a2827101ea097c09585b105ba04ec7f88fa10f7e066c3d98f2500620d5207ac01104be04ac07a8e74828b02840a28011255a3b920a2c4df01422e940a2801102ae39342cf812a89bf028430c8ba50637055c2e140a1974a028418d80111dca3bc4213852709be3a6c01a8eef07f702442fd85f507f64e7a26fc01121b63b9218dc0a10636137a29ace4b1d3e06940c0946e89bf392470484b38066486c74d441b88361e5218dc0a11c120c6c23bc6c109650c6e77883771ddd05b6365905281432e94050816d231e0c6a216c087027618ba18dc1f10a4e0c6c0088efd006a0ddc751431b9c22387c293851118e60c6c27186cb08f6564c82982db0e7a55a400991308637387c6eb85270a221b2c23d959320a60b6c9ac930a82db02845d2816d06350c7e36292b686372b54291804f273e0c6c21692470ad21c4c18f90cc86370c6c86d8eaf01ea3a0436580910bf64e7c16895e50bda06fc139847723060cbc2b9829f222510b613992468637463c70e416d974a05b418d850905364b643e187bb0f7a3fac4338871273e15a42b080910bf62b5416895e521b6066c75885b101ea4fec2d385ab1d061a5c26f876d0bda3e1c3ca827324050c6e18d816c863b1f0c45893a5264d0c6e34c86170a160a6c96c90090f861ef4048874f116221c42f493ef0cea16bc3b68b3682db149c70f803521b637aa050cba506362e94284842d0c36028472d86170d32075c0b68e2e83af1a640eb416d88e20a6c804874f2b050286216861b01421a6496c87bb1e7652fc8708eb102da3a0a050c42d0c360a6c23880330a12149c0438b850f7616bc79d853501420ad430a80e52bba1b2c18e8aed0c2e07660ec8eb08c2b021c3dd8f3b0a6a0ad423886cb2b26414c3a7917b20121854403461b9ba200cc70f86992cc237ac23786170d9605b4ac990531bba1d7c96981ab12f24a72216c6310e2e186c34c829b1cb6021c01987bb0f7e3cec3d994bf085a3ac230dc7170c36390c72d829d0c2e021c80487bd0e9e21c4ac993fb1c5d186e38b85270066186c07286cb05362e1456285af063a185cb308eb0863b1b2c80492b30e9e171c3ce831d2bc5186e01986310c363b84216829d2339186e23d86310c2e564c36590530e9e410c30d873d26b240240a4876b0512178c85947179ba2387c01986992cc237ac6ff86312b261d3c14c842d1e9a561a18dc31b0e2d15ae392856a8637440c70e8e5900660c6c38cd21b1d5d0c6e0b6831a8e2f463c76f8e1d1cb200cc58887bb0f7e3cec3d994bf085a3aba38ac5e1243e13fc84586090e4617d40a447138bc258a429e8b4a883745ec3b3841a8e1b0c6c72c470b85ee2a92384c6bd07a11c1e9de85e30c020f7a382d1331b551c0e29386fd8132098a37dc5270de31a5c05546e19cbe00d46c046d39ac600d46ac427b85ee09ea368c5e3219659c483283c12b8d1aae3658bda887f378c21f45f385b60b3c199416d8d9611bc2dc959305b655540b6401b816202dc00d91d687eb0354a47435580ba096c35a852505ba0f6405c80132b921a3c2f9801b1126578c0a49671298e0b741ec85250172006c00984a3094e572427385e30bb6405c0b8816b07ea180c1aa416d8ebe05b2216d5930d9611ec829873d1f1e1dac8a485e3026a10b4af1416d82da3da427386a6828b16e435c847b2aaa414c3bc87750d56176c1a0814525923c3443a46ab8d7211ec82987750ef216e4aaa95f90c1205142f996468d4f005489844238ef21dd421141578a4214f435a85f70c523ecc0ab46a59ca2026472746a39c620264719415d8a46013c2b4815c869b066c1a646a1867e4ee21adc35b23dd19ce290853d299119b60c4913c8c9b30a41e8461980224ab470244b388f6564c829935922f611f6151963088870ad431282a30d8211ec141917b20a50fee2b385690d823cb47c3837ba2f60f42136d51d0f2a110c136827308a90dde14d86170d3256fa192c2a70c4a0c9219ecaef054e18940e783b7050a0084111822505da54241bd836908825ae4a6084e70ed22de432d422da4a63f5c93b40718d7a2b7cb94864d06d60ddc23e879c804f010c116802700e1098e35880aa82f70f04a6040cf819e)) (q (ReplayFast.packedGroup 6 0x5120bccd8f1b8200446d98c410a4e00d46df86cb2bca0b4415181bf037a497ca974145814a07a415a844906650206089809b025202840a2928b092212042938011041605e46bf8dbf0aa202042c482e1255a55d46e0417982f20652105c20b028906566c78d7f04e621bca4b414582f2149c0ca814501ca070c13d8a7e828b1244293821900220b6c0a282710aa1051604f8527028a363c6e085270cc61b8216dcd610f4a36fa10cc52701323cb40088d8f1afe370410c86631abd0866af2939f087a15a40e241799b4a363c0bc8d7e8417140c15086c50416005c0c98ff282030a64ae5409b8226369410c81010252044c05082db031236fc14c85d301aa124429382a1227a025404d8dc10026005c27184e91bd2559c14084c50aa2228415a84bf10d20dca16dcd7f1b7e1624284848125160a846b881ab02fa03cc8b186171b8218e4956803f1b6508660808129022602840bfcd610b5a36fa080c12906be04a40bf8ba50202149c04c82a308f61b142dc955506660b3416792c9063e434410c4101974a04a40bf82a30b72065c23d86c525820404aaa83331792085a0bfc527025205fc04c86c108f6564c16d905326b20ef423e417f822635fc0898d61022605fc09480c9010a1eec139cfcb1ae104a66cd811384e6044c0508527025204841a98e8c82530284089812904e6122c265850909e24e62139c11319ce338c05084cb0a4e09cc0908ed11c721bec489838e84e7044c0088ec50a1204a405084cb0902149c04c850304e638e403f803305d2399c0c483970a620aa4312833d23e21a5c32c8eb5002e1d8c1a78cb306b20ad46788bd485d3132c87080f303561f2467e95f1274509ce05e91470a46089e2448f7a8253044c6fb81130252149c24580a109963a3428483530bd6525c33481210b8e21c414487bd010a06141744129825215e40898df702263ad40508509030e132c04294f923a21efc3de85530b8e1ecc43885310d2e089a109c7b30aa6171c35e82268253044c050852701561a5c29381211da238e428685d30d05044e089928b025105760ae84bc825304a408980a1042600449568e4c84272e941398ba50426149c04c80111df63524a6442138a1a035401980110996174c7ba85cd26ba5464423884b0426096c09a86971e7621cc0b98189218243b49c193910aaa066c15a85af04320f6423a921d107109ce2658527013200cc1bb8273199a532409542738a1a132c2e98f7526ba211c4258f3b10e657b2109c50d0996212c42488732b661372094c113014204a472d82731cb2132c1098e2f079a17aa139c4cb16c6396a109c0d516c61a8472c41298142132c019811302520cc41098913099600cc1bb86c10a0601fc24091b904e6171c24b884710963cec43990ed27064e64332859510450ddeb318eae8663598c75841298252035435080d5006601fc26584811e0e0a841cb93e70d2e11ec2f9412981aa04a2139c03300fe132c24083970a61084e286850b1cb504a62658b631eea396c1508f468227028408981290022132c293809901fe21ec77d82130a120f82094c113255a170a089c129022602845d28377073602d4198801104e63bf2198c0b5066204ac285801109963f7c2d885c71fba594414b8ed887eb378ca9c4331816a09ce3608523002241d4af28f2d0546497c21e8455273e0db413986130ace0cc40e2439b9e0e142c1cd83e19d5e4c34a1693988737004486d8efa86ef04a408980a1174a0dda18fc36b06da16e418f43779c3a1b041bb8deb00223844291804f18e6132c04885fb0bea4e7c7ef85690ace171caf18f870e1257e4775877725a50dde00890db1c2104a605084cb01fe044c05084cb1ba2387401984772cc637aa089c0a110f6244c70f40a18142366c08980a11d79044e094811301420044762852725263c8c0b0c0910c0202aa094c11301420044762827101423b4c08981291da213fc0088ec519d22e942f0921f012217d42d141298a16044c0508df700223b1429185270d32185c96c87c30f7a0c7404888b110e20ad42f493ef0786421433a8e670336164c81241138252028408980111d8a1484674802d0a022e9489a862922624ef4869856f08c21d1c82d4113814204a408992931da1044e05081291da61a6471c80331e464ef42e385532cc23a3425a8eb5003e1f14ab388a5069e1f5c3ff823d047e002c02d81128253028438180a11bee38e429380e702523b4c71c80111d8a33a45d281611da2178490f8625293e56e419e80171d6a2c443dd8f3b236a0ad4915828682c338e428680110c621bec30b865125b20a6c3e187bb23b222c479d85cb21da46d42cd8595058219d45ff85ef02c2245a094cdf71e6e399a050c129014236b2094c0a10252055a1adc0111b69055e0088db2825302845d281570251067630b869927de36ac43888791faa1fe41f0863a82af055c9459119073637041708f230b8e363c6b8850b1882149c1ad93ef1b56369443782890c663cec6bf860b033a58321adc2990e0904a65d280a10251081e2d885a8828b355c3698d648253055c0948d611b821a6428581451b1e06041709538828b0ddc6e040a1814205141ad842507ea2e940088d25005a14041509699175e04ac5de82071ce90fd6008928b1c990d6e956814581424a2c050814506b610921cac0111c89) (ReplayFast.packedGroup 6 0x22470e8f070122020405081950bf6148c56a83c5005e0bbc293826523d20a3460f87c3056a0af47fa880325fe42141e1800f288e03b40dd81b91fde07e498081f30c0a07341c283a708ae0d2441f823f1192547c5648b4682f3020477740898112527c2f0921f0026005cadc856b07920522044c0811c120204050869501020222094c2ef0c6d026e293809b022702641388e588137026c72c80810142148c02780911c3a065428482ef0a4e189c04387bd10e214cc0078605261a596c31382ef056609947c0838b1675026e017809b01cb1af438a409b81023824040809b017f10c4042409b81021ef443880899de202040508cd91c9202042d785270122067498140818102044c0bc809b017e37046c780111b66022434f83af2cc1022608980bf002236cc62081791b820224a648128817f044c0bc80bf0a4e05fc17782631b81026e08981ee810302fc089852701020bbc090817904c635d2040c113025202045d280e50426026c15583d684270394094811302f215ea072c11301ca055a089c113042602fc0ca821a8427044c05f852705de04840bc82631cb5082e29381cb85de098a0cac2ef0a4e1a5c0074179839605e44c68194839705e417780bf0a4e04841094195817e06546df4179810205e481a820b039605fc0ca8481042601fc6bf82e10769084e0ca8d708417072c0408179032a02fc10590351b01082e05f81951ae6310c623817f0e6e36420e5c27d02f1065605f81132556149c1778c7d092209320bcc19502f202fc293820b05de1a7409081cb1aae35640d28c3124ed072e05f85270396082e0088195017e03946da8fdb1abd065605f8195022505e605f8179032a358405f81790a4e072e177819502421a742858d71057e072c0f7c0bf1b7d072e87487c30f763fd44588f3b039630ec12241958a4e0bbc09084cb18fa4e5443887bd1ba243a472c40bf832a00446d980bf0a4e026413d40bf832a02fc34e826d03de15e46c793fb10e21faca1541ef832a02fc34e82ef0a4e36941058d8f05c24fec0f788771ae23fd410982b52895082e0ca8da5017e0bbc13685270132082c6b882bf180635fc0c486bd0c4a0aa48f88017050a47f465983bd087109ce1548272817f09b40ca8527013204a4040817f055602fc1628c3b187e35c439b86c1055a35fa162c1951b1d0ab60c684710ece106a0aed0351afd02fe291804f017e4f8c0c6815c84fb4a2c094426d8a4e02640ca8dc1032a3584072826d032a0b8434e850b08d506760ce939e84db149c04c826d04f706546e042738c4a0074029828523f6526a136c579032a35840ca8da50a4e0394177826d01ce1a7428581950d1254e42d782911ae20afca0386bd0c92096c567861108920c42136c19501ca1a7428586892a7202449cf85af0c6200bc2938099033b15a456a85fb0d7a1b9a0cac19d02260654008852701323bf4265939510e61ecca17812a832b06540ce80110a4e089e04c8efc8433140c34942178c4a576a108ccf503c506760ce811304220a2410b8227043209b4281832484db132c29380991baa3d642ac8496842f067408984cb0c6200bc2938099044e09b470f8099228e3ac409d826500c61ec48df821684db044c34e850b0d06171c21582278422044c293809904320a2c770421982260864285869d09d61a0a10cc52702260bbc0ca80ed09961a7426a42118422067408984cb0a4e026410c8e5b1c3e3d6424b85c708be086e1328304843308440ce81130a161a7463e86830b8e10d46e84211833a044c29380990422086470f82b109964dd42e38316843308440898527013208647708eb10436142422884cb0a6221dc7fa82650619086e10c82110a4e026434b819d1c3e3ac420c85ea843308440ce85270132082c70f42178c4a0a9c2918ad50a06123c32d95b9273e1d042a681048427148c97f908501da0aa424781672c6108462658113272a21dc7fa850b0d3a1a0c2e38527032a10d417780ed1f824bfa0cac4cb032a044a105c523017a089a0cec113033a0a34265842f23a5072e38d871d0cf9067608984cb0a4e02640ce81cb048e02148e894f90f7e1ef42e385530f6621c4b1b85af0d7a49ba0e5c4cb1d6d067608984cb0a4e02640ce85091dc20a442a7808726b65b042e387bf0aa61a5c13e419d89960656285869d272a1a0c98d821310e503960898d61174a044c094808102fe03942848d8f188236fc17094c91b821a640a040e59ac2149c0ca80e50d820ab42388767058a2d74b71826c832b149c04c8d8f1b82198c6848d7e82ff02040948113014205fc0bc818f227a40d406a818f067e0aac6df8db31b821a64283928b08de16bc10d8217265657720bfc08102522e940bc903527ba004c155818f25b6138c25e84bf07ca0354237928b0bf605fc90683330c0a0cb20bfc1cb259208420bcc129022602840bf85790101051693090ba813700446b64081813604a408980a1174a02040a280111b6619cc6c78da51b824a2c6b8818305c206940bc8dbf0ba606720bccda50a060abc0c180111b6631041a786c10776171c2ef85d923465a542b393c50aa6126c423884d1e761f64ae0920a828b020404d8129022602845d280111b6619cc6b08d8f2c0602143e087f70f763cec2938dc10a1605e40728d71028a3f6c6df41458d96363c15182e1034a))))) (q (q (q (ReplayFast.packedGroup 6 0x246e0411d8a120204050800f083a026e04d80e58012055a04dc0e5013600246b040eb90ee21bc45880e79e76072204dc1130012003c04080a10d3e0bbc2938f230b8e039c04d8dc109a6369204dc4b50135039e0048d7081cb00240738d60813703ac10740098a4e003c318808101420bbc131800f0102028434f80e50012026c318811d01ca002470f411d960e199c6e8409b81ca00240088e110012026c04885f50bf617a49cf8ad501ca142404080a1001e1a7c17786310a4e159c2b481290b5e13cc0558e1f18de2c1c23486050c2e099418a82b525fe42140f98fef0b020e9c2ae814906920d64832875f023a1e5c10e876d035104a600480910bd24e7c2b0852301ca142404080a1001e0bbc293934510ee21bc45888671c3e4c9c15a90850786066cacb8ddc80130204050800f05de18c4293826302520024007808101420a3c1328c771de100260048129010239220b0c34f1c7d04a60898f230b8e002404080a1001e1a7c0948161051e0994a1e84b5045105860048129005a14049f285091e460204050800f0d3e353472d8d5100660a3c13291a1056a12d477091691d06062436841299e46171c04080a1001e1a7c177852701d63e0c7c4828902e604a430b8f4b27b2000471741299d62396c09d85b1006623aa004c00901020044772939f0ad2159c04885fb04e2148c0278081014200440048427001e0bbc3188527025202f47bd8c1b015601b43028fef259211a48a4970b2d9504a604085091d364e7c2b080810142003c34f85b127f621dc4378ff510ce56647788e6f04a214a2004c0e702263c8c2e38081014200440078509025202f48168f8305123bf473a8589001104a600885270a9616c400880810142003c3548efc81cf3c8c007808101420bbc318852702c10396007808101420a5404387bd10e2020c07280110d3e149c07393fb0a95039e007808101421a7c04180e5052a021c3de88710022044c28493450b5e1f0c4588ff51fd60bbc77e86171e964d0c07394470e9e0ad422487970eda19d42f4952922f659fc3be86eb0e8a095cb1f8278822702040508195001d039e34f8c1e81cb003c04080a105de149c08980e701ca065487487bf0f661eec79d87c31fea0a5434f8509083a511c2848e5b21da04a40ec40e58a4e020405082ef0226039c04080a1001e0a548ec90e90f7a21c466c87c31fd64d0c30b88b11fea1a7c2d787010e9e142c32f8011183e511c15c80e482530994a2384490251016e02d8a688227044c291800f0102028487487c31fea1a7c177852704ca307ca2382b508424bfc1e180ed210a02442fd804f0a462b54138917d0376073422482950c620bbc29380ab00da18143428fef16762d1cb6582b3081e0f149768b48822702442f4800f0102028487487bd10e21f0c4588feb0d3e0bbc293850b0c2e044c9a18cd90cea0ad43a785af0eda4bfc842905101d9044e18e90e8813702040508011001e026c08981951dcd044e04d80810142003c1778527022603b40bc817f032b18c4105417f8a6a38320bcd2ff056a1a7c60f82e71c19044e04d80810142003c14782ef0a4e044c073869f04ca05e47068dcb0a1a00cc8d082b50d6243d20bcc2650d3e18c4177852721d21f0c3dd87bf1fea3cec3d99447089204a41318e4a8253143401990ed1eca2e12089c09b01020284007863105de149c08982631c19044e291809b01020284007828f0d3e0bbc2938c1f056a42141e1819b04e2376204dc0810142003c00882ef0a4e142c04d80ed02260fdc70241138a160a3c089826518ee372c1f98e2882270a3c34f92ff056a02442f493271166207ca2240e588921e5c3b6917b0cea4fcc44c8897105a23141d6872715cd026e040801101ca026c77240e5801e0204050828f04ca31dc724409b801e185c285808101420a3c34f8523009e3824874841d2012307c3e185af0e9e0ad445880912de617a48ba400f801e026c1ad80110136003c0408da92526026c00780811b52357c050828d09fe1784250855323d21f0c3df87d710061af419284031b45026e008800f1df6020404d800f2526109204dc527013200440078efd001e026c04080a10022384431285e10d3a149c04c8ef909fe09948f4828d183e11ac3e182b50b5e3fd418684a50892005c143917b0d7a1e6a04dc08100223b94007c00f1b7e00bc00780e5010236b2007c00f022600b428084a31e46176c094809b0102028401782ef032a05e429085f70c5620e489a8f4508fe14f49a88031048215c437b83610e96181c15a937d050a0a2415291c91cb20e9c9c18449289d05e604080a1032a0bbc29381791f063fa4075818f1cb20994343943d1e0d05e61448e591e0e0654333412995aa003c01781130a023c8c3838090822705e404dc00f0136020405092930a060c94293809904ca04a47248ef102263b5a094c527013204a204dc00f005e148c2478ad50a060aa49cf854d2d2902261458dfe801f02040508089013638740078195013e05fc783870d1e8a0edc57b901e82ff0654243400f9c3a189c04387bb1e7645ac1778527001e1ac4783409b805e039404d4113851650f204dc09b1c12149c04c82ef013e0cf477880bf80663d9c3e487bd01ba021204dce090a4e026477880331ece1f243de80be8113149c089809b005e022472c802f0136) (q (ReplayFast.packedGroup 6 0x3cec3fc9369003e042e147810a838f149c00480cf1d6214340dc80eb02fe4fba0dcc527001206760678e8c8217174c11e823b25020bd408581ea803f3ad42e9801f047a190c1f383dd03d105fe03f822d0b2a31a20bcc0f50df614342938009019e04ac2d88533002205e41318efc82f3004428680eb1d89041e28680010012041c98481790b6214cc778850d000203ac75e41798a4e00240adc0cf02af000474d41078a1a149c00480cf000204ac2d881a5013614cc00888791d721fe471040f581ea002406280a101a200a45d88107025204ac0ad8e4d001203442d8827502ad056e05080f5001203440148bb1020e056c004827501a2015c0bc415b801203147268009018a13140ad4179a0ee01320adc3391c85041e00480d100522ec40628001072903d600480a101a200a45d882ef068a09d407a8129025616c4008807b028e053c03a81350062011c475966102e61a5c1f884e309d20b5c77e40f5801203440148bb104ea1a64094812b2cc200c403a40a18012149c0bc8c930142033c37d801101ea37146e38dcd27f64c2443895851ba903d60bc80a1001203d425785270142098c08340f581ea0bf46fb40f58a4e0024067898d1bc10286004852702f2324c6e880f50012056c2578011014238520adc00902f205fc07a807f078a16c428484810002185c34c93ef2aea5984438887710e6161c2c280051faa2124458918118da1014940819d0c7503d60bf85b10012149c0bc8c9300ae06e46e485d301ea08340ad41b982fe00240bc8509037212bc2e141bba49a0d020dcc00900fe16c424086170d324fbcaba966110e221dc43985870b0a00147ea8849116246042e98101250218ec62a819d8aae06720d4c6750d0216aa0cec2750d961844a5e85e9104d06562fd82cd04b105fe0948dea82f3000470441578556141c34b9614829700042124129a18e0022089c6d90dca179ca99410d9582472455b41078002149c12480111be63814090898d1b99026e00080111da9003e00480010a4e030c06d80090002149c85680c2801b04349fd40018a4e003437e8000801b0004004930900220004006852701323bea006c00d0002570c111801d01360024054802b04ea1ad4b0894de801b00340049309000100360088009018a3934007800d02560044000829b0012015c2868ed91a46347c13a92d9030a1eec3e08f3b0fee06849bf85c70b620694905936903d203de002814a81cb16c45c240a1ac0e002204dc29f07665a62011c2750d6a536c03d9611008e0114af5400f801202a40009259063500360008119001100060078473001e5544000800d0022002404d802318f6384204dc5270012031406784a8804700240628ec50922008c235400d8022003c0048001018a1244011800d0012149c06280cf025616c404d400d801e002400080c52aa2010c7628efb1c220a542938009019e04ac2488023001a3b64228858f030a0acc32e8c63046a0ad42e38835209a0ea458a400d80120a5403e86170056124402b83c508d63fc40c088c30f861eec3df82672012171c7fa87d7099e1c047f38ffd10ba154c43581110eae00343999346813702ec28080430056413403a8073277a15d43038b1280471a7434c80e51d8d00060078473001e187c00780090002008c00880f70012149c067800f2aa24b643dd8f3b0141008e00780010022002429380cf24b23842000c001001e002409580111db2008c708809b01ef464477d409b830a004468f8d230012041c14e8c630852171cb0c8ec48047000400780092322004476c809b1d8a1a7477d82932266008a000c00f0c3e11cc0049191001e004468f8d231df6044c76280010d1a3842000c50100120a3c00080f72acd044e00780111df600240898e1102520022089c0d121b10396004869d038d0286b248c2d2219026e92c800881033cec9b482b523e20aa4b18817307823f2c733402587920ee42cb82232a12105a007c00923220204293800f0136020429380248103002404d8081081a00248c880a10136020400480c51cb20694986804904ea403c09a8fa081430024072809b0102464470e409b801201242939649019d020604d86310a4e0284012c025010203a2012c025001102860898eb10136396c0d285b11a9e00240728e1f1a961424024805725b20a6c3dd87c11e761fdc0d0920b26d209d4002900f026a02840f585c7029716447974129ac364802089c1130012012413a900f0142171c90041138d32185c00480e5013601246f58dd109e606949fd966110de001c79d902326d2377415a811304ea403a089c69927f621e43fc8009026a02840f285c702e636ac1448299282a37fa072c0d103fd02860249124813718c40048527018a003a040c0ab00124ef479180490296180480785712b75003e055800901224e7c02486050c0253d2004c081001236b4089812901ca0204050809b0012003c6b8811d987630fc34640e581ca142c09440e581ca055c04885e9273e159c2b48081014204a404d8ad502f2003c30b811d0b5e0a54004869f05de18c429380ab00da17ec2fa868908d240343cb876d0dae19d20abc0910bd2148c0278179001e04a430b811d0b5e0204050809b052a1a7c04581570f860ad47f588b12de618fc33a874f20c105e608e800905c1055e04080a1001e0a5418e808a8253) (ReplayFast.packedGroup 6 0x415c74181c11dc10396072801f0253149c00380a181323b4a040c01f01ca003c0e6809f0a4e001c04c80e927f621c409487eb1c06490419e8dde803f0394007850d003e0bf40e6848b0281007e00782fd001e007c24080e5039a143403f80070c6200bc004848b0a6621c443b886f11623cec43384c3009215ac6fb80290a06069405080a501020ad433782a923e258c427086bd064a5a54978859d0ace2e4a00fc0e5001e0bf400f4129800e00241e2834f08121af456c40e581ca001c00781cd025203dc36081068253003c0728009000e49940e6850d01ee13cc29988711092043e0048275009203d400382a30c4a1b042b58631005e149c04c86110c2603ac2fa85c7249a537c24d807b002e154c8d582852bae0c641bd40f7801209d400386c10a4e026412a40e58012001c932800f039a1434000804d0b622bcca9c40a1a9ca06a2026c0010012001c9328e08801f149c0038099001e03dc02680a11d610136026800f01ee1a5c072812b020f002413a86110bf6001caf185d90b8e01242b580830c6200bc29380990c4a0a8c07594df249a005c03d91ab050a0c648bd83d10f2a575c3b385531bc6458207bc00f009a03dc04180070d7a027c29380e9000e02640ea833d087d03de026800f0a1a002409580490ad6002413a812b000e1b0402486110bf6002413a80070d8218440418631005e149c04c8625054603ac92694df00f6005c8d58285063245ec18887950b5e1d9c1fa40f584460652075c467059e0cba072c00f02ad002e0c3800a809b149c0038099001e3ac4004800701364994026800f01431a74746404d801e013404d80070a4e026475880070a06027c74682bf064a3a34050828b1d2502860958007001200a48f882a90a0601242b58631005e149c04c86bd2d2a2f3c2b396bd2b7613b4a2a843b088208240c9409b801e37aa026c00f000e00249328dea801b003c0954007800e0024293800d1926396404d804d000e0024072930905fa3c1a04dc04d0a4e002417780cf000e3aba026c009001a149c64980071cb2026c0268ff10f821fdc3dd8f3b0302002407280a1078a001c28681a1261216c40d2920b1f424da40f4803d1e0e350c6a3813d05861792050c00d0012149c64980071cb2001c76f850d030a02143dd8f3b03421f043fb87c310060734003800900ae4c346a18d47052e0d3c0d2921b26d20284abf40e5800e07c2050c59126e5026e04d80071da1026e0038009013600a40688bb103e1026e0038e1c809b001c0268eae80170d3c08b810f0926002c5b5404d8012431c026409780524f72026c0070012149c0678e8e801b001c0008eee800f001c04b8b71000e0024293800d1926026c05093090c6a002498485090136015c026800703ae025a050c011001a00242938c930136393204bc009000e00342938c930136025c0958009009220e47ed8e32812f000400485270b5a030a006c097000e2dc400640978002149c004800d05de033c0958509000e026c04b80430a4612fc2f48cb51972004414a869f00ae47a41e787c3116220e42678e9f10b6185c90085a50cea17442e584850ede1eb204bc52700120bbc067800116e238a2006c007000200242938097014203142eb80cf001a3a1a050c097001201242b5800101360d140038e35025238a42d892d90f7a21c49f794c91c95025e04d80110002002404b8e448137001c04d850d083a16c400480a12612001c04d90e90f761f0c458850d05de149c06780e71d61028604d80070a4e002417780cf0d3e081c095409b8136001c00480a101d64c2407a829b0df6039207ac5270012033c7ed8e9081d7149c00480a1019e026c00380011d0e0efc96c40a18012026c00380a1261203ac14d85d301ea4b6428687bb1e7606843e087f71fb6352c2e9829b0012015c0c081a52d424da40f48d4f01ed03d60048275000e1e9400085af0a564ac436595e30e9e1e4c1ed973681d7002404d800701424c242d68fdb1d610286004809b000e00442868057014209d407592d90f761ef479d88710b6214bc26781a52416578c4328005007a171c4068fa11e5e04f413440eb80124c2413a800102523a7c16a920081430a6c003409b800e0044000852701363ae47ed82631d91026e003809b014211cc96c87c31006174c14d85ad025600449d096a11cea00149b38401047902862d6950b0255026e0048275002214340008cff1a064b643dd87c11e761fdc0508ee705a6443409581a50b62068490580a5000600f41658e6d26ce026c25b957f03ca10841c882c68143002434c8207284e04aa003c0f50df6149c00480cf0142001c07581070296324c9fd88711faa494c0bc93091cb505e605080f50df6001c075814b0012149c06781070022324c9fd88711faa494c1318e508297002408586af0295042e0008e48820f002409586af1c5d03ae00380f50a4e002400f8c931c71007e0008ebc800f03d437d80a1003e03ac2d881a52cc24fec002887110de21e43fe88491e761fe49b480070216028407a86fb003e03ac00382fd0a4e00041318ef0800f03ac9fd886f2cc2001c004810709ae130a083c6171a7a40d473340eb8a4e0024067812b261206e4758850d000203ac9f7817f1d35007e28680f50df6002408381792612071c2d881a52cc214cc002887110de21e47ea87fd1092))) (q (q (ReplayFast.packedGroup 6 0x17dc0f742ad9d7a0a5428b962d1e2d0aae36f913a854b4ec48c3427d9d06484c77e427b855e4b82134c4b108b907ee70f826903f63bf2136c3551b8105d60ba8e8284d33c1c14a8e1e84cf4dec0c9417ba61201320bcc0a502f205ec346814284b3366c069812a84ab4b54a2a42518d360afc28c845105260694a28424da6f63b7a124c3b714e109168d19682848740d40d4424181ae1afc1c6423d9b5236847f682058522081211acd0b1a1e1a3475e422b8c4a0aa4b958f708453185ca83420b85e2082a113c2970725086e145844c842f088c8f042138a06085a108c58b2789083635680988417090c1d842098b663d82103c2b7010d03e662d84f501f107566638ccb1d5e1a34746411d9b3604746df414b833a0684095868d020d004600f801103aa1a340a540e78a32039a08fc29716221f0c3df88030fae047c81d8645042908161ce87c883ff147404c41f988a20a2c18141f3827607c60198265236d07be28d84bf294e004c84c41eb8bc243aa0f4c7d50ffa1b520f2cf9123e2041a07ec69b01f90006000840683b30004adb41d7800232820eac001186507260008d3a838f000465241b9800234d20d4c0011db906860008d32833b0004697419580023ab20bfc0011a6d05ee0008cbe82f30004661415b800235020abc0011989052e0008dba82870004755414180023b3209ec00109a104de00084cc82670004767412b80023b2a094c00119bd043e0008ce08217000470b410780023c0207bc0011a6103d60008ee281cb000477440db80023a62061c0011b7902b60008f02814b000474540a180023aa204dc0011cf502260008e64809b000477a404980023472017c0011b71009e0008d8c803f00046cc4011800230da007c0011c0d00360008e56801300047294007a3fa2e6a000c00d0a4e001c04c8009001e010c000801f00223bf428485b1030254e49cf85610c62222c74186970a4619dc04885fb0ad2043c2b385f5005e009c056908705c609dc0a78205066e177c0bd8fb8804f000400f800d0a4e001c04c8181010a1f043fb800f00223bf49cf85610b6214244458e83004e42140e7819b1c423b82013c0070012003c062800d0a4e028200fc0090a4e003c06280cf001a001c04c8eb0801f00340078527000e026472d4001801a149c00380990012012400086af1c3d0006000801f0022002402480c5039a0034293800701323854014850301765a7cb2f94e7004e10243458edb08a22b42024c00d001e149c00380990c62375400880e50d490006006800f0a4e001c04c8631000200240268dd50d464994061401f801a149c003809900120124062801e809300340078527000e02640048dd524ca38f2006c089001a012434e92ae801b0224024869d0012149c00680c5019e142c0038631005e04ac1468523013647a423595630f7e16bc3eb86bd095a3a4c04181991cba002c1a7813516ca5b742c0409b801a149c00480c502b5012604d800d001201240448663018a399a04dc009001a026c00386bd273e15a404885fb008615ac318802f014a184c102827705c617b2052c0070c4a0024006809b273e15a42b380910bf617d429180430ad618c401785df1f72468c3ae83c108ba1d343278777050a005c1c3409b802200241f5800c80930024293800d018a0672006c0890a1600342d880490d3a11aa024c089001a036c052800f1c71003600780090a4e00340678e2e801b00240068049001e001c13a82a301ea026c71740db801e042a052c0070d82029204dc00904ea001c36080490ad618c401780db08ca050a044c0890136039600480490ad6149c0039265019e1af4072409b8012001c0448c7b0022003c7264089800e18c401785c30012142c08382ef0d3a012407b80910bea149c06784f30bd215ac9cf85690a664ffc3b685670e12112404d887711621c6c2b0886f10ce566411588790ff23fd443888331bba02240e7846d210d022663680891bc637fc184830d04220d3c15c81370761043e00480070c6200bc60d9428820f002407b80c51bed03de0078dd081031c441ef404d8a4e002406280cf000e026463d8dee803f31ec6fd400f803e013400780f723d21eec3e08f3b0fee16c40d2936905f24a22026c081009a04a207bc527000e007c34b80990102003c00881cd001203dc024856b01ca387a07bc527044e001a040c09f009a003c0e6852701ee007c34e848b00221434003809900023af46738ce309024e840408e67067a3ad207bc01f0d3a013434b800f039a130c6748df701cb001c281800900520124318802f055247c41dd83252d2a177c2ec856723d6130430194df03260ef407d963108825302052c0e501ed013600780a5003e013407b869701cb073408340a5809a003c0008009000e007c34b82752c2200440e68631005e3b940d28049054603d40758b4d29be021400b87bb23563cec306404d809a001c004827515be176400f86970c2258442868631005e149c04c8625054603ac07b80490bf6043ca6f924d108e005400b807b1e7646ac14282b5063245ec05287090f2a066c099876722260e0a040c1a500fe061458892110f761f0401d803d1e76219c3fb80a52afe0b0c332866b089e159200fc00f255e003c00f85b10a1a0394040853310de21e43fc8009005216c42938007013206948f881731f96) (ReplayFast.packedGroup 6 0x327c1a78b111b6e1f0c3dd87bf054a200c41b8f3b0fae3d0c93f82bb035e082c051c227057a08fa01ec0231b4d00ee06180e10076368c75a8fed0f920a343de8689011500ee28c801f002204b427d81cd030e366c14882bf01161f0c3dd8ff51e763fb493b80a3185e30ac01e803b023e086c0d887e081c304b400882cd003f030c008812d003e003c6d892551b2a327c11e40c3825a495407082b5003e030c0078011013e0cf406e8c171af10386008801f0186003c6d8812d039e038406e8d7907963652070c0e10d8e046a061c011025a07ac008812d00460bf4061809f0049030e391836f06fe09e4962402595de0a9c312855b018600940a485dd23ce089412a4025854e18942ae8761079200941118cc906ad030e153862509fe526c2cb816280230474061865f0022431c01740c3823a008c00890c70185047699d925502390c1615f91de85fb1b1c2dd401f803e0be492a802e803f0be400f8d9a825b0be4017401f85f2047417c802f0b6e0be400f852d051a04b46d942f9a18e0ab200fc2f905fa431c99d801e85fb0be4248800f018649546cf42f98922003c17782f92676370217cc0cf01850bc612d8364823b008c08e8dc08023033c00880c284070ca40ca40638a061894154828b04ca018c3d887b70ffa3fd41018303043a3302171c12b0142042c08390e90f7e1f5c05686170d36060414a88c30b8e0484072802b0136485c2a984a685c30a449ed42c585620b62101c2650476459418641198aa6089a068c3030cca0c32011c00f004603442db82c481a30264068810680bf017c06740d182320a6c08c8fc301a2026a08cc6fd001e008c08c80d1034f042c04d802f005a4f7410140d181a21bf20bdc2ef00aa05ea068c00f004616e423d86b92aaa0bbc02a809901a214842fe879d26ce40bc821842281a3008c2dc86b908f6555400782ef00aa0264068417b8d6a432cafc40d1a6ce1ae423d85b92b26414c31687750292069c3b540a998b2042a011c00f18be028401180a9034a145c0c09145005d02a60508023243600fc0bd40238046042c05080a90e161f243f582e88153003c02b809f0c6606a400786152779008e017810b0dfa003c05480d100450b5e07186b7279d0ab699d80ce84ff16d40984211a21608420eec56d04ae50ca089c09b1a0200ba07acbb50131003e007820d001e16d404c4065a41637aa007c0651dde044c007806503ba039428e86b30b6e14ec27492550a2e4d5c0198d0d1d7a0ab487482951dca1eec78b8853056a1a4434787790bd217e407a4203a2d206a20eec00f00ca12cc089c06501ca1474b518e0880cb044c28e86b3001e019416d81dd040616dc83584e926ae49546a28ed105a63bec2638b071935080e019871883bb019470e4113820e019600780650a2e044c019921b1e6e077413f86b30106147484785b70a76139c274935705ae0a548cf86211e2e066c15a8ec30d1e43cc2fc8e75034640c41de83c125924f348888f8f09924624101816a85af147435985b70a7613a49ab834705a62ae4762427f8d663a34146919f1e2e18ac37f8ea283bb027c17785ad01fe0d1c26386731d45044e0078065022609fc0ee86b30a3a31cc63785b720d613a41698e11098e53fc3d7884726aa536424b42d38b6e41ac27486b30a3a17dc2fe84bb1f664b24304913f0b0109fe02b82db0397027c6514113a4aa33ec17783471bd619cc96384c71c21019608980650b5a098a089c065001e098c01981130902042c04d80f30b1218ac16982a1227a05cc89041138cda042a032c00f03960d1c03284c7009a19cc0954065a58e0282007c00f1b5a01940078dbe80cb019400782e1022636cc0e5827f0a3a1acc14a91e5056a0f6487487bb1e7649fc0cd8c4f007e144c42982ef01063f0c315868f0bd217e425c85611afe363c0d19031077a531213fc2ef0106027c0e68ca28227019400782e11b66366c2d6803f2436363a032c06505b6044a0eec0d7211d044e0078d6081eb077425c4065805e003e170806501ea003c99d8e9a81eb03d4b528ee481eb003c6308e08801f1bf407a811304fe5a94007427fa18e036a032c2f105c60b8416b806526763a8a032c06526763aba032c27f26763a3487487bb10a60a548f282b5007e144c28e86b307b216d4a2193cf09d221fc348868f0ef217a425c85610afe0194034900524990b5e17082e305e20b5c77d851d0d66510c274935710fe3fc43dd8f3b0302348495382b50d221de492693cd0aa659da16bd6a505c509fe35d80df04fe13a428e82d685e30b8c1708263020e16b405096a500990b8e17082e318c2387499d8deb0d664f3c7089443007e14e4637851d0d6618ac9ab920b0f921fac42492411bba21fc94085530aee4f34093814f249a4df41de87790712588422342d785de0d1413a807b029e051c43f82d685c70b8c13142e9a482026a171c10b0227034401482ef174a1ad413a8f53022659cc0238045217d0b869848dbf05c20b8c96c87bb1e761acc41c90f5006246f2171d309005d0b8617182db05c10b8e9848d6085c34ab437e42db89fa510a16ac02f01a2042a167c28d07da0172166d49f002607ac28d94a50a590b2e19e80dc82d3468c1a18168858f13f44ce41198232033a162c4f920d5007e067801e857b154c2e390ea83df147427c86b30a76)) (q (ReplayFast.packedGroup 6 0x3c008808300fe027c7518ccd166a3a6c27c8f37231e397c75792d905361eec78b8f3b2b460ad4876858303360382018c00f00ae036a007c003001e00446c7400f801e000c008802301d23ac400883231d19003e0088ea300075a940d2801f001e03fc28c803d03023fc490d91450f7e00c40018db30fae037c79e802b22a201ca070c0f901c20664353816a81ff5a940118efc81e3017412d86cd0c2103a6013801e801f5a9401e800f003e009c2cf8da8807b5a9401e81811d8a047cb4e40db803e004404181ca807b00f4011818101063b4c77e803f01b606940fd40db813e0cf41f496a0807b008c13e8181007a399c73a811f1fd900f60c0921301e60c14762403ba3aa450436480e30c1209bc035806f0bfe4f1c9e6400f801e3fc43dd8f3b003e0694a5f927f1b663b14013c0df2c25003e7f881150f763cec248800f034a49fc77e401f81e20a3401e80110106027c17780e90076007c011811b004e036c0bc91e90f861eec3df88031e761f5c7b380ff000a000c19e81d9035210246f6834f195e2b4a08dc0f1007a04567f887bb1e765a7207fc03d01e249dc00882f681e3008c05680f101fd043e04292110f76066c79d912b01f103fe00880a081e3043c07881a91fe21efc3eb87bb1e76060404f812b24160014001834f16d6045424980fe81e33fc43dd8f3905d23fc43dd8f3b023603c2094c01729bd046e0e782b5254d03c6078810f803e0392078c03b09023fc43e187bf09b23fac425921b000a00fc08380c38abe185c14d8fbd0ba63dd409e855716d6190442e873311b500ee008859f0141007e00f803b232200ba01dc023002200cc01d80c3030204ec078813304ca0b3a078c03b0256004401d81f30187008c0ca80a50a32445201dd18f003f008c0088107015a02840a58ff10f763ceca5f8023015a0044050829b1fe21f0c45888031fd606040ce81a10d1a185c28c8083005e09d400f8fe70b8e18f432086970e9e18442f4803b035247240cc834f1bda1d445b38b3d043e3eaa01dc29f2bce556c2a3401f804602b400880a11fe21f0c7f5801f04ea1274af1401f81ee06e401592a504ea0a6c30b904d2262128c2e385530c7a04bc34b81a9053e0ee40758217050a0074a6f40118076046c00f80f1035200448818106802300ec00f80c30a32004408791150281043e00880c3007603c40d4811b004600cc04f921f0596043c7b3811f851a518a087c10f004903c607880c3002200cc1028f6681e3061c00f811b0186146401d801100660734588834f052e1f0c3dd87bf100620dc79d87b30fae4374160811f231e07240bf95930e9e03c208fc141243e178435e85530c26096c113401f8236030c00880330cc24b643e18feb003e14643dd8f3b21ba047c0c382c3106e00ec1a78697053a0f140e68ba50c2e18c40a581b90b7211ec8c4879b0e9e410c39e864107de05243b5943922921c3c5b381fd2d01047e00f829d0186185c318803b20121d3cac9814a803f0a6c01d811b0186004428c92d90f763cec86e82b521da066c0d4813f05821efc3eb87b310a600cc3308491039a04b422c883f1192217c1cc801f02520a7c09b401f80fe00cc15a819b003e047c79c833b05e6075c26d90fa826f1c7438f84b9026e2faa08fc033039a06bc08f413f803e0372096c03b0352030c28c801102364b643dd8f3b21da066c86e82b5006619845d2801f025a02240e3847b053e16e4ac986cb06662d3c3af83ff03fa4114205412d9e6e0042078c3ef023e03c409c8214823f3e349b591008237030c01d811f0236052c01d85ad020d047e061803b0022047c01d87c90f7a2c442bc81a8823f1464011916b21ba110c095411b80760392061c03b007b008c056403b818600f401d85b70046004496f850509da046c86e87c90f7a0b247708f3705ca3a0a08dc2b5018616dc96f84ed0a5a00f401d802300223bf479b8e83051a467c1728ef11dc2061c164834f0f8620dc08d411dacea0c3a070c6db0dd20f0433840c3807a00ec0118f0701c2004401e90e90f763cec552819b0a2e0a5478b82b50f7e212c3eb87c310063cdc011803b05de3a0c061801f023e3b82070c011007a43a43dd8f3b154a066c28b82951e2e0ad479b803b00463a0c00f8ee1014743a43df87d70f86200c14a8265069e028a01ed255007a008c769403da4aa1464008803d21da066c86e82b50b6e3cdc733801f1d6a03847688207056e1f0c3df88030fae212c08e8ebd023f0d3c7ba85d31786002a08ec0110a3200f486e82b521da066c79b8e67003e3ad42db80e11da20adc0c381af19ce338c16081cd010613e483884ef05660d3c08f8283027e0ea47c6883481c33ad40c383e916220d3c3e187bb106e038475e811b8c4a178496f86bf1e6a17c40ac828681c3214c35f852d1d8a131c99896050b32303201ec7c90f7a004492a8f371cce02140c38eb5007a4b6476840c3846a3bc205fc135279900ee00880bf002200cc01d8f670f921ef40418b07010d00ee01d82ef007b008c04f833c807700440198f670f9e3fd415f82ef0b6e008c1f4803b04ca06dca1e83030d2e19fa01dc0331ece1f3c7fa87c90f7a0afc17783e904ca07c40458303026a05cc89c401f876e35ec0d14011825a4cec008812d05fa030c01d803d0022007c09681870046352c6258d9f0522) (ReplayFast.packedGroup 6 0xa6409d94bf03d21f2201ec0f30919007e03280070046000c6fb8e1f18de31cc34d8617007a384428d803f055a16dc6b081f7003e17a43b695fb26a2014c23480e8807f000c01e8e11000e008c70f8df7057e145c04f8deb2d3a1f3c45882290bd25064651403d800e008c0018e1f1bee1a6c15f8517007e03c46f581a52d3a00f43e7876d0b6a1b240748ff5116211241148cbb061503c600380230006387c6fb82ad1f223582032d2550006019470880271ac200cc6398c6f004637ac09d94bf028a1f243e58e090fd61ecc920805d1bba096c36685b52c26578c308801101d65ca42f185db1e3a4f3412996aa80cb009c00380230006387c30b8c7318de145c04f851b00ca1a5c2da80ff24aa22540818e091bd6139c0288f8709025654074879d230637748bd8369088a05440b893cd01f65bd2032c0031ac2046c0198065022617a40018d61006604eca5f87cb0f6603c2032c0070046000c70f86170a2e027c33c82b50d9e16d407f92552ca638246f584e9090256540328ddd0f92316c7ea81011bfd046e00188b30fa252fc089d2551bd500461bc837d002103ae0a893bb06d65ca2074c6c90f35037e06f931e81b3001c15f8d14811b060c1a78b5f011a2f4a003c11301d2001ca6780eb01b2044c07480070482363a075c113000e1afc0e6802301b2044c0748007013e046c6e080eb1b360afc0d2969d0f9e3fd464f82a9001e0eec6d2828b08a207e4099825b20f617647398b8a8237044c07494cf000d0366011800701d2044c08d8141027e327c36193cf01b2052e75e81451d8904fe08d81f3027d05060749293022504fe00380e9027e036476982650236044c9498ef127e2131c64f8efc827f046c08980e9000e04fc7698265252654347788efd098e4fc209fc11b022603a4003827b0d8e05cc0a0411b822603a4003811b048204be0118eb08237044c074800702360904b118e8c82371f1c177809f0cbe044c00380e909fa0aa43128b870482333494986bf1ec23a6c32c85d90bbe131c75182450235044e07580231da23c1c0978dbf03e204ec0898eae825f03ac76880231e0e0afc074800726763abcb4e87cf027e3fd434b944b025d044e074800701ae0b1c846869707a903ae003962301d3000c70e800701d2495400391d501d2000c6f582a3000e037c6b08c7318de04ecb1e8b4b1c12131c64f8e1081d3044c00380eb267616dc01180031c3e358428c803303e245ac09a87cb0d7e14b442b80e91c2103ae0018deb01d6044e0018df681d703ac0018dff08a20a2c08982bf0a3203ac0118007034a5a74a2887cf0c4a1a5c7fa81f904b616d464f861300e2043c2ec97291e3a094c1404133971e04cc5e641138046000c70f40eb801e001e00380030215001e08380070142052c3e487eb01d640d417440eb82961f343fb87cb0f66001c050811324ca00bc01982af004606a409d818300ba096c36081a511d6078c2d780eb0cfd052e00380a102264994a5f802e8227001c0508023015a04acb4e812b022600bc0148023015a0afc00380a10a061f243e787eb10663fd4154862523e205cc0a581a903820ba20a5c28b08a2512c34b86590e9e40fa089c023015a001c0f980a0818707e40d44007818618941548023015a027c09582ad057e00bc1328007013603cc089818f035205241a7828b17965cec5cd4113804602b4095802f03ca005c14283a90225001e09582ad005e099404f82a90c4a008c0568189206a07940d48149002e0d3c1458006829347240f38212828b131c9634141806604ecafb88ea827f034c9e7413d8276017412d810e826f04ec0884133888249e4176412fa99e0932096c267277d047e06b91d48237189427e851b04e612f42b38268822b034c8ea410f8d921842028c36d06f2014424c410380a617ecafd40ffa4aa00c627c85b5282e594c367803081f34f3c308806f279903a61569111279a15842a484b903ba5912073c6090ab6093c12b827881c71894153945e81c316e4365938081b711ec0b640c381aa1a82053c503055218949d981e72392196a03dd0430d965a1caf1403d8a320514053401f80660afca0d4011a3060c9cb94400f89f60c92001c00301b6007c03d8dac8007003c06d8023003e36fc6e08003007a001401180111fe21efc42587c31fd6136424080db0956030a01ec0230079036e0118033007b486c008401f80460044070801f0006146c01e8d4d2436001464f85b50d9212b47838ee10ba62daa01ec01101c23fc43dd8f3b0f86200c7f584d9003e000c01e80e3193e036a071d2530ba653ec67380e681c3007c001803d0462038c00780e0807b1b3406f803d0205039e240801f000650642f480570956185c2af829b1f7a174c3d286410b7e04f4399834b10b9038e001801f04623bc2070c2351ddd036eb4e8ed080f7007c27c943b000500c611880e28023007c001851b2d5a0044758800f003e000c28d8011010600c40b980dd1bc6075414f9323112900f6117857300f500c600780111d5e02143dd87c31162004407380311d3602143dd86170a32007c03f8481104616d42c1801f0d9a004404287bb1f96397c79d80030106040cb298d8f09d200cc8a290dd021e16542d082b503322dfc8bd95c680630044746400f803e327c001c02300060044758800300620bbc5d2801f0a32)))) (q (q (ReplayFast.packedGroup 6 0x390c7138451069e0fbc41a874f0752194c119830e80cb000c99d800880bf000c004803b1c86512c01fd33b1c5d00ee001800f0011002e011803f0032001c01d810701ca017c05d810b010e1f0c7fa80690176042c17780cf0142060404387bf0fae1f0c7fa80710016512c0d482a70d7a0194272400b82160bbc06780a1008606040dc80f7056a0bd403c819903520d3c41a83a9061e005c03b81352862002c5b0407980860a9ca74925f0252526a038c1810b1e0c1c0d482b5054e073c0c88b3a80d30bbc06780a10cbe096c2c78307061a06a415a8449054e1af43b395312c61017e02f825b05de033c0508c7b0216021c7c0858f0f760ad40d48f39039e0ba202fc2ef019e02840dc80f720ba4c1c03c810b026a051c0a7808703021f043fb8625210e0a045aa82a7033635540d4403b804600640639067115e549c15a8d451a9215140148e1d1f02096c03c812324e1006634b803f00be00ec00c8107018e150a00cc69705de01a407b81b9019e0394050807109c6139c281810b00fe2b7c0c085c70032193c8b083db2036154c73b407f8d2e01a4177810b23d21f0c3df87d70f763ce4401828d019e0284137827705d2096c0dc80f70086429403f80b280e331ec34b80690cbe042c8f487c3106e01a408582ef019e02840c081b901ee189407183e9035211441a783ef0e9e1e741ed95450cb2517481c807101021602034c4fb155500ee001805f007e1a5c177865f0012396472484fb2ca64ceca828e2f01a6374401d81810b8e17648b08553279a15dc07c8069099209aa02fc00300be023c00494cf1cb1023e63d8697020e147ca5a405f807e014c02f85b5020d017e02185af0d2e0bbc02f80f70372033c08580e50142023c0c091e90f861eec3e08ff51e721fdc1748093012a096c1378277214a02cc05884e3056a038c061409580f204d40a3814f03da421c53a4093802a0bbc067806b00ca184c0d481990bbe17641a68414811f0bbc06780a10216010c34b81811fe21f0c3dd87bf0f82200c79c87d70fee0ba41d1808f0c2601d403b85c7026a0a3436a80650351023e08582ef019e06e407b804304de09dc852828d00fe02c4925807280ff042c037806503520664a01834f044e097459240658c4a0a9c3b3957309ed017e34b851f018e4fa2029c0030b6a002201fc003005600fca4f8e58807f00ac5ba91911a9215140834023804600ce2da802e8047000c0198d71005e147c01e8d6100461a6c6438dbe807b147c06084fd0a8100ce364802e805b13f4b534023803e36fc00390e90f863fac9a1874f1e96171c7fa802f0d9216d41789140803f000c01784fb2d4e35c2003c007051200b4011802d05120b64146801e805b000c14480091e620a346e8402380463cc4583402385120bbc090810701ca0a54190810a803f549c085400780060a3c6df802f1ae2147c00395251ac1001e1478dbf005e0a440078da4800700b4011801f0006001c08f812e800f00cc00391d501ae3e447464033823e04546c7402d803e588c0014023803e000cb118023005a007c00184fd0b6a4754364965302960962011c0230006145c003869b2d3a0afc3e787cb1fea22c43d9903d045217a401f8053007a00cc09e4053804600b40d2801f000613f428b8ed700ca16d40a28a9b1db100fe0018115003d008e0e68003003e008c01f90351d0605d40798cfd025a370201fc0231da6000c00f8ee10306114401f81151b8100fe0d2813b20f252fa016c02300a63b4c00f800300be40d477084511e46171c0d283e3069e00fc6e093bf01a600b454b8ad1029e559202fc1cd0006007c011812d04d9014e00f8003022a014a016c01f0006034c9e5802d2b7a09fa029c053003e3c8c2e381a50a2e017c032c0071b363694149806480bf017c01f8eb480bf3e440034053803e001c01e8bbd206a3e44733403d80a6007c6cd82bf007a0572029c00326f6007a001c01f0046000c02980ad0142017c072807f206a026c1748bbd0fde00bc3e680a92d3a04aa03fc1a900be039400f83e3069e001c14c805f01ca014c05081a5004602b400f85170006027c032812b222e496415082d5171a04ec9a495d31651019622880d880bf001c01180ad0c2e014c050801f0a2e1204aca809b00be00a401785d3012d017e0038023015a185c28b805301421204aca809b003e019402f808f031a024c0d48007069e174c14c810c80bf007c02980a1000e008c05686170a2e1204aca809b00be04ac0d280030ba601fc04a82d5012f00fc121405f804602b402f824280cb014c05081a5003e019404e807f800e008c056822d054204aa032c007004602b430b851700a6028424095950136007c0c681a900be04ac2e9803f24ae00ba02fc251000d014e02f8053003e145c0038023025602b404d86170356019401780972d6606a4026817d0906458a032c05f0256014c001805700ca069c07240658066014c04d80f30b1206ac0038023015a185c00f805f0256145c03f848122c6157c15081730fe21e9c96d815f043a13a4823405f80460bbc15680650159014e00f802300a6035409580ad0312017c032c065000d03560d980e480a7007c0c4805f00a6001c011812b015a01967c8802e80a716e40c4802305de035423d834727fa53f40dc847b01c21b2c87b401f8006007c085403f800e) (q (ReplayFast.packedGroup 6 0x457a016c54300de04c2011c01900e5007e15c8261060d001e03b802d1ac201a40178055003e00b461e8c41000e008c0658088804701c414d808d01161eec79c8d8f24da01c400f80810536023404587c3100636b42e9800705ce18ac034802f076e43f4451963f043a06fc011823b04b61acc2da846d2aad0236b00800705ce00bc28f80cb016e06d406e408985ce147c7fb90a9016e0074025907d21fa56b41db8383038a05342db9106810300bc27c851f112a00ba034c02f00d2015400f802d010236b400384f905ce583c81881672106004c2514081800e015400f802d05ce40c401786b30a3e11e41de862b0d1e17e4011836d21e62bac24880690d6616d42bb8f79055615b2034c00700ee154c034802f18be36b42da86b7010201547e385c704e24504304824f04f20db4a24864a8103015400f829b051a3672038c01f1b7d01a60168d6080cf40341ff841322d9015603b95ff005d00b6016800909fa510c02a402d805a0304017402d805e00b401784fd1ec60152031c5c703e9015602a80e3013d015600180a8808f13e4b534041ad46023a005c03315d616d4020805519ca0d1c0058080808316d41b886ed0efa01b4019851f007a4b7c6a68d4518de0a5434d861700da2fc4804403b82120102010c6bd243e17840738612802b1af4829400da43e200c3eb8118800b00149498015078a000c63d82a925160524010800d00760cd410c83f9045500ee228802904ca0a2c0e683c5069e02340e88b9a801b00a4044800d209500861548003251631ec0028015078a008405e838d043200bc303812b04ca0a2c5514021802a0f14001928b000a029472f817d0326029a002c003205a028400a8029004204ac228929301ca011c01d834f01760014145825c808f0084001902d002a0284095813b00c500ee132812a80434a2c0014015a52600543118503000600840d4851f08ba163406086bf0669008631186ed0dd61b8c15882090a061d8431182b10cb619640018bab00060b140179147206a00ea00ac6250006140c01081a90562005456a939f0122159c2fa80470cae196c0368104808f1804a2f401580060b140179147002a00ee07280a1009a0ba409d87ed0f664ea200ac003058a451c15885030382063400a93e3008e4dd42c585df0bb244fc01d872507020dbc0a8857c808f1174057816a8077162c8d18169227e0dd41b395d31b85008635f80030182147c281853e800f00646e04003800e000a006d2910fa5000e0018072800f000c0068503000d003604c800c800f07fc44a40038012588c00380930c4a002401d903500060aa47b085df0bb24724010826500d240d45cd8047069e02c2023d0350c4a2e1c27e8245173e131c1a7807080431894154800909fa1afc7b085df007640d40238b8701ae197cb9d91fd213a58c401080172e5645ec033809d06de05943cd8537091d01d626380d8807701d4023800701260aa406b803b00ca01fc2288265012a01940e1819f170642745c74075812600ec034c28b00fd011e1208008801f16d40744007800e024a001c2a901ae000c94980468007024c154800904824a4c31280751ec2171c007826500d2000c14580bb047d03c6132828f0d364a847a540ef84ca04ec942813681c7588c0718019008a024c9de8553023e0194002807f206a1fa404a40e3ac4613f400c809315f6131ca1d807881b300e419540d79e62002206ac87f20b60f6c3ba81ba81a71bbc36e40cf8b6e594a024cad5009100a6014802e81870a5c2164005869e060c1458265027602ec08b82390fb200143da805c817704ec40088030fb21edc9428bd68007000c0b040b180063202054c0031ae5027e0018d74812f000c72c40958006388a049c0031c71023e0018dd08103000c641407f8006390a03cc0031c9901de0018d7080eb000c71440738006396a006c003001901c60018e4080d3000c71f4065800638ba023c0031ad501160018e48807f000c64840338006323a014c0290012031437e402980ae009a004c0030011009e00c80ac80470d7457590a50ac5006600380190046000c71c812b018e4752011c0030032031401380088033000c01780071b3635c4019800b819a4c7a003c0230016001c34d863105de197c00c8029007e03dc0dc8c93019e039408580a123d21f0c3dd87bf1fd63fd479c87d71e96171c82684e3008a10dc17440458216033c0508c9301ca060401584a70aa6413427181b901ee010c03b8135028e053c08890870c1e0b8c07780b903a6429201fc65f0d36006401488af05be010c28f80c7007e22bc15a8c1b0d36185c022958b1152136440f90e9060e31bc639927a808b0ad434d8e091f0247a412d87c31fd658ec7a5403f80564bd427c94e300e900a6001869b0c2e00246e891e90f863fac7a5958b0b8e4bd47244019800618c400c8009191e32449bd8e43005200740238045007e1b249e580d3296a2bb4277972900ca428a01fc0030012114401f406588660c4c1434029800600249df81731c86034c014807500e6096c09a805f0a8616bc1008e2f08a20c3440d81ec80bf000c36480088033006428f86c92969006605d80430052324c072820f1e4601d41f182210351002e00180230032001c0058e590076000c00484fb0d7e019471794cf1ba2021c3e18ff500be0ad441b88030c4a) (ReplayFast.packedGroup 6 0x4ef479181a90512154c2e3809b069e099401d4001800601940008291052a06a42bc81068003026403280270b72020c2248047010e1efc3d9801f0af21af400a91830f3a4d948bd83690ec651dc03d804d00020c047ae801101c9000600081a9037203dc1e38197208a468c08e401f804e019404387bf0f661f0c4588ff51fd61eec05685150342067403e8449014a041c00f86171e964d0c380874f0f2e1db433d8675056a0bd421085bd00f6013424195a3007218742c2805d110a0e4409c87a0808f066c02388e30135010e04785670b6a002c364808b1b5d006602791d48007017c05085b50892006405586c9000637ac0098eaf1d36010c7588077017602e48ea4043851a021c3e18feb28ca4d0a00cc0a1009e010c00c807f1d6102fe1b7837f00a102f67578e9b17e63ac205dcea3098e3a6a049c093074a5b32045c5f5012101660c3808b0f7e1f5c3d987c310060d3c1328059047e089c24995de8173013c05891e90f7e1ecc146935b0aa63ac403b8ea3017e4ea205bc38106de5b34752409d84960272038c08901c9015e02b807080a3015c028400785f2001a027c04f000d010e021800680670994019401185f2004201ec3c5007902d602084948097012c84640b380d61a3a040c0811a51029e03280a70096017a04ac065014e012c022801d012a061402f405380a6019405880b3003a016c730805e816702bc03240a7a3aa019204cc099014d016e02d801300c902c602591d4815f13f405440ab807e321a054c03f112900f62288627083e0b82019c28f00660c32010c28d005a488a008c0110041000e01e8002814f004413140a580221bc2051c0110155027e2f68002813b00441e94097a45e000a04ac0111d69024e092800281230244001408fa73e000a046d0750005022600180110241020656a800280ff3fdc001407ba10a000a03cd02d000501de138800280e706fc0014071802203b2037c0b9000501ae292800280d300447684065802204aa02fc0111d19016e0088ebc80ab0044159405380223b12028c01104f1013e06380028087010c001404b8196000a024c0bd0005011e0da8002808b030400140418a46000a01fc51f000500d602780028067205c40c87fd2b3d00b63e195a10f7d00760088df68027011c00140118022000c00995cf0006004c86d86cb002600b400e81a8805b000c16880c927f100760018013003a0b4406483c501b611ecac9873d0666429c03d401d800602d4009c003006600740ab82ef174a004c0a1809907f6080a009c003002600cc72f801d005a00d410195e503360a6c4714035800600b400980331cbe0a6c0d64033803a00cc009809a806700b40bb9242805f05dc0174025951e0094534402d805a1b340018033005a03348464033805a007600180cd0a3e57cc2748003019a147c00982d11eae02dc00e804b2b1a0a1a016c02d021500c6002810a803729a453b81df14e5004e00182ef00222e94365801b0062004c04c80330a4602442fd80510bea4e7c7c385670c9900ce00880130132006c01a4013802200b401f810b0756000c008801b007e00b408586cb00620bbc5d280332992013402280e50a1e031400380390a4a0b74020889300263c34308817b0ab617a410840458006031455c80068027000c00886cb003600c41778ba500665324026850f018a001c45585c905d617a400986f32b920392020c00306da0de40de922e807f004408340338022041c008802d0066006e00182ef174a03240da80db04be03848bd801a806f000c0de8812806b000c0568511009900ce00180a1006a02b2018c003009214442ea815a805b4a2c001402b9516016c540402583c22a22008c6cd0021008e77787a31c39004600180cd279d0026001804b037a02ca001c00900460044019803f0006009401682db005500b616980088057002498482d6804b00fca64400380f200440228023006600243598003000e318404780f5012e014c06f854301260a54012825b00d600b410e9206804b0024359803f0c26043c2e0940501a9000e0048025012e000c106808f0b6e3984032402580121acc287851d0082131c59a809321d20a5417f4023802200cc022802300e600ac0128093011e015c004919f23d201e43e1851b1fd6494c04b92df2a024faa012c02b011e00240118073004a327c59a8078804b015c0048097166a16b403c80650206146c7f880510f863fac2d680650302002436686172cee174c14d85530c821d3c2da93cd1fc60542008c0090022009403c81ef001201e40158030804b004400484f900f2017c06740118012317c0088033004a023c015c003001201cc0718096804b156c004855d0956009499d800700e64954049802b0042025a015c265051a00fc03e850f0906002430b92d90d36028c2e787bb1f0201fc04a8823056a062c1db858320ca571a012c55b0012154c27c8025094a00ac03285c7001200fc0118073012e060409d80c30bb6185c14d807f11864edc34b80930b6a4034b0b402b801213e4a4e80258aa600ac24f8007007200fc03280c300fe00dc04b9103004900de0c0813b25b21efc3d987d701de01740b78092802312ac00484f91e7a00dc03984a1277a171c047921f012e185c14d92d90f863fac7a5863d01261a5c92a93cd0b6a4f3c00880ea806f317c004402f806e))) (q (q (ReplayFast.packedGroup 5 0x3fd43fb8005279a154c01185c70c26096c068803d005e0ad4740807b013e01cc1d09182800b0004002813503c6066c03794dd0621004e00180090206010c231846d016900460038eee801f3874006c0af0005002e001885510b221243dc849729b20182004c00b0005001e0098002800b00fc001c099004e0194001800502160a3413280070352016458880e50f8600343df4007800a042c35e80650ece0a9c2bc865500c60282001c0010132009c0328107014a000c08590e90f863fd4a234003800202240728107004e01940038f230142171c09d8032800300040e6800300ca00a422881a90012015c002903500e2026c6bb87e88013000c00480050216000c0048005003200040328451035200a409d8265085e0082004c003000200a4004813b00610026001800100e2019422881a9041e0024271806b09da010400c80290942156c00f80150056005c0088411001d005e0048001000601c403284510352083c271806b0942007c0148015003200ac051878b00350056001800100ca11440d481cd00e2083c004806b09c6128400f84a5002e156c2ae80a300da13bc2768041003200a430280bf0b8a403437a800f0f0a00541a88190801f00040e68449001e15fc3cb81910ada45ec01b401f8002000c01481cd26de15c42ba80110c965b341be80508023006400081cd0022116c0c8815300490046001800100ca11440d4844922f61e5c1fe83ff15060bec540400980060004032845103520734038820f005200440c881530012007c09a80932d9a0e7c01883b7004b000c032802904ca000c000806508a206a45568aa7004a104c11b8aa28063000c000806508a206a4038820f0052171c9db810a804b00040018065089611445598aa7156a2aa40aa9272803f0044001800100ca11440d481cd014601b4014801f0eca1e2c05b857f0b0215248328066803f004400180010052006e09d8001039a000c0328451035201c4107819102a6112c2298a7b14fa1be439488c5105651c41244011800600040328451035201c410780190022005200cc00300020604085401580060004904802880230004001802900ca073404982651501003e00084490036076c012400380020064224800f0b6a1b243ce800b0026073400180d306c615242bf801123060de41b496cc802316d4001801301a6112400786c90f3a002c1b185490afe55548ea803f000207343bc80112776192c04e8123012d004600984490b6a1b243ce80a909f65012001c0010892475405485b50d921e7427d8013039a4f342bb812727765012000c0030162000c0008031021601c4003c0790092001c03284b51f06) (ReplayFast.packedGroup 4 0x15400b803d1c3e03f4078869b0aa62d4c7898032802f0044000808d0026024403b8035001218c40068b07001643a43e187c11fea1fdc00c800f002a000c1238fbd000a154c0194011801218c40068b07001600047088fbd25b209942e9802d0aa604d4019400b8002005c0058011004e00ea005c001002e016c004802521d20a543e180771fea006a000c0010a1e0054263803900161bcc2f480410c12096c2e38074800312ac029803900120054006802521d20a543e187bb0f823fd442987f7006e0084000801b8046006634d8b310032171c12d802e800300ac2748015006e003c2878001097217a4020801b016500062b0857f026a00fc00f85990001006e15a801a80130024014802a8037096c00d4007800e02f2001c0b10005010e02780028083043c001403f800e2bca01ec007080900eea0b8002806f012c0014033a79a000a018d1d5000500be8a08002805702a4001402989f6000a013c4fd000500960038e088047001c7784021800e3a6a000c00103c5007e00081ec80370004181401980020c3200bc0071dc90056364800280230114001400f8b6a000a004c003001e002400880b11cc23aba004cefb00ee02040098f070006001c000800902063b7c00780b11d2a024401a808300d23abc31380850b6a1b248ea87c30f82)) (q (ReplayFast.packedGroup 1 0x14c0488035001a007400a800b000202340048fbd25b2154c3e087f70026003c04a8005006500460088077001218c40068b07002a002c000808d0026) (ReplayFast.packedGroup 0 0xc40218031001a002400180010c6200140538ea31bd601dc00340058022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok45738 : (runProg 6 (evenMask 217) (s45738,get4 s45738 0) p45738).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z888 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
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
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [4, 32] 0 1 (by decide))
  have Z3914 := (m.poolC true [21] [4, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [25] [4, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [4, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 42, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 53] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6057 := (m.poolC false [5, 29] [24] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6271 := (m.poolC false [12, 45] [58] 0 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6327 := (m.poolC false [15, 45] [58] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6661 := (m.poolC false [45, 53] [24] 0 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6663 := (m.poolC false [45, 53] [58] 0 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6667 := (m.poolC false [45, 54] [58] 0 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  intro h8 h10 h18 h38 h46 h47 h74 h85 h100 h108 h110 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u18 (R u10 (R u1 Z43 1) 10) 18)
  have u82 := (R u18 Z883 18)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u111 := (R u47 Z2382 47)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u128 (R u116 (R u108 Z3095 108) 116) 128)
  have u64 := (R u128 Z3264 128)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s45738 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3493,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z816,Z4500,Z816,Z816⟩,⟨Z1537,(R Z5668 u100 100),Z1537,Z1537⟩,⟨(R u116 Z2674 116),Z6989,(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3719,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u85 (R Z1091 u69 69) 85),(R Z4752 u8 8),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6128,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2839,(R (R Z7385 u46 46) u110 110),Z2839,Z2839⟩⟩,⟨⟨(R u10 Z463 10),(R Z4000 u8 8),(R u10 Z463 10),(R u10 Z463 10)⟩,⟨Z1219,(R Z4869 u8 8),Z1219,Z1219⟩,⟨(R u101 Z1938 101),Z6534,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u57 Z2951 57),(R (R Z7805 u46 46) u110 110),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u10 Z682 10),Z4252,(R u10 Z682 10),(R u10 Z682 10)⟩,⟨(R u91 Z1392 91),(R Z5187 u124 124),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R (R u108 (R Z2275 u100 100) 108) u124 124),Z6776,(R (R u108 (R Z2275 u100 100) 108) u124 124),(R (R u108 (R Z2275 u100 100) 108) u124 124)⟩,(R u128 Z3293 128)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3572,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z4564 u100 100),(R u18 (R u1 Z840 1) 18),(R u18 (R u1 Z840 1) 18)⟩,⟨(R u27 Z1558 27),Z5972,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u101 Z2732 101),Z7034,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R Z322 u8 8),Z3810,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u85 Z1124 85),(R Z4783 u8 8),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R Z1759 u100 100),Z6261,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R (R Z2880 u52 52) u64 64),Z7453,(R (R Z2880 u52 52) u64 64),(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨Z534,Z4056,Z534,Z534⟩,⟨Z1240,(R (R Z4898 u8 8) u124 124),Z1240,Z1240⟩,⟨(R u101 Z1996 101),(R (R Z6578 u46 46) u110 110),(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z729,(R Z4304 u124 124),Z729,Z729⟩,⟨(R u91 Z1425 91),Z5320,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u47 Z2398 47),Z6829,(R u47 Z2398 47),(R u47 Z2398 47)⟩,Z3319⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3618,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z936,Z4644,Z936,Z936⟩,⟨(R u91 Z1596 91),(R (R Z6008 u46 46) u110 110),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2778 u38 38),Z7119,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z383,Z3841,Z383,Z383⟩,⟨Z1167,(R Z4807 u8 8),Z1167,Z1167⟩,⟨(R Z1815 u100 100),Z6318,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u116 Z2898 116),Z7650,(R u116 Z2898 116),(R u116 Z2898 116)⟩⟩,⟨⟨(R Z590 u44 44),Z4128,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5077,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2061,Z6624,Z2061,Z2061⟩,(R u121 Z3137 121)⟩,⟨⟨Z771,(R Z4360 u124 124),Z771,Z771⟩,⟨(R u85 Z1493 85),Z5372,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R u121 Z2516 121),(R (R Z6872 u46 46) u110 110),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3376⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u8 8),Z3656,(R (R Z164 u2 2) u8 8),(R (R Z164 u2 2) u8 8)⟩,⟨Z995,Z4720,Z995,Z995⟩,⟨Z1635,Z6067,Z1635,Z1635⟩,⟨Z2807,Z7304,Z2807,Z2807⟩⟩,⟨⟨Z399,Z3880,Z399,Z399⟩,⟨(R u85 Z1187 85),(R Z4843 u8 8),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R (R u37 Z1888 37) u38 38),Z6464,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u121 Z2934 121),(R (R Z7721 u46 46) u110 110),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z647,Z4192,Z647,Z647⟩,⟨(R u27 Z1372 27),(R Z5117 u100 100),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2170,(R (R Z6725 u46 46) u110 110),Z2170,Z2170⟩,Z3193⟩,⟨⟨Z796,Z4428,Z796,Z796⟩,⟨Z1515,Z5443,Z1515,Z1515⟩,⟨(R u116 Z2579 116),Z6934,(R u116 Z2579 116),(R u116 Z2579 116)⟩,Z3432⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3510,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z820,(R Z4516 u100 100),Z820,Z820⟩,⟨Z1541,(R Z5713 u100 100),Z1541,Z1541⟩,⟨(R (R u116 (R Z2694 u100 100) 116) u124 124),(R (R Z6995 u46 46) u110 110),(R (R u116 (R Z2694 u100 100) 116) u124 124),(R (R u116 (R Z2694 u100 100) 116) u124 124)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3756,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1095,(R Z4757 u8 8),Z1095,Z1095⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6136,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2852,Z7425,Z2852,Z2852⟩⟩,⟨⟨(R u10 Z472 10),(R Z4016 u8 8),(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R Z1225 u8 8),(R Z4876 u8 8),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u47 (R u37 Z1960 37) 47),Z6540,(R u47 (R u37 Z1960 37) 47),(R u47 (R u37 Z1960 37) 47)⟩,(R u57 Z2956 57)⟩,⟨⟨Z699,Z4268,Z699,Z699⟩,⟨(R u27 Z1396 27),Z5206,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u47 (R u37 Z2291 37) 47),Z6783,(R u47 (R u37 Z2291 37) 47),(R u47 (R u37 Z2291 37) 47)⟩,(R u128 Z3300 128)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3579,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u18 Z885 18),(R (R Z4580 u100 100) u124 124),(R u18 Z885 18),(R u18 Z885 18)⟩,⟨(R u27 Z1565 27),Z5992,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u101 Z2740 101),Z7072,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z331,Z3817,Z331,Z331⟩,⟨(R u85 Z1131 85),(R Z4787 u8 8),(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨Z1763,(R (R Z6270 u46 46) u110 110),Z1763,Z1763⟩,⟨(R u116 Z2886 116),(R (R Z7462 u46 46) u110 110),(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨(R u91 Z550 91),Z4076,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1246,Z4953,Z1246,Z1246⟩,⟨Z2016,Z6592,Z2016,Z2016⟩,(R (R Z3076 u44 44) u52 52)⟩,⟨⟨Z738,Z4320,Z738,Z738⟩,⟨Z1447,(R Z5342 u100 100),Z1447,Z1447⟩,⟨(R u47 Z2406 47),Z6839,(R u47 Z2406 47),(R u47 Z2406 47)⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3633,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u91 Z964 91),(R Z4664 u124 124),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1606,Z6022,Z1606,Z1606⟩,⟨Z2794,(R (R Z7131 u46 46) u110 110),Z2794,Z2794⟩⟩,⟨⟨Z387,Z3860,Z387,Z387⟩,⟨(R Z1172 u21 21),(R Z4811 u8 8),(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨Z1825,(R (R Z6326 u46 46) u110 110),Z1825,Z1825⟩,⟨(R u128 (R u116 Z2902 116) 128),Z7658,(R u128 (R u116 Z2902 116) 128),(R u128 (R u116 Z2902 116) 128)⟩⟩,⟨⟨Z608,Z4144,Z608,Z608⟩,⟨Z1307,Z5086,Z1307,Z1307⟩,⟨(R u121 Z2093 121),(R (R Z6664 u46 46) u110 110),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 Z3144 121)⟩,⟨⟨(R Z775 u111 111),Z4376,(R Z775 u111 111),(R Z775 u111 111)⟩,⟨Z1502,Z5417,Z1502,Z1502⟩,⟨Z2547,Z6890,Z2547,Z2547⟩,Z3384⟩⟩,⟨⟨⟨Z178,Z3663,Z178,Z178⟩,⟨(R Z1014 u52 52),(R Z4733 u8 8),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u128 Z1642 128),Z6071,(R u128 Z1642 128),(R u128 Z1642 128)⟩,⟨Z2813,Z7340,Z2813,Z2813⟩⟩,⟨⟨Z403,Z3884,Z403,Z403⟩,⟨Z1193,(R Z4853 u8 8),Z1193,Z1193⟩,⟨(R u101 Z1892 101),(R (R Z6472 u46 46) u110 110),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u121 Z2939 121),(R (R Z7742 u46 46) u110 110),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z665 u69 69),Z4208,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1379 91),Z5125,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2205 108),Z6733,(R u108 Z2205 108),(R u108 Z2205 108)⟩,Z3202⟩,⟨⟨(R Z801 u8 8),Z4448,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1521,(R Z5469 u100 100),Z1521,Z1521⟩,⟨Z2594,Z6938,Z2594,Z2594⟩,Z3441⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3539,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,⟨Z824,Z4532,Z824,Z824⟩,⟨Z1545,(R Z5784 u100 100),Z1545,Z1545⟩,⟨(R (R u116 (R Z2698 u100 100) 116) u124 124),(R (R Z7003 u46 46) u110 110),(R (R u116 (R Z2698 u100 100) 116) u124 124),(R (R u116 (R Z2698 u100 100) 116) u124 124)⟩⟩,⟨⟨Z290,Z3769,Z290,Z290⟩,⟨Z1109,(R Z4762 u8 8),Z1109,Z1109⟩,⟨Z1712,(R (R Z6148 u46 46) u110 110),Z1712,Z1712⟩,⟨Z2856,Z7432,Z2856,Z2856⟩⟩,⟨⟨(R u10 (R Z481 u2 2) 10),(R Z4032 u8 8),(R u10 (R Z481 u2 2) 10),(R u10 (R Z481 u2 2) 10)⟩,⟨Z1229,(R Z4883 u8 8),Z1229,Z1229⟩,⟨(R u37 Z1970 37),(R (R Z6548 u46 46) u110 110),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u121 Z2980 121)⟩,⟨⟨(R (R Z719 u74 74) u110 110),(R Z4276 u100 100),(R (R Z719 u74 74) u110 110),(R (R Z719 u74 74) u110 110)⟩,⟨(R u27 Z1400 27),Z5243,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u47 Z2383 47),Z6790,(R u47 Z2383 47),(R u47 Z2383 47)⟩,(R u128 Z3310 128)⟩⟩,⟨⟨⟨Z88,Z3596,Z88,Z88⟩,⟨(R u18 Z894 18),Z4600,(R u18 Z894 18),(R u18 Z894 18)⟩,⟨(R u27 Z1572 27),Z5996,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2753,Z7079,Z2753,Z2753⟩⟩,⟨⟨(R Z347 u69 69),Z3824,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1141,(R Z4795 u8 8),Z1141,Z1141⟩,⟨Z1784,Z6286,Z1784,Z1784⟩,⟨(R u128 (R u116 Z2890 116) 128),(R (R Z7477 u46 46) u110 110),(R u128 (R u116 Z2890 116) 128),(R u128 (R u116 Z2890 116) 128)⟩⟩,⟨⟨(R u91 Z558 91),Z4092,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1250,(R Z5051 u124 124),Z1250,Z1250⟩,⟨(R (R Z2034 u8 8) u38 38),(R (R Z6606 u46 46) u110 110),(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,(R u57 Z3110 57)⟩,⟨⟨(R u47 Z744 47),Z4336,(R u47 Z744 47),(R u47 Z744 47)⟩,⟨(R Z1473 u21 21),Z5350,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨(R u47 Z2444 47),Z6846,(R u47 Z2444 47),(R u47 Z2444 47)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3641,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u91 Z973 91),Z4680,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1620,Z6042,Z1620,Z1620⟩,⟨Z2799,Z7143,Z2799,Z2799⟩⟩,⟨⟨Z391,Z3864,Z391,Z391⟩,⟨(R u85 Z1177 85),(R Z4827 u8 8),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R (R Z1843 u44 44) u52 52),Z6340,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R u57 Z2915 57),(R (R Z7675 u46 46) u110 110),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R Z612 u74 74),Z4160,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R (R Z1354 u74 74) u82 82),Z5093,(R (R Z1354 u74 74) u82 82),(R (R Z1354 u74 74) u82 82)⟩,⟨Z2112,(R (R Z6668 u46 46) u110 110),Z2112,Z2112⟩,Z3176⟩,⟨⟨Z780,Z4392,Z780,Z780⟩,⟨Z1506,Z5431,Z1506,Z1506⟩,⟨(R u18 Z2559 18),(R (R Z6895 u46 46) u110 110),(R u18 Z2559 18),(R u18 Z2559 18)⟩,Z3390⟩⟩,⟨⟨⟨Z188,Z3690,Z188,Z188⟩,⟨Z1032,(R Z4739 u8 8),Z1032,Z1032⟩,⟨(R u128 Z1647 128),(R (R Z6079 u46 46) u110 110),(R u128 Z1647 128),(R u128 Z1647 128)⟩,⟨Z2824,Z7360,Z2824,Z2824⟩⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z3922,(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨Z1202,(R Z4858 u8 8),Z1202,Z1202⟩,⟨(R u101 Z1898 101),Z6494,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u121 Z2943 121),(R (R Z7757 u46 46) u110 110),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z670 u69 69),Z4224,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1383 91),Z5142,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2253 108),(R (R Z6742 u46 46) u110 110),(R u108 Z2253 108),(R u108 Z2253 108)⟩,(R u47 Z3231 47)⟩,⟨⟨Z806,(R Z4460 u124 124),Z806,Z806⟩,⟨Z1527,(R Z5532 u100 100),Z1527,Z1527⟩,⟨(R Z2619 u52 52),Z6972,(R Z2619 u52 52),(R Z2619 u52 52)⟩,Z3449⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3547,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z828,Z4548,Z828,Z828⟩,⟨Z1549,Z5954,Z1549,Z1549⟩,⟨(R u37 Z2706 37),Z7013,(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R Z296 u69 69),Z3786,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u18 Z1113 18),(R Z4776 u8 8),(R u18 Z1113 18),(R u18 Z1113 18)⟩,⟨(R Z1736 u2 2),Z6250,(R Z1736 u2 2),(R Z1736 u2 2)⟩,⟨Z2862,Z7445,Z2862,Z2862⟩⟩,⟨⟨Z512,(R (R Z4040 u8 8) u124 124),Z512,Z512⟩,⟨Z1235,(R (R Z4891 u8 8) u124 124),Z1235,Z1235⟩,⟨(R u37 Z1974 37),Z6564,(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R (R Z723 u74 74) u110 110),Z4292,(R (R Z723 u74 74) u110 110),(R (R Z723 u74 74) u110 110)⟩,⟨(R u27 Z1404 27),Z5313,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u47 Z2389 47),Z6821,(R u47 Z2389 47),(R u47 Z2389 47)⟩,(R u128 Z3314 128)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3613,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u18 (R Z904 u2 2) 18),Z4620,(R u18 (R Z904 u2 2) 18),(R u18 (R Z904 u2 2) 18)⟩,⟨(R u91 Z1586 91),Z6000,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2771,(R (R Z7112 u46 46) u110 110),Z2771,Z2771⟩⟩,⟨⟨(R Z352 u69 69),Z3829,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1155,(R Z4801 u8 8),Z1155,Z1155⟩,⟨Z1791,Z6311,Z1791,Z1791⟩,⟨(R u128 Z2894 128),Z7643,(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨(R u10 Z567 10),(R Z4112 u124 124),(R u10 Z567 10),(R u10 Z567 10)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5072,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2052,Z6618,Z2052,Z2052⟩,(R u57 Z3118 57)⟩,⟨⟨Z755,Z4352,Z755,Z755⟩,⟨(R u85 Z1482 85),Z5361,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨(R u128 (R u108 Z2480 108) 128),(R (R Z6857 u46 46) u110 110),(R u128 (R u108 Z2480 108) 128),(R u128 (R u108 Z2480 108) 128)⟩,Z3359⟩⟩,⟨⟨⟨Z149,Z3651,Z149,Z149⟩,⟨Z985,(R Z4700 u124 124),Z985,Z985⟩,⟨(R Z1630 u64 64),Z6062,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨Z2803,(R (R Z7160 u46 46) u110 110),Z2803,Z2803⟩⟩,⟨⟨Z395,Z3874,Z395,Z395⟩,⟨Z1182,(R Z4834 u8 8),Z1182,Z1182⟩,⟨(R u37 Z1881 37),Z6458,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u121 Z2930 121),(R (R Z7699 u46 46) u110 110),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z640,Z4176,Z640,Z640⟩,⟨(R (R Z1358 u74 74) u82 82),Z5101,(R (R Z1358 u74 74) u82 82),(R (R Z1358 u74 74) u82 82)⟩,⟨(R (R Z2138 u44 44) u46 46),Z6716,(R (R Z2138 u44 44) u46 46),(R (R Z2138 u44 44) u46 46)⟩,(R (R Z3182 u46 46) u64 64)⟩,⟨⟨Z787,Z4408,Z787,Z787⟩,⟨Z1511,Z5437,Z1511,Z1511⟩,⟨(R u116 Z2568 116),Z6921,(R u116 Z2568 116),(R u116 Z2568 116)⟩,Z3417⟩⟩,⟨⟨⟨(R Z192 u100 100),Z3696,(R Z192 u100 100),(R Z192 u100 100)⟩,⟨(R Z1036 u82 82),(R Z4747 u8 8),(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨(R u128 Z1651 128),Z6106,(R u128 Z1651 128),(R u128 Z1651 128)⟩,⟨Z2829,Z7368,Z2829,Z2829⟩⟩,⟨⟨(R u65 Z443 65),(R Z3984 u8 8),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1210,(R (R Z4864 u8 8) u100 100),Z1210,Z1210⟩,⟨(R u101 Z1932 101),(R (R Z6512 u46 46) u110 110),(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨(R u57 Z2947 57),Z7774,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z674,Z4239,Z674,Z674⟩,⟨(R u91 Z1388 91),(R Z5156 u100 100),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 (R Z2271 u100 100) 108),Z6769,(R u108 (R Z2271 u100 100) 108),(R u108 (R Z2271 u100 100) 108)⟩,(R u128 Z3246 128)⟩,⟨⟨Z811,(R Z4476 u100 100),Z811,Z811⟩,⟨Z1532,Z5634,Z1532,Z1532⟩,⟨(R u116 Z2627 116),Z6979,(R u116 Z2627 116),(R u116 Z2627 116)⟩,Z3475⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3495,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z817,(R Z4504 u124 124),Z817,Z817⟩,⟨Z1538,Z5694,Z1538,Z1538⟩,⟨(R u116 Z2677 116),Z6990,(R u116 Z2677 116),(R u116 Z2677 116)⟩⟩,⟨⟨Z247,Z3724,Z247,Z247⟩,⟨(R u85 (R Z1092 u69 69) 85),(R Z4753 u8 8),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6130,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2841,(R (R Z7386 u46 46) u110 110),Z2841,Z2841⟩⟩,⟨⟨(R u10 Z466 10),(R Z4004 u8 8),(R u10 Z466 10),(R u10 Z466 10)⟩,⟨(R Z1222 u8 8),(R Z4870 u8 8),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u101 Z1941 101),Z6535,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u57 Z2952 57),(R (R Z7806 u46 46) u110 110),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u10 Z683 10),Z4256,(R u10 Z683 10),(R u10 Z683 10)⟩,⟨(R u91 Z1393 91),Z5193,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2276,Z6777,Z2276,Z2276⟩,(R u128 Z3294 128)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3574,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z4568 u100 100),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u27 Z1559 27),Z5982,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u101 Z2734 101),(R (R Z7062 u46 46) u110 110),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R Z323 u8 8),Z3811,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u85 Z1125 85),(R Z4784 u8 8),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R Z1760 u100 100),Z6262,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R (R Z2881 u52 52) u64 64),(R (R Z7455 u46 46) u110 110),(R (R Z2881 u52 52) u64 64),(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨(R u91 Z544 91),Z4064,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1241,(R Z4899 u8 8),Z1241,Z1241⟩,⟨(R u101 Z1997 101),(R (R Z6579 u46 46) u110 110),(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u47 Z731 47),Z4308,(R u47 Z731 47),(R u47 Z731 47)⟩,⟨(R u91 Z1426 91),Z5323,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u47 Z2401 47),Z6830,(R u47 Z2401 47),(R u47 Z2401 47)⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3619,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u27 Z941 27),Z4652,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u91 Z1597 91),Z6017,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2779 u38 38),(R (R Z7122 u46 46) u110 110),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨Z384,Z3854,Z384,Z384⟩,⟨Z1168,(R Z4808 u8 8),Z1168,Z1168⟩,⟨Z1817,Z6319,Z1817,Z1817⟩,⟨(R u128 Z2899 128),Z7652,(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨Z596,Z4132,Z596,Z596⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5078 u100 100),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2062 u100 100),(R (R Z6661 u46 46) u110 110),(R Z2062 u100 100),(R Z2062 u100 100)⟩,(R u121 Z3138 121)⟩,⟨⟨(R Z772 u111 111),Z4364,(R Z772 u111 111),(R Z772 u111 111)⟩,⟨Z1496,Z5401,Z1496,Z1496⟩,⟨(R u121 Z2529 121),Z6881,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3378⟩⟩,⟨⟨⟨(R (R Z167 u2 2) u8 8),Z3658,(R (R Z167 u2 2) u8 8),(R (R Z167 u2 2) u8 8)⟩,⟨(R u18 Z1000 18),(R Z4724 u124 124),(R u18 Z1000 18),(R u18 Z1000 18)⟩,⟨(R u128 Z1636 128),Z6068,(R u128 Z1636 128),(R u128 Z1636 128)⟩,⟨Z2808,Z7334,Z2808,Z2808⟩⟩,⟨⟨Z400,Z3881,Z400,Z400⟩,⟨(R u85 Z1188 85),(R Z4844 u8 8),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u101 Z1889 101),(R (R Z6469 u46 46) u110 110),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u121 Z2935 121),Z7733,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z648,Z4196,Z648,Z648⟩,⟨(R u27 Z1374 27),Z5121,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u47 Z2188 47),Z6728,(R u47 Z2188 47),(R u47 Z2188 47)⟩,(R u128 Z3195 128)⟩,⟨⟨(R Z798 u8 8),(R Z4432 u100 100),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1516,Z5452,Z1516,Z1516⟩,⟨(R u116 Z2581 116),Z6935,(R u116 Z2581 116),(R u116 Z2581 116)⟩,Z3434⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3512,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z821,Z4520,Z821,Z821⟩,⟨Z1542,(R Z5747 u124 124),Z1542,Z1542⟩,⟨(R (R u116 Z2695 116) u124 124),Z6998,(R (R u116 Z2695 116) u124 124),(R (R u116 Z2695 116) u124 124)⟩⟩,⟨⟨(R (R Z272 u2 2) u38 38),Z3757,(R (R Z272 u2 2) u38 38),(R (R Z272 u2 2) u38 38)⟩,⟨(R u18 Z1106 18),(R (R Z4758 u8 8) u100 100),(R u18 Z1106 18),(R u18 Z1106 18)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6138,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2853,Z7426,Z2853,Z2853⟩⟩,⟨⟨(R u10 Z475 10),(R Z4020 u8 8),(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R Z1226 u8 8),(R Z4877 u8 8),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R u37 Z1961 37),(R (R Z6545 u46 46) u110 110),(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u121 Z2977 121)⟩,⟨⟨Z700,Z4269,Z700,Z700⟩,⟨(R u27 Z1397 27),Z5208,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u101 Z2320 101),Z6784,(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u128 Z3304 128)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3589,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u18 Z887 18),(R Z4584 u100 100),(R u18 Z887 18),(R u18 Z887 18)⟩,⟨(R u27 Z1566 27),Z5993,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u101 (R u85 Z2742 85) 101),Z7073,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨Z332,Z3818,Z332,Z332⟩,⟨Z1135,(R Z4788 u8 8),Z1135,Z1135⟩,⟨Z1765,(R (R Z6271 u46 46) u110 110),Z1765,Z1765⟩,⟨(R u128 Z2887 128),Z7465,(R u128 Z2887 128),(R u128 Z2887 128)⟩⟩,⟨⟨(R u91 Z554 91),Z4080,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1247,(R Z4981 u100 100),Z1247,Z1247⟩,⟨Z2028,Z6594,Z2028,Z2028⟩,(R (R (R Z3077 u44 44) u52 52) u64 64)⟩,⟨⟨(R u47 Z739 47),Z4324,(R u47 Z739 47),(R u47 Z739 47)⟩,⟨(R Z1468 u21 21),Z5345,(R Z1468 u21 21),(R Z1468 u21 21)⟩,⟨(R u47 Z2407 47),Z6840,(R u47 Z2407 47),(R u47 Z2407 47)⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3635,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u91 Z967 91),Z4668,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1614,Z6023,Z1614,Z1614⟩,⟨Z2796,Z7135,Z2796,Z2796⟩⟩,⟨⟨Z388,Z3861,Z388,Z388⟩,⟨(R Z1174 u21 21),(R Z4812 u8 8),(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨Z1831,(R (R Z6327 u46 46) u110 110),Z1831,Z1831⟩,⟨(R u128 (R u116 Z2903 116) 128),(R (R Z7661 u46 46) u110 110),(R u128 (R u116 Z2903 116) 128),(R u128 (R u116 Z2903 116) 128)⟩⟩,⟨⟨(R u108 Z609 108),Z4148,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u18 Z1318 18),Z5089,(R u18 Z1318 18),(R u18 Z1318 18)⟩,⟨(R u121 Z2096 121),(R (R Z6665 u46 46) u110 110),(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u121 Z3150 121)⟩,⟨⟨(R Z776 u111 111),Z4380,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1503,Z5418,Z1503,Z1503⟩,⟨(R u18 Z2548 18),Z6891,(R u18 Z2548 18),(R u18 Z2548 18)⟩,Z3385⟩⟩,⟨⟨⟨Z179,Z3668,Z179,Z179⟩,⟨Z1021,(R Z4734 u8 8),Z1021,Z1021⟩,⟨Z1644,Z6072,Z1644,Z1644⟩,⟨Z2815,(R (R Z7347 u46 46) u110 110),Z2815,Z2815⟩⟩,⟨⟨Z404,Z3886,Z404,Z404⟩,⟨Z1194,(R Z4854 u8 8),Z1194,Z1194⟩,⟨(R u101 Z1894 101),Z6482,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u121 Z2940 121),Z7745,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z666 u69 69),Z4212,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1380 91),Z5126,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2211,Z6738,Z2211,Z2211⟩,(R Z3209 u110 110)⟩,⟨⟨(R Z802 u8 8),Z4452,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1524,(R (R Z5470 u100 100) u124 124),Z1524,Z1524⟩,⟨(R Z2615 u52 52),(R (R Z6940 u46 46) u110 110),(R Z2615 u52 52),(R Z2615 u52 52)⟩,Z3443⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3543,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z825,Z4536,Z825,Z825⟩,⟨Z1546,Z5839,Z1546,Z1546⟩,⟨(R (R u116 (R Z2699 u100 100) 116) u124 124),Z7006,(R (R u116 (R Z2699 u100 100) 116) u124 124),(R (R u116 (R Z2699 u100 100) 116) u124 124)⟩⟩,⟨⟨Z293,Z3774,Z293,Z293⟩,⟨Z1110,(R Z4764 u8 8),Z1110,Z1110⟩,⟨Z1726,Z6158,Z1726,Z1726⟩,⟨Z2857,(R (R Z7438 u46 46) u110 110),Z2857,Z2857⟩⟩,⟨⟨(R u10 (R Z483 u2 2) 10),(R Z4035 u8 8),(R u10 (R Z483 u2 2) 10),(R u10 (R Z483 u2 2) 10)⟩,⟨Z1232,(R Z4885 u8 8),Z1232,Z1232⟩,⟨(R u37 Z1971 37),Z6558,(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u121 Z2981 121)⟩,⟨⟨(R (R Z720 u74 74) u110 110),Z4280,(R (R Z720 u74 74) u110 110),(R (R Z720 u74 74) u110 110)⟩,⟨(R u27 Z1401 27),Z5288,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u47 Z2385 47),Z6791,(R u47 Z2385 47),(R u47 Z2385 47)⟩,(R u128 (R Z3311 u124 124) 128)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3599,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u18 Z896 18),Z4608,(R u18 Z896 18),(R u18 Z896 18)⟩,⟨(R u91 Z1580 91),Z5997,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2764,Z7080,Z2764,Z2764⟩⟩,⟨⟨(R Z348 u69 69),Z3825,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R Z1147 u82 82),(R (R Z4796 u8 8) u124 124),(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨Z1786,Z6288,Z1786,Z1786⟩,⟨(R u116 Z2891 116),Z7486,(R u116 Z2891 116),(R u116 Z2891 116)⟩⟩,⟨⟨Z560,Z4096,Z560,Z560⟩,⟨Z1251,Z5060,Z1251,Z1251⟩,⟨(R (R Z2035 u8 8) u38 38),(R (R Z6607 u46 46) u110 110),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,(R u57 Z3111 57)⟩,⟨⟨Z751,Z4340,Z751,Z751⟩,⟨(R u85 Z1475 85),Z5351,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R (R (R Z2461 u44 44) u46 46) u64 64),(R (R Z6850 u46 46) u110 110),(R (R (R Z2461 u44 44) u46 46) u64 64),(R (R (R Z2461 u44 44) u46 46) u64 64)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3642,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u91 Z977 91),(R Z4684 u124 124),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1623,Z6054,Z1623,Z1623⟩,⟨Z2800,(R (R Z7146 u46 46) u110 110),Z2800,Z2800⟩⟩,⟨⟨Z392,Z3866,Z392,Z392⟩,⟨(R u85 Z1178 85),(R (R Z4828 u8 8) u100 100),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R (R Z1844 u44 44) u52 52),Z6342,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u57 Z2923 57),(R (R Z7676 u46 46) u110 110),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z618,Z4164,Z618,Z618⟩,⟨(R Z1355 u82 82),Z5098,(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨Z2117,Z6702,Z2117,Z2117⟩,(R (R Z3179 u46 46) u64 64)⟩,⟨⟨Z781,Z4396,Z781,Z781⟩,⟨Z1507,Z5432,Z1507,Z1507⟩,⟨(R u18 Z2560 18),Z6898,(R u18 Z2560 18),(R u18 Z2560 18)⟩,Z3412⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3691,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u116 Z1033 116),(R Z4740 u8 8),(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R u128 Z1648 128),(R (R Z6080 u46 46) u110 110),(R u128 Z1648 128),(R u128 Z1648 128)⟩,⟨Z2826,Z7362,Z2826,Z2826⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z3950,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨Z1205,(R (R Z4861 u8 8) u100 100),Z1205,Z1205⟩,⟨(R u101 Z1899 101),Z6498,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u121 Z2944 121),Z7766,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z671,Z4228,Z671,Z671⟩,⟨(R u91 Z1384 91),Z5144,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2256 108),Z6745,(R u108 Z2256 108),(R u108 Z2256 108)⟩,(R Z3233 u64 64)⟩,⟨⟨Z808,Z4464,Z808,Z808⟩,⟨Z1528,(R Z5574 u124 124),Z1528,Z1528⟩,⟨(R u116 Z2621 116),Z6973,(R u116 Z2621 116),(R u116 Z2621 116)⟩,Z3469⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3548,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z829,Z4552,Z829,Z829⟩,⟨Z1550,Z5958,Z1550,Z1550⟩,⟨(R u37 Z2708 37),Z7014,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R Z297 u69 69),Z3787,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u18 Z1114 18),(R Z4777 u8 8),(R u18 Z1114 18),(R u18 Z1114 18)⟩,⟨(R (R Z1737 u2 2) u38 38),Z6254,(R (R Z1737 u2 2) u38 38),(R (R Z1737 u2 2) u38 38)⟩,⟨Z2863,(R (R Z7447 u46 46) u110 110),Z2863,Z2863⟩⟩,⟨⟨(R u27 Z518 27),(R Z4044 u8 8),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1237,(R Z4892 u8 8),Z1237,Z1237⟩,⟨(R u101 Z1985 101),Z6570,(R u101 Z1985 101),(R u101 Z1985 101)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z724,Z4300,Z724,Z724⟩,⟨(R u91 Z1421 91),Z5314,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u47 Z2392 47),(R (R Z6823 u46 46) u110 110),(R u47 Z2392 47),(R u47 Z2392 47)⟩,(R u128 (R Z3315 u124 124) 128)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3614,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u18 (R Z906 u2 2) 18),Z4624,(R u18 (R Z906 u2 2) 18),(R u18 (R Z906 u2 2) 18)⟩,⟨(R u91 Z1590 91),(R (R Z6005 u46 46) u110 110),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2774 u38 38),Z7115,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z380,Z3830,Z380,Z380⟩,⟨Z1156,(R Z4802 u8 8),Z1156,Z1156⟩,⟨(R Z1812 u100 100),Z6312,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2895,Z7644,Z2895,Z2895⟩⟩,⟨⟨(R u10 Z576 10),Z4116,(R u10 Z576 10),(R u10 Z576 10)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5073,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2058 u100 100),Z6619,(R Z2058 u100 100),(R Z2058 u100 100)⟩,(R u57 Z3123 57)⟩,⟨⟨Z758,Z4353,Z758,Z758⟩,⟨Z1483,Z5362,Z1483,Z1483⟩,⟨(R u128 Z2481 128),Z6860,(R u128 Z2481 128),(R u128 Z2481 128)⟩,Z3372⟩⟩,⟨⟨⟨Z161,Z3652,Z161,Z161⟩,⟨Z989,Z4704,Z989,Z989⟩,⟨(R Z1631 u64 64),Z6064,(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨Z2804,(R (R Z7161 u46 46) u110 110),Z2804,Z2804⟩⟩,⟨⟨Z396,Z3875,Z396,Z396⟩,⟨Z1183,(R (R Z4835 u8 8) u124 124),Z1183,Z1183⟩,⟨(R u37 Z1882 37),Z6460,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u121 Z2931 121),Z7703,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z642,(R Z4180 u124 124),Z642,Z642⟩,⟨(R u27 Z1363 27),Z5102,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u108 Z2145 108),Z6719,(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R (R Z3184 u46 46) u64 64)⟩,⟨⟨Z789,(R Z4412 u124 124),Z789,Z789⟩,⟨Z1512,Z5439,Z1512,Z1512⟩,⟨(R u116 Z2570 116),Z6924,(R u116 Z2570 116),(R u116 Z2570 116)⟩,Z3418⟩⟩,⟨⟨⟨(R Z193 u100 100),Z3707,(R Z193 u100 100),(R Z193 u100 100)⟩,⟨(R u85 Z1070 85),(R (R Z4748 u8 8) u124 124),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u128 Z1652 128),Z6110,(R u128 Z1652 128),(R u128 Z1652 128)⟩,⟨Z2830,(R (R Z7371 u46 46) u110 110),Z2830,Z2830⟩⟩,⟨⟨(R u65 Z450 65),(R Z3988 u8 8),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1212,(R (R (R Z4865 u8 8) u100 100) u124 124),Z1212,Z1212⟩,⟨(R u101 Z1934 101),Z6522,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨(R u57 Z2948 57),(R (R Z7784 u46 46) u110 110),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u10 Z676 10),Z4240,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u91 Z1389 91),Z5165,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R (R u108 Z2272 108) u124 124),Z6770,(R (R u108 Z2272 108) u124 124),(R (R u108 Z2272 108) u124 124)⟩,Z3252⟩,⟨⟨Z812,Z4480,Z812,Z812⟩,⟨Z1534,Z5639,Z1534,Z1534⟩,⟨(R u116 Z2630 116),Z6980,(R u116 Z2630 116),(R u116 Z2630 116)⟩,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3496,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z818,Z4508,Z818,Z818⟩,⟨Z1539,(R Z5702 u124 124),Z1539,Z1539⟩,⟨(R u116 Z2680 116),Z6992,(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨(R (R (R Z269 u2 2) u8 8) u38 38),Z3750,(R (R (R Z269 u2 2) u8 8) u38 38),(R (R (R Z269 u2 2) u8 8) u38 38)⟩,⟨(R u85 (R Z1093 u69 69) 85),(R Z4755 u8 8),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6132,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2847,Z7395,Z2847,Z2847⟩⟩,⟨⟨(R u10 Z469 10),(R Z4008 u8 8),(R u10 Z469 10),(R u10 Z469 10)⟩,⟨Z1223,(R Z4874 u8 8),Z1223,Z1223⟩,⟨Z1958,Z6536,Z1958,Z1958⟩,⟨(R u57 Z2953 57),Z7815,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z685,Z4260,Z685,Z685⟩,⟨Z1394,Z5195,Z1394,Z1394⟩,⟨(R u47 (R u37 Z2287 37) 47),Z6781,(R u47 (R u37 Z2287 37) 47),(R u47 (R u37 Z2287 37) 47)⟩,(R u128 Z3298 128)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3575,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z4572 u100 100),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u27 Z1560 27),Z5986,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u101 (R u85 Z2736 85) 101),Z7065,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨(R Z324 u8 8),Z3813,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u85 Z1129 85),(R Z4785 u8 8),(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R Z1761 u100 100),Z6264,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R (R Z2884 u52 52) u64 64),Z7458,(R (R Z2884 u52 52) u64 64),(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨(R u91 Z546 91),Z4068,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1243,(R Z4911 u100 100),Z1243,Z1243⟩,⟨(R u101 Z2000 101),(R (R Z6580 u46 46) u110 110),(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u47 Z733 47),Z4312,(R u47 Z733 47),(R u47 Z733 47)⟩,⟨(R u91 Z1428 91),Z5340,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u47 Z2403 47),(R (R Z6833 u46 46) u110 110),(R u47 Z2403 47),(R u47 Z2403 47)⟩,Z3322⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3620,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u27 Z945 27),Z4656,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u91 Z1598 91),Z6018,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2784,Z7128,Z2784,Z2784⟩⟩,⟨⟨Z385,Z3858,Z385,Z385⟩,⟨(R Z1169 u21 21),(R Z4809 u8 8),(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨Z1819,Z6320,Z1819,Z1819⟩,⟨(R u128 Z2900 128),(R (R Z7654 u46 46) u110 110),(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨(R u108 Z598 108),Z4136,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5084,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R Z2063 u100 100),(R (R Z6662 u46 46) u110 110),(R Z2063 u100 100),(R Z2063 u100 100)⟩,(R u121 Z3142 121)⟩,⟨⟨(R Z773 u111 111),Z4368,(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1500,(R Z5415 u124 124),Z1500,Z1500⟩,⟨Z2537,Z6886,Z2537,Z2537⟩,Z3380⟩⟩,⟨⟨⟨Z172,Z3660,Z172,Z172⟩,⟨(R u18 Z1001 18),(R Z4728 u124 124),(R u18 Z1001 18),(R u18 Z1001 18)⟩,⟨Z1640,Z6069,Z1640,Z1640⟩,⟨Z2810,Z7335,Z2810,Z2810⟩⟩,⟨⟨Z401,Z3882,Z401,Z401⟩,⟨(R u85 Z1189 85),(R Z4845 u8 8),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u101 Z1890 101),(R (R Z6470 u46 46) u110 110),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u121 Z2936 121),(R (R Z7735 u46 46) u110 110),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z654,Z4200,Z654,Z654⟩,⟨(R u27 Z1377 27),Z5123,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2194 u44 44),Z6729,(R Z2194 u44 44),(R Z2194 u44 44)⟩,(R u128 Z3197 128)⟩,⟨⟨(R Z799 u8 8),Z4436,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1518,Z5462,Z1518,Z1518⟩,⟨Z2584,Z6936,Z2584,Z2584⟩,Z3436⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3515,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z822,Z4524,Z822,Z822⟩,⟨Z1543,(R Z5770 u100 100),Z1543,Z1543⟩,⟨(R u116 (R Z2696 u100 100) 116),Z6999,(R u116 (R Z2696 u100 100) 116),(R u116 (R Z2696 u100 100) 116)⟩⟩,⟨⟨Z287,Z3762,Z287,Z287⟩,⟨(R u18 Z1107 18),(R Z4759 u8 8),(R u18 Z1107 18),(R u18 Z1107 18)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z6145 u46 46) u110 110),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2854,(R (R Z7428 u46 46) u110 110),Z2854,Z2854⟩⟩,⟨⟨(R u10 Z478 10),(R Z4024 u8 8),(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R Z1227 u8 8),(R Z4879 u8 8),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u37 Z1962 37),(R (R Z6546 u46 46) u110 110),(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u121 Z2978 121)⟩,⟨⟨Z705,Z4271,Z705,Z705⟩,⟨(R u27 Z1398 27),Z5209,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u101 Z2322 101),Z6785,(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u128 Z3305 128)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3591,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u18 Z888 18),(R Z4588 u100 100),(R u18 Z888 18),(R u18 Z888 18)⟩,⟨(R u27 Z1570 27),Z5994,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u101 (R u85 Z2745 85) 101),Z7074,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨Z334,Z3820,Z334,Z334⟩,⟨Z1136,(R Z4793 u8 8),Z1136,Z1136⟩,⟨Z1771,(R (R Z6272 u46 46) u110 110),Z1771,Z1771⟩,⟨Z2888,Z7466,Z2888,Z2888⟩⟩,⟨⟨(R u91 Z555 91),(R Z4084 u100 100),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1248,(R Z4988 u124 124),Z1248,Z1248⟩,⟨(R Z2032 u38 38),Z6596,(R Z2032 u38 38),(R Z2032 u38 38)⟩,Z3105⟩,⟨⟨(R u47 Z740 47),Z4328,(R u47 Z740 47),(R u47 Z740 47)⟩,⟨(R Z1469 u21 21),Z5348,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R u47 Z2408 47),(R (R Z6842 u46 46) u110 110),(R u47 Z2408 47),(R u47 Z2408 47)⟩,Z3341⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3637,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u91 Z970 91),Z4672,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1617,Z6030,Z1617,Z1617⟩,⟨Z2797,(R (R Z7139 u46 46) u110 110),Z2797,Z2797⟩⟩,⟨⟨Z389,Z3862,Z389,Z389⟩,⟨(R u85 Z1175 85),(R Z4815 u8 8),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R (R Z1839 u44 44) u52 52),(R (R Z6328 u46 46) u110 110),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R u116 Z2904 116),Z7664,(R u116 Z2904 116),(R u116 Z2904 116)⟩⟩,⟨⟨(R u108 Z610 108),(R Z4152 u100 100),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u18 (R u10 Z1321 10) 18),Z5090,(R u18 (R u10 Z1321 10) 18),(R u18 (R u10 Z1321 10) 18)⟩,⟨(R u121 Z2102 121),(R (R Z6666 u46 46) u110 110),(R u121 Z2102 121),(R u121 Z2102 121)⟩,Z3155⟩,⟨⟨Z777,(R Z4384 u100 100),Z777,Z777⟩,⟨Z1504,Z5420,Z1504,Z1504⟩,⟨(R u18 Z2551 18),Z6892,(R u18 Z2551 18),(R u18 Z2551 18)⟩,Z3386⟩⟩,⟨⟨⟨Z181,Z3670,Z181,Z181⟩,⟨(R u116 Z1022 116),(R Z4735 u8 8),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u128 Z1645 128),(R (R Z6077 u46 46) u110 110),(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨Z2819,Z7353,Z2819,Z2819⟩⟩,⟨⟨Z405,Z3902,Z405,Z405⟩,⟨Z1199,(R Z4855 u8 8),Z1199,Z1199⟩,⟨(R u101 Z1895 101),Z6486,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u121 Z2941 121),Z7746,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z668 u69 69),(R Z4216 u100 100),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1381 91),Z5127,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2222 u111 111),Z6739,(R Z2222 u111 111),(R Z2222 u111 111)⟩,Z3211⟩,⟨⟨(R Z803 u8 8),Z4455,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1525,Z5488,Z1525,Z1525⟩,⟨(R Z2616 u52 52),Z6943,(R Z2616 u52 52),(R Z2616 u52 52)⟩,Z3445⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3545,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z826,Z4540,Z826,Z826⟩,⟨Z1547,(R Z5847 u124 124),Z1547,Z1547⟩,⟨Z2700,Z7007,Z2700,Z2700⟩⟩,⟨⟨(R Z294 u69 69),Z3780,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1111,(R Z4769 u8 8),Z1111,Z1111⟩,⟨(R (R Z1734 u2 2) u38 38),Z6162,(R (R Z1734 u2 2) u38 38),(R (R Z1734 u2 2) u38 38)⟩,⟨Z2858,Z7441,Z2858,Z2858⟩⟩,⟨⟨(R u10 (R Z484 u2 2) 10),(R Z4036 u8 8),(R u10 (R Z484 u2 2) 10),(R u10 (R Z484 u2 2) 10)⟩,⟨Z1233,(R Z4888 u8 8),Z1233,Z1233⟩,⟨(R u47 (R u37 Z1972 37) 47),Z6560,(R u47 (R u37 Z1972 37) 47),(R u47 (R u37 Z1972 37) 47)⟩,(R u121 Z2982 121)⟩,⟨⟨(R Z721 u110 110),Z4284,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R u27 Z1402 27),Z5299,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u47 Z2386 47),Z6819,(R u47 Z2386 47),(R u47 Z2386 47)⟩,(R u128 (R Z3312 u124 124) 128)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3602,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u18 Z898 18),(R Z4612 u124 124),(R u18 Z898 18),(R u18 Z898 18)⟩,⟨(R u91 Z1584 91),Z5998,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2766,Z7108,Z2766,Z2766⟩⟩,⟨⟨(R Z349 u69 69),Z3826,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨Z1148,(R Z4797 u8 8),Z1148,Z1148⟩,⟨Z1787,Z6309,Z1787,Z1787⟩,⟨(R u116 Z2892 116),(R (R Z7637 u46 46) u110 110),(R u116 Z2892 116),(R u116 Z2892 116)⟩⟩,⟨⟨Z565,Z4100,Z565,Z565⟩,⟨Z1252,Z5065,Z1252,Z1252⟩,⟨(R (R Z2037 u8 8) u38 38),(R (R Z6608 u46 46) u110 110),(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,(R u57 Z3112 57)⟩,⟨⟨Z752,Z4344,Z752,Z752⟩,⟨Z1476,Z5352,Z1476,Z1476⟩,⟨(R u128 (R u108 Z2478 108) 128),Z6853,(R u128 (R u108 Z2478 108) 128),(R u128 (R u108 Z2478 108) 128)⟩,Z3355⟩⟩,⟨⟨⟨Z139,Z3644,Z139,Z139⟩,⟨(R u91 Z980 91),Z4688,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z1628 u64 64),Z6057,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨Z2801,Z7149,Z2801,Z2801⟩⟩,⟨⟨Z393,Z3868,Z393,Z393⟩,⟨Z1180,(R Z4832 u8 8),Z1180,Z1180⟩,⟨(R u37 Z1879 37),Z6450,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u57 Z2924 57),Z7688,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z621,Z4168,Z621,Z621⟩,⟨(R Z1356 u74 74),(R Z5099 u124 124),(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u10 Z2126 10),Z6704,(R u10 Z2126 10),(R u10 Z2126 10)⟩,(R Z3180 u64 64)⟩,⟨⟨Z783,Z4400,Z783,Z783⟩,⟨Z1509,(R Z5433 u100 100),Z1509,Z1509⟩,⟨(R u18 Z2561 18),Z6899,(R u18 Z2561 18),(R u18 Z2561 18)⟩,Z3413⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3692,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u116 Z1034 116),(R (R Z4741 u8 8) u100 100),(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1649,Z6090,Z1649,Z1649⟩,⟨Z2827,(R (R Z7364 u46 46) u110 110),Z2827,Z2827⟩⟩,⟨⟨(R u1 Z417 1),(R Z3976 u8 8),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1206,(R (R Z4862 u8 8) u100 100),Z1206,Z1206⟩,⟨(R u101 Z1901 101),Z6500,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u121 Z2945 121),(R (R Z7770 u46 46) u110 110),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u10 Z672 10),Z4232,(R u10 Z672 10),(R u10 Z672 10)⟩,⟨(R u91 Z1385 91),Z5146,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2262 108),Z6746,(R u108 Z2262 108),(R u108 Z2262 108)⟩,(R u128 Z3239 128)⟩,⟨⟨Z809,Z4468,Z809,Z809⟩,⟨Z1529,Z5596,Z1529,Z1529⟩,⟨(R u116 Z2623 116),Z6974,(R u116 Z2623 116),(R u116 Z2623 116)⟩,Z3470⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3550,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z830,(R Z4556 u100 100),Z830,Z830⟩,⟨Z1552,Z5966,Z1552,Z1552⟩,⟨(R u37 Z2714 37),(R (R Z7024 u46 46) u110 110),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R Z298 u69 69),Z3789,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1115,(R Z4778 u8 8),Z1115,Z1115⟩,⟨Z1755,Z6256,Z1755,Z1755⟩,⟨Z2869,Z7450,Z2869,Z2869⟩⟩,⟨⟨(R u27 Z522 27),(R Z4048 u8 8),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1238,(R Z4893 u8 8),Z1238,Z1238⟩,⟨(R u101 Z1987 101),Z6572,(R u101 Z1987 101),(R u101 Z1987 101)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z726,(R Z4301 u124 124),Z726,Z726⟩,⟨(R u91 Z1422 91),Z5316,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u47 Z2394 47),Z6826,(R u47 Z2394 47),(R u47 Z2394 47)⟩,(R u128 (R Z3316 u124 124) 128)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3615,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u18 (R Z908 u2 2) 18),Z4628,(R u18 (R Z908 u2 2) 18),(R u18 (R Z908 u2 2) 18)⟩,⟨(R u91 Z1591 91),(R (R Z6006 u46 46) u110 110),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2776 u38 38),Z7116,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z381,Z3833,Z381,Z381⟩,⟨Z1157,(R (R Z4803 u8 8) u100 100),Z1157,Z1157⟩,⟨(R Z1813 u100 100),Z6314,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u128 (R u116 Z2896 116) 128),(R (R Z7646 u46 46) u110 110),(R u128 (R u116 Z2896 116) 128),(R u128 (R u116 Z2896 116) 128)⟩⟩,⟨⟨(R u10 Z577 10),Z4120,(R u10 Z577 10),(R u10 Z577 10)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5075,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R Z2059 u100 100),Z6620,(R Z2059 u100 100),(R Z2059 u100 100)⟩,(R u121 Z3132 121)⟩,⟨⟨Z761,Z4355,Z761,Z761⟩,⟨(R u85 Z1487 85),(R Z5370 u124 124),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R u57 Z2490 57),Z6861,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3373⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u8 8),Z3653,(R (R Z162 u2 2) u8 8),(R (R Z162 u2 2) u8 8)⟩,⟨(R u18 Z990 18),(R Z4712 u124 124),(R u18 Z990 18),(R u18 Z990 18)⟩,⟨(R Z1632 u64 64),Z6065,(R Z1632 u64 64),(R Z1632 u64 64)⟩,⟨Z2805,Z7299,Z2805,Z2805⟩⟩,⟨⟨Z397,Z3876,Z397,Z397⟩,⟨Z1184,(R Z4837 u8 8),Z1184,Z1184⟩,⟨(R u37 Z1883 37),Z6462,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u121 Z2932 121),(R (R Z7706 u46 46) u110 110),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z643,Z4184,Z643,Z643⟩,⟨(R u27 Z1365 27),(R Z5105 u100 100),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2157 108),Z6721,(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R u128 Z3186 128)⟩,⟨⟨Z790,Z4416,Z790,Z790⟩,⟨Z1513,(R Z5440 u124 124),Z1513,Z1513⟩,⟨Z2573,(R (R Z6926 u46 46) u110 110),Z2573,Z2573⟩,Z3420⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3708,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u85 Z1072 85),(R Z4749 u8 8),(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨Z1653,Z6122,Z1653,Z1653⟩,⟨Z2831,Z7374,Z2831,Z2831⟩⟩,⟨⟨(R Z455 u74 74),(R Z3992 u8 8),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1214,(R (R Z4866 u8 8) u100 100),Z1214,Z1214⟩,⟨(R u101 Z1935 101),Z6526,(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨(R u57 Z2949 57),(R (R Z7785 u46 46) u110 110),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u10 Z677 10),(R Z4244 u124 124),(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R u91 Z1390 91),Z5171,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R (R u108 (R Z2273 u100 100) 108) u124 124),Z6771,(R (R u108 (R Z2273 u100 100) 108) u124 124),(R (R u108 (R Z2273 u100 100) 108) u124 124)⟩,(R Z3263 u111 111)⟩,⟨⟨Z814,Z4488,Z814,Z814⟩,⟨Z1535,Z5649,Z1535,Z1535⟩,⟨Z2639,Z6983,Z2639,Z2639⟩,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3508,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z819,Z4512,Z819,Z819⟩,⟨Z1540,(R Z5710 u100 100),Z1540,Z1540⟩,⟨(R u116 Z2686 116),Z6993,(R u116 Z2686 116),(R u116 Z2686 116)⟩⟩,⟨⟨(R (R (R Z270 u2 2) u8 8) u38 38),Z3752,(R (R (R Z270 u2 2) u8 8) u38 38),(R (R (R Z270 u2 2) u8 8) u38 38)⟩,⟨(R u85 (R Z1094 u69 69) 85),(R Z4756 u8 8),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6134,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2850,Z7424,Z2850,Z2850⟩⟩,⟨⟨(R u10 Z471 10),(R (R Z4012 u8 8) u100 100),(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R Z1224 u8 8),(R Z4875 u8 8),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u37 Z1959 37),Z6538,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u57 Z2954 57),(R (R Z7840 u46 46) u110 110),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u10 Z688 10),Z4264,(R u10 Z688 10),(R u10 Z688 10)⟩,⟨(R u27 Z1395 27),Z5197,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u47 (R u37 Z2290 37) 47),Z6782,(R u47 (R u37 Z2290 37) 47),(R u47 (R u37 Z2290 37) 47)⟩,(R u128 Z3299 128)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3577,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u18 Z884 18),(R Z4576 u100 100),(R u18 Z884 18),(R u18 Z884 18)⟩,⟨(R u27 Z1564 27),Z5990,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u101 Z2738 101),Z7071,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z326,Z3816,Z326,Z326⟩,⟨(R u85 Z1130 85),(R Z4786 u8 8),(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R Z1762 u100 100),(R (R Z6269 u46 46) u110 110),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R (R Z2885 u52 52) u64 64),Z7459,(R (R Z2885 u52 52) u64 64),(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨(R u91 Z548 91),Z4072,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1244,Z4937,Z1244,Z1244⟩,⟨Z2011,Z6590,Z2011,Z2011⟩,(R (R (R Z3073 u44 44) u52 52) u64 64)⟩,⟨⟨(R u47 Z734 47),Z4316,(R u47 Z734 47),(R u47 Z734 47)⟩,⟨(R Z1446 u124 124),Z5341,(R Z1446 u124 124),(R Z1446 u124 124)⟩,⟨(R u47 Z2404 47),Z6837,(R u47 Z2404 47),(R u47 Z2404 47)⟩,Z3327⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3632,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u27 Z954 27),Z4660,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1603,Z6019,Z1603,Z1603⟩,⟨Z2792,Z7129,Z2792,Z2792⟩⟩,⟨⟨Z386,Z3859,Z386,Z386⟩,⟨(R Z1170 u21 21),(R (R Z4810 u8 8) u124 124),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨Z1822,(R (R Z6325 u46 46) u110 110),Z1822,Z1822⟩,⟨Z2901,Z7657,Z2901,Z2901⟩⟩,⟨⟨(R u108 Z600 108),Z4140,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5085 u124 124),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u57 Z2070 57),(R (R Z6663 u46 46) u110 110),(R u57 Z2070 57),(R u57 Z2070 57)⟩,(R u121 Z3143 121)⟩,⟨⟨(R Z774 u111 111),Z4372,(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z1501,(R Z5416 u124 124),Z1501,Z1501⟩,⟨Z2541,Z6889,Z2541,Z2541⟩,Z3382⟩⟩,⟨⟨⟨Z175,Z3661,Z175,Z175⟩,⟨(R u18 Z1003 18),Z4732,(R u18 Z1003 18),(R u18 Z1003 18)⟩,⟨(R u128 Z1641 128),Z6070,(R u128 Z1641 128),(R u128 Z1641 128)⟩,⟨Z2811,(R (R Z7337 u46 46) u110 110),Z2811,Z2811⟩⟩,⟨⟨Z402,Z3883,Z402,Z402⟩,⟨(R u85 Z1190 85),(R (R Z4846 u8 8) u124 124),(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u101 Z1891 101),(R (R Z6471 u46 46) u110 110),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u121 Z2937 121),Z7739,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z660,Z4204,Z660,Z660⟩,⟨(R u91 Z1378 91),(R Z5124 u124 124),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2198 108),Z6732,(R u108 Z2198 108),(R u108 Z2198 108)⟩,(R u128 Z3199 128)⟩,⟨⟨Z800,Z4444,Z800,Z800⟩,⟨Z1519,(R Z5467 u100 100),Z1519,Z1519⟩,⟨(R Z2592 u82 82),Z6937,(R Z2592 u82 82),(R Z2592 u82 82)⟩,Z3437⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3536,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z823,Z4528,Z823,Z823⟩,⟨Z1544,(R (R Z5783 u100 100) u124 124),Z1544,Z1544⟩,⟨(R (R u116 (R Z2697 u100 100) 116) u124 124),Z7001,(R (R u116 (R Z2697 u100 100) 116) u124 124),(R (R u116 (R Z2697 u100 100) 116) u124 124)⟩⟩,⟨⟨Z288,Z3763,Z288,Z288⟩,⟨(R u18 Z1108 18),(R Z4761 u8 8),(R u18 Z1108 18),(R u18 Z1108 18)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z6146 u46 46) u110 110),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2855,Z7431,Z2855,Z2855⟩⟩,⟨⟨(R u10 (R Z480 u2 2) 10),(R Z4028 u8 8),(R u10 (R Z480 u2 2) 10),(R u10 (R Z480 u2 2) 10)⟩,⟨Z1228,(R Z4882 u8 8),Z1228,Z1228⟩,⟨(R u47 (R u37 Z1969 37) 47),(R (R Z6547 u46 46) u110 110),(R u47 (R u37 Z1969 37) 47),(R u47 (R u37 Z1969 37) 47)⟩,(R u121 Z2979 121)⟩,⟨⟨Z711,Z4272,Z711,Z711⟩,⟨(R u27 Z1399 27),Z5211,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R (R Z2325 u110 110) u111 111),(R (R Z6787 u46 46) u110 110),(R (R Z2325 u110 110) u111 111),(R (R Z2325 u110 110) u111 111)⟩,(R u128 Z3306 128)⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u82 82),Z3593,(R (R Z87 u74 74) u82 82),(R (R Z87 u74 74) u82 82)⟩,⟨(R u18 Z890 18),Z4596,(R u18 Z890 18),(R u18 Z890 18)⟩,⟨(R u27 Z1571 27),Z5995,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u101 (R u85 Z2746 85) 101),(R (R Z7076 u46 46) u110 110),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨Z335,Z3823,Z335,Z335⟩,⟨Z1137,(R Z4794 u8 8),Z1137,Z1137⟩,⟨Z1773,Z6282,Z1773,Z1773⟩,⟨Z2889,(R (R Z7476 u46 46) u110 110),Z2889,Z2889⟩⟩,⟨⟨(R u91 Z557 91),Z4088,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1249,(R Z5044 u124 124),Z1249,Z1249⟩,⟨(R (R Z2033 u8 8) u38 38),(R (R Z6605 u46 46) u110 110),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,(R u57 Z3106 57)⟩,⟨⟨(R u47 Z742 47),(R Z4332 u100 100),(R u47 Z742 47),(R u47 Z742 47)⟩,⟨Z1470,(R Z5349 u124 124),Z1470,Z1470⟩,⟨Z2435,Z6845,Z2435,Z2435⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3639,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u91 Z971 91),Z4676,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1618,Z6038,Z1618,Z1618⟩,⟨Z2798,Z7142,Z2798,Z2798⟩⟩,⟨⟨Z390,Z3863,Z390,Z390⟩,⟨(R u85 Z1176 85),(R Z4822 u8 8),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R (R Z1842 u44 44) u52 52),Z6338,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨(R u128 Z2905 128),Z7665,(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R u108 Z611 108),Z4156,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u18 (R u10 Z1324 10) 18),Z5091,(R u18 (R u10 Z1324 10) 18),(R u18 (R u10 Z1324 10) 18)⟩,⟨(R u121 Z2106 121),(R (R Z6667 u46 46) u110 110),(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z3158⟩,⟨⟨Z778,Z4388,Z778,Z778⟩,⟨Z1505,Z5427,Z1505,Z1505⟩,⟨Z2558,Z6893,Z2558,Z2558⟩,Z3388⟩⟩,⟨⟨⟨Z184,Z3689,Z184,Z184⟩,⟨(R u116 Z1025 116),(R Z4736 u8 8),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1646,(R (R Z6078 u46 46) u110 110),Z1646,Z1646⟩,⟨Z2821,(R (R Z7356 u46 46) u110 110),Z2821,Z2821⟩⟩,⟨⟨Z406,Z3914,Z406,Z406⟩,⟨Z1201,(R Z4857 u8 8),Z1201,Z1201⟩,⟨(R u101 Z1896 101),Z6488,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u121 Z2942 121),(R (R Z7756 u46 46) u110 110),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z669 u69 69),Z4220,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1382 91),Z5134,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2250 108),Z6740,(R u108 Z2250 108),(R u108 Z2250 108)⟩,(R u47 Z3225 47)⟩,⟨⟨Z805,Z4456,Z805,Z805⟩,⟨Z1526,(R Z5503 u124 124),Z1526,Z1526⟩,⟨(R Z2618 u52 52),Z6944,(R Z2618 u52 52),(R Z2618 u52 52)⟩,Z3446⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3546,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z827,(R Z4544 u124 124),Z827,Z827⟩,⟨Z1548,Z5858,Z1548,Z1548⟩,⟨(R u37 Z2703 37),(R (R Z7010 u46 46) u110 110),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R Z295 u69 69),Z3784,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u18 Z1112 18),(R Z4771 u8 8),(R u18 Z1112 18),(R u18 Z1112 18)⟩,⟨(R (R Z1735 u2 2) u38 38),Z6246,(R (R Z1735 u2 2) u38 38),(R (R Z1735 u2 2) u38 38)⟩,⟨Z2859,Z7444,Z2859,Z2859⟩⟩,⟨⟨(R u10 (R Z485 u2 2) 10),(R (R Z4039 u8 8) u124 124),(R u10 (R Z485 u2 2) 10),(R u10 (R Z485 u2 2) 10)⟩,⟨Z1234,(R Z4890 u8 8),Z1234,Z1234⟩,⟨(R u47 (R u37 Z1973 37) 47),Z6562,(R u47 (R u37 Z1973 37) 47),(R u47 (R u37 Z1973 37) 47)⟩,(R Z2998 u124 124)⟩,⟨⟨(R (R Z722 u74 74) u110 110),Z4288,(R (R Z722 u74 74) u110 110),(R (R Z722 u74 74) u110 110)⟩,⟨(R u27 Z1403 27),Z5301,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u47 Z2388 47),Z6820,(R u47 Z2388 47),(R u47 Z2388 47)⟩,(R u128 (R Z3313 u124 124) 128)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3603,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u18 Z901 18),Z4616,(R u18 Z901 18),(R u18 Z901 18)⟩,⟨(R u91 Z1585 91),Z5999,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2768,Z7110,Z2768,Z2768⟩⟩,⟨⟨(R Z350 u69 69),Z3828,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1154,(R Z4800 u8 8),Z1154,Z1154⟩,⟨Z1788,Z6310,Z1788,Z1788⟩,⟨(R u128 Z2893 128),Z7640,(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R u10 Z566 10),Z4108,(R u10 Z566 10),(R u10 Z566 10)⟩,⟨Z1253,Z5066,Z1253,Z1253⟩,⟨Z2046,Z6617,Z2046,Z2046⟩,(R u57 Z3116 57)⟩,⟨⟨Z753,Z4348,Z753,Z753⟩,⟨(R u85 Z1481 85),(R Z5360 u124 124),(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R u108 Z2479 108),Z6854,(R u108 Z2479 108),(R u108 Z2479 108)⟩,Z3357⟩⟩,⟨⟨⟨Z141,Z3645,Z141,Z141⟩,⟨(R u91 Z982 91),Z4692,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R Z1629 u64 64),Z6058,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨Z2802,Z7150,Z2802,Z2802⟩⟩,⟨⟨Z394,Z3873,Z394,Z394⟩,⟨Z1181,(R Z4833 u8 8),Z1181,Z1181⟩,⟨(R u37 Z1880 37),Z6454,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u57 Z2929 57),(R (R Z7691 u46 46) u110 110),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z639,Z4172,Z639,Z639⟩,⟨(R (R Z1357 u74 74) u82 82),Z5100,(R (R Z1357 u74 74) u82 82),(R (R Z1357 u74 74) u82 82)⟩,⟨(R u10 Z2137 10),Z6713,(R u10 Z2137 10),(R u10 Z2137 10)⟩,(R (R Z3181 u46 46) u64 64)⟩,⟨⟨Z784,Z4404,Z784,Z784⟩,⟨Z1510,Z5436,Z1510,Z1510⟩,⟨(R Z2562 u52 52),Z6917,(R Z2562 u52 52),(R Z2562 u52 52)⟩,Z3415⟩⟩,⟨⟨⟨(R Z191 u100 100),Z3694,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R u116 Z1035 116),(R Z4744 u8 8),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u128 Z1650 128),Z6094,(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨Z2828,Z7367,Z2828,Z2828⟩⟩,⟨⟨(R u1 Z424 1),(R Z3980 u8 8),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1208,(R (R Z4863 u8 8) u100 100),Z1208,Z1208⟩,⟨(R u101 (R Z1904 u69 69) 101),(R (R Z6510 u46 46) u110 110),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨Z2946,Z7773,Z2946,Z2946⟩⟩,⟨⟨Z673,Z4236,Z673,Z673⟩,⟨(R u91 Z1387 91),(R Z5153 u100 100),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R (R u108 (R Z2270 u100 100) 108) u124 124),Z6767,(R (R u108 (R Z2270 u100 100) 108) u124 124),(R (R u108 (R Z2270 u100 100) 108) u124 124)⟩,(R u128 Z3241 128)⟩,⟨⟨Z810,Z4472,Z810,Z810⟩,⟨Z1531,Z5602,Z1531,Z1531⟩,⟨(R u116 Z2626 116),(R (R Z6976 u46 46) u110 110),(R u116 Z2626 116),(R u116 Z2626 116)⟩,Z3472⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3551,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z4560 u100 100),(R u18 (R u1 Z833 1) 18),(R u18 (R u1 Z833 1) 18)⟩,⟨(R u27 Z1554 27),Z5970,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u101 Z2729 101),(R (R Z7025 u46 46) u110 110),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z300,Z3792,Z300,Z300⟩,⟨(R u85 Z1123 85),(R Z4780 u8 8),(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨Z1758,Z6258,Z1758,Z1758⟩,⟨Z2875,Z7451,Z2875,Z2875⟩⟩,⟨⟨(R u27 Z531 27),Z4052,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1239,(R Z4894 u8 8),Z1239,Z1239⟩,⟨(R u101 Z1988 101),(R (R Z6577 u46 46) u110 110),(R u101 Z1988 101),(R u101 Z1988 101)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R u47 Z728 47),(R Z4303 u124 124),(R u47 Z728 47),(R u47 Z728 47)⟩,⟨(R u91 Z1423 91),(R Z5317 u100 100),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u47 Z2395 47),Z6827,(R u47 Z2395 47),(R u47 Z2395 47)⟩,Z3317⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3616,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u18 (R Z909 u2 2) 18),(R Z4640 u124 124),(R u18 (R Z909 u2 2) 18),(R u18 (R Z909 u2 2) 18)⟩,⟨(R u91 Z1592 91),(R (R Z6007 u46 46) u110 110),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2777 u38 38),Z7118,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z382,Z3835,Z382,Z382⟩,⟨Z1158,(R Z4806 u8 8),Z1158,Z1158⟩,⟨(R Z1814 u100 100),Z6317,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u116 Z2897 116),Z7649,(R u116 Z2897 116),(R u116 Z2897 116)⟩⟩,⟨⟨(R u10 Z579 10),Z4124,(R u10 Z579 10),(R u10 Z579 10)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5076,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R Z2060 u100 100),Z6622,(R Z2060 u100 100),(R Z2060 u100 100)⟩,(R u121 Z3136 121)⟩,⟨⟨Z764,Z4356,Z764,Z764⟩,⟨(R u85 Z1488 85),Z5371,(R u85 Z1488 85),(R u85 Z1488 85)⟩,⟨Z2511,(R (R Z6871 u46 46) u110 110),Z2511,Z2511⟩,Z3375⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u8 8),Z3654,(R (R Z163 u2 2) u8 8),(R (R Z163 u2 2) u8 8)⟩,⟨(R u18 Z992 18),Z4716,(R u18 Z992 18),(R u18 Z992 18)⟩,⟨Z1634,Z6066,Z1634,Z1634⟩,⟨Z2806,(R (R Z7301 u46 46) u110 110),Z2806,Z2806⟩⟩,⟨⟨Z398,Z3879,Z398,Z398⟩,⟨(R u85 Z1186 85),(R Z4838 u8 8),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u37 Z1885 37),Z6463,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u121 Z2933 121),(R (R Z7720 u46 46) u110 110),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z644,Z4188,Z644,Z644⟩,⟨(R u27 Z1371 27),Z5116,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R (R Z2168 u74 74) u110 110),Z6722,(R (R Z2168 u74 74) u110 110),(R (R Z2168 u74 74) u110 110)⟩,(R u128 Z3188 128)⟩,⟨⟨Z793,Z4424,Z793,Z793⟩,⟨Z1514,Z5441,Z1514,Z1514⟩,⟨(R u116 Z2578 116),Z6930,(R u116 Z2578 116),(R u116 Z2578 116)⟩,Z3425⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3718,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u85 (R Z1089 u69 69) 85),(R Z4751 u8 8),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨Z1659,Z6126,Z1659,Z1659⟩,⟨Z2832,Z7375,Z2832,Z2832⟩⟩,⟨⟨(R u10 Z460 10),(R Z3996 u8 8),(R u10 Z460 10),(R u10 Z460 10)⟩,⟨Z1216,(R (R Z4867 u8 8) u100 100),Z1216,Z1216⟩,⟨(R u101 Z1937 101),Z6533,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u57 Z2950 57),Z7794,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z679,Z4248,Z679,Z679⟩,⟨(R u91 Z1391 91),Z5177,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R (R u108 (R Z2274 u100 100) 108) u124 124),(R (R Z6773 u46 46) u110 110),(R (R u108 (R Z2274 u100 100) 108) u124 124),(R (R u108 (R Z2274 u100 100) 108) u124 124)⟩,(R u128 Z3292 128)⟩,⟨⟨Z815,Z4492,Z815,Z815⟩,⟨Z1536,Z5657,Z1536,Z1536⟩,⟨Z2646,(R (R Z6986 u46 46) u110 110),Z2646,Z2646⟩,Z3491⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p45738 ok45738)
