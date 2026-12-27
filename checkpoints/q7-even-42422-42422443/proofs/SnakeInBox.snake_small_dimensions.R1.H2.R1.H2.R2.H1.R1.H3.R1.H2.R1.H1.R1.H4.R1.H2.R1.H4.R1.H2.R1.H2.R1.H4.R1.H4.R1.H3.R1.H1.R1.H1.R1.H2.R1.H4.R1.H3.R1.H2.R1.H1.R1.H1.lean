import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1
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
private def s33050 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359031) (lf 57349) (lf 57349)) (node (lf 2751782921) (lf 1116998270033264704) (lf 2751782921) (lf 2751782921)) (node (lf 1728707) (lf 8486529186987256873000) (lf 1728707) (lf 1728707)) (node (lf 139104127639725) (lf 8707556831907562078216) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 900803497552822404) (lf 3359091) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 105015240155279) (lf 1135039060579942512) (lf 105015240155279) (lf 105015240155279)) (node (lf 14966989007) (lf 9371981913024715604014) (lf 14966989007) (lf 14966989007)) (node (lf 1859795) (lf 846753703142064140) (lf 1859795) (lf 1859795))) (node (node (lf 10671562903) (lf 878300893584719896) (lf 10671562903) (lf 10671562903)) (node (lf 1564839) (lf 136352327729216) (lf 1564839) (lf 1564839)) (node (lf 6376104027) (lf 98415418392584) (lf 6376104027) (lf 6376104027)) (node (lf 139105067049149) (lf 8117414150532183326740) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 121508719730843) (lf 837764098019508268) (lf 121508719730843) (lf 121508719730843)) (node (lf 106115557187757) (lf 9298023790048298139676) (lf 106115557187757) (lf 106115557187757)) (node (lf 8634112179769926238370) (lf 14898937907) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 1157563659344281792) (lf 122058407919676) (lf 1157563659344281792) (lf 1157563659344281792)))) (node (node (node (lf 1204363) (lf 3227975) (lf 1204363) (lf 1204363)) (node (lf 7181131821) (lf 116557561462868) (lf 7181131821) (lf 7181131821)) (node (lf 44535120453641) (lf 7379481350381815316524) (lf 44535120453641) (lf 44535120453641)) (node (lf 110621361578709332567834702) (lf 9127706632) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 918828892453707914) (lf 3359103) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 91882494649641645491191848) (lf 10469769244) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 114912791199944) (lf 9372026958916594040896) (lf 114912791199944) (lf 114912791199944)) (node (lf 16712114357) (lf 936825695689637900) (lf 16712114357) (lf 16712114357))) (node (node (lf 84122774184073) (lf 1144021517937393688) (lf 84122774184073) (lf 84122774184073)) (node (lf 8120639513) (lf 131956697071716) (lf 8120639513) (lf 8120639513)) (node (lf 53332555816989) (lf 1112511163147206668) (lf 53332555816989) (lf 53332555816989)) (node (lf 9445872510601273245884) (lf 990873289264693268) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 52228882915343) (lf 1116987274916986924) (lf 52228882915343) (lf 52228882915343)) (node (lf 9298023808194401697948) (lf 6420241649148895789096) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 135255434215590) (lf 1062958375723958342) (lf 135255434215590) (lf 135255434215590)) (node (lf 3178765) (lf 140751448047696) (lf 3178765) (lf 3178765)))) (node (node (node (lf 10000375941) (lf 3342675) (lf 10000375941) (lf 10000375941)) (node (lf 7315234829) (lf 125353654517856) (lf 7315234829) (lf 7315234829)) (node (lf 1794253) (lf 864785692898099244) (lf 1794253) (lf 1794253)) (node (lf 7584194641) (lf 1152996279988371464) (lf 7584194641) (lf 7584194641))) (node (node (lf 1812127763) (lf 13087653934) (lf 1812127763) (lf 1812127763)) (node (lf 1080969475564880044) (lf 131952670539816) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 12544308438262509879316) (lf 1144039658134208608) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 17249018101) (lf 103363622961166) (lf 17249018101) (lf 17249018101))) (node (node (lf 10404224882845128286226) (lf 810734803673841694) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 94905178124558541550665754) (lf 9298239960631389061144) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9298154428528259072156) (lf 16577101844) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 70927023841377) (lf 8191246166121964421146) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 8191210140077751713934) (lf 963869285632622644) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 17114341567) (lf 8412499016312405999656) (lf 17114341567) (lf 17114341567)) (node (lf 7584129065) (lf 129754385465452) (lf 7584129065) (lf 7584129065)) (node (lf 3375385) (lf 8191345269503022563398) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13355835527) (lf 3514795) (lf 13355835527) (lf 13355835527)) (node (lf 129754989985965) (lf 1080989262411497539) (lf 129754989985965) (lf 129754989985965)) (node (lf 15906611405) (lf 9298276000423524368428) (lf 15906611405) (lf 15906611405)) (node (lf 1153054011597390000) (lf 7305604284502109274124) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 83418980840616371656237060) (lf 15436636262) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1098981675520925874) (lf 11677728814) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 14430150857) (lf 9298276037806919712880) (lf 14430150857) (lf 14430150857)) (node (lf 16846250171) (lf 8707800029585975410702) (lf 16846250171) (lf 16846250171))) (node (node (lf 33537051025421) (lf 954870334661230632) (lf 33537051025421) (lf 33537051025421)) (node (lf 33539064438813) (lf 774704904257503260) (lf 33539064438813) (lf 33539064438813)) (node (lf 1004422578034032798) (lf 12013928496) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 70926084087873) (lf 11812061232) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 1315079681447624708) (lf 102263910301754) (lf 1315079681447624708) (lf 1315079681447624708)) (node (lf 12953575601) (lf 9150449844055423057960) (lf 12953575601) (lf 12953575601)) (node (lf 909419) (lf 7674485120582419595272) (lf 909419) (lf 909419)) (node (lf 3326245) (lf 999920070938050652) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 548871) (lf 3391803) (lf 548871) (lf 548871)) (node (lf 335881) (lf 1144019867797536832) (lf 335881) (lf 335881)) (node (lf 98531217821735768226848834) (lf 9371972902526925963304) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 139104396091565) (lf 8117360100739585015816) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 900812294652502148) (lf 3375481) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 104465417232526) (lf 1135043458626453624) (lf 104465417232526) (lf 104465417232526)) (node (lf 14966972559) (lf 9298239976024551850036) (lf 14966972559) (lf 14966972559)) (node (lf 2007157) (lf 122055186694156) (lf 2007157) (lf 2007157))) (node (node (lf 14429708439) (lf 83572212629528) (lf 14429708439) (lf 14429708439)) (node (lf 2023591) (lf 125357748158536) (lf 2023591) (lf 2023591)) (node (lf 6376087579) (lf 806241099718197260) (lf 6376087579) (lf 6376087579)) (node (lf 141304224653533) (lf 122055723565076) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 12684861581) (lf 878307491996762156) (lf 12684861581) (lf 12684861581)) (node (lf 139100906021021) (lf 8855401011470265925660) (lf 139100906021021) (lf 139100906021021)) (node (lf 958565) (lf 15839158380) (lf 958565) (lf 958565)) (node (lf 3293443) (lf 8117459208518689669180) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1597587) (lf 3162443) (lf 1597587) (lf 1597587)) (node (lf 1342130966965370924) (lf 1135023663659057236) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 114912455614601) (lf 9150368781461153497132) (lf 114912455614601) (lf 114912455614601)) (node (lf 1974385) (lf 8707754990291166740488) (lf 1974385) (lf 1974385))) (node (node (lf 1216014782356905990) (lf 3178881) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 97318524526761) (lf 92369580261406) (lf 97318524526761) (lf 97318524526761)) (node (lf 131955422757064) (lf 8486529204579442917448) (lf 131955422757064) (lf 131955422757064)) (node (lf 16443547829) (lf 7674512145478718750734) (lf 16443547829) (lf 16443547829))) (node (node (lf 12416393365) (lf 810733699330375708) (lf 12416393365) (lf 12416393365)) (node (lf 16711622837) (lf 136355548954736) (lf 16711622837) (lf 16711622837)) (node (lf 68725718556701) (lf 1153057303689166860) (lf 68725718556701) (lf 68725718556701)) (node (lf 115457138711704186634616894) (lf 7674638252865355120666) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 10671579279) (lf 1144008872681259052) (lf 10671579279) (lf 10671579279)) (node (lf 4362592315) (lf 8412490009113151242280) (lf 4362592315) (lf 4362592315)) (node (lf 7584145509) (lf 1153057307581481030) (lf 7584145509) (lf 7584145509)) (node (lf 3293453) (lf 140752253354076) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1543577607) (lf 3195229) (lf 1543577607) (lf 1543577607)) (node (lf 33538393350157) (lf 131950724382816) (lf 33538393350157) (lf 33538393350157)) (node (lf 1794255) (lf 9371810775139363586092) (lf 1794255) (lf 1794255)) (node (lf 62129722499121) (lf 7674485122781442850828) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10403111059) (lf 13087752250) (lf 10403111059) (lf 10403111059)) (node (lf 483379) (lf 95669054717996) (lf 483379) (lf 483379)) (node (lf 14832803989) (lf 1144046255204073568) (lf 14832803989) (lf 14832803989)) (node (lf 2056315) (lf 114358739402766) (lf 2056315) (lf 2056315))) (node (node (lf 10404369013426501148690) (lf 1134993976845107230) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 1126004373065261234) (lf 9371657643955939688476) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 69825498701915) (lf 846775146571595802) (lf 69825498701915) (lf 69825498701915)) (node (lf 70927023808577) (lf 8707800036183045177370) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 12953297049) (lf 1026927929504596020) (lf 12953297049) (lf 12953297049)) (node (lf 12819226783) (lf 9297942731852075089960) (lf 12819226783) (lf 12819226783)) (node (lf 8121098313) (lf 140749501890670) (lf 8121098313) (lf 8121098313)) (node (lf 3522841) (lf 999907976310145094) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1122313) (lf 3309929) (lf 1122313) (lf 1122313)) (node (lf 1062952877965025420) (lf 1135032463510175844) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1695823) (lf 8486367060699206123566) (lf 1695823) (lf 1695823)) (node (lf 111830139851395718072385586) (lf 6936768482219049484300) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 117110136316053) (lf 16644137080) (lf 117110136316053) (lf 117110136316053)) (node (lf 516153) (lf 139649654702126) (lf 516153) (lf 516153)) (node (lf 14430052505) (lf 806221308240166920) (lf 14430052505) (lf 14430052505)) (node (lf 68727732019293) (lf 1152999578523254798) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 51129237020685) (lf 1026913080728641576) (lf 51129237020685) (lf 51129237020685)) (node (lf 35738221977629) (lf 9150359765465805717532) (lf 35738221977629) (lf 35738221977629)) (node (lf 9371950412022486253726) (lf 98418102747184) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 141304359002353) (lf 8707755012281399296048) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 10773348927599370633220) (lf 900825487919087680) (lf 10773348927599370633220) (lf 10773348927599370633220)) (node (lf 12953559217) (lf 8412616109902717845544) (lf 12953559217) (lf 12953559217)) (node (lf 16846266603) (lf 7305577260705321746440) (lf 16846266603) (lf 16846266603)) (lf 3260715)))) (node (node (node (node (lf 1138821) (lf 3350935) (lf 1138821) (lf 1138821)) (node (lf 101716705222793) (lf 1026930675532202056) (lf 101716705222793) (lf 101716705222793)) (node (lf 127008023060679) (lf 9371981909726180720680) (lf 127008023060679) (lf 127008023060679)) (node (lf 8855504637150434525356) (lf 103363220307976) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1155085) (lf 3506553) (lf 1155085) (lf 1155085)) (node (lf 26941189365801) (lf 1144052856904466556) (lf 26941189365801) (lf 26941189365801)) (node (lf 12396716473473078771784) (lf 8855337980866691924032) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 8389566565) (lf 7674737324360576057356) (lf 8389566565) (lf 8389566565))) (node (node (lf 13745439023113) (lf 1035911486507892760) (lf 13745439023113) (lf 13745439023113)) (node (lf 4362543157) (lf 139652339056726) (lf 4362543157) (lf 4362543157)) (node (lf 14832853147) (lf 9396215820) (lf 14832853147) (lf 14832853147)) (node (lf 139104664527037) (lf 7674737328758622568468) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 121506572181645) (lf 94564442988588) (lf 121506572181645) (lf 121506572181645)) (node (lf 139101174472877) (lf 1144000075715575836) (lf 139101174472877) (lf 139101174472877)) (node (lf 15839568098) (lf 974958) (lf 15839568098) (lf 15839568098)) (node (lf 3514795) (lf 122059079008326) (lf 3514795) (lf 3514795)))) (node (node (node (lf 872488965) (lf 3293515) (lf 872488965) (lf 872488965)) (node (lf 4094042157) (lf 117657073090646) (lf 4094042157) (lf 4094042157)) (node (lf 745551) (lf 7822230229749414133804) (lf 745551) (lf 745551)) (node (lf 62129856946225) (lf 8707800026287440527368) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 783713206178758790) (lf 10469531676) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 132504104607919) (lf 94569274638376) (lf 132504104607919) (lf 132504104607919)) (node (lf 14430150867) (lf 8855473093253559795784) (lf 14430150867) (lf 14430150867)) (node (lf 974951) (lf 7674539167076483022862) (lf 974951) (lf 974951))) (node (node (lf 1253513) (lf 107212853477404) (lf 1253513) (lf 1253513)) (node (lf 16711622825) (lf 139654620758136) (lf 16711622825) (lf 16711622825)) (node (lf 12839492372788973043740) (lf 9530433550) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 1153061709118619870) (lf 108861986488346) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 14966579351) (lf 107214061436974) (lf 14966579351) (lf 14966579351)) (node (lf 4228341807) (lf 9297933724652820332584) (lf 4228341807) (lf 4228341807)) (node (lf 8121098343) (lf 114361222676560) (lf 8121098343) (lf 8121098343)) (node (lf 3244303) (lf 15838593132) (lf 3244303) (lf 3244303)))) (node (node (node (lf 2617368583) (lf 3162463) (lf 2617368583) (lf 2617368583)) (node (lf 7315365933) (lf 136352529055840) (lf 7315365933) (lf 7315365933)) (node (lf 1925315) (lf 1035922479141093420) (lf 1925315) (lf 1925315)) (node (lf 70926083956785) (lf 81373255860236) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 29138736029715) (lf 13423370312) (lf 29138736029715) (lf 29138736029715)) (node (lf 1466531) (lf 109962706092076) (lf 1466531) (lf 1466531)) (node (lf 52232641470535) (lf 8855473108646722584676) (lf 52232641470535) (lf 52232641470535)) (node (lf 8255135803) (lf 9530359822) (lf 8255135803) (lf 8255135803))) (node (node (lf 8043492070650799079562) (lf 878296496611885096) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1548349) (lf 8412471988117571960860) (lf 1548349) (lf 1548349)) (node (lf 69825364418591) (lf 16577151002) (lf 69825364418591) (lf 69825364418591)) (node (lf 70926889590897) (lf 1062934181837635610) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 12886196380) (lf 1135006071473012788) (lf 12886196380) (lf 12886196380)) (node (lf 35738222010417) (lf 8412526037910170271784) (lf 35738222010417) (lf 35738222010417)) (node (lf 13282196226605658701864) (lf 6493884492663606050824) (lf 13282196226605658701864) (lf 13282196226605658701864)) (node (lf 3277083) (lf 990906274613526608) (lf 3277083) (lf 3277083)))) (node (node (node (lf 9740205143286557491204) (lf 3309933) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 7449485359) (lf 1117019164512288870) (lf 7449485359) (lf 7449485359)) (node (lf 5436465167) (lf 9150485876150976970798) (lf 5436465167) (lf 5436465167)) (node (lf 2007251) (lf 8117360102938608271372) (lf 2007251) (lf 2007251))) (node (node (lf 7822122132367603810436) (lf 17046790270) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1515699) (lf 125356405981236) (lf 1515699) (lf 1515699)) (node (lf 16711852185) (lf 806229004821676040) (lf 16711852185) (lf 16711852185)) (node (lf 68726792364093) (lf 7674539170375017906196) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10537361549) (lf 1080971124227833896) (lf 10537361549) (lf 10537361549)) (node (lf 68723839311901) (lf 7084360458003596869660) (lf 68723839311901) (lf 68723839311901)) (node (lf 70925010313297) (lf 13289021510) (lf 70925010313297) (lf 70925010313297)) (node (lf 141304224751857) (lf 936845486898937904) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 11342766243) (lf 105562445185088) (lf 11342766243) (lf 11342766243)) (node (lf 141300197695665) (lf 954855486422417448) (lf 141300197695665) (lf 141300197695665)) (node (lf 68726792429613) (lf 8707529810309797806088) (lf 68726792429613) (lf 68726792429613)) (lf 3178801)))) (node (node (node (node (lf 1138823) (lf 3522881) (lf 1138823) (lf 1138823)) (node (lf 101166412513416) (lf 1117002671837872200) (lf 101166412513416) (lf 101166412513416)) (node (lf 8486466154191170060422) (lf 9298275998224501112872) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 62129856929895) (lf 114358336749576) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1206988891270258692) (lf 3375485) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 62126769446959) (lf 95667980976156) (lf 62126769446959) (lf 62126769446959)) (node (lf 1513271053890756680) (lf 1144019866924875840) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 7852433461) (lf 9445624755439914237964) (lf 7852433461) (lf 7852433461))) (node (node (lf 10330428896601853558792) (lf 1116999920173121560) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4362543145) (lf 16643981408) (lf 4362543145) (lf 4362543145)) (node (lf 16846119067) (lf 936847138179645452) (lf 16846119067) (lf 16846119067)) (node (lf 9445872513900345131196) (lf 8191291198819703324692) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1302559) (lf 1035922481624170540) (lf 1302559) (lf 1302559)) (node (lf 139100905971869) (lf 9372062967922403770396) (lf 139100905971869) (lf 139100905971869)) (node (lf 1892455) (lf 936857586157355078) (lf 1892455) (lf 1892455)) (node (lf 3211529) (lf 120960238452816) (lf 3211529) (lf 3211529)))) (node (node (node (lf 106501) (lf 3244369) (lf 106501) (lf 106501)) (node (lf 368653) (lf 1035945575126450262) (lf 368653) (lf 368653)) (node (lf 876635) (lf 9297969755648862617644) (lf 876635) (lf 876635)) (node (lf 70926084202577) (lf 990866692194926600) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 7600842271574514024582) (lf 13087604776) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 132504104607913) (lf 117659019165736) (lf 132504104607913) (lf 132504104607913)) (node (lf 8043744303020015894674) (lf 9372026963314640552008) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2023655) (lf 7305703364793423233038) (lf 2023655) (lf 2023655))) (node (node (lf 32437673631771) (lf 1135014318951071772) (lf 32437673631771) (lf 32437673631771)) (node (lf 4094124059) (lf 7084324427007554584600) (lf 4094124059) (lf 4094124059)) (node (lf 1135028616763703500) (lf 98415821045774) (lf 1135028616763703500) (lf 1135028616763703500)) (node (lf 1148555360443547838) (lf 129752707727386) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 87421577519247) (lf 1144009971319988270) (lf 87421577519247) (lf 87421577519247)) (node (lf 8523341855) (lf 7084333443002902364200) (lf 8523341855) (lf 8523341855)) (node (lf 8121016361) (lf 1153057308252569680) (lf 8121016361) (lf 8121016361)) (node (lf 3178773) (lf 8191291226307494019142) (lf 3178773) (lf 3178773)))) (node (node (node (lf 11208302727) (lf 3342687) (lf 11208302727) (lf 11208302727)) (node (lf 130304812916909) (lf 139647305891936) (lf 130304812916909) (lf 130304812916909)) (node (lf 8634058124478226382986) (lf 8486529189186280128556) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 141303419117745) (lf 666609718046916620) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 46732801187861) (lf 786499) (lf 46732801187861) (lf 46732801187861)) (node (lf 93091568025198314593337364) (lf 136350985551916) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14967038151) (lf 9298276031209849946212) (lf 14967038151) (lf 14967038151)) (node (lf 16980598971) (lf 8707754993589701623822) (lf 16980598971) (lf 16980598971))) (node (node (lf 1286173) (lf 864783496760524840) (lf 1286173) (lf 1286173)) (node (lf 68723839311931) (lf 6862963500321660567580) (lf 68723839311931) (lf 68723839311931)) (node (lf 105785658228184424395685918) (lf 999897533902471194) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 70926889394241) (lf 114361021104176) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 3557138473) (lf 864793392365174842) (lf 3557138473) (lf 3557138473)) (node (lf 11806492703664705601584) (lf 8855274917277769089064) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 7449976939) (lf 8190984947447971807240) (lf 7449976939) (lf 7449976939)) (node (lf 3178789) (lf 9445732879214366670928) (lf 3178789) (lf 3178789)))) (node (node (node (lf 9740205152083657170948) (lf 3260783) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 7449600047) (lf 1144040762276560998) (lf 7449600047) (lf 7449600047)) (node (lf 7449862223) (lf 8486529190285791756334) (lf 7449862223) (lf 7449862223)) (node (lf 2023603) (lf 103363488743436) (lf 2023603) (lf 2023603))) (node (node (lf 7822230220957885309060) (lf 774702708119928856) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 2023609) (lf 131953878499386) (lf 2023609) (lf 2023609)) (node (lf 136353804877976) (lf 891811141637423112) (lf 136353804877976) (lf 136353804877976)) (node (lf 141304224768221) (lf 7674638249566820237332) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 103914386186389) (lf 1144006673658003496) (lf 103914386186389) (lf 103914386186389)) (node (lf 68723570745373) (lf 9297996768450533867548) (lf 68723570745373) (lf 68723570745373)) (node (lf 1585337444088905808) (lf 13959618640) (lf 1585337444088905808) (lf 1585337444088905808)) (node (lf 1157564759124410608) (lf 999895881682239536) (lf 1157564759124410608) (lf 1157564759124410608))) (node (node (lf 11745419427) (lf 1035933476740448320) (lf 11745419427) (lf 11745419427)) (node (lf 581699) (lf 1080956277062631464) (lf 581699) (lf 581699)) (node (lf 13429788193594314358828) (lf 6936669400828223897608) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3375413))))) (node (node (node (node (node (lf 155653) (lf 3408183) (lf 155653) (lf 155653)) (node (lf 3288670217) (lf 1116999922857476160) (lf 3288670217) (lf 3288670217)) (node (lf 1859779) (lf 8855464068462118993960) (lf 1859779) (lf 1859779)) (node (lf 139104396091621) (lf 96766150443016) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 900812293645844612) (lf 3391859) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 855780697969049742) (lf 1144046256076603504) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14027448463) (lf 7084387492795500675124) (lf 14027448463) (lf 14027448463)) (node (lf 1859763) (lf 108861046964236) (lf 1859763) (lf 1859763))) (node (node (lf 14429659287) (lf 878304192119652376) (lf 14429659287) (lf 14429659287)) (node (lf 1564823) (lf 138551351017536) (lf 1564823) (lf 1564823)) (node (lf 6241869907) (lf 1153019920025387016) (lf 6241869907) (lf 6241869907)) (node (lf 141304224719085) (lf 108861583835156) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10537312397) (lf 878304193461829676) (lf 10537312397) (lf 10537312397)) (node (lf 139101174472891) (lf 9371810766343270563868) (lf 139101174472891) (lf 139101174472891)) (node (lf 1876069) (lf 14899634270) (lf 1876069) (lf 1876069)) (node (lf 3162371) (lf 129754989428796) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1335435) (lf 3260743) (lf 1335435) (lf 1335435)) (node (lf 7181131823) (lf 1026937272601968724) (lf 7181131823) (lf 7181131823)) (node (lf 4899528713) (lf 8412499018511429255212) (lf 4899528713) (lf 4899528713)) (node (lf 110620845065368920025317422) (lf 140746616209416) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 7527046286980775231620) (lf 3383707) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11216124826914795126824) (lf 125354795368476) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 1080978823360118984) (lf 9298276011418640646208) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 16980549861) (lf 9445669791436188024844) (lf 16980549861) (lf 16980549861))) (node (node (lf 10268893321) (lf 774704907143184412) (lf 10268893321) (lf 10268893321)) (node (lf 12953526453) (lf 136354743648356) (lf 12953526453) (lf 12953526453)) (node (lf 68725987057749) (lf 1062947927746248716) (lf 68725987057749) (lf 68725987057749)) (node (lf 2089087) (lf 999880488519450644) (lf 2089087) (lf 2089087))) (node (node (lf 52231030431759) (lf 1116999921515298860) (lf 52231030431759) (lf 52231030431759)) (node (lf 9298023808194401632412) (lf 7084324435803647606824) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1108012517094375590) (lf 1112518863621029958) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3195149) (lf 122060555403356) (lf 3195149) (lf 3195149)))) (node (node (node (lf 81373256810629) (lf 3391829) (lf 81373256810629) (lf 81373256810629)) (node (lf 4094042157) (lf 125357412614240) (lf 4094042157) (lf 4094042157)) (node (lf 1925325) (lf 8412580083304722071596) (lf 1925325) (lf 1925325)) (node (lf 7584194609) (lf 6493893502061884063756) (lf 7584194609) (lf 7584194609))) (node (node (lf 10134659219) (lf 12080734260) (lf 10134659219) (lf 10134659219)) (node (lf 1080969475564880040) (lf 136350717116456) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 14832804051) (lf 1080990361923141728) (lf 14832804051) (lf 14832804051)) (node (lf 16712114361) (lf 7305757407988951777294) (lf 16712114361) (lf 16712114361))) (node (node (lf 10404368998033204142098) (lf 954849991749959710) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 105016045559963) (lf 6346391615862070296604) (lf 105016045559963) (lf 105016045559963)) (node (lf 1135028616360984732) (lf 936847138716516372) (lf 1135028616360984732) (lf 1135028616360984732)) (node (lf 70927023841345) (lf 8707755000186771390490) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 10671595673) (lf 98965375418420) (lf 10671595673) (lf 10671595673)) (node (lf 12819325103) (lf 8486285992607378423848) (lf 12819325103) (lf 12819325103)) (node (lf 8121000009) (lf 135805524623468) (lf 8121000009) (lf 8121000009)) (node (lf 3408153) (lf 8707854103567829532742) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13355901063) (lf 3539297) (lf 13355901063) (lf 13355901063)) (node (lf 129754184654988) (lf 1080989267981631588) (lf 129754184654988) (lf 129754184654988)) (node (lf 14832738445) (lf 9372062976718496792620) (lf 14832738445) (lf 14832738445)) (node (lf 140753663295664) (lf 7674539165976971395084) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 117108525670547) (lf 16107266160) (lf 117108525670547) (lf 117108525670547)) (node (lf 9002857885867424759956) (lf 126455514972206) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16711868629) (lf 9372063014101892137072) (lf 16711868629) (lf 16711868629)) (node (lf 16846119099) (lf 936826795201265678) (lf 16846119099) (lf 16846119099))) (node (node (lf 51129237069837) (lf 92368305651752) (lf 51129237069837) (lf 51129237069837)) (node (lf 68723570860077) (lf 8412490002516081475612) (lf 68723570860077) (lf 68723570860077)) (node (lf 1144036915530088606) (lf 16577331248) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 116061638510497148659695712) (lf 140749300564016) (lf 116061638510497148659695712) (lf 116061638510497148659695712))) (node (node (lf 1315106070263595048) (lf 1080971125435793466) (lf 1315106070263595048) (lf 1315106070263595048)) (node (lf 141300197744817) (lf 9371810772940340330536) (lf 141300197744817) (lf 141300197744817)) (node (lf 876643) (lf 5682263782215928414216) (lf 876643) (lf 876643)) (node (lf 3162411) (lf 1062970465721352284) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 548883) (lf 3522875) (lf 548883) (lf 548883)) (node (lf 3825606697) (lf 1144021520621748288) (lf 3825606697) (lf 3825606697)) (node (lf 98530627489893313900199942) (lf 8855473075661373751336) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 139104127590573) (lf 8191147077034557440008) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1155211) (lf 3408249) (lf 1155211) (lf 1155211)) (node (lf 855780697969049742) (lf 1144050654123114616) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 999913480378695822) (lf 9372026952319524274228) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 8389599349) (lf 129751768203276) (lf 8389599349) (lf 8389599349))) (node (node (lf 14429642887) (lf 107212585041944) (lf 14429642887) (lf 14429642887)) (node (lf 2023575) (lf 131954818023496) (lf 2023575) (lf 2023575)) (node (lf 14967087323) (lf 846775145632071692) (lf 14967087323) (lf 14967087323)) (node (lf 141304224653501) (lf 129752305074196) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 14832345229) (lf 900814488306475052) (lf 14832345229) (lf 14832345229)) (node (lf 106115557138605) (lf 9371909845535072895004) (lf 106115557138605) (lf 106115557138605)) (node (lf 7852630117) (lf 16577822828) (lf 7852630117) (lf 7852630117)) (node (lf 3318163) (lf 990895279497248828) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597603) (lf 3195211) (lf 1597603) (lf 1597603)) (node (lf 163834346553388) (lf 1135023667417153620) (lf 163834346553388) (lf 163834346553388)) (node (lf 13490512009) (lf 6862999537914772619308) (lf 13490512009) (lf 13490512009)) (node (lf 7584211053) (lf 891787500392595464) (lf 7584211053) (lf 7584211053))) (node (node (lf 1216014783430647814) (lf 3211649) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 132503030849709) (lf 117658348077086) (lf 132503030849709) (lf 132503030849709)) (node (lf 5839167571) (lf 8855464086054305038408) (lf 5839167571) (lf 5839167571)) (node (lf 16443416757) (lf 8707529813608332689422) (lf 16443416757) (lf 16443416757))) (node (node (lf 1253525) (lf 878304192388087836) (lf 1253525) (lf 1253525)) (node (lf 12953526441) (lf 138554572243056) (lf 12953526441) (lf 12953526441)) (node (lf 12839492374438441861204) (lf 806241099852414990) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 141304358985951) (lf 8117360110635189665818) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 12819095707) (lf 1144021519279570988) (lf 12819095707) (lf 12819095707)) (node (lf 4362592303) (lf 8486276985408123666472) (lf 4362592303) (lf 4362592303)) (node (lf 8121016421) (lf 999913478498795600) (lf 8121016421) (lf 8121016421)) (node (lf 3326221) (lf 129757271130206) (lf 3326221) (lf 3326221)))) (node (node (node (lf 2617319431) (lf 3277149) (lf 2617319431) (lf 2617319431)) (node (lf 59927477755949) (lf 131948912312387) (lf 59927477755949) (lf 59927477755949)) (node (lf 1925327) (lf 9298059827641410191404) (lf 1925327) (lf 1925327)) (node (lf 8657969233) (lf 639588120282644492) (lf 8657969233) (lf 8657969233))) (node (node (lf 14161240211) (lf 12886040640) (lf 14161240211) (lf 14161240211)) (node (lf 417811) (lf 98967589650476) (lf 417811) (lf 417811)) (node (lf 16443416725) (lf 1135043453861691488) (lf 16443416725) (lf 16443416725)) (node (lf 8523849851) (lf 120955809267726) (lf 8523849851) (lf 8523849851))) (node (node (lf 102815008792731) (lf 1144001176099864606) (lf 102815008792731) (lf 102815008792731)) (node (lf 9224227824150620029082) (lf 7084306414808068325404) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 69825498701911) (lf 10335182874) (lf 69825498701911) (lf 69825498701911)) (node (lf 70927023743073) (lf 936833392271032346) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 105563720745112) (lf 1080962875944468532) (lf 105563720745112) (lf 105563720745112)) (node (lf 17114325167) (lf 9371729708147047514152) (lf 17114325167) (lf 17114325167)) (node (lf 8121098281) (lf 140754065293422) (lf 8121098281) (lf 8121098281)) (node (lf 3162395) (lf 1062958371093446726) (lf 3162395) (lf 3162395)))) (node (node (node (lf 22541666164743) (lf 3178861) (lf 22541666164743) (lf 22541666164743)) (node (lf 1433647) (lf 1144039659006836836) (lf 1433647) (lf 1433647)) (node (lf 5436465223) (lf 8855301942174068244526) (lf 5436465223) (lf 5436465223)) (node (lf 2023669) (lf 96766418878476) (lf 2023669) (lf 2023669))) (node (node (lf 117108525670533) (lf 16644595832) (lf 117108525670533) (lf 117108525670533)) (node (lf 466967) (lf 102266661453876) (lf 466967) (lf 466967)) (node (lf 16711868569) (lf 1112466082901360648) (lf 16711868569) (lf 16711868569)) (node (lf 70926889492573) (lf 6936669407425293664276) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 51131384569877) (lf 1026927928699289640) (lf 51131384569877) (lf 51131384569877)) (node (lf 68723839311925) (lf 9297933718055750565916) (lf 68723839311925) (lf 68723839311925)) (node (lf 53332690051153) (lf 12617932860) (lf 53332690051153) (lf 53332690051153)) (node (lf 141304359002305) (lf 8117504237917893689392) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 3154452519) (lf 954868683447631936) (lf 3154452519) (lf 3154452519)) (node (lf 141300197728433) (lf 8486403086197690269736) (lf 141300197728433) (lf 141300197728433)) (node (lf 137454793089250) (lf 7674512142180183867400) (lf 137454793089250) (lf 137454793089250)) (lf 3309867)))) (node (node (node (node (lf 1204357) (lf 3375425) (lf 1204357) (lf 1204357)) (node (lf 828759099802173576) (lf 1035937874786959432) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 8486466157489772093634) (lf 9150666016837537234984) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 9298240007368015970476) (lf 7305757404690416893960) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 147336437276676) (lf 3539321) (lf 147336437276676) (lf 147336437276676)) (node (lf 35737416622125) (lf 131951596797976) (lf 35737416622125) (lf 35737416622125)) (node (lf 1513262256791076936) (lf 1026926274868412480) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 8389566549) (lf 8117459182130410602508) (lf 8389566549) (lf 8389566549))) (node (node (lf 31337759285257) (lf 1035935126880305176) (lf 31337759285257) (lf 31337759285257)) (node (lf 3825639465) (lf 15301640288) (lf 3825639465) (lf 3825639465)) (node (lf 14967070931) (lf 16577036300) (lf 14967070931) (lf 14967070931)) (node (lf 139104664395965) (lf 8117459186528457113620) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 121508719730837) (lf 107213927219244) (lf 121508719730837) (lf 121508719730837)) (node (lf 139101174472861) (lf 8855473069064303984668) (lf 139101174472861) (lf 139101174472861)) (node (lf 16376439010) (lf 2023534) (lf 16376439010) (lf 16376439010)) (node (lf 3547567) (lf 129755660517446) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1409359877) (lf 3342667) (lf 1409359877) (lf 1409359877)) (node (lf 3288702989) (lf 1026938372113596502) (lf 3288702989) (lf 3288702989)) (node (lf 876623) (lf 810742497369554988) (lf 876623) (lf 876623)) (node (lf 8657969263) (lf 936823496666382344) (lf 8657969263) (lf 8657969263))) (node (node (lf 927828394254614662) (lf 13087506460) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 106114751766697) (lf 95668786282536) (lf 106114751766697) (lf 106114751766697)) (node (lf 14698586323) (lf 9150620998433449492552) (lf 14698586323) (lf 14698586323)) (node (lf 974935) (lf 693632415322816526) (lf 974935) (lf 974935))) (node (node (lf 1515673) (lf 1080949681804935196) (lf 1515673) (lf 1515673)) (node (lf 16711622809) (lf 139654889193596) (lf 16711622809) (lf 16711622809)) (node (lf 121510733455517) (lf 16577052686) (lf 121510733455517) (lf 121510733455517)) (node (lf 1153061709118619838) (lf 114359544709146) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 12819095695) (lf 1026916381881040942) (lf 12819095695) (lf 12819095695)) (node (lf 8523341883) (lf 9371720700947792756776) (lf 8523341883) (lf 8523341883)) (node (lf 7584145481) (lf 114357196144720) (lf 7584145481) (lf 7584145481)) (node (lf 3260687) (lf 140753327095916) (lf 3260687) (lf 3260687)))) (node (node (node (lf 4764852231) (lf 3211615) (lf 4764852231) (lf 4764852231)) (node (lf 7315234829) (lf 138547794247776) (lf 7315234829) (lf 7315234829)) (node (lf 1925339) (lf 1080958476085887020) (lf 1925339) (lf 1925339)) (node (lf 141303419347153) (lf 7305577262904345001996) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 29139004497941) (lf 14228676692) (lf 29139004497941) (lf 29139004497941)) (node (lf 1466515) (lf 11543511084) (lf 1466515) (lf 1466515)) (node (lf 12618104422856248672278) (lf 9150621013826612281444) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 17114833147) (lf 140747018862606) (lf 17114833147) (lf 17114833147))) (node (node (lf 8043618172539944263818) (lf 810740301231980584) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 35738222026805) (lf 8855193845887406506012) (lf 35738222026805) (lf 35738222026805)) (node (lf 105785658228184424664186958) (lf 891811142845382682) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 70926889590881) (lf 103365904662576) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 12886196376) (lf 1135014320561684532) (lf 12886196376) (lf 12886196376)) (node (lf 70922862567473) (lf 8855247895680004816936) (lf 70922862567473) (lf 70922862567473)) (node (lf 13282160192310947151912) (lf 6936606350433440595976) (lf 13282160192310947151912) (lf 13282160192310947151912)) (node (lf 3293467) (lf 9445723872015111913552) (lf 3293467) (lf 3293467)))) (node (node (node (lf 9740205152082650513412) (lf 3342701) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 26941189316623) (lf 1135033559263707238) (lf 26941189316623) (lf 26941189316623)) (node (lf 6375989319) (lf 1035923578652721198) (lf 6375989319) (lf 6375989319)) (node (lf 2007219) (lf 8191147079233580695564) (lf 2007219) (lf 2007219))) (node (node (lf 7822230220957885309074) (lf 17047249022) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1564857) (lf 131953475846196) (lf 1564857) (lf 1564857)) (node (lf 16711753881) (lf 846775145363636232) (lf 16711753881) (lf 16711753881)) (node (lf 114852675792889672658419772) (lf 8117261028144852451348) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 12684861595) (lf 1116999921246863400) (lf 12684861595) (lf 12684861595)) (node (lf 33538661785629) (lf 8855247889082935050268) (lf 33538661785629) (lf 33538661785629)) (node (lf 1585320401457348688) (lf 16577511494) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 141304224751809) (lf 8191345257408394657840) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 11745435815) (lf 107215269396544) (lf 11745435815) (lf 11745435815)) (node (lf 17248559289) (lf 9298113868637915480104) (lf 17248559289) (lf 17248559289)) (node (lf 13429734148749317144620) (lf 666607519023661064) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3211569)))) (node (node (node (node (lf 1204359) (lf 3547567) (lf 1204359) (lf 1204359)) (node (lf 828759099802173576) (lf 1135017066589290568) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 8486466157489704943750) (lf 9372062974519473537064) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 69826572574823) (lf 120955406614536) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 774704907278172292) (lf 3391869) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 35737416605737) (lf 98966515908636) (lf 35737416605737) (lf 35737416605737)) (node (lf 132505178595529) (lf 9298185939426093072448) (lf 132505178595529) (lf 132505178595529)) (node (lf 16980582645) (lf 8117504218126684389388) (lf 16980582645) (lf 16980582645))) (node (node (lf 1261038683667218440) (lf 1134990678310223896) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 4362543129) (lf 16912449632) (lf 4362543129) (lf 4362543129)) (node (lf 9224371956933029675162) (lf 1112503466565697548) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9445872513900345000124) (lf 8707800032884510294036) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 17044242358287) (lf 1035935128222482476) (lf 17044242358287) (lf 17044242358287)) (node (lf 139100905906333) (lf 7379454321087469649950) (lf 139100905906333) (lf 139100905906333)) (node (lf 7449927751) (lf 936857582130823238) (lf 7449927751) (lf 7449927751)) (node (lf 3227913) (lf 122059750096976) (lf 3227913) (lf 3227913)))) (node (node (node (lf 172037) (lf 3260753) (lf 172037) (lf 172037)) (node (lf 892973) (lf 1117010368419266646) (lf 892973) (lf 892973)) (node (lf 1486246157188972610) (lf 7084387488397454164012) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 70926084202545) (lf 9445723832432693313544) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 1543675923) (lf 11543863340) (lf 1543675923) (lf 1543675923)) (node (lf 864788446912544936) (lf 11275075624) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1744981) (lf 1080989262411497568) (lf 1744981) (lf 1744981)) (node (lf 2023639) (lf 7674638246268285353998) (lf 2023639) (lf 2023639))) (node (node (lf 50031738724379) (lf 1144000076588236828) (lf 50031738724379) (lf 50031738724379)) (node (lf 8254890043) (lf 774702705234247704) (lf 8254890043) (lf 8254890043)) (node (lf 995415378645057692) (lf 1153019920428040206) (lf 995415378645057692) (lf 995415378645057692)) (node (lf 2105473) (lf 10335666202) (lf 2105473) (lf 2105473))) (node (node (lf 105014032031887) (lf 864790093830291508) (lf 105014032031887) (lf 105014032031887)) (node (lf 12953575611) (lf 7379481348182792060968) (lf 12953575611) (lf 12953575611)) (node (lf 6912811049) (lf 120958292443228) (lf 6912811049) (lf 6912811049)) (node (lf 3195157) (lf 8707800060372300988486) (lf 3195157) (lf 3195157)))) (node (node (node (lf 13355786375) (lf 3375457) (lf 13355786375) (lf 13355786375)) (node (lf 130304007577741) (lf 139646433230915) (lf 130304007577741) (lf 130304007577741)) (node (lf 14832771277) (lf 9150611975841031946284) (lf 14832771277) (lf 14832771277)) (node (lf 140753663525072) (lf 6493947545257412608012) (lf 140753663525072) (lf 140753663525072))) (node (node (lf 83417800140907063963435012) (lf 1597536) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 103916265447573) (lf 138550008840236) (lf 103916265447573) (lf 103916265447573)) (node (lf 14967038103) (lf 9372063007504822370404) (lf 14967038103) (lf 14967038103)) (node (lf 17114816747) (lf 891790798927478798) (lf 17114816747) (lf 17114816747))) (node (node (lf 15944730714125) (lf 878307491728326696) (lf 15944730714125) (lf 15944730714125)) (node (lf 33539064504365) (lf 7084324429206577840156) (lf 33539064504365) (lf 33539064504365)) (node (lf 105785658223678075989245982) (lf 98416626352154) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 70926621089889) (lf 120958090969136) (lf 70926621089889) (lf 70926621089889))) (node (node (lf 6778363945) (lf 900822189384204346) (lf 6778363945) (lf 6778363945)) (node (lf 11806492703664705568816) (lf 9297996775047603634216) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 893035) (lf 630578722004631560) (lf 893035) (lf 893035)) (node (lf 3195173) (lf 1062963868651585616) (lf 3195173) (lf 3195173)))) (node (node (node (lf 110512261111941) (lf 3285391) (lf 110512261111941) (lf 110512261111941)) (node (lf 7449468943) (lf 1117024658312331376) (lf 7449468943) (lf 7449468943)) (node (lf 6375989263) (lf 9150611976940543574062) (lf 6375989263) (lf 6375989263)) (node (lf 2056419) (lf 7305757406889440149516) (lf 2056419) (lf 2056419))) (node (node (lf 2080579607) (lf 878296495538143256) (lf 2080579607) (lf 2080579607)) (node (lf 1564851) (lf 138550948364346) (lf 1564851) (lf 1564851)) (node (lf 136353804779672) (lf 936847137911209992) (lf 136353804779672) (lf 136353804779672)) (node (lf 141304224768189) (lf 8117360107336654782484) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 121506572230805) (lf 1144021519011135528) (lf 121506572230805) (lf 121506572230805)) (node (lf 95507501207548606221221916) (lf 864776896805077020) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 15504023779) (lf 16577593424) (lf 15504023779) (lf 15504023779)) (node (lf 1157564759124410560) (lf 108864268189756) (lf 1157564759124410560) (lf 1157564759124410560))) (node (node (lf 15503515811) (lf 1035935129564659776) (lf 15503515811) (lf 15503515811)) (node (lf 680003) (lf 1116985074618466344) (lf 680003) (lf 680003)) (node (lf 132507057873125) (lf 84671522357256) (lf 132507057873125) (lf 132507057873125)) (lf 3391797))))) (node (node (node (node (node (lf 548869) (lf 3424567) (lf 548869) (lf 548869)) (node (lf 401449) (lf 1135012668542779456) (lf 401449) (lf 401449)) (node (lf 1630279) (lf 9150611973642008690728) (lf 1630279) (lf 1630279)) (node (lf 132507057823917) (lf 7305703361494888349704) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 7379454317793297612932) (lf 3539315) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 104465417232550) (lf 1144046259834699888) (lf 104465417232550) (lf 104465417232550)) (node (lf 14966972615) (lf 864790090944610356) (lf 14966972615) (lf 14966972615)) (node (lf 1728691) (lf 114358605185036) (lf 1728691) (lf 1728691))) (node (node (lf 10671546515) (lf 864774700667502616) (lf 10671546515) (lf 10671546515)) (node (lf 2023615) (lf 139650862661696) (lf 2023615) (lf 2023615)) (node (lf 6241869851) (lf 806229005090111500) (lf 6241869851) (lf 6241869851)) (node (lf 141304224719069) (lf 114359142055956) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 12684861589) (lf 864785695783780396) (lf 12684861589) (lf 12684861589)) (node (lf 103916399599773) (lf 8855392004271011168284) (lf 103916399599773) (lf 103916399599773)) (node (lf 7315693667) (lf 14899142750) (lf 7315693667) (lf 7315693667)) (node (lf 3195139) (lf 12617367612) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1597579) (lf 3293511) (lf 1597579) (lf 1597579)) (node (lf 163831125229612) (lf 1035944471856726100) (lf 163831125229612) (lf 163831125229612)) (node (lf 5436416009) (lf 8486285994806401679404) (lf 5436416009) (lf 5436416009)) (node (lf 110621361578709332567638062) (lf 7674737322161552801800) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1171471) (lf 3441023) (lf 1171471) (lf 1171471)) (node (lf 11216124835161333678124) (lf 131951865233436) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 131955422773452) (lf 9372062987713613070400) (lf 131955422773452) (lf 131955422773452)) (node (lf 16980549845) (lf 999876090472939532) (lf 16980549845) (lf 16980549845))) (node (node (lf 1253527) (lf 774704902311346204) (lf 1253527) (lf 1253527)) (node (lf 12416622761) (lf 131956831289446) (lf 12416622761) (lf 12416622761)) (node (lf 53332555767837) (lf 98415686828044) (lf 53332555767837) (lf 53332555767837)) (node (lf 70927023726687) (lf 1062930883302752276) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 10551960982613777367054) (lf 1135001673426501676) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 9298010295745849426076) (lf 7379472340983537303592) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 135255433986214) (lf 108863664537670) (lf 135255433986214) (lf 135255433986214)) (node (lf 3244301) (lf 129757136912476) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1105927) (lf 3359063) (lf 1105927) (lf 1105927)) (node (lf 3288702989) (lf 126453166162016) (lf 3288702989) (lf 3288702989)) (node (lf 1679499) (lf 9150449846254446313516) (lf 1679499) (lf 1679499)) (node (lf 70926084186193) (lf 78074720927756) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 10403094675) (lf 13087703092) (lf 10403094675) (lf 10403094675)) (node (lf 1080969475564863656) (lf 138549740404776) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 121510330785941) (lf 1144040757645852768) (lf 121510330785941) (lf 121510330785941)) (node (lf 17249018041) (lf 846754802653691918) (lf 17249018041) (lf 17249018041))) (node (node (lf 10404369013426501156891) (lf 86870747512862) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 138001394393243) (lf 7895918118056491204636) (lf 138001394393243) (lf 138001394393243)) (node (lf 1826911) (lf 1112503467102568468) (lf 1826911) (lf 1826911)) (node (lf 70927023808625) (lf 8117504225823265783834) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 12953313437) (lf 107214464090164) (lf 12953313437) (lf 12953313437)) (node (lf 12819325087) (lf 8855220874082240544808) (lf 12819325087) (lf 12819325087)) (node (lf 8120999977) (lf 1153051258992459884) (lf 8120999977) (lf 8120999977)) (node (lf 3424537) (lf 990900777055387718) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13356032135) (lf 3178857) (lf 13356032135) (lf 13356032135)) (node (lf 1062952877965025420) (lf 1117018065000661092) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 15906480269) (lf 9372080991117006307372) (lf 15906480269) (lf 15906480269)) (node (lf 1153054011597390000) (lf 8117261023746805940236) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 99516339658901) (lf 16107044931) (lf 99516339658901) (lf 99516339658901)) (node (lf 1098979476296319124) (lf 131953073193006) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 14430150809) (lf 9372081028500401651824) (lf 14430150809) (lf 14430150809)) (node (lf 9372081034554964132026) (lf 9445669792535699652622) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 51131384569883) (lf 107213658783784) (lf 51131384569883) (lf 51131384569883)) (node (lf 68723570860061) (lf 8486276978811053899804) (lf 68723570860061) (lf 68723570860061)) (node (lf 1144036915530023070) (lf 936847140595564592) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 116061638510497148122693696) (lf 7674737344151785357360) (lf 116061638510497148122693696) (lf 116061638510497148122693696))) (node (node (lf 1315106069726691332) (lf 1135009370007896122) (lf 1315106069726691332) (lf 1315106069726691332)) (node (lf 17248559295) (lf 7822320299542938452008) (lf 17248559295) (lf 17248559295)) (node (lf 1007723) (lf 6936642379230459625480) (lf 1007723) (lf 1007723)) (node (lf 3195179) (lf 1062971565232980062) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1161964988953313284) (lf 3178813) (lf 1161964988953313284) (lf 1161964988953313284)) (node (lf 3288670217) (lf 954873081494143048) (lf 3288670217) (lf 3288670217)) (node (lf 98531217785703672605851654) (lf 9150620980841263448104) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9298240007368016167116) (lf 8707655911099364409352) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1171595) (lf 3424633) (lf 1171595) (lf 1171595)) (node (lf 104465350049934) (lf 1144050657881211000) (lf 104465350049934) (lf 104465350049934)) (node (lf 1712209) (lf 8855337977568157040698) (lf 1712209) (lf 1712209)) (node (lf 8121131093) (lf 9396142092) (lf 8121131093) (lf 8121131093))) (node (node (lf 7895918115861830975622) (lf 1026904287253135384) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9076653869361316282518) (lf 131955623329876) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14832853203) (lf 9395658764) (lf 14832853203) (lf 14832853203)) (node (lf 141304224522429) (lf 9933013012) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 14832607389) (lf 963877534184423468) (lf 14832607389) (lf 14832607389)) (node (lf 139101174472885) (lf 1080949679992864796) (lf 139101174472885) (lf 139101174472885)) (node (lf 134156258156770) (lf 901171) (lf 134156258156770) (lf 134156258156770)) (node (lf 3326211) (lf 114362497499206) (lf 3326211) (lf 3326211)))) (node (node (node (lf 7158066364012550996100) (lf 3244363) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1417261) (lf 1144030862913814612) (lf 1417261) (lf 1417261)) (node (lf 14027399305) (lf 7084360466799689891884) (lf 14027399305) (lf 14027399305)) (node (lf 70926084202605) (lf 8117504215927661133832) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 1216014783430770703) (lf 13087473688) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 106114751783081) (lf 10603986974) (lf 106114751783081) (lf 106114751783081)) (node (lf 6107619411) (lf 9150611991234194735176) (lf 6107619411) (lf 6107619411)) (node (lf 991351) (lf 9445399576558056931342) (lf 991351) (lf 991351))) (node (node (lf 10268876937) (lf 85771235885084) (lf 10268876937) (lf 10268876937)) (node (lf 16711688377) (lf 139654083887216) (lf 16711688377) (lf 16711688377)) (node (lf 12839366271999406669852) (lf 9529876494) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 141304358985919) (lf 103364428267546) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 14966579355) (lf 963865987097739310) (lf 14966579355) (lf 14966579355)) (node (lf 4362592287) (lf 8855211866882985787432) (lf 4362592287) (lf 4362592287)) (node (lf 6913040457) (lf 1062963873282097232) (lf 6913040457) (lf 6913040457)) (node (lf 3162383) (lf 14899069022) (lf 3162383) (lf 3162383)))) (node (node (node (lf 4764803079) (lf 3293533) (lf 4764803079) (lf 4764803079)) (node (lf 59926672416781) (lf 131954482479200) (lf 59926672416781) (lf 59926672416781)) (node (lf 1695883) (lf 954857685445673004) (lf 1695883) (lf 1695883)) (node (lf 8657969201) (lf 5682263784414951669772) (lf 8657969201) (lf 8657969201))) (node (node (lf 7748434236364146507923) (lf 13087801408) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1482931) (lf 102266124582956) (lf 1482931) (lf 1482931)) (node (lf 1098999269653364884) (lf 1144050653250650208) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 8389615675) (lf 122055320911886) (lf 8389615675) (lf 8389615675))) (node (node (lf 120407194837147) (lf 1144021518340046878) (lf 120407194837147) (lf 120407194837147)) (node (lf 1126003273486450842) (lf 7822176177757792567324) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 53332690001951) (lf 12013748250) (lf 53332690001951) (lf 53332690001951)) (node (lf 70927023743041) (lf 9445669799132769419290) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 10604478616) (lf 1080971125033140276) (lf 10604478616) (lf 10604478616)) (node (lf 17114325151) (lf 6862999535715749363752) (lf 17114325151) (lf 17114325151)) (node (lf 7583899689) (lf 5460866824533992112136) (lf 7583899689) (lf 7583899689)) (node (lf 3195163) (lf 8191345275000580702288) (lf 3195163) (lf 3195163)))) (node (node (node (lf 40134926082057) (lf 3195245) (lf 40134926082057) (lf 40134926082057)) (node (lf 4228259887) (lf 1144039662764933220) (lf 4228259887) (lf 4228259887)) (node (lf 6376005711) (lf 8412616113201252728878) (lf 6376005711) (lf 6376005711)) (node (lf 2056437) (lf 7305703363693911605260) (lf 2056437) (lf 2056437))) (node (node (lf 117110136348821) (lf 16912572540) (lf 117110136348821) (lf 117110136348821)) (node (lf 516119) (lf 105565196386356) (lf 516119) (lf 516119)) (node (lf 16711852233) (lf 806222407751811080) (lf 16711852233) (lf 16711852233)) (node (lf 70926889492541) (lf 84672327663636) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 51131384569869) (lf 1035935127954047016) (lf 51131384569869) (lf 51131384569869)) (node (lf 35738221912093) (lf 8855220867485170778140) (lf 35738221912093) (lf 35738221912093)) (node (lf 70925010329693) (lf 16577429564) (lf 70925010329693) (lf 70925010329693)) (node (lf 141304358969585) (lf 8191291214212866113584) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 6912548903) (lf 954870336271843392) (lf 6912548903) (lf 6912548903)) (node (lf 17248559293) (lf 8855337967672552390696) (lf 17248559293) (lf 17248559293)) (node (lf 1941613) (lf 8117233999950018412552) (lf 1941613) (lf 1941613)) (lf 3326251)))) (node (node (node (node (lf 1335429) (lf 3408193) (lf 1335429) (lf 1335429)) (node (lf 101166882300070) (lf 1035937878545055816) (lf 101166882300070) (lf 101166882300070)) (node (lf 7896134315035445444742) (lf 9298239969427482083368) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9298226494919463764140) (lf 8117414143935113560072) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 147337511018500) (lf 3187075) (lf 147337511018500) (lf 147337511018500)) (node (lf 35737416622121) (lf 92369446043676) (lf 35737416622121) (lf 35737416622121)) (node (lf 1513271052884099144) (lf 1116998268757999680) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 8389566517) (lf 8191246158425383026700) (lf 8389566517) (lf 8389566517))) (node (node (lf 1261021641035644936) (lf 1080947482781679640) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 3825639449) (lf 15435874400) (lf 3825639449) (lf 3825639449)) (node (lf 16846151899) (lf 891811141905858572) (lf 16846151899) (lf 16846151899)) (node (lf 139104127525053) (lf 8707754996888236507156) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 121508719730829) (lf 1026915282369413164) (lf 121508719730829) (lf 121508719730829)) (node (lf 103915996946589) (lf 9298239962830412316700) (lf 103915996946589) (lf 103915996946589)) (node (lf 134156258156770) (lf 17181335680) (lf 134156258156770) (lf 134156258156770)) (node (lf 3383707) (lf 13288456262) (lf 3383707) (lf 3383707)))) (node (node (node (lf 73733) (lf 3178833) (lf 73733) (lf 73733)) (node (lf 7315267629) (lf 1026938375871692886) (lf 7315267629) (lf 7315267629)) (node (lf 745539) (lf 8486313016404165951532) (lf 745539) (lf 745539)) (node (lf 7584211025) (lf 9445669789237164769288) (lf 7584211025) (lf 7584211025))) (node (node (lf 927837190347636870) (lf 13087522846) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 132503030833321) (lf 98967321215016) (lf 132503030833321) (lf 132503030833321)) (node (lf 14698602707) (lf 9150666034429723279432) (lf 14698602707) (lf 14698602707)) (node (lf 2040055) (lf 9445426598155821203470) (lf 2040055) (lf 2040055))) (node (node (lf 12416393353) (lf 1116999920441557020) (lf 12416393353) (lf 12416393353)) (node (lf 9150449853405299277976) (lf 8855139800492854706200) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 139103053766813) (lf 936847138313863182) (lf 139103053766813) (lf 139103053766813)) (node (lf 9445881521099733975230) (lf 120956614574106) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 14966579343) (lf 1080971124630487086) (lf 14966579343) (lf 14966579343)) (node (lf 4228243487) (lf 6641611585233067819048) (lf 4228243487) (lf 4228243487)) (node (lf 7584145449) (lf 135803645575248) (lf 7584145449) (lf 7584145449)) (node (lf 3293455) (lf 17180917870) (lf 3293455) (lf 3293455)))) (node (node (node (lf 9597689991) (lf 3277151) (lf 9597689991) (lf 9597689991)) (node (lf 59927477723149) (lf 138546787385411) (lf 59927477723149) (lf 59927477723149)) (node (lf 1794187) (lf 1135001672419639340) (lf 1794187) (lf 1794187)) (node (lf 141303419347121) (lf 7674512144379207122956) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 46730922074117) (lf 14362894422) (lf 46730922074117) (lf 46730922074117)) (node (lf 1482805) (lf 125355869110316) (lf 1482805) (lf 1482805)) (node (lf 14967038163) (lf 9150666049822886068324) (lf 14967038163) (lf 14967038163)) (node (lf 16980599019) (lf 7674737325460087685134) (lf 16980599019) (lf 16980599019))) (node (node (lf 8043618171440365453450) (lf 878300894658461736) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 35738222026797) (lf 9297915703657241051164) (lf 35738222026797) (lf 35738222026797)) (node (lf 105784551419033653416149022) (lf 1112497969947000858) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 70926889590849) (lf 8707709976285125509168) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 12886179992) (lf 1144013270727770164) (lf 12886179992) (lf 12886179992)) (node (lf 96718788228421268288241712) (lf 9297969753449839362088) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 13282196226605658472488) (lf 76974940848136) (lf 13282196226605658472488) (lf 13282196226605658472488)) (node (lf 3326235) (lf 8707863116264642429008) (lf 3326235) (lf 3326235)))) (node (node (node (lf 79791760605869319544422404) (lf 3162479) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 61026184060943) (lf 1135033563021803622) (lf 61026184060943) (lf 61026184060943)) (node (lf 7449731143) (lf 1080959575597514798) (lf 7449731143) (lf 7449731143)) (node (lf 2056439) (lf 8707655913298387664908) (lf 2056439) (lf 2056439))) (node (node (lf 7822230218758660702340) (lf 878288798956634136) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1515687) (lf 138550545711156) (lf 1515687) (lf 1515687)) (node (lf 136353804878024) (lf 12013600776) (lf 136353804878024) (lf 136353804878024)) (node (lf 114852675792889672658288700) (lf 8707556838504631844884) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14832345243) (lf 1134999474403246120) (lf 14832345243) (lf 14832345243)) (node (lf 68723570810925) (lf 9297969746852769595420) (lf 68723570810925) (lf 68723570810925)) (node (lf 1585337444088922204) (lf 13959299123) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 141304224686273) (lf 8707854091473201627184) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 11342766215) (lf 1026926277485690944) (lf 11342766215) (lf 11342766215)) (node (lf 17248559281) (lf 8855401018067335692328) (lf 17248559281) (lf 17248559281)) (node (lf 13429788193594314407980) (lf 9445399573259522048008) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3244337)))) (node (node (node (node (lf 1335431) (lf 3162439) (lf 1335431) (lf 1335431)) (node (lf 101166882300040) (lf 1135017070347386952) (lf 101166882300040) (lf 101166882300040)) (node (lf 1646665) (lf 9372080988917983051816) (lf 1646665) (lf 1646665)) (node (lf 62129856897071) (lf 122054918258696) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 918820095354028164) (lf 3416479) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 62126769446957) (lf 102265050841116) (lf 62126769446957) (lf 62126769446957)) (node (lf 132505178579145) (lf 9150666030031676768320) (lf 132505178579145) (lf 132505178579145)) (node (lf 16712114405) (lf 8191291194421656813580) (lf 16712114405) (lf 16712114405))) (node (node (lf 1261038683667202056) (lf 1135014318682636312) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 8120705081) (lf 17046683744) (lf 8120705081) (lf 8120705081)) (node (lf 1810525) (lf 990890333708189708) (lf 1810525) (lf 1810525)) (node (lf 9445872513899808129212) (lf 936830093736149012) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 52228882915351) (lf 1080958477897957420) (lf 52228882915351) (lf 52228882915351)) (node (lf 7084401006900703232156) (lf 8855193846986918133790) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 127008828350631) (lf 1112503470458011718) (lf 127008828350631) (lf 127008828350631)) (node (lf 3293449) (lf 129756331606096) (lf 3293449) (lf 3293449)))) (node (node (node (lf 9463472261) (lf 3293521) (lf 9463472261) (lf 9463472261)) (node (lf 4094009357) (lf 1135024763170685014) (lf 4094009357) (lf 4094009357)) (node (lf 1695949) (lf 837764095133827116) (lf 1695949) (lf 1695949)) (node (lf 62129856716849) (lf 8707863076682223829000) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1812111379) (lf 11543273516) (lf 1812111379) (lf 1812111379)) (node (lf 8855301943827497320616) (lf 125355600674856) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 51132995624981) (lf 1117018059967332448) (lf 51132995624981) (lf 51132995624981)) (node (lf 2039929) (lf 8191147080333092323342) (lf 2039929) (lf 2039929))) (node (node (lf 50031738740763) (lf 1144021518205829148) (lf 50031738740763) (lf 50031738740763)) (node (lf 4228341787) (lf 8855211858086892765208) (lf 4228341787) (lf 4228341787)) (node (lf 1135028616763703452) (lf 846775146168942612) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 70927023841401) (lf 140747824168986) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 122606218076303) (lf 878307492533633076) (lf 122606218076303) (lf 122606218076303)) (node (lf 12953575599) (lf 7822203205952626606120) (lf 12953575599) (lf 12953575599)) (node (lf 8121098341) (lf 1153057309057876060) (lf 8121098341) (lf 8121098341)) (node (lf 3227925) (lf 936857581526843462) (lf 3227925) (lf 3227925)))) (node (node (node (lf 10134610055) (lf 3440993) (lf 10134610055) (lf 10134610055)) (node (lf 130304812884109) (lf 139651063988320) (lf 130304812884109) (lf 130304812884109)) (node (lf 15906513101) (lf 9371972904725949218860) (lf 15906513101) (lf 15906513101)) (node (lf 140753663525040) (lf 6936669403027247153164) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 83418980732527781374738436) (lf 15301959780) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 134702859460757) (lf 139649520484396) (lf 134702859460757) (lf 134702859460757)) (node (lf 14430036119) (lf 9372081021903331885156) (lf 14430036119) (lf 14430036119)) (node (lf 17114816731) (lf 8117504219226196017166) (lf 17114816731) (lf 17114816731))) (node (node (lf 33537051025429) (lf 900827139132686376) (lf 33537051025429) (lf 33537051025429)) (node (lf 33539064504349) (lf 7379472334386467536924) (lf 33539064504349) (lf 33539064504349)) (node (lf 140202699579551) (lf 135800021696538) (lf 140202699579551) (lf 140202699579551)) (node (lf 70926621089857) (lf 122057602613296) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 6778429481) (lf 954865384912748602) (lf 6778429481) (lf 6778429481)) (node (lf 11806492703664571351088) (lf 864783493874843688) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 7449960547) (lf 5460875831733246869512) (lf 7449960547) (lf 7449960547)) (node (lf 3227941) (lf 9445795929609149972560) (lf 3227941) (lf 3227941)))) (node (node (node (lf 110512261243017) (lf 3309935) (lf 110512261243017) (lf 110512261243017)) (node (lf 91277957943850287122137102) (lf 1117024662070427760) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 7449731087) (lf 8855473078959908634670) (lf 7449731087) (lf 7449731087)) (node (lf 2056403) (lf 8117414146134136815628) (lf 2056403) (lf 2056403))) (node (node (lf 5838675991) (lf 878297595049787416) (lf 5838675991) (lf 5838675991)) (node (lf 1466535) (lf 12885688384) (lf 1466535) (lf 1466535)) (node (lf 136353670561944) (lf 999897532694511624) (lf 136353670561944) (lf 136353670561944)) (node (lf 139105067180253) (lf 8191147083631627206676) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 103914386186381) (lf 810742500255236140) (lf 103914386186381) (lf 103914386186381)) (node (lf 95509714830349899919622172) (lf 8855301932278463594524) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 15772475619) (lf 14765416540) (lf 15772475619) (lf 15772475619)) (node (lf 1157564759124345024) (lf 114361826410556) (lf 1157564759124345024) (lf 1157564759124345024))) (node (node (lf 15503581351) (lf 1080969473014235200) (lf 15503581351) (lf 15503581351)) (node (lf 811075) (lf 1134999473396383784) (lf 811075) (lf 811075)) (node (lf 139104396091627) (lf 7674539163777948139528) (lf 139104396091627) (lf 139104396091627)) (lf 3424565))))) (node (node (node (node (node (lf 155655) (lf 3359035) (lf 155655) (lf 155655)) (node (lf 3825541129) (lf 1135014321366990912) (lf 3825541129) (lf 3825541129)) (node (lf 56630687899719) (lf 9298185926231953539112) (lf 56630687899719) (lf 56630687899719)) (node (lf 139104396091597) (lf 7674638242969750470664) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 900812294652502150) (lf 3252619) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 96768768655502) (lf 1135043454868357240) (lf 96768768655502) (lf 96768768655502)) (node (lf 13893165199) (lf 9298185932829023305780) (lf 13893165199) (lf 13893165199)) (node (lf 9224480056518695862450) (lf 120955675049996) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14429642899) (lf 878307490654584856) (lf 14429642899) (lf 14429642899)) (node (lf 1368215) (lf 13422559304) (lf 1368215) (lf 1368215)) (node (lf 8255168603) (lf 1112473779751305228) (lf 8255168603) (lf 8255168603)) (node (lf 141304224719037) (lf 120956211920916) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 14832345237) (lf 864785690951942188) (lf 14832345237) (lf 14832345237)) (node (lf 139100906021037) (lf 963856088607408156) (lf 139100906021037) (lf 139100906021037)) (node (lf 893029) (lf 16577708126) (lf 893029) (lf 893029)) (node (lf 3227907) (lf 140750105870396) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1335443) (lf 3342663) (lf 1335443) (lf 1335443)) (node (lf 163834346455084) (lf 1080980471888609364) (lf 163834346455084) (lf 163834346455084)) (node (lf 14027399367) (lf 8855220876281263800364) (lf 14027399367) (lf 14027399367)) (node (lf 110621361578709332299202606) (lf 8117459179931387346952) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1215997190170861574) (lf 3506559) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 11216124835161333661736) (lf 139648446742556) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 131955422773448) (lf 9372081002112122585152) (lf 131955422773448) (lf 131955422773448)) (node (lf 16980549813) (lf 81373390077966) (lf 16980549813) (lf 16980549813))) (node (node (lf 10268876937) (lf 878296495806578716) (lf 10268876937) (lf 10268876937)) (node (lf 12416622745) (lf 136354877866086) (lf 12416622745) (lf 12416622745)) (node (lf 68725987057693) (lf 135799082172428) (lf 68725987057693) (lf 68725987057693)) (node (lf 115457138711704186634747966) (lf 96767358402586) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 10671579287) (lf 1135014320024813612) (lf 10671579287) (lf 10671579287)) (node (lf 9298023808193998979228) (lf 774711501327269928) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1108012517094375590) (lf 1153030368271532102) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3260685) (lf 14764851292) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1006706695) (lf 3178845) (lf 1006706695) (lf 1006706695)) (node (lf 7315267629) (lf 126456924258400) (lf 7315267629) (lf 7315267629)) (node (lf 1695939) (lf 9298023798844391161900) (lf 1695939) (lf 1695939)) (node (lf 70926084186161) (lf 7305550241306580729868) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 14161191059) (lf 12482797626) (lf 14161191059) (lf 14161191059)) (node (lf 434227) (lf 139649252048936) (lf 434227) (lf 434227)) (node (lf 16443482325) (lf 1135039055815114848) (lf 16443482325) (lf 16443482325)) (node (lf 1153058410315284664) (lf 108861181181966) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10404369013426366930962) (lf 1035914785042776094) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 855787295844221082) (lf 711654509474201628) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 53332690034775) (lf 1112485875318915098) (lf 53332690034775) (lf 53332690034775)) (node (lf 70927023808609) (lf 8191291202118238208026) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 12953313433) (lf 1026919680415924276) (lf 12953313433) (lf 12953313433)) (node (lf 17114325179) (lf 9150368779262130241576) (lf 17114325179) (lf 17114325179)) (node (lf 6778593321) (lf 1153057310131617900) (lf 6778593321) (lf 6778593321)) (node (lf 3490073) (lf 8707863110767084290118) (lf 3490073) (lf 3490073)))) (node (node (node (lf 7305658333200028598407) (lf 3211625) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 129754989961356) (lf 1135032459752079460) (lf 129754989961356) (lf 129754989961356)) (node (lf 1062970472298815628) (lf 8486313017503677579310) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 1007699) (lf 693631315811188748) (lf 1007699) (lf 1007699))) (node (node (lf 117108525703317) (lf 16107724912) (lf 117108525703317) (lf 117108525703317)) (node (lf 1098981675319574676) (lf 136351119769646) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 16711868617) (lf 9372081032898448162936) (lf 16711868617) (lf 16711868617)) (node (lf 2072701) (lf 8191345238716696985614) (lf 2072701) (lf 2072701))) (node (node (lf 33537050976269) (lf 1026913083346157608) (lf 33537050976269) (lf 33537050976269)) (node (lf 35738221977645) (lf 8855211860285916020764) (lf 35738221977645) (lf 35738221977645)) (node (lf 1144036915261587614) (lf 1062947930162167856) (lf 1144036915261587614) (lf 1144036915261587614)) (node (lf 141304359002361) (lf 8117459201921619902512) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 1315106070263595012) (lf 1144016569262653498) (lf 1315106070263595012) (lf 1315106070263595012)) (node (lf 12953559225) (lf 900812290893873192) (lf 12953559225) (lf 12953559225)) (node (lf 15906726115) (lf 81372987424776) (lf 15906726115) (lf 15906726115)) (node (lf 3244331) (lf 1153043558988365918) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1106053) (lf 3309885) (lf 1106053) (lf 1106053)) (node (lf 97318121824393) (lf 109960491696200) (lf 97318121824393) (lf 97318121824393)) (node (lf 98531217821735768159698950) (lf 9298194933431208296488) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9298240007368016167084) (lf 792708308590264328) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1269899) (lf 3449251) (lf 1269899) (lf 1269899)) (node (lf 1450033) (lf 1144052853146370172) (lf 1450033) (lf 1450033)) (node (lf 62128917192777) (lf 9372026955618059157562) (lf 62128917192777) (lf 62128917192777)) (node (lf 8121131061) (lf 140746884644876) (lf 8121131061) (lf 8121131061))) (node (node (lf 1253401) (lf 1026927927625547800) (lf 1253401) (lf 1253401)) (node (lf 1515577) (lf 14362083414) (lf 1515577) (lf 1515577)) (node (lf 16846135515) (lf 12013633548) (lf 16846135515) (lf 16846135515)) (node (lf 139104664527069) (lf 140747421515796) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 103914386137229) (lf 94567328907308) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115557073053) (lf 1116978477548699676) (lf 106115557073053) (lf 106115557073053)) (node (lf 134156258156770) (lf 1466478) (lf 134156258156770) (lf 134156258156770)) (node (lf 3416479) (lf 120959567364166) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1089541) (lf 3260747) (lf 1089541) (lf 1089541)) (node (lf 401453) (lf 1144030866671910996) (lf 401453) (lf 401453)) (node (lf 114362699792520) (lf 7379508371979579588652) (lf 114362699792520) (lf 114362699792520)) (node (lf 62129856946257) (lf 8191291192222633558024) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 9961593105864873598982) (lf 10470121500) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 132503030849705) (lf 139648580960286) (lf 132503030849705) (lf 132503030849705)) (node (lf 102157552558725185994768402) (lf 9371972920119112007752) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1040503) (lf 84671925010446) (lf 1040503) (lf 1040503))) (node (node (lf 12416393353) (lf 85768349966364) (lf 12416393353) (lf 12416393353)) (node (lf 12416524441) (lf 138555109113976) (lf 12416524441) (lf 12416524441)) (node (lf 12839492374438441861148) (lf 12013649934) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 141304358756543) (lf 8117414153830718210074) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 10671546511) (lf 95666840535086) (lf 10671546511) (lf 10671546511)) (node (lf 8523358271) (lf 9150359772062875484200) (lf 8523358271) (lf 8523358271)) (node (lf 6913040425) (lf 114356591919155) (lf 6913040425) (lf 6913040425)) (node (lf 3211535) (lf 140752387571806) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1543626759) (lf 3342685) (lf 1543626759) (lf 1543626759)) (node (lf 4094009357) (lf 136348770959456) (lf 4094009357) (lf 4094009357)) (node (lf 1794243) (lf 9298113870836938735660) (lf 1794243) (lf 1794243)) (node (lf 7583965233) (lf 6936642381429482881036) (lf 7583965233) (lf 7583965233))) (node (node (lf 1220629) (lf 13422911560) (lf 1220629) (lf 1220629)) (node (lf 1532083) (lf 105564659515436) (lf 1532083) (lf 1532083)) (node (lf 1761367) (lf 1144052852273938528) (lf 1761367) (lf 1761367)) (node (lf 8523833403) (lf 129751902421006) (lf 8523833403) (lf 8523833403))) (node (node (lf 6862900449933387776138) (lf 774711504212951080) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1126004372998078618) (lf 756690505747988508) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 69825498701855) (lf 10335739930) (lf 69825498701855) (lf 69825498701855)) (node (lf 70927023611969) (lf 999883787054333978) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 105563720745112) (lf 1116999922052169780) (lf 105563720745112) (lf 105563720745112)) (node (lf 1581121) (lf 7084360464600666636328) (lf 1581121) (lf 1581121)) (node (lf 8120770601) (lf 5682227753418909384712) (lf 8120770601) (lf 8120770601)) (node (lf 3244315) (lf 8707854109065387671632) (lf 3244315) (lf 3244315)))) (node (node (node (lf 9740061028098481635332) (lf 3260781) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 3288719375) (lf 1080990367493259366) (lf 3288719375) (lf 3288719375)) (node (lf 7449747535) (lf 8486403089496225153070) (lf 7449747535) (lf 7449747535)) (node (lf 2007267) (lf 7674638245168773726220) (lf 2007267) (lf 2007267))) (node (node (lf 6641530511650192507012) (lf 16913031292) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 93696104730989123072213014) (lf 109963242962996) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14295834777) (lf 666607519627640840) (lf 14295834777) (lf 14295834777)) (node (lf 70926889361469) (lf 7305604288900155785236) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 10537361557) (lf 1080956278874701864) (lf 10537361557) (lf 10537361557)) (node (lf 68723839311917) (lf 6862999529118679597084) (lf 68723839311917) (lf 68723839311917)) (node (lf 70925010329681) (lf 891816092325429308) (lf 70925010329681) (lf 70925010329681)) (node (lf 141304358904001) (lf 8707800048277673082928) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 6912598055) (lf 963875882702389312) (lf 6912598055) (lf 6912598055)) (node (lf 12953526449) (lf 9150485872852442087464) (lf 12953526449) (lf 12953526449)) (node (lf 62129722662957) (lf 8191020976244990836744) (lf 62129722662957) (lf 62129722662957)) (lf 3440943)))) (node (node (node (node (lf 1597573) (lf 3440961) (lf 1597573) (lf 1597573)) (node (lf 96768366002312) (lf 1080973874818842696) (lf 96768366002312) (lf 96768366002312)) (node (lf 8486430125394151096454) (lf 9372026945722454507560) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9298240007367613317292) (lf 108860778528776) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 147337511141389) (lf 3219847) (lf 147337511141389) (lf 147337511141389)) (node (lf 62125695688745) (lf 94568469331996) (lf 62125695688745) (lf 62125695688745)) (node (lf 1513271053890756686) (lf 1135012667535917120) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 7852564533) (lf 891789699415851020) (lf 7852564533) (lf 7852564533))) (node (node (lf 1261038683667218452) (lf 1080971123154092056) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 8120639541) (lf 16107044960) (lf 8120639541) (lf 8120639541)) (node (lf 14967070875) (lf 1112497969007476748) (lf 14967070875) (lf 14967070875)) (node (lf 9445872513900345131228) (lf 8117504222524730900500) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 8117414155484147122316) (lf 1026927928967725100) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 139100905971885) (lf 9372026939125384740892) (lf 139100905971885) (lf 139100905971885)) (node (lf 16376496357) (lf 17181892736) (lf 16376496357) (lf 16376496357)) (node (lf 3178761) (lf 140750776959046) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1409392645) (lf 3211601) (lf 1409392645) (lf 1409392645)) (node (lf 499757) (lf 1035945571368353878) (lf 499757) (lf 499757)) (node (lf 876611) (lf 8855247897879028072492) (lf 876611) (lf 876611)) (node (lf 7584210993) (lf 8707854069482969071624) (lf 7584210993) (lf 7584210993))) (node (node (lf 927837191354310794) (lf 11275427880) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 132504104607917) (lf 109962437656616) (lf 132504104607917) (lf 132504104607917)) (node (lf 14430134419) (lf 9298239987019668127816) (lf 14430134419) (lf 14430134419)) (node (lf 2089207) (lf 96766553096206) (lf 2089207) (lf 2089207))) (node (node (lf 1269787) (lf 1134992876326379548) (lf 1269787) (lf 1269787)) (node (lf 1531963) (lf 6420223625954293252120) (lf 1531963) (lf 1531963)) (node (lf 139103053717661) (lf 1062947927880466446) (lf 139103053717661) (lf 139103053717661)) (node (lf 1153061708849987774) (lf 122056126218266) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 14966841503) (lf 1135002772938129454) (lf 14966841503) (lf 14966841503)) (node (lf 8523341871) (lf 6862972514117985091624) (lf 8523341871) (lf 8523341871)) (node (lf 8121016393) (lf 1153035865829670992) (lf 8121016393) (lf 8121016393)) (node (lf 3326223) (lf 8117504250012521594950) (lf 3326223) (lf 3326223)))) (node (node (node (lf 10134560903) (lf 3318163) (lf 10134560903) (lf 10134560903)) (node (lf 103915728511117) (lf 138551552344160) (lf 103915728511117) (lf 103915728511117)) (node (lf 1925259) (lf 1144008871808598060) (lf 1925259) (lf 1925259)) (node (lf 132507057660081) (lf 8117234002149041668108) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 46732801155093) (lf 1138784) (lf 46732801155093) (lf 46732801155093)) (node (lf 4094074901) (lf 131952938975276) (lf 4094074901) (lf 4094074901)) (node (lf 14430134471) (lf 9372026978707803340900) (lf 14430134471) (lf 14430134471)) (node (lf 16980599003) (lf 8191246159524894654478) (lf 16980599003) (lf 16980599003))) (node (node (lf 8043618172539877081226) (lf 837761898996252712) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 35738222026781) (lf 6641602571436743295004) (lf 35738222026781) (lf 35738222026781)) (node (lf 105785658228184424664121374) (lf 990890334647713818) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 70926889525313) (lf 108863462883376) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 124256760676515) (lf 1144021519816441908) (lf 124256760676515) (lf 124256760676515)) (node (lf 11806492703664705601592) (lf 7084387486198430908456) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1925227) (lf 7305541231908302716936) (lf 1925227) (lf 1925227)) (node (lf 3359007) (lf 999913473868283984) (lf 3359007) (lf 3359007)))) (node (node (node (lf 9740205152083657170950) (lf 3211631) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 7449468967) (lf 1144040758518464614) (lf 7449468967) (lf 7449468967)) (node (lf 5302181903) (lf 1144009971320225838) (lf 5302181903) (lf 5302181903)) (node (lf 2023651) (lf 792710507613519884) (lf 2023651) (lf 2023651))) (node (node (lf 7822230220957683957892) (lf 878294296514854936) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1515671) (lf 105565599039546) (lf 1515671) (lf 1515671)) (node (lf 117661972889752) (lf 16577003528) (lf 117661972889752) (lf 117661972889752)) (node (lf 141304224768237) (lf 96766955749396) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 86322065875085) (lf 1135014319756378152) (lf 86322065875085) (lf 86322065875085)) (node (lf 68723570810909) (lf 7084387479601361141788) (lf 68723570810909) (lf 68723570810909)) (node (lf 1585337444088922192) (lf 13960110160) (lf 1585337444088922192) (lf 1585337444088922192)) (node (lf 141303956250817) (lf 990888682427482160) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 15503532199) (lf 1026927930309902400) (lf 15503532199) (lf 15503532199)) (node (lf 9445602264933595545776) (lf 1035920280117837864) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 13429788191944845590572) (lf 6493947543058389352456) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3309873)))) (node (node (node (node (lf 1597575) (lf 3211591) (lf 1597575) (lf 1597575)) (node (lf 3959808045) (lf 1144024265844047944) (lf 3959808045) (lf 3959808045)) (node (lf 5436416071) (lf 6862972516317008347180) (lf 5436416071) (lf 5436416071)) (node (lf 69826438291503) (lf 129751499767816) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 918828891447050372) (lf 3441021) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11215908654132681343016) (lf 109961632350236) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1080978823360118984) (lf 9298239982621621616704) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 16712114389) (lf 8707800028486463782924) (lf 16712114389) (lf 16712114389))) (node (node (lf 10268893333) (lf 1143997877564981272) (lf 10268893333) (lf 10268893333)) (node (lf 3825541145) (lf 126459138850916) (lf 3825541145) (lf 3825541145)) (node (lf 68725987057755) (lf 999897532962947084) (lf 68725987057755) (lf 68725987057755)) (node (lf 9335178535360133824700) (lf 9445669795834234535956) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 34636696870927) (lf 1080971124496269356) (lf 34636696870927) (lf 34636696870927)) (node (lf 9298023808194401697964) (lf 9371702681051725103134) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 135255434215622) (lf 999907980940656710) (lf 135255434215622) (lf 135255434215622)) (node (lf 3326217) (lf 13959544912) (lf 3326217) (lf 3326217)))) (node (node (node (lf 10000343173) (lf 3342673) (lf 10000343173) (lf 10000343173)) (node (lf 7315365933) (lf 1144031962425442390) (lf 7315365933) (lf 7315365933)) (node (lf 1679555) (lf 9297996777246626889772) (lf 1679555) (lf 1679555)) (node (lf 8657969261) (lf 1062924286232985608) (lf 8657969261) (lf 8657969261))) (node (node (lf 5570207763) (lf 13087637548) (lf 5570207763) (lf 5570207763)) (node (lf 1080961229026328744) (lf 126455112319016) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 64327672045589) (lf 1135032458745249888) (lf 64327672045589) (lf 64327672045589)) (node (lf 13872528070710259515448) (lf 792711607125147662) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 50031738707987) (lf 756691608145297438) (lf 50031738707987) (lf 50031738707987)) (node (lf 8254873627) (lf 8855220865286147522584) (lf 8254873627) (lf 8254873627)) (node (lf 1135028616763637916) (lf 12013699092) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 70927023841393) (lf 7674737332057157451802) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 122606218043535) (lf 900818890849321012) (lf 122606218043535) (lf 122606218043535)) (node (lf 12953575583) (lf 783718700582027304) (lf 12953575583) (lf 12953575583)) (node (lf 7584129097) (lf 1112518865231642718) (lf 7584129097) (lf 7584129097)) (node (lf 3293461) (lf 9445669823322025230406) (lf 3293461) (lf 3293461)))) (node (node (node (lf 11208351879) (lf 3490145) (lf 11208351879) (lf 11208351879)) (node (lf 103365905588364) (lf 1035953271707844708) (lf 103365905588364) (lf 103365905588364)) (node (lf 14027432077) (lf 9298239971626505338924) (lf 14027432077) (lf 14027432077)) (node (lf 132506990543024) (lf 84671790792716) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 83418980840616371656237074) (lf 15302418532) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 846777897163571348) (lf 98967723868206) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 9076798001593970114710) (lf 9150666050922397696102) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17114816699) (lf 8191291195521168441358) (lf 17114816699) (lf 17114816699))) (node (node (lf 51129237069845) (lf 954855489308098600) (lf 51129237069845) (lf 51129237069845)) (node (lf 68723570860085) (lf 7895981168451274506268) (lf 68723570860085) (lf 68723570860085)) (node (lf 1144036915530088654) (lf 846775148047990832) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 70926620958785) (lf 129754184122416) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 6778429485) (lf 963872584167505978) (lf 6778429485) (lf 6778429485)) (node (lf 12953575613) (lf 8855301938875533361192) (lf 12953575613) (lf 12953575613)) (node (lf 8255299691) (lf 78074452492296) (lf 8255299691) (lf 8255299691)) (node (lf 3309861) (lf 1153035862406971472) (lf 3309861) (lf 3309861)))) (node (node (node (lf 756688309476966532) (lf 3342703) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 97318524477583) (lf 1135039056821846128) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027448519) (lf 9150620984139798331438) (lf 14027448519) (lf 14027448519)) (node (lf 2056371) (lf 8707709956493916209164) (lf 2056371) (lf 2056371))) (node (node (lf 5838725143) (lf 810731505138958360) (lf 5838725143) (lf 5838725143)) (node (lf 1466519) (lf 131954281152576) (lf 1466519) (lf 1466519)) (node (lf 1794139) (lf 1062947927477813256) (lf 1794139) (lf 1794139)) (node (lf 139105067180221) (lf 103364025614356) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 121506572230797) (lf 878300894926897196) (lf 121506572230797) (lf 121506572230797)) (node (lf 106115557187765) (lf 9150449837458353291292) (lf 106115557187765) (lf 106115557187765)) (node (lf 15504007331) (lf 16577691740) (lf 15504007331) (lf 15504007331)) (node (lf 1157564758855909568) (lf 120958896275516) (lf 1157564758855909568) (lf 1157564758855909568))) (node (node (lf 1384489) (lf 1080971125838446656) (lf 1384489) (lf 1384489)) (node (lf 1630403) (lf 1144006672785342504) (lf 1630403) (lf 1630403)) (node (lf 132507057873069) (lf 8117261021547782684680) (lf 132507057873069) (lf 132507057873069)) (lf 3506485))))))
set_option maxRecDepth 524288 in
private def p33050 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e3c42287fb10863fcc16c84c106a20d4c2b6905113c1241635989eb13e22414255869901ae03f408c87c10f861e543c7884510863fcc2b684c0802323fc27683330d860cb417a88b700da1ad448880110856169247cc1dd14810046267802100220b5407a82f705e6250447c89430fff0bd417987ff0e65250e22a844d011e02342af81c112961d3c51089431289252e516894b1287035c6ee494183ba27d247fc32d05ea0bcc03684cf0d6a22dc22680250032105447f85bb128227e44a485c713e925062268019004a105417a894112862524522874f14ed25262bd85a29287171c535874f1481250617a82f30b4a29143ac828914e523fe4f48a0f0eb21d3c50d8289143d205640a87f9913a1fea3e3c6df0e691e460f685a514490c3e3ca880105dd01b635a87f90d8e0cb4179806d09ce1e42036c6b50ff21b1c1878333065a0bcc45b8019002202143e386b50d8e0ca41998021002203d403689c3144224244a48a0e80db1ad4363833309ee0ca419682f705e6023c046806d128626ec47f874f01f6275483689409287004401086b50d8e0ca419980f5065a250c4f5890513d2252606b907c9287004401086b50d8e0ca419980f505ee0bcc047808d0e9e277c07d8949128641b4516494981ae0a2483e8a1e80db008400880f508aa1114047808d123614e407d890d128e035c0368a0512921d3c0e0855d151d01b63ac852300da27a24a3ca290eb227aa486c9d10eb226ea3fcc8b70d3a1a843fc89c1138e139c2e389be8ff31a84008869d0d3e1a6c45b8455088a008400c87f909ce13ac042853901ea41cc4868a230b8e2832486c1dd121a299c50880d70a4601b60368dec8ff322dc34e81dd14650c3e35a82f3065a0c3c3e3c4e30f2327bc51887590e9e28f41448a3e861f1e4419682f30d6a0c3c4f58a210eb21d3c514828914591e46194832d05e61ad44dd89c30eb21d3c4e8859785122752187c02100220ca419980f5065a22dc00c86990b2e277c06b830f09ce021482f8cee861f0b1c18789ef0f22251a2cbc32d05ea0bcc45b808d0f8e27bc4a3859703d60a344d647c7916e1fe4361832d09ce1f1c4f485c713ea24462bd85928f8f22dc3fc82f50d6a1f1c3ffc67b0b411fe63fc802100220ca419980f505ee0bcc047808d13b6070448847c785e60bc4047834f116e277c06b8699061e0bd40468a130f8e27842cb81eb051a26ba3e3c2c70e9e279c3c8c11706a61f1c16c87910ffd284e17986b50e65277e199832d05e61ad448288f99212246c3a78289123d1fe60f687f90b2e23e44a3c2f305e2023c4ef834f0dbe1b6451f87431479244600c8011122228dc4a380d709ce0214509806d1bb9276e010801106520ccc07a801913b6244451b80d709ce0214509907d80da379a4edc1ed0ff2165c47c82f305e21154226808f13be0d3c36f855e91f30bcc178808f09ce16ec50789db0e9e0d3c36f8a1e8ff30cb44f784e70b7627a22cbc699058e0ccc361832d061e0ea41a982ef10021e543fc82d901ae07640ee88f9121a246c3058596a023045c17790110f8141ee0fe85a4a0f31a6c3634def87821b4c6f78734a0ef19fc1864def88aa11340e385609bbb023c0468ddd1bde06846f150758d6e0f2c39b5073948207744e1507194021d84527506f8f221f1a836c55d03813fbe1678fee932b0b3c35b86df0d0d25f64be81db03b2271a4bec99503ba25f2835c9f503b62612834c2cd05c10b9616682e49237242448d87591209419e7af86eb1eb541960968084a0c7022c830c239047639d27f7c6df1fdd2a1e3ac8a86a0bf01b4467505d8482176c2fa505b91462112144c6d30e650a1e1438301051141660959057830e075282ac51102a1414e0d581a702aa0b3c1a4867506190b7e16682de8e431c84336871c96972d2c5e7835d17ad414616783468aff1a9438f41fb8d7207ec2bf85a08b231644337859697c32f8c5ee874717c1338e17983010431327664e8ce10e86338a827c183209b022c020809c87e30fc41f1830c90d3136420a478b8f1621a2825c32b0436412618083f68fdf118c0208191013909f613e82ef0fde223c402441787fe105a545ca8b149e1d3c500504786560cbc0e9421d83ee169210bc21705ea087205ac08d016941160fe857b0b41410e01c82452083025481fc2a3207b1e8c44b87f2a077023405980b50106020408483c9065e3fc281cc42320393ff60458ffca06f22543f150358a5e40ce3d3884b90f6212a818c587205f08240f2502d806a082403947eb8f161faa815c12701dd40a632b84a48fbf215c3ef502789060a323f2c8970fc94096029902384ea02aa810c0ab200340043f2501f80723fec04a501d809a01ca80dc5e104e2089a80cc89d1105207644a881ca02f1f6c44b8798a02b18c42f950138bb617ca808c8a31001403e3f188950f41403602980aaa01702ac804c433044d401e3d09005912a1eb2091c12306191f2e44a87caa0071f34800c8970f5d3ffe43888570f513ff622f809e9ff707947fcc7a50fbb221c3ee4ff7890602d27fac5870be512a6221844b0941129e253843d0951218617582ed07ad217e430885e9fe712ac2694ff18d7207dc1864fef878e0d3a1edc3ad07b53fb67f68cdf0b8230327f6c5a90b5e304a7f5c1f70b413fa626f810309f90f56188835307a9) (ReplayFast.packedGroup 6 0x1282496c4d90ac1248e09881ce916f22dc47c4909885a086a482c4c30d0d23e6008884511d123c61e588cf83e60a32465c67d0e350b8616683250d4e0b8208cc0110232211635a833120f10a461488a4914f61d7c4fe4291a0e2232c3ad89f08233211446788e90522232c3ad86b70da604644f848cf949229ec3af8291120a27f2465c75d0ebe2922457c30105e6086a422c845002222bc47488b791ae1d7c46548af86560f0415c83f6908b0044189832b10890c4e1898a8a908b0ae41fb884386020852148c2910eb61d1c54146c78d6a0cc436347c58d6a1b1a3c9c12b01dd1cce3ad88d6870703a429d402390022112008c7930022008c18986d30706258c35b85b90b8a29144218a40870700443af80230f260c4c36988b6862723e44964023804604ac3c98011123607240e38733070622bc478812b08aa111427284e90a76233c1894733804607243c9801108aa111449189090f8a0f0436984e50e6614ec38d492380461e4c008892311e31f1446b874711e1248e4a78023038e07243c9812b1236004422a844509ca14ec39083131246235c3ad88e28627023c4b1895f12a624fc18989569247180c304897c910305ac732479380222064440892307821e4c399c6b70cda1cca16cc2c705b1247e35b86d30e61233e2e788ce92370b341c683230d4e0b8a488c6b91291200645188888e3b0c8c1fb445781160adc12f402391ae115c008875b0e8e008c38e8801123e26a41c8891091db1824390471d80221d4c476890500450c4e06c852502723bca011c0110ebe1d1c3ad845700461af440c898513fa282430486d30e3a1c5c1cd86a509f20c4c0e744578022115c47c891b125b28243af8a589237004422b88190046246c4b189f10eba29242e287951481205e40b888d911e223248dc01110321b4c3af88b792b21adc2dc85c513f227d4421c57b0b420c0439944578046004422b88b710860dfc48d4923923e296439e8a52923f1d4c3a38a8e9237246c48f875313ca248c10f89b6924702341588286923f02344f083e9043e0a1c4d7491b923629243a98a7e92371d443ad8a52908722040ec8842916f00440118457071a22dc482891b0e8e250a48dc1d913a9242649687471275241635b83c1051122de00889630e8e25e41e086d3123d115e11688d70eb61d4c3a38457116e25d44bc87210da6180c38d89670d4e077c4a948b7845a235c3ad87530e8e115c45b83c111da23fe35b8288916f2a3c390860303b629aa22bc457088a2a0c53f87210da61844351871a852329243a28a588047115422282910a76061c01148018eb61d1c54182b71351008e00886bd052213e422284550a7214ec01188b71002235c3ad88bb1246246a400c8f91002296418981d29003022c3af8801130a1c3c13348b787260e6c47f402380220a44011874711ad008e22284550a72008c46b875b0ebe22dc33686d312f2252c50448b7920a1c3c48489fd0c0622da173c2cd05cd2426484894b12a626944b749058e321a9c3518905133a254a482c5c511b922de116906b12b10a4600884c9098e24140c688b70e021c5414881cf11f225143af89331411251600888f914b224ce35b893291f31d1c3a489f0852300441c883e907be0a444c78747121a26a2148c01105221d1c47c89628523418c48f8291011a17142c882871365247e4bc890d8d6e1cca482c90d123e24244a2875b0ea61d1c482897512a625bc4bc86d30e322696301899d83be259a482c9050f25253e0478333859e0cca4a5c909120b08b40ec897d139624144ea49478da61c624a2c963128707644e1491f903214dc0e7891f13e21d2452c89418d6e1b4c499c3cd0e65247e3ad87470ebe28244ac89fd0da61c6430185c513e9243646b8455088a1d6c3a987471002242448681590a7e247c45d8923856e238a48fc9110da61c6448d894f133a180c4be491b8116097a488c08b150624544d4490d921a2442484c2cd06460b8a400c9091001244604589110a6e24cc49189158c120992488c08b04be2692486c90d0a6e269415b8a7e921b24cc15b892292131d6c3a3875f141226144fe86d30c121c62482c6d30c061c6247fc9850ebe263a47cc5c50b22290245bc7931103258c3a989749087270c3a989d090332004529875513e120063a9875f14091fee4c7875313491e4e2dc85c50f261d4c520891114891e4e533891114e515ce3e485730f26218a3e2c6b71bdd1e5635186030b1a19ec38b4313879a0c4a3c8ceeb02c63c023c7c6a70e35165e3c98818898304c403f44ab911e1f12199c3bb068d0c4e047808d021241b2008c8e9002201b44e186b506261b1c179832d137624343a7859686271ad4336869b121a27443a0811913a901b635a86a106521b1a008c8b70d6a0044363869d0d3623e4036866d03ba299c3a08a6b02330f04399406d91f225043ac81dd14cd004645b8209002100963ca88810cd1008e22a84450955004603684cf004a008422a88ff09da12e419986c3065a0bc445b83130d6a115c226844500460064008841b120a046448d89090ec21d3c48a891f0da61a1c2c086030e2e1c64255c18d0a75046617a82f305e20c4c16386b3011e03f408c8a210f22251c3a7811b145a1f043698795069e20044ee83a905dd046607e82c70d66023c255869901ae04643e087c30f2a)) (q (ReplayFast.packedGroup 6 0x10ea401c82908750bbe40282ee8f0b200c177400d8f0a00323c6c78d00191e263c4800c8f0f1e1c00647838f06003283dc171013a11040a8500d88ee4032148c6b90521415635c907aa08b023c82a4ff78d72411210ec6b90439054e0478152829f023c0a74155811e05520abc08f02ad106e1ff841a88270ffc20940b1811a02c205cc08d01711cc635b8730869f0b3c1a7434d859e0d3239cc6b70e71054604781508973100425c40a181160282051c08b0145026e045809a8e6f1adc39b40cd85a60332171c2cd05c5169e35c85a68b3f1ae42cf4feb8d723faa2d0c6b90b41169635c85a488330ffc20c441587fe10522c0c4030b01075e16881d6816f023405b40b3811a02ca508c08d1fed027e045809e813b022c04e44df8d76137a33cc6791421437e2418a2ca1bb1dc442240118e7600423f7c08b0fdd21ee312855710f2215643d885492bf056c05e895f0131436e02d8127007e43662158080a153143c85450d78422083c0d581a706194356242892ca197049c8458211041e21c486581ca9463023451850d3887a112429d50d1811a06a482a81d1003603241f083ef0162433e13f830c90fb215c43e50cd8e4a1892865c871011a0f84156830d00ba02c2864c13103a9431e1f78056a18b1e643d780710152043c85fc1990399015e02b90bea187090404a50c1839a075403f81b703620fbc85fc0590619288e0458463144542f62ec8624a177090404c50b98116118c0c5803d013942de01890b68f3f20443cf50b7a16220dc85ac7a3012542ce20f8494a163108424a4089841240e2043c087001e0222857c45b094941fe378852ea03301345024a3f85de19a480c8802886310c414c907e886310c451f50ad8d461c7a855c32501dd12ce259851aa15314343435041a08211cc23a8fd6a14f08a4852c7eb0fa51f3644b87cc987b0ce461e5095811a145c0de9094a1471e643d1c8970f4542862008458a13f3dfc3758f86a13b00c4840509b93e6282c3a38a02a133142c29d50978656075284ac151003602ca518c1a91461424e37885f4a12300c41068095211f40f41534c1998322ff43a38c1ca11b0f2c142506da07a0a922b4c72104ca317a144c08d036a02dc22d850b20da12942b2856907960a22845c055007e01fa1a5c2cf078a0d2a504c41d14114226167834a85131da414450878262074a842c12b0399420e09981d2a103083481c4883910619a283fc43106fa05143e5880ca0fb007c22c50798a5a21b642488368f7721b444b883680f31e6444b87ba80ef01e400080768f7b221c3de5073817a051a838c1f3050941b622d850b0a72142c0da856109c239921a4c2cf069141ae2318a52a0c7015405a505f8a1614fa51fca3f06721fa43e88144a0833f247de84791f713f26237846d1f913c0613780a69dd708d42fa4a538116294a732c45b0941294e0c58a529bdf00a422c4ddd8cde19ec38f4cef88b624ea5edc26516cd2a3e29a845895171b641a44a8788b22a0e201868694ff043c0374a7b84de0a9253bcbdb06a62f52539c56d0a5d28fe2198a3e94d727ac0e94a67a06e21aa52cc26515ad294e13080a08f5720443d54a4f82c2025a524c7f305491f8e3f188950fe1212644b8848948b07fc03f4a41811a289400780b2947f0ce41144a3d8a16159251bc6a50e3128a60458a289467023c518c0c520a928b60468a2980aa02ca512c463011a288e0c5809c944300c404a4a1f8fee20f22b4c6bb0d6e15a250dc6bb0d6e157a509c43f087a10ac4344a1185fa1a0c2d04a0f8d6e1b143ff4a0d831a07524b3c15b12cd28261018072940b00c40394a0188d611c476347d190f61f424fec1b50ac91bee37d87070d0d27e6102904293eb1b1427d49e193c202524f7c6f113dd27c6222843d016527be12a816d0bea3ffc04b484d8ace21324f5c3e507e60c324f4c43f088a279e16982d10059279604989e19ffe17d24efc031041a41024eec1ff054d276e360868693ab11b42378fac93a33ebc2b88fa2939711b423789cb1f591fde42b87f69397272c235846f09b23e524e5c46f08e2110421e8561036a3b424e3c1b50ac1270e010801308ca028a438c1af03660c322b3c85710e1158e2b384490ac5270622584530ac11f1e35b83c70f8d1cd635b873481cb0b34072832705c50d1e16783468f5b1eb444a879692eb04ac0ea481992ea20645438a4e937f0bdc17981c093771eac2ed8811106720cc21d49b7812a26ce24989af8f56204441f4347878a0d1a4d6c09511431e94039879b910e1e6a400c8011141269644b886c82331cec08c4815902a0b624cec4fb09ee1db44ccc69f0d8d0d06164834092fb204c4bcc8a3114125d640c8a0092df14240d0814292cf02f40a14963903a21aa4afc14312b31f2c3d04957899214ea4a9c3f908ee014c20680a9129f208444387b09297063429f494990a2225441a494588ee014c04b8943a00e02a249fc12d01011ff644787fc91f3035c16c48079146201a399c2f31085168e0b18eec852307dc2d1411980220464399884505211cce08c8733002123a632888dd8c8e18ec7ed48c382620202399c32b11c61ccc45bc6b520f11cce39988e88233046445b838d0722004415c832b11f224fc301821503ee230c46e81df0b56266249fc8b700220ae43328217089b1134222893b885a) (ReplayFast.packedGroup 6 0x2da919c1ad03a148c61fa81d4a00f401c871522f806200cc727522d87ea0b1241fc7b7107d48ae05e8505224148a611d86410bb6161c913c5f303ca48963f08872901719044055223a1f217648fe480b806a202a3cfc79f107d202e4058884a4431c2429c521d8f321e5c3ed881d03ca16a420652178f521e843ef881d081a16d42d481e4a35b11ac0189217235a487290fc8211071202e4058838a43b01343cc881f081a16d480c521b8be648667ff8094a42f00c44429215935e0252909c81f24231414414514b836a452a907c0370129483680287f0a417006c0425083846a11dc84152098d5241a280bc209202d440e8818804887710ec0a3520784e20ec2844c6d92111405e01a85870112405c0f25205825a422a1d8c5db222d09f61d8827c857f07fc15f519988ea46620dfc1bf0165480e3f28226a403176c11a91190be547fe0298477015147f6410882aa3f701b427c4a2994520f2483151f984ea02b28fbc5db046a089a8e1c1552386054244bc48700b6105c44b8414a3eb016c1ff842b0d65408e23e9022a3e706640a151f18a7e14ec35286d50d0d47be36f83c7121947b612d809ea3d709ec89a51e980ca168420951e78f2e207487c51e5a212400480651e38c46478643e87b4a3bf20843e751dd83fe078280ac5d920292a1e28584610a7614fc26384c30dfa46ac54351db88f2200a867c0b3016a0f2486751d9818a05528ebc50b0a7147563cc87a321dd202e3cd80888cd30d044058668a3a714240a151d18bc2089a8e7c05d00be0c328e6d0010159419601f9064a397019418651c9818a00fc264812d01e1471e0549007012547162a0815523870f1442b51c1808e01c28dfc56d0a55402e137900aa37b00f404e433f8fd61e2219ec33d067e28fa068c22f03c203443c351bb88ca096c05051b98342223a8dbc47b034202b28dac0ef0d5603c28d9c1b5091228b28d8c50912cd46be23a859b081146b63d18094a35717a48d4c5e70d0d4646137919120194406077910101e1469e0d68150a34b02f40ad896ea34708e488451a184724252884c5e12211467e11985e1144246763d58832a33742a434385e908b146662f08828a32f13c40ea517b88f645ea07cc4770b3609ec206894f201903ce07c801301e546561228203232728848518a04a3231ebc3d1918f846602528c6c13303a9462e0d480b8a31308e451050a18e1e1bf485490a10d0d461e0d4910aa30b0f0c42b5183848a45f68be909ca30308cc510517fa146024a8bed0a3144145ee0d080a8a2f31fac3df5169a2d20a9a8bbc7e5203545d602a81c3036606bc8b9cfe900fd45c601c8099201e406a8b7ca1322db1ebc3d18096a2d71e0c8b35169879e074a8b3c7a1013145960d480b6a2c700c48719007013145863c0877f22bf1b4c39c515d878e1b7c39c515b84e218dc4ef51598af61682804d009216d438e23e90e2a1f311d487c5157887a112c308515584d60a8a8a9c09922a3403c113514f81660174186514d88fa444221dc7d10875452e2448564825f20cc3ea8142824704bc09151498f56024a8a3c05b0856020a85ad0b5103d451640e8796a287098404d51418fd6089a89fc0bd02be050a89ed005015144ee0d5913982aa44de42b853ea26b02bc899d001044d44c60c58463014144be09881cca25b006c040512b808e44922e9c5870ba544a602d802ca24b08d4892512789b2104a892c26f224a1ebc05551258fca28c2891c509017a44862ed878d8f1a20ca88fc5db1051420e1379021210503760e9810f01b9447621e809ca23704c40435119900621aa88bd113044d445602b807ea2271fb44195111808e408a887c3f503a544362df85c100e5442e0b790f0a21309ec11351078f42025a882c48700c209ac05c509582d200dc04c44d182de4252257c4bd09a202fc257510390fa188a87ec7cb0a0a43f40a151018d5641a287fc7cb0a0a051c87ec00b100543ee2829072a1f3166c20650f7881a43d631190f390fa2092878c0c502a1431e1f090c6a1df00c404950ed8bb6200a875c509111d43a602380a8a1cf0934510411f823e04a418650e587ea0742871c04721c309ec05550b7808e02aa613c271184d42ce2ed8226a163121c03080b8a12b031407850838bb609bc11450538dbe0f1c1a4504184ea403281dc1a112de001c0544ff38bb209d43124fe9841e08441864fc9890e01840594a8b87de420a518c5db04de089a509c26f2019257e80288a3808e227613780aa9137023c829489780aa40ea44ac6bb1fd1223e01b895e910f11ac85b488588d642ca441c46b216121a611790608fff1adc3ff46b3890a21a2269c6b309a51ca63598ff28d7f1ab435f46af8d5e1ca2393c6af0e4d103e1fc840e88130fe4204440d87f21032205c3f908150f561d483d490eb05bc5184857859e2a2a408c8112081214624490949037016c509481188d63f22405c81b10151f2640d87c885df223c177478d90221e323f6c8110fd91f8640887e08fab20443ea47b790221eda414c8971051003644b800c8fb7225c3ed4841913a220a418c89d1135202644e88088faf228c3eb480f90ae203a3c3c8870f0d20864438820900722544014783912a1e0a417c89510e920b644a88508cd3221433444af908212ba21dc82f087520ae416843a905320ac21d48059062))) (q (q (ReplayFast.packedGroup 6 0x26a9adc33902ca051a0d3c46302fe46f2064c0c9034e05429acc32505bd4d5e0c4809aa6ab058c0a15353a066025a51fc5e1147d49ae023847104de49ac24b487b816602d40cc826b10f54d4694891a0a69f121c41e883510fa20b42ab85530332133c05c841b04d61664313534d836a136405c841b0ac609ac2cc87230c4d4d2e2b5846d092d4d264e58494a68f0fb41f48662a68b1bc42ec89e4a68711bc31784969bdf023c28c83451bdd102e23b840aa68311bc24a533f8bb608fc19c8805267b1fac946533b88ca0974050514988fe452299cc50120fd48d63e59037028a08940cc9234a5931eec2f9440b903a4014029840b0152133c9645337850209fc921887103a54cd623f842709414cce026840ca66308cc13789dea65f093404a532d82b2024a995c0b303a6017402f89eaa65306a47e4514988be10a4250484f8a5e452442753278d0219bc266522188821282359c3ff0d651ca62858461244109f613e822a823b06d47e440ff81fe1ca208ac11d05d6045218bc3170d7d472e22f91bc80c7018c8e5532581e64c8e3509321865241a2927c17f249d4c7e23f848109bd28fe392862086770cec51f531d85ae090c5ab531b8a1612142af531982c240ea27ac42709e9012e025830ea62f009c00a80f489eb136427a49b39366024a98ac01320894c4e030848708294c4623884969bdf37bc0aa530f89021282982c46f0c7a1252980d03704494bce1aa8aeca45f133c23b840a9cff02f44b74e75834243a2734c24f012932ce12780989907120c0594c3b832603ca616c68d0d7d123e1e6873686e7161c767436d95a6123c568436186da0dcc1b08c8296b730ec1ab8b5706a62d6a1aec039245e374a1abcc3b06ae0d746164c4f99662fbc2d88bea987f011c89e8072987302f401b92f3028d0dde1668377187e30e41b28b5698772d646158369187530fe1bb835f06ba2daa1bbc2cf059a30fc615837716b130c616782cd26091a6634c93011cfd1a6634a82411cd11a567aa8e748d271a4c627869518611a4e34c869318714c360c683a2a61708dc978d2f1188e30e41a98c3ea5e34bc461d835f18594bc61ac836b185503a607492f0a61311c405552e7884a33d2972d2e525ce3862983c18d0e1a14f2982c18d07da1c341d05303840a300a980c24d1ea94bfe41a8494a5fb3b3c7d58f3920771f2c802847b20754bee3d18837092907a610282d703d14be616b8ea6a5ef011c0298dd6820f041c01652f58c86193c7ce52f38fa21e9c04c52f18d560b92734c2511cd13d56122824f1ea939fe12382431cfd0416082802c814f011c05352ef8a961ca2976c97910b54bae2c38be8a5d3014c23b80aea5cf108c7c652e5883e109470b52e39f36068476452d388e21252656d2d3195932ce2e585b5196517262d985c90b9a3032970c46b09294b7e0238072a5bb1094023926ca5b705745a852d9817a4b5e8db92d5a00625ba969d2d325aa17342df8c04a5ab4b4c60985c719a94b4e2e485cf0b86300a656d2d3195a32ac2e28cb4995b17042e58caca5a72fb45f785bd17d14b463278884821b004c007810c8823137c20884fca59f17642378802a59b192424b4943808e250a2acc199099e1562965c24d0c6217d2964c1990ac14b1e0b1850502854b1601e8080a58714042368828a5830fd486452bf89c6105295ec47121d1150e029840c8a7b14f42208542a5770f2414252b988be0272947c7a3200a4a3c04952b7807a185a95ac48309414ace3928556a563065412b80a0a55f004c04e52ad87d20b02955c131085a021c25382b903a606dc0d88fe8a55305d4822440b80a6102a860c199036e06c40578fe904d643040e282baa54f145c0d68560a54b11e42f090cca547141489f52a187da075294fc7d5109d4a760db81d2825304a494dc3ef03a94a66093803f07c20fa41f7910100ae030c8b95297835202ca94ac1a921bd4a4e058827f02454a464d78496a27744ec0a8528f800202a2946c5db04554a2e026840aa3db003c00d851102fe055482280a30a7e0f141c38856a23b00f488e90628c2f11948f6460f8c1e110c30b528983fa1682943c1f304294a1608d85770f931f2443146d78a2e054a0fcc02d13ce07e418646d58daa1b5c22c5283876e1c9a940c1b3016d49fe1388228a4fb118c0c5853aa43700e42c3921aa4f71b3c1a0527980c2121c05a48f98d260c6c1b588f8a4ef1d0c93ac3af07ad03961cc80e4a4e7052c1a55271a4e22fbc5f585ab17d149c693885c50b7232a2938ccb30b5e32b2937c755063a1afc40bc81707ad49b6238849524d720fc05552698da61cd2933c45d093d29ce2808a72a4cb00e4861526388de18d424a501f84a6161c80f522387f2488a930c83f2019497e2b58490a4bb013487c8635243e220a92dc3cd0e71496613d87af201949060b89240a4af14ec2a184ff0dce4956401886b0be927062258933938224cc2af5253836a074a868c17521a149460ba924f8a2214ea926c0410322028a925c4c3098e46aa924c17721e1491e0c591baa48b14440aa5243826604941865241835a073289ed13d0f2d48fe0b185050a5904ee3f287a30bb609044148097027608aa91ec16f035a43c291dc1a9039946a630b86110daa46a28d3c517234d45ae11c916aa47312240da80b2a46f06d40e8523584d6) (ReplayFast.packedGroup 6 0x4aac70f8fb10baa08b425091e708be3b3c7459007144117562ea840d0575175697e92ab1c3e3ec432c8fb30c520ac49bd87230e4a3eac24084a10882157c26c92fd0cb23ecc31492ab1c3e0ac49bd8f93084617543a38b068bab3ec47c984230b3617549bf537ba7064dec7c953839f62479c767847d21c6178413d93818f6a21f4312537b9f62108c23a859b26fe209443e937aa5fb4aac70f8fb10c5210742138f9308ea166c9bf882510fa4bf49bd5369806a022297ec40d0cb23ecc97e84271f623e4c2cd87471576171458a855716254bf67d893690b364bf29bfc47526654da69558e1f26d23b3c20e842726fb3ec423e8f932666209c3db90e2a6d310749558e1f1f6218a49b48a1123ce01147c990f90bab20943c582090ba94dee2f08620a6d310749558e1f1f6218a413585e121ea4bf62138f92a1eb11d487a9332a55710b48bfc40d223531463f6887e925f16642cd8f93104711fc214881b80b6105a2abc57b0b3d10360ff82af10363e742068fa51046155c49781311c3d24be087841d08463e4c23f91e702563b3c78584a1008e00cc22f8e8b02d245fc0374557904610742068fa510363e747d886591f660ae415a82af25fa24bc70f84231f26479c9b48ecf03a63eac23e819926ce1404392855710b21edc054492f90363e7415a936b1d1608e46c58d89055e4a6c7678823083a10347d2881b1f3a3ec415a892f1f2608742cd92ab1f564d9c628492fa6d63a2c7d8805b010200fc4978f0aa65b1ea43f591a2a5fb3ec40228a111d9e011c70f936b01023a2c01f8f0b189708e4497d1a3201e4252411c81b1f3a3ec415a82af10463b3c4978e1f26d63a2c0988c4b00a63e4c214823904f63082625c2b903aa10347d282b510363e744978e1f26d63a2c01c8fb10cb23ecc0ac92fd030a3e0c39086ef049e026462587a10852207487c8f92a5fb24bc70f82b91b12362c84392fd21ae3ce297ec2b910363e74206892f1c3e0ad47d285051e164dac7459087033230be11c888e925f208c767840d1f4a206c7ce8fb105720ad40ff8047125e3a2c7fe845f014200bc0208159031205c47858f831e7202f416b850500f2043c0e9819902861f3c41090f9266a3e4a03cc07500f2036a497c04703fe00c449780730f321e8c8d0812b1e15208e2068fa510363e747d886591f660abc2418a1123ce02dc0da80451f2606647d590f908ea4d9c2808725104621542ab492f806211f40238073187e1e640cc87a3265a072a206c81b1f3a3ec415c82b5055e07fc8988e8b125e30bc70f8031081a074c0cc92fd1f26479c767847d187d4bf60189038881b387c018845b03fe043c99a8f9308ea166c026840d228b451403a4c2f826208448988e8b03aa28340c38f8305be3c2c12782d7085a30ba497d1311d163ec420e8e6508fe3e4c10e84230b36387c108813120b228347858f8305be093c16b8c3490370ae41578d891b164dec70f929b1d9e206c7458039125e3e949be841f1f2604c48fa81d502b205d404992fd0f414df601c84710c524df2497cd8b1b120abc9bd8e1f25363b3c40d8e8b007211c4314892f26fb125441b87a326dd24be6c58d89055e4dec70f929b1d9e206c74584710c52107420f8f9300b604c48fa80811f5600fc9b393511e15206e6c58d89055e0ad49bd8e1f25363b3c2388211057218a401e90b901364d7c7d2815902e2060c7c182df1e723c2c098881b26fa107420f808100b63e4a40dc2b526f6387c01e90b91f4a026c0c181711e7204c4785809f1b163624157929b1d9e11c440d857126ce3e4c7d98fab00a624ba9bec505092220dc42487cd0a5e43ec373833706c64bc29bdc2b9055e18a49bd8ecf24f23e4c2358421009a4df424a88390f3607fc0ea810f006a01d29bec2af26f63b3c93c8f93009a108423582b9056a07fc3148159110e3a2c898818902e2060c7d28f831e723c2c19c90fb00661f3c3e8879b107601d4248810f26ce494c7d5537b83fe18a4023847126f64dd4745537b856a07fc314937d013600bc9bd537d83fe18a40c18f0b00664dee212937988e2011c24a93778f3e01ca9bac425092a1e7c50250198842220c3cf9018a6e710f404f537180724dbe11c8094a6db0154508536b807a3ff29b4c47f261e136422084130ac2157c7f583cd0cf624328f3c061142140e6026842323ce40e29b3c56b0ada3e7432c8fb2a5370154108820f10e202c2522ce8b02da04c45228fab0a0215ac7ce842d010e129c0ff86291f6243047678483252a01545168f39010206648b9c03f111e3c2a860c275207e025a522ce8b02da46cc8fa8ecf22de3e4a1bec6ef06f9272e09889cb04663a2a506c3e91419272e1168d891b1600f485c8ffd013e3e9404d8f9d139615c42b58183031205c440d8fb31f563c2c7c18f391f2646cc7678053125e08c47af492f8a0a443c0cc90c1200644fa44dc03d237a472c04d84411f3a08b4885892f02623c2c11683511b12362c5228f390192226c7f482b30356072a44dc07f003601640a8929b1135291601d82d7017a14149ad87d30f9e1f7c3c381e1008a2912885cd891b16049c94c81d4925f11046c48d8b07f23e4c02d93651e72032440d892f02d63c2c093910b035645ca40dc56b10363eaa9b2c435001610dc9ad833926c71f4c9b0c7eb04554d7e0c4935d84ae)) (q (ReplayFast.packedGroup 6 0x444613790e9913a3c0690682a2893743a405390191d9e011c7808fa51f66126c3309111014e3d7c3148e6509023ec47d5826f0e4a17848d8511188c611a423884a11f3943a67808fa50e1a4064767934f032a118c0538f5f0c520fb482f93070a7e3eac27f81a121d21ebc3da87cd0fee132478580bd02920cdc986822d04064d72780cf0107da4064767934f014e3d7c0c4804726223e7422f904d03aa3ec4785810f26ee4442988cf0107da4064767934f014e3d7c0c480472622043c0958f0b113a4dde01987b10f36080c0375311a69e18a40e7819921d2401441a926b884a1252780c1891f663c040af8f0b00824ae47ce857120323b3c0538f5f0c5249aa780cfb320323b3c0c48f0103423eac9888aa0a4d749ac7ce53118ae23e7422f849b261d3c060538f5f20323b3c3148f010f5e4c443e6857125463e74785936788be413a780c0471e014c463d790050f9a20d49518f0b209e117c9888f9ca69f11f47d852358a0a0ce491a531b80be0a121bec3d306f949fe2f0927ea033029c24d901908c64ad432f52fd809a108498d50199f4a126c01a80a71ebe080c31490191f56140497e8f9d0ad611b49a58835107220b43cd93491f2601342108072a693121c0308fc9082a06642678554a5fb126c89fc48308be128280ccf5f040601a408e9239036a3e4c02f901908423e74821c45f261d406655b90470425126e01a80a71ebe080c314841d25fa126c7ce90191d16410c767913f1f56047491c8f93008a4c6e9bb8882a3cf12249b3513f883a410c767856b0ade3e947d98a2508c6062c007913f0892434c29f84ef22d31dd40ea513f814e3d7c31491e70169410e0538f5f006a080c3149378a033029c7af8f9d006a080c31490432032463c9bc826b1f261e8c767848700c220dc05c849508da06d47d5449b883a126c74580a71ebe00d41018629231e410c3d2826b0f3601cc022804714223b3a3cecfa51e164a8c79c449b8936127420e8035014e3d7c1018629209e4c6c785934f021e109c7c9804d0f3a3b3c9bd913f03aa062c7d2479d806a080c23b8089187e1e740cc87f722d144fe087937b03a606640d481b51e723eac284913f0f9e20849a4537b879e4dec50880b7001e071495c537b87f2029c7af862904d60a843f987f50fb603429a7c0a7269e3d7a9b3c1b514814d7613782a2a69f107401a8203084e3e4c02680750f2e20749a4d0f91f614bf60538069042e4bf299bc32705bd4c6e1169315848602840c48f82a5fb029c7af82031575479e135820323cd4af6053865ea3cf08bc8f352ab83ae00b28f3c2a30fe61fdc3f2883d044e10cc24a51398bc208e4885c62318a2089a2eac061107a4d3c43e84390c41029e05385d51f3a442c89c5127890a449a8d8d381015545fe26c931aa273109470f510b814e10748bf50ff80b6020a878c05321f1226e02a911d038602c2436c3390bc243fa3cfc0bd093314149ad40a78f3e3e0c24c8e8b0baa3e7431480a702e2062c0c18f391f4a3c2c4368837092a4d2c44284711f563e4c08e8ece90db141405e87cd26b51036436852e814f1264745879f1f06029c2068a95255642e444d8fa48f3f029c24c8e8b081a095c0c48a97152a076c2c88aa2814f126474585d51f3a1034314879f21e23c2c885815904ae026c01e8e1f03320fa4050913105764d247d2826b106a057c8028f39014e06a4767510b9e1605647c1816b02ba3e9479c8463144614440d58013227143c631485d509323a2c3cf819902b23e74020809b04ae41343f78f8326923e9441a8165200a3ce40d4910b1d9e4af470f479f82b21e7c785804121e24d747c150f1808205648278a2308823e9487881651e711e7e0ac879f1f0605ac0ae8fa51e7228ce98a8a228f3f05641f481d0893317547ce862909323b3c2388495106e20d441c87a3200a1e6c3cf8e1f006243bc0238159015201c40cc810f14663e0c1f481ce946705640b0816702da3ce47858a331f491e7e2ea8f9d08e210346c48d8b0f3e3c2c01b920f012608b40ac81671f060fa415d826b015a422e0cc81d08f3f00fc093807f008a02ac054826b0332431c15d81cb045a056404b44998baa3e743148d891b16422c018879f093220dc41c87a30f3643bc8d8810f00e201347c992791f920a0413f81a9023e3ce40ad8f0aa36305640ea923b07d23ce40b08f828f3f17547ce908b0c521e7c8f38fab08da15bc24a8fb3106e0fd43d181d502b243ba845c5d51f3a387c8d98fab236215bc9b38fb31f4a0fd482c813103aa3c2c8458a0d02b200dc3e88f830f4e32ca8d8c5d51f3a387c8d98fab08da18a424888370f9a04c4845d1b31f560154206908b1e164bf40cc81a923623ce297ec1d3056202c289ed13d00e14aae1048e1ea3cf06d49298489056202da3cfc0310baa3e74314810f23ce3eac91c811d008a3e4c038879f25c1479e2ea8f9d081a18a46c48d8b08da15bc9b384951f663e9441b83f520b204cc3d193371e16483c11682baa00f011c0188495106e20d441c87a3200a1e6c87780a900e205640cc810f039d27f6745823d1f05175697e92ab1c3e3ec432c8fb30c5217547c9842308ea166c9bf882510fa178431087230e4a3eac24084a126fa11044fe8ece8bab4bf49558e1f081a11fc2ea82ab0942117c745820904722ac22eac47f25fa) (q (ReplayFast.packedGroup 6 0x154108810500f6105c20a867902123fc2082c21124f20a0413f8fc9090e0ffc02a808d13ce225c9fc841b0d7207ec082542584b229128cdc4612335508e230860d08a614e29f6c43d27d9508623786350921507e23a928aa83b11b4a0dc5091005476e28085e123b55066237846b1f893d1e28285011e8d505e16982cf02a9215e42b8154a82b15bc249541382ea06a48229411803602caa07c71508ba06060c085110a7d503602a81f6a6af4d5c9a5540b8f46501aa04c44108a61852a03c8372695501623f90aea8074a440495401891206d405b53ff887a112c30a53fd873e05cc1a753fb8cda19ec2c9514f90e2453a9fcc6bb02120c329fbc39f02960e9a9fac4610e2a063482f53f3905e20d2866c4792199041602a808d1fd201ec08253f18d46164a9f7c7dd03cd4f063928b2ca72b4e9441a486d82ca21b29a2c255268907a601d81e8a2d700e48b5535b845e4e528e6c27b239947b6118935a92b3058c4ac4a3f88f228fa1b0c46323d90d5e1b08356a37314248dc4c3982b630e292ec42524b9486e129921aa107014c8415171846645c2257c3f9095d3fce3188ff2a303117c2524c4f8c9e4602527c255149d17262e48c4ea35b108c8d6535588ca4f02367c3af26a9150e23b854287670ecc36752b188c64ac29bdc45f014149ee1d9927aa1f7057c87d524d88c64932193c38d26f503a619380e881cb1a9c07253ed8896184a9f5c8770c494fa62f0822a948b118452253e78f061e5c03953e58f5217849b051c982f647229f1c4812051128e23f842909454f8628881750a7d4f7e2808554a7bb066484253db8ada4aca9cec42727394f6613a89f8a7af0f9c0ea53d58d521632268c03f024e13429e9c1ab07c207429e8c47f085239929e7c131141941962159064a79b15c424b53cb807a026a8bcd17901b54f26235842126654f1e22d92b4a78b05cc1a181ab029d4f0e0d6851702e605429e0c25d013d4efe22d9334a77b437c95d936ca77711fc20a48c380aa230a96bc0bd04ea4b5a9dcc837276f1f9413791f6a76b05449d9c44901654ec63ee87e687af204c1eb53afa23e20da9d6c479220540a622e902880ef428c03b50c5808e43129d5c46d0ad6124a9d4c23313bd471601288990de92a0e2008a828323118c0c880c50a22471492453a1806a4e829d3c46f0c5e125284ec031213a428c99753a587f214042398802a747108c91153a1841248a291ec51724794e7e0188088a73b11fc25153798412109401a9378a49f118c927539b89b213da9ccc47b01514e5e02080a2a72b1e5c80287990fca402a9c9c48109494e4628091daa71f107c87c538d884643e29c5c5d90c5617ca9c4c64111094dde13a9376a70f0e1c8c2443b8672178421d53398ad64b3c42393388d2f03140a742d98d2e0b629c2c54d01fd4e0e1908c2ca70301a410c537f821207029bec4f101dd4dee191903d8d4e41a2347c18d20790c5e3478316a6ab1d0c95ec6cb0d5d49be1e1834e9287250c877472792f21c9a915c03b2455473623e91cd221146c623e91b0a3ab20fc8db4ff99ff2079a8b9c68b24dd45be37d877aa0f70f2c93449598a0a4d544ac8096a07b1c3429f46cf8d9e1aba812c031008e475403950098f4240143d487eb20112c5619482e28f1b19543858612888b1154222853a844308843c64a458e2a184a4f8c23322dd235e46d88d7005924fe0d4817120f6027400d89f0925f109c253449b854a40f404c41f7807e24fa053d2bd0936387c0538f5f0c5207dc2348483090211fc7d88ecf1f563e4c13a902500a61ed43d8887d104224bc313840f0a962b8482a8b1493971cbc0db856483ef126c70f81f71f5646cc76780a71ebe3ec413a847d257a18a4216813123ea021c7c981ff204a1ed43fb82a3043a272c4978b1483ef4af424d8e1f014e3d7c314842d0262399425080871f4a117c0ff8e8b1f6207dc4e5856d148a3ecc7c183ed210e07540cc815922e6430476741f7a57a126c70f842d02623ec404380a7125e07dc10e8b14960f1a7436341f7960e021c02d841703ee164410a8b130662170c58c48598f6e21629bbc1a112de400c974535b8a0a0ce49ad90a524fd45ce24d8e1f23663eac95e92951e72142402a917301014dd60ba8f38a4c309bc930535d892e4d5e41b87a325fd1d961e986ef0ec94d3e01e9356a4c34984442431985460c641525311849205b404b52ff8072463a8c0c471008e08349ba50198e261a1a451c50b09021592060c57126a1012e06080fb02850126024804a8937126c74588a3014e3d7c01886290466463c3d2879b20320a8c135826f1d9e460493c8f92a303126c74580a7213a3d7a80cc0a7041a3d7a780c0610059228e3f987a3014e3d7c24d91811d15126e24d8f39014e3d7c80c8ecf0c5205c4451845f014208b41018fb11413453413a8f00914740647678047014e3d7c7ce8471113a282480c8ecf1f3a11c4314900525fd126e80c8ecf0c52126c7ce84711146401441a8495141310947ce48a3a0323b3c24d8f9d08e2029c4518f5e8937029c7af90191d9e126c7c193111e16057422f8a09229a3ec2504c0bd0066011c3d787b10f9a1e6c4b78fab090228242505311a6ce4c4273ac47b1ce94c4680c8ecf014e3d7c98880471f3a11c444e5311a0323b3c3149005106a4d9c7ce847124d5) (ReplayFast.packedGroup 6 0x4b8490f90f881b710b406d4ba98b0e2ea2aa5c5870c56300c66885b919a955264bf81dd132d551e33e87189137048c13f889aaa8b43347cb552782b6549aa9ccf051f363e34a9c8f32a5270fa402a942703524a4ca5a5543887a02d2aa0c50902ba0ce49b1c5e1046e4d8c839553f9f023cb47bd85e12a7154f67c090eb1e5954ee01c803b1ca154e61fc94ba9ff3059c16b8ff90131515612b9454a9b308ec0f25373807e48140c1911d0552026a185c20f042200f402a942705fe0c2c94d914f05524dca0dfc489037d01ee02a808d07fe50aca6c807a9a0f19dc2c94d059a0e341418653f1880610fc228861327e2184203dc42b00f554de99b8086975331645d485b918b53cbe0ad8f2eaa6b10b49e355339b82370c18654b5835252d2887c131221d232e33888ca9de71aec27c47918f2205840b68ef2aa631c9458e552f8992064c2a08327187554b643e8620aa5718d408255298e2a0602a93c0992523403c8e850198e1a0602380c70120310db61b68ad6a0ef19d483b4df98e3219bc2f54b61a52202525afcb61168615345af4de582ae065a262c4c5018e03c265ac5c9196a32c42dc8bec9bc7378c6fc815b1bc954960c287152965548e0a2843904550e561ca80f4aa4306144ba44b9898612e20d5c1ab068650ea4abc45b0a22255aa86c1852a194eee41087e68853016c21493ba81b7048c043406b83c2001c03580daaa3f08f47c342bd857a546617a9518aa3b10b4253408580b610ac042951b8d8e13f2205c48108155466179828ca0230c7c02390b7015207ac80855178a16061c29d5515830a0fa40ea55138dde29caa88c7090ef924b623f892ca02303ec1da9010aa1f03140b780eeaa1b0fa44ba52b388fa14240d092b2a0cb016c832550ba00208a2a84c19923fd43fe21490feaa0f10b498755058cb242baa81c339251954060b681611e8953f6a7e9412a9ff476c0b69166a9fb10f482254fb87ea196416054f990d640dca2854f7884e105aa36c6ed28d9494ea008281036a524491c805f0912490c8a783ef24a553d643e883d274d53ce4238a72a9e318b49e054ef8ade124265fc1ad21a9326e65f8cd90ebe326aa76c47b1005486690c85f8a9d70ad459054e985ae079aa73c01d002a0202a72c67d0e2d538e22d853ea27b011c89e414183320502a70c47125a620fc056503d8256061c264903d2965215e00988568817142c20554df8c5a1764376816713c951b6316946ca9bb059c04c54db8d6a1adc3bf54d993ce048aa6bc471020953561208a20820304040ea406380c61acaa69d0fd0f41040608081d0a9a313bc50654cf8cb2129aa66c5d90c5e17d2a65c5d90c5e17caa64c27b22a3454404a50b3812a1ea43f590b2a11705648455057824e415a9a2c16d2689531e92d81cea98b0ce40b0930122cd530e223843f0949530629c8905898e2412a5fc45b23ad52f6317846f020952ee0ad94a122cd01de101807725fd45560ff9154a9730ce4980543b82ea50eaa5bc3ed296b05cc0e754b3899214f2a58c12b030e14f40e7832701e552be0ba8511285152b60b486eb13c952ae2848c38a83711cca0d45df841a40e2283c5df0a0e200a086c4db02194176373905ca07f40fc997549d88de527290ad21525c152a60c6853ca2df0fb48b7549f808a527aa53c64116414eb628493aca94b01842438417276b49e40fe92ba927f4ed449f54a38dce3baaa50c479283549fe19c927ea93f12240da80b8a2071764881549d8bb2188aa4dc84d0bf152660cc8fc8a7bf133c0cc93dea3e747cc7e4549787da525627781d4a76b003c00981a902e24ed2a45c46d29154e569ca925ea927447c40f54918d761adc2b1548f84961bc42fc548d84e2178488b548ba75e497aa44d3af0929497e236925e8ed71dac47f548783524aa22a4c549092152163dd85f8a9070ef41fb54818d6a13ea81ed03d01e551fe1de8284a72317649c8547da0361f8ca35547b8bb211d440154798bb211d4414547787821cda91ac165246951d6370834ca8e70574839547185ae0782775c5db1dd551bea1c8599082d51b62ec85f4a8d709c4a34c231054947660bb91d888131884204854b0921519e280933ea673140499c54658a1210eaa31c505222d51863f290b2a8bf13bc29c545d8bb64e92a2dc03d08c646f404f819504c1516624a8a1f0545515e28480bd087551560c7809a964b17145944121965216e459240c3807e048406180f082f305e40aa545382020c32a28c5db0476089aa27c87d28715136282933ea897299c8fb544987860a12a1cc5e12871511e2ae877aa857121ca1554458496424aa08c489037a50440ab5013846a404aa21c26b24f151062ed81e5287f48942fb52558bb218c492a419189920642a1ed2cf10692026a0d886a86830d044048784a87714440a952bb9f924aec93c543984e2188a854c1770d2d1c4ea1b853b0e2642a2a1bc53f0a7a131c8545435889210f429f41bf80ba06faa19c3ff085e23421d3c3e9074d50c622084530c25433e02f90cea85f0a0405b542d80c23f240d790cea8571ae435d8061083550a60d48152a26f10aca144de382c2059c6f15045835214440ba904502a6006ca139136a7cb4f9404c5429826201eaa13c281036602c203dc07b010d225e12c87150c1d041690a849480f749e41408fc9090e))))) (q (q (q (ReplayFast.packedGroup 6 0x4eac6c195531a5e009408e8cf51ae20c7c6c7555380720254aa5c7a90fd6468c6c743a584b20e92a7fc517059e0b4ca7f55458e2a52a2a9fc465209d3c060c4933a85a3023416882d307fe3c0292fc17524bd30ae19c8c2a873b0b3c1668257073954e60b891bca42f485c90a51938472464aa97c04726b653a2a96c205054546b611c91acaa53080c559439d87d20e72a93c7a50f3653a2a7fc1ad02ad53be02394e9884a40b2a5ec2cf05a606a40b9814e874b0b3c1668715031a0e92a36d01b04e2519e3f182a2a5930b3c16692c8a5c30b3c16992e0a8c7176c90d541584e250526ddc2711b7551561378ae4a83f1ce43bc520d8c9e27e214fd20d053d50561378d38a8230ce46a653f38fa24a8a97ec64f041a4bf2576caed15ee0d7c58152618c9e49829f7c35f25190cfe19f928ca253022c89453a3848200c4212864102094a3e41b928f10690fae1f5871ea71b00eca745129807a44a29b9c83526854ce667a84211ae14b2616b833915d54aae16b8d6aa53710944d9c037136544a616882d307fe44a294ac17f24bd4a4e28b941097032e041af8b76a4bf1444a0b5175847a53fa4d6c0432555186611d93e8868b001404c4179818a0d140bc44ad84aa51b2249c57d0b41032e26b80ca863f00c4210804d08ea0fe44d68095020a1e843d287a3103a1e6c41b93c9283e01c4249861901fa0c7c4018117095a151c3e0905b09a5454601894bca28b1eac04b5139846e089a831d52d104940e602094549ff320dc92f4d7f846e2b4225cc837274d032e06584b89267112c26a89329adb195461c4cb3848252f261cc70908c2508c925860c947f1184a94461d8c3a4742514c7a1103a27a6026938c92c702f48b5489990fa28fa3dfc0bd06721e1c3f393e88f7308dc19c93e88bcb013423a93a2840f00d410345e3806a152610490388677108c0268209228a43e2103c253040302543d2879b26d102fe11d804d0bb2108c2c3862b21f2258c2f940bb85ae00ec3df87b90fbe1fac3c181e703c251449f480bf017616142c58201040e09e419d452d8d4e0b9a03dc5d908ea188ca308876804b00946c98025285635cc1fc807b1af646cc6c3852d1a264adc01e937321724d7c49f8d8b1a8235fc6b68d5102be4ce2296c0252366361c03d8d7b285635cc23a83f900aa00e42cd8635083e04c42f08239221615241358099016a02c421e8449033206a46a894ef2196058c6a08d6d1afe54bc82c41238b36442a06dc41f0a5901ee012942b1ae64db4241826b0d6a19dc33586b90b2601ec68992b726d6362c15482ab2a9501ee2cd8475227218ac8148d8a804b036c6c780db004a048c7ca8e8d090e49e401e8a2904fe01ea091c02501b632cc8d98f951f5a3c347e48199035208e4091452d847612be2ed85870c824b24248402581b600946598f0c804b036c1fc80251d1a4adc01e8fb1095e3e7c23591b321724d7c49f8fad1f4e3e14a338f3a895f4adc7d8823b00764db49b5826b04ae51447c285870fce0b5c9f7402581b6009486f8199047246cc94a81231f59009606d8f9f04720092091d0eb1e7500968d98fad08d600ec6c68d9102463e9c0b490950ad614043d487a10f4e1e8c3d587df274a212c41b84af0bca178c2ed852d0a5e12fc0128899083e505492f86f305ae553c7fc4123a3663eb402a942713d23cec28490eb1872066419c80b102463e124f4d29329f9036e02a808d01b627a46b883ff24f2279c135802f007a454468749e9811a01541fc847522ea00fc4f389e9088e418c13585e12536343c3f7809d013e35f40bb822d28c6353294dc26b0072454611c9150a2eb0b3402a808d1a7e45d46bb929b1a1e4adc01e8d8913ce27a43178447013e418c12b82ab1ad60b5c4e6529b80aa4a6c91c8d82a5370fe416782d300aa4a6c6a692e1835202cc2248156a53700ec2f08239297545d669f8055011a4db48ba8d0f007a4dac4f382ab298545d69b6826b047247443f587a9212a54d46be40db9966036a89bc5871641432e0b0889a996700fc093920521964a6c8ba82ad03a5226e01c8cb2881321f43e9430b8c6a08e497040db80aa509c06d803d0616226c03f430b80aa509c1858fe881b70154a13840926da09fc86f81af1fd2036a204c055236644dca9d84091e063e34741863527e609ac05881990352554a9f9d137047217848d98f912a4e089c79887e5035221dc8879544881344dc02a953b236620441fc859b081239447828f090bc208e431a841f0a9244e404c826b016206a4776816102c63bfc9e78f069057429483944098b360fe402a953b236644dc40895391d0a3a2431a841f0bc24fcc13580b10352397c284941b1056201441a882110fa1022a9ec54b0c414fce8d98e8927e64eb4747953f1cbd54e62cd83f9236644dc40895390c6a107ca9e553f8352443aa9ec055226e46cc89c826b016206640d4823929de3cdc0ad888f013214143d48fa30fd64f3c9f483392a7d53be87585e10a92026484a81671e6a4f3ca9e53f38e4a53bc9f98626aa7346cc7cd85e1047254e494994fd1efa53fc7cc55558caa5442aa9cf911e6208e4875412384fe0fa40c68123039555460cc90eaa2a317848a8454988de1ea43d087a310fa200c41b85490c41442e2f0910aaa9f17040f0554d8b7e17340f252e1883e11bc0828001243f) (ReplayFast.packedGroup 6 0x16dc2dd8c0496d330042e78cd296cb2da42d58b649693336c66c874119791736ac88fed19aa564c66945b38b6617345a48c0b0b5a2fb25a4c5af0b8e32c22e6c5b3180632ac2dd8cd08b672d242d985b50b9a32a22d9cb4917d216cc6004b498b5217042df8bea968f0eec1a44b45968a2d1c5c3855117212d1e2a7854d17152d165a38b450a962d22641c05f190556ae02f827f016156a6ad48f610c5e3d62ad4c6490c623e7a8c6d1fd1c2d07d6274841709bd07c60fa81f0933b26742af50d980b604c486c50ab810e44b4855918cab4f04c402d842b258929ce3758a72ab4b120c85755a38ca63e0a999c073266616d444155a18b5e01caacfc633104947c628891f0ab3b120c814559b8fca09c48fb521f8c6a487a0f8c1f100594fe636d8730a18f194c9ce4fe983e60a2a1f0c1312236084410783e1036e06c49fc94811fd10f8688d81312922074c86383e1010204347f455998e5e0f242b25597840a082470451eb8bc247aa879c27b21e540be01a902eab2b338c16155938b6a301283ec48320fa28428f8c3ff23e15646ac89593180616ac60555938b8a16e466855918b9616c42de8c00a3e311fc22c418f831e47c2895c47b225543d62f090f4ab1f08ac43950f58c6e43d2ac6d4d9244a404aab0c45f2a0d545e2649516a16b08248124543806242d42a1552b849e54aa9b9c1a914594b3e9679372a3f7466441b44c580da13f2061c31f0992061c06184c509be47ea8d2c3bf07ed400e8d290031ce932fe28b8cbea53705a42b5846d25354f9e10493e6a75f4ebc9c453978476442224fc481093d475e26391d6a4eb014c91551f188ca09749cb515f8ac2158c28a9560a10f07cc84343dd8796457a1ecc3dd05d20f6240ac311102a49d264ec73f193a47c465053e787f2013421093e6a03b00d4101901c8e7f1c8c39f4c978e92325aaadc4612ab5215e9588856a8370fe4a0d54b1899252c29ccd42b27314b7632092dca3330fe48cc4ff388fa3fcaac5c22f20350e760c4839cab13116c98754b3890242ba9a6c187296536b61098dac90f711e443d5223890a4d3219ec2c90679175623c85d480f300cc03c51fd88ea488a44cc5e123fa27a2412c9e90b362264412558785064db2ac2c17125710cee01a833aa767193c9a8518780aa06a49d99186a83b1784a0e5583808e09ec98455818a1649f2abfc26f08f606849db83b10f5e0024057518da25a44021f9c3f323195276317949ca27f109c89f547b87f251eaabec001201555ee91e8f2caaf318f4237859b110a513c41e55778caa1c24a18955aaaeb176488c9014aae7091c0f2546d8c6e51b287ac59b04e243d2ab8c63704e227e2965c5d9259555be31b93d8aadb112c30649dd879e27728fcc47d23f1532612094c8a827120ca09556ba1ba13ea896c013225940d60b49035212955a6ab48fb30c9a3d7aab4c6430c7e3d8aab3c16d113543ce87890f32acb18ac2cd85d908ea188aab1cf271eba068475b5561879624327aac2531ea9520e1de83c903a5339e8f88c9d194747c4673473f8e7e32748f894828e7f1d143a6873f1945557e1e4828a99cf1d5c67351f18eba1d248f854838e8a1cf464f51f18eaa3392843c3c927f1325e39e8747192d0ab6156832b29050a0e098842d010e47c417b833109fa13ec258931f1cca0a0c8d9805503ee137c20b84cd0cde4a22141c42d0262021c25382af03e6421c14155399d06014c72252878b0e029a8f8c131085a021c8e084a6a10f0ef41e49086a3830abc943436188ca54e214fc26f053e2272065c3ff011605fc28880cb08b20d848f8857d082d404603990112381124e0328492aabb14440bd853a8a3307f424941798a3205e2aadc7090a7d0c9e82c8187063e0c9ca59555780b615ec20b50b3849a09bc8595553a7f61832963c0bd258d21460be8850a09b063c826544980be512405b54458bb218c4a22548d837a1592980c26b260122f645e88029cfb18f4237849696ef00c404c4b5b845e52321abcb5b06ae2ddc5b7835516e12dde1b3835b16ed39763ad87451931393e73e8e4f02be3972aa5c5e70b014afe27692bea8c351843d7542d89065412a08c0b5079202ca9e9c18323794e66243942ca5c3058c04952c988be4e4a42bc17f0a22118c511853f27a6215a955c4830949485602393988fdb1104252422b8fda08aa861c03929ad04ee3d190c3000a04ea55ac6410072094c90d843302090e960308487082d0c7e0c3812b07490b463e681428427362416882131ac20c7c68792e7004a34bc11c955284270a3c20e82fd05f6084c687823325ce2ad402a91b325c207dc6c18d4d1a7e43ac0cc828501612ad61098d0f1a5e1876137920c85a336241688d0f0427119418f8d61042633d48de8f01209e05c46b58d3f2592353218fc31f059e46ec12d818902e22b34a088d6a842701a417e82f1059a0a3c1098203156a54fc69f8f0125550c7e18f822f1ac10c7e8dd8189046e35aa168c2391b120c7c1688d2f2a96483a168c31f241e1e8440e87a90fd600dc06780912aae33d402182d11ae248549e4861d1b1d555e90787a3106e0094aab8d60aab30b341698792a2ef45dc41b431faab20c7c6b05559807202543d188372aaf4c146c7502b807e40aa1d2c4c901e50c7e69f82f1063e35f41d2903c863f00e404a87a3106e)) (q (ReplayFast.packedGroup 6 0x36b2573c6611b1e18a469a827b08fa05344fc910b0b320bec17e828d0ce60bc432a87c50b362edc2158d9893f319846c789f9159234d467d8d1915c3468c80090e29593053432b80a7029a0bc433c86730cb21f1432b8683163d27e6330814d0d0619fc33982fd05f60bc433c8d7719ea195c32c858d1b1224343e28d9504322ea410482b704ae1c640e348f999f6195c67f46618c52198467a93791a5d227e3d487eb221119863308d8f04261764314921b1a1d19866c791290426161ca65886b103a34bc6b88053271d0d763a08c18829b0d740a68d8e86bb23e41ae9278829b0bec33088f905fa2b841788661029a194c33987c50cf2358417e821b040a27e444f8abc93f33584330814d05e20bf410d82050ca619cc3e2867913f218145d249f98d060bf45c5489f85e20bf4330814d0436107433986530f8a0bec33f890d1ac218143018ba717622d3c6d390f51a050d7617e82fb0509071e5f08c190e861d543ac8ccc829b05340e38d231b82358447c86610c520d746d0837713f233fa1bbc0310bbd0d760a681c71a46358447c86610c5219e44118cff2886277a0e3c8f905f60bf4142814d1ac24aec0e3835d113e2b246dd83769593141447c866105f60bf4142936d1ac22b245738d009593358487387a90fd6406c84e8da4913f23e433082fb05fa0a149b68ce91a4a345468e847507f2141444c435d91f235840a6866105f60bf4142936d2576120c05b81c706b90dde1318ac886bb0bf417d82f105fe06d40d48d591ab633c46828d571aa611e428083f9233d071e47c82fb05fa0a1433092bb26da19fc34185eb029a358404682f105fe116c83e84ff0a22071c6ad8cf11a0a354c44f90e6838f053447c82fb05fa0a143308483016e19fc34185eb011a116c83e8ae90a16284400792bb26da358431482cd05a62d240e380ef0cba1dd4618826506ee08141ae85872b192d262ed8b49186219725a4c2cf059a09941ab8cf31a163e046b790e728361e82574c5110a16066416782cd031a14d40c381c504ca4bc46858f811a9243ac69e414d8cc223e404686830cfe0bf417d845f050a17ac508907d001e289447c866109060bec17e8285016e284400792b9029a19fc34281b50a352b9e67c83f908ea481a571cc0316912b86142936c9567109c1d248f99ac20bf417d828b0cc219fc33982f105fe50545dd88f92a66194c48687c515c2372247cc679282a0bf417d828b15c62eec33086791566208c47c82fb0cfe3684329890d1b4e0814ad64ae38b362b8a559c8f905fa0bec14586610cfe19cc1788bbb156634dc6768653041a24343e28d3b17722f2c5e38747177d2ace47c82fd05f60a2c573820d17722aca573cbbb05fa0bec14586610cfe19cc1788d0119fe09d4329890d0f8a340c570cae115ce1d1c5744bbd94423ffc80a4bbb91f20bf417d828b0b0e17b433986830b1e0814a0a8bc0977350546b4827b1a552ede5db8bb9184231c430285ab18d92ee62d685b71852181463d4bb798de309463f86050b8631e25dac27508fa43a2330c66111f30bf417882148cc323e41028660966f21ac81b958a94ef0b34169902a8cc3198447cc8f91ac9198633088f9842617b432f489fa8f61e823f1d58b0fc60a82330c6610cbd1bce16782cd179e0d7c5eb46619b621bcc33047fd859e0b3453b82cf059a0d641b58bcc8de719e42f6873b05fa0bec16782cd04e20a145da8bb717422f0c304860517922f04348835f0d9a16b42d586f317762f1c44f877709e613b43fe8bb9166e23e45de46618cfe0bec48686610bda084c6d88d651b6e56b631482fd05f609c4ac5828517422f2c81b86090fe22f243a182a0895f15c42574b1f8b1e161c58f8ad516460ad42dc8abca4eb40049844afb884a2bea901d2030fe51eee80987bb27112afe2668410957b2b0c55f85ab157927e69b6826b13f132f61fc847724e925269b2944c8aab11b42b784971292155257dc03102092bd657a835315f50ed61da80fb061d04fe3f2911f001a04fc9464c9399261d5465e4ba597562e942db8baeab272c6458d873d16394fb632b93ed20512fc611a8bf0ab2308d41208e6aa9931cf4563473587821cd2938c2391d4141862448cde97e7397c743815f1ca12d562c38fa4969b08d48304aaf96aa2abc293852316992d565f98bfd0a4a2d525a7c7530e82318a557caaf169d433e288850d01993fb622e893a9e5f0c2486741f980be07e2727c2091ba107e6180830903f1393621f84510c2907e604681f90169337e02f80b28773153c1dc92bc99bb01540584cdb9ea608d47c14cd992f20eca669cf7d1c2210847bd4b8b8b4e2e2a668c5110a71200640083b2984f11943064bf18c62309a588c5a517152abe5f8852917f92ab621e84410ac92aae5568b11155e152c5554b118a9a153c5884cb5847a5312658c659094922060958791910232c43c881691e5d32c64408e4e99571764a644b0f82d23bfa07fc55101fd2ab658e8b0f0aa22ab2606c6b50d6e1de25f6c5cf213e3e0a2e7c6ef0dda3e922e4cbed196a17242db85cf18153016301858c98071d1c3a98cdc964f16d45934bed996a172466f85bb18252fae11f8e7891032fac4408e4d02ca395a440c15d11012fae0b3879097d31cf45ff4b8b96d249c25c3c1671e0d2da65b485ad0b8e170c6064b6996d2) (q (ReplayFast.packedGroup 6 0x3abc38a94a929c61124814844f08b601a404893c7266a13bc0e681d5035e0f9c86781f91aaa351c1bb8d5c83f306bcad2812310e2010c0fc4c219842056c79940e98e2a52a412c83a701d22832389cd4d1aa250dc38984c30e0130c6570815b1e75104e35d86b9082530ae38a870d0cb930a61228a0898433084611c15b02d23cd2610c16702b63cb42128c2102b600dc61193f51e4e3cdc2368c25848a193c0824c239842056c7938f39049a454479d4c2182b600dc0ac8c21084a3ce46598f3a98430fa423082590e2a4fd4abb83a7261a1f1c0368f3b1e6e3cf42b78725181f333466787551931300e197833109f530061cf92f11ea52f865f08c470e7a31125f0c7490e8631821cacc6518921d5463140f1872a03c25ebc6ff0c252f3e2ed823b0be51c4637b870315051bfe37f871115052f3628086eb237d2f2e90182a296b31a9c1714a378daa28da5a1cb43068e2d620fac2392399040e08181f487570eac8b94bc787a651a25e1c50b0d1d2f062418a232b4a44c45ddc00f17730aac05a4bb78a2e0542054c03b01512d3e13d823b23c921ce2ec8b4e8f57093480a886b10e640143d5902300024cba427c501109d2ece20f921e9733091c7a94b91848e080c5d0483fa3fe20fc9c44b8fa5aa39d25bfce750342142405e82d185a21eba289c4810a2611625bdcb8f16fe2e0c3a38b7a971f2e445cc874f171d2e463a4875f1721282631b820d14112ec631b8baa975f11dc8884bab8b362ea6138910a80f7166c138807a974f193c23893b909292e96a33958a9747011c96f87ad20452e863188a088a8f151c2484b8ba4ca1904a054b698bb608fc8494201807208025a7c62b2435253e871894f13d11a36119901a81ff1bc442740238d1a03fc01186be902f1d7c40b4b49865a1f1240bc31d102e30b21e4c3c928a52c7e34d839b0c1637742c6478f87321e3a58ac0fd02351a863508b1495e3052c1a3410b8d420ca417241078216041a1c4c38921112ba69fc891f0c252b9e37894cc959310949314aab88de18e49e649ad846e4fa21cec1952675019e1ce8d7700ce362433093a119e90e76091867f05f61a1417f839d24be42bcad294b3263e1ce40e08aab1b0523e628085e4873b35f447c8d8329fe35342828123073923e66be81230a020e760338d890cc233d44978d710bca363a033cd6102460bf417d85ed042635dc033825907d20b04813902880cf0b340338d3f073a0c7c6be439d91f235346b0839d1a1e35ac11e866119ea00c42f682131aee4f8c6c1936522ea363a47cc0671a7e35842f682131aee05bca0b82d3889240a2033c39d1a1e35ac0b380cf1ac217b41098d7727c6360c3308cf502460b3c16682d700ce353480183391a5e2dbcad2819680cf033c1ce8d610bda084c6bb845d0cc2048c34182fd05fe0b4c047939d2b3a530c03389ac873b17b41098d771ac24d9c1ce825b237634fc6b5817111f23532547c3930e3527e62f08475106523e616782cd046e0b5c61548258bb211f441947fd85ae2bc2379c2d719111986303859582461a0c3398d77042617b42ca8587294d181e091951c8b1f1664a4e4357841204f60b49024815302f411d9121027e1e1c3d787e7015204f494642198fb207820a6c73f19ce329a091c123047208640a68123045e08dc6af421984323c040a68123045e342210cc14d024608641178d66843308ec091414d824608ec0a68657014d0536091814d0bda084c11c82371a320e747be414d824608ec6d641239592163c109814d1b5a19546db82f10ce61f1417d867f121a19e41ab8f7d04b2048c01288f91b1e0bf410c820917562ecc5d7861f0e922e841588ba286af0d440a6858f0426048c01288f91b1e1a0c17e82f106ae169c330860713f20864104859b0ffa2eac60782b70de5181e0a6858f0426048c01288f91b1e18a417e82f11b5a195410c8db7041220942cd8dab17560aaca00435786a2163c091808d029a19fc33982cf059a0ffc243927905620aac978835713f236b432a85fd0c0e2a3c38d49f98cfe19cc32b86590e3119862c78213029a366432b8da08cb712240da8a3c8b1f0bec33f814d13f2196448681230cb60aac93c82b50cf2363c0128ae719f217b434186730b1e161c10486611802187c6044ae7829a196c155812313f2284402282f10ce619643e282b50cf2363c2ec85ed0c521a0c2c78b6921f2207c4d28ff493f317b4091814d0cb60aac93c8679004a363c341867f0ce60bec2c68d77267210bca0087390b0e32bc654861f18d9196e2f6814d024600946c7867f0ce60b3c16689f90cb635dc573839d22620fd438f92f11ad52b9e9738d0f22a233d24fcc5ed0d0619cc2c789f891330fe423a889893f30bc4339814d0cb21f140918679004a0bf410c8ba88247363c0a686830cfe19cc17d82f10246195c32c8679121a1f144fc858f014e36542c38c5918ba316c30f874918460ac462149f9824627e40a6867910460bc433986590f8a0bec33f890d0cae363c15582b715ce34dc6e28da10b3609ec6348c810e9231fa573cd8f15ce09ec6974ae399362b8c6494ae7829a0ad415581230cf2196432b86830ce6163c2c3866185e219cc3e28bc118f616e463c412393f219846c786291a6a11f45738d192252366413d812295cf198469a8d8f23461fac3d48ae724ca) (ReplayFast.packedGroup 6 0x3ed42cd88e09703062495c4b79847651025b5ce631caa057c74d4b6597022d8e1a9836b16f12d5e3d18b4d82ce226a59dc6712a8d1f263e48114967305cc535c1ad0dad27c622e8653255527ae3258f628b47308c2d18f069397166c2a1499d982e152c5fa49579ec209bc76848a784e25312078c0f501e24c8a421c47b2249208e318824d176a09d4000903e902b18243b887208e6711d487b43c9865e0f22358c6d30d361d9c38c42ed8a9625e482d92bd05da4bba34cc6d90e3d0efe34e858c877b145c244948c861f0efc1de80b681f703ec1d6830e8d271a2c3a986be8d031dcc5a4459d8bb62f2a2c0c60b215915fe29b857e8abb052c1e2838889ef0e5c17044d5807e42aa255c32b05660fda254d2fb012d10a634f8b48876b473c05c41ef8d6207bc1da43b78d7207f418643b3a7f6496a1c2cc91196e0d64646435f807239a20bdc17b12ad0c0e8a6827508fa478a171c3d3046251f2141c24d04de42cc2ed8001044e400444e41f199b2216a08dd36d03e64ef202bc057085a129c0538131085a021c08d9047094e074c15c82830606085418381cd08ba3fb4329930f13320fdc26f838f072619c4340859327fd015e098842d18ba021c08d9047094e048c141830300ae4b140e982b90bda2d340f84283885a129c09880870236074c15c9047095107c6098811b085a129c04381d30572411c0918c5d0606015c96285ed0b22098c9438ad4823710b42538123188a04c40438c5d2b0e046c21484f7180613ec4cc869f0ee21ddc32994cf03aa0d7c62d82e3042a0c0402c81c1258a05d40b9814b04d22d340f882831cf10d7e240899c85c710b42538131010e046c4cc8653014d07c60ea805720d24b141348af12615046e0cc842d094e04c4084811b0ce219bc98f8e6509423fb422f838503e2098c17184df035a157432e86c109fa1aac35284cb0ef607141f686991f061e445a18b6b06be2d5a171c131085a021c08d866f05c50e1621684a7024604c404383e105c6137a0f8c42d0262317404384a70246046c3388109263e3fb4337873303e20e1426f855d0cba1b048b74385821210b425381230262021cac3882323ea3fc49bf832b02e607520f8c11b026210b4043866f03e20b8e7f5882283e3042408d8671263e3fb42168131010e129c2c884a108be098c5a68e650cde137c14881ad0cba1b0427e84cb0f22065c5b28b628237042421684a7188a04c4ac38be10ca6533c0f886c509c61dc43bb81d502360ecc2268385012212ac26f867d24e609947aa80a705070564141816f05c64bc46008ec113e23dea141c4d507f20a0c2c083b708ea11dc76845819eb627c476544d59e623e447c78f951ef64d9423c83b6895704c421680870953208c7f5859d04290e162168c4517c207c427184a70ee211341d9811b0eee1b14a678653070a029a226c45b0a710e16098842d225a0e1401f932301e90e1609881d505c60e140a5817104ca4c2c73c438582b210b4ac3819726d6452422f822d094211a41c28f3107f23cb47938f371e6a3cec378850124a90e162268f911f1e3b1c1c28f56889b0fe41db8fa31eb63c1c7d38ecb017a4dda1dbc505267e0ec47a9826f1d810ece08d813117c210b425381f10eee075436294cf0212021cac38173108607021c2c5052afd0a0e79389f11d5d046e0988be1085a129c0f8877703aa1db43b884e30d8a533c329873b024612a462294e7010e317424680690a8a120482191f52b1206b44e584d5043a015c2c881f70b020b940cb868706a21b24372838510d21a4c56e82830aee217442d84ab12f21abc17482ed075e046c59c4283967630cc6208c4d01ae20520f8c42d17c2533c25386530e7604240918c450262021c8968c5d05061134246806909fa12c498f8e65094229ac266843f08be137c067803f03ee15140d689cb0aba07c402b89eb07e61dec0c2838904d215fc3648699114e2b7435783b3076e307a453c8a5114e12ac42f81150aee2cea5f0c109085a129c0918131010e1b1c27e84b1263e3fb453584df07c219721cacbe1072929ae9e890db09990c0e622830105f60c1418181d314d60f044cc8c610ce212c4a8d4c6189be4c7c2b2499989ee266427d4c5d8d76520262dc307042931162249220984347549a54b618a0a0594128949b0a5d0f260f983c8927706d40e74885807208e40fcc47116c1056e20e8ab4820304040ad81f91bf51c4e1298587243107e649d815b1e661c4c0ad8c2302ce07e2389cc210e26056c01b816702b231144424c598e721dea622cf2d18630fb486448859e7255a479e932f0f4620dc4428f3123ea3cdc236856f135f4cbc4d792cc8e27056c0b38f2d02b2056c6118037184230c479d87150c9e11848c787a3106e4c14442841d1e6214fc38984492aae5022618c15b006e08b404a87a90fd6406c79d4c2182b63c9a49dc10102b605a4067809102b224ec3c88dff026210b404381d5094e07fc1e783e90c523cac122908f25fd24ee080815b02b237ec22d8131085a44bca9a95071276021c0ea84a708920efca71937f2ad507e69e78f2c8203056c0b380cf02b2308c6188c211e5a07e475793c72b4a04046224c49a29e490c9eb4c4598561974a4b94a882035694091848307d228340e88101026606cc7978d51229d310e392847910e3166c83189e883f3)))) (q (q (ReplayFast.packedGroup 6 0x2d5437580a713fe16a42e085b48ccb199449c86ff179524e65e587590eae293407883bf17961d6405386eb16aa290a332c8b30cca23bc078872107362f2c49c85c313461d7c4c9493981e2062439046658cca23ba498c5ad14e90efe20183be8ccb22cc0788bcb0e4224c43a6839907361a6c3328935133e43744ad8950926b06242e14931916603c4390839907361a6c33287170da626ac4eb81df14d91996201858c8b8708ec4fe439381e22f2c227802913f630044cd89b5014e0fa433283930b860e2c1c0839102aa113ca718017005224c43c985a2926324e449a87531261170e4da80f113f60fa40538c012b2222fa1c9c3e9071e0e4cac885c2942f268c4a885c5132d266e19688b713f6266c1c78b490d3e10fc2278541180200a41c08155002e01b407b85a31165266e5a4869d065a22dc4fd80f1179622fc4cd823b014d266e60094c313362a0453185f113fb08e474549fb936a27ec21f8017056e027c0788977117d27ee078865d1369278e5dc88e08f231e4445949b5979603c4473863f0c663ec24cdc63f0c963e724bbc9fd04822faa4b8c977143a171c53445a38b462fca4b5c4c117c1258635284cc92bb3df419c8f3292b755240ec81db1391087e10f8a910e9e295a4abc95704f609c475b49559eb609bc76548f78ea627ca37fc7550eb22942361c2f5209116d620183ff183e27ea159c40307fe167a078c40307fe167c07842ad940e282c3a089f2843f1d643a18a5c81e3238407886c30b6a25545e582b3043e19344cd421f979603c466686c30b6a23dc15985ed14c629f44ff85b70656285c156821f05fa084c4848d76855b2f2c540873d27f6085454283011219087e305899f0d461bfc54182ad0db226d410f89e291ef313465b8a7c8b6b32044ae832d13fe16d44ad46c381e22f2c47b86b517ae32044ae86c3191a25844b885b50eae25ac305897692e32584531860b15021d6452649618b5216bc4b848f781e223dc4aac5ab0b5229f247bc3cf1796255447b495d8662320247bcc7911ee29924aac3cf17961af43ae8c7914c623de30593f08c071adc3698a828b73211447540f1856603c410b80570cc503c630182b30b7218240788205133503c64b585ad0b5625744b984ed00da25544b08977089e10fc00b802909e614e44b280f111ee148c06b8f068b73180c50c85b912d616ac4b9806d03be25522dcc5af0b72299403681d9139128664cb85af12a1180e301896d1771180e5838603134f2f2c0158017003e00a447788eb0ea6235a4cdc3ff1ec2166c7ab45c3934e268c3a989928567005c00f8447056618a432b85c30c0a266c50c8b07055e185c05a8c93195d28664cd82b30b86180c30283ff0806167c53c8bcb12da297c6318ca9143216e46114c63992225da611ca8906de280a5dccc63117129c67418a6f8b363a3252fc6050cae18a41ff84030b3e005c00f84470562185c05a8ca9143208f464c8ca694330ffc7bd859b1f09266e15985c30c060ffc201859f14ea2f2c4b68a710ea6291a4b6c4031845170e15983ff0806167c5e58a190b860adc30489fb14ea1d6452345c3802e0ffc201859f0566286430b8a5f0c52007c2238e4d133625b41578845016a29c42e18239194d25b64cd8a5f03b625b250cc2b30cae18a4228843f14de286430a82b51772336465785bb12d528661598a6f0cae29e43048a1899b3005c00f83ff0b5a16ac2d7895d12e610bc62dc4f300fd29be00b8616943328644cb8239046e39e250cc62907fe16b42d585af195e00942178a1921ba2572159c3ff0806167c228843f056618345378c5b14c616ac2d78a7d108a25c262dc5a918b616c44228a6494df114421f82b30c1a100c1ff859f14de297c62d85bd108a29c2159cbcb05664fc2666c3ff0806167c6b98d930b3618cc53742b387fe100c2cf85930c161a7463c82b318b629f45378cb78b7225c2646c43f080610042c991a89903114421f88b70f8a1a743064bd785e219cc3e24a7997962f5c6c983ff1ae61adc35a86b90b3629c453c874907d227ea5ebc2591796114421f8403002e007c22383ff17ae18a409186570dfe167c30a85930d3a320415782b9013e02d46498c8d195f0ffc6538cb70b363e346578ec6996f3e7c7688caf8472430a646cc8d14e9324e21f8017013e0ffc201859f1926268c2db899a99030964228843f17ae048c37f86150806164c34e83ff0b3e195c64092e5256e0ffc6548c938472324a640c25908a210fc5eb81230dfe185420185930d3a0ffc2cf86570c52320421792b7004a329c11c8ca99346266c2dc8950994f0ffc7228e831d1a54e42f0827b1937166c3994c9987fe4b9495b8c939d06107c7424c9192b61d544b94c8d94e21d544fd4c8192ba28642dc8a1497af0a3c0338bd698f331e45408a7d0eaa27fa63fc44f0052070c6f24c7b825603d24e2c9c50e9e275a63ccc79140e1d445014c798eba1d5c5444c718eba2942637c1631e5931b623b828298d30ce4a914c638b7223aa630c44f088e159262dc40318b625b42e085cb14be308c5384c5b880616c42da85a912e6308c4b54c4d8b6216d44b94c238d3a164a60fc29112b52ee600f8447177125fe1aa835312fd300e2e588ea980310fc00b809f071e02725ebc451087e09645eb4bf587fe2f86972943297970ffc7cb84030b3e) (ReplayFast.packedGroup 6 0x1fb4228844f0806100435a876d02961b944ed414b83a607541e2814b069e0cc421f84470942113c21684e70436157c18381c085db036439d802b002e007c01483250e461a4c203877b09da139c46b88d311aa152c17641c1803e111c83b81c103e602d2176c52305da216c2ba4407864a100c1ff82910246005c00f83ff11c223445fa80810b6e101c1e488c10c3e3e5420f8f9e880f23843918401003e111c1ff88b518c2040c46a84070aa23e422dbc6b50b6d1a4e06c840307fe0a443bb893101b21ddc19583250d961cec20183ff0522048c0158017003e00a421788f100d2238447588d7115a0c843498889112225e483783b9124e22d44609087162a2352354c0d90e76100c47a88a5111a0c5c2d58901121e1aa42c948f58d96036439d83b911ea249c48e88fc924f187c941432581b2249c19248f187fe01f42174325925623cc06c83ff0eda23c4499842f00fa01a40158017003e00a447588cd11ae2304456831d07561a4c1a8836b11222314837832505be033c08a493381b21db420183ff052224c647088d10b6f16dc475492b8fda111c00f80b503e6423447949278ede23ca48ec1f32abd245e06c840107fe0424a2384de8fdb0ffc20187ed0522238406c88f711ce16a62d885a911d625b446f48f78caa164494388de8fdb03643f688eb03b62fd432c94c283b7005c00f81da8fdb1af420183ff0b3e278a0edcc5b010507660ec81db118a482446f437f8a1a0dfa3e3c45313811efe53b92988f1b0da45b142ed8e820bb208dc02502351dae118927e8a271004289470184b21e3237fc3f913f11aae2418cb08d3f108c87a4681804a3842332c45d218d0d0e3a68342855b00dc15643b98e820ee22f8c47f29ed171e24192968b8b116c84c45b58d361a022a0c3c10ed502ee11d80ba8197109c065452980c2488a068c7dd01a1149622487ec80d700040354507846e1efa1ddc03729750e4e23c946486ff19f44994379806e52b21b1c2412a050d0e3148ca2855b0954a6f421f88f2141a0f7c3f928f107a612181e883d7497c86841dd88060ffc1484193889e10fc4a540fb81f6249c1b2898281f70de41b1892a81ef0eec191837f07ed03c618d840307fe03ec0f781eb11c20a4445c40ef88021aac26640d997960e4c06c80ef043e0ab2077c0ef01b20d0c35a819302b20e4c0788bcb089e10fc2018017080200a434d80f703ba2a0c38086d902aa027415941dd824607742f842b38566040473c815d1cbd0ace77f8eed02c2394207bc3430d3603bc0c9815901e2114421f8017088e1c8438b8def0b8d03be2da83430326056400b802901dd03661a1806d0686064c0ac801700520364077d37d01ed03661c980ef01b226f45038343032605640788bcb0806100437f8bed0742265434f89ed0a520aca077c3430d362f5c30140d98686064c0ac80f11796113c21f8017005216d407784f10a8203dc06c87570cca029c7d28529144d03660c98159002e16d4014834301de13c407b843f089e15044e98a2b01b23c1c2928a5681df17140c981590b6a005c01480ef0dfe03c45e587570cca029c78589cd01a6245a37fc44f087e14fa332c19306e224e484f45c5832605642da8017005203bc1c9843f123a274c06983691dfe0e843e393c320be1bfa2dac06d068723ac2da8931134e19941a182cd0d4e180a2dac3931796280c47b8393140624c40788bcb0be2180c35189f70b8a16ac2da46658326056400b8029128e1992498cbcb072624c484d48f791ee281a4a3c3931796233416686a70c0624c2332c0f70992199249ac6b70da6048c54146658326056400b802901ee1a941c980f117961c5c3698931126a27ca2f8c1231b1227fc323806686872f2c20184010ebe1d243ae83430d4a13344988a4d0d6e1b4c09189048687064c07886650e420d0c2f889398326056422780290dfe05549e187c68687064c0ac843f002e171c0788f0b0e42064c0ac844f087e005c014815506860e1c0518e512786090493489aa8dff056421f80170b8d19960c98159089e10fc29d45f1945e03644eb45c7813a168a159c0d91e0d077e20193d483bb25443b0874d14b9064e33288b303ba077c99181930215077e0ee86ff116603c45e588eb0eaa23bc5e583990d4e251c49841dd8cca22cc1c980f1179624e415981df18f2029c2e38a89139e17c44d1818d03ba259463145c783be2f2c37f875511dd077e15986ff1796077c2e38c711499171e3b0875f14f9077e5e586ff056622cc33289310d6e24e407884030802048c380895b0ebe273c0ee81df0b8e268c4b2c2b5031609a24adca5112b617144b2495b88060ffc14885ab148d24c64988a5d0e922942498c75f0e9e2a322e3c9650ebe25ca159c6ff01e22f2c159869b0b8e24c435886c712ca1d3c4bd4951950a1d3c52649318d6a1994201840117ae1c022e3c2b30d3622cc33289390b061bfc0788bcb0b8e19fc38c839b12b5171e35a840308021c0435881dd13890ace49c85830566171c4b885c7143a100c1ff82911261171e332844f087e13b429c42b392721994227843f12a214e42d785c7056613b450a49518dfe2f2c3ac866512ca113c21f86c70d3e14e249cc8df01e2164249ac74714151bfe1c988cc8ccb22cc33283930dfe281c0788721073624d44c446ff872603c45e5859113ee)) (q (ReplayFast.packedGroup 6 0x3d4c34383530db22322077c0d9119a01f400b843f01ce027c04e839b051e185c0ab93230e421ac434d8815118a1cec47986990e3e530c47383af11921b2407740e781b201f4201840101ce0a3c46681570d6a1a6c1aa8bcb0ee21d9ca6188e711e6019c1d786870e221bec36486d9119203bc99088c482af00ac0148017003e235c06c88cd051e01f4475875f1796040c46282cd0d4e180c47b877e8207036446688eb063a1d7c03e83171126165c1ed83d5116a23242ae88b306d20f62077c35307aa3df47c188130c5e1c9a073c0d9119a03641988bcb01ce536ca6180ef00fa040c1cd81571ea63df447381d98c923e0c109871082af01f4077810301b20cc45e580e729b6055c0ec871100fa0e6c46488e70db21a642c0869b11be16f447541db80fa23244739387053223020ecc2cf1191055e06c83311796039ca6d807d06a6055c38882cd1189055e07388e700fa040c1a988c509ee077c45c85c111bd040e06c83311796039ca6d807d0806100414e8d610df61c4408186a70d320bb2084c3391e51040e073829d080203641988bcb29b601f42018d610df63d4c388897f02061a6c1df86990212260a081c29d080203645e594db00fa100c6b086fb1ea61c443bf86030d46040c084899f0b7a265a084c367032627342f789c88207273c1b389a281cf0cc45e580ef00fa100c1ff87710ed20774084829102ae036403e844f0802007c22381c10aba074c2b280e7020623ac47988b511a6076c46a41c18056005c00f802911ae23ac47988c903822314400831682af01f41cc82e082131544198807d01de04241cc807d0d4e2f2c3b8812320d215e417c871103b104261988551179601f43b8812302ae0424351870303b1076e18e802283b321a450b41579796100c200870b0df621a435c8ca8821303bc198855103b2076c00b8bcb00fa1da43b8801f07fe065c26981090d32194c4b5410981de065c227802918fe055c08484f883b7005c0148c7a83b32f2c03e877101b21a940ed80e7030a0cd40ec4579880630120ecc8bf03b222e22a8c07d01de0e6c48a40ed81da076a228c3af111225e40e086ae8663036422888cd0662236a228c07d0d360d521d5c39b11d90d5620388da853b22fc14e88e685db3d4c45f8355119103be06c80ef03a9077606c88cc81df0bb403e844f0056005c00f80291166235c1d5840717961c2c07781231ac2505c47394c31b5a55643248b6b0202350a077c02b0052005c00f88d70756101c5e580d9119a0d4403e840308021bec30186b511e623ac1d7881711a604ac07781dc880f0364466807d0ec21d3c473893511e50eae06c88cd00fa1c1c34d8bcb06631d7c47542ed80fa113c01491c305d90c960158029002e007c46b807d089e100c20084470c061a1c4798a1b03823e02176c8811165077600b840100521e4c26640e781ce1a940edc4010a6e133207ec69b11d5036606c80fd00fa1dd43b98c0311cd070617681da81fb01f445c854103ba23cc47081c111ce0c943b980fc864b01f45e587450b71070603e877501b101f603e8017003e13040e043218a3e20a20e0c1c108060ffc06c8bf50ca6167c470807d117216bc5dc83bf11bd0bb62a2854b021223520e0c8e705da070447542ed80fa172c45c41db8a9e22d20e0c07d2986076c5fa41939f06090c34a414bab523d7a03ec07d03ba239c2d488e081fb16c447540fb84e209ec75d407d91de10fc176844709421fb407d807d042d03ee3f682ed087e111c250814b0656113c06c876f01f615940c983e5003e02cc7f486530eee100c1ff829101fa164419840fd864a0364246873b064203f20c9c40107fe0eaa07dc7ed029603641f68193080e1dbc228844f0dca1ddc21f82ed088e194c20183ff0522048c00b84010052071404e853f01f6286c34391b50f2103ee06c83ed038a0c941f2848d0212099407d907119b63e044c681c111f5042620083ff0212137a203c44f0052055c0e28154832703640a583ed07ca0d243f682ed01b2052c19581930ede1ddc21f84470942194c20183ff05221004336858d080e134c1d5833089a7113c22381ad0ac9101e06c814b07ca0fb482843ab89be0c1c4844331947228ec2d58a3483270364176865302961ddc19283e50fda41c40c9432588061a2434586910b1a29920c9c0d905da052c3b7840307fe0a44246877703260c860e089210a96242a0e0c32101b21cec0e08889112225e442f8325148e29744d886cb124d0c9606c873b0a9615342bc894d0a4e071449e4321951a152c5284193888e007c05a80d902961dbc3bb82ed091a1cec20183ff05221fb407ec8eb01fa244c49086a9121503f607e819303830c8435f4193911222444bc905b10be134c2bb8667148e297449389b082970364176848d0806048c3f68401003e074c0a5877b0d6e0f340c9854524721cac0d68fe90d0e1a241a780d90e760c9419888eb0d7e224442f857711b5064e3f682ed091a03640a5877b03a6245c46a86530806457492d866d0d9216340e083250662064c345869114c90cc6190831b1405064e19280d90e76064c35f88ea832703f40e9891701b21cec3f680170802222c448883120de217c08b80cf09f2133428e8a23032615e437a826513e60dbc4c94325920e246448188fd06b20eaa0e0c1f32119052e17680d90246) (q (ReplayFast.packedGroup 6 0x123495b8405085e096c30b8f0115a200bc37480bd0a0a11ac1fc86f5009a0ebc11090fa8deb08dc70846e98d1608dc77f46e5a4864caa358c6412712088e2c38837134a2f3a081c2231e4e088c081850508d60fe49d78f5e875f013423587cf0fa21e6c410883b2665040e08180bd044600ec1d7803d007602f428283f926aa3d4c24c86bf05ae08dc3e980450fbe477426043afa7ce380a111c1030d62088c32783af1e71088e96888370f9a43ec1fc846b242220f43fb864f040a08bc11146b182061ac496888370fb61b94102803b007a4d543748f2c8dcb1ac496888370f9a0fe4235921121f620f43fb864f040a00f437246e9848651c2372c465013e08b4111c22305451b5632494888d971ebc006c03b0019040e3458ef702061a2c77692d1106e1a2c28286cb08d60fe4368d11f1e151b2e327868b08d600f4232809f045a2eac78641038d163bdc34592d110721e6c0818de68d7f057405e83390f0e1f3c83943ff80a60ffa1cbd24d08c60c7c9a683970d6d1a2e3f7868a8d6f545ca5889bf20791a5e0b891a68d17107c34b868b0d6e1afc364c0251d951afe34b868b0d6e386c92e8fa68d6f1afc81c8025256e01a4147846b0d6e172235fd53f091a101421786bf20720f6c340880b1f050f6e23583db08d6029c70f8b0b009a53a41048035046e487235fcecf1016377a35bc3db1d811a2e34b953f091a164434a868b04f219042c3865f16411a2e32792d1106e20f44d287f70d6e01040c19205223a1a2c04d46b79d9e0dcc80946958d2a1ac62468405085e1abe10b8205156d0bb675b82ed1bbd1ab61048c3e8d33193c56046978d2e54fc34c86ad107e066434c85910c82060c09393cb0b0e072c15b8b208d5b1a5ca9f8d8b0306049c3df81d48d331a6441f81990306049c0e646a987b63cb234cd2611ebd1a5ea9f8053008211ac24684050306026c116842f0b222c242c38e1f006a53a4104921d26f11a56701880b1ebd1a4e2c892ea8d1b145422c468b845a4552344d1b31f4519a67c2944d1e75199e5f68fa88c0712340a588831c0517be2328fa48b0b161450945c984f2387a2dec709181a30e22dcc5e70b0116de285848908b116c61638f5c8b53492c29c458b8076141a29dcc5121990b2638791d6827f08ec09f426d848e1f94324846b07f214ec94682c91b2209b22c2c22f04de44ca0bec25702fa4f2a13ccecf004a3d7a0edc3f903b609e2281c25115cd09b63f289a5048e176c8098eeb28a2447c94692110b0a162c374826d0a0619a22cfc013241516761a08496889f014c227458f80a600e420f846b0472485c04a4017802e28da083c017020d160600b919a8aff005c4f34579802e1b5222cc01708b100b600b802c8abb176ca288a67080d1546123859c8a77091c23583f92b162d6c3f59037107a21ac966851f299914de98284f7906e134e3f2868c88a309ac65a444f84f61784399444784622ea221fc237221110de9ac9536880f19047fa4403aa9e4e32192c5db046e0c92200d10914ce53321ecc63d07b10ffe96a917a87b7190420f829887b309d493643d58ade2f1c50f8496877f10dc91343af8b0e1eea1c1c50526ca445a1a6c6e306990dee280856b0a5d0da610285d286ab21dca1c41418fa2050214ac29506f50d0641b83358fca562a198c22f17550c96a1f938c84571784282833904561bfa0f3c23b006a01342108837106a20e40f3881d0f3656849e4431d82ba2dfa182c23705950c0e11b938c84fb08ec2ed827d28a109e63f289a5047647449f4919916d209e4368834085db00d497e42cf82da41fa0f3c5db134a1f6c3f285f727de079a166c63526f10b2e13d927522110b1e31e81de853b09ec96e4299892a20dc4d28b6885231e8c41b8ac883bf09c4101822f174907760b7869683b70b2c3c141d9834211ec0b191c683831bc45b040e18bb218c418140df81c2000c06f4157872e30ea081c421203903f65928b2081e332b448885c881df018493c848704d6163c20d40ed884e4c4a073c0251ead039601888a116ed03661288b9880fb255c806402b8a02522a014c2f9060a0fda011d323030a042a00fc3ed0f01005e06c88cd0056005c00f802911ae008c03e84070ebe03f2011c0e700fa03bc29b88d3080610045e587050df20394462831101da0d4c46482cf0aba265434388b511e61aec35a88d5004623aa076c07d01ce1be4382870d01d903be073807d089e10fc459853b0d4a0d545e5870d0df20394462836901db35ac19240e580fa039c37c87050e1a100c20082cd0d0e0be45ac80e509921ad477940e5889e10fc072838281cf01f400b843f01ce027c04e839b01b2113c0158401003e111c01483ff119a235c07781030c1220541d588eb0e761da435680ed118a070416383170db215749c388890afe22d42b288c120b6234c9c280f111aa22b4274889481db039c077810300fa10fc00b809d013e0eac3b488f301b223341cd881511d61cec304802b0052007c46b86a701ca03b438f88ad11a61b242289382820700ac0148017003e235c06c88cd087e027c04e807d2986239c3b08bcb29b6040c46280e509ee01fc5fa410381b223344738761179601f400b843f013e02741cd81d902061a6c0ab41d980fa005c21f809f013a0e6c0ed835303b23df20abc0d9119a01f420184011ac2) (ReplayFast.packedGroup 6 0x1d0c5ff485f883a09bca704699841a1a6241fcdfb04d632d47084831807208e451089b710621ea241dc4cf0aa520c62199140902f08bc112481582d6544a409c26b293d0b4621282d0901f0824212804723252036a21920c90173cc47c890eb1e05200632793568fdb47d476647bf848a07e23ddc237045e3d4a3c9c7a3280e3d720e5c3cd03951e4632789ea8f13192c0fc478384be183a3bdc56b0a0241e49a5477588da11c476b437d867208c40b2837d297220323b9cf331f3643ac7824771a7fa0e9a3b7c1a125451db63358d06880708dc16b803b08051da6230876182ea1d82248c5710c961242110c03b067208dc35f80bd04411d9e08089628ec3144489d43ff87fe40ec00191668e57059473140d1806a0342393c10102c23bc238fc03729b91c461168249148a3df2262d34d063e04ac264870909891c3e264934d063e04ac384806d085e13f20eec1a903b91c16062816f22010346101889d26b61ec4068806e8d6f1014382842f25ca01c435b8f7d1d0a096c6bf46b78d6e1c1e0c491ba8e0b01c495b8e848e0710bc5ae44cd8cfa19b426646fb84de08bc87441218242172c59346f5840a3d4a36ac209040a381a368c37117a9053e00d814e8d6f01c474246b1845e39aa357c1631bf50f260e883c903a90d5626983548d2b06341ef81ce8d1b05b40b481631f0255ec77f468b8bd21a32198cc510ed506c63278b1680e301c419885e303623a32198c33100e206c46ea43318d2a06c4038868b06611a5602981b100e22ecc746468b804a3912198c1b100e20cc431a864f1ced0cc60d8807108d63a341988e6a8b1f1184264955d0d6d04b609683ed030a07520d8d1ad0b1e06c2185c1990a0a30ba0d8c1b1061638840128ed0836306c42c7823908d6107c1688039136e380c7ad8eb70ad646cc7ae42d1807230920d8c23905a200e420f8ab5061611ac04a81050f52192c3ef858f051e084c2e48e21004a06c40128d331da60c9c6b68ea70b064e32168c30b0472107c01c846b020a193c7b041b19d824f3c6ef412585a247fa086c125036204322c2c50f08b112e6147806724a510369d5850123f50cfe0cc90fc8647096495642ed83d6040213ed2c3280d09b676791b31f5507b64ab80aa83cf175c22c41db8ca24f320bec56f03f1054e0b695128207091401c86510ae207e2038c15300e205fc20f810282a7054c0388463237a1a2c24684052562215c081842119a637ec1918de682a7107c03890b902061a54038851108c6022c2468405127e054c245845902fe14442318a3f0a7e18044e191c282a705fc288955b08c6417cac093f5035a1bf40a991ef168e158c27281ce822715bc7ae4071883e01c2088c23b152d01ce280856b081a4d2a038c071067e040c49f8eca80e309b419f81030d1624fc0b88071237605f42c883730d622a8c2c28eaa80e3040c0b891bb127e3b3c081893f1bbe01c49d38ed080e300d40268103127e1a2c7538d2d1a620a3c09b8837106a20e43f2881d0f364f24038807303da044c08881ff03ce3b0412b83e9058a09f431481da84db0cfc08182ed0d1624fc0b883610b220dcc5518eb71d4e3b3c0b592d11d8209b441b42ed820624fc176426d86a209b219fc05302060cfc5d986b1097116160b58f82897305c48dd8fb0867f1ac419f952f0bc63d8219fc0530206498419f8bb31c1d0cfe1b08f5e82071ac42c284b9067e040c34592471dea00ec10493690f324ac43ed8f8305ae1a2611b81e08b0b0cfc2c28f2689730cfc2c284b90205180e31a83da897342e40c58df723763802203c5db0476101a19fc6890206118c345846b07f2062c25c80bd0c064ac451180a1005e08b435786d1009a04fc41b833f274e0ce47c246d183164ac485c8ddf0d020c8e0ae82d715360b7e99b82df06460752301c6af020642e434485850c0614247ae91e71d6d180e2f683f91ec250f430146af80a612e4344846b07f202a225cc10321721a2434584b900a62ecc9c488390f364da46f944b982061a242f6868b08d60fe475391e71e12142478686d109711a260818405031642e4246842f0d121b5435786a88dab161436a8f531e023d7a36ac689091a040c85c8405085e062c357c15d153d1a262c281030d161a22354d2b1248e3e0a344cf0b248e3bda223c59b088d1616081848d21721014217828f0d5d141e0ae8aa4889f38749fa8e1087b7166c227429586724c04a0042218f1210e49b0410382063cd43458f0708d60fe4110829507b60094765805301510f6e081868b1e0e3cd4110829508d60fe47ad86d5174e14243448eca852b00f405e8fa50bde4adc9aa809f237a3d6c7bf822d02b20b5c19c803b04f23b2c8d98fa30a12051c3e987df0fd6203c0f08295044909e601d83f900a6161421c86be8443040c70d880b0d16040c7838033009a3cd41fc8fa51e023dfc2838fa68207088408182791e7211ac4058dfb007a4d7c35443afa4a63cda13cc10304420a3c1d783db007a4d7c01e86f5008a000402984c104f21be60ff92288deb141423583f9275e3e0c01d86be87b70ebc0af848d080a10bc54f8189091a1014217859116120f6c2c38f828dd3161c70f43af8d1611ac1fc8f0b1016379c01e935f289a3bfa110c10304424adc345848d080a3bb46fd8f011e5a0b5c2178aef04124d6455b42218206)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11843df80670666053439281030e76009446d90451efa0e1439d8061273249e4a1383ef20ea0ca239ec3331eb21cf4199814d0f9e040a41dcf470a123d121c2c42f25ca32e48ae9477123e0e123e7c0251f1a567c70c473d8f7e0ccc0a6872502060184243883b0e7a1f3c7b5483b80c21c9439d94270e6e2cb2194cca11efa414464785c106a60ca464547cf8a02178443d47bf8c6605323a8c48700c218e42b784790e4a20f441a85d510fa20b42cc90cd083610e441d474d88565292199c1030e761d3439893fb06651d363a8814c8d7f0094994883f24f11a760388f5686830d1c7e443338e6e247c83a81b30eba02da161d3511ded05367cf814d020615bc236865105864d747c28e8d07a624fc79d833915f20ccc57f42c3829a1944236856f1e024d74746414d9f3e040c2b7814d06820b0a2cec2d7046e142435f833902ba41cc3e988910f9d0d062368f611f0a009492382371c423a3451080350f4201c44db882d1f2a107499493490a123cea161cfa71ec23e144688e8d127e54fc8dd8f3b1e1a056419c90fb253e544a0a6cf010e763d84746825907d20c8c83a8239159e2b743a68ad68207040c7cd8103029a0b0c3928479068218ec07d853b8bc2234cac54341829a040c7ac42c39f3e040e0a6810305860d0485c8f011f023eb429d8ecd0c7209d45e383350fe514ee75e88d51c150d061618fad0a7616741a08ee68b3b14ec0a682c31f5a18e413a828715c914ee0a682c31eb90f563fb946a85870b0c1ea863908da15bc2ce43d5829a0f5475b44978bc209ec29d843e87ab053408182c30c7211b42b78497106e1f94780843f1ea507b602381ec8587040c0a68f610ca211b47808f8512ae0f52081c1031d1205340818fad2ae23d72081c14d0ade11b4161869d02051e261438b6c8d3b18e42ce4103829a040c16184610d3a390c392863908da15bc39d8497106a20b49598e5b1992247c9f0469d829a040c16187250ade3adc01c863908c21cec3c481f8858711b42b782c30ade3d843288e8d00721efa1a0c34115550b0e75f8e4b0ca24d72081c14d0ae227540818639092e20dc3d182c31eba4bfc74442c38ae20534081863913aa125c41e887d029a255c95241039ec23a3476881031f4d05360a6924723764adc0b882c30d390e4e05e83928d3b1d247cd8ec91f3e386434e8f328587053430b802f08ca1cec12d8ae9237605c482792b70e0e491c1618ecd1f023eb446a8e1c85871d447108ed11f4e3e147868f3b008e140411b93650d7d05361618e850586227c0a648d5808e0c1244fce891d1a15bc31c8e891d1a1c94230873b11be3322161c2c31d923e6c7cf872508fa235446b4789845a2ba466442c3829a236c1618ecd1f023eb4127889f06bd0b0e46d856f05861e2246fd3f90e62247caa9478980723b447c2824f0f110b0e31c87250585236e2308715031a0964a18853e8c1f38849bc8ed0829b05343078e9d1d421c9431982c2829b183c0a68f9a91af178413d91a311a7314431242c385862cb20a6c60f1f32053442c8f7c8c1f183c1618e890ea23a32307c14d0586234c7d6863908de15c47d1868d0c1d234e46887518c724f02161c73b28ee1cc448f90750cda1d4436382c291a33e9c7c2885986be40cc0a9414d8e760532422d2c327d51b7e23e85e104f608dc88b469d9cea2164959460f8072500a15ec505206905360a6891f07d217041f48259057a0532162c275241905360a682c50ea251dc3c886de858b0534459879111a5053612c83e90c1e4fec398814d0d3a0b123c8c79111a10af642282bd116d23563198f9e8ae315c42b78fa291a72cac5968741162d2346319864d1ee123364499051011e1162459c7370e620bcc33687c48ebb10f4ab6474b8eba22cc0808f128e8b1d143a58b290e8e2cb23a2cb1d16321d1458b48c9878249a2438c47510e1100611d840080f708d403d48c5845e2ec2460c489138d12de00984b68abb08ec2ae430785fa0c1a3bac46b0ee90b2623082c88bdf118c2f748bf88c24282065c47f019501ee318807a91731cec5f642e38c760b8a183c3071e5d22d623e91ea91671d740b181011ddd220e2b593b28ee3315c620874318a91d767498e5302be398225bc4b7020d1d6e79881611ef50b165a48b070589041e08384de8eaf08cc747475191061d443ab875d165d1d46580875116051d4e60c87410ea6306a3a4cf990ada3e6a39ec73d0ada15c47b6473d9ee615bc7b546df96522cb439e8b2a873f0fa41cf83c70dbe1d223a5c75b0e962cc23a4c3e90ee117062e087490eba1d34598472b8e563df23a4cb290e922cb2441cb2b16521d5457f435b86b6220a456cf5b02da39aa1a1c3431ef922965b28b6f16ea0d645b848a1839a46940ea489d958a532456145cb98322fa45fd40f3899603ca1b3cc0f192e332c3a18c948227044c7b1435b86ce0d6c979436795d60d9c57b45c195fe397458040fd81fa172c2e08b2286d72bb457a835906d62baa39fc3751ef91cae3958e9b02d63952395c16d02ce3c5a1bad5010e563a6a1a1c4251c21053639f814d193a0d0c3a88ca486df0dd41b78c848f5b011c23d92df0f5a02aa44ac15d1539105e20b84e10835224e371834891231f7c3de806a910322045ee488b879a49a2444c24504de4022441cacb159a0d4c567488197fa) (ReplayFast.packedGroup 6 0x8c098821507da05cc385810b0395085610a8f9a86970f04a0f421580463df47cf8e851f1a3e6478283f901eb00dc8ba40c79eb2410476440b18c6e111a011cd7b1f3604b442f803f02623df439f889110d248144618055043a02c40e981b322c2008c27680c727f6496c1a5877d163e0d6a058c3e5038a41c405840c7807e023402a857f240a04c40e981b322c2008c36086c5042a03d498b81f3018e552c05a86870dee1d72453c7b725d1224601f813114ee07541f983e5222a08747ac8f9f1f1a18dc2cd8b9290d33df439f8f591d0a3e347998ec904920ffa42fc0c502de00fc09892a107e6440241fc193032a3d7a134c23f129106560c98f6304d220fc7ad819520d520fe41f81931eb215acad48b1689ab060c09384d48ef3107c7ab470da21a17da20cc189186109a641f870d04d2064c7b188d1083223443bc8e708833064c20c883f0e1a11b43bc93a31c111de62b58641162d138e98384e3003d106641f81931ec609a438687790832007c983869d00b64afa3bcc6411ec23d6c280856b11d51c360c98f5889c74afc20cc43d08921a3a134c193107e09a47ac846d1cd64e8c701436d8d721062134cf5900e239ac7ab824104d210ac1b642838c564d120d8c4232515064e41f81b105063ecc0c984e3032b065498383ed114d138e41f81b105063ecc0c9851d0bde294a0c9c1930e1a3e74236818d07da1df4448801f260e3e7474584e310d2193c38683ed27c210f47ce877915f6387a3bcc0711f26016c9b98779082a3b3c0cc885e83273e747d8863d032523be9f091c30026288a141c283108523ae52592ce91cf3dec0b38f028f5721f43d5487582ea14440d493732852337421e918527c11d46a158d728e7b093490746499d8e3dec46d8f30850706c4a2d8283048e192439e4283836220fc7d082831d9242e4742824d0ea242e4742818d07da415c0e88f05033206a48758f328ea342e474280391efa1d4429b8f328ea342e4742808d02ea21d40d48751290d0a0e41f847b036242e41418e8491b74c643d08a4e8ea31d44782419383262962453c01f0e1a1324085c77d0216229a2cfc1752552073c4ee859e91af2e345c4854b172d055e9a684c902ad22461318fef07451de60ba89228ea3004c1228f7d04d2059c98e8b5f26b2451c0134551a1063c420d8c83f0aa23e947ce856b0361156613a87508aa315643bc889100e23e3c46d864911ae15441018e1a91b709ac93c895491af01c4ad38f8e912320fc46b877890db1c84595410789fa041c27d4843842e16444484779907e3e6428085910c86161c530920108f23e7a258d3b704de1ebc05643c18f020f043bc41078962041a2acc8430ab220fc43688d380e23a0a436c64908da01c44698f8e8b6316c482048438ab220fc7cc8e851f1a21b497f455991d61564324883f11ce3a1c9a5883511b6210c72248db8c923a1c9a58835105a20dc2b5846d0fca47dc135842b11b5239e47585590c9220fc236824d11ce00e4082841d11de121ca068a2d26e63c1c0cc90eb1e6923be1418eca91d7156441f88eb1d0e235e324934b106e140423688d691d720fc2ac824d0c9211b44738afb1c3515662ac8e849123190c44841cb8efe072c8b048e78c9211b42b58501269626bc41b8005223d238610285872ae5237e10b8ac091b74c4c9ef90b091af239488f48d38ad64d72468c18d07da007c8cb9306908714042ed8843001253b2453d15d0741227e1378550859f05b49a982ce803f1c3400f4887910e3a6a448c5872605221e1418edc90db51743d044b788f60a0a013c027096d20fe7ae8fab1f361924411c591226d1f3e238828283c7523c91281e28f5718c42ec827508fa1eac41185af0c451d461438c748e7b098c56b46398bb2190c4f745d5848e161c59b938a8b631edc41245a99dd609bca2545598b0e081432180392b1914ee01a859c89a709c411984d31491141e2cc944e89ef08f4634434188c21c5412c9425286216a2194d3f90e621b7422c41db890e0184392846d0ade20d43a885d5105a09ac2cc90b10ab2106a0a6c249114d040e0a68f9b029a040c194893f1d12040c0ed832910ea52bc51f8341029a13dc39d91ef147e3e040ba84611ef23bf431c8167172e4f845c686fd0e9e2d1c5be434188c24112194c1db029a040c19483411f0214ec3288507051e3a2485c85b11c39141e7528f4f2a7e062c2838f228a7705340ed83291d12491c7ae43419e02236c7528e730c72077c6ec80710e9a3a52194c14d02060ca427b83408a6f058411e8339196a026413587a90f4233743f587cb0332548a1a0cf811f5a3cdc7ae863902c2009470e8339110e2be41a08f9086530534081832909ef194403889d51f5a3e4429b84d300c2121c20e887728dd0ca60ed88db029a3d720edc14d1f36040c29d814d127e3a247d68fa30c72076c7c0868d06523d7439e9310865324fc7448025265238744438f9083b73eb431c893f1d120ca427b81da8a77053429d8f9a8f7f08e48a9453b829a14ec7c089d51f5a15c47d18f370dde14140b2852f10da211a39ec7a3106e076e4ea81db1f4514ee0a68f011d12053429d865113aa15c47d18f3726a2058c7848185154914ee325814d06533d7412c823915ad05360a68329070b18ec23c872504e214ea199c84911550ca61998f590e7a)) (q (ReplayFast.packedGroup 6 0x8e01182ef018e569c0f4402380460bbc85c803d018e46ccad38131248210641368465013e0a1c11683711d8e3b2c7578ec104563b421b8c69d0c9e5152136c0232366031c17795a721720dc420c8131248215141368ec71d5e3b041fc846b289a3b2a1b8c2ef018e569c34e80c700460bbc09895a7007a46cc3278371039609d41ec8ae5008a520c7f484c086e3031c038813105de569c01191b3083a3e54043827515ca520c7f442ef818e01c417782a700450bbe01191f5018e0bbc469435180e23c0a177c023018e01c48d98f952ade3b1a153d1f51ead09ce1f383df061908568fa88d2818f3d6406382150045042e0858f9e842b46cc143803d2b4e3e347cf859b0c6e03ec63e85a5043a016426040f3807a060c8a140c79eb23a140798023018e056410a93f50a163df4aad82ee842b031c01191b3042a3b947e9816902c609cc7a6421586e20fb40ac8215035a248a10acf3302c63e62063c0232366085401180c707da46cc2a281311d923e7c1a8806904ea18dc14382a6818f3df412480c687a33b24ab78f9e818f008c8fa91b322da031a0e7c47d08ea3b52092c47700a6049c0c281cf0332049400191c686e31cfc91e872a85df05840b38f4d247a3c7a16ec1ad059f05cc0e84273a47a55bc78e419b967248f419b8550818f3e7c0638f8c81e73d640cd802323ea04c48d9854500d23a140798351050e0b7413983ed01f618dc15340f39f3a008c8d991f51efa3e7c09885451d9209240798159012e082e3d587a881e709d431880f302ce1e22079c63100d203cc0b0820b20823c4479f91c91f6d082e13a863104921ebc3da89a50fee4b2c1b882a48337008c8fa813123661514034828705ba066c7b78e6f1ee203ec105835107da18ac153420b9efa05b4105419b804646cc8fa82dd050e04c42a2806903360d441f682cf1d3e3924750863104ea0a9a167c28704e603ec15386312ade3b82153cc7518d62cfc2bb831b10c64a142cb88608337008c8d9828704ca066c74f8bf11d41066e7be91b323ea3d540b6819b0e3e1154139cfdb1f7a31b4771420b9ee23dbc7be820b1df200dc141420b848247d47b283f923663aec91e8f290a0a4514412419f87f216c20cdc24923ea46cc271824923ea46cc2a28daf1fb636cc7de8ee31e3a48f404b850d1e961ea43d0819f033614143fb9005059e40342bb827310ba0bbc32183d104160a9a079cb8d01e62cd2286cfbd128a3b8a271c09708ab1e8480287a90ace511477090411f75111e7e78f6b1f6e3b7423b888685bb3d8c7ee8fbf1d4631b477240f38f9215da058c2dd01e5008e01195a701610e0e02d82871f924aec0e181f300fd0b0e2f08271070502c641f802308ca00f404f822d237a06240ac93d306c202c41618f52881b0ce441542c3902242e47ab83f905863dcc7bb8efb28ae3caa161cf571ec208ac79340b1907e204405880230586072a1d6c3f916b50b0e232803d013e46f40c490b906c20b0c7c083ad118a3e221d6c63d08190b0e85c82c3058b01c47c742c3845a01c41618b5b26ca3cc2161c5050a023d020e5c0711f2902c641f802308ca46f40c4815921724f4c1b08f7d0396569c05841cb9ee23db47948ef9021220ec9b140b1907e02c4011410b9e6602f48f640b188ca46f40c4881101623df2011c10b0046072c747842b107e13147b182c3294a3ed41628ed285873f6478f821524f23f241d281a90a3206647a6871121d5072e0858e8f02163d8c0e58fa0842b3f7c31b93d91dc9072e7d488011f5d042e011883f058639ac2158131042a118438481cb098a4f840858e8d1d12394472282b325ae397a10ac2150e9a3a1c7468e891c8a193c2b58558858720fc2f68023042a084c215813118ba0eb416184610e12072c26285bd27c2042c22a84c3098e46ac309822d1eba3bdc75b91b91e4d0b0e10a89d51eba3d847ad86350ad6436c16143ad80460854215805b075a138c86d94a5050e0f944ab863d15c90eb641f8023042a17b4109842b02623174223851d08c21c2426285bd27c2042c22a84c3098e46ac309822d13aa0acc04b87a90f421e8c3fb9005106e143431e8e7d268215fc7668d851b023cdc2ba8275204647e40cd885d054a0c6402883ad05dd15fe04b87a90fd615fc757876b1d8115fe04b87a1200a1ea443e827523f243042a785bb0c4d14367688fad1e1a46e479d44558e1211842158c5d0a7213f422484550a1a1b0440d857b0b01111e01182150e9a008c86d83e5088e0b1476644a989522e1c7bf44a982da2c3a223c63d081a0b14765440d8ad62c5a1f2c9d51f5a3c344418fa687830d6c7bf81611e690d6e0b68c6e842b3d647428f9f0c6e1d349ec8ec8821710ac93c83a51fee1e0a011c10b004607a60388f968217008c41f81310216072c0f48f571eba1de47b0840d1eb507a609881cb00e23e4474188011f1d042e34e88d30bda084c40880711f223dec124864f02163c0c4738037241e500c3d4856b0fbe3e3c2de858303d1042e0388f911022217c798875b012e12a43d0841d207650347634023907e3e8409880230216072e230868f07da063428794c72a21042e4088f7d1eb202c67cf80b11f19008e09880230216072c1f68f591d0a3e6c7998f051076074c0cc8233111d072e7be81971eb23a147cd8f331e0a092485f90ea8217) (q (ReplayFast.packedGroup 6 0xf4063807308ca46f407b82c4810b031c0278051127e01cc01e935508ca46f407b81cb013e08b48d989d5010a23147bd4085918a0b0c79840738cbe008a028c04f2b4e031c162804f007a031c011862900a211949aa93d3013e0a1c4ab822d00e6021476395791da102162388071092a45dc7ca407386a2107421b8adf00e20b5c7bd4051809e036401180a70cc6031c314807108323dec0798f02809f031c02780511d0e01c44068f8e80a3013c04280c711a6031c02791b300e220047c8404f809e3a1c765956f1f4d013e01180c702163914746866304ea01c47418d0d1a2218a409891f508563a242b5934b0a02308441e88351cbe1fdc80290db204647e4728800900a2013c0cc81a329da087ca5b85dd1cf205ac3bd8073097612fc25e84fd10821ddc350878506de0c62085c0c700e2008c31481131da23b1c237810b1d4e4d442b587ec8227031c08a8112818301c478180c11f2d044e08991f52ade0f9208ac0c721b6044e038956f1f29042e03890db1d8d0256126820b012903de1c19278818f03dc0638361007a11949e993551efa3e640858f0481ef3e640638f9d004618a433184191efa036478280f384960b5c102858703c503660118663083203ca063cf99018e02147cf8f8d07f246cc7cd850110222d6a063c3d11d0902168d98131004610ac93c9313074a436c04391c12512135c26e86630d8a19bc55f4023818e021401191f50205035e124906d012d034e05e93650875031e063869d1eb2031e04280230206031c069865121724fd48d9807101ae391c76d8ec307a6134a06bc0712172072cab78e8281a7008c0428103018e4fd47be83d3217246cc0698e491dc618ec26940d38046021408180c727ea3df41e98f9f0c763e3482083d50f69031e0428023020646cc063865100e20a1c572826f04e23b6a063c0c7010a008c08191b3007a11941b0935527a63df4118828701a63b8c76e8eb1039e0b0a069c0d304ea18ec57240d39f7a3d2c13c8f1c818f0214011810323661cec3c88e8501873b249ec8f9e810b030c7af80230186031c04290b91eb6419c32295a71eae0fe423580d3269e08b42ed85f510d640dc9d28803251a3d74282833716723c9a069d5a71eae11ac85c8f5b20ce191439d872101b2034c20e84ae81a73d4c26a8ef7086e1bca061c0850186031cad380711f25031e06380d31ebd035632286eb290a1242069c0c71cd600e412980850046191439d80d31d6e46cc08985910b0e32ea069c1f900e20a9c08940c78186021401186511d1601c47c991f51f5611b42b7935c818702140118651104502167ac8f9d0046191c04290b902623e6437580c31e0a031c0c4934f045a034c0ea40c7a1723e6437586470e7621b2061c08521723e6401186eb0262191c01e904f0882031c0618b2a818f060c7cc873b1efa1c841e98b95193e0594799950f01ee4762061c03d0306026c1c89520810b3e740638e8500461cec12680d501ae06340428ec9026246cc91d8f051e663e6caa8912e810b0634098934d063e02141c680c312763b2206bc0c71d0a035412680230c8e045401f90d901ad045601181151d9246cc3a48f991e0a3ccc37582bc822b04c401181731d923e6478281392969035e01180d71d9246cc7cc8f331f1a3e6c375816328ba53ca06ac0231efa1bb41258647018e04548fa812502ae03547648fc91e0a3cccaa88f9a82af41949a682e1063d0496011873b0ad104560118f7d0dda092c1e98647018e1cec08a8157024a3b247828f33006e14da092c1310a2205d4064923b024a3df476f8ea902ce2e545be8b3b1192137c46b41579efa008c39d80c3030e47248d98eb102c22f6a08ac0231efa1cec39086ed198e1d248d98ec881af461c76440c79f3a031c74291f5096e3e6a06ac42b0262008c39d81751142425c0434085830a04c4058803f09920212063cf9d1d0a045406a80230c8e031c0ab818d0b521b9c82f94a9087a05e406b8f0482f3093409881ad03364a9c39e84e10f521fdc2cf41578046191c05285a90dd6111a09cc6eb01a5049609881ad02ea073208ac0230c8e3df437685a881ab008c32380c70a8a04c403480cf01aa049428e8157048e2cf462985730229049674280c701aa02940118447049a061491e86470dd63ccc7c6850502c62d9c5ca83910249035691e80230c8e1cec7be86ed01aa545c9a6831f087a1a9c38c86d3147a06dc38e93230b810356011873b0e7e09b2063c0c701aa3a7c78d803723223eea069c1390722246c59e8b6701a630da09ccb4118be2e54069838b1911035e323824d0e7a04043d48b8d0fee1d6453d40d59d0a31b47c640c7818e008c39d8f99018700fc09880c2818f008c7ce8647027204c401180c702b207a2063c0230dd604e428e81310e762a4c59580d502f21c841cc80c704562bcc06b8b0c82f3147439d8b2b01aa05cc3904139804623747ce80cf0a3a119c09880230e7601a4375817905de056439f83750162238c5498b2b022a1c5c3e085790da61b644038469165a2be493d813909610bbe375851d0e7609b65528b2b030a1c820bcc6eb0a3a1cec26884cb16561c840bc871684573c6472a8ef11e2209341ff40d581aa3c120f4cf9d0dd63c1406a81691d09035628e873b166a2e540638b8501aa1d247cd884f1d09031e4b086a529c9) (ReplayFast.packedGroup 6 0x66c7a9413981363d84237822302723d745648635107a21f429441398136088c2b58e6b00623d8423781cb02723c9a0e5ce6b03964a6c77b41cb890e01848c5826b0ad639ac0ee83c3050a20c40fe81ca8447026c7b0809b043f0b3475b413982c604e2105c24121fa0ec43d0834483f3088c9a541f58bb209ec11d9117001244d2061c6e1018507a60189344824b0d2437088cc822b338c4674111a42627a2079c3e9035252d4ad59243284e006c9e240d98a2e4a4c829914a81a70fe4110409d8412174a04dc0d901e611bc04d809d127e37ec2f080d31c3e1c1c0cd868081a724fc6fd826901a63844135935f04ae062400795430141027606c80f30136377c23785e104f602746fd80d31c3e1c1c0cd8e1081a714141348e1104ae062481c8de70476057c069409d9bbe09ec0b891bb0aba387a04dc0f301b2019c04e811108de178404d8115024a066e28285e10f7208dc3f59365100904962f08f830c2e003c31a9239024a3e0208ac93f1e723cb412d953f0c2e00d411b8eed001e0b5c91c8f370ad614044c88833222e09f43f0826b0c520afc0f0409b8bc20274088893f08de18bc08a815903d21414134815f03363bfc11d826b0082445c04d82ab11c907a62f08f2d0a0621ac81b945104d649e4a0081cf9e624e9479b4115822a1414134823b033609aca2891170fd20fe400587d123e63dea0cdc48d24f250047bd8cd3272a3e02092c56b11b209f208acf2d0de22da4437884b06f60eba088c93f0e0e4d7c12b81892072003c050843d0166066491c846f0bc2044479c8f0b1f56057c2b590fd106a1094a1041118bc202d4135862f022208eca2887eb206e20f443585f50a4e4d0a088c5e1016a09ac91c846f0222141411d80d282233cdc11d850101a7249488b409d8222049404e846f022a54fc8dd8159059a3abc7608ea70a0a08dc06941159d9e3ce408a8f82824b044404e862f08de123409280472b0609ec3d7926d134a2da41a14125839e3aba088c09d0e0e095c0c49039024a044414e81559d5e057c753409d82e246ec0aa809d1d9e23547c1409d813a0a743178ec10a0605ac2b38ea7107a48f49a5819a813b18bc2ec8171116209f40cd81ad176e1b5c0099053155a02720aac17123764d7c12b801301424f0c2208155066e0494317819b269620dc3f2861883370a7476641158a0a11bc2f095830f5e1f34414800b093103ce71080d901e63b4402381151f621c1c8dd8f8502e23cec0cd81e3846e4d920e7c2691d8103ce710893f01e6047491c8f95001e01141fc846b26be19a40cd40f3927e03cc9d08f9507f201340cdcf3b1f621c1ca9f8f8504423c32079c93f24f23f247d689d51e7609ac0cc856b01e63ec411d945112921fa47c287d120724a8c78640f3927e3cec7e4870704b646ec7c28af1046e30f206cc0d901e6066c6ea82cd1c89072e20e83a4833701c47418dd5159220d441c879b29d20024994811d1cbe507474440f39d1a036606c819b1c2205b444d87a90fd63884079843f1bbd066e06c819b0396073c5708ec08397066c06c81ca839f0a441af41cb88de01c4018848d03963dec972952a83974ca41ad80c6833703640cd8ed11f0a068e023952706bd066e06c80710062042a06cc0d901e605e66ef8e2102af00e4996936e81e700e40388e171c4211bc07941398c6a500a079d3291f9237ec0cc816325c21784a6940d981e60362096c2390c6a2bea092c2cd1d9d036606c880f1da10456320860e822753bc76740d981b203ce148918881b301c4089825901e6061406c8f3b02c608e454b41139f6201c406c80f31f2a3cec0c2811d24ca14140b188b113aa26ea085cf951f0a01842439329016a114479d40f7859a3a3207ac0370d7d03ce0388f0d01b201c47ca8f3b06163f2206cd3291f29031e14890ee81871b8c22c4085ab163a92039c2050b0e00ec11393b129b1014687687a12175013e0ae876b0a121032011c04f1eb202148d98f5d018601447ad856b018e04c40398f011cd63d840118663268e1de40969421296a3bdc0e988371e4e06643e692c6818701cc0278f61010a46cc7ae8f53018600f485c846506c254fc7ad809f1e4e3bdc0b5822d26ca0e4a061c04f018e3d5c1fc8f591cd63d4c04291b31ec23d7401186290ef2030c77b803701b23d6c43a85371e4d03667a980f51ded030e7a991b31eba461c19383c11eb6030c44d40c78e9a0212061c7a31ff1021602780230cc602147358419009e021473590b91eb600f475b8f5300e611941b08f61013e3c9c116850526ca1b7a042c023009e18a47ac808500e63d8475b80c3147e4fd4ab181f481873d6c0388f5723ea1e4c9b84085809e3d6401186631ea6030c06384610e12255c9f0823d010a3c9a063c0711eae02443148f5b115a47d475b84711eba15ac9a5877b26a24a3c25d8ef709a2558a061c04f00463d7c3149462810b0584a5c9106809f013c85c80850d6242e4102946d1d190216042804f2172030c8d99279090e3f24135805126e6066412f920d04723df44ae8f330ee605840c38b428187030c4ab920c8187008c31480c2810b013c028804f217202144698e84810b013c0118629010a031c0388f7b10ea00e429b8f30818f46cc7c68f9b08e623147cf4085818601c430e8ec680a3008c0c68c310cc5013e0278051010a)))) (q (q (ReplayFast.packedGroup 6 0x60c05d40d5801a123401180252b4e1dd401e935f1f22161c7d18f81083e1bc412880d50bf23ebc43592c1221e1f2c0c1817103323c249518f3683f342e400640f79cd6190410a8e890b2203dc0fc8e8681ef161c00680711d0610ac07b93cf1ca210dc3fe8e78842b12340068215004509f61e58aac842b085413e829100e2003401e8661004a4d7c1f091f50c82107450082991ef50a46038800d23ea3e3a146cf970b9e3dea05dcf7f01763c1a10ac215001905fe0bf853e84ff4be4760427d801a47d400690b911a500ae1fc841f005509e69128bce846308c421f426d804a008a12fc48d00460032118d3b1060508961028230801b003411241958e4a044e32f883e801b4e84038800d0226065410282311c55065603881131f2601c40898f9504be123400680710226065474b864f084a313c76d82d127524654409881084bf0034106863d08de0a3c212827128b23c043dd4231845e51b2089c113044b388400682712b1608bc81b87f1001a388431e952c8447090c6e9421f841a087a089c00d044608c41128ecf008e4d6c0894225801a0b1c1018035051e255c2328ed108e2011c984822f053e1bec3d786290fb61f940f281e1044e08942c185d706a6184412e8f8484630b1c7688e8d0457222497f4223801a0a3c10b8223014e1a62111c00d051e085c1068061090e0a3c9da822f0d325294558841b0c0a139c55e421f80662e8a0f5c56b13a1079e147820d11bd076e0bf8a32832b0b1c006417983e60ed2074c18d01d105268f090bc8283378c6e7815d1b9904fe0b78974825b198c081410b88c614440bf88ee820b0a0494040f7830e1324095831f09fa48c403640f582e248ca077c5011131026ea41828c801b0034701800d0d3a003407a809b1eb603dc0778f5f00ce358c0828f5d1ec23c0449f953f1ea63c9caa08ef681df479c7ae848d2b5217b42438f61127e29040778f270332133c2848555032903de0068f6108de04b473540f5801a087c7b040df831a4262006c09b001a386c06f80f51c424ac48f38e1d0fde379c708954110ae37ea07ac00d1bbe026c70d80df1c42118c92392b10316413c70f8e112262379c42b822d1bf6057405e910908021fa437387d120be25bc70e40df801a037c0388e1681bf003404d8e1b00ce375406f939907de04cc82c8a0d01ea379a06fc1791ba9031e11890ca8177101c91283028153095438f402fa8c202aa006c00d013602a401780bb058a1fbc923893f0d523e4c7d88f0b1e720fe4026858a817703dc95891e7127e288c007942720a244c44ea818b0fde00d4958846301763dec77f80c71e5902ee2ed822d13aa042c16b813f1e62352c79d8d4f1e6e0fe4026862f0176495c25d84c705ce037c0a0947b100a21ac3f594cd06ca26b20a0c62f084213fc29f86e7299a21ac2b3881d107a151c94540df81be2dcc08782b703a904fe19c889482173c347818eed1e120fe43dc8509222503de7d38f8f283224fc79a804d08420fe42ec8035027e207c94584cf01ee3c1c11080bd1efe44840c483e90a1248dc7d140f7927e3cd48279039087a11047bf87b90fd6201428489c71f45031e7c083f9009a448a017c0a9001a019c04d802f090e49e413f8061282250ac9cc818b07de490c0ea402fa7423e9430b80411e0e00bc2f78061090e504449f811d1e023cd47d181251efe0ce4463859c8153003404d80a901ee031c9238fb0818f44c4063822d008e0b2a07bc0a91d963e9c7d280471e020c147bf40a9845602a476880c788c64ac4511818b10ae413c760802f1d5e3a9c0ae80c7017a043c3dc8339039a05043f440a9808e11c423192b10316215c827829d0151031e75392b110ae3b04757815d017a0b5c8bc87b881533e147868f3b01520574458400d8136123403380f7001a00c40388149018e3e54972842f159220dc3d190ef19663e4c3a884c505da3c0a063c0710062031c24380610ea24e64a13810b05ea068a082c461090e0412063d39926520fbc0999059141a0acc06341a3831a31220a4cfa708de18d493588370f4643bc0ac863500e23e3c08e93991f46076c1f98fa8801b00347434105811a142c34584590bce136448287290f8d00367468d13091a18d40d18e8b08c2041474481eb1cbe0524741870f07f201344f4800d1ca1052668981eb1cbe14249cc92791f920fbc099826b0332416450685e11ca239e405e833902921f4c3f59138820b0234244850b03ce04120d1c63508de344c2ec81051d1207ac72f85090bca3a0c9cc8fc907de04cc0ea8a0d15e239e499f8339118d041608e865b1d061c8c43840f780ce026c07b822b020a3b446c98471084a088c0d18f8507d20d0431490068347068c76842239da211c49d18fb0820b026c11580f7020a0b341118ac91d4e20dc3d190ef0202059c51f8ec0820b1094018810519663b3a082c635006211bc08283e9200d0416237863512ee04120bec17d1f6908c680787b884573b2c1668fa681ef03dc7224223aa4a163a006c0bd001a207a077d313083a53d407741cb849e535a0cdc1ad287504e635d836c80f302f40ae82d700f1026e04d81391c05052e1e1812481b34f0c06c41398272026c34e41398446026c09c811d1eba14042b58f6108de121c030848d0336052c7af85d910f61c940cac65f0329066e49f8f271e02) (ReplayFast.packedGroup 6 0x118c06544c1996a0f5225fc0bb1f1d107e1fc85b109fe107a257c45d095d12f613483d48963014c0238de888db11f423644af8ca64e4a251c637040a11f412385872aea0efe00283be87bb1dfc1ee87808933058c04c409582fa02541c644958bb200d423e85870c5608242fb83bf2231124670180951c3d12360878199006244f2238cb57103d11be23a88c48463094488487e70fba161c817823105a111b613d9021272d11ae32990ae88cf1c8c0cc88a288ab09d482091e12ac9114611b88b4884b08dc2124447866a1eba00bc5c5002e417a21dd021087d0e1e922838701b510960d088b485c70b8c0bf4421aa820a7a01cc0390ac1107e31885d904ea014c82091b10f621c8c410922f0abd1066a7189410a820742006c00d0e7d04260068108881b00343934407801a1b52200c00d1e8d03ee00680fa87ff00345b543e7801a25721f2c00d24e10f7e00692e287b700346d943d9801a3f6a1eac00d1ef90f460068ea0876b003474f43b3801a366a1d8c00d1b5d0ebe0068e62874b0034751439f801a36e21ccc00d1b690e4e0068576871b0034718438b801a3eea1c1c00d1fa90dee0068fdc86eb003478d4371801a3dba1b7c00d1eb10db60068f7086d700347b54365801a3a6a1b0c00d1f9d0d7e0068fcc86b7003474e4353801a38ba1a8c00d1c310d260068d74868b00346bc4343801a3e7219bc00d1f190c960068f98863f00347cd430b801a3e82182c00d1d910c0e0068f0485df00346bd42ed801a3c62172c00d1e390b860068f1685a300346f542cd801a3952165c00d1e3d0b1e0068d44858b00347cf42c3801a3f5a15fc00d1c650af60068fd0855f00347ef42a7801a3db214fc00d1e650a760068ef0853300347584291801a3d22146c00d1e9509fe0068f4484bf00347a64219801a37f210ac00d1e7d084e0068f28842300347de420f801a3ee20ffc00d1e2107e60068e2483ef003474841eb801a3eda0ebc00d1ec9072e0068d9c838300347df4197801a38b20bfc00d1c6905f60068e06827300347424129801a346a07cc00d1d5103de0068ee281cf00346f040ab8bb211f413d823f0672542c05540bb80a603e204dc4850a161162038c6592301016e22f803d26d6128c15a90fe807325042af402b8ca6556c22490ae801b1234006826d00e23b44246800d04da123400680bb01ce04a40388eb701ee00e400691f500e23b34765805b085604e431a846f005612340fb911b1d4e07fc04d85e104723b4c84a81030e4a1ea43d082b50fbe21f48ed81e50c4216b44c5412980e2003475b80e723ea10ac0388ecd1a6603dc015800d091a4f3c2c7817f22363b0413f84371da6093c081856f056a30ca073c07101cd03de246800d04da01c4015800d1c8a4adc12f40d58caa48b2060c1d7005901c606080d5001a01c405286351f2a364c32590db085605f47da40d5805618a4246800d004618d43258fb507ea1c243c088d10efa415c7c290530d420daa060c0d5025200e40cb80c1110a07ac0e08fa2818300e4246800d004601c423891f501ee3e3c1f495210181065e246800d004611c4052802b0caa0fd488792c129b606640ac91c7251e0114969841d03ee05f604d911a82531234006802300724f3c03881571f2a364c7c291f5049e3eb40bf817c81ef1234006802300e200ac2f6821323ea0f847bd841d0395035606a848d0056003401192b70c6a3a3206ac0d501ed026e006848d0046083c098802b256e17b41098655221e4b0404d90d70646065a07bc00d091a008c094842b2236083c10890db01ee00ac95b8471014a3a1c7468e890ad6178413d81f91d1e040c3928497056a0abc4228e7913721cc448f839f0cda0b920fcc00d02621234011802b0caa026c63a417f891a0034011802b0bda084c0bf40f782520034015848d00464adc098842b21b64f3c896876901ed05fe32a8c3907ea443c1d9951082531234015800d00464adc0948e8282b74eec21f4129801a00ac2468023256e3a3420f83da81ab00348fa80d481ef11c47468e791ca254ec72f823704f6442c16b8231297216bc10c40d5801a00ac2f68213091a008c1f0841d256e3a341ed8e828057003424680bb00560354745800d00d217240388f9308e247d486d8fab0b223c2c07b8fa50ad605a49a889b30b7e2c4a07bc02b01aa3a2c00680690b9201c47c98f5f21b63c2c215911b23ea3eac9e78f8326b2093c0b382d723724dd454d40d5801a123405d800d2b4e00ac7c9841f1f62003401580690c061722015c0d501ee0034215802b00721be488d40f781ee039e038800d01ce3b1a07bc02b0f9e1234006802301ee003409485910856003488d86410b0e53ac56a4129805602442e140f780e23d5c00686610056164407b812902b503de07b802a82b701c47c78b8b1f2104a603880a5001a3e4419393cf0b0e239c3248175154503de006815b07c1036e231851102fd0356006848d017500ae246800d005602ee14780228057085407b81f90c820354006848d00460094ad38775026200f49af80bb02e24b040e0802b02521c12015c58701b600ac7bd8f03051a0c920e0c5710ad63ea205dc0d5001a569c05d800d091a008c01e935f0b0e0034012877501b600ac0e040db81b63e3a0e0cf7b03823cc205dc00d091a008c01e935f0ae215ac7d48b552582)) (q (ReplayFast.packedGroup 6 0x3e9c03e91a10f421f2c0bb9005090206ac2678c450aaa15820d5c07d012a46843d087cb02ee20743018f9482ef32fc79d92a303323114496413d8036025423e90b70f5e1e8c8d080cf1eb50486052895681931ffc03140218c524cc200dc01b08b601f404a9589266a3e444a78fac8037116c03e803700424f84373801b094e18d43148713014d006e00d845b0042494426184c724be02547b08d6302ee46ac2ae8f57084607b200dc02124be033c00d4021804201f404a90031e76000479384a70c6a029a010c0cf0241006e2a2845b012a14449f0817524a2032425b8fb1147e1c2437e87311f0a059c09e87a1200a48540cc92a9168a006c261845b0d764c7c01089050ae615f42f84121812a400c79d40cf9852025203ec07d083a0254067857f043e3ec207ec5d90c56310a067c41d012a03f4067842702423d82067c0cf083a42d404a40cf883a0254067815902d2040425483e9091a48cc23e847b1fc103f620e80cf08b603f40ac810102ce49440d594d1084e13bc7c288e7039a166c0cc89528357116c92893e11ea606ac2b78c2b11fe3d8c276874481fb03f403e841d012a01a401b80cf1f62109c0498f950f421e8c23b840b218a3eb40c6817509aa3cea07ec07d083a02544e5842700023e4a03ec07d084e107407e81ed0cae40a42259425012a011c05d8f7b205a428c5a641ed88fa0254052821f1eae43c441387b703d904f60b3824881fb01f4213841d012a03f4090c21f1eae3d6c2cd81690a8503f603e8427012a033c07e821d27da08b412c84a922c503f632b841d097e04f407e85570241087623e841d09e616d424681d302b217da03ec41d012a01f432b93e30a4a3eb48018f3b043a0d5c7d3421d88ba4f840ba92510e12106427687451f6901f62138095006e02947ca8f6121021e5c802807c812b087402b82ad1c22388404a821d08ba09ec2f083230cae18d49ce841d1c2e43c4029859b103e1ccc3ed84028647137471042ad812a087471082ad089640a426e42ad843a388404a80a5055a137432b8322855b1174143951907d2096432b93e327da1c0483a88b70b82388a154c59b0e4a15b4662421d86a20b141568131043a0cdc21591f5225a0c7c1ea80950842312c3b48324843b0ab41ea80cf049e0b5c01184050b3611c4878841d223610dc10e8c35055209ec63342ad80464f3c6258324812b12843228491006e02541a88037055a190419242ada79e0f5415680a906161ea430787eb02ea0d8c14f464589220d0a250c2c50923124402b8e208923124402b8e1e8923033c02b849100ae191c250842721e6385a250c4a10c89191e02b841d0c8e3884250c0cf0922116c250847f094e18a4622930f299e387c2ec847d1c3a388c70b8725055a166c3138621031a21dca7189a520b9191e20e80cf0c8a124471046459c36533c6258e3f06f23902320c169005d18f62828501043232fc1a946358cae129a15fc023057d02560118095057d18be361947e8c4f0f5402b8e108c3b568c1ea402f84a6161c01780988c33142419c85e1047a429c0a2461782d2058c14e40d9a472006c06c4613a9320cda0a3c0410271035e0b0814702860d640cc910501ad01e610180788c2308cc8ad460fa582008a29dc53b07a9180e23b81b08bf346844af87a08bef06644a145ef841a407a2eec057004507c60f883928b8b061c26485c48ba7081472745c98b92149a2e7d3a506c9162e23b8423187d15de821841d259218a42c584770aee3d5a2c5d043083a4b24314858a8b930dbc1068643113e0dba246c48d03a1162e02385c9031205c42c58f271ea609a47ad45c988be028411690c50fb640c22b5c56b1cd516fe42b92b1053e0c741ea45bba80a394a168c85705a208621bcc5db04820de227ec6c509f916c622f93348b5f40cc5e645ad914a1e343684577841a15da2d4c28f042e16443748dfb1bce081496d438788be05c4050958500260e1a1a6d475069a11622cfc6290c8e20fa268c6f109a112f69af84bc8b070c7c14f847b04d10b4623190b92562413c1ea858305a115de11a85768b1708342c5459d804605f22cbc02306a5162e11a91108b070ce411f80bd02ba25bc2c0d33d0fa5123624681d48aef09bc2bb4247848e53649d88a308aff00c4873820d21464b7a2bbc2a30fe61fc43fa87e5200a1e6cabe92de8aeb00c4378870d13dd0de631f83788ae7023c28884588ae3195c964456f88b640622b5cdd522563a222b4cf130c86083411a8bae8abb023c8f84073846a01ca2acc587047640ba2aad5091f29154632992c88a8f1404744417780023d7a062c177018a054444990a88a6f27a47e1402f9ffe4e2a000c47d04f632ac1208001005d14a68798e828a4f008c1a8451984ea54a228bcf911f023c240698f368a1b0c0c210831e8a074adc1a8424984922dda27bc9bf1141138e0c4825726f51376ab78e02895b388c7088153109a12b2248c491006e379a26ac8db1c22400c77f41938c5223a40c944d3833207d218cd1ed06fa02f46fa42a584ea17643188ff30bea0c64152927712fa1b3a268c587006a08245bc44cb9ebe43cc7ab44c58a0a014c8fe40178902005a0f3c06903cd07d623e81f481e752f4079430782c213da065d2950195064e147819285eb15140814191831e0642013c2f5060d008601080268197) (q (ReplayFast.packedGroup 6 0x47e09d800881eb108c4a940098002002409c407d8bb201f2062c6210b561d8a004c0c5001254fc1a1400980120b1407a8f0123760f540b8801b0a1903d61a180c5818a002416280f52072047c1ea40f5818a0024162813d07aa095c0c4935f01420c0c009844100360c7c280882501ea1f543b7829e827b0314162811f80361b7c280831e818b0b14004801b086a0294062825703124d7c0508013088203d414f83df03e903d62698150818b0b1400d843507aa031482784410b06134c92440c587aa1bc400d830305ae05ac06281710b05031649b852d125102b687983368013172408f800906de0b141a1818f04ea010423e812b0e0a0bcc0628199015a03d43d7411f823e0dbc162801b00ca165a08fc36f058a04c43d7811f027a566c148413d823e1514162836f02621ecc42a847d034205cc089411f858a0dbc08f813184ea45348db80230431047e16280090f5e1f940c7843f07a90346023846c80130b1401180d107aa047c004804700a607e431e86de823f047c16290230f5e03441ea87e5087e0b1208fc0d107aa0b1423e80a50b3a011c07d843a81a303441b7801b080204c2068c5c906de008c08f80d10605047e162838d0036064c0ef40d1858a11f412e811f026210d42808597008e0342098c2c508fa03d43d7902300122d6a07ac335058903260d6817101ea29ac08691ef1559025e240842709b224bc62290d50abe06dc064401b8002025c00d81390b2a0b14232847d0686176409e852706a2569c09883e1066e490420e83f900a643e4909829e827b006c1628097000204e423283430bb2110421e80470c56055c0cc81ad053e04f419b84d90abe1c8c0a4c27b08fa05240574147808e051a0abc56521aa1c8c4388336828f09d48d840f587ea03d209ec50503da0b1200dc09708be000422e8e8b00ae375404e8e8d1a1e110421e851d028e3a0c26c892d0242157c0db867b003604f20a3c62b0bb200042f288710a0a1c8c72f81ad155902760008e8d083a109c29440978002025c04e848100ae051c7468dd51ca2011c0ab8e8b0bb2076420e84271d0618ac8fe819f10e10766987809c833f13fc28287230aca06b472f41578002015c6ea80331d1a11f424090291cd618dc2ef914d043e3a0c3da841d0a0e449a0a3c09d00ae120404b80a52592410c2d88629083a04340a381570ae23c047b08f571ea6255c23e859b046e442a0abc51d014e055c0bb8505033e3c347b084e300e23e142c8872105ae1bc42c38209190e4d64603419f8bca3d5c2718f7b03071bc4128849482ef3cec05f8f30828f410c20e92c90902051c053815702ee3cec20f8f3082ef4b24053828f2086107428e850502ee3c34019857682ef067c10f8f0282af38846fd84c51c2d051e14780a5095e3c0410b828712ae54a47108dfb0632384204ec2c5013a0dbc010c527088e008208fc17113861a5a04ec0970606000409c810d053e0274383850307aa011c0f18220813b000409c810d053e0b1423e8343097a027401e8350821b05c49578696813b01a416283430bb2000409c847d0b2a025c181815f023e0cdc24284d9097a003c08686b3083610742c885990c56161c104809d10ce219490890fd12d2066467190471fe1047e04b8cbd0605025e0008097209e04e204bc001023e025c91e805726ce375472f8e6b0a0a4f8c74593350bca3a0a08fc2c526ce3a3204bc28f0bba025a051c427224d025e147923d0a8a000404b81390a4e051c14f802103061ebc3da80a3134a1f943fb887d045a1dac15283d526aa0d0a04bc00126ce3754032c447229900060ab800080c7025c7ff92ca8037109c35980650902104c26c892d0abe0f344868063023e27d2000c00104563882000c177058a08ac00d8031008e36342408545000240a47d88d911e1a171491e812b2a1a3e9c79d8f850d1a141497086f104aa1ea43d287a70f46159c3cd884b0aea14c421984bb03b21074211939b1f2908ae02b8157058908768cc925883db09ec45386fe83b300c402380010f321ebc80841ab949e0d0a0b9c50127b504ee21386348037055c710801b02e63e9c7d682c508f605ec79d8e7503421ebc3e687e502760c1c7d895251f0905ce0008f0c8037000478682c51c42006c7d681731f623cec0b794d50f4240149ee921482e738847d6801b08f600c479d816f02e605de1158f6082e718d4842841d03321ab200dce210062011c0ec8fac80331acc00c801a827b109c89384d908fe104c33c812100c64c9c50784f48193109c893847f0826048c32c80c8824347a420a40cf916e13c42264095885a533a03ec62d21990086162914d06dd000609e80010589006e89386b30926026a000c09500fa006c0008121019e05cc0bb91a10f4240140d590b708d2008493341ab84de04820bbc0371fc209bc106847b08ba42dc3d687b508461fdc7e2939d0c52091415141738242033c00d809502e611ec0bb85f91fc505de0b984b7024105ce09080cf00023eb2090c001003601f409e8121299e18d40b98fe11fce0de47f24173827a006c7d38095027a01f409094cf0c6a400c0b491a10f4e212c7da856d14e620545508f5102e63e0a090c13d012a00047bc847b00363ddc8d087a1200a048485b413d95c20252000c17700fa04f425386350002029a09ec177014a255c09e41778036) (ReplayFast.packedGroup 6 0x15c052808301a2004c0048e391c76138c31684971c29034600480951c350296041805b014a033c06885bf06dd034685c801305a205f2067c0090649029614780130bda151405282c5032a004c1478ff310fe1edc09840a58106002405285c90025029642b83248107064c0ab8083013b00240008e868107020ca67809d0025020e0008e8d00ae00046ea8083277e004c00080fd1d05020e0008e8e80b70c0c04180130012000472b8f2105c2016c77d80a51bda452422a8f12814b0024009805b1df60b840008e57008e16c42b4405b8012004c790805b01a237b202dc0090002395c170801300b63c82041c01301063c3202dc05b169e3c4a041d3bf169e3c0a015c4530bce17a42fe94c08027020c009814101f602949238f0102e2062c898810b0056033c06984ef094e311430494e281a744c40c5927d0a7a182429240cf89ee0732057d1310316181430594352301021ea1b86fd0c0222fc48290d2810703ec02b8087028203ec0048e390b62020c2378e26810f01a4009814101f60024052808701aa0a1c7bb826f042e54a2043c06900ca020e009814101f6002405280d51eb5004e004808300263dd47f1808700ca38da043c05701f5004e0a080fb0b6203ec04180870026015c7064013810e03ec0a0845f019e015c9b38171144638fc6f88e3d002609d40578e01070e1d82057c05308ee0fe40d080bd0d9602ba067c087028203ec7e58e2904ea472cab081a70fde05647e38f4325b23c52043c083010e3da40328fca810f020c7af869f1f61020e07d81410106029c964408381f6050400480570b62138c7c180831fc638dc0ad8536810703ec0a084e31f0616c402b936710ae3eac0418e3f1f963c947a8804701a5020e04184b1084a3bd2041d5411e71016615a8083010e016409a80cf162105060a3800900023a1c0008e8d028203eca07817b0002055c32b951d280a4bdc22e863527c64f8492881750e12247c29684ef039a06640cf84511ba63e1cacf8f80833f03ec0008e951cf616ec74c863305ae1c9464541418002055c07d8d0f0cae547405281b702824f8c2c7819e8283055c07d86570002343c0d681b7083a5014a8e80a527c6163c0a080011d2a375c7308e7b063a16ea0a0c00121e2178c40f8dd30282373c6e68dd90f9a39fa0dbc8970eda0d020d6c0fb0c6a055e0008e8d044a055a0cfc0011d02376c72c8e67063a3a9207dc0fb0327000409c40fb8326002419280fb02d73c041ea40fba48e029407d836d057e05ac1218047006a080c17282d703c21f648029037201503ee92380a508fa03ec0cf859d008e10ea0cfd0b90316491c232819f00ca0b8a0cfc70920be4f8419a87af229a04c41a9419380120d841ec81930f5e1f94ac5843f0d520dc20c9c193071a438c1ec4193801242e41b0419186fe144a065c0cb08fe109c209418f920a11320c1c427003105c6285845f09024c3c964818b2b02417c27084ef22d200e20b5c191072d05467d98b4f1f2d047e2ec862b10e102163e3855f0037145436d845880130214004811f0b6205440b5817100363e4c042800913d2207c41387e50f6e45347af843f09c63e0a00dc17102a2021400485b10036063c05f8f911ef614040c1418f810a002405284e3042e0a1c28c8b4f1ead05c60a880850012063c271821702e1063e0a8816b1f0a13447d8416b82a2021400485b10a3a029478080d5042e0a1c0b58171814a0a1c4ab95291ec105ae28c8f531eae056c4f44151810a00242d8851d014a054406a8e211c0611bc70b41519c4205442808085001216c40b581711c3e166c02983f90a0211ec04280090bb218ac8fe81ef2206107443b82750c421c9470184e3299e3e1a0b8c085001238a470984e3094638120b5c151010a00242d88e17010a00249b38de700a611ec0b58e1f0b3614042ec862b0de251ec0f78847103e21dc297953d081d054600d8e1c822b0fe470b40d59e02096c32b902922ae4fb435193fb0e36035408a94fa82771c9456340bb86661d92042c00900ae006c042813d0bb211f409d804700023a2428080bb10521ebc87040bb800200240b8818f084e054405d94cf1d1d02ee000801b1d1204f4042873b0dd61c942b680ba831f00047414171803604f409d80850002151c2f240c5900620a445488770189054600d8085000215aa042c085028f000474540bb94b6247c52a4085817600040a3801b0bba376405d8001028e006c739813d229a1ebc3f28084828f051c112813c828f02ec2ee8545027a00040a38f630e4a15b410b85d317fe22cc48f947717f62ff43aa8bdc828f02ec2ee80011ba200240a3813d08fa029439d870b02a2085c2e9828704f60fe44f48bbf17921784190881e828f05c405d80010012051c0a88501043a04f20b8c14700023a3c09e800101761774004866525ee408c3d888210ba618dc0b88223176905c60008a0913d2090c73d4147827a05c431d8725017617740c780011ba617840a3418f8c7615b4392850108fa00043778765115622a44249005105a14bc40a852b229a154c0ac8dcd0976133c095932509f105c605d8157800239aa0a8cf630cca39b209ec0011d1902ee00080bb1d19047e02b80088177002432b845d0002047c24f939d083a02ec741411f80023a2409e811f000203bc741413d8012015c09dc0011ba9))))) (q (q (q (ReplayFast.packedGroup 6 0x76678080d502d6076422581e31f02035422581ed1f1627c47c3838520523d4a0f6c0131f02112c0f682170dea035422589f123023e1c2ff85fd0ada3ff4440800f0c5e02d20f6c6572301078e92d8739079602da0edc20d157907660b5846501aa022c0ec85131e02076c0f180091f0219c432988cb1f0e004c39882170dea15b42e58b491101078e232808b03b2144c7c081db1ea6078c3298f87070a3e2a0f1c00901a9076e232808b01aa120c16984588027004c06a41d988ca022c06a848308b20764252865301aa119449f80190a350766ace80d48397477c4f441ab927e0356064804703564adc12d913101a906de045808d01e906b6012804683570894055417b82f61ee2032c62b0b0e09e40d2819f0ab201920d3c1890292085c2c88b50834b068405f85b101350686056819f80ae011a0cbc00b27210656126917d0135064ea1581ca82fb02342db417ba14a43ea0b8c0930271056e2ed958f16d1055697287028127024c16241518bda167a049c09306de0164308835081af1f2c28494a10016035a096c12d0615036600584350285024e06c829f058a011c0a883430bb2024c1ea825502c206ac3d08155052a0c7a0aac7cb008e5284a0d800b066e52648e94093858a05441a185d9008e036414f805906a200c42ca83e924a60c7c23c850902aa0c940c68093020241641814157890e018443d4093812622c48ce41558a1211e42ec804702c64b843d0947b0c2643f20a8c0470b2a494c18f805906a200c416280d902a20a7caa2832525c21e8428484790bc2096411c88bc82a30a7c1ea83e702c208f49f240d9858a01641a8803105de011c06c831f26520cdc1fc80f307aa53f40a840d981b2011a0a8d175064900060008154829300041b9414780023ad209ec001034904d60008ed882630004767411f800234ba08dc0011d59042e0008ec481f7000475740f980023aca07bc001053103d60008e4481cf000475340e1800203e206dc0011d7d034e0008ee881a3000407b40cf80023b02065c0011da503260008ed0815b00046ef40ab80023ada052c0011d9902760008eb881370004763409580023b2a041c00119d9019600080e680c7000469c405ba8f60cda02cc26d008d014e8ba83d4808f00041824021849a018a00dce1b0bba00043648e1a8033120c0da930f2802337c8af828528fe13a494e4013a1be01548e5803d0386046c03f400989064602000c0130002002470d80010012006c7d340138002006402d8013001200841af82bd23ea11540f5402180320084000805b00260024ab091491fc211547e04021813a0006000802100b63a2409c801900263a3402b8dd501c216640518a708043011c0b8805300320a3c0104053808e05c41624047808e0064147805b0bba3872023c05b1f5a006e03280198036006402d8f5c80370064041801b00b6014c05292b1277e215c26480470136004c2f680830036014c0528591277e118c01e91bd26d610b404a951d0a66016200dc08300a642e400d40a58032016c18f401b80a6020c92780a50032014c00d808300b6004c3f792b104623e02052c0190106014c02d936725624efc04d8047808e145a04dc01900b63872042c08508b1006604d801900a6020c00d801302e242e497280ac8033020c285805308c6022c00c409b86de0294029c1930106016c000809b00a64efc74a405380a6006c23680128137020c22d95070136020c00d801300023754537811f08ce03d204dc0010106116c0c18e82803702ac09e4019890a026c26c917f0032042c00d87c68157016c7d682c5014b05c4041c0091f4e0274041805b001202941b5835f0192032c0cb8047001209fc1ea80ab0025032e00480a506d6016c1af806700260f848fa841d21e607aa052c05708be4cd406980091c35020e0098009019e138c2d88b4f1ecd016e02d8083001200041938e868107016c9b38009064a1fbc02dc0130bda016c04180a501a203ec09881a710ae493c06d856f0d4a032c7018e1105ce164410b82d70b0e08145e840cb8106029406881350262215c00985ed028e032c7ab84230995051e0328135814a0344098808310ae069c02d80cb1ec238847ca803303b608140cc858a8263029402b8083014a004c09885b102ee37ea098c083014a034409880fb026a117c00985ed0316050470185a91c2104d602d8033017a068404180a501a204c407d9215171e0c743d881590f3604d40ac845f014208b40a080131ea61bd45d041418d1e4a8498384ef188904d67b080471f0a081453f92a08263029406880fb0106196425395050892042e0c5923109de49f207dc0d10106029402d80fb0216117c0c580130b6204c489885ed0cba16449588857056a161c104817725b63e12098c0131f6a17b425284a70a4a434c2c8841909da161c31f8cd519ae1d1c65d410b802603ec5c8810b010602942d880fb00263d8c07e8f568217020c05285b101f6011c06880130bda215c0bb815103421c94316814881f7034404190b9002603ec0858e231c0618b495884970c4d042e85c8e2081f7020c06890b9051e004c2f6865d1085034606880a50106016c07d810b0026161c01d800900ae3824acb82468217004c0048b91017e16c47b340fb80123e9a068c083014a117c068933500123e9c069c013001202fc7c740d1814a) (ReplayFast.packedGroup 6 0x194c10b8e23065208142b6872517fd02ee0418e030c6e045470f80030296006c0418e0306a202b44f88e23023a38740a9856d0e4a02ea08ec9f108ba006208ac14b0036000c04186391c0500eea3d811d1c2d000e0a5801b06a202b4241808d0006117401d8e1d022a194c71183290ada54c208ac35108ba4aac056403b86a211749c9835108ba194c056835101060062001c14b0036000c01d8e1d0a0211e40418e03015a529408a8b5a8077052c00d8e1f0106380c31885d906a202b42418c45037a37ec2829401023a452c1358e170e4611d40f793ea8007387c70880ad028638740018dfb0352001620e80831c0618c42ec8351015a120c05b8fc9016609ac70b80451935000e0a5801b0a0210741a880ad0906000c0cc811f0165000e09b814b0036140423c85d90106380c01d8dd5049a1abc87e87a10132000c002812e807711e40a5801b0bb2020c701835102e6379c01d815f21fa1f644704143883a020c7018e1f0c62052c00d8351015a120c0de8dfb0a0a05ec6ea81731bce057c05e81f50332050c3e9811d0f16385c2cd836883eb0d440b98de7015a052c00d84831f9202cc70b804507f211d491541bda52606f41de83c7037f02dc830828482f7020c701824d015a06fc0a5801b19ee33d428281b5023a418470b827328f607443d08185212a379a0b9c45f2099052e0b98e1f06a2116c99a814a82e705cc0418e0306a202b422789f1070a388a0b9c0831c0609c42f0835108b602b40bd92ab13e2504c70e86291c4637ec19890cc8297020c701807b1c2d020e056808319ea494a062d29323de0ef2041c351015a120c04190291c3d020e0418e1d06a202b4241808d25561aac95a83291c461074062801b282637ec2848351015a120c08f80b504d601f443b93bf03de385a08fc0ad008a01848c640c58e4a18a42ec84790a3a14042b686eb14b6333c06287951981020e1a8845d1c3e387422d801b0a02117c6ea84790bb2020c70b947b108e07bc429811f1c4612b40b98a7307d2422a08fc35108ba387c70e845b0036140422f8dd508f217640418e1703de21dc40f80ad0906009c32c94cf083a16942cd862b235e54f46614083815a49e47e4932904d606646fd86af0415018e22f8483037a4a4c428814b016d016e091805b09021294033811f05fa0bc4303828f043619cc22e868300b61634220811d0b4e048c2e685b309ce230202dc12300b6363c6b08661023e360c67a84832b3a24bc8578d891ae223e46be405b9b1e0bf414782fb050a19e4031828f05f619fc39c812305fa0bc49b6821b00b607d4041829718ee186c63941f597f22fdc30d8bfe80b7048c03180090cf22acc9b6805b1a3e33f41bb8d9e80b7018c9b6868505fe19e455984df0246002417d867f0e7211e417e82f1051e086c0918637133a0834674805b19f1020e6618cc90c3e31d2031c28f05f60bf414580630cfe1ce409182f100ae020c33c821b0c6e083460b8c0b0c3e2f12079c42701e5075e02b933501e702ac0ca80ac812f03cc098406b814a025c04d400b8016120c23f806b00ae026c28080c9113202b20b6c05701590276308809c81e7069406440dd81361794056406b8016120c0ec80a480b7166c1aa4051825601641a880352a2a0f54006825100a202fc01781f680a300d41e882090132161c7fd402380b60b12005c0470016008c0ec8343063e1404243805906a20144029c1f711320f42028c501090e10f4234893f00a20f540c480a104ae0cdc1b783ad05890146134829e8017011c02c835100d600c401181d903ea11a4243838b0422083c0e085db0482184428081d700a20fd400581930a3a01641a88031012218ac14183d52a4203cc0ff8053042a1d2c3d290eb13ca1ef40cc852301b901ae202802303b207d423480310916044c03584390a3e148428082c30706090431589e480d700c41fc805111320f62028c24100a243b40b687a107aa0fa4a908053a12a026416380f30c2d008e0ec8047090e014c011835100d60a9c1b680ef03ad01ae029802306a2011c243843d035a01ac119915b00ef08cc8be821080d7008c1a881f70d3e0f42024d2ff0f4a1ef43d487df048a01dc8ca831b00d6012416b83d6835b413c0454053808e121c0ec81f5089610f40d6835102120c2c18f8139058a0cdc380803107f2014a0fac1d90ada0c7c2b68483014907662448481008d071e3b88c470e9e31920d5c33902b505ee24182888283063422d81410cb905ae6948d211a2e03f46754109aa7e022e181803b00260b5c0d580d50116479c85c924702120b1411b901b0fce1f7420381e082130a9c1b695410425022e18181ab0026022c162816b042604240bd836a82d7035400981ab06060b14045806724a61432045c03b05ae0a3c011835104061a243ec87cb206e562c15e879f0519004e06a84650bda022c0b5866d0cf617a40e38f0107aa3e04241857908b21b740ec8615184e096c30e8f870026085c37a8f850e4a30240f6862f0d862d2493c85a7183616ac60841ed97c630743ac8bfe83b34fec0b541c789121a2a0b5c16b038e0e741ea41c781aa120c81480d502d6120c677816b01aa0e74241846b1f0e076451295a5148244c4732818b001e085c92d860914221bd429e862f09da071a0ecd1e701a905ae06a846502d607649f189f10031)) (q (ReplayFast.packedGroup 6 0x4204ac01109060a040dd80b6811f004422f92b91776028200bc01100ca116c0be85e709121a2c2858a1b00b6005a046d535002101960468010808f09345de4011808e023c04a832700ca02540cf8010811f015c00840858bc6000a032c04708b6019499a8047019204c40d280f5034201a40474065808e05b40238065205211fc04d85e301910196023809d010a04c400180e700ca03d405280ab0466028c5bb40a58202059c51f80ce814702ac0648637041a1ea43fb89570545021603280f501560934064819f01090276034816c812f161c13c8558811f000406480030136029406e832713d203f428480e7103e032c07d87a30ade02a40674085a2b6000a008c0c90022019443980f48023025c00180c900ca03d40988085008e0044332809c8023025c00180c900ca03d40988085008e085c22e8545013a11fc06580110652023c055409d8a02226404e4097812e000c0648085008e140421388990135025e0988635008d023e106813a810b0004052406581aa0324032813080e306a4167406b890607742e381a9289100e6061834e803302342418458802f02ec384818e800b04940dd83c3016d000600c8005015a120400b80d501ea00040b68031041a01ac04d8cbf084e199435984d9014603ec0658045024214140b192e10cde1e943d3879b109601bc087939b09f6266425d84290f8a48fc29887ff007101ae00c801701aa03d4056816d006200042ef80c880731b9c3a081ec802f005c000c019000202aa00bc019002e00e407a80ad197e04c40ca816c807302b422f810c802f005c00c80fa802f005c00c80ad00724d9c07a806b21ce1ea43c58069000204ac0798643041a427404d84d9014613ec2cc86bd02921742035c019026100e600c8131002e00e4002815f00d2000400c820d00d603d40d38643019e092c0d5406b8c86000400c824d12ae277a01cc01901cd000600080178006015c0564001815a4f8c00c8001012e03d2000c019015a4f8c01880050002033c09882830191000600c80ad0a8a01ac0028019015a0fa416e84e301ea03eca8680e7017a00041fc804d22d500160568017010a006400280f508c62f0c06a848100e241aa002c085002e006400280ad08b600e40554005815a015c0018005010a02b422d82330032023c8be81830269023e04280ad08b60a3c06d4005810a142c00b80192ab64fd40ba8187011e03dc06883d5000a0382047c4af002d021600c8094807319649c940178032025400c850b007206dc07a80d524fa118c0c5853f226202b482180170722525201cc0ad01a602140788039048203e201cc0ad2b121204042808f0122142c08581150072037c0c68266822b116c285945e821702b424090af056e562408580850032074c08a8819019504564a08313019503e6ac4810b003203e44d0410b88b6120428584ed09ce00e429c40f9931e032c3af87470ff626142a089a881e3034c1208085011e024413188ba81bf139422240db8032075a042c0ad08b6023c98784810a16021422c80f10bd619bc06d871909c2037a078c45b090215e406dc4e1297d034e00c8131011f02b4240850b143602ec04793f50032042c0568019090240a49fa80f10336023c11e80d301b603e41e9833913b2260422b90ae81e3116c24091ef024a0f14451408f815a4fd424090290a16286c00c805b00ae1714164808f017603c40a3811b1f0e00147b140f180220464363904b103102ee164805b08b612042858459032216e2047c50b1436023c0ba8a86815b011c00cc4b90176500405681b5022a09f400c40bb836a122405d84b919be4234a0040bb815a12e433184b906de196c1de80bb051a06d42b184d904220af405682af2296145455684b923660d442a2820323060f440d6904f11d20b940af8217023d02ee25c91b3080e06d42b184db09b204bc0ac80bb023a0c0409b84e909d603c209bc159036a073208ec4b9022902ee0da9491097204748d98489115e02ec099832b127504be32d81b50ac6136c8a58515077a2ab4a4884b92366047405684890a8a04bc08f88af208e02ea097c63b0c620dec0d691710749047e5ce8bf916a6305c08f8c150f1e2f4c097839303e221745ec888d07120c5c17988b7182504be3a3874f18262f7c34d8a8e823f1d041dc92ed072502b6056811d80ce0a3c17d8115836a12240df40bb82f20c32056c0ad0972045426c80bb0e7646cc0da8545023a101c10b842f25ca2fbc5cd8be717ca0e4c42e885b111a1f5c61682e905d604f208ec115036a524424484eb265504560da949109124cac0da85630e5e1224a488cdf248502ee0da94910912500499581152b320f2c05d8562822b06d4a488c8309121b9205dc4e9188902b605684e5036a5244244932a815b12e491c81b50ac61cbc98d9400810753e4775407387fe040430b82e080c71cec3c88663175900ee2ed8072806f01640bf4005806e0532001ce2106a202b40418e030296006c00180bb1baa00140318dfb0076387c138837d0aa2388a01dc14b0036000c1a880ad0176375400280631bf614140418e03288a00ec435400586a202ec6ea845f015a000c0a5801b0106380c70e8479022a387c2ec944510d624fc95a8dfb000a059419f411586a202b405d8dd50012020c70180ad06a202ec6ea8e1d08be052c00d8483011a) (q (ReplayFast.packedGroup 6 0x27a40014009802200d4ace801100ba00d402180a7001101f6004801080bb010c74580112b3a00d2021c011006a02842f6800100ba18a432c8737011e0ac415580431782138c390913f00fa08ec0e380c50ccd01f67c382370181010e01a805d0cb23a3c021807d0dd61bb473c818d1d0d01f604e808f0bb609ac02e862900f9010e04e808f0bb609ac02e8629008601f611d85f51d1a21ac417807c8087004401a805d01523f240d7828f00ce4e64030808f05560ac424180270dce1bb473c8011001600941d383a305b649bc021809a813b0004744408f802200d402e8659000200940018a1124f2003c04780ad056a3ff404e408f802200d424180b724f21964050828f00ce0004013802507de07148a7808f014902b600880351422011424192790002017432c8629057608b405693671782138c04783ab018200442f6800b004a000c45c8517163615b406740c180220094001800b1f0e05dc0d58fa8815300440128003006a017432c80a8815b00440128003006a017432c92790153000404e40a582d6349a050c0110906041202ec011006a4aac01a84a7084e017204dc0650cfa19ec06680c080bb004401a845f2b4a176c008800b004a000c7468e831cbe3a1c1fc84750221010600884cd264e12cc2f58018806b00d41a1803500ba0104052809b064a002c14f8011032618a4147806700da0f5412b818926be0284007843d284e009c624409b80220004958809b14490296008823b004a405c001405d802200940018041006a18a402e406d847e06aa020c011006a01b40208a2526be0f541a1802500061344192404180220004005800f0082026c95883e90312095c16080a1087a02cc0cc8343053e09ac051d4510fd20c949f983028137010400583d501360f54020823b06060294051831e814b002c14f40a3867214242c0947281370f6414883832a820dd204ac5db0672142411487e90fa205140ae830280db004400583af00da00041ad8095059a02f40128003006607dc2398509009a0fe401a9121076902560fb8035076a176c19385cf002200d41da802500061f642ac406d8022121c0309411004e3f24008803502520a3c033800106b606bc1e883b5015a0e9424794f0806b004414780670212000401a806d074a0fd435b81f7273249e436283dc80db00d4029c001020500d60088109006a0d9400583af00020d6c28483d10c5219541d287250ada178404a815703ed00d6084806d03ee02540088035089611240128003021201b40fb804d07f2002c1d78001284a0f5402983a52ab6061c11082cc806b0044084806d03ee118400080250006014c1d283f52aaa078c396803480a7014c1ad409580220424000835b07a2009400186552b3e0e92036c06500221184005828f02120ebc000835b0a120f4423c812900ce121c03093991f9249e4013942707de066413585e1006a55541d2872500da189443c885505ea156c155802b0266133c22c81d5083614d48ac940880db0044147810900ce4e641f7800108c2121c0309427006a55541d2863307a100d603287390db61612005c011006a009499480010016000c16283370616567c18f405d812e0ed2029d59f07a1002e008800b035205d4872400b802200d40298655000206a41fa81d100e205640b783d50016029a029c011051e019c0d483f52b56536c0e9805d2485002e00880bb006a18a4012800303524ca41fa81d300160b8415e836503d628a4054400b802200d401280030016140416181e906b5002e00881a9265200d4012800300a60044ad5828f00ce00940018031268a03fc1cc800b285e490a02ec011004a0a041f19594806b004401a942d018500d60088035278e0004064805d014a026c04a8483004e129c7d4873701962acc7e492790b42456415582b10cde19ec38b8b5527ee01b457140358022029402e80bb084e028c069849d0c520324241809b004a000c06585730302175c3738035013a170c4f040cb8022009406880028193019400880cb084e017405284830136028c069849d01921c842bc8df90ae5034e0088483004a000c85780d1819e3ea2064c011090603248b2409d9d12027474740cf9f1e3e8c07e8fa68193032c24e80a3012a1cdc05d805d01360aac15880c91f0e3dfc668897709da0e52064c0110146025439b805d014a504c15880c91f51032e008805d014a120c04d8095278e000439084a71f523dfc39b81a9016e0ac4064c6ed055608fc0e340bb927e004204ec0cb1d050176008851d01860004052805b0906017404d8095004e00940018737013a02ec83b830d0cd61ad4a15871701921bac06782b904123062067c6b506ce15b46c340cb81fa3a32064c011004a000c7d785011f2e17947da40c58dd6071a04ec51d000202540618737014a026c49780c50cd619d438b80110d6a14740128003013a18fc3758ce1198e1d1c67240c58022120c02e802700b6025405d830c81870044000805b0906017404d8095004e1964056866b0cea536c1f58c0c817700440d48a8a814b004402d848300ba026c04a8027014a19640008d8b015b0c341f886c522c102ae7c98fb12b3e3eca052c01100b6026c04a8483004e0094001800103524ca4545914f1b8e368c6df959f1b85028e062801080bb004402e81b9016502767d78da91b9603bc6de409bab3a) (ReplayFast.packedGroup 6 0x42090c011046a170c116801108be4c5205ac11f0199023e13882030fc502060258055016901a6034808e80070204001407f80fe000a08fc42d0005047609380028207040c001403d807a000a01fc03f0005015602a800280930124008401788c2005a051c00d0145046e0ef80fc823345c4008411583b60042015c443005503fe2d68b4a81f3079c00840e18eae004206cd0910021001600280fe815f02bc08440cf80ba1a52062c22f002103061198010817f0ddc00840b780a24afa040c055010101fe02a807e8013002400640b3822a0042054c73b01f102960ec8a1a81330034181408d801a0b92043c00d059901c600682ca80d74d9c0064059841a004202bc48f20ea021200bd54b010d004600b80c500ae02641fc80c1002202cc00080e701be02dc31480a5015217642cd80590006033c13593ac80b3000405b80c1002202cc06f80a50a12005c06280570bca026200bc0570132030400880b30096005c05b808d000611ac070959f0151005e0608011002e02ca02bc0c100224efc05940118022010c04c8001016e14040608057000622640544011800202dc060804b0152004404c8059018a1174079802f01c200941544059800202dc28080c100ae17940014011800202dc23c80c101d20294039826b009601d40cc8501266a16c42f8892f08ba02fc2cc8629018a058c88185d901b21024311400d81ee01c4006805900060004008873b0209003607b8171000201ac006810680d701ac07580e3066e00b6021811703f600b208bc04300a2105a006c12b039a4a8403880f700ce00341a383e7153903de084809780b2000c060834325ea025a008c0c1063e004409c40718fde04e4264809280d701640018405085e4b9404780f7018201aca9f82c506ee04e2035c693068500461a18093064a0c2c87384bb0b5d0026008800900d5019603880108073019401c4005800a004208ac00902a1035e06b801082272acc008401980320042088c009028104360be80108217002483540638012018a083c009025904160048112820700242ee408780ca021a07fc065069903f6004852681f701940834029801200a207cc0090f2103de004840681db03b400840f5801241c2079c9f1002103c6955801081df0c3c00840e98b8e0042073d5a5002103860048f6281bf504c00840dda316004206dd41100210356a15801081a750a400840d1a78e0042067d36d0021033695a8010819749e400840c9a46a0042063cfc9002102d605a8010817302e4008405f80be0042062c0091ebd030e0048662818300241b740bf801239aa05bc0091eb902ce0048f5a815b019422c40a980123d82052c0091e4d028600483f6813b0024132409b8012098204cc0091ead015602a8010811f002410b402d80ca00b2042c0b7002101d6059801080e72844008406783520042030c1af002101760d9801080a3121c008404b89060042021c061002100d6004865c805f004482a85a500be2842013c01100be07cc508402580ca0ca2005c2630013002411c80090122002c012802707820c9c1594027802200240058025020205640218483004e028414780672a1a350462440258022002401a80510086120c01380a1051e019c00580251b263cec8a78509151606648758f0d2a1a012c7c240258022002401a8025000600c401740518022002401a80430906009c0508001051e019c01280030062361c7d6914f24860fbc0ea8159005d00d600880090086120c8148025000600c40058fb1014e3ce4857892f1f4a3e4c01a805c8097058419c85810289010e008804b0bc20024048800b0086121c0138061284e50ac147806700a2068ca86807324f209ac00880250006002401887be80a3004402580431f92066493c826b000200241ea807500a208f4948871e80eb00441ea804b008649e4135828f00ce4e641f780090122002c82c800d0022009400180090062178411e915280a3002400582ed053a103430c404b8022010c93c826b004a000c004803100160a34260801100020b0c0218fc903320a3c033939907de012ca9082e480970024005828d01220f94875404380220094001800b010a0a3410883f9009a012c02182e48097004402583d5030a014412c8009001602141468099057a058c012809107ca0552025c0110012002c042828d01320af40b1802500060844211804d07f200041618509041200c4127956710b2023c3d487a10f4a0abc17287df0f961e6c1fa812b00ea074c0cc804a813300440128003010a08441fc800b051a00041618051064e03a404d408580160a7c008800900160094001808502b204040b1816107aa0fa404c833b021e075204cc1ff064e07aa042c0510002204404280110002083c28483b3004a000c1048009006208e42f080c701320f543d487a107d209643ef87eb0f96200c81781e1044e4fa406c83fd07f6261c2c48277033a0c4419e408580220094042404b8022012c0128003041200240188967028a07840f28315022e1f0c3fc833905b101460088051000220440128003013a178c1c5409d8022009400182090012002c05f862b0bb2094c2c3820f042a17cc1df880880a30024048800b04220f641fc808f05ca0c9c028409b8a760b92047c01100160094001804d00860a3202ec7a10931010e004800b0ecd00d6008881d004a)))) (q (q (ReplayFast.packedGroup 6 0x3c3c79e80791f0d007e001806b017600f40cc80211e7a0014001801f1f5100860798038803f000c7878f971f6a072c951401d8b62002a009c00300163a3c6898013002b001406380610096010c06d80cb01e6016c0008427022603b449781fd076e135c92186c507e600d420880eb01c600b2009ce830026040c4f48e8c8027000c002800b00023a24741847307f23a1c74780f3002a1404a49400b8016004a00bc08b0271004e07b8138801f040c008800100460014007800d02d246843d287a70f36212c9cf8337063e024c02185010976133499380b7022e14c42d086e706023162007c0030615002e00280110016089415e400b8182040c008802302d2002c13580cb0206004408c80768017000c0818011041a28843d487eb0fbe1fdc01882a30c6e0ec41ed954d102e0ea40244003818a008439d801f001e002c0018391006d002e025803e8007003c39d8021001604ac0018017030a02c45a480270025005e007801f0e76008402580ef0016000c05084ab065a004e02c889c801f002c010801f0e7654840094003823e000a005c01f00421cec007800b002700dc00e802e8017001400780210002007c025873b005601942d1800b00660e6c0098aa70e9e2a82009c02100b607540e8805d16f61ad4921805f00e609ac27984a70c5200440818b83002600a2005c021001e007c015800100961cec017802508ba002a007c0050042040c00f800f00760e0401580170b46006201fc00100ad00ee00f873b0042012c07780a1095600dc196801d2b26040c02c8752803b0004025802508ba117c04e400f800a008402580ef079e00440818001003e1cec0ac838f038a072405084ab006e031c03a8085065a003c00e804504d603ec20e803b1f463e3c23980590c9a0a8407287f11d0e207422f81b1004a01b41ae85ca80770084000804b0e7603bc00f838f01420cb401b84ab020600ec2b68f810dde016402b8c18807700140108001009607140e4873b01de007c1c780a1065a031c17b803709560044081803b09f2133439a959280771cec26f867d0e6a08342e54037800a23b4390845d01e100ce83d888b010900be0178b0516061d0457e402f805e2ccc3ac8b1c805f1d0c3a78b1a8057097401c4003823a00fc001402980023a243928e8c803f0084025873b0002007c02b8adc803f1c8c00f401780ce053c00b40238c220232010c1030e7602a406180f8802f034c033844900e9004e018849a800b004400980050072005a009c103004600c40108005002600a47d887130dda00ec7c240298002004c39d8103000a17540538fab280a02aa011c005007200040098e89070a3a32010c64d0025007e5698add0e8e1d3c3a08ad9159e16d456d4017800a04840098103041a01a400580628027005c06f801308b6118c00f4013864e004c00b401f800a0d0c16285d9053e000418f850901660d2404c83450206004428e813921ce093408083bb2956011c01087a107fa0fec36686910046035c8e24017800a025a009c01302060044002933501ce034431480a7083a005c7288033006d005e873824d009900560928e8a802700e4002c0050d6a19dc335830905f21ae408180112702164c0ed4005802605642308017016a001402980d1083a030400280530022007c314804d16ed004e00a8461002e02d400983271e12009c02a401588c2005c05a800500a6005428881010033009c02c8a94802f007c008862902360b1200ac01f024600ac2308019000a014c056805100f5004e00f812308c2043428580a500550016084839d08c2012c002801f0ca61fbc0098123277e02d4008802f00d2083405791310316288c30482df002a03fc014801680a7014c081406d97fe15345cf405382724efc027ce830bc63a3201bce830a923a3200fc0e7003e00440298225055d007e01b871508c2013c000801f260e1a3c278850f0efa033c39c404f87da00de073803700020c7a01bc0e7006e1184006801101160f5403683d1010e4f8402783ae80db00340458545006e01b403893fb06961b042c9857b02e2045c03dc2c501fa02fc19b40718a8a041a036c2f508c21834a1185e90bce130c26385950d0e16f41cf403781ce1c24006801101160f540298037074a01c4157951f02ce2ddc3d487f700b202fc31b81c10546010c028826b0002037405c8faf2aa2097a026c7a90f4a1fdc3cd80590099015608180591576012c22e800101e600945639335005e03c4066854b0a9e2ae455484e700c2045426f85fb096a0062013c027065e425a01ad289006a4c9c27e403d8096015403a80db010200f403f92b8809b0a8c502826b008a01ca013c027270100ee08880e68073048401d806d013202ec14f8001063e02cc07e803300220034101804d066e010c02880cb018e036c135819928a2025405187e7206e0f54231818d0fba21ac3f8803903c20a8416a83cf29460e82026c09901760a7c05e80fd006600441fc804d0f0e1f9cac582c480db00ec1a1404186721bc40ad843104d100ee092845f000202ec82781030b6201f4008862901360834034800f00e609ac03d803b00da06240208aaf0dce020a03dc07d0222042a01dc03b1e0d01b6000806d1ef601ec7c2406d8bb62da403681cf10d5026e22f809f1702026a03fc0f5038601fa092c0a700f904860908343046a) (ReplayFast.packedGroup 4 0xa6c1498a9507922a62004c0050006002c0038fa900260074787818500123e1c00f87a12acd007e00280031e7a3e1ca8f8fa90096032200ec0030026002c003809101c2006600280031f5242543d087a502061f2c3cd8019273e3e5a00cc00500063ea40008faf0a02010c06380e90332259c79e400782060f3c00c8975000a0f3c005801301e6006400e8199027e00440ac90ef04661e943cd801f1e72029c7d28959094e001c20e80591409007e0028001001603cc1e78019027e004c00e819902b20614008823321de1ea42b387a10f96007c0108f351efe14240a2835925963e9a010c3cf003204fc0098159030a004487787a90ace008479694451e750086000800b01e60f3c00c813f002600740cc8159030a004411990ef0f42007c4ac81971b2600541038f94803f00140088fa31f563cdc0208f80803b04ac0e94019800a004c1e7801d00ce01940e984a900310076002800b01e6004c04883cf0b4643bc3d087cb0032074c0cc879d000a0044009824d01220f3c2d1801903a6066487787a90fee000402c864304020a8c13580cb10150066005801321de1e943cd80310096043c00c81c300ea011402c806e8033006400540138016012c1e7801300d6117c05d801d019a107401e801f03a6074403a810f0312011401080030022)) (q (ReplayFast.packedGroup 3 0x440008019018a18a4003800e800303cc0004015802a0002003c007011d006603e8000802f4e74000401388ba0002001c0031f2d003e0018fb48017000c7474005800600046c58fb3000a00547c94005800a02442e18200800b00e474540018002040c00580110046004c0088031000a05a48d087a50f36022419b82c5018e18dc00781c51549003600380d88017003400b800a8027001c314800b001a022c008801307a203140474013800e18a406080d88017000c0824005800e001400880f706ca08cc00d82bd0c6e023a004c00301c1001e0028003079e002c02d80110026001c7d48d97001225d478781690032) (q (ReplayFast.packedGroup 1 0x17b401c80070bde002a003c0d5002900162f78000800700042f680388003001400080070012001c00280010016004c100800d000618a400b4007800a) (ReplayFast.packedGroup 0 0x206000c000804f000a0042000c0110002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33050 : (runProg 6 (evenMask 217) (s33050,get4 s33050 0) p33050).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2556 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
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
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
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
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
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
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4003 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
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
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4291 := (m.poolC true [19, 49] [32] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 50] [4] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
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
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 55] [32] 0 0 (by decide))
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
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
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
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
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
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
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
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 33] [24] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6255 := (m.poolC false [12, 33] [58] 0 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 46] [58] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 54] [58] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h8 h18 h21 h34 h38 h52 h72 h80 h82 h85 h98 h108 h112 h119
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u17 := (R u21 (R u18 (R u1 Z836 1) 18) 21)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s33050 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3572,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u18 Z992 18),Z4542,(R u18 Z992 18),(R u18 Z992 18)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5403,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2788,Z6776,Z2788,Z2788⟩⟩,⟨⟨(R Z189 u72 72),Z3833,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1182,Z4716,Z1182,Z1182⟩,⟨(R u101 Z1986 101),Z5580,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨(R u121 Z2942 121),(R Z6990 u119 119),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u91 Z544 91),Z4072,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1387 91),(R (R Z4856 u8 8) u72 72),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u37 Z2278 37),(R Z6022 u119 119),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3194,Z7242,Z3194,Z3194⟩⟩,⟨⟨Z707,Z4322,Z707,Z707⟩,⟨Z1528,Z5146,Z1528,Z1528⟩,⟨Z2537,(R (R Z6549 u34 34) u98 98),Z2537,Z2537⟩,⟨(R Z3316 u112 112),(R (R Z7692 u34 34) u98 98),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3645,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u21 Z1051 21),(R Z4594 u112 112),(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨Z1825,Z5421,Z1825,Z1825⟩,⟨Z2827,(R (R (R Z6846 u34 34) u98 98) u119 119),Z2827,Z2827⟩⟩,⟨⟨(R Z297 u72 72),Z3880,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1223,(R (R (R Z4761 u8 8) u72 72) u112 112),Z1223,Z1223⟩,⟨(R (R Z2059 u72 72) u112 112),Z5749,(R (R Z2059 u72 72) u112 112),(R (R Z2059 u72 72) u112 112)⟩,⟨(R u121 Z2976 121),(R Z7014 u119 119),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z593,Z4120,Z593,Z593⟩,⟨(R u27 Z1404 27),(R (R Z4890 u8 8) u72 72),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2333,Z6084,Z2333,Z2333⟩,⟨Z3210,(R Z7281 u119 119),Z3210,Z3210⟩⟩,⟨⟨Z739,Z4358,Z739,Z739⟩,⟨Z1549,Z5313,Z1549,Z1549⟩,⟨(R (R Z2642 u116 116) u119 119),Z6590,(R (R Z2642 u116 116) u119 119),(R (R Z2642 u116 116) u119 119)⟩,⟨Z3372,(R (R Z7747 u34 34) u98 98),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3706,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u21 Z1105 21),(R Z4650 u112 112),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u101 Z1891 101),(R Z5457 u112 112),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u52 Z2871 52),(R Z6883 u119 119),(R u52 Z2871 52),(R u52 Z2871 52)⟩⟩,⟨⟨(R u1 Z417 1),(R (R Z3996 u8 8) u72 72),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R Z1251 u72 72),(R (R Z4795 u8 8) u72 72),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R Z2140 u44 44),(R Z5842 u112 112),(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u108 Z3090 108),(R (R Z7118 u34 34) u98 98),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨(R Z639 u5 5),Z4202,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1470,Z5052,Z1470,Z1470⟩,⟨Z2380,(R (R Z6196 u34 34) u98 98),Z2380,Z2380⟩,⟨Z3267,Z7365,Z3267,Z3267⟩⟩,⟨⟨Z776,Z4438,Z776,Z776⟩,⟨(R u91 Z1586 91),Z5334,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u52 Z2660 52),(R Z6702 u119 119),(R u52 Z2660 52),(R u52 Z2660 52)⟩,⟨Z3432,Z7782,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3763,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1143 u82 82) u85 85),Z4679,(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨(R u101 Z1939 101),Z5506,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R Z2909 u119 119),Z6923,(R Z2909 u119 119),(R Z2909 u119 119)⟩⟩,⟨⟨Z485,(R (R Z4032 u8 8) u72 72),Z485,Z485⟩,⟨(R Z1355 u82 82),(R (R (R Z4819 u8 8) u72 72) u112 112),(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨(R u108 Z2251 108),Z5869,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u121 Z3149 121),Z7149,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z679,Z4280,Z679,Z679⟩,⟨Z1508,(R Z5095 u112 112),Z1508,Z1508⟩,⟨(R Z2430 u112 112),(R (R Z6454 u34 34) u98 98),(R Z2430 u112 112),(R Z2430 u112 112)⟩,⟨Z3284,(R (R (R Z7650 u34 34) u98 98) u119 119),Z3284,Z3284⟩⟩,⟨⟨(R u18 (R Z904 u17 17) 18),(R Z4486 u112 112),(R u18 (R Z904 u17 17) 18),(R u18 (R Z904 u17 17) 18)⟩,⟨(R u80 Z1640 80),Z5370,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u37 (R u21 Z2716 21) 37),Z6740,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨Z3496,(R Z7835 u119 119),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3591,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u52 (R u18 Z1005 18) 52),Z4550,(R u52 (R u18 Z1005 18) 52),(R u52 (R u18 Z1005 18) 52)⟩,⟨Z1786,Z5407,Z1786,Z1786⟩,⟨Z2794,Z6823,Z2794,Z2794⟩⟩,⟨⟨(R Z193 u72 72),Z3858,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R (R Z1198 u85 85) u119 119),Z4724,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨(R u101 Z1999 101),Z5648,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2946,(R (R Z6996 u34 34) u98 98),Z2946,Z2946⟩⟩,⟨⟨(R u91 Z557 91),(R Z4094 u112 112),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1391 91),(R (R Z4862 u8 8) u72 72),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u37 Z2291 37),Z6054,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3198,(R (R Z7252 u34 34) u98 98),Z3198,Z3198⟩⟩,⟨⟨(R u80 Z711 80),Z4328,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨Z1536,Z5168,Z1536,Z1536⟩,⟨(R u52 (R u18 Z2556 18) 52),(R (R Z6558 u34 34) u98 98),(R u52 (R u18 Z2556 18) 52),(R u52 (R u18 Z2556 18) 52)⟩,⟨Z3325,Z7699,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3661,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z4614,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨Z1851,Z5428,Z1851,Z1851⟩,⟨Z2859,Z6853,Z2859,Z2859⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3887,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨Z1228,(R (R Z4768 u8 8) u72 72),Z1228,Z1228⟩,⟨(R (R Z2063 u72 72) u112 112),Z5774,(R (R Z2063 u72 72) u112 112),(R (R Z2063 u72 72) u112 112)⟩,⟨(R u121 Z2981 121),Z7045,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u80 Z603 80),Z4139,(R u80 Z603 80),(R u80 Z603 80)⟩,⟨(R u91 Z1424 91),(R (R Z4898 u8 8) u72 72),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2348,Z6100,Z2348,Z2348⟩,⟨Z3234,Z7335,Z3234,Z3234⟩⟩,⟨⟨(R u80 Z752 80),Z4366,(R u80 Z752 80),(R u80 Z752 80)⟩,⟨(R u27 Z1554 27),Z5321,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u52 Z2648 52),Z6600,(R u52 Z2648 52),(R u52 Z2648 52)⟩,⟨Z3378,(R (R Z7758 u34 34) u98 98),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3743,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1109,(R Z4658 u112 112),Z1109,Z1109⟩,⟨(R u101 Z1895 101),Z5463,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2875,Z6893,Z2875,Z2875⟩⟩,⟨⟨(R u65 Z443 65),(R (R Z4004 u8 8) u72 72),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z4799 u8 8) u72 72),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2156 108),(R Z5849 u112 112),(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨Z3105,(R (R Z7129 u34 34) u98 98),Z3105,Z3105⟩⟩,⟨⟨(R Z644 u5 5),Z4246,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R Z1495 u85 85),Z5072,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2385,Z6250,Z2385,Z2385⟩,⟨Z3271,Z7374,Z3271,Z3271⟩⟩,⟨⟨(R u80 Z815 80),Z4448,(R u80 Z815 80),(R u80 Z815 80)⟩,⟨(R u91 Z1596 91),Z5338,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u52 Z2664 52),(R Z6710 u119 119),(R u52 Z2664 52),(R u52 Z2664 52)⟩,⟨Z3439,(R Z7789 u119 119),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z141,Z3799,Z141,Z141⟩,⟨(R Z1147 u82 82),Z4688,(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨Z1958,Z5537,Z1958,Z1958⟩,⟨(R u57 Z2929 57),Z6971,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z501,(R (R Z4038 u8 8) u72 72),Z501,Z501⟩,⟨(R u27 Z1363 27),(R (R Z4825 u8 8) u72 72),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u108 Z2258 108),Z5954,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨Z3166,(R Z7172 u119 119),Z3166,Z3166⟩⟩,⟨⟨Z689,Z4291,Z689,Z689⟩,⟨Z1512,Z5099,Z1512,Z1512⟩,⟨Z2434,(R Z6486 u119 119),Z2434,Z2434⟩,⟨Z3292,Z7657,Z3292,Z3292⟩⟩,⟨⟨(R u18 Z909 18),Z4514,(R u18 Z909 18),(R u18 Z909 18)⟩,⟨(R u80 Z1646 80),Z5376,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u101 Z2734 101),Z6755,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3522⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3613,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1032,Z4566,Z1032,Z1032⟩,⟨Z1799,Z5411,Z1799,Z1799⟩,⟨Z2802,(R (R Z6829 u34 34) u98 98),Z2802,Z2802⟩⟩,⟨⟨Z247,Z3863,Z247,Z247⟩,⟨Z1202,Z4732,Z1202,Z1202⟩,⟨(R Z2032 u38 38),Z5713,(R Z2032 u38 38),(R Z2032 u38 38)⟩,⟨(R u57 Z2951 57),Z7001,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z567,Z4102,Z567,Z567⟩,⟨(R u27 Z1395 27),(R (R Z4882 u8 8) u72 72),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u101 Z2311 101),(R (R Z6063 u34 34) u98 98),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3202,Z7257,Z3202,Z3202⟩⟩,⟨⟨Z715,(R Z4343 u112 112),Z715,Z715⟩,⟨Z1541,(R Z5177 u112 112),Z1541,Z1541⟩,⟨(R (R (R Z2590 u82 82) u98 98) u116 116),(R (R (R Z6563 u34 34) u98 98) u119 119),(R (R (R Z2590 u82 82) u98 98) u116 116),(R (R (R Z2590 u82 82) u98 98) u116 116)⟩,⟨Z3337,(R (R Z7736 u34 34) u98 98),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3668,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u21 Z1097 21),(R Z4622 u112 112),(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R u37 Z1879 37),Z5434,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2863,Z6860,Z2863,Z2863⟩⟩,⟨⟨(R Z347 u72 72),(R (R Z3979 u8 8) u72 72),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1236,(R (R Z4784 u8 8) u72 72),Z1236,Z1236⟩,⟨(R u121 Z2093 121),Z5779,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7060,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u108 (R u80 Z609 80) 108),(R Z4164 u112 112),(R u108 (R u80 Z609 80) 108),(R u108 (R u80 Z609 80) 108)⟩,⟨(R u91 Z1429 91),(R (R Z4902 u8 8) u72 72),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2354 u38 38),(R (R Z6131 u34 34) u98 98),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R Z3258 u119 119),(R (R Z7353 u34 34) u98 98),(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨(R u80 Z757 80),(R Z4396 u112 112),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u27 Z1564 27),Z5325,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u52 Z2652 52),(R Z6622 u119 119),(R u52 Z2652 52),(R u52 Z2652 52)⟩,⟨Z3385,(R (R (R Z7766 u34 34) u98 98) u119 119),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3750,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u18 Z1113 18),(R Z4664 u112 112),(R u18 Z1113 18),(R u18 Z1113 18)⟩,⟨(R u101 Z1899 101),(R Z5489 u112 112),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2879,(R (R Z6907 u34 34) u98 98),Z2879,Z2879⟩⟩,⟨⟨Z462,(R (R Z4012 u8 8) u72 72),Z462,Z462⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z4803 u8 8) u72 72),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2181,Z5853,Z2181,Z2181⟩,⟨(R u57 Z3124 57),(R (R (R Z7135 u34 34) u98 98) u119 119),(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨Z666,Z4256,Z666,Z666⟩,⟨Z1500,Z5082,Z1500,Z1500⟩,⟨Z2401,(R (R Z6256 u34 34) u98 98),Z2401,Z2401⟩,⟨Z3275,(R Z7395 u119 119),Z3275,Z3275⟩⟩,⟨⟨(R (R u80 (R Z827 u72 72) 80) u112 112),Z4462,(R (R u80 (R Z827 u72 72) 80) u112 112),(R (R u80 (R Z827 u72 72) 80) u112 112)⟩,⟨Z1617,Z5346,Z1617,Z1617⟩,⟨(R u52 Z2669 52),Z6719,(R u52 Z2669 52),(R u52 Z2669 52)⟩,⟨Z3446,(R Z7806 u119 119),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3816,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u21 Z1152 21),Z4700,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u37 Z1962 37),Z5548,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u121 Z2933 121),Z6976,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z507,(R (R Z4046 u8 8) u72 72),Z507,Z507⟩,⟨(R u91 Z1378 91),(R (R Z4832 u8 8) u72 72),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2265 108),Z5966,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨Z3178,Z7180,Z3178,Z3178⟩⟩,⟨⟨(R u80 Z699 80),Z4300,(R u80 Z699 80),(R u80 Z699 80)⟩,⟨Z1516,Z5116,Z1516,Z1516⟩,⟨Z2449,(R (R Z6534 u34 34) u98 98),Z2449,Z2449⟩,⟨Z3301,(R Z7665 u119 119),Z3301,Z3301⟩⟩,⟨⟨(R u91 Z964 91),(R Z4526 u112 112),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1650,(R Z5383 u112 112),Z1650,Z1650⟩,⟨Z2771,Z6761,Z2771,Z2771⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3619,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1039 u82 82) u116 116),Z4580,(R (R Z1039 u82 82) u116 116),(R (R Z1039 u82 82) u116 116)⟩,⟨Z1815,Z5415,Z1815,Z1815⟩,⟨Z2807,(R (R Z6840 u34 34) u98 98),Z2807,Z2807⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z3873,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨Z1210,(R (R Z4754 u8 8) u72 72),Z1210,Z1210⟩,⟨(R (R Z2037 u8 8) u38 38),(R Z5737 u112 112),(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,⟨(R u57 Z2956 57),Z7008,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R Z589 u44 44),Z4112,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u27 Z1399 27),(R (R (R Z4886 u8 8) u72 72) u112 112),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u101 Z2322 101),Z6070,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3206,Z7267,Z3206,Z3206⟩⟩,⟨⟨Z724,Z4350,Z724,Z724⟩,⟨Z1545,Z5191,Z1545,Z1545⟩,⟨Z2594,Z6570,Z2594,Z2594⟩,⟨Z3352,(R (R Z7742 u34 34) u98 98),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3691,(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨(R u21 (R u18 Z1101 18) 21),Z4632,(R u21 (R u18 Z1101 18) 21),(R u21 (R u18 Z1101 18) 21)⟩,⟨(R u37 Z1885 37),Z5441,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2867,(R Z6872 u119 119),Z2867,Z2867⟩⟩,⟨⟨Z352,(R (R Z3988 u8 8) u72 72),Z352,Z352⟩,⟨Z1245,(R (R Z4791 u8 8) u72 72),Z1245,Z1245⟩,⟨Z2112,Z5785,Z2112,Z2112⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7109,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z621,Z4184,Z621,Z621⟩,⟨(R u21 Z1455 21),Z4955,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R Z2376 u112 112),(R Z6162 u119 119),(R Z2376 u112 112),(R Z2376 u112 112)⟩,⟨(R Z3263 u119 119),(R (R Z7359 u34 34) u98 98),(R Z3263 u119 119),(R Z3263 u119 119)⟩⟩,⟨⟨Z761,Z4419,Z761,Z761⟩,⟨(R u27 Z1572 27),Z5329,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u52 Z2656 52),Z6628,(R u52 Z2656 52),(R u52 Z2656 52)⟩,⟨Z3412,Z7771,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3757,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1136,(R Z4670 u112 112),Z1136,Z1136⟩,⟨(R u101 Z1904 101),Z5494,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2905,(R Z6915 u119 119),Z2905,Z2905⟩⟩,⟨⟨Z478,(R (R (R Z4023 u8 8) u72 72) u112 112),Z478,Z478⟩,⟨Z1330,(R (R Z4810 u8 8) u72 72),Z1330,Z1330⟩,⟨(R u108 Z2201 108),Z5860,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u121 Z3138 121),Z7142,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z671,Z4270,Z671,Z671⟩,⟨Z1504,Z5090,Z1504,Z1504⟩,⟨Z2407,Z6274,Z2407,Z2407⟩,⟨Z3280,(R (R Z7644 u34 34) u98 98),Z3280,Z3280⟩⟩,⟨⟨(R u18 Z894 18),Z4470,(R u18 Z894 18),(R u18 Z894 18)⟩,⟨(R Z1630 u16 16),Z5359,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u37 Z2703 37),Z6726,(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3488,Z7811,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3822,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u21 Z1163 21),Z4708,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R u37 Z1972 37),Z5572,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u121 Z2938 121),(R (R Z6982 u34 34) u98 98),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z511,Z4062,Z511,Z511⟩,⟨(R u91 Z1382 91),(R (R Z4845 u8 8) u72 72),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R (R u108 Z2272 108) u112 112),Z5994,(R (R u108 Z2272 108) u112 112),(R (R u108 Z2272 108) u112 112)⟩,⟨Z3187,Z7230,Z3187,Z3187⟩⟩,⟨⟨Z703,Z4310,Z703,Z703⟩,⟨Z1520,Z5136,Z1520,Z1520⟩,⟨(R (R Z2461 u16 16) u44 44),(R (R Z6539 u34 34) u98 98),(R (R Z2461 u16 16) u44 44),(R (R Z2461 u16 16) u44 44)⟩,⟨(R Z3311 u112 112),(R Z7680 u119 119),(R Z3311 u112 112),(R Z3311 u112 112)⟩⟩,⟨⟨(R u91 Z973 91),Z4534,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5399 u112 112),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R Z2779 u38 38),Z6768,(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3574,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u18 Z1001 18),Z4544,(R u18 Z1001 18),(R u18 Z1001 18)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5404,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2790,(R (R Z6819 u34 34) u98 98),Z2790,Z2790⟩⟩,⟨⟨(R Z190 u72 72),Z3835,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R Z1195 u85 85),Z4718,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u101 Z1988 101),Z5587,(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨(R u121 Z2943 121),(R (R Z6992 u34 34) u98 98),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u91 Z548 91),Z4076,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1388 91),(R (R Z4857 u8 8) u72 72),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u37 Z2281 37),Z6026,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨Z3195,(R (R Z7248 u34 34) u98 98),Z3195,Z3195⟩⟩,⟨⟨(R u80 Z708 80),Z4324,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1530,Z5147,Z1530,Z1530⟩,⟨Z2541,(R (R Z6550 u34 34) u98 98),Z2541,Z2541⟩,⟨Z3317,(R (R Z7694 u34 34) u98 98),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3647,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u21 Z1057 21),Z4598,(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R u52 Z1828 52),Z5425,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨Z2829,(R (R Z6847 u34 34) u98 98),Z2829,Z2829⟩⟩,⟨⟨Z298,Z3881,Z298,Z298⟩,⟨(R Z1224 u8 8),(R (R Z4762 u8 8) u72 72),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R Z2060 u72 72),Z5750,(R Z2060 u72 72),(R Z2060 u72 72)⟩,⟨(R u121 Z2977 121),Z7015,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u80 Z596 80),Z4130,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨(R u91 Z1421 91),(R (R Z4891 u8 8) u72 72),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2341,Z6090,Z2341,Z2341⟩,⟨Z3211,(R Z7285 u119 119),Z3211,Z3211⟩⟩,⟨⟨Z744,Z4360,Z744,Z744⟩,⟨Z1550,Z5316,Z1550,Z1550⟩,⟨(R Z2644 u116 116),Z6592,(R Z2644 u116 116),(R Z2644 u116 116)⟩,⟨Z3373,(R (R Z7754 u34 34) u98 98),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R (R Z87 u82 82) u98 98),Z3708,(R (R Z87 u82 82) u98 98),(R (R Z87 u82 82) u98 98)⟩,⟨(R u18 Z1106 18),(R Z4652 u112 112),(R u18 Z1106 18),(R u18 Z1106 18)⟩,⟨(R u101 Z1892 101),Z5458,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u52 Z2872 52),Z6889,(R u52 Z2872 52),(R u52 Z2872 52)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z3998 u8 8) u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1252 u72 72),(R (R Z4796 u8 8) u72 72),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u108 Z2144 108),(R Z5843 u112 112),(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u108 Z3094 108),Z7119,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨(R Z640 u5 5),Z4218,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1476,Z5058,Z1476,Z1476⟩,⟨(R Z2381 u112 112),Z6202,(R Z2381 u112 112),(R Z2381 u112 112)⟩,⟨Z3268,Z7367,Z3268,Z3268⟩⟩,⟨⟨(R u80 Z804 80),(R Z4442 u112 112),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R u91 Z1590 91),Z5335,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u52 Z2661 52),(R Z6704 u119 119),(R u52 Z2661 52),(R u52 Z2661 52)⟩,⟨Z3433,Z7784,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3764,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1144 u82 82) u85 85),Z4680,(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨(R u101 Z1940 101),Z5507,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R (R Z2910 u116 116) u119 119),Z6924,(R (R Z2910 u116 116) u119 119),(R (R Z2910 u116 116) u119 119)⟩⟩,⟨⟨Z492,(R (R Z4034 u8 8) u72 72),Z492,Z492⟩,⟨Z1356,(R (R Z4821 u8 8) u72 72),Z1356,Z1356⟩,⟨(R u108 Z2252 108),Z5870,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u121 Z3150 121),(R Z7150 u119 119),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z680,(R Z4286 u112 112),Z680,Z680⟩,⟨Z1509,Z5096,Z1509,Z1509⟩,⟨(R Z2431 u112 112),(R (R Z6456 u34 34) u98 98),(R Z2431 u112 112),(R Z2431 u112 112)⟩,⟨Z3285,(R (R Z7651 u34 34) u98 98),Z3285,Z3285⟩⟩,⟨⟨(R u18 (R Z905 u17 17) 18),Z4500,(R u18 (R Z905 u17 17) 18),(R u18 (R Z905 u17 17) 18)⟩,⟨Z1641,Z5372,Z1641,Z1641⟩,⟨(R u37 (R u21 Z2719 21) 37),Z6748,(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩,⟨Z3517,(R Z7840 u119 119),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3596,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u52 Z1007 52),Z4552,(R u52 Z1007 52),(R u52 Z1007 52)⟩,⟨Z1787,Z5408,Z1787,Z1787⟩,⟨Z2797,Z6824,Z2797,Z2797⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3859,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R Z1199 u119 119),Z4726,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R Z2009 u119 119),Z5649,(R Z2009 u119 119),(R Z2009 u119 119)⟩,⟨(R u57 Z2947 57),(R (R Z6998 u34 34) u98 98),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u91 Z558 91),(R Z4096 u112 112),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1392 91),(R (R Z4864 u8 8) u72 72),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u101 Z2304 101),Z6058,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3199,(R (R Z7254 u34 34) u98 98),Z3199,Z3199⟩⟩,⟨⟨(R u80 Z712 80),Z4331,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨Z1537,Z5171,Z1537,Z1537⟩,⟨(R u18 Z2559 18),(R (R Z6560 u34 34) u98 98),(R u18 Z2559 18),(R u18 Z2559 18)⟩,⟨Z3326,(R Z7721 u119 119),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3663,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u21 (R (R Z1067 u5 5) u17 17) 21),Z4616,(R u21 (R (R Z1067 u5 5) u17 17) 21),(R u21 (R (R Z1067 u5 5) u17 17) 21)⟩,⟨(R u108 Z1853 108),Z5431,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u52 Z2860 52),(R Z6854 u119 119),(R u52 Z2860 52),(R u52 Z2860 52)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3888,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨Z1231,(R (R Z4776 u8 8) u72 72),Z1231,Z1231⟩,⟨(R u57 Z2067 57),Z5775,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2982 121),Z7050,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u108 (R u80 Z604 80) 108),Z4144,(R u108 (R u80 Z604 80) 108),(R u108 (R u80 Z604 80) 108)⟩,⟨(R u91 Z1425 91),(R (R Z4899 u8 8) u72 72),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R Z2350 u38 38),Z6122,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3240,Z7337,Z3240,Z3240⟩⟩,⟨⟨(R u80 Z753 80),Z4368,(R u80 Z753 80),(R u80 Z753 80)⟩,⟨(R u27 Z1558 27),Z5322,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u52 Z2649 52),Z6610,(R u52 Z2649 52),(R u52 Z2649 52)⟩,⟨Z3380,(R (R Z7760 u34 34) u98 98),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3746,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1110,(R Z4659 u112 112),Z1110,Z1110⟩,⟨(R u101 Z1896 101),Z5471,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u52 Z2876 52),(R Z6899 u119 119),(R u52 Z2876 52),(R u52 Z2876 52)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4006 u8 8) u72 72),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z4800 u8 8) u72 72),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2159 108),(R Z5850 u112 112),(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u57 Z3106 57),(R (R Z7131 u34 34) u98 98),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z647,Z4250,Z647,Z647⟩,⟨Z1496,Z5077,Z1496,Z1496⟩,⟨Z2388,(R (R Z6253 u34 34) u98 98),Z2388,Z2388⟩,⟨Z3272,(R Z7375 u119 119),Z3272,Z3272⟩⟩,⟨⟨(R u80 (R Z824 u72 72) 80),Z4454,(R u80 (R Z824 u72 72) 80),(R u80 (R Z824 u72 72) 80)⟩,⟨(R u91 Z1597 91),Z5339,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u52 Z2665 52),(R Z6712 u119 119),(R u52 Z2665 52),(R u52 Z2665 52)⟩,⟨Z3441,(R Z7794 u119 119),Z3441,Z3441⟩⟩⟩,⟨⟨⟨Z149,Z3810,Z149,Z149⟩,⟨Z1148,Z4690,Z1148,Z1148⟩,⟨(R u37 Z1959 37),Z5538,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u121 Z2930 121),(R (R Z6972 u34 34) u98 98),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z503,(R (R Z4040 u8 8) u72 72),Z503,Z503⟩,⟨(R u27 Z1365 27),(R (R Z4826 u8 8) u72 72),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2259 108),Z5956,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨Z3172,Z7177,Z3172,Z3172⟩⟩,⟨⟨Z690,Z4292,Z690,Z690⟩,⟨Z1513,Z5100,Z1513,Z1513⟩,⟨Z2437,(R (R Z6494 u34 34) u98 98),Z2437,Z2437⟩,⟨Z3294,Z7661,Z3294,Z3294⟩⟩,⟨⟨(R u27 Z941 27),Z4518,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1647,Z5377,Z1647,Z1647⟩,⟨(R (R Z2748 u85 85) u119 119),Z6756,(R (R Z2748 u85 85) u119 119),(R (R Z2748 u85 85) u119 119)⟩,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3614,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1036 u82 82),Z4570,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨Z1812,Z5412,Z1812,Z1812⟩,⟨Z2803,Z6830,Z2803,Z2803⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3864,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z1203,(R (R Z4747 u8 8) u72 72),Z1203,Z1203⟩,⟨(R (R Z2033 u8 8) u38 38),(R Z5732 u112 112),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u57 Z2952 57),Z7003,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z579,Z4104,Z579,Z579⟩,⟨(R u27 Z1396 27),(R (R (R Z4883 u8 8) u72 72) u112 112),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u101 Z2313 101),(R (R Z6064 u34 34) u98 98),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3203,Z7259,Z3203,Z3203⟩⟩,⟨⟨Z716,(R Z4344 u112 112),Z716,Z716⟩,⟨Z1542,Z5183,Z1542,Z1542⟩,⟨(R (R (R Z2591 u82 82) u98 98) u116 116),(R (R (R Z6564 u34 34) u98 98) u119 119),(R (R (R Z2591 u82 82) u98 98) u116 116),(R (R (R Z2591 u82 82) u98 98) u116 116)⟩,⟨Z3339,(R (R Z7738 u34 34) u98 98),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3670,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u21 Z1098 21),Z4626,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u37 Z1880 37),(R Z5436 u112 112),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u52 Z2864 52),(R Z6861 u119 119),(R u52 Z2864 52),(R u52 Z2864 52)⟩⟩,⟨⟨(R Z348 u72 72),(R (R Z3980 u8 8) u72 72),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1238,(R (R Z4785 u8 8) u72 72),Z1238,Z1238⟩,⟨(R u121 Z2096 121),Z5780,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7066 u119 119),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u108 (R u80 Z610 80) 108),Z4174,(R u108 (R u80 Z610 80) 108),(R u108 (R u80 Z610 80) 108)⟩,⟨(R u91 Z1430 91),(R (R Z4903 u8 8) u72 72),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2362,(R (R Z6132 u34 34) u98 98),Z2362,Z2362⟩,⟨(R Z3259 u119 119),(R (R Z7354 u34 34) u98 98),(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩,⟨⟨(R u80 Z758 80),Z4398,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u27 Z1566 27),Z5326,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u52 Z2653 52),(R Z6623 u119 119),(R u52 Z2653 52),(R u52 Z2653 52)⟩,⟨Z3386,(R (R Z7767 u34 34) u98 98),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3752,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u18 Z1114 18),(R Z4666 u112 112),(R u18 Z1114 18),(R u18 Z1114 18)⟩,⟨(R u101 Z1901 101),(R Z5490 u112 112),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2899,Z6908,Z2899,Z2899⟩⟩,⟨⟨Z471,(R (R Z4016 u8 8) u72 72),Z471,Z471⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R (R Z4806 u8 8) u72 72) u112 112),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2193 u44 44),Z5854,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z3132 121),(R (R Z7136 u34 34) u98 98),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z668,Z4262,Z668,Z668⟩,⟨Z1501,Z5084,Z1501,Z1501⟩,⟨Z2403,Z6258,Z2403,Z2403⟩,⟨Z3276,(R (R Z7633 u34 34) u98 98),Z3276,Z3276⟩⟩,⟨⟨(R (R u80 (R Z828 u72 72) 80) u112 112),Z4464,(R (R u80 (R Z828 u72 72) 80) u112 112),(R (R u80 (R Z828 u72 72) 80) u112 112)⟩,⟨Z1621,Z5348,Z1621,Z1621⟩,⟨(R u52 Z2670 52),Z6720,(R u52 Z2670 52),(R u52 Z2670 52)⟩,⟨Z3447,Z7807,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3817,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1154,Z4702,Z1154,Z1154⟩,⟨(R u37 Z1969 37),(R Z5567 u112 112),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u121 Z2934 121),Z6977,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z508,(R (R Z4048 u8 8) u72 72),Z508,Z508⟩,⟨(R u91 Z1379 91),(R (R Z4834 u8 8) u72 72),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2269 108),Z5986,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3180,Z7182,Z3180,Z3180⟩⟩,⟨⟨(R u80 Z700 80),Z4304,(R u80 Z700 80),(R u80 Z700 80)⟩,⟨Z1517,Z5123,Z1517,Z1517⟩,⟨(R (R Z2457 u16 16) u44 44),(R (R Z6536 u34 34) u98 98),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨Z3303,Z7673,Z3303,Z3303⟩⟩,⟨⟨(R u91 Z967 91),(R Z4528 u112 112),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u80 Z1651 80),Z5388,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R Z2776 u38 38),(R Z6762 u119 119),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3620,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1040 u116 116),Z4582,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1817,Z5416,Z1817,Z1817⟩,⟨Z2811,(R (R Z6842 u34 34) u98 98),Z2811,Z2811⟩⟩,⟨⟨(R Z294 u72 72),Z3874,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1212,(R (R Z4755 u8 8) u72 72),Z1212,Z1212⟩,⟨Z2043,Z5741,Z2043,Z2043⟩,⟨(R u121 Z2973 121),Z7010,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4114,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u27 Z1400 27),(R (R (R Z4887 u8 8) u72 72) u112 112),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2325,Z6072,Z2325,Z2325⟩,⟨Z3207,Z7269,Z3207,Z3207⟩⟩,⟨⟨Z735,Z4352,Z735,Z735⟩,⟨Z1546,Z5198,Z1546,Z1546⟩,⟨(R u52 Z2600 52),Z6571,(R u52 Z2600 52),(R u52 Z2600 52)⟩,⟨Z3353,(R (R Z7743 u34 34) u98 98),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3692,(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨(R u21 (R u18 Z1102 18) 21),Z4640,(R u21 (R u18 Z1102 18) 21),(R u21 (R u18 Z1102 18) 21)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z5443,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2868,Z6873,Z2868,Z2868⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z3990 u8 8) u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1248 u72 72),(R (R (R Z4792 u8 8) u72 72) u112 112),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2117,(R Z5839 u112 112),Z2117,Z2117⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7110,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z628,Z4186,Z628,Z628⟩,⟨(R u21 Z1456 21),(R Z4959 u112 112),(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨(R Z2377 u112 112),Z6166,(R Z2377 u112 112),(R Z2377 u112 112)⟩,⟨Z3264,(R (R (R Z7360 u34 34) u98 98) u119 119),Z3264,Z3264⟩⟩,⟨⟨Z764,Z4426,Z764,Z764⟩,⟨(R u91 Z1580 91),Z5330,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u52 Z2657 52),(R Z6666 u119 119),(R u52 Z2657 52),(R u52 Z2657 52)⟩,⟨Z3413,Z7773,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3758,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1137,(R Z4671 u112 112),Z1137,Z1137⟩,⟨(R u101 Z1933 101),Z5496,(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨(R (R Z2906 u116 116) u119 119),Z6920,(R (R Z2906 u116 116) u119 119),(R (R Z2906 u116 116) u119 119)⟩⟩,⟨⟨Z480,(R (R (R Z4024 u8 8) u72 72) u112 112),Z480,Z480⟩,⟨Z1345,(R (R Z4811 u8 8) u72 72),Z1345,Z1345⟩,⟨(R u108 Z2203 108),Z5861,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 Z3142 121),(R Z7143 u119 119),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z676,Z4272,Z676,Z676⟩,⟨Z1505,Z5091,Z1505,Z1505⟩,⟨Z2408,(R Z6286 u119 119),Z2408,Z2408⟩,⟨Z3281,(R (R Z7646 u34 34) u98 98),Z3281,Z3281⟩⟩,⟨⟨(R u18 Z896 18),Z4474,(R u18 Z896 18),(R u18 Z896 18)⟩,⟨(R Z1631 u16 16),Z5361,(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u37 (R u21 Z2710 21) 37),(R Z6729 u119 119),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨Z3489,(R Z7815 u119 119),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z183,Z3823,Z183,Z183⟩,⟨(R u21 Z1164 21),Z4710,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u37 Z1973 37),Z5574,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 Z2939 121),Z6983,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u27 Z518 27),Z4064,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1383 91),(R (R Z4847 u8 8) u72 72),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R (R u108 Z2274 108) u112 112),Z5998,(R (R u108 Z2274 108) u112 112),(R (R u108 Z2274 108) u112 112)⟩,⟨Z3188,Z7232,Z3188,Z3188⟩⟩,⟨⟨Z704,Z4312,Z704,Z704⟩,⟨Z1521,(R Z5141 u112 112),Z1521,Z1521⟩,⟨(R u121 Z2516 121),(R (R Z6540 u34 34) u98 98),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨(R Z3313 u112 112),(R (R Z7688 u34 34) u98 98),(R Z3313 u112 112),(R Z3313 u112 112)⟩⟩,⟨⟨(R u91 Z977 91),Z4536,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z5400 u112 112),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2780,(R (R Z6769 u34 34) u98 98),Z2780,Z2780⟩,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3575,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u52 (R u18 Z1002 18) 52),Z4546,(R u52 (R u18 Z1002 18) 52),(R u52 (R u18 Z1002 18) 52)⟩,⟨Z1765,Z5405,Z1765,Z1765⟩,⟨Z2792,Z6820,Z2792,Z2792⟩⟩,⟨⟨Z191,Z3841,Z191,Z191⟩,⟨(R (R Z1196 u85 85) u119 119),Z4720,(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨(R u101 Z1995 101),(R Z5601 u112 112),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u121 Z2944 121),(R (R Z6993 u34 34) u98 98),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u91 Z550 91),Z4078,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1389 91),(R (R Z4858 u8 8) u72 72),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u37 Z2285 37),Z6038,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3196,(R (R Z7249 u34 34) u98 98),Z3196,Z3196⟩⟩,⟨⟨(R u80 Z709 80),Z4326,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨Z1534,Z5161,Z1534,Z1534⟩,⟨(R u18 Z2548 18),(R (R Z6551 u34 34) u98 98),(R u18 Z2548 18),(R u18 Z2548 18)⟩,⟨Z3319,(R (R (R Z7695 u34 34) u98 98) u119 119),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3649,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u21 (R (R Z1063 u5 5) u17 17) 21),Z4602,(R u21 (R (R Z1063 u5 5) u17 17) 21),(R u21 (R (R Z1063 u5 5) u17 17) 21)⟩,⟨(R u52 Z1837 52),Z5426,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨Z2830,Z6848,Z2830,Z2830⟩⟩,⟨⟨Z300,Z3883,Z300,Z300⟩,⟨(R Z1225 u8 8),(R (R Z4764 u8 8) u72 72),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R (R Z2061 u72 72) u112 112),Z5751,(R (R Z2061 u72 72) u112 112),(R (R Z2061 u72 72) u112 112)⟩,⟨(R u121 Z2978 121),(R Z7029 u119 119),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u108 (R u80 Z598 80) 108),Z4131,(R u108 (R u80 Z598 80) 108),(R u108 (R u80 Z598 80) 108)⟩,⟨(R u91 Z1422 91),(R (R Z4894 u8 8) u72 72),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2342,(R Z6094 u119 119),Z2342,Z2342⟩,⟨Z3219,(R Z7290 u119 119),Z3219,Z3219⟩⟩,⟨⟨(R Z749 u16 16),Z4362,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1551,Z5317,Z1551,Z1551⟩,⟨(R (R Z2645 u116 116) u119 119),(R Z6594 u119 119),(R (R Z2645 u116 116) u119 119),(R (R Z2645 u116 116) u119 119)⟩,⟨Z3375,(R (R Z7756 u34 34) u98 98),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z88,Z3716,Z88,Z88⟩,⟨(R u18 Z1107 18),(R Z4654 u112 112),(R u18 Z1107 18),(R u18 Z1107 18)⟩,⟨(R u101 Z1893 101),Z5461,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2873,(R (R Z6891 u34 34) u98 98),Z2873,Z2873⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4000 u8 8) u72 72),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1253 u72 72),(R (R Z4797 u8 8) u72 72),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2150,(R Z5846 u112 112),Z2150,Z2150⟩,⟨(R u108 Z3097 108),(R Z7126 u119 119),(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨(R Z642 u5 5),(R Z4226 u112 112),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1483,Z5065,Z1483,Z1483⟩,⟨Z2382,Z6204,Z2382,Z2382⟩,⟨Z3269,Z7371,Z3269,Z3269⟩⟩,⟨⟨(R u80 Z806 80),(R Z4444 u112 112),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u91 Z1591 91),Z5336,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u52 Z2662 52),Z6706,(R u52 Z2662 52),(R u52 Z2662 52)⟩,⟨Z3434,(R Z7785 u119 119),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3793,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1145 u85 85),Z4684,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u101 Z1941 101),Z5508,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R Z2911 u116 116),Z6926,(R Z2911 u116 116),(R Z2911 u116 116)⟩⟩,⟨⟨Z497,(R (R Z4035 u8 8) u72 72),Z497,Z497⟩,⟨(R Z1357 u82 82),(R (R Z4822 u8 8) u72 72),(R Z1357 u82 82),(R Z1357 u82 82)⟩,⟨(R u108 Z2253 108),Z5871,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨Z3155,Z7151,Z3155,Z3155⟩⟩,⟨⟨Z681,(R Z4288 u112 112),Z681,Z681⟩,⟨Z1510,Z5097,Z1510,Z1510⟩,⟨(R Z2432 u112 112),Z6462,(R Z2432 u112 112),(R Z2432 u112 112)⟩,⟨Z3288,Z7652,Z3288,Z3288⟩⟩,⟨⟨(R u18 (R Z906 u17 17) 18),Z4506,(R u18 (R Z906 u17 17) 18),(R u18 (R Z906 u17 17) 18)⟩,⟨(R u80 Z1642 80),Z5373,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u37 (R u21 Z2720 21) 37),Z6753,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨Z3519,(R Z7846 u119 119),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u17 17),Z3598,(R (R (R u1 Z18 1) u5 5) u17 17),(R (R (R u1 Z18 1) u5 5) u17 17)⟩,⟨(R u52 Z1008 52),Z4554,(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨Z1788,Z5409,Z1788,Z1788⟩,⟨Z2800,Z6826,Z2800,Z2800⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3860,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R (R Z1200 u85 85) u119 119),Z4728,(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨Z2011,Z5668,Z2011,Z2011⟩,⟨(R u57 Z2949 57),(R (R (R Z6999 u34 34) u98 98) u119 119),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z560,Z4098,Z560,Z560⟩,⟨(R u91 Z1393 91),(R (R Z4872 u8 8) u72 72),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u101 Z2307 101),(R (R Z6061 u34 34) u98 98),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3200,(R (R (R Z7255 u34 34) u98 98) u119 119),Z3200,Z3200⟩⟩,⟨⟨(R u80 Z713 80),Z4340,(R u80 Z713 80),(R u80 Z713 80)⟩,⟨Z1539,(R Z5174 u112 112),Z1539,Z1539⟩,⟨(R (R Z2588 u98 98) u116 116),(R (R (R Z6561 u34 34) u98 98) u119 119),(R (R Z2588 u98 98) u116 116),(R (R Z2588 u98 98) u116 116)⟩,⟨Z3327,(R (R Z7733 u34 34) u98 98),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3665,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1095,Z4618,Z1095,Z1095⟩,⟨(R u108 Z1862 108),Z5432,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2861,Z6857,Z2861,Z2861⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),(R (R Z3976 u8 8) u72 72),(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨Z1232,(R (R (R Z4777 u8 8) u72 72) u112 112),Z1232,Z1232⟩,⟨(R u57 Z2076 57),Z5776,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7052,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u108 Z606 108),(R Z4162 u112 112),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u91 Z1427 91),(R (R Z4900 u8 8) u72 72),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2351 u38 38),(R (R Z6129 u34 34) u98 98),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3241,(R (R Z7343 u34 34) u98 98),Z3241,Z3241⟩⟩,⟨⟨(R u80 Z754 80),Z4390,(R u80 Z754 80),(R u80 Z754 80)⟩,⟨(R u27 Z1559 27),Z5323,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u52 Z2650 52),Z6618,(R u52 Z2650 52),(R u52 Z2650 52)⟩,⟨Z3382,(R (R (R Z7761 u34 34) u98 98) u119 119),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3747,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1111,(R Z4660 u112 112),Z1111,Z1111⟩,⟨(R u101 Z1897 101),(R Z5474 u112 112),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u52 Z2877 52),Z6901,(R u52 Z2877 52),(R u52 Z2877 52)⟩⟩,⟨⟨Z455,(R (R Z4008 u8 8) u72 72),Z455,Z455⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z4801 u8 8) u72 72),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2168 u98 98),(R Z5851 u112 112),(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R u57 Z3112 57),(R (R Z7132 u34 34) u98 98),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z648,Z4252,Z648,Z648⟩,⟨(R Z1498 u85 85),Z5079,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2389,(R (R Z6254 u34 34) u98 98),Z2389,Z2389⟩,⟨Z3273,Z7376,Z3273,Z3273⟩⟩,⟨⟨(R (R u80 (R Z825 u72 72) 80) u112 112),Z4456,(R (R u80 (R Z825 u72 72) 80) u112 112),(R (R u80 (R Z825 u72 72) 80) u112 112)⟩,⟨(R u91 Z1598 91),Z5340,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u52 Z2666 52),Z6714,(R u52 Z2666 52),(R u52 Z2666 52)⟩,⟨Z3443,Z7803,Z3443,Z3443⟩⟩⟩,⟨⟨⟨Z161,Z3811,Z161,Z161⟩,⟨(R u21 Z1150 21),Z4692,(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R u37 Z1960 37),Z5545,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u121 Z2931 121),Z6973,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z504,(R (R Z4042 u8 8) u72 72),Z504,Z504⟩,⟨(R u27 Z1372 27),(R (R Z4827 u8 8) u72 72),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u108 Z2263 108),Z5958,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨Z3173,(R (R Z7178 u34 34) u98 98),Z3173,Z3173⟩⟩,⟨⟨Z691,Z4296,Z691,Z691⟩,⟨Z1514,Z5111,Z1514,Z1514⟩,⟨Z2438,(R (R Z6496 u34 34) u98 98),Z2438,Z2438⟩,⟨Z3295,Z7662,Z3295,Z3295⟩⟩,⟨⟨(R u27 Z945 27),Z4520,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u80 Z1648 80),Z5378,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨Z2753,Z6758,Z2753,Z2753⟩,Z3525⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3615,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1037 u82 82) u116 116),Z4572,(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,⟨Z1813,Z5413,Z1813,Z1813⟩,⟨Z2804,Z6833,Z2804,Z2804⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z3866,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨Z1206,(R (R Z4752 u8 8) u72 72),Z1206,Z1206⟩,⟨(R (R Z2034 u8 8) u38 38),(R Z5735 u112 112),(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,⟨(R u57 Z2953 57),Z7004,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z4106,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R u27 Z1397 27),(R (R (R Z4884 u8 8) u72 72) u112 112),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u101 Z2316 101),Z6066,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3204,Z7262,Z3204,Z3204⟩⟩,⟨⟨Z717,Z4346,Z717,Z717⟩,⟨Z1543,Z5188,Z1543,Z1543⟩,⟨(R (R Z2592 u82 82) u98 98),(R (R Z6566 u34 34) u98 98),(R (R Z2592 u82 82) u98 98),(R (R Z2592 u82 82) u98 98)⟩,⟨Z3341,(R (R (R Z7739 u34 34) u98 98) u119 119),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3689,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨(R u21 Z1099 21),Z4628,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u37 Z1882 37),Z5438,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u52 Z2865 52),Z6862,(R u52 Z2865 52),(R u52 Z2865 52)⟩⟩,⟨⟨(R Z349 u72 72),(R (R Z3984 u8 8) u72 72),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1240,(R (R Z4786 u8 8) u72 72),Z1240,Z1240⟩,⟨(R u121 Z2102 121),Z5783,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7067,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u108 Z611 108),Z4180,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1446,Z4917,Z1446,Z1446⟩,⟨Z2365,Z6138,Z2365,Z2365⟩,⟨Z3260,(R (R Z7356 u34 34) u98 98),Z3260,Z3260⟩⟩,⟨⟨(R u80 Z759 80),Z4408,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u27 Z1570 27),Z5327,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u52 Z2654 52),(R Z6624 u119 119),(R u52 Z2654 52),(R u52 Z2654 52)⟩,⟨Z3388,(R (R (R Z7768 u34 34) u98 98) u119 119),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3754,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1115,(R Z4667 u112 112),Z1115,Z1115⟩,⟨(R u101 Z1902 101),(R Z5492 u112 112),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2900,Z6909,Z2900,Z2900⟩⟩,⟨⟨Z474,(R (R Z4020 u8 8) u72 72),Z474,Z474⟩,⟨Z1307,(R (R Z4807 u8 8) u72 72),Z1307,Z1307⟩,⟨(R u108 Z2197 108),Z5857,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 Z3136 121),Z7137,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z669,Z4264,Z669,Z669⟩,⟨Z1502,Z5086,Z1502,Z1502⟩,⟨Z2404,Z6260,Z2404,Z2404⟩,⟨Z3277,Z7640,Z3277,Z3277⟩⟩,⟨⟨(R (R u80 (R Z829 u72 72) 80) u112 112),Z4466,(R (R u80 (R Z829 u72 72) 80) u112 112),(R (R u80 (R Z829 u72 72) 80) u112 112)⟩,⟨Z1628,Z5350,Z1628,Z1628⟩,⟨(R u52 Z2672 52),(R (R Z6721 u34 34) u98 98),(R u52 Z2672 52),(R u52 Z2672 52)⟩,⟨Z3449,Z7809,Z3449,Z3449⟩⟩⟩,⟨⟨⟨Z165,Z3818,Z165,Z165⟩,⟨Z1158,Z4704,Z1158,Z1158⟩,⟨(R u37 Z1970 37),(R Z5568 u112 112),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u121 Z2935 121),Z6979,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z509,Z4056,Z509,Z509⟩,⟨(R u91 Z1380 91),(R (R Z4836 u8 8) u72 72),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R (R u108 Z2270 108) u112 112),(R (R Z5990 u34 34) u98 98),(R (R u108 Z2270 108) u112 112),(R (R u108 Z2270 108) u112 112)⟩,⟨Z3181,Z7185,Z3181,Z3181⟩⟩,⟨⟨(R u80 Z701 80),Z4306,(R u80 Z701 80),(R u80 Z701 80)⟩,⟨Z1518,Z5125,Z1518,Z1518⟩,⟨(R (R Z2458 u16 16) u44 44),(R (R Z6537 u34 34) u98 98),(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩,⟨Z3305,Z7675,Z3305,Z3305⟩⟩,⟨⟨(R u91 Z970 91),Z4530,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u80 Z1652 80),Z5393,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R Z2777 u38 38),Z6763,(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3642,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1041 u82 82) u116 116),Z4584,(R (R Z1041 u82 82) u116 116),(R (R Z1041 u82 82) u116 116)⟩,⟨Z1818,Z5417,Z1818,Z1818⟩,⟨Z2813,(R (R Z6843 u34 34) u98 98),Z2813,Z2813⟩⟩,⟨⟨(R Z295 u72 72),Z3875,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1216,(R (R Z4756 u8 8) u72 72),Z1216,Z1216⟩,⟨Z2049,Z5747,Z2049,Z2049⟩,⟨(R u121 Z2974 121),Z7011,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z4116,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R u27 Z1401 27),(R (R (R Z4888 u8 8) u72 72) u112 112),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2329,Z6078,Z2329,Z2329⟩,⟨Z3208,(R Z7270 u119 119),Z3208,Z3208⟩⟩,⟨⟨Z737,Z4354,Z737,Z737⟩,⟨Z1547,Z5204,Z1547,Z1547⟩,⟨Z2636,Z6572,Z2636,Z2636⟩,⟨Z3357,(R (R Z7745 u34 34) u98 98),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3694,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u21 Z1103 21),Z4642,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u101 Z1889 101),(R Z5447 u112 112),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2869,Z6875,Z2869,Z2869⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z3991 u8 8) u72 72),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1249,(R (R Z4793 u8 8) u72 72),Z1249,Z1249⟩,⟨Z2124,(R Z5840 u112 112),Z2124,Z2124⟩,⟨Z3052,Z7113,Z3052,Z3052⟩⟩,⟨⟨Z634,Z4188,Z634,Z634⟩,⟨(R u21 Z1461 21),Z4962,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R Z2378 u112 112),Z6190,(R Z2378 u112 112),(R Z2378 u112 112)⟩,⟨Z3265,(R (R Z7361 u34 34) u98 98),Z3265,Z3265⟩⟩,⟨⟨Z765,Z4428,Z765,Z765⟩,⟨(R u91 Z1584 91),Z5331,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u52 Z2658 52),Z6672,(R u52 Z2658 52),(R u52 Z2658 52)⟩,⟨Z3415,(R Z7774 u119 119),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3760,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1141,(R Z4672 u112 112),Z1141,Z1141⟩,⟨(R u101 Z1934 101),Z5498,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨(R (R Z2907 u116 116) u119 119),Z6921,(R (R Z2907 u116 116) u119 119),(R (R Z2907 u116 116) u119 119)⟩⟩,⟨⟨Z481,(R (R Z4026 u8 8) u72 72),Z481,Z481⟩,⟨Z1352,(R (R Z4812 u8 8) u72 72),Z1352,Z1352⟩,⟨(R u108 Z2205 108),Z5862,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u121 Z3143 121),Z7146,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z677,Z4276,Z677,Z677⟩,⟨Z1506,Z5092,Z1506,Z1506⟩,⟨Z2427,(R Z6288 u119 119),Z2427,Z2427⟩,⟨Z3282,(R (R Z7647 u34 34) u98 98),Z3282,Z3282⟩⟩,⟨⟨(R u18 Z898 18),Z4478,(R u18 Z898 18),(R u18 Z898 18)⟩,⟨(R Z1632 u16 16),(R Z5366 u112 112),(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R u37 Z2712 37),Z6731,(R u37 Z2712 37),(R u37 Z2712 37)⟩,⟨Z3491,Z7816,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z187,Z3824,Z187,Z187⟩,⟨Z1173,Z4712,Z1173,Z1173⟩,⟨(R u37 Z1974 37),Z5577,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2940 121),Z6986,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u27 Z522 27),Z4068,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1384 91),(R (R (R Z4852 u8 8) u72 72) u112 112),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R (R u108 Z2275 108) u112 112),Z6010,(R (R u108 Z2275 108) u112 112),(R (R u108 Z2275 108) u112 112)⟩,⟨Z3192,Z7233,Z3192,Z3192⟩⟩,⟨⟨Z705,Z4318,Z705,Z705⟩,⟨Z1524,Z5144,Z1524,Z1524⟩,⟨(R u121 Z2525 121),(R (R Z6546 u34 34) u98 98),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨(R Z3314 u112 112),(R (R Z7689 u34 34) u98 98),(R Z3314 u112 112),(R Z3314 u112 112)⟩⟩,⟨⟨(R u91 Z980 91),Z4538,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z5401 u112 112),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2781,Z6771,Z2781,Z2781⟩,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3589,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u18 Z1003 18),Z4548,(R u18 Z1003 18),(R u18 Z1003 18)⟩,⟨Z1773,Z5406,Z1773,Z1773⟩,⟨Z2793,Z6821,Z2793,Z2793⟩⟩,⟨⟨(R Z192 u72 72),Z3854,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R (R Z1197 u85 85) u119 119),Z4722,(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨(R u101 Z1997 101),Z5641,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u121 Z2945 121),(R (R Z6995 u34 34) u98 98),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u91 Z554 91),Z4080,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1390 91),(R (R (R Z4861 u8 8) u72 72) u112 112),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u37 Z2290 37),Z6040,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z3197,(R (R Z7251 u34 34) u98 98),Z3197,Z3197⟩⟩,⟨⟨(R u80 Z710 80),Z4327,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨Z1535,(R Z5165 u112 112),Z1535,Z1535⟩,⟨(R u52 (R u18 Z2554 18) 52),(R (R Z6552 u34 34) u98 98),(R u52 (R u18 Z2554 18) 52),(R u52 (R u18 Z2554 18) 52)⟩,⟨Z3321,(R (R Z7696 u34 34) u98 98),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3651,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u21 (R (R Z1065 u5 5) u17 17) 21),Z4608,(R u21 (R (R Z1065 u5 5) u17 17) 21),(R u21 (R (R Z1065 u5 5) u17 17) 21)⟩,⟨(R u108 Z1849 108),Z5427,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2831,Z6850,Z2831,Z2831⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3885,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R Z1227 u8 8),(R (R Z4767 u8 8) u72 72),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R (R Z2062 u72 72) u112 112),Z5752,(R (R Z2062 u72 72) u112 112),(R (R Z2062 u72 72) u112 112)⟩,⟨(R u121 Z2979 121),(R (R Z7043 u34 34) u98 98),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u80 Z602 80),Z4132,(R u80 Z602 80),(R u80 Z602 80)⟩,⟨(R u91 Z1423 91),(R (R Z4895 u8 8) u72 72),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2345,(R Z6096 u119 119),Z2345,Z2345⟩,⟨Z3233,(R (R Z7333 u34 34) u98 98),Z3233,Z3233⟩⟩,⟨⟨(R u80 Z751 80),Z4364,(R u80 Z751 80),(R u80 Z751 80)⟩,⟨Z1552,(R Z5320 u112 112),Z1552,Z1552⟩,⟨(R Z2646 u119 119),Z6598,(R Z2646 u119 119),(R Z2646 u119 119)⟩,⟨Z3376,(R (R (R Z7757 u34 34) u98 98) u119 119),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3742,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u18 Z1108 18),(R Z4656 u112 112),(R u18 Z1108 18),(R u18 Z1108 18)⟩,⟨(R u101 Z1894 101),Z5462,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2874,Z6892,Z2874,Z2874⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4003 u8 8) u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z4798 u8 8) u72 72),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2155 108),(R Z5848 u112 112),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R Z3100 u116 116),(R (R Z7128 u34 34) u98 98),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R Z643 u5 5),Z4234,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R Z1494 u85 85),(R Z5066 u112 112),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2383,Z6248,Z2383,Z2383⟩,⟨Z3270,Z7372,Z3270,Z3270⟩⟩,⟨⟨(R u80 Z809 80),Z4446,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R u91 Z1592 91),Z5337,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u52 Z2663 52),Z6708,(R u52 Z2663 52),(R u52 Z2663 52)⟩,⟨Z3437,Z7788,Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z139,Z3794,Z139,Z139⟩,⟨(R (R Z1146 u82 82) u85 85),Z4686,(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨(R Z1957 u98 98),Z5516,(R Z1957 u98 98),(R Z1957 u98 98)⟩,⟨(R u57 Z2924 57),(R Z6930 u119 119),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z498,(R (R Z4036 u8 8) u72 72),Z498,Z498⟩,⟨(R Z1358 u82 82),(R (R Z4823 u8 8) u72 72),(R Z1358 u82 82),(R Z1358 u82 82)⟩,⟨(R u108 Z2257 108),Z5872,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨Z3158,Z7158,Z3158,Z3158⟩⟩,⟨⟨Z688,Z4290,Z688,Z688⟩,⟨Z1511,Z5098,Z1511,Z1511⟩,⟨(R Z2433 u112 112),Z6482,(R Z2433 u112 112),(R Z2433 u112 112)⟩,⟨Z3291,Z7654,Z3291,Z3291⟩⟩,⟨⟨(R u18 (R Z908 u17 17) 18),Z4510,(R u18 (R Z908 u17 17) 18),(R u18 (R Z908 u17 17) 18)⟩,⟨(R u80 Z1644 80),(R Z5375 u112 112),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u101 Z2732 101),(R (R Z6754 u34 34) u98 98),(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3521,(R Z7848 u119 119),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3603,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1021,(R Z4562 u112 112),Z1021,Z1021⟩,⟨Z1791,Z5410,Z1791,Z1791⟩,⟨Z2801,(R Z6827 u119 119),Z2801,Z2801⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3861,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1201,Z4730,Z1201,Z1201⟩,⟨Z2028,Z5704,Z2028,Z2028⟩,⟨(R u57 Z2950 57),(R (R Z7000 u34 34) u98 98),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z565,Z4100,Z565,Z565⟩,⟨Z1394,(R (R (R Z4876 u8 8) u72 72) u112 112),Z1394,Z1394⟩,⟨(R u101 Z2310 101),(R (R Z6062 u34 34) u98 98),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3201,(R (R Z7256 u34 34) u98 98),Z3201,Z3201⟩⟩,⟨⟨Z714,(R Z4342 u112 112),Z714,Z714⟩,⟨Z1540,(R Z5175 u112 112),Z1540,Z1540⟩,⟨(R (R Z2589 u82 82) u116 116),(R (R (R Z6562 u34 34) u98 98) u119 119),(R (R Z2589 u82 82) u116 116),(R (R Z2589 u82 82) u116 116)⟩,⟨Z3331,(R (R Z7735 u34 34) u98 98),Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z35,Z3666,Z35,Z35⟩,⟨(R u21 (R u18 Z1096 18) 21),Z4620,(R u21 (R u18 Z1096 18) 21),(R u21 (R u18 Z1096 18) 21)⟩,⟨(R (R Z1867 u98 98) u116 116),Z5433,(R (R Z1867 u98 98) u116 116),(R (R Z1867 u98 98) u116 116)⟩,⟨Z2862,Z6858,Z2862,Z2862⟩⟩,⟨⟨(R Z326 u5 5),(R (R Z3978 u8 8) u72 72),(R Z326 u5 5),(R Z326 u5 5)⟩,⟨Z1234,(R (R Z4783 u8 8) u72 72),Z1234,Z1234⟩,⟨Z2086,Z5778,Z2086,Z2086⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7058 u34 34) u98 98),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u80 Z608 80),(R Z4163 u112 112),(R u80 Z608 80),(R u80 Z608 80)⟩,⟨(R u91 Z1428 91),(R (R Z4901 u8 8) u72 72),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R Z2353 u38 38),(R (R Z6130 u34 34) u98 98),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3247,Z7347,Z3247,Z3247⟩⟩,⟨⟨(R u80 Z755 80),(R Z4394 u112 112),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u27 Z1560 27),Z5324,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u52 Z2651 52),(R Z6621 u119 119),(R u52 Z2651 52),(R u52 Z2651 52)⟩,⟨Z3384,(R (R Z7762 u34 34) u98 98),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3749,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u18 Z1112 18),(R Z4662 u112 112),(R u18 Z1112 18),(R u18 Z1112 18)⟩,⟨(R u101 Z1898 101),Z5479,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u52 Z2878 52),Z6906,(R u52 Z2878 52),(R u52 Z2878 52)⟩⟩,⟨⟨Z459,(R (R Z4010 u8 8) u72 72),Z459,Z459⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z4802 u8 8) u72 72),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2170,(R Z5852 u112 112),Z2170,Z2170⟩,⟨(R u57 Z3118 57),(R (R Z7134 u34 34) u98 98),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z665,Z4254,Z665,Z665⟩,⟨(R Z1499 u85 85),(R Z5081 u112 112),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2392,(R (R Z6255 u34 34) u98 98),Z2392,Z2392⟩,⟨Z3274,(R Z7390 u119 119),Z3274,Z3274⟩⟩,⟨⟨(R (R u80 Z826 80) u112 112),Z4460,(R (R u80 Z826 80) u112 112),(R (R u80 Z826 80) u112 112)⟩,⟨Z1606,Z5341,Z1606,Z1606⟩,⟨(R u52 Z2667 52),Z6715,(R u52 Z2667 52),(R u52 Z2667 52)⟩,⟨Z3445,Z7805,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3814,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u21 Z1151 21),Z4696,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u37 Z1961 37),Z5546,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u121 Z2932 121),Z6974,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z506,(R (R Z4044 u8 8) u72 72),Z506,Z506⟩,⟨(R u27 Z1377 27),(R (R Z4828 u8 8) u72 72),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2264 108),Z5963,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨Z3174,Z7179,Z3174,Z3174⟩⟩,⟨⟨(R u80 Z698 80),Z4298,(R u80 Z698 80),(R u80 Z698 80)⟩,⟨Z1515,Z5115,Z1515,Z1515⟩,⟨Z2443,Z6498,Z2443,Z2443⟩,⟨Z3299,Z7664,Z3299,Z3299⟩⟩,⟨⟨(R u27 Z954 27),Z4522,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u80 Z1649 80),Z5379,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2766,Z6759,Z2766,Z2766⟩,Z3539⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3616,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1038 u82 82) u116 116),Z4576,(R (R Z1038 u82 82) u116 116),(R (R Z1038 u82 82) u116 116)⟩,⟨Z1814,Z5414,Z1814,Z1814⟩,⟨Z2805,(R (R Z6839 u34 34) u98 98),Z2805,Z2805⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3868,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨Z1208,(R (R Z4753 u8 8) u72 72),Z1208,Z1208⟩,⟨(R (R Z2035 u8 8) u38 38),(R Z5736 u112 112),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨(R u57 Z2955 57),(R Z7007 u119 119),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4108,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u27 Z1398 27),(R (R (R Z4885 u8 8) u72 72) u112 112),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u101 Z2317 101),Z6068,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3205,Z7266,Z3205,Z3205⟩⟩,⟨⟨Z722,Z4348,Z722,Z722⟩,⟨Z1544,Z5189,Z1544,Z1544⟩,⟨(R (R (R Z2593 u82 82) u98 98) u116 116),(R (R Z6568 u34 34) u98 98),(R (R (R Z2593 u82 82) u98 98) u116 116),(R (R (R Z2593 u82 82) u98 98) u116 116)⟩,⟨Z3351,(R (R Z7740 u34 34) u98 98),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3690,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u21 (R u18 Z1100 18) 21),Z4630,(R u21 (R u18 Z1100 18) 21),(R u21 (R u18 Z1100 18) 21)⟩,⟨(R u37 Z1883 37),Z5439,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u52 Z2866 52),Z6871,(R u52 Z2866 52),(R u52 Z2866 52)⟩⟩,⟨⟨(R Z350 u72 72),(R (R Z3986 u8 8) u72 72),(R Z350 u72 72),(R Z350 u72 72)⟩,⟨Z1242,(R (R Z4789 u8 8) u72 72),Z1242,Z1242⟩,⟨(R u121 Z2106 121),Z5784,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7108 u34 34) u98 98),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z618,Z4183,Z618,Z618⟩,⟨Z1447,Z4938,Z1447,Z1447⟩,⟨Z2374,Z6158,Z2374,Z2374⟩,⟨(R Z3262 u119 119),(R (R Z7357 u34 34) u98 98),(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨(R u80 Z760 80),Z4414,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u27 Z1571 27),Z5328,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u52 Z2655 52),Z6626,(R u52 Z2655 52),(R u52 Z2655 52)⟩,⟨Z3390,Z7770,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3756,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1135,(R Z4668 u112 112),Z1135,Z1135⟩,⟨(R u101 Z1903 101),(R Z5493 u112 112),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2901,Z6911,Z2901,Z2901⟩⟩,⟨⟨Z475,(R (R (R Z4022 u8 8) u72 72) u112 112),Z475,Z475⟩,⟨(R u18 Z1324 18),(R (R Z4809 u8 8) u72 72),(R u18 Z1324 18),(R u18 Z1324 18)⟩,⟨(R u108 Z2198 108),Z5859,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u121 Z3137 121),Z7140,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z670,Z4266,Z670,Z670⟩,⟨Z1503,Z5089,Z1503,Z1503⟩,⟨Z2406,Z6270,Z2406,Z2406⟩,⟨Z3279,(R (R Z7643 u34 34) u98 98),Z3279,Z3279⟩⟩,⟨⟨(R (R Z878 u82 82) u85 85),Z4468,(R (R Z878 u82 82) u85 85),(R (R Z878 u82 82) u85 85)⟩,⟨(R Z1629 u16 16),Z5352,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨Z2700,Z6722,Z2700,Z2700⟩,⟨Z3460,(R Z7810 u119 119),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3820,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u21 Z1161 21),Z4706,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u37 Z1971 37),(R Z5571 u112 112),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u121 Z2936 121),(R Z6980 u119 119),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z510,Z4060,Z510,Z510⟩,⟨(R u91 Z1381 91),(R (R Z4838 u8 8) u72 72),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R (R u108 Z2271 108) u112 112),(R (R Z5992 u34 34) u98 98),(R (R u108 Z2271 108) u112 112),(R (R u108 Z2271 108) u112 112)⟩,⟨Z3186,(R (R Z7228 u34 34) u98 98),Z3186,Z3186⟩⟩,⟨⟨Z702,Z4308,Z702,Z702⟩,⟨Z1519,Z5127,Z1519,Z1519⟩,⟨(R (R Z2460 u16 16) u44 44),(R (R Z6538 u34 34) u98 98),(R (R Z2460 u16 16) u44 44),(R (R Z2460 u16 16) u44 44)⟩,⟨Z3308,(R Z7676 u119 119),Z3308,Z3308⟩⟩,⟨⟨(R u91 Z971 91),Z4532,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1654,(R Z5398 u112 112),Z1654,Z1654⟩,⟨(R Z2778 u38 38),Z6767,(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3644,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u21 Z1044 21),Z4586,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u52 Z1824 52),Z5419,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨Z2824,(R (R Z6845 u34 34) u98 98),Z2824,Z2824⟩⟩,⟨⟨(R Z296 u72 72),Z3876,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R Z1222 u8 8),(R (R Z4758 u8 8) u72 72),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R Z2058 u112 112),Z5748,(R Z2058 u112 112),(R Z2058 u112 112)⟩,⟨(R u121 Z2975 121),Z7013,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u80 Z592 80),Z4118,(R u80 Z592 80),(R u80 Z592 80)⟩,⟨(R u27 Z1402 27),(R (R Z4889 u8 8) u72 72),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2332,Z6082,Z2332,Z2332⟩,⟨Z3209,Z7271,Z3209,Z3209⟩⟩,⟨⟨Z738,Z4356,Z738,Z738⟩,⟨Z1548,Z5207,Z1548,Z1548⟩,⟨(R (R Z2641 u116 116) u119 119),Z6582,(R (R Z2641 u116 116) u119 119),(R (R Z2641 u116 116) u119 119)⟩,⟨Z3359,(R (R (R Z7746 u34 34) u98 98) u119 119),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3696,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u21 Z1104 21),Z4646,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u101 Z1890 101),Z5452,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u52 Z2870 52),(R Z6881 u119 119),(R u52 Z2870 52),(R u52 Z2870 52)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z3992 u8 8) u72 72),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1250 u72 72),(R (R Z4794 u8 8) u72 72),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨Z2136,(R Z5841 u112 112),Z2136,Z2136⟩,⟨(R Z3075 u44 44),(R Z7116 u119 119),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨Z637,Z4190,Z637,Z637⟩,⟨(R u21 Z1467 21),Z4975,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨(R Z2379 u112 112),(R (R Z6194 u34 34) u98 98),(R Z2379 u112 112),(R Z2379 u112 112)⟩,⟨Z3266,Z7362,Z3266,Z3266⟩⟩,⟨⟨Z768,Z4430,Z768,Z768⟩,⟨(R u91 Z1585 91),(R Z5333 u112 112),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u52 Z2659 52),Z6680,(R u52 Z2659 52),(R u52 Z2659 52)⟩,⟨Z3418,Z7775,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3762,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1142 u82 82) u85 85),Z4676,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨(R u101 Z1935 101),Z5504,(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨(R (R Z2908 u116 116) u119 119),(R (R Z6922 u34 34) u98 98),(R (R Z2908 u116 116) u119 119),(R (R Z2908 u116 116) u119 119)⟩⟩,⟨⟨Z482,(R (R Z4028 u8 8) u72 72),Z482,Z482⟩,⟨(R Z1354 u82 82),(R (R Z4813 u8 8) u72 72),(R Z1354 u82 82),(R Z1354 u82 82)⟩,⟨Z2222,Z5863,Z2222,Z2222⟩,⟨(R u121 Z3144 121),Z7147,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z678,Z4278,Z678,Z678⟩,⟨Z1507,Z5094,Z1507,Z1507⟩,⟨(R Z2429 u112 112),Z6450,(R Z2429 u112 112),(R Z2429 u112 112)⟩,⟨Z3283,(R (R Z7649 u34 34) u98 98),Z3283,Z3283⟩⟩,⟨⟨(R u18 Z901 18),Z4482,(R u18 Z901 18),(R u18 Z901 18)⟩,⟨(R u80 Z1635 80),Z5369,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R u37 Z2714 37),(R (R Z6738 u34 34) u98 98),(R u37 Z2714 37),(R u37 Z2714 37)⟩,⟨Z3495,(R Z7817 u119 119),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3825,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1180,Z4714,Z1180,Z1180⟩,⟨(R u101 Z1985 101),Z5578,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨(R u121 Z2941 121),Z6989,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u27 Z531 27),Z4070,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1385 91),(R (R Z4855 u8 8) u72 72),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2276,Z6018,Z2276,Z2276⟩,⟨Z3193,(R (R Z7238 u34 34) u98 98),Z3193,Z3193⟩⟩,⟨⟨Z706,Z4320,Z706,Z706⟩,⟨Z1527,Z5145,Z1527,Z1527⟩,⟨(R u121 Z2529 121),(R (R Z6548 u34 34) u98 98),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨(R Z3315 u112 112),(R (R Z7691 u34 34) u98 98),(R Z3315 u112 112),(R Z3315 u112 112)⟩⟩,⟨⟨Z989,Z4540,Z989,Z989⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5402 u112 112),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2783,Z6773,Z2783,Z2783⟩,Z3569⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33050 ok33050)
