import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s32305 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522871) (lf 57349) (lf 57349)) (node (lf 101716705222821) (lf 9297996768450533867548) (lf 101716705222821) (lf 101716705222821)) (node (lf 5436465223) (lf 990900781685899334) (lf 5436465223) (lf 5436465223)) (node (lf 62129856929895) (lf 8781587005880947834894) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1206988891270258698) (lf 3359091) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 106114751766697) (lf 9297996781644673400884) (lf 106114751766697) (lf 106114751766697)) (node (lf 6510272537) (lf 936833394015862810) (lf 6510272537) (lf 6510272537)) (node (lf 2007251) (lf 108862389141536) (lf 2007251) (lf 2007251))) (node (node (lf 1286173) (lf 94568200896536) (lf 1286173) (lf 1286173)) (node (lf 138001528627387) (lf 135801498304560) (lf 138001528627387) (lf 138001528627387)) (node (lf 9371954918371161194654) (lf 1153051256106778732) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 114852565098911132447113276) (lf 8781713118765142343716) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 18144022470681) (lf 131954281152576) (lf 18144022470681) (lf 18144022470681)) (node (lf 35738221944865) (lf 1112518859862933518) (lf 35738221944865) (lf 35738221944865)) (node (lf 1892455) (lf 9445669791436188024844) (lf 1892455) (lf 1892455)) (node (lf 141303956250849) (lf 8191345269503022563398) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 1335429) (lf 3293511) (lf 1335429) (lf 1335429)) (node (lf 59926672416781) (lf 9150666010240467468316) (lf 59926672416781) (lf 59926672416781)) (node (lf 13893165199) (lf 1062963868517138483) (lf 13893165199) (lf 13893165199)) (node (lf 140203773485287) (lf 8117306067439661121562) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 927837191354310794) (lf 3383707) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 3825639461) (lf 9298122889031309770816) (lf 3825639461) (lf 3825639461)) (node (lf 14832853203) (lf 11006967844) (lf 14832853203) (lf 14832853203)) (node (lf 16712114405) (lf 8707755003485306273824) (lf 16712114405) (lf 16712114405))) (node (node (lf 51131384602653) (lf 105563585773596) (lf 51131384602653) (lf 51131384602653)) (node (lf 68723839311917) (lf 129754385678444) (lf 68723839311917) (lf 68723839311917)) (node (lf 8657838173) (lf 7674539165976971395084) (lf 8657838173) (lf 8657838173)) (node (lf 9335178535360133824700) (lf 140750105870396) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 123705863954589) (lf 138554572243056) (lf 123705863954589) (lf 123705863954589)) (node (lf 141300197695649) (lf 1071955127940530202) (lf 141300197695649) (lf 141300197695649)) (node (lf 16175128777) (lf 8707556835206096961550) (lf 16175128777) (lf 16175128777)) (node (lf 3244301) (lf 9445732879214366670928) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1351813) (lf 3359067) (lf 1351813) (lf 1351813)) (node (lf 1062952877965025444) (lf 7084360466799689891884) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 131955422773448) (lf 1153057310131617900) (lf 131955422773448) (lf 131955422773448)) (node (lf 70926084202545) (lf 8117360110635189665818) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 10182981059645553180676) (lf 14228217940) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 1564851) (lf 1135030264822464608) (lf 1564851) (lf 1564851)) (node (lf 123709890978005) (lf 15838806124) (lf 123709890978005) (lf 123709890978005)) (node (lf 2023639) (lf 108862657576996) (lf 2023639) (lf 2023639))) (node (node (lf 990879889489084556) (lf 105564659515436) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 106115557073053) (lf 16577036300) (lf 106115557073053) (lf 106115557073053)) (node (lf 123709890896033) (lf 8781388846397831544844) (lf 123709890896033) (lf 123709890896033)) (node (lf 9445881521099733975230) (lf 129757271130206) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 55528894308389) (lf 7084324427007554584600) (lf 55528894308389) (lf 55528894308389)) (node (lf 12027736550504854511682) (lf 1112511164757819428) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7449976939) (lf 7305649321597894688782) (lf 7449976939) (lf 7449976939)) (lf 3162395))) (node (node (node (lf 92919001325701) (lf 3391845) (lf 92919001325701) (lf 92919001325701)) (node (lf 131404458745999) (lf 8855401020266358947884) (lf 131404458745999) (lf 131404458745999)) (node (lf 1761367) (lf 720654014831919118) (lf 1761367) (lf 1761367)) (node (lf 16175177937) (lf 8781641055673546145818) (lf 16175177937) (lf 16175177937))) (node (node (lf 87971199107208) (lf 1144001176099864606) (lf 87971199107208) (lf 87971199107208)) (node (lf 8120705081) (lf 98415687041036) (lf 8120705081) (lf 8120705081)) (node (lf 53332690001951) (lf 1062958372838277190) (lf 53332690001951) (lf 53332690001951)) (node (lf 17114816731) (lf 7674737337554715590692) (lf 17114816731) (lf 17114816731))) (node (node (lf 88521357582479) (lf 138550143057966) (lf 88521357582479) (lf 88521357582479)) (node (lf 4228341807) (lf 806229005224329230) (lf 4228341807) (lf 4228341807)) (node (lf 59930162520101) (lf 8707655913298387664908) (lf 59930162520101) (lf 59930162520101)) (node (lf 70926621089857) (lf 8707854091473201627184) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 6912598055) (lf 6346391615862070296604) (lf 6912598055) (lf 6912598055)) (node (lf 14027399305) (lf 15973376110) (lf 14027399305) (lf 14027399305)) (node (lf 13429788191944845590572) (lf 7674638246268285353998) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3457321)))) (node (node (node (node (lf 548869) (lf 3195197) (lf 548869) (lf 548869)) (node (lf 11342749833) (lf 8265006121918684200988) (lf 11342749833) (lf 11342749833)) (node (lf 6375989319) (lf 1062958375723958342) (lf 6375989319) (lf 6375989319)) (node (lf 69826438324327) (lf 9445723835731228196878) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 94567463469188) (lf 3375481) (lf 94567463469188) (lf 94567463469188)) (node (lf 1080961229026328744) (lf 1080973873812209716) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 1549291054145634328) (lf 1071941382837223450) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 2023635) (lf 129753110380576) (lf 2023635) (lf 2023635))) (node (node (lf 51129505521691) (lf 105563317338136) (lf 51129505521691) (lf 51129505521691)) (node (lf 1126003273486450842) (lf 108860778930246) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1843297) (lf 6493893502061884063756) (lf 1843297) (lf 1843297)) (node (lf 141304224719085) (lf 114361021104176) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 53328528793625) (lf 14362935382) (lf 53328528793625) (lf 53328528793625)) (node (lf 96718788228421268288241712) (lf 12013748250) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 13208400238163494748198) (lf 8781650055176219508748) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 9482770506747171700928) (lf 8707863110767084290118) (lf 9482770506747171700928) (lf 9482770506747171700928)))) (node (node (node (lf 1335435) (lf 3260747) (lf 1335435) (lf 1335435)) (node (lf 59927477723149) (lf 8264916051025648255006) (lf 59927477723149) (lf 59927477723149)) (node (lf 8781650092566125265038) (lf 1112519963803762768) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 140203773255855) (lf 96767358402586) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 221203) (lf 3211649) (lf 221203) (lf 221203)) (node (lf 1098981675520925874) (lf 9298167925027583557696) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 16846151899) (lf 936838891574001700) (lf 16846151899) (lf 16846151899)) (node (lf 16980549845) (lf 8191291205416773091360) (lf 16980549845) (lf 16980549845))) (node (node (lf 51131384569869) (lf 123155772080156) (lf 51131384569869) (lf 51131384569869)) (node (lf 68723570745373) (lf 130851011485806) (lf 68723570745373) (lf 68723570745373)) (node (lf 70925010313249) (lf 87970325725196) (lf 70925010313249) (lf 70925010313249)) (node (lf 115457138711704186634747966) (lf 129755660517446) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 123708011454621) (lf 6346382606463792283672) (lf 123708011454621) (lf 123708011454621)) (node (lf 9445602264933327044768) (lf 12013797408) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 16175112393) (lf 87970459942926) (lf 16175112393) (lf 16175112393)) (node (lf 3162383) (lf 8707863122861712195676) (lf 3162383) (lf 3162383)))) (node (node (node (lf 4764852231) (lf 3244381) (lf 4764852231) (lf 4764852231)) (node (lf 8707709976289488437388) (lf 9297969755648862617644) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6107586579) (lf 693631317556019212) (lf 6107586579) (lf 6107586579)) (node (lf 62129722499121) (lf 7305757414586021543962) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 14429659287) (lf 16644137080) (lf 14429659287) (lf 14429659287)) (node (lf 1564823) (lf 9298167937122211463254) (lf 1564823) (lf 1564823)) (node (lf 139103053766813) (lf 936845488643768368) (lf 139103053766813) (lf 139103053766813)) (node (lf 1153058410315284664) (lf 129753378816036) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1302559) (lf 131952938975276) (lf 1302559) (lf 1302559)) (node (lf 139100905906333) (lf 1112497969007476748) (lf 139100905906333) (lf 139100905906333)) (node (lf 1013431976714698912) (lf 108861046964236) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 70927023841401) (lf 140753327095916) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 88255274414894044026257412) (lf 9150359763266782461976) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1035945575865450695) (lf 12617932860) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 15906726115) (lf 8707601871202370748430) (lf 15906726115) (lf 15906726115)) (lf 3326235))) (node (node (node (lf 7379454317793297612932) (lf 3457383) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1071961176731410574) (lf 9372062976718496792620) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 103367511432038389123694614) (lf 846754804398522382) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 17248952529) (lf 9445732849527552720922) (lf 17248952529) (lf 17248952529))) (node (node (lf 1269787) (lf 1008911878976176192) (lf 1269787) (lf 1269787)) (node (lf 12416622745) (lf 135800021909530) (lf 12416622745) (lf 12416622745)) (node (lf 69825364418591) (lf 999913475613114448) (lf 69825364418591) (lf 69825364418591)) (node (lf 9372081034554964132026) (lf 8781541981979301953572) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 122608365609119) (lf 13423247412) (lf 122608365609119) (lf 122608365609119)) (node (lf 12953575611) (lf 1112479277443743758) (lf 12953575611) (lf 12953575611)) (node (lf 1603345246266892324) (lf 8707709956493916209164) (lf 1603345246266892324) (lf 1603345246266892324)) (node (lf 116061638510497148122693696) (lf 8781713125362212110384) (lf 116061638510497148122693696) (lf 116061638510497148122693696))) (node (node (lf 15503515811) (lf 7084324429206577840156) (lf 15503515811) (lf 15503515811)) (node (lf 876623) (lf 1112503468981616688) (lf 876623) (lf 876623)) (node (lf 139104127639781) (lf 8781442890692871716878) (lf 139104127639781) (lf 139104127639781)) (lf 3244337)))) (node (node (node (node (lf 548871) (lf 3375425) (lf 548871) (lf 548871)) (node (lf 12416524425) (lf 963880281889751068) (lf 12416524425) (lf 12416524425)) (node (lf 6375989263) (lf 1153030368271532102) (lf 6375989263) (lf 6375989263)) (node (lf 110621361578709332567638062) (lf 8781713106670514438158) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 9961448981879698046982) (lf 3187075) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 483379) (lf 9298239976024551850036) (lf 483379) (lf 483379)) (node (lf 1794139) (lf 792721504474628128) (lf 1794139) (lf 1794139)) (node (lf 1859763) (lf 8117360113933724549152) (lf 1859763) (lf 1859763))) (node (node (lf 33537051025421) (lf 131951596797976) (lf 33537051025421) (lf 33537051025421)) (node (lf 68723839311931) (lf 120955406614579) (lf 68723839311931) (lf 68723839311931)) (node (lf 53332690051105) (lf 8190993956846249820172) (lf 53332690051105) (lf 53332690051105)) (node (lf 141304224522429) (lf 130853695766576) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 10625612834976808796184) (lf 16644636792) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 106115691323553) (lf 891811142845382682) (lf 106115691323553) (lf 106115691323553)) (node (lf 16040911015) (lf 9445804899425009385484) (lf 16040911015) (lf 16040911015)) (node (lf 9482761497348356702400) (lf 9445795924111591833670) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 106501) (lf 3211601) (lf 106501) (lf 106501)) (node (lf 103915728511117) (lf 8265105202209998159902) (lf 103915728511117) (lf 103915728511117)) (node (lf 184725470322766) (lf 999920075568562268) (lf 184725470322766) (lf 184725470322766)) (node (lf 9372026984762365821102) (lf 120956614574106) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 14161240211) (lf 10470121500) (lf 14161240211) (lf 14161240211)) (node (lf 466983) (lf 9298239982621621616704) (lf 466983) (lf 466983)) (node (lf 9224371956933029675162) (lf 1071946880395362340) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16443416757) (lf 8707854082677108604960) (lf 16443416757) (lf 16443416757))) (node (node (lf 103914386186381) (lf 98966650126366) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115557187765) (lf 806222408020246540) (lf 106115557187765) (lf 106115557187765)) (node (lf 70925010214945) (lf 90169349013516) (lf 70925010214945) (lf 70925010214945)) (node (lf 141304358985951) (lf 122059750096976) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 1008911880453079192) (lf 8264843990133075312664) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 15369674953) (lf 12013830180) (lf 15369674953) (lf 15369674953)) (node (lf 16174882985) (lf 7674566188674247294990) (lf 16174882985) (lf 16174882985)) (node (lf 3293455) (lf 9445795936206219739228) (lf 3293455) (lf 3293455)))) (node (node (node (lf 13355786375) (lf 3162463) (lf 13355786375) (lf 13355786375)) (node (lf 61026184060943) (lf 9150449846254446313516) (lf 61026184060943) (lf 61026184060943)) (node (lf 14295916691) (lf 846753704886894604) (lf 14295916691) (lf 14295916691)) (node (lf 132507192107185) (lf 8707755000186771390490) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 14429708439) (lf 1134990678310223896) (lf 14429708439) (lf 14429708439)) (node (lf 2023575) (lf 9298240000213807661152) (lf 2023575) (lf 2023575)) (node (lf 139103053717661) (lf 1071953477465129008) (lf 139103053717661) (lf 139103053717661)) (node (lf 8389615675) (lf 7674638258362913259556) (lf 8389615675) (lf 8389615675))) (node (node (lf 34636831121423) (lf 98967723868206) (lf 34636831121423) (lf 34636831121423)) (node (lf 9298023808194401632412) (lf 999897532962947084) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 6913040483) (lf 129751768203276) (lf 6913040483) (lf 6913040483)) (node (lf 70927023808625) (lf 8191246178216592326704) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 6641602578041397330052) (lf 8264952076524132401176) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1035945575865442438) (lf 16577593424) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1126030764565946594) (lf 108861181181966) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 3244321))) (node (node (node (lf 122891) (lf 3260781) (lf 122891) (lf 122891)) (node (lf 35737416622125) (lf 1008916279371497518) (lf 35737416622125) (lf 35737416622125)) (node (lf 1108007568553951382) (lf 1062927586512699406) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9445818464107209818288) (lf 90170691190816) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 85232590957989897477251082) (lf 131954818244720) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 16711688377) (lf 98417297653796) (lf 16711688377) (lf 16711688377)) (node (lf 105785658228184424664121374) (lf 999920072682881116) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 70926889492573) (lf 8707800041680603316260) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 122608365592719) (lf 138550545711156) (lf 122608365592719) (lf 122608365592719)) (node (lf 12819325103) (lf 936826793187762190) (lf 12819325103) (lf 12819325103)) (node (lf 15369789605) (lf 8191246158425383026700) (lf 15369789605) (lf 15369789605)) (node (lf 141304359002305) (lf 8707755018878469062716) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 10920724719606218145828) (lf 9297933718055750565916) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1794255) (lf 1112519961656279088) (lf 1794255) (lf 1794255)) (node (lf 139104396091565) (lf 8117459183229922230286) (lf 139104396091565) (lf 139104396091565)) (lf 3391797)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162439) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26941055082509) (lf 9298122869240100470812) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040730831) (lf 990906275217506384) (lf 16040730831) (lf 16040730831)) (node (lf 140203907735787) (lf 7674566195271317061658) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 81605370723245044522893318) (lf 3416479) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 1532083) (lf 1008916280579457088) (lf 1532083) (lf 1532083)) (node (lf 6376087579) (lf 999887087334047776) (lf 6376087579) (lf 6376087579)) (node (lf 8121131061) (lf 8781496943784004911136) (lf 8121131061) (lf 8121131061))) (node (node (lf 4093911069) (lf 92369446043676) (lf 4093911069) (lf 4093911069)) (node (lf 33539064438813) (lf 122054918258739) (lf 33539064438813) (lf 33539064438813)) (node (lf 70925010329681) (lf 6051225687487578062860) (lf 70925010329681) (lf 70925010329681)) (node (lf 9445872513900345131228) (lf 120958896275516) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10625756967207516225560) (lf 131956428636256) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 141300197728433) (lf 990890334647713818) (lf 141300197728433) (lf 141300197728433)) (node (lf 16175128805) (lf 6936669404126758780942) (lf 16175128805) (lf 16175128805)) (node (lf 3547567) (lf 8781641085360360095824) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11074084997) (lf 3342673) (lf 11074084997) (lf 11074084997)) (node (lf 130304812884133) (lf 8265006128515753967656) (lf 130304812884133) (lf 130304812884133)) (node (lf 132506252353743) (lf 1112518865231642718) (lf 132506252353743) (lf 132506252353743)) (node (lf 70926084202605) (lf 140747824168986) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 10182981046451145162756) (lf 12080734260) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 1564857) (lf 1008923977697722454) (lf 1564857) (lf 1564857)) (node (lf 12839366271999406669852) (lf 13288669254) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 974935) (lf 9445795903220870905888) (lf 974935) (lf 974935))) (node (node (lf 121506840682637) (lf 138549069316126) (lf 121506840682637) (lf 121506840682637)) (node (lf 103916399599773) (lf 806232303625043980) (lf 103916399599773) (lf 103916399599773)) (node (lf 141302345490641) (lf 7674584201973245181964) (lf 141302345490641) (lf 141302345490641)) (node (lf 140204578824415) (lf 122060555403356) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 15235063971) (lf 6641539518842936737816) (lf 15235063971) (lf 15235063971)) (node (lf 125358554284164) (lf 891811143516471332) (lf 125358554284164) (lf 125358554284164)) (node (lf 1117019166727536808) (lf 9445453619753585475598) (lf 1117019166727536808) (lf 1117019166727536808)) (node (lf 3227925) (lf 9445804944504986124382) (lf 3227925) (lf 3227925)))) (node (node (node (lf 13355901063) (lf 3293535) (lf 13355901063) (lf 13355901063)) (node (lf 105015240155279) (lf 1008916279237279788) (lf 105015240155279) (lf 105015240155279)) (node (lf 761941) (lf 1062926487001071628) (lf 761941) (lf 761941)) (node (lf 141303419363537) (lf 8191291202118238208026) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 3825475609) (lf 864777999202385950) (lf 3825475609) (lf 3825475609)) (node (lf 3825639449) (lf 9298276037806919712880) (lf 3825639449) (lf 3825639449)) (node (lf 1135028616763703452) (lf 1071960074534895676) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 16980599019) (lf 8781442902787499622436) (lf 16980599019) (lf 16980599019))) (node (node (lf 86441664369572064459407374) (lf 123156980039726) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4362592315) (lf 1071955127001006092) (lf 4362592315) (lf 4362592315)) (node (lf 15369789603) (lf 7305703363693911605260) (lf 15369789603) (lf 15369789603)) (node (lf 70927023611969) (lf 8191291214212866113584) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 8412526040113556504708) (lf 1008916277895102488) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14027399367) (lf 14899634270) (lf 14027399367) (lf 14027399367)) (node (lf 68727060930605) (lf 129751902421006) (lf 68727060930605) (lf 68727060930605)) (lf 3227941))) (node (node (node (lf 1269899) (lf 3211631) (lf 1269899) (lf 1269899)) (node (lf 11216124835161333661736) (lf 9150593962542034059310) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 6510272597) (lf 10335879194) (lf 6510272597) (lf 6510272597)) (node (lf 111830139851395718072385586) (lf 8781388857392947822624) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 8043492070650799079562) (lf 1135039056821846128) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 11585104751533025091634) (lf 2023560) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 140202833862815) (lf 1062971566977810526) (lf 140202833862815) (lf 140202833862815)) (node (lf 68727329366077) (lf 8707854084876131860516) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 8191210140627843104910) (lf 138550948364346) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 17114325167) (lf 990890333842407438) (lf 17114325167) (lf 17114325167)) (node (lf 2007269) (lf 8117504218126684389388) (lf 2007269) (lf 2007269)) (node (lf 141304224751841) (lf 8191291226307494019142) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 97318121824421) (lf 7084360458003596869660) (lf 97318121824421) (lf 97318121824421)) (node (lf 1794187) (lf 936857579513495603) (lf 1794187) (lf 1794187)) (node (lf 1135039063399415980) (lf 9445624756539425865742) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3359031))))) (node (node (node (node (node (lf 90117) (lf 3359035) (lf 90117) (lf 90117)) (node (lf 97318121808009) (lf 900825489059872796) (lf 97318121808009) (lf 97318121808009)) (node (lf 6376005711) (lf 990900777659367494) (lf 6376005711) (lf 6376005711)) (node (lf 69826572574827) (lf 9445669792535699652622) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 9887652997285959254020) (lf 3424627) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 132503030833321) (lf 8265006135112823734324) (lf 132503030833321) (lf 132503030833321)) (node (lf 8120885273) (lf 990876589544407066) (lf 8120885273) (lf 8120885273)) (node (lf 2007219) (lf 114359947362336) (lf 2007219) (lf 2007219))) (node (node (lf 2214830107) (lf 95667712540696) (lf 2214830107) (lf 2214830107)) (node (lf 138001394393243) (lf 135802303610940) (lf 138001394393243) (lf 138001394393243)) (node (lf 9371954918371161129118) (lf 1153052355618406510) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 141304224768221) (lf 9445804912619148918820) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 35736342749213) (lf 136352327729216) (lf 35736342749213) (lf 35736342749213)) (node (lf 70922862567473) (lf 1112519959374577678) (lf 70922862567473) (lf 70922862567473)) (node (lf 61029808365639) (lf 8707854071681992327180) (lf 61029808365639) (lf 61029808365639)) (node (lf 141303956119745) (lf 8707854103567829532742) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 1138823) (lf 3342663) (lf 1138823) (lf 1138823)) (node (lf 33538124849165) (lf 9298239962830412316700) (lf 33538124849165) (lf 33538124849165)) (node (lf 16040845519) (lf 1062963869255565392) (lf 16040845519) (lf 16040845519)) (node (lf 131407411994799) (lf 8191093043734633545754) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 7600842271574514024582) (lf 3408255) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 4094074917) (lf 8412724209487914467392) (lf 4094074917) (lf 4094074917)) (node (lf 16846135515) (lf 792723703497883684) (lf 16846135515) (lf 16846135515)) (node (lf 16712114389) (lf 8781541979780278698016) (lf 16712114389) (lf 16712114389))) (node (node (lf 4093878285) (lf 13423050780) (lf 4093878285) (lf 4093878285)) (node (lf 68723839311901) (lf 135805524836460) (lf 68723839311901) (lf 68723839311901)) (node (lf 6510321697) (lf 8191048000041778364428) (lf 6510321697) (lf 6510321697)) (node (lf 9445872510601273245884) (lf 114362497499206) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 123705863954585) (lf 138555109113976) (lf 123705863954585) (lf 123705863954585)) (node (lf 141300197630113) (lf 1112519960179884058) (lf 141300197630113) (lf 141300197630113)) (node (lf 16175128745) (lf 8781343811501069385742) (lf 16175128745) (lf 16175128745)) (node (lf 3260685) (lf 8781713142954398154832) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1105927) (lf 3490139) (lf 1105927) (lf 1105927)) (node (lf 1062946280693858444) (lf 900818893063749676) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 131956429430990) (lf 1153052358504087662) (lf 131956429430990) (lf 131956429430990)) (node (lf 62129856716849) (lf 8191147086930162090010) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10268893331) (lf 14362435670) (lf 10268893331) (lf 10268893331)) (node (lf 1466535) (lf 1144037464077221984) (lf 1466535) (lf 1466535)) (node (lf 123709890977949) (lf 15973023854) (lf 123709890977949) (lf 123709890977949)) (node (lf 2039929) (lf 114360215797796) (lf 2039929) (lf 2039929))) (node (node (lf 990895282853224602) (lf 13423181868) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 139101174472877) (lf 1112485874379390988) (lf 139101174472877) (lf 139101174472877)) (node (lf 141302345474209) (lf 9445471633052583362572) (lf 141302345474209) (lf 141302345474209)) (node (lf 9445881518900173848766) (lf 130856782774366) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 55528894341157) (lf 900814493674995736) (lf 55528894341157) (lf 55528894341157)) (node (lf 12027664488512300269574) (lf 1112518861339328548) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7315742819) (lf 7674584203072756809742) (lf 7315742819) (lf 7315742819)) (lf 3195163))) (node (node (node (lf 756688309476966532) (lf 3424613) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 855780697969049742) (lf 9371909854331165917228) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 5839151175) (lf 738668413341433870) (lf 5839151175) (lf 5839151175)) (node (lf 16175177905) (lf 9445723842328297963546) (lf 16175177905) (lf 16175177905))) (node (node (lf 101165808427158) (lf 109962706640940) (lf 101165808427158) (lf 101165808427158)) (node (lf 3825541145) (lf 135799216603150) (lf 3825541145) (lf 3825541145)) (node (lf 69825498701855) (lf 1071965572093034566) (lf 69825498701855) (lf 69825498701855)) (node (lf 17114816699) (lf 8117459195324550135844) (lf 17114816699) (lf 17114816699))) (node (node (lf 122606352326807) (lf 139649654702126) (lf 122606352326807) (lf 122606352326807)) (node (lf 4228341791) (lf 1112473779885522958) (lf 4228341791) (lf 4228341791)) (node (lf 1603345246266892386) (lf 8781442889593360089100) (lf 1603345246266892386) (lf 1603345246266892386)) (node (lf 70926620958785) (lf 8781641067768174051376) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 11745435815) (lf 8855193845887406506012) (lf 11745435815) (lf 11745435815)) (node (lf 1646729) (lf 16577839214) (lf 1646729) (lf 1646729)) (node (lf 13429788193594314358828) (lf 8117360104038119899150) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3440943)))) (node (node (node (node (lf 90119) (lf 3277117) (lf 90119) (lf 90119)) (node (lf 101716705222793) (lf 8486367050803601473564) (lf 101716705222793) (lf 101716705222793)) (node (lf 7449731143) (lf 1112518863621029958) (lf 7449731143) (lf 7449731143)) (node (lf 69826438291503) (lf 8707863079980758712334) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 94568470126730) (lf 3408249) (lf 94568470126730) (lf 94568470126730)) (node (lf 1080969475564880040) (lf 8265105214304626065460) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 12691900407449786155032) (lf 1153006176130039834) (lf 12691900407449786155032) (lf 12691900407449786155032)) (node (lf 2056403) (lf 130852622024736) (lf 2056403) (lf 2056403))) (node (node (lf 1946378253) (lf 13423018008) (lf 1946378253) (lf 1946378253)) (node (lf 1126004372998078618) (lf 135802974699590) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6510338141) (lf 7305550241306580729868) (lf 6510338141) (lf 6510338141)) (node (lf 141304224719069) (lf 120958090969136) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 53330676293663) (lf 15034024032) (lf 53330676293663) (lf 53330676293663)) (node (lf 96718788228421268288176160) (lf 1112485875318915098) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 16040911075) (lf 9445732841830971326476) (lf 16040911075) (lf 16040911075)) (node (lf 9482770506747171569856) (lf 8781650087062056714310) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 1335443) (lf 3293515) (lf 1335443) (lf 1335443)) (node (lf 103915728511141) (lf 9371720695450234617886) (lf 103915728511141) (lf 103915728511141)) (node (lf 1712209) (lf 1153035862406725683) (lf 1712209) (lf 1712209)) (node (lf 9372026984762366017742) (lf 103364428267546) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 679955) (lf 3309953) (lf 679955) (lf 679955)) (node (lf 1098979476296319140) (lf 9371954901322555981888) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 14967070875) (lf 990882087102545956) (lf 14967070875) (lf 14967070875)) (node (lf 16980549813) (lf 8707800039481580060704) (lf 16980549813) (lf 16980549813))) (node (node (lf 88521223397517) (lf 131951865233436) (lf 88521223397517) (lf 88521223397517)) (node (lf 95507501207548606221221916) (lf 135805659054190) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 8657838161) (lf 7305631306099873546252) (lf 8657838161) (lf 8657838161)) (node (lf 115457138711704186634616894) (lf 130855172161606) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 123708011454617) (lf 6641530511643681980440) (lf 123708011454617) (lf 123708011454617)) (node (lf 9445602263833815416992) (lf 16577200160) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 16175112361) (lf 6493974567954688507918) (lf 16175112361) (lf 16175112361)) (node (lf 3211535) (lf 8781650099156684619868) (lf 3211535) (lf 3211535)))) (node (node (node (lf 9597689991) (lf 3277149) (lf 9597689991) (lf 9597689991)) (node (lf 1433647) (lf 7084387488397454164012) (lf 1433647) (lf 1433647)) (node (lf 102157552558725185994768402) (lf 738667313829806092) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 70926083956785) (lf 8781496940485470027802) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 10671546515) (lf 16912572540) (lf 10671546515) (lf 10671546515)) (node (lf 2023615) (lf 9371954913417183887446) (lf 2023615) (lf 2023615)) (node (lf 139103322218709) (lf 990888684172312624) (lf 139103322218709) (lf 139103322218709)) (node (lf 2056315) (lf 130852890460196) (lf 2056315) (lf 2056315))) (node (node (lf 18144022454287) (lf 136350985551916) (lf 18144022454287) (lf 18144022454287)) (node (lf 7084401006900703232156) (lf 936847138179645452) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 1153045214564941984) (lf 114358605185036) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 70927023841393) (lf 8707709976285125509168) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 88255274414894044227608580) (lf 9297933715856727310360) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 963883583378350214) (lf 13289021510) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 16846266603) (lf 8781388847497343172622) (lf 16846266603) (lf 16846266603)) (lf 3440927))) (node (node (node (lf 900812294652502150) (lf 3539303) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 8781505959783715618958) (lf 9372080991117006307372) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 122609976631495) (lf 891790800672309262) (lf 122609976631495) (lf 122609976631495)) (node (lf 17248952497) (lf 8781713113267584204826) (lf 17248952497) (lf 17248952497))) (node (node (lf 32437673631771) (lf 1080969473014235200) (lf 32437673631771) (lf 32437673631771)) (node (lf 16711622837) (lf 87970057445408) (lf 16711622837) (lf 16711622837)) (node (lf 69825364353055) (lf 1062963870396416080) (lf 69825364353055) (lf 69825364353055)) (node (lf 2072701) (lf 9445624768634053771300) (lf 2072701) (lf 2072701))) (node (node (lf 122606218076303) (lf 123157382692916) (lf 122606218076303) (lf 122606218076303)) (node (lf 12953575599) (lf 12013649934) (lf 12953575599) (lf 12953575599)) (node (lf 15906676963) (lf 8781496932788888633356) (lf 15906676963) (lf 15906676963)) (node (lf 141304359002361) (lf 7674737350748855124028) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 15503581351) (lf 7895981168451274506268) (lf 15503581351) (lf 15503581351)) (node (lf 647179) (lf 1112510066051481648) (lf 647179) (lf 647179)) (node (lf 130307900350637) (lf 7305757407988951777294) (lf 130307900350637) (lf 130307900350637)) (lf 3309873)))) (node (node (node (node (lf 155659) (lf 3408193) (lf 155659) (lf 155659)) (node (lf 6789194545579406164104) (lf 8855392004271011168284) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 7449731087) (lf 1153057307581481030) (lf 7449731087) (lf 7449731087)) (node (lf 110621361578709332299202606) (lf 9445795893325266255886) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 9961593097067773902854) (lf 3219847) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 417827) (lf 8265006138411358617658) (lf 417827) (lf 417827)) (node (lf 6376104027) (lf 891800696276959264) (lf 6376104027) (lf 6376104027)) (node (lf 1728691) (lf 8707655924293503942688) (lf 1728691) (lf 1728691))) (node (node (lf 51129237069837) (lf 138548666662936) (lf 51129237069837) (lf 51129237069837)) (node (lf 33539064504365) (lf 120958292656220) (lf 33539064504365) (lf 33539064504365)) (node (lf 6510338129) (lf 8707502790911056789516) (lf 6510338129) (lf 6510338129)) (node (lf 139104664527069) (lf 140749300564016) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10625756950164884652056) (lf 17047289982) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 141300197744817) (lf 1112497969947000858) (lf 141300197744817) (lf 141300197744817)) (node (lf 15503777959) (lf 6051225688587089690638) (lf 15503777959) (lf 15503777959)) (node (lf 3162371) (lf 9445804931310846591046) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2483134469) (lf 3244369) (lf 2483134469) (lf 2483134469)) (node (lf 130304812916909) (lf 8486466131094915432478) (lf 130304812916909) (lf 130304812916909)) (node (lf 1513271053890756686) (lf 1112518865097424988) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 9372026984762097385646) (lf 122056126218266) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 945853788618670227) (lf 10604339230) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 417831) (lf 9372026958916594040896) (lf 417831) (lf 417831)) (node (lf 1810525) (lf 1153011673688178724) (lf 1810525) (lf 1810525)) (node (lf 991351) (lf 8707863089876363362336) (lf 991351) (lf 991351))) (node (node (lf 121506572230797) (lf 102265185058846) (lf 121506572230797) (lf 121506572230797)) (node (lf 106115557187757) (lf 1112467182681440268) (lf 106115557187757) (lf 106115557187757)) (node (lf 123710025212113) (lf 6493992581253686394892) (lf 123710025212113) (lf 123710025212113)) (node (lf 141304358887647) (lf 129756331606096) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1008911880453062808) (lf 8855139800492854706200) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 15302557896) (lf 11006828580) (lf 15302557896) (lf 15302557896)) (node (lf 1117024664420122824) (lf 8191075022739054264334) (lf 1117024664420122824) (lf 1117024664420122824)) (node (lf 3326223) (lf 9445804943405474496604) (lf 3326223) (lf 3326223)))) (node (node (node (lf 10134610055) (lf 3211615) (lf 10134610055) (lf 10134610055)) (node (lf 61027123585039) (lf 9298023798844391161900) (lf 61027123585039) (lf 61027123585039)) (node (lf 14430134419) (lf 891789701160681484) (lf 14430134419) (lf 14430134419)) (node (lf 17248952559) (lf 8781541976481743814682) (lf 17248952559) (lf 17248952559))) (node (node (lf 1253401) (lf 864776899690758172) (lf 1253401) (lf 1253401)) (node (lf 9076653869361316282518) (lf 9298276029010826690656) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1135030266232520916) (lf 891816089439748156) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 8523833435) (lf 8117360116132747804708) (lf 8523833435) (lf 8523833435))) (node (node (lf 52229017165839) (lf 102266258800686) (lf 52229017165839) (lf 52229017165839)) (node (lf 9298010295745849426076) (lf 1112511163147206668) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 7181475939) (lf 130851279847436) (lf 7181475939) (lf 7181475939)) (node (lf 70927023808609) (lf 8707755012281399296048) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 8412526040113757855906) (lf 8265006119719660945432) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 14027399367) (lf 14764703795) (lf 14027399367) (lf 14027399367)) (node (lf 1941613) (lf 114358739402766) (lf 1941613) (lf 1941613)) (lf 3277089))) (node (node (node (lf 221195) (lf 3309933) (lf 221195) (lf 221195)) (node (lf 35737416622121) (lf 1080973873409556526) (lf 35737416622121) (lf 35737416622121)) (node (lf 1108003719927611542) (lf 1071934785767456782) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 958563) (lf 6493992592248802672672) (lf 958563) (lf 958563))) (node (node (lf 85232590957988797898440714) (lf 1008923970718318603) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 12416524441) (lf 90169081258020) (lf 12416524441) (lf 12416524441)) (node (lf 105785658228184424395685918) (lf 1062970467466182748) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 70926889492541) (lf 8781587017975575740452) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 7010483411371519295630) (lf 139650057355316) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 12819325087) (lf 936847138313863182) (lf 12819325087) (lf 12819325087)) (node (lf 16443613413) (lf 8707754992490189996044) (lf 16443613413) (lf 16443613413)) (node (lf 141304358904033) (lf 8781541995173441486908) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 1333091880732508196) (lf 9371720694350722990108) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 1925327) (lf 891816085010481203) (lf 1925327) (lf 1925327)) (node (lf 139104127590573) (lf 8191246159524894654478) (lf 139104127590573) (lf 139104127590573)) (lf 3424565)))) (node (node (node (node (lf 1106053) (lf 3211591) (lf 1106053) (lf 1106053)) (node (lf 59926672416805) (lf 8855446047466539712540) (lf 59926672416805) (lf 59926672416805)) (node (lf 14027448463) (lf 1112510068198965328) (lf 14027448463) (lf 14027448463)) (node (lf 132507192090799) (lf 8117288053041151606810) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 783713206178758790) (lf 3441021) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1466531) (lf 1080973874617516096) (lf 1466531) (lf 1466531)) (node (lf 8255135771) (lf 1062937482117349408) (lf 8255135771) (lf 8255135771)) (node (lf 8389566565) (lf 7674737335355692335136) (lf 8389566565) (lf 8389566565))) (node (node (lf 6241394717) (lf 95667980976156) (lf 6241394717) (lf 6241394717)) (node (lf 68723570860077) (lf 122057804283998) (lf 68723570860077) (lf 68723570860077)) (node (lf 53332689952801) (lf 84671790792716) (lf 53332689952801) (lf 53332689952801)) (node (lf 9445872513900345131196) (lf 122058407919676) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10625756967207516209176) (lf 136354475212896) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 141300197728417) (lf 1112511164086730778) (lf 141300197728417) (lf 141300197728417)) (node (lf 16711999717) (lf 7305604285601620901902) (lf 16711999717) (lf 16711999717)) (node (lf 3383707) (lf 9445723872015111913552) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1122437) (lf 3277139) (lf 1122437) (lf 1122437)) (node (lf 130303739076749) (lf 8265105207707556298792) (lf 130303739076749) (lf 130303739076749)) (node (lf 132506252353737) (lf 1071978769118249054) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129856946257) (lf 6936768489915630878746) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10182981059645553180690) (lf 12483387450) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 1515687) (lf 1117010368754810966) (lf 1515687) (lf 1515687)) (node (lf 12839492374438441861148) (lf 13959757904) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2040055) (lf 9445804910420125663264) (lf 2040055) (lf 2040055))) (node (node (lf 121508719763613) (lf 13423149096) (lf 121508719763613) (lf 121508719763613)) (node (lf 139100906021037) (lf 806234502648332300) (lf 139100906021037) (lf 139100906021037)) (node (lf 123710025113761) (lf 8117306059743079727116) (lf 123710025113761) (lf 123710025113761)) (node (lf 140203773386943) (lf 129757136912476) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1017911383462019235) (lf 7084261376612771282968) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 15302557828) (lf 1112497970618089508) (lf 15302557828) (lf 15302557828)) (node (lf 1117024664419893416) (lf 90169483231246) (lf 1117024664419893416) (lf 1117024664419893416)) (node (lf 3277077) (lf 9445804952201567518828) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13356032135) (lf 3318163) (lf 13356032135) (lf 13356032135)) (node (lf 131404458762415) (lf 1080973873275338796) (lf 131404458762415) (lf 131404458762415)) (node (lf 14832804051) (lf 1071933686255829004) (lf 14832804051) (lf 14832804051)) (node (lf 141303419363505) (lf 8707800036183045177370) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 88520954929289) (lf 1008893187278503966) (lf 88520954929289) (lf 88520954929289)) (node (lf 8120639541) (lf 9372063014101892137072) (lf 8120639541) (lf 8120639541)) (node (lf 1135030266232471708) (lf 936857583271673926) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 16980599003) (lf 8117414159328276348964) (lf 16980599003) (lf 16980599003))) (node (node (lf 88521357615247) (lf 125356003328046) (lf 88521357615247) (lf 88521357615247)) (node (lf 4362592303) (lf 1071933685114978316) (lf 4362592303) (lf 4362592303)) (node (lf 15504007331) (lf 7674638245168773726220) (lf 15504007331) (lf 15504007331)) (node (lf 70926889590897) (lf 8707800048277673082928) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 8412526040113757855876) (lf 1117002668952191000) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 114912455614601) (lf 15839158380) (lf 114912455614601) (lf 114912455614601)) (node (lf 13429788193594314408036) (lf 130851414065166) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3309861))) (node (node (node (lf 1155085) (lf 3285391) (lf 1155085) (lf 1155085)) (node (lf 97318524526761) (lf 9298167915131978907694) (lf 97318524526761) (lf 97318524526761)) (node (lf 8120885333) (lf 792718205939744794) (lf 8120885333) (lf 8120885333)) (node (lf 2023669) (lf 9445471644047699640352) (lf 2023669) (lf 2023669))) (node (node (lf 8043618172539944263818) (lf 1135043454868357240) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 94905178124558541550665754) (lf 96766150467632) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 140202699579551) (lf 1071978766232567902) (lf 140202699579551) (lf 140202699579551)) (node (lf 68726792364093) (lf 8707863092075386617892) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 8191210140627843072142) (lf 13423345728) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 17114325151) (lf 999897533097164814) (lf 17114325151) (lf 17114325151)) (node (lf 1876133) (lf 8191291194421656813580) (lf 1876133) (lf 1876133)) (node (lf 141304224751809) (lf 8707800060372300988486) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 97318121824393) (lf 900818891990007836) (lf 97318121824393) (lf 97318121824393)) (node (lf 1925259) (lf 936857582130823238) (lf 1925259) (lf 1925259)) (node (lf 1135037413930598572) (lf 8117504219226196017166) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3408183))))) (node (node (node (node (node (lf 155653) (lf 3391803) (lf 155653) (lf 155653)) (node (lf 11879653541) (lf 7822284264148849655836) (lf 11879653541) (lf 11879653541)) (node (lf 7449747535) (lf 1112510067527876678) (lf 7449747535) (lf 7449747535)) (node (lf 69826572574823) (lf 8707854072781503954958) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 774704907278172292) (lf 3506547) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 864788446912544936) (lf 9298023803242437673012) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 6510256153) (lf 999883788799164442) (lf 6510256153) (lf 6510256153)) (node (lf 2056439) (lf 120957017227296) (lf 2056439) (lf 2056439))) (node (node (lf 18143888236557) (lf 98966247473176) (lf 18143888236557) (lf 18143888236557)) (node (lf 855787295844221082) (lf 108860778528819) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 9371954918370892693662) (lf 6051171644292049518604) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 139105067180253) (lf 103365904662576) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 53328528793629) (lf 138551351017536) (lf 53328528793629) (lf 53328528793629)) (node (lf 70922862567457) (lf 806234503587856410) (lf 70922862567457) (lf 70922862567457)) (node (lf 61029808136231) (lf 8781641047976964751372) (lf 61029808136231) (lf 61029808136231)) (node (lf 141303419248833) (lf 8781641079862801956934) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 1204359) (lf 3162443) (lf 1204359) (lf 1204359)) (node (lf 59927477723173) (lf 9372062967922403770396) (lf 59927477723173) (lf 59927477723173)) (node (lf 14966972559) (lf 1112518864292118608) (lf 14966972559) (lf 14966972559)) (node (lf 140203773485231) (lf 8707601877799440515098) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1204243) (lf 3441023) (lf 1204243) (lf 1204243)) (node (lf 93091568025198314593337380) (lf 8855446067257749012544) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14832853147) (lf 846766899026427940) (lf 14832853147) (lf 14832853147)) (node (lf 16712114357) (lf 9445624766435030515744) (lf 16712114357) (lf 16712114357))) (node (node (lf 6241361933) (lf 116558702215196) (lf 6241361933) (lf 6241361933)) (node (lf 33538661785629) (lf 130851011412019) (lf 33538661785629) (lf 33538661785629)) (node (lf 70925010313297) (lf 8707556834106585333772) (lf 70925010313297) (lf 70925010313297)) (node (lf 2089087) (lf 120959567364166) (lf 2089087) (lf 2089087))) (node (node (lf 106113677893785) (lf 139654620758136) (lf 106113677893785) (lf 106113677893785)) (node (lf 7121298999747529801888) (lf 1153057304628690970) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 15503794345) (lf 9445426598155821203470) (lf 15503794345) (lf 15503794345)) (node (lf 3293453) (lf 9445795929609149972560) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1543626759) (lf 3178845) (lf 1543626759) (lf 1543626759)) (node (lf 1062952877965025420) (lf 7896017206044386557996) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 131956429430984) (lf 1153057310265835630) (lf 131956429430984) (lf 131956429430984)) (node (lf 70926084186193) (lf 8707655920994969059354) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 10671562903) (lf 15033524320) (lf 10671562903) (lf 10671562903)) (node (lf 1466519) (lf 1135039060915486832) (lf 1466519) (lf 1466519)) (node (lf 139103053766869) (lf 17180983424) (lf 139103053766869) (lf 139103053766869)) (node (lf 13872528070710259515448) (lf 120957285662756) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 8117414157133615939724) (lf 117659287601196) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 139101174472861) (lf 891789696731340812) (lf 139101174472861) (lf 139101174472861)) (node (lf 141302345375905) (lf 96766418878476) (lf 141302345375905) (lf 141302345375905)) (node (lf 9408965512754617893054) (lf 140752387571806) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 88255274414894044227608610) (lf 8264916047727113371672) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 12027736546106338197510) (lf 12013928496) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 8255283307) (lf 8117306060842591354894) (lf 8255283307) (lf 8255283307)) (lf 3244315))) (node (node (node (lf 900803497552822404) (lf 3408231) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1071961176731410598) (lf 9371954890327439704108) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 6376054855) (lf 9530572814) (lf 6376054855) (lf 6376054855)) (node (lf 141303419347121) (lf 8707863086577828479002) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 101165338640520) (lf 1008900880973791243) (lf 101165338640520) (lf 101165338640520)) (node (lf 12953526453) (lf 84671522562074) (lf 12953526453) (lf 12953526453)) (node (lf 69825364451415) (lf 1153030365385850950) (lf 69825364451415) (lf 69825364451415)) (node (lf 16846250171) (lf 8191246171619522560036) (lf 16846250171) (lf 16846250171))) (node (node (lf 105014166282383) (lf 102266661453876) (lf 105014166282383) (lf 105014166282383)) (node (lf 8523341883) (lf 806232303759261710) (lf 8523341883) (lf 8523341883)) (node (lf 1603340847750594596) (lf 9445525676248111906828) (lf 1603340847750594596) (lf 1603340847750594596)) (node (lf 116061638510497148659695712) (lf 8707863098672456384560) (lf 116061638510497148659695712) (lf 116061638510497148659695712))) (node (node (lf 15503532199) (lf 6641602571436743295004) (lf 15503532199) (lf 15503532199)) (node (lf 14027399305) (lf 17181335680) (lf 14027399305) (lf 14027399305)) (node (lf 139104396091627) (lf 8191147080333092323342) (lf 139104396091627) (lf 139104396091627)) (lf 3178801)))) (node (node (node (node (lf 155655) (lf 3326269) (lf 155655) (lf 155655)) (node (lf 12416589993) (lf 8855301932278463594524) (lf 12416589993) (lf 12416589993)) (node (lf 5302181903) (lf 1071965574978715718) (lf 5302181903) (lf 5302181903)) (node (lf 110621361578709332567834702) (lf 8781650056275731136526) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 1171471) (lf 3424633) (lf 1171471) (lf 1171471)) (node (lf 1080969475564863656) (lf 9298122882434240004148) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 1549304248285167640) (lf 738678308946083872) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 2056371) (lf 140748226822176) (lf 2056371) (lf 2056371))) (node (node (lf 4093878299) (lf 117657945423896) (lf 4093878299) (lf 4093878299)) (node (lf 1548349) (lf 114358336749619) (lf 1548349) (lf 1548349)) (node (lf 53332690051153) (lf 7674485122781442850828) (lf 53332690051153) (lf 53332690051153)) (node (lf 141304224653533) (lf 122057602613296) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 35736342732825) (lf 15436677222) (lf 35736342732825) (lf 35736342732825)) (node (lf 96718788228420168508112928) (lf 846775146571595802) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 15504007367) (lf 8781713105571002810380) (lf 15504007367) (lf 15504007367)) (node (lf 9482770506746634698944) (lf 9445732873716808532038) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 729663413244969092) (lf 3342667) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 97318390243469) (lf 7896017198347805163550) (lf 97318390243469) (lf 97318390243469)) (node (lf 1513271053890756686) (lf 1153035862407045200) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 9372026984762366017710) (lf 108861986488346) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1812127763) (lf 10201686040) (lf 1812127763) (lf 1812127763)) (node (lf 1098981675319574692) (lf 9298194946625347829824) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 14698569883) (lf 999889286357303332) (lf 14698569883) (lf 14698569883)) (node (lf 16443547861) (lf 8781587015776552484896) (lf 16443547861) (lf 16443547861))) (node (node (lf 103914654638235) (lf 94568603549726) (lf 103914654638235) (lf 103914654638235)) (node (lf 95509714830349899919622172) (lf 140749501956224) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 6510223393) (lf 7674566187574735667212) (lf 6510223393) (lf 6510223393)) (node (lf 115457101795695841518534718) (lf 140750776959046) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 8265006124671624773784) (lf 7084252369413516525592) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 581699) (lf 936836688792412192) (lf 581699) (lf 581699)) (node (lf 16711983273) (lf 6936696425724523053070) (lf 16711983273) (lf 16711983273)) (node (lf 3244303) (lf 9445732885811436437596) (lf 3244303) (lf 3244303)))) (node (node (node (lf 10134560903) (lf 3293533) (lf 10134560903) (lf 10134560903)) (node (lf 26941189316623) (lf 9297996777246626889772) (lf 26941189316623) (lf 26941189316623)) (node (lf 14430150867) (lf 9396355084) (lf 14430150867) (lf 14430150867)) (node (lf 16175194349) (lf 7674737332057157451802) (lf 16175194349) (lf 16175194349))) (node (node (lf 14429642899) (lf 17046790270) (lf 14429642899) (lf 14429642899)) (node (lf 1368215) (lf 9150621006130030886998) (lf 1368215) (lf 1368215)) (node (lf 123709890928797) (lf 999895883427070000) (lf 123709890928797) (lf 123709890928797)) (node (lf 8523849851) (lf 6936768495413189017636) (lf 8523849851) (lf 8523849851))) (node (node (lf 52229017165851) (lf 138550008840236) (lf 52229017165851) (lf 52229017165851)) (node (lf 9298023808194401697964) (lf 936825696293617676) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 1153045214564843680) (lf 120955675049996) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 70927023841377) (lf 7674737344151785357360) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 125905692565667) (lf 9371720692151699734552) (lf 125905692565667) (lf 125905692565667)) (node (lf 1035941177416278150) (lf 16577511494) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 16040943843) (lf 96766553096206) (lf 16040943843) (lf 16040943843)) (lf 3178785))) (node (node (node (lf 900812294652502148) (lf 3178861) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 1450033) (lf 9297969756748374245422) (lf 1450033) (lf 1450033)) (node (lf 122609976533143) (lf 990869992474640398) (lf 122609976533143) (lf 122609976533143)) (node (lf 16174948529) (lf 9445795899922336022554) (lf 16174948529) (lf 16174948529))) (node (node (lf 85231410240267290920763402) (lf 1116998270033264704) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12953526441) (lf 87970058002464) (lf 12953526441) (lf 12953526441)) (node (lf 105785658228184424664186958) (lf 1071971069651173456) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 68727732019293) (lf 8117504231320823922724) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 122608365592731) (lf 126455917625396) (lf 122608365592731) (lf 122608365592731)) (node (lf 12953575583) (lf 891811142040076302) (lf 12953575583) (lf 12953575583)) (node (lf 1876195) (lf 7674737324360576057356) (lf 1876195) (lf 1876195)) (node (lf 141304359002353) (lf 8117459208518689669180) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 1384489) (lf 8264916049926136627228) (lf 1384489) (lf 1384489)) (node (lf 876635) (lf 1112511165563125808) (lf 876635) (lf 876635)) (node (lf 139104127639725) (lf 8781496933888400261134) (lf 139104127639725) (lf 139104127639725)) (lf 3326257)))) (node (node (node (node (lf 286739) (lf 3440961) (lf 286739) (lf 286739)) (node (lf 1417261) (lf 8265105201110486532124) (lf 1417261) (lf 1417261)) (node (lf 14027448519) (lf 990906273405468723) (lf 14027448519) (lf 14027448519)) (node (lf 110621361574202983892762670) (lf 87971265249306) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 9961593105863866925062) (lf 3375485) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 417811) (lf 9298167921729048674362) (lf 417811) (lf 417811)) (node (lf 8255152219) (lf 936836692550746144) (lf 8255152219) (lf 8255152219)) (node (lf 9224480056518695862450) (lf 8781442900588476366880) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 51131384569883) (lf 139648178307096) (lf 51131384569883) (lf 51131384569883)) (node (lf 33539064504349) (lf 120955406835804) (lf 33539064504349) (lf 33539064504349)) (node (lf 8657838175) (lf 8781289767206029213708) (lf 8657838175) (lf 8657838175)) (node (lf 139104664395965) (lf 108864268189756) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 87046201075363972919820312) (lf 123159664394326) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 141300197744801) (lf 936833392875012122) (lf 141300197744801) (lf 141300197744801)) (node (lf 131407143526599) (lf 84671925010446) (lf 131407143526599) (lf 131407143526599)) (node (lf 3326211) (lf 8191345275000580702288) (lf 3326211) (lf 3326211)))) (node (node (node (lf 303109) (lf 3260753) (lf 303109) (lf 303109)) (node (lf 130304007577741) (lf 8855401012569777553438) (lf 130304007577741) (lf 130304007577741)) (node (lf 1513271053890756686) (lf 1071977669606621276) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 9372022478413690945710) (lf 129752707727386) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 5704687641) (lf 11543863340) (lf 5704687641) (lf 5704687641)) (node (lf 93696104730989123072213014) (lf 9298276011418640646208) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 68725987057749) (lf 11812274224) (lf 68725987057749) (lf 68725987057749)) (node (lf 1040503) (lf 9445732852826087604256) (lf 1040503) (lf 1040503))) (node (node (lf 121508719730843) (lf 105563719991326) (lf 121508719730843) (lf 121508719730843)) (node (lf 106115557187741) (lf 806229005090111500) (lf 106115557187741) (lf 106115557187741)) (node (lf 141302345490653) (lf 6936714439023520940044) (lf 141302345490653) (lf 141302345490653)) (node (lf 141304358887615) (lf 130855843250256) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 6644080675) (lf 9371648634557661675544) (lf 6644080675) (lf 6644080675)) (node (lf 14228717700) (lf 1112485875990003748) (lf 14228717700) (lf 14228717700)) (node (lf 1117024664420122792) (lf 8707583856803861233678) (lf 1117024664420122792) (lf 1117024664420122792)) (node (lf 3178773) (lf 8781713150650979549278) (lf 3178773) (lf 3178773)))) (node (node (node (lf 11208351879) (lf 3244383) (lf 11208351879) (lf 11208351879)) (node (lf 11142328850567594819598) (lf 9371810775139363586092) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1744981) (lf 936825697434468364) (lf 1744981) (lf 1744981)) (node (lf 16175194321) (lf 9445624763136495632410) (lf 16175194321) (lf 16175194321))) (node (node (lf 204823) (lf 1134992877333479452) (lf 204823) (lf 204823)) (node (lf 4362543157) (lf 9372063005305799114848) (lf 4362543157) (lf 4362543157)) (node (lf 1008927827197329564) (lf 990895281242079292) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 8523833403) (lf 8191147092427720228900) (lf 8523833403) (lf 8523833403))) (node (node (lf 52228882915343) (lf 105564793733166) (lf 52228882915343) (lf 52228882915343)) (node (lf 9298023808193998979228) (lf 1062947927746248716) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 15504023779) (lf 140746884644876) (lf 15504023779) (lf 15504023779)) (node (lf 70927023808577) (lf 8781541988576371720240) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 8412490009117514285188) (lf 8855301930079440338968) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1646791) (lf 14765416540) (lf 1646791) (lf 1646791)) (node (lf 68727060930667) (lf 120955809267726) (lf 68727060930667) (lf 68727060930667)) (lf 3326241))) (node (node (node (lf 1155211) (lf 3342701) (lf 1155211) (lf 1155211)) (node (lf 11216124826914795126824) (lf 8265105211006091182126) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 1108007568553853078) (lf 1152999579060273166) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 811091) (lf 7674584212968361459744) (lf 811091) (lf 811091))) (node (node (lf 120407194837147) (lf 1135030260728823904) (lf 120407194837147) (lf 120407194837147)) (node (lf 16711622809) (lf 135800692998180) (lf 16711622809) (lf 16711622809)) (node (lf 140202833862871) (lf 1071977666720940124) (lf 140202833862871) (lf 140202833862871)) (node (lf 70926889361469) (lf 9445669804630327558180) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 8191075032088930599054) (lf 105565599039546) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 17114325179) (lf 936826795805245454) (lf 17114325179) (lf 17114325179)) (node (lf 1941733) (lf 8781541968785162420236) (lf 1941733) (lf 1941733)) (node (lf 141304358904001) (lf 9445624781828193304636) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 1333096279248805926) (lf 8855220867485170778140) (lf 1333096279248805926) (lf 1333096279248805926)) (node (lf 1695883) (lf 1112497972228702268) (lf 1695883) (lf 1695883)) (node (lf 1135039063399416036) (lf 8707754993589701623822) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3473717)))) (node (node (node (node (lf 1138821) (lf 3227975) (lf 1138821) (lf 1138821)) (node (lf 33538393350157) (lf 9150593952646429409308) (lf 33538393350157) (lf 33538393350157)) (node (lf 14966972615) (lf 999913478498795600) (lf 14966972615) (lf 14966972615)) (node (lf 140203907735759) (lf 90170288537626) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 927828394254614662) (lf 3539325) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1466515) (lf 1117002671636545600) (lf 1466515) (lf 1466515)) (node (lf 104576584825608357357961242) (lf 1071944681372106784) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8389566517) (lf 8117459193125526880288) (lf 8389566517) (lf 8389566517))) (node (node (lf 33537319477261) (lf 98966515908636) (lf 33537319477261) (lf 33537319477261)) (node (lf 68723570860061) (lf 122054918463582) (lf 68723570860061) (lf 68723570860061)) (node (lf 70925010329633) (lf 6493947545257412608012) (lf 70925010329633) (lf 70925010329633)) (node (lf 9445872513900345000124) (lf 129754989428796) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 88521357631641) (lf 138553498501216) (lf 88521357631641) (lf 88521357631641)) (node (lf 106115288670369) (lf 1062947928685772826) (lf 106115288670369) (lf 106115288670369)) (node (lf 15504023753) (lf 7674539167076483022862) (lf 15504023753) (lf 15504023753)) (node (lf 3178765) (lf 8707863116264642429008) (lf 3178765) (lf 3178765)))) (node (node (node (lf 11074117765) (lf 3424599) (lf 11074117765) (lf 11074117765)) (node (lf 130304812884109) (lf 900815594528817196) (lf 130304812884109) (lf 130304812884109)) (node (lf 1080987069898670280) (lf 1112519964743286878) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 62129856946225) (lf 7305703371390492999706) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10182981059645284696068) (lf 12886040640) (lf 10182981059645284696068) (lf 10182981059645284696068)) (node (lf 1515671) (lf 1135024767264325718) (lf 1515671) (lf 1515671)) (node (lf 12839492372788973043740) (lf 14765064284) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 2089207) (lf 96768029491236) (lf 2089207) (lf 2089207))) (node (node (lf 121508719730829) (lf 95669054717996) (lf 121508719730829) (lf 121508719730829)) (node (lf 106115557138589) (lf 1112479277309526028) (lf 106115557138589) (lf 106115557138589)) (node (lf 141302345490593) (lf 8191093036038052151308) (lf 141302345490593) (lf 141302345490593)) (node (lf 9445881521099734106334) (lf 130856648556636) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1351717) (lf 900806797093486616) (lf 1351717) (lf 1351717)) (node (lf 1630279) (lf 1112503468176310308) (lf 1630279) (lf 1630279)) (node (lf 1117024664285675688) (lf 6493992582353198022670) (lf 1117024664285675688) (lf 1117024664285675688)) (lf 3293461))) (node (node (node (lf 7305658333200028598407) (lf 3342687) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 131403519221903) (lf 1117002670294368300) (lf 131403519221903) (lf 131403519221903)) (node (lf 16443482325) (lf 1152998479548645388) (lf 16443482325) (lf 16443482325)) (node (lf 132507191877809) (lf 8781587012478017601562) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 101715631349897) (lf 1116979578335592478) (lf 101715631349897) (lf 101715631349897)) (node (lf 4362543145) (lf 9372081028500401651824) (lf 4362543145) (lf 4362543145)) (node (lf 1826911) (lf 990900778800218182) (lf 1826911) (lf 1826911)) (node (lf 16980598971) (lf 8707709969688055742500) (lf 16980598971) (lf 16980598971))) (node (node (lf 105014166282395) (lf 131953073193006) (lf 105014166282395) (lf 105014166282395)) (node (lf 4362592287) (lf 1112519959240359948) (lf 4362592287) (lf 4362592287)) (node (lf 1053968771944571042) (lf 8117360102938608271372) (lf 1053968771944571042) (lf 1053968771944571042)) (node (lf 70926889590849) (lf 8781587024572645507120) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 3154452519) (lf 8265105198911463276568) (lf 3154452519) (lf 3154452519)) (node (lf 13490512009) (lf 16577822828) (lf 13490512009) (lf 13490512009)) (node (lf 13429734148749317144620) (lf 140747018862606) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3375401))) (node (node (node (lf 1206980094170578948) (lf 3309935) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 132503030849709) (lf 9371954891426951331886) (lf 132503030849709) (lf 132503030849709)) (node (lf 5839167513) (lf 846761401468289050) (lf 5839167513) (lf 5839167513)) (node (lf 2056437) (lf 96767761055776) (lf 2056437) (lf 2056437))) (node (node (lf 8043618171440365453450) (lf 85772107743256) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 11585104751532957909018) (lf 98418102960176) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 9371954918371161194702) (lf 1153043559525384286) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 114852675792889672658419772) (lf 8781650068370359042084) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 8191210140077751713934) (lf 116561118134336) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1581121) (lf 1112511163281424398) (lf 1581121) (lf 1581121)) (node (lf 15906676901) (lf 8707800028486463782924) (lf 15906676901) (lf 15906676901)) (node (lf 141304224686305) (lf 8781587036667273412678) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 11879653543) (lf 7896017197248293535772) (lf 11879653543) (lf 11879653543)) (node (lf 128657491869834) (lf 1112503470458011718) (lf 128657491869834) (lf 128657491869834)) (node (lf 1135039063399366828) (lf 8191291195521168441358) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3424567))))) (node (node (node (node (node (lf 286725) (lf 3522875) (lf 286725) (lf 286725)) (node (lf 101716168319113) (lf 7896071240443822080028) (lf 101716168319113) (lf 101716168319113)) (node (lf 5436465167) (lf 999907980940656710) (lf 5436465167) (lf 5436465167)) (node (lf 62129856897071) (lf 8781641049076476379150) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 85771370446980) (lf 3252619) (lf 85771370446980) (lf 85771370446980)) (node (lf 8855301943827497320616) (lf 963880283500363828) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 8120967193) (lf 1062934183582466074) (lf 8120967193) (lf 8120967193)) (node (lf 2023651) (lf 122056528871456) (lf 2023651) (lf 2023651))) (node (node (lf 33537319477275) (lf 102264782405656) (lf 33537319477275) (lf 33537319477275)) (node (lf 1126004373065261234) (lf 108863664750662) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 9371950412022486253726) (lf 78074720927756) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 139105067049149) (lf 108863462883376) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 35736342749209) (lf 139650862661696) (lf 35736342749209) (lf 35736342749209)) (node (lf 70922862469153) (lf 1112479278249050138) (lf 70922862469153) (lf 70922862469153)) (node (lf 13208400242012121219110) (lf 8707863078881247084556) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 9482770506747171700960) (lf 9445723866517553774662) (lf 9482770506747171700960) (lf 9482770506747171700960)))) (node (node (node (lf 1335431) (lf 3195211) (lf 1335431) (lf 1335431)) (node (lf 59926403915789) (lf 7895981169550786134046) (lf 59926403915789) (lf 59926403915789)) (node (lf 16040714383) (lf 1071971072536854608) (lf 16040714383) (lf 16040714383)) (node (lf 131407143362735) (lf 8781388854094412939290) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 188435) (lf 3539327) (lf 188435) (lf 188435)) (node (lf 846777897163571364) (lf 9150593972437638709312) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 14967070931) (lf 891802895300214820) (lf 14967070931) (lf 14967070931)) (node (lf 16980549861) (lf 8117504229121800667168) (lf 16980549861) (lf 16980549861))) (node (node (lf 6241624093) (lf 117658213859356) (lf 6241624093) (lf 6241624093)) (node (lf 68723570810925) (lf 130853897306222) (lf 68723570810925) (lf 68723570810925)) (node (lf 53332555735073) (lf 8781343810401557757964) (lf 53332555735073) (lf 53332555735073)) (node (lf 70927023726687) (lf 122059079008326) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 123705863938201) (lf 139654889193596) (lf 123705863938201) (lf 123705863938201)) (node (lf 9445602264933595480224) (lf 806234503990509600) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 16712081637) (lf 6051252710184853962766) (lf 16712081637) (lf 16712081637)) (node (lf 3326221) (lf 9445804936808404729936) (lf 3326221) (lf 3326221)))) (node (node (node (lf 2617368583) (lf 3195229) (lf 2617368583) (lf 2617368583)) (node (lf 1062952877763625100) (lf 8264952087519248678956) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 6107603027) (lf 639588122027474956) (lf 6107603027) (lf 6107603027)) (node (lf 70926084186161) (lf 8781442897289941483546) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 10268893319) (lf 16107266160) (lf 10268893319) (lf 10268893319)) (node (lf 1564839) (lf 8855446079352376918102) (lf 1564839) (lf 1564839)) (node (lf 121510733455517) (lf 891809492369981488) (lf 121510733455517) (lf 121510733455517)) (node (lf 17249018041) (lf 122056797306916) (lf 17249018041) (lf 17249018041))) (node (node (lf 990895282853224588) (lf 123156845821996) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 103915996946589) (lf 891811141905858572) (lf 103915996946589) (lf 103915996946589)) (node (lf 1153045214564942032) (lf 103363488743436) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 2105473) (lf 130857722298476) (lf 2105473) (lf 2105473))) (node (node (lf 88255274378863047984037892) (lf 8855211858086892765208) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 98531217821735768159698950) (lf 16577331248) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040960235) (lf 8191093037137563779086) (lf 16040960235) (lf 16040960235)) (lf 3277083))) (node (node (node (lf 900812293645844612) (lf 3424615) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1071953480082833550) (lf 9298276000423524368428) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 5839052823) (lf 792711608869978126) (lf 5839052823) (lf 5839052823)) (node (lf 132507057660081) (lf 8781650062872800903194) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 101165808427144) (lf 1080958477897957420) (lf 101165808427144) (lf 101165808427144)) (node (lf 12416622761) (lf 98416626565146) (lf 12416622761) (lf 12416622761)) (node (lf 69825364451359) (lf 990906276358357072) (lf 69825364451359) (lf 69825364451359)) (node (lf 16846119099) (lf 8707755005684329529380) (lf 16846119099) (lf 16846119099))) (node (node (lf 122606352326799) (lf 105565196386356) (lf 122606352326799) (lf 122606352326799)) (node (lf 8523341855) (lf 1112477078420455438) (lf 8523341855) (lf 8523341855)) (node (lf 1603345245797105700) (lf 7305757406889440149516) (lf 1603345245797105700) (lf 1603345245797105700)) (node (lf 116061638510497148659695680) (lf 8781650074967428808752) (lf 116061638510497148659695680) (lf 116061638510497148659695680))) (node (node (lf 11745419427) (lf 6862963500321660567580) (lf 11745419427) (lf 11745419427)) (node (lf 745551) (lf 1112497971423395888) (lf 745551) (lf 745551)) (node (lf 132507057873069) (lf 8707655914397899292686) (lf 132507057873069) (lf 132507057873069)) (lf 3211569)))) (node (node (node (node (lf 286727) (lf 3350935) (lf 286727) (lf 286727)) (node (lf 11879653513) (lf 9150449837458353291292) (lf 11879653513) (lf 11879653513)) (node (lf 7449862223) (lf 1112519963132674118) (lf 7449862223) (lf 7449862223)) (node (lf 110620845065368920025317422) (lf 9445732842930482954254) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 43433863667727) (lf 3449251) (lf 43433863667727) (lf 43433863667727)) (node (lf 434227) (lf 9298167918430513791028) (lf 434227) (lf 434227)) (node (lf 1549304248956256280) (lf 10738532384) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 1859795) (lf 7674638256163890004000) (lf 1859795) (lf 1859795))) (node (node (lf 6241361947) (lf 123155503644696) (lf 6241361947) (lf 6241361947)) (node (lf 35738222026805) (lf 114358337069136) (lf 35738222026805) (lf 35738222026805)) (node (lf 70925010329693) (lf 8117206980551277395980) (lf 70925010329693) (lf 70925010329693)) (node (lf 141304224653501) (lf 129754184122416) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 53330676293657) (lf 16107765872) (lf 53330676293657) (lf 53330676293657)) (node (lf 106115691421857) (lf 1112492472388780058) (lf 106115691421857) (lf 106115691421857)) (node (lf 16040911047) (lf 9445795892225754628108) (lf 16040911047) (lf 16040911047)) (node (lf 9482770504547611443392) (lf 8781713137456840015942) (lf 9482770504547611443392) (lf 9482770504547611443392)))) (node (node (node (lf 1089541) (lf 3178833) (lf 1089541) (lf 1089541)) (node (lf 130304007577765) (lf 963880282023968798) (lf 130304007577765) (lf 130304007577765)) (node (lf 184724396580942) (lf 1153057308252569680) (lf 184724396580942) (lf 184724396580942)) (node (lf 8855513644349823500462) (lf 114359544709146) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10403111059) (lf 10201096216) (lf 10403111059) (lf 10403111059)) (node (lf 516153) (lf 9150666030031676768320) (lf 516153) (lf 516153)) (node (lf 16846119067) (lf 1062939681140604964) (lf 16846119067) (lf 16846119067)) (node (lf 16443547829) (lf 9445669802431304302624) (lf 16443547829) (lf 16443547829))) (node (node (lf 121506840682651) (lf 95668115193886) (lf 121506840682651) (lf 121506840682651)) (node (lf 95509714830349899516968988) (lf 140754065358976) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 8657838113) (lf 8781370831999322030092) (lf 8657838113) (lf 8657838113)) (node (lf 141304358985967) (lf 120960238452816) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 1008911880453079196) (lf 900805697581842456) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 680003) (lf 936836691409895456) (lf 680003) (lf 680003)) (node (lf 16712081609) (lf 7305631307199385174030) (lf 16712081609) (lf 16712081609)) (node (lf 3260687) (lf 8781713149551467921500) (lf 3260687) (lf 3260687)))) (node (node (node (lf 11208302727) (lf 3342685) (lf 11208302727) (lf 11208302727)) (node (lf 34637904994319) (lf 8855301941074556616748) (lf 34637904994319) (lf 34637904994319)) (node (lf 14698586323) (lf 792710509358350348) (lf 14698586323) (lf 14698586323)) (node (lf 141303419363565) (lf 8117459189826991996954) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10671546503) (lf 1008889885857701912) (lf 10671546503) (lf 10671546503)) (node (lf 2023591) (lf 9372026971011221946454) (lf 2023591) (lf 2023591)) (node (lf 139103322218653) (lf 1062946278210371632) (lf 139103322218653) (lf 139103322218653)) (node (lf 8389615707) (lf 7305703376888051138596) (lf 8389615707) (lf 8389615707))) (node (node (lf 18144022421519) (lf 139649520484396) (lf 18144022421519) (lf 18144022421519)) (node (lf 9298023808194401697948) (lf 990890333708189708) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1153045214430625952) (lf 122055186694156) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 70927023841345) (lf 8117459201921619902512) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 125905692598437) (lf 7896017195049270280216) (lf 125905692598437) (lf 125905692598437)) (node (lf 1035945575462789254) (lf 13960110160) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 16846282987) (lf 103363622961166) (lf 16846282987) (lf 16846282987)) (lf 3211553))) (node (node (node (lf 106507) (lf 3195245) (lf 106507) (lf 106507)) (node (lf 26941189365801) (lf 963880283097710638) (lf 26941189365801) (lf 26941189365801)) (node (lf 1108007568553951430) (lf 999877191729397774) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 141303419117745) (lf 9445804907121590779930) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 85232590831888008332066826) (lf 1135012668542779456) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953526425) (lf 90169080700964) (lf 12953526425) (lf 12953526425)) (node (lf 105784551419033653416149022) (lf 1153035862943989840) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 68727732019261) (lf 8191291207615796346916) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 122606218043535) (lf 131953475846196) (lf 122606218043535) (lf 122606218043535)) (node (lf 17114341567) (lf 1112497969141694478) (lf 17114341567) (lf 17114341567)) (node (lf 15369789605) (lf 8117459182130410602508) (lf 15369789605) (lf 15369789605)) (node (lf 141304359002337) (lf 8191246184813662093372) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 31339370061861) (lf 8855211860285916020764) (lf 31339370061861) (lf 31339370061861)) (node (lf 12175328519692063621130) (lf 1112518862144634928) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 132507057823917) (lf 7674737325460087685134) (lf 132507057823917) (lf 132507057823917)) (lf 3375413)))) (node (node (node (node (lf 548883) (lf 3547567) (lf 548883) (lf 548883)) (node (lf 33538393350181) (lf 8855401011470265925660) (lf 33538393350181) (lf 33538393350181)) (node (lf 14966989007) (lf 990906279244038224) (lf 14966989007) (lf 14966989007)) (node (lf 132507192090855) (lf 7305631313796454940698) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 9961593105864873598986) (lf 3391869) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 1482931) (lf 963880284305670208) (lf 1482931) (lf 1482931)) (node (lf 6241869851) (lf 990879888079290400) (lf 6241869851) (lf 6241869851)) (node (lf 8389599349) (lf 7305757417884556427296) (lf 8389599349) (lf 8389599349))) (node (node (lf 2214830093) (lf 86871887822876) (lf 2214830093) (lf 2214830093)) (node (lf 68723570860085) (lf 135804451094620) (lf 68723570860085) (lf 68723570860085)) (node (lf 6510338081) (lf 9445372553860781031436) (lf 6510338081) (lf 6510338081)) (node (lf 139104127525053) (lf 114361826410556) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 10625756967207516225564) (lf 131955757547606) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 106115557105825) (lf 1112503467505221658) (lf 106115557105825) (lf 106115557105825)) (node (lf 9076870067985174806694) (lf 6493947546356924235790) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3416479) (lf 8707854109065387671632) (lf 3416479) (lf 3416479)))) (node (node (node (lf 9463472261) (lf 3293521) (lf 9463472261) (lf 9463472261)) (node (lf 103915460010125) (lf 9371909846634584522782) (lf 103915460010125) (lf 103915460010125)) (node (lf 184725470445649) (lf 1153042462899437660) (lf 184725470445649) (lf 184725470445649)) (node (lf 1974385) (lf 130852219371546) (lf 1974385) (lf 1974385))) (node (node (lf 10182836931263069306884) (lf 11678081070) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 1515699) (lf 1080980472224153684) (lf 1515699) (lf 1515699)) (node (lf 12839492374438441861204) (lf 12617580604) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 974951) (lf 8781713116566119088160) (lf 974951) (lf 974951))) (node (node (lf 103914654638221) (lf 123155906297886) (lf 103914654638221) (lf 103914654638221)) (node (lf 139101174472891) (lf 1112473779751305228) (lf 139101174472891) (lf 139101174472891)) (node (lf 123710025212065) (lf 7305649320498383061004) (lf 123710025212065) (lf 123710025212065)) (node (lf 141304358756543) (lf 140751448047696) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 11208532131) (lf 6346391613663047041048) (lf 11208532131) (lf 11208532131)) (node (lf 15302459524) (lf 1112492473059868708) (lf 15302459524) (lf 15302459524)) (node (lf 1080990369708572840) (lf 8781370833098833657870) (lf 1080990369708572840) (lf 1080990369708572840)) (node (lf 3195157) (lf 9445795937305731367006) (lf 3195157) (lf 3195157)))) (node (node (node (lf 13355835527) (lf 3277151) (lf 13355835527) (lf 13355835527)) (node (lf 97318524477583) (lf 963880282963492908) (lf 97318524477583) (lf 97318524477583)) (node (lf 7852499029) (lf 999876092217769996) (lf 7852499029) (lf 7852499029)) (node (lf 16175194289) (lf 8117504225823265783834) (lf 16175194289) (lf 16175194289))) (node (node (lf 270361) (lf 783713201077731358) (lf 270361) (lf 270361)) (node (lf 3825639465) (lf 9372081019704308629600) (lf 3825639465) (lf 3825639465)) (node (lf 1135030266232520860) (lf 999902480496836668) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 17114833147) (lf 8707655926492527198244) (lf 17114833147) (lf 17114833147))) (node (node (lf 86441664369572614550765582) (lf 13423198254) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1564735) (lf 1112518859728715788) (lf 1564735) (lf 1564735)) (node (lf 15772459235) (lf 6936768482219049484300) (lf 15772459235) (lf 15772459235)) (node (lf 70927023743041) (lf 8117504237917893689392) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 8412526037914533249156) (lf 963880281621315608) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 13490512009) (lf 16577691740) (lf 13490512009) (lf 13490512009)) (node (lf 68727060930661) (lf 122055320911886) (lf 68727060930661) (lf 68727060930661)) (lf 3195173))) (node (node (node (lf 1171595) (lf 3162479) (lf 1171595) (lf 1171595)) (node (lf 11216124835161333678124) (lf 8855446057362144362542) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 9076798001593970114710) (lf 738675010411200538) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 811059) (lf 8707601881097975398432) (lf 811059) (lf 811059))) (node (node (lf 6862900449933387776138) (lf 1117024658312331376) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1531963) (lf 1466504) (lf 1531963) (lf 1531963)) (node (lf 123710025162911) (lf 1153042460013756508) (lf 123710025162911) (lf 123710025162911)) (node (lf 68727329366109) (lf 8191345250811324891172) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 8191210140627843104918) (lf 131953878499386) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12819226783) (lf 1112503466699915278) (lf 12819226783) (lf 12819226783)) (node (lf 15906676901) (lf 9445624755439914237964) (lf 15906676901) (lf 15906676901)) (node (lf 141304358772929) (lf 8117504250012521594950) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 1333096279248805924) (lf 6862999529118679597084) (lf 1333096279248805924) (lf 1333096279248805924)) (node (lf 1925339) (lf 1071960077420576828) (lf 1925339) (lf 1925339)) (node (lf 1080994218402152620) (lf 8781541969884674048014) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3522869)))) (node (node (node (node (lf 1204357) (lf 3260743) (lf 1204357) (lf 1204357)) (node (lf 59927477755949) (lf 9371954881531346681884) (lf 59927477755949) (lf 59927477755949)) (node (lf 16040714439) (lf 1112511167710609488) (lf 16040714439) (lf 16040714439)) (node (lf 140203907735727) (lf 7674584209669826576410) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 927837190347636870) (lf 3359103) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 1482805) (lf 8265105220901695832128) (lf 1482805) (lf 1482805)) (node (lf 14967087323) (lf 1153009474664923168) (lf 14967087323) (lf 14967087323)) (node (lf 16980582645) (lf 8191246169420499304480) (lf 16980582645) (lf 16980582645))) (node (node (lf 51129505521677) (lf 102265050841116) (lf 51129505521677) (lf 51129505521677)) (node (lf 68723839311925) (lf 135804585312350) (lf 68723839311925) (lf 68723839311925)) (node (lf 6510321745) (lf 7305604284502109274124) (lf 6510321745) (lf 6510321745)) (node (lf 9445872513899808129212) (lf 130854501072956) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 106113677910173) (lf 139653010145376) (lf 106113677910173) (lf 106113677910173)) (node (lf 141300197695665) (lf 1112518860668239898) (lf 141300197695665) (lf 141300197695665)) (node (lf 15504023721) (lf 8191048001141289992206) (lf 15504023721) (lf 15504023721)) (node (lf 3195149) (lf 8781650092559614853200) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1155205) (lf 3227993) (lf 1155205) (lf 1155205)) (node (lf 846773498580074636) (lf 6862999537914772619308) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 123159329751240) (lf 1071986465699643500) (lf 123159329751240) (lf 123159329751240)) (node (lf 70926084202577) (lf 7674638252865355120666) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 10182981059645553131524) (lf 1638539) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 2023609) (lf 1117015866312949856) (lf 2023609) (lf 2023609)) (node (lf 12839492374438441811996) (lf 14899282014) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 2023655) (lf 103365099356196) (lf 2023655) (lf 2023655))) (node (node (lf 846764701413228684) (lf 98967589650476) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 139101174472885) (lf 12013633548) (lf 139101174472885) (lf 139101174472885)) (node (lf 141302345474257) (lf 8707601870102859120652) (lf 141302345474257) (lf 141302345474257)) (node (lf 9445881521099734106302) (lf 140752253354076) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 29140078370853) (lf 8264852997332330070040) (lf 29140078370853) (lf 29140078370853)) (node (lf 56630687948871) (lf 990890335318802468) (lf 56630687948871) (lf 56630687948871)) (node (lf 1925227) (lf 6936714440123032567822) (lf 1925227) (lf 1925227)) (lf 3326229))) (node (node (node (lf 92919001325703) (lf 3514795) (lf 92919001325703) (lf 92919001325703)) (node (lf 131403384938639) (lf 8265105209906579554348) (lf 131403384938639) (lf 131403384938639)) (node (lf 134155184283858) (lf 693632417067646990) (lf 134155184283858) (lf 134155184283858)) (node (lf 17248952557) (lf 9445669799132769419290) (lf 17248952557) (lf 17248952557))) (node (node (lf 828750302635278472) (lf 1134993976845107230) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 4362543129) (lf 135800692301860) (lf 4362543129) (lf 4362543129)) (node (lf 69825498701911) (lf 999907978054975558) (lf 69825498701911) (lf 69825498701911)) (node (lf 17114816747) (lf 8781496945983028166692) (lf 17114816747) (lf 17114816747))) (node (node (lf 122606352326811) (lf 136351119769646) (lf 122606352326811) (lf 122606352326811)) (node (lf 8523358271) (lf 1153019920293822476) (lf 8523358271) (lf 8523358271)) (node (lf 1876069) (lf 8191147079233580695564) (lf 1876069) (lf 1876069)) (node (lf 70926889525313) (lf 8191345257408394657840) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 6912548903) (lf 8855446045267516456984) (lf 6912548903) (lf 6912548903)) (node (lf 1712329) (lf 15972810803) (lf 1712329) (lf 1712329)) (node (lf 13429788193594314407980) (lf 7305703364793423233038) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3424553))) (node (node (node (lf 1206988890263601156) (lf 3482023) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 132504104607919) (lf 8264979113515059462196) (lf 132504104607919) (lf 132504104607919)) (node (lf 8120967255) (lf 891797397742075930) (lf 8120967255) (lf 8120967255)) (node (lf 2007267) (lf 103364830920736) (lf 2007267) (lf 2007267))) (node (node (lf 8043618172539877081226) (lf 86871619387416) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 105016045559963) (lf 96766151024688) (lf 105016045559963) (lf 105016045559963)) (node (lf 8265145767599913156766) (lf 1071986462813962348) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 114852675792889672658288700) (lf 9445732855025110859812) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1318945) (lf 123158187999296) (lf 1318945) (lf 1318945)) (node (lf 35738356162593) (lf 1062947927880466446) (lf 35738356162593) (lf 35738356162593)) (node (lf 16443547813) (lf 8781587004781436207116) (lf 16443547813) (lf 16443547813)) (node (lf 141304224555201) (lf 9445669823322025230406) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 11342766217) (lf 9297969746852769595420) (lf 11342766217) (lf 11342766217)) (node (lf 1695823) (lf 990900775847247923) (lf 1695823) (lf 1695823)) (node (lf 1957999) (lf 8707800029585975410702) (lf 1957999) (lf 1957999)) (lf 3473719))))))
set_option maxRecDepth 524288 in
private def p32305 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x60417d88c5115a14d4177877687eb412c0bc801d07ea05fc19e88cb068a1dc41d343f582f2007444488ca867b0fe41fa8503067a13f21b4c87f113d0c763d5818f912621ba0bcc179063a0da40bf807900ee0fe40ba83f509fa034482388c5117a063c07188ac86d3007446584fb063a01e40bf807702ea13dc82381790eda3c4c3bc88c906d222b23b6c747204e176635d8fe489f7416418ec179003a05fc03c8075063a17643b688ef09f623623b6cf13003a0fe41fa876d2096141c46687550d8240ac464877511951db647088df0eaa237435d87752055176618e8f1302f20fe41fa85032096236c46c875911c10c760bc83f907ea17640bf807900ea13d44758535028105e645d801d02fe0c74810817911961dbc45c417982fe0c74810801d02f21dbc29c904b11bd05e600e88cb1e261af43ba8179202e232227dd04b117214cc17d814111a505e600e817f00f201dc27d876d0ee623bc47a818b11a205e446f48bb863a05fc810902b117913ee0bf84fb20420074465904f117305fc814854e89f73c4c29784fb11d11dd617a8fe48bb3140c27a433d80f201dc1b680d102e50c7627d88bc81d70dbc3ba83a8803b03ac462831d003a0cf4456401d89ea0c74075817f003913d60bf807900ee05d4826433d80ee05fc03c818911660db40b980d10902230a00ec2ef003a038a014c4d705f50076014801d00460fd40648ffa863b03ac0bf88c5117a40b40c79047115a063606280e281d703ac0c688bc81d70c74075818d02fe13d445d833d202622c219ec3a70bb222c419e84cd117202d446048bb830222b227ac0eb02fe13d43bbc3a90592038a2ecd043116113d60758f1305e20bbc18e904b119222b43a488cd09ea0da624188c2863b414445940eb831a03ac45e42fb80f201d48298d1d023e3902075c7830f0a1ddc3a3905102fe01e403a88b3119a231c464904920961ad41b386cd0d2e14d4395889f1146228444c8895100a17640a28369116222ec18e829101d60bea2ecc30d0dfe1bf42ec88b506820ccc45888bb0212416e14882faa0a306340bf807900ee05d427b9051118622f41b6878302e623240628483115941460bf818d206e22f2823c07900ee0af415c8172a06f01e403b9036831b05fc0c68f130e9e411c81088cca08f4144459418d8e8e4144823817f00f201d403b88b3204205d426e88cd0d6a1b3482c835f0e5622b444f818d05be22844588811028a0c341c4505980f205fc03b9057818a05cc82ac2b901c5414e08281091ab94146823837d02fe01e403a8149028223aa409c8130711413e21d88bea08f411c29a8f130ebe1d7446388c90b5e22fa823d047209b22cc825c07900ee4124721814b1bc9412603c8077029a054c6cb504782fe01e403b902102ea14d4789874f1199411624c815501dd410e09d88bd115a0bbc7e1904185920ea281fc79d207b22443e0903b815203ba81cc07d000a03ba81bc36d07520af40b9503581de3f4c3ce503381a240c62268472a05f207444387ac89f705fc03c8029003a008c1fa8077205a05d427d837b02e63fec462818f115940b6459818b118940ae459818711591fce44787f29007228440148d191ea063c4685029899e23ae45888eb1165409e45e88c90eaa23322b5c56b0d2940962c58694a047192c32386411f451fde1bc862e8f331e643fb5017917a1d8446348f98d7a1b5c39e48eb830622f2444c4cf0352222219fc297067e0b9435582a8911301e403a901690ff228444447978f2e201417c475b90fe1d743ad88ea90ff23e43b088ee8fc321fc3f0502180f201dc27c8174a03f34a46a681091a35223640a888f11190ab614b82ac86d301e414c8368a03b1b5c38d47f18fe2222a0bcc0c506f605ca0bac175059205e280dc19320331e7c440c8930f9d0da61b4830490d321fc434479b8f36220433c481390261fc644c87f08ff31e6c3fc82b48fbf223c3ef5017868a051280ac6af0555404e03c80750281404614c86bd0dc61a52155c2970555403e78782271a8940361148f04a0171b4417cc29105f11eee36b873e84d3089c660426784ce0b1c134472390f61eea38fc4a501f10a9e14b82a68cfb1c8c33e871e95b71b04064844d08e12b6614c830487571aa439040e78cfa1a2c22f40e181ce0af407043a787560ae41d34aaf955e2b643a78adaa01304e401f8086a00f00f47fa5005873e0e4c169408980ea08ec01e8088a00700fc1db47e38fc6223c3fe500180ea00fc0444ffd9ffa0b243a14fff845a02227fec6bd08e21a2c39e4ffb818a030c27f83f900593fe603b809e9fef09d43cf88930fcd3f1e03b809d013e019c03280d106ee0bcc7e34ff580ea02227f9c7a31fe321ec4254fef8b8e0ff23edc85b0fb53fb612880949fd7106c2204fe989560ff27e6c0331f9a01fa7f3c4190caa110203fc06f00fd3f9634f86c8812b01c404a4fe3804e00847f0c20f00cd206644888189fbf18f42ee47ef856a1fbc45087f89fbb012404a4fdb8412019a7ecc41908813f5e3ce87a991221ea27eac0db05a53f4e44887c09fa31f0c44987aa9f9f21cc42d87a49f9b071c3ecc7a1110e1f627e5c41b013d3f2621186329f8f1afc0f282d29f8b109c0514fc385de06940714fc1819211c20fec20d03fa0b4a566c6b70d722b327dfc2d5061e0e227dec5510b0d) (ReplayFast.packedGroup 6 0xffc1f583e902ce14ec80980a1209e224c12587e704ee0e0c2218ce10bbe21cc42d87a5010219a46bb44eb80ee23ec13683e911ee235481e8f6f1ee23a5c7b590610bbe21bc438889310f61f3c454884b09d61476080908e89d7103c7b990911eea0e1c28e876909d6065a848c3ff07ce196422185090a7e12ec7b6503d91aa09b481e810100ee423e043906d811600f4120503d91f6235480388f700ee0ffc1f483e71d020e048368149211e40f4849889310de202442390210bbe0cb42078e5105ee3e3c84884bb1f0604cc2528087003e03f2849c07707fe1f3c3f3819704ee142412584431f96006c025808719be103c28e8511209a04cc7c386591f09413672986591ca940f646a88fb11ee3a048368149211e0e0480383ff07d60fa41f3903d2042177c2078f8f209a4246284851d088619647c8508f8702401c1f48f791ef6177c43788930f9e145c0cb506d9d020e0446a900720d9420e13b87e7112621bc829504b87d60fa47bd88d91ad9409e845807707fe0fa480988930fce09dc12580a30096409c84583eb10e6216c3d2808118a5409e2ef904a91ef01dc1ff88d52106040447b8e97010e006c081809d02d6392247bd083204e043408c88f6a1073c5446a9007204e05240b58e810702420c80383e920a640f61f583e7207a21b2813c8d5200e409c1c0906ca00f085410b821f200e3b9a836c3ff07d2414c03b906d10dd409e03b88fb07fe3a6c7509027043e21bc050889304961f9c13b83831d4a423633485390885235646a8d2b1d2e045c6b34d2b8246046469548d587d60fa446a8f711ace088446c48d580ee23ec1f4908b11aa0e048478d6d1ae6177c43788930fce09dc125908d18a5423e84588d5070201dc47d83eb07d202043d2885b10e61fac2ef82771ef6092c670908d80963f2a845c21f043a35ca46ac3eb204e23546955043901e1e9a47dc8fb080e37425fac14917e940b61f5904291f723ec201902d02ce3c9a816c8fb02924184201902d1ede3dc474b816b1c920fa42ef886d11221f04081903b87d60f9c81d502da0c2100c1ff902d1d3e40841c0886f11261f9c844c2770496337c843c04b1ff14216329872f0c611f4e43d87d2a09b065c82687cea05b418447d814902d63a041c09083020e40b2841c07707fe0fa47288c7f0bbe012c437809f1126092c840c7e704ed40b61f4902d20a541fe44887e4a05b0e0481648e187d60f9c4708d48a0f7224c42350538bbe3ca2826c8930f8640ea816c86f11261f3c5fac52d032d23ee203840520c2100c1ff83e907ce413447d8df71bea37cc6fc8deb20c61ccc2ef8df110e221ec4258bf51b5e14f428184ab1b36045428f84ba97eb0f9c82948fb880a4184826840307fe0fa403b88fb1ede3dd47b88f7317ea40b42ef906310e23db443d884b20fe3a5c29e907aa0ff0f9c293907d823612ea47dc077080a4184826840307fe23ec8278cdf19c62c2c672853d0e6641ee2818501094e02740298472a0f3140483bc4a720e31b04239505d80ee40ac00d809c91f7101c2029061209a100c1ff83e907ce23ec03d904720ba338483485df20e2337283ac52d086d41ce13b824b0ca618c2829c52720a541c6293812110e23fc425d506f893e140a47dc07707fe23ec1c0901320db224c3f3906b84ee092c050506999be419e6718ce520c7127c399906291f7100c20283ff07d60fa47528e9f1d4623ec3998e9d20cb127c831c5350a05418678a905f843e3ca282ecdaf1a56411c64950598a6210da823c075208d414e09084baa0a300fc2bd83b6a09f01dc823504d87d241342ef886f112620c4824504d880e37d47b88383209701dc1ff901311261f9c13b824b0146012c67050498a5610da809c07707fe404c823c04b0139410e08e8080a07f1e9c81cc80f107210da81bc4cf130940b67ba87331ee540861f48f8920423dba815c077205304e4043502787d23a8474b9021843e177a80bc6190ce1404e43783e90bbe33827fdc3e911b93f9636086bd0a0d385e36086bd09f9347609d81b291f73a8446d8d2a91ef059c0b58e1691eb041481f88b08f8f21ec3e348ef8cb618c2476c7330a0523ae01d806891d301441eb83cc91c321b4439889110b61f043d2903891bf088446ec8cb00fd236e37d8229025223662ef88d59f9e0202469c5df11a31ddc42643a1872a0e8416948cd853a0a6c01648cb9f9e177a464c0dd00c9231e2c783d50799231637585de91871e4430f878a9183216c3f548bb82ce13fa45cc839109e10bc1f384b8916722cc45c85130a3e3eb245cc8b31f36142c7d048b38a2a14ac2908f94916301bc018811700f9227e033806505e6038a444c16102ca0b4a43fc03b076d20b629384368eff00c40418fcf0bb91dde42d88728a0b01041dc45018a0a0fc4280461d87e60fdc27f46198c3a18641fe476f819a11c23a0c6bd0e811db619d86dd0e351d6e14b82e9055105e614c81788d93196422144fb8eb623b447d875f11ed13d6334844287eb14dc26b4345905a0fba19ec07f060b10bc17dc7a7101e20e20bcc373060900a635d86c8803b0074465802902f205fc1a2833d074d00a617d817902fe00a41fa833d89f605e40bf8771067a13d2014c4fb003a0fe401488d489f7007446582fb02f205fc3bf83f5a06e22ca17dc17902fe412c1fa88b1030a)) (q (ReplayFast.packedGroup 6 0x110c3348f70a12f01041dd508389a61174836c45b214140ce3609032a0d3035c05c50678caa10f2813c4fd0d82034423947b9910e1ee27c9c3ff0faa14cc74ec3df087d20f6447883c83c7078c132430785320c1a727c66908791f563ea8f229a570644604c7c1180b22443e64b6f82923e4a3eacd2b011e0ffc203840508062dbc8418e4f0faa425c03a86eb02ce028404e805500a6301437d8c0b18123e3c74e8f90980b059c6008c051f0a3e1c74ec3a104c214f4399878b03620bd41694e4f9f021bec7c447d5811e101c5b79083204e05240b58f290df63a7472781070a5a1f52813c08f080e2dbc8418d2b07fe411c67086fb19b92dbe20184071a5601d404786eb04da2dbc09c83f51be641b481543f5893e0fd25b7cb6f204d40e6025803700cd1f566cd90390fa9418641c905f901e1f525b7c405080e023c37583ff093e41846fa8b6f1bee1bcc82f5061880a4184695808f0dd6419c0a4816b02de41a41ff909d213e3a9472a8381020e426a850d07f07f9426e81d87c111221f943e68279032207b4069909b19c9427e24f85350e66134c27e90318d8240c283fc5cf0b9a1a527c9c24b04ee41fc7c9509d9d46394c1c0810720761f0444887e50f9a09e40c881ed01a6338c84dc04b006e018a833c08f1a56419c834c6f31e51419e1ff84050806411c8344d2b811e0fac1f48d2b20ce3c9446d8f28a133059c47050978de6425637a8f82a11301dc05050839bea1bec6f850679ae61bec6b74d9b8702065a695c08f1a56366c791902788063c9a6cdd08b0dd60fac1f3849f0a6e135c2698101025e11546cd8d6d204e39326cdc49f21160ffc1f58407080a419c6fa8d0b1bee366c37980811bf21e74470889102923e4a833c40521160fac1f390670de635cc7289027810200c4054879d0f42224444387c10f72409a833c3ff02ce413c833502781e60c5c05f502187420b4c36387909d37006c013824503a934ae84583ff1a5640846b68e9b1ef240b41c084110f4a37bc42d87eb04ee092c7fc804b19b5408684583ff080e100c74f8df31ae20e0481687a510b61fac8444d2b9e46422c13683ff080e101469590831bea3a846b98f8f070240b43cf88930f9e409c8108531211f05240cb5083880e101424f808f0dd60ffc379902716de37dc82fcdf90a6a414e831873309a640cc27e50279a561014845808f0dd60ffc03b8e81204e0e0481687a50f3e216c44987eb0f9e09dc1258bf50141409e24f8d771aea14d4831901d09ad408683183a7048a250280ec16b027d40262018f88a00f3dd47be840f1ef13dd620284031f1523ee30f8245149d023e0478f148b5f127c831901d0a05023e82f808e89d7150421f408fa00e13ac1f385af20121044813808f20423dd47c0408fa00e23ec1ff853b0886401c2d788fb09d6402481384132106196433e894d00ea09b41f48241007a021c080812b20a621b4437889111261f043f3908f011e40ec716508f84ee0e0c796508387d20f9c7c78f850bbe3dd60938f74a04f01d41368139211d40261f483e71bea177c438887b10963a5c8048df091f716bc80388fb07d20f9c7bd85df10e221ec4258e971eee402609388f69d2f01d480448e18a7a23b22d7d00709d623ec1ff9027197223842098e97212a16ba45ac73b0a0516be1368245210622d44a4894d12821d1c33e8541087e251c2d7894b0ea6253c36b861906de127c3a0509591f613ac81388e108260e0c8414e9787fe3a5c849c54121230f8421f508384da09144a48f2b0cb23cb2826c61b07f923866fa88e11a15412e3998630a07b13241fe469f8d3e1c82813cd6d0246412a803d00702323a0236ec6dd060d404e01b8086a00f417c740838109d623ec1ff83e9200e3ca479185df10de224c3e78dd10826023c79581970a12110c32c852f1e59401e1c083e921053e4e3e0903a9ee33e342078f929013224c4044f6b85de0e9246ac50f097514761f583e710da21cc448885b0f821e940778005010513ae03b826d11aa14747b584eb11aa3dc41f490070292056c724903b20c21f242ef880f10e9401e03b83ff07d20f9c82e809d1eda006c7fa82150bbe3dd64388f6f90f6212c47b4f6b91aa01dc136851d11f6235480384eb07fe0fa47b5814902ce056c7918f6f2042177c2078e511f1e40ec3e088910fca3dd47c885450d913dbe27588d511f6401c7b5814902ce056c791886f11261f9c7b78f7580ee1d1c1c1827704963f2c00d902b010e19f40cf89849edf21b444887c107fe3dbc207903b209a39542a284429edf0ffc7b74f6b91aa401c27583ff07d2411c82e8f6b20a53dbe7c684f58a8a13d27b5c3e710e221ec4258cdd11ef116425e48d591aa3dc46b3822111c300c47fd48d589d62354470815b11ee048c68f48f782223522470c4eb11f6422c46a8f6f02023dac03b826d07fe404c47b80a11126150412587e711c206ba7b7c3ff1ada336c088904f02b639327b5d08b00ee0ffc0b39013209e224c3f38cdb0a7602840d7824b11c30df413b48d5a11613ac1f488d50292056c82983eb10e6238442d8d1f0f4a020246ac8d509d623ec845904b04da0ffc813904f11ee0e0c66f8541081e110c671865919c93a5e1f583e91f1e35d446d8f8491ef0ffc8278cdf081e338c1228949129a196433e48d589d623ec845904b00ee) (ReplayFast.packedGroup 6 0x91412a82e3074e19f452986f30df63e6a171c14713d21e144f7425584da1004205819505c60ffc844824504c2087c2398381077e051425588ed04a911ce08e81211af10efe4f489e113da0e940c482ef13510b8e1f583e91f32236c6bf419587d60fa47558ea711b634b2056c0ad0e16153404780ad05c614243c18381077e046420684011bfe0ffc6759047029205ac0ca8e5a877f023c20684011ba6023c3c18119011e02b4171870b04da0e9c3c18381093e01d4205840107fe1d9c239814902d613dc28e8a0d140e0ff41df86171415147603a850908020ffc267851d0de62ac455083fd077e185c556451d832a397a239c381093e09b41d38075208e3f9428e8a0d07fa405c30d85cf0a0e028c02984730d02113438d84d88a3b0e0428e8cee8f071004741470b811e02b41718409080214d475481190802102429a8ea9070210346fe8c1f08163e7c136870b02921e0c3f184a1098613042378a0d140a281c3c0847b141d1e0e29a87850f060db41d282bd05de05dc23a8133142e26cc2418a208fc714d42848ea900ea0ffc06b81951cb204cc50689ad07fa038430d9086832b40ec06b87c1180a0652385c409080210346fe83ff0d4f411c67442e38a121034200826d0d4e14d41d382e31a1a37fc6d88e03023a0e04490851d8de640da171c5090d4e14d420083ff0a3a0e043858d7d043a0474171902c8e17100420585090d4e14d428e8381093e103413683ff07d2087c3f1814902d61c2c37985df10de21cc449885b0f9e1e948168d9b020e34823f1c3a72112046403b8767048a413452747679f4e19c43798a0d099e2ac2353c40d081210041ff8d7b1f3a37f47548221023a0e0460e82e38f4a1e7c42d88930fd61f3c13b81970496052484440ad811e0b8c0568621880210346e940ad96de02b42d7c4011e6502b63f183ff07d2087c05683810b5e177c436886f1122224c3e087e720d605240b58401215116be20086f31e6d02b610f87e304da0e9c205840107fe0fa47578ead0de60e0c2ef886d10de21c4448889310f61f043f388a9101616bc0a4816b1c3210045d7827904ee043405645af893e01d428187250ece1b0c24f850304f207b41fe86190c422ac42da86a70b5d1f8e206840107d223ec3f18d0d1bfe36c470182210de6232c81648fb881210041f48d7b1f423e7411086f3119630723f1c40b081a10041ff849f0a3a0e0412a86c99842308c6be821d205a1e9442d87eb04ee092c844814902d603c472d42558702102c206840107d2087c364814902d61c2c37985df10da21bc43888731122224c43d885b0f821f9c40587a5205a09e413b8b4d1a42041c056c1dd081610341f583e7065a0cbc14882d706c203bc05682548e1736046168c2b01e2397a364c21f070209b4205840107fe0fa4844850304961b2437985df10de224c84046c9874e23ec7d3451d87d23aac7578d2d043e1bcc2ef887310b61e9409183eb01010b8e04784010a3a3cca078c10707020fac1f3821d205a1e943ce879f10b6224444987eb0f821f3c13b827901de03c40c881dd06c202b41718255856a1f8c12a451d811e102c206840908020ffc1f4821f0d92177c4368871112221ec3e0880b0a3a01d48298b7716e637f47008db1093e418c1c08149023240ec1968d9d05ee04cc07e84d701621c2c850505387d2087c2ef886f11261f9c204840120a63aa41c083ff04ee092c8438ce8a0d701d4835505387d2087c2ef886f11261f9c43688910f82102c20083ff20a6429c831814902d642a608c838107fe09dc125908720763202853c38107fe09dc125908719d9414e205840107fe3ab4831814902d63864086903a8a3b0fa410f86c90bbe21cc42d87a5011e10342008c1d0a3a34348168db0983b10242008d7b205a3aa228ec08f043e0fa436485df10e6216c3d28c1d08020ffc831814902d614748168d4aa03b40b46908107207514766968e190222147260ec40b08023ab48168d7e8d93023c205840d081210041ff86eb203a3074375808f0d922dbe20484011e611b2610f840b08020ffc24f86c909ae3ab4080813307023974205840119da0ffc8238b6f210d3076375808f08161034204840107fe307480ecb771bfa380424f9052983b023c375821f0816102420083ff07d60f9c03b901d1f3e35ec60e8c1f1d520e0481687a510b61fac13b824b2112052484184a511ea396280ec3ff093e135c3648d7f07fe3ab41c0902d0f4a216c3f582770496407484450a588b212e2851c0c5113d427e1c3852f1f27035c0cd4f7189723a9683d88309d3b21bc449883093ab092c13b46c9a0c605bc84f408f9e2a023c3648f250df63ca2072c2ef074a0b2407247b791261eda3eac2c907491b2636480750faa023c1368e9d0a8214fc1d38ea513aa3a82752c53f0a8201d43798ea513ab035c1c0803f010e13341da843b07c203844ea4e9d8faa0ffc74e46c99f261f540478f7121461bcc364853f1bf210447c650a39bea10447c446c98de6428c1ff90a508221b246fc50a5a1460ffc3648f8ca147428c208840f1bed428e6f984131f15427622e845b20fd3dc6794908b0faa023c1ff83eb0de63dc428485410a7e3a946bb8381023a02043cf88930f9e065c0a4904f19c93dc604787d51f263dc284dc0d70f461f4c0cd4f718de60ffc221865507fe))) (q (q (ReplayFast.packedGroup 6 0x23d603f8001012923863718375060d231e1288a0c916b055443188ab801a024a450c5c104a2184244cc537093e108c281420b8b1e0f320fdc1fb04160b4a44bc0490785224e2108057013922460258fc6911f01cc47a477f80de1dfa443c03113c1221620084308143109c05048838b9e421243dc42311c121de21188b490c701cc82248618d7a3ff2362c0751ffd162635b8fbc8b0f1adc2c442fd8d6e161a148c29105f911a635c84688d671acc362472b8d6a1caa396c6b50e591ca635a8728878f0eb41e340ed80e603b2079c07301e50f061d683c0878b0eb41e240ef80e603ba04bc071012d0a9614782a4812301c4048409980e20262049c07101250f0e1d683c290bf0d647df407d80de01f2040c06f0101020e03780828dbb0a6436e480190be200230bc4250c2d217e2008f7490b7107c46348178846418a403c817100d20a644788288ff7223c3fd480f911e218a00cc80f00312036407880c8f93203c3e447bf901e1efa3d9c80f0f65209644988248faf224c3eb482790be209a428c899112d210e44c8860900b2264402449d91421272420c85b1155112e43d844a907f221c41f481d910e20723fec8910ff91e4e44887929077224443b482b9122214233cc8850cf120a64418678893b210424e482790861272225c83b08950fbe41483ee904b209c1f747ff90560fba3fec82507dd0ad63ff82b48ff71ff415a47958ff60ad200cc79500311e4e3c98018941f04ac0434a0d881a01c47ee47758d761dd23b7c4530edd1eee35e87ba8e3f01e438f40fb80f203ea07bc07901ed03f603c80fc81ff01e407f409b80ee026a505c0771f89028e03b80a28e7b1af439e430b85320c2a184c29906111d1635e87448e7f1af439f40f980f203e2045c0750115021603a80848e871af43a140b3853a02ca154c2970551165e35f859683770a6c0dd409d80ee0272503c0771f95021e03a8086940b1b047e0446f8d8211ba23bc6c108ed11c6360847088eb1b0423a409f884e027a4f7c41b209d27b63598acc93d3115426a485790f6215a4f0c06f021602a481a808293ab010422e89b38afe0eea4d4c41f07f9202e251880a925701dc0ad871f035e00940578391073a026c47dc25705a521f642d887c91db15b42bc869491b31c9c30848bb884a127c29b88ba91530e74439c04d10e522061c8825b051521ce02782d290df01d481448678b821842425c0750272404a3d3c7a7101e20e42184847844e3afa036c20f00d701ac00d806c84bf14fc22141db8df612ea0e9c1db0042074a04fc07700aa097c04f44b1889e12c2405c4a10d292006803840908163e7a3f6c8d10bc11fae10882d28fc70a8c05f47c3856a205c400469f8f1a1a7c3c747c191261f0a3cfc881108d1e0e2de85bb0aaa165a3b3c7cf0335185e03b84ab02d6185a385c8930f3d1b261c38f208d4f088478e468180820eda310c49f09a9185e07c8025013916be37087408a3b1bec2ef44f788b202e2050c07701410fae4c3897f0ea6260a17bc5290975028682680a0832b1bcc37d8e08815b0e0413b408f811e100478b808f0c4202b4047840908020fac047840908023cc4047840108163cd427b808f08020bdc03b8195015a0ffc050824b20ba0fa413b87e7112621bc79985df0de61bec28e8f9a89ef01dc05683ff013a0284130808f0802014c02a84f68a3b01dc04e80530a7a1ccc83c909889ef0e0c1be8bd11e6e2f3c169853d0e66194c363878e88e7223c4334195815a023c2048401032a0fae0b38f30832b023c20083ff209e06540918c54877f048c0938d78865b203c3f6419587fe02b4827808f0802065417b840907d60fa462a8ce919d60cb446d8ce6865b0ffc82783eb07d2418c67786f311b10bde10f8f3285c7034c05c41958802102c1ff84091f3e059c8278cec81e3113434a40ad811e100478b808f081a102420083ff07d20f9c05680f1032a3e547ce8dfd1d521bec090821f0702177c4378871112621ec3e7880b10960cbc25e86a702920bda12ac57b03ad065604785af01e202b4047840d08020fa41f3821f032a0e0412a814905c637ec37d81210bbe21bc438889310f61f3c405884b065e0bdc25e42e384aa10040b582e3020e048472b42e384aa052410f840107d20f9c17185df10de21c4449887b0f9e202c4258f2f097a0e0419782f7816a0642171c6fb1e5d095620684010232374c1c0821f00ea102c20083e904aa12ac17183bf0bbe21bc438889310f61f9c405832d05ee03fc01289d51f890efe20083ff208e1bec67342e38702087c1ff83e91f321bec2ef886f10e2224c43d87e7101609dc196824b05ee028c01280fe84ab0ffc10f840b08020fa41f38f3504aa10042058f3502861bcc37d8f9b0ca624aa12ac5df10de21c4449887b0fce212c79784bb0a523cdc28483810e66140c1fb9072832b087c056808f08020fa475386fb0bbe21c443d884b011e10040568ea7024e023c20080ad1d4e0f9c47b40f1815a023c204840107d60fa40788f951af6236c7ce40f1815a023c206840107d60fa40788d0d1bf6236c6ff40f1811e100420680ad032a0e0420583ff0d92023c20080ad081a065420583e9043e09540a4816b01e21bec2ef886d10e6224442d87c10f4a4072078cc19182a35e40788e5684ab023c20080ad032a087c239838104da) (ReplayFast.packedGroup 6 0x4bc38f51f38956057c27f489180760f5c4485053892e414a8f8c459202d47be0ad809ca3db0bec21951eb8002024a8f4c83123cf1c2c8f2c031024a01f28f1c427210d1b6e25580fa8db31b6436d83fca3c309840b29088a3bf0f74028820aa3bb150422151db80ae10847fc51d98d9a1ca28ebc6190e7d47562038431233a025236bc6d70e81474e330843c91ab124c46a51d1893e108c1fe51cf8066089c03f51cd87d217727e4c7331f911fd6292863f085918761f9861d09fa0dec39f47e18fc21fd236ec6dd01f1431632b90c4925704bc4955187893e461a2fbc3f70bed472e09791c9894a13528e3c0532009471629a905ca387029438f51c1a1e620c28dcc663007e08d42ba91b8a37f0bec8ca51bda08622e28ddc11f00f946e604283bb09a217f28dbc4a501f94176211905ca36b044c24b84b887df0fbc8d9cff1096d46c635d85b4878700c408580a900fa1e743d088190f720f0a8d7c57521510f0e1e1912f090202e28d6c42502ce027289bd017092644da8d5c68f0ba146a6020857b0775469e38685fca34b20c421751a38b96172422e91a188b61a528cfc3a3051946763d98838a337052428151998ffa20ba8cbc14b01254656293842ea32720bc21651918e6614028c7c70d09a5463640e8832a3170bec03e51899d4a12fa8c3c42509fd4616442918385f601fa8c0c497104945fe0b38aaca2fb2ab412e8889073a08041424a2188622884418517b8f521f922aac5590aaa00b41e783cd083a1dba8bcc53509ad45de20e83cca2eb0ba407151738f52459a8b8c4ab02f545be3d98344a2db116c238516b87aa414288bc24b222d05be0b7809c8fff1ddc3ff516983ce06ea8b3c049081a024a8b2c7b321f5438e1f190e2a2c7411c1bb9086a2c310940b89046a2bf009407e515d883e42828adc251012d0dce07e837301f1224621080511121456601b914c9fdb104c7f651578de214a425f515585b61aca8a9c2cd04c926d639389b4a2a3135c26a86a90db21a528a7c0a922291b8e37183750e7d45360998086a29710940b59046a293214437e5147846a3fd28a2c28b05ea188c2dd514384363f7a8a0c44d08bd44fe07385d0a27b054c2889104a23701d40b584ab013a42241fe802504b2446c07f513b88c244e63998506a26f3fc41f751358f56063c7ef5133a13243ec898c7b3109d42ee3e090baa147428c032512f88f20f0a362c1331f95156e01f86c483d307a42ad81ba91230f2c44883cca25b18f43bf512b81a211d27efc5c11fbd1fae0ff87eaa253103c3fe48fb813a23ec7fc51278f7e213a23ec47d032544960b7817105a523ee1bb88faa247114c83851218292027288fc4552133144484c511d806201f288dc6e5060d446624f84d2a22f05240515115829a12640774c09892e052c0778c09032540de24b814b206e03ba889c0a50171444601381d6a21f1fe43ee81f4a21b41fc809510b8a0e13fc884c7330a9d41a622c9068a20f054c28b9105a1f6440e0c991018fa61eba87dc41121f543fe07088fca1fb02a405c50fb82a6024a87cc0e1121543de024840d0296041487ac0931fae01f2809c07920251b7626c80fd06e70dcc36e50af8afa42ba879c70b1161082e20f820aa1e3143c25b50ef8aea400a876c037010d43ae11d803d010926a62e389a8a1d31c8c3d147c58f721f12873c21900fd0bae35282eaa1cb055444350e38aea21fa870c41102aa025a86fc167084a413a86ec427013e22248274c2d884e30b286dc5cb0b921a5286cc6af0559435e1e2824b0b0218ba86ac81d1091434e23283c2a1a30b243dd50c188224302867c6950b1a1572175c2eb0051433601581d4a19715f434042a985d60aa2864c3c5205e2832863c4ad0d294316556825d013e05940b0888903fa0e7414547138bea1c4c40583fca187042c81a50af8b8e08bc85750c182aa024a85fc5f50e0a15bc34a50bd884e411a85dc85309dd418e01d9062a1731c342fa44c9846a4002261c4c9093e128c26187450f1942de3ce8082a16b01042be83ba8ae70dd437187448ad715cc2b5486987e617da15ac869056942ce04e805305a542c62268470a15f19442fb50ad806e3fd2855c7c707dd42a62e3864d0bed429e358875aa133124c25c4fd581ba3f5280bc493202d4216821807ca103215c40f471d8d521c7283cc6630aea17da839c5fb09a20eea835c03d045a0212831c3d700a201927e3c65310f61ccc7e3505d8e6613f2829c0a9021e03ba826c2d3208b032c067802ca06f1f1c3d78092a06b02a4077502d8de2191c2f150298b1e0f2227bc0d309ed40760808fcaa02f142c25c501388463fa2803c05100593ffe37886470bbd3ff622a83b49fbb1efc43a4fcb807e021a7e3c3f70c5515be0dc856e9f8b216c1ea801b07713f0634590709f7f083c1454fbd8c6a14042c083c788c20f1a453c3a30cb60a2a403c807114d3e862ef8f7587da12ea2bfc5710afe1a52757c4ab10f5397e399878c9c33036c0fd4d9b807601441eb806699df3f4c24b8cef01dd3606092808099df005c3fe4ce7892e03ce05480f291530e444544c2d84ba3fe2615c1fd0515308e23288969843107c60ec58f0c5d301624c888696df08844f04b4d883e0f2a2b7c56f159b162c2ae4aad84ba2a862139088949f108402b80a294431c2c4f0c03100fd)) (q (ReplayFast.packedGroup 6 0x4d2e251856aa693129409a84d89c3304b417f815d01ed07ee0fd80651c32019a0fdc04f009a3f540fd806aa68f057c255812d01f14d1611e8ff4a687124c9035341801a1f3c3db80b8a67f145c232840909dd4cf629984428d4300a433f86a10b2e16da99dc2f500514ce601d83e31fc14cde20391fca66b14b495a5333882a0f2a998d24d0f8e453a870c25121c14cbe0a18fcaa65b0904800526d806e014420a83db24d94cae20e83fca65348448c9524d88064932993c49309751e6e3cd86ff912a1bfa833c41920cd453e081914ea64b08ec2fd50fd820643f2991d07b031e12e4990c3ed0bb9428622d84c121414c7e202863b08614c761ef931b8af61a0298cc65d1fb14c5e1d6849308121ff227cc62f0c5a0dec2e784f90e814c562af83b2a3a70f7c8e9531387be15d41db525d8972100c7f8925ca37b147c8f2812508b246f2901c70b24054c461e9841508814c3e01d83d707694c362039194a607105c22152b78a82111291ac44d08dd44a61f0844093df012c4f7803b07c247e40d18064a20b124c89448078cba0f847ec47298432020a36ac153220918ce20b92b686cb094491a42f986ca1b5417c88070e5118b631983f30c591fc698187f11139434e20490d2a61704940918cd4a613189431483fca60f1b4437f53058dfa48b417c500b9006402a0f8c1dd03e14c0e34c82a48ef71dec17885d8a603089c76152ff82764bda97ec3790e854bee3a7872b8d9a1caa97cc0e724794a8620992a08fb31f640e441ad8a6e06b297bc71109ad1fee02280470ff54bd622a92f3815202fa86bc40d21ad4bc61b88ad8a5df190c21b40cf80ce033c3f552ed826605d2975c1eb04d54ba639b81690a054b9e3d9885ca46b05544318fd124694b9617982d2a5c70d041d352e1912e20ba96fc09722f609da3b4c3830dea1da296ec11f01014b6e2848502a5b309d416e8276a5af04f495e52d582660212969c51f086525ae151896aa1cf00cc87352d180fe1c2c4189252a59f1c5434a52c9893e105c96452cd81ee422417f8264a597015c01652c98a66140a963c12301054b168bd8274a57b00f495e52c3a0fe4742960c52708654afe01e82371fe94af611b8084a577015413252b98842015c44983cb0292118427752b78a7610fa153c2e9054d4ad606b8192a56706ec01652a1a5420252958c05100cd4abe296842ca55b11944ca52aba38210da954c83f10654a9e022814f01254a960a4837d032d4a8e3ac8a9ca5431ec443e8610a53f10541ed929d80a20f3294dc2a312e14a6600d8ff4940f012c5034d1d872e34724fec46513f94a5e09b8231010902460a581970f9e1f343e087a9012e02441f3800d01dd4a5617382a6a52712ec948cff301014a3e212809ca51b47b48f2528b8a1a48c2944c03b07714a1e0ef85510b0d4a16202863b0865225e2068896a50719842205281880a10c22d7c5af07f949fe452872aa15315dc11d90a8a1af01243d4881921ae02528b2c04b214627ba411cc2300924594411527d892e0424077527b8242144424981daa4f314ac217520987c621fa44bc8190f52012444b809308c248222f2c3f70bca136293bc533087d49d6110807ea4c30e1c930527387d2089c2ee41b1813a06c40298055074149c62bb85fca4df0f4c1da526d80ca0f2c935c0c9113d4216842884ea4d3059c44952678e1e17f28c7c49f0a6a463a902d20501014996018807d05f622128e4c133239110d62958434a4c700fc1dd52618a5e066a92fc7d324bb20d42174305860a01f292dc2a31355496602b8421079540a620f9028a4af006c8885255882e10fa929c4050c8610c2928c401249f14b4217524d8a3610ba925c03b077549262309247881a225a922c407085d490e09192418446020a91fc41b013948f626586a90e3148ee1bd8742a46f04f40425177a0e245dc23852198afe425a520c2291481476614c8297246d276e8ec89da949b35a46b04a4ba4323562524c13b06a129061118ec8947f28fc5298a49061e293251fca3f14960c5c5204a3f86220c7c51f4ebf843e086c75f417d818a05f2061c0c7018600b291cc4070129136e09d871109b548de09d839b0e220d3a8ecc2211ad13d2e4178430916b3f4c3d4841111691f1e3e388349dbb0fdc1f886bf0d7a18d26abc6b1055534ce6998d569d9b08a41138ecc9ad335a47a582231dad35a610e82191db9276e8aa8d6913b3085c69f4851928e251423f894a890f1b348ec86ff10a2228a241c4870906276423f89da8907120c2408abe890f2ae44eb8487157548d6024840d013148ce2899231880610d2917c40708614556110821b043e34d244ec69922a91e663cc889ca45b200c44a522b880e377a914c3f707e2489e35f86bd0c5548960248cc69a670894699522380b20f32910c05d1199487e13b917b14194386870921d9fa2218a90dc87300d148662328d5ea42f1e7403f52158832196421e521388b2481a908c5c1080a1ff2907c649086548362ea87fc91df1ccc4775199a33210ca905c2210c7a177a904c14909fd481e09291e5240b3fcc25c5203906247f2900c493080620921e2c049078947fe1bb8264a3fb147c21751fb820a088404051eb8e161ea48f5807c819f033c0628064a28f00dc8a351f9883610fa278c72709e147de09e82310115232e4658082a3eb) (ReplayFast.packedGroup 6 0x1dec0d94acb88ca14543938acaa8e308cc9334e0d880a3832350c44528c214fc7f386a10f0551be418924ea8db1bd425f46218a661882a35d36700f951a638b85fa90d3198c43444f1882612640aa84f0a71b198c9c645e58e2e1792a33c15322cd519617a80e2a6cf1c2c9b354638a721112a30c6bf0d7616eaa2fc29705360742a2ec14922cd4ac61ed92b0a8b718e44c75459845232da303ca0d0c0e0f12a2bc117010517661138e7089b3176401486a309b151562848444a8a708ac09a90cd0e3d513e335944ea8a304d407c544f87320a1aa26d1c1263d0cbe3798385065d512e3229058a89314b464e43eb8e4a0fac3aa87591335511e1d1866b1f7d0a261448fbea88b4fac41741118252044472b54438de64ee2a20c2271d951d062c79029244618ac3fb84710d161d02a1fc6f127711d6e357875aa87b3fc425e543b80a20f3aa1cc5c10c72176aa1bc54109ad50d635e862ca8670fb425b4cd78926335aa18c49f112d50a631c85c1285150be3229424a85b2064897542b8a761112a14c6f311b94ee631c93b885130a241cb8246a84f04043bf478f8d761af43c75425880e460aa11c66f282d5086375825b8e4a1e3202dc66b083e163c02d922304b607f2a0fc5c10c76177aa0ec5c10c761772a0dc24b050d016e335805aa833431c07f54178a8a1112a0ac3e50889504e3d6881d1845082e8828dfc80b7107c2c7820b0b76488c02d86c705a6096e12d87350c59504602b83ca85ef047c37882f684bf19a412f460d8d6a1adc306540f894a04d426b4e4f8a7e393a88cc53322315036085807ca16718ec859540b82164fac85b5409a3be3b8223ec517275111e623c847ca80f04140c953278a224c9aa02c1671f8d500e0258fdaa8034f7468053ffa6921c442a653fd825e4e629c8c12f094a4e429fdc1250de2232a9c1c40927054fe61c3819aa7ef129407f53e98c0613b2906d20d09753fde7fb9274a78b10149f440ab815602a49e253f584323b9a9f9c24312853f6e01c8fdaa7e3086476453efa4523f929f6c05708420f348ed81eb23fd4fae207938290ef14dc24f8876a7d3170430753e791a2178a9f2d23327c7463486953e18d821af428053df8fd63f5403553dd82ce205a9edc6fb022a12ea3b8c7710f754f660ad91f4a7af1c443c853d59d3a178a9e9c36b04c94f462e09104a79f1bec3cf51158f824452695c14d1a56453a9e6c5c108161ff29e5c5c1081620929e4c381273b035c9ce53c786de1d0a462c133094a021446284d8a78b209c33c48c5842a23129e1c00b22094f06329854ea77f041c0cd49e9893e27a28bcc49f22f14ef61398198a7771bec9dcc5c10bbd3e8610f86fb02423e829dbc493267d48064799200a65301cc28f84972651454e1649152a76b1ccc29a878ea76702bc01653b1870e1fc29d7c00524f94eb609e824094870a8c521536b8c964daa9d5c2cd0576038a9d4c46509dd02b610f80aca74f0dc413253a5805607429c9c4212725147610f851ca6eb10940b5937501fd40d60819034a743125c9d0479f83361e7c25f480d901a21d29d1c015017d4e8608484b894170314057871e84c309840b88a0aa4f7211493d52db80e6125c9609211105d18462e0883110f24a14308872525b54e7e09984a509b14e7608c819a89df053424c84eea15701cc24c90ab229d234e93d86fb11a54e6e0999399894a03ea9c1c073270545468a883fca3ff224c8ff91da949f05245275397907621b270dc10b022e049470d433f83a60cfc14650cd803e43329cac11d02523a9a0b7c05302dd0d561cb83548bf30fdc2fc48fb80ae224c0b088faa7271afc360805707a14e460ad80fa82cb08bc3318577040a25440e9829702c917962fe85e50bf50e76202863f08690966202840119c5095e1cb83a31e410596434816504ae0964444839d041a0a320b2cff921120a24029816503f94e3e200840319bd4e3638b85fca307460c2184ea3880a1004751538b8d7e0f429c4c11f21314e1e2fa83f709a54e16332842504ba171c825538389321ff29c0c66324e14dfe24b84931cb14df6293851b1e714dee14e829901f94de6212816b01394dde097815b0e3e4dd6012809ca18f12bc86352318a3648c2974c3f70bf546c68f6807ca16701fc20287a68d0b10940b3908886171a141854973884a028a444c889216525b636080d105a5254635f91b081db042c07648d9881e2362305c96d12a2182c4b945558d0e155281bc109206d30260848c0899df01cc67748f5880e23d2411c40d1045439624c90e48feb10143fa4fc788463f1a88dc4252235228631e88a091b701bc46d4fe187ca3f823f8c2db0fe1403629e92e8984710346114ecd84423b32423c2212019112e1148846875f0ebc22552fb86be4bea1e2c40d0789136e2a184daa3c3109c8f04eaf82be3aba673c10f19cd4dce01f83b49aaf0ba46ab49a7819240c22b7c5cd0add1dbe360876e934b1c9c4c3c9a5130e1d744d35371882a0f6c220536f894a04bc26b536d834647d29b5c38704ed4da61b5826aa6cf20c49b2c52d24894d8e31e860ea6c30824035535f892613ba9aec14901fd4d6e37885c107dd1fde3fb862aa6b310541ed84ea89ab127c29b84d4a6af149421953558dd6178a282c57b0a094d4e3dc87d0a6a31efc41c534f87ae21fa9a6c3e110fd)))) (q (q (q (ReplayFast.packedGroup 6 0x4b02589c65116261e745c6807922e2040403e8081005e00cc10a900728be2ee25c6cb9d239e2e14a2f822b042a2e3408e8080980f0a6414e93f696271ea42038299053a30c404990fb0292301c5c48051162530c6021949500f22e22589c07929291946618937b00ea2c4c32894b300865252603cb912996301aa59c4070f52024c0a490fb17120a6414e94d68ca34dec5898075080e0a6c14e94b329c6010c32854e38f520a6414e809321f60524a6bc0ff09562f62a59cc3115cd2c4ea59882f29ae4c3458954d7a9664dec1f186830d26247a9c3c035270d050e1188142a9674dec61894cf17114dee6188407166a538403c917102024dec3d4809300865254570537b8f9a4cd2618c40718624dec5a78b37966e20bc986537b85820b14074817326f551ae01b9006a6f7040c0a580e9122e2b940a145d5a0f6101c03885270212125c96088250baa12ea618c2c1058a03a40b994df23ee052c14b89310ab62ec41518bc897331f4c5bcc103266917e65d494d1178a0b0c16082b7058a535c2fc948316d6041457b8b79042a4d9c0404b79820a517c5d8803328d52cde3d48fd3115517e6a6b8bc51752534459b937b29c222c438588310bf22e649868b608bf322c438588310f463fc408b814905320a748b880ff028e12ac1198c3116f22dec99385f9251530c62488117080e054c6188527296617e425d54e182920a6414e8b31166a054c07f84ab16a14dee9bd94de8bf31bac31b85f8a9bf0b0415b82c529bb0b0ca41537b822e537a8b8c2c1058a0a6414e80f722e24dea59bd4d11752535c14c829d166e01e4a0884a5020203fc0a494dd1662537e45894df0f45537616082c3056e0b14a6e9482a9bf1f4c99a54dd880e22c43ce87a90126010ca4a8af6966f0b0c16082b7058a2cdc5b094dba6ce22c28b9d1730f39536614d82970afa0762a6bcbc5228e2bdaa6ac299053a2e64a658c30a5371bec94d425585360a5c12a545f8406517aa69c3d5295153465e2946f15ed194601f802c8c5f097421385c70ca218ba182c0310609401e14d829d200d533e0999410a6eb12ac9ba54cd80965252a65c4ab01fd4c1e09a9410923f117c9b948118d3a4c1a401c6d11022200c82d80e90281247614c8297123e24741878920810b08f404254c9815240daa08c4a526f52bf657e8643164d4ace02b842100ee50441e6876f0b264aca7e7c227239e3f3ca0e4cd799ae3352908c3210335002e0058011242151f6a3e8d3ca98f1f340c954c590da21142ee84b92987157c22a83b8a9370484a4d54c18f221e34363873705a552fe37588dca88708a4a2154bd87aa4c6aa51d46f2946513462654b98ba20ff28c9c1c1037e507288dc03323093fce7f984bea167089c85946f992a2436a055d4af0df202ac800946f046a33023f1d46f197902ae37c94a301563f2c3f18ae584624002469c52723251f8e31d85c128de050c800911b042a32f465b88d3197d02ae37c80ab28de46e466040ab8df23f2c37c94a3297218ec2e091f7081651bc0808133263e20c441b818f0f6e21f43068ca1006a02ac0549001042a17742af9263196e11543f140ab896631f457280aaa97711549b954b98ab61be29a8c16b01451be6a5193510df152de1819418a96b0c0c07f5351a6a252baa59c52725194f5e1cc93d6a34b14248d247f58fea3a74a1f534b89424d2a197c11905460894379832ea6931bac9a454b1901614d4269878d08b61cc434a54afa8de323a9a8c40b10a91be6a378c4c8157089431d840b075a14b49a8842d001a004c418882f031e4f2c40c941f283a1b3c86986f90ac202aaa56c855193552ae019840b0c76089c8c154a98aea0eca602c14d18094e3611985752719529e298863f086d5296255816b01f1528ea378cbaa94324fc15389008cdf19bc22154398de250e2a4fc2310262022a406c66d08810cbe197880d0bc55276093949b8df612faa2bd0db28d14596018945693df27bc8b253518a5a035c2169351291113be277914ea177126485d90c2a93322c4385883124a1525e0928d81290b52143d1549580762332920c03324814ab62a492aca92747c47925491824627ea300c3c10c0248ca42ec033281513be27787c98f922172a47ccef108947068e0807ea91b018c15d818ca2cb00ec1f09164a91718ec20280332305522601a8119054602daa43c465158d03260648474a8df012c99c48619586218455c52af8e1620c4957538785460722927c40510a94706385946e90ab470492747d982460a8c3ec8082903b3a74a0e410788ca05342778499020e214c42a87c1103a4e1c07754859fe247c20b7c42502dd2cde59b8b3505a5520e5a08b3f05a552063938acea8bf00e4a2f547f8a6210b2855c40f215551f63938d42a8f710142018d88a8f30a9c03541b38746150c0d954778e4e267a09fc0f5027d03b605480eca8eb1c44a0754738b821dfa967c707259d4ff609a8a0a948347b403f444b889629022f4c5e909a52efe17780e2974f2e9c08f8bbea667048c0858c7ca33745c407e4a4194823c72100c725233507e610081f905a549f60ae82ff27f922ae0a588ab24f90cd619a80fe87b701441ed9332867f08bc19f49fb854627ea9c3c00d21a54e063868543270d15de65b822319410cfe33182050aee0cfc9c05431882e14cca18477b8eea) (ReplayFast.packedGroup 6 0x30d214ec5090312089c019807f0f421ee42e980b50d1a1a0c5fb829d09861c845278ba102460a8c05490e5017e27a461d44c38a1202d434682c10f1a1d1428f83f518690a765fb8509016a1a341608101169e1e343a2829d0a3e2e8461a84c309a60a8c97a4b4f82022fdc0c485d3016a1a343418721149e2e8415180a9017e121405b4b358312089c019807f0f3a1ea459a824b016a2f94a238af6966b28345e591df15ed2cb60c48227006650945b5470f80ae10841e6429d89560a6414e870e9643108c8254afd80ee0a6c14e92ca949f04bca08497d8b8e474245ec299052e08c445e4977825643b20c4c18915ed25d634186930af6259e22f926291eb15d41ea83b6917b0e5c1a5482d807e537a387c15f01fd17e6387823e8bdb14349a140b5816a2bdc075c077299902d605a82c305820adc162948301d617e42f68b6516fe088441688310e1602048fd810122e22d82416c5f901d617b45bf864920ea2d922f9c88516d917b62fc80eb17b619242038ba9255e17e45d480eb17b6088403f91fb000200245ce8b8886c320c4417870b0f5223d218acb3102965382075c5f9062a17b41b080eb027e20b432f895c827f2f841288b6a81d7259c385883106c217b445e8315027e2c845d480eb0be64c1c4ba84330a622f924bac3e7080a10046068ba1149e221a2f9c0eb12ce1c2c41883610bda0c545d489770be520b62fc89670f4a23045908ba926d62f92075c0eb0bda259c3858831175220b45ea40eb8bda259c385883112ea04fc3878ba924621e8c3e985f904da0adc14c829712fa040457e834d06fa03ac5ec842517ea419257ec5ed12ce1c2c4188975175248c42f38bd9135301dc4c0c425093e0ff24bed17917b1259e45e813f16422ea42fc826d0102439c4b38101020a4c1c4be8239170925d61b085ed062a2ea4385883112ea2f549608977880a10048ed8c0c92eb2ea42f6870b106248c45ec85350bda2ea4296899886c3174c09f830d062a17b44ba87470e1e193c14c829712ee25bc4ae89a106c21b4434e930492eb04fc2fc826d05820adc14c8297075225d438b834f02022f9459088bd01021c2c41885ed20b22ea24bac64d12ea2ea42f689670e1620c42f983ff0b8e0c5460e4975975222f42f689670e1620c42f98401080e1e8c3e983150bf230446008b6d0a620e1c08f908f154117ce21992c10a6230da2f6c315027e2ea42fc86370c96190c2f98c430b8e308460884010bda30dc8df89668bdb12cc2f645f38c6e04fc38785f30bf209b48718afc80c3018402f802c92cf22f409f8b2112ea17e245ec2c1056e0b1405a94dc862b04fc5908ba9016a17e41258315117a1bac38b89670a624dac3f388c120f620dc4c08b4f25820f9c83e49818bf22ea4590824b12ce4dac3f3870b027e22f438b897584da02048738101174e08e44be4967827e22f438b870f0dd60c545908ba9016a2d7c61b8527023e4b743d1870b1fe220c425d891d87ce4b0245ec2c30bf209b416082650c9a0b0c2fc826d11790c5609f82c30bf209b416082650b8e18dc3258315123a17b661b871702890c562fc864b0c6e0b0c09f826d058209942e38b21175202d42f6831510621c2c96e8b5f123b1c3c0a245ed8bf2192c31b826d058604fc1608265080217b438782c3117b0b0413285f38b8e05122f6cc1123be2cb218ad195175105162ba85f4827f17e413682c1056e0e945d480b505862e645e48381028a2f2c09f826323d617b42f889810c8630845f0413f85820adc1d288bd05860a6414b896712ea47fc4498315135204fc48e41458bf22ea45e48381016a09b45cc823f05820adc1d2829b052e051401c91eb0be608240eb41458bf22ea45e48381016a09b45cc82c1056e0e9414c829723d6259c4ba85ed0be226043258315123a2cd407481450e1a2f9259ac5f90c86192c3758401175202d46038b3516be2d64809870d16a22d3c9938ea52329301e59080810e1620c42fc8ba904da49345738afd20262c6a5ccc5f916422ea413682c1056e0e945e4838112812c8605a85f91642537c10e8bc8964302d416182c1056e0b14a4185f904322ec4020823929b1282602588cc92fb0b0415b8299052e0d2c1a9870f075102d657b8ba916422f2c589804b008610045b580b522e2301c5c487af02962e6205acb1300962c8405a8043026204f44be49ad827a3f2a4becba917aa2e245e58b6b0152100481b4189a1c62f6a06fc215200102d65e48b8d0bf22ea413682c1056e0e943468683058a0a5c1c08c311f96259c8f5872109a225f406f80b5121106064d68189030228224d6c9d3030a26b2618c5f917520e045c6826d05820adc1d2868d0d0630c439091eb85320a5c8bdc96712ea0c5c4c24c319626012c2fc838105820adc1628299052e533c0b980e31f96259c4ba893512120c5c0c48985099e25fa603c09302962e22056d17b01592e368718af68ca30fb425e45f9978a53445d485f90ca12c8603a946a962701d401f88cc8ca32dac20386511626052c0829365106247ac4174b138ca22c4c1d6804918622e345738b9d16412e36618865126ce2e34040810122e12e76203807105320a748b8810101021e743d1870b0f523fc4418809321f6052460380ff173a5352618c65117b608541138af728be2ec2589cb1315ed2e762488527241a)) (q (ReplayFast.packedGroup 6 0x195431b803b179e537c2f98077141117ce4f0870b106248bc2f9501f8a563c4a511c85b00360f5481485cf076a0edc22688ec9437332c0928c4e942716ac2d48ab4896b284c50d84b51445386e70d901e9acb35943788d60a98f1a2422f54bf8f521ed2271c4e3043634c2a59cf0b04363b12874c03121d117662ec8e889b070db41b5919a95632ac46c1821b1a7552161fd802c890f1d242435477806e48daa38d1eb09c54ea6290850b1b154d0602a809ca1d304948f290e90181466e025809a836f06dc0ea47878d761af43c340f7a33603da91fc2290df62e123cbc055247d1e563cb8794a5cb00f4043527b8a2a51da916c46514c14866081814b116a531a61dcc3b28e147761e9926f099a10fa30fc61f04c946fe2e783fca313046c89948d58de223522f4d1a30bd2498a8a4c153220e4d048885115a97e4462182c3c30609435620d91dc9faf3f5c87d46d78fee1b5a2eac407029640dc04980170f561ea441785d4a177054c8ad40c5884e012c04f806500ce2d7c06292e49fdf459c92384e1085d3f9e36f873c8aff15fc90c86950d62076200cc293052a006244ec077084e3fba445c3df1fcd1a662939189232911d6449809d00a611d20e5c2f109b1071634c889d2292222a003c1cb000e0712083c409020d41f673281531b41416e28b8499029a10249d4907d10a6003488a45598ab206ea547ca8f061e2aa25bfd07b031e2dfa807d43d10e12cde20d83fc95bb10541fe4325880e2cda18dc4170a76059c0b7908908860c6c19290709567056c8274a658926437493d4a6382aa42ea515d0d523e128a6266898a903b20749424a27a346498a500c89707ee435a4ffc153222127de29986d1882e10f22e4c2270efd12b6054810d01710e362c685c88717035c87e4389895e12b4476432986ba0e22192c68b094e46fc281431b89fe140425491be86331b4437e922d20b50abe1c682af07150c4e18c8313064e0c945004319863227dc1948a8086330c6c18c89fe911b106c21e44e987e20fcc37443898712223444e44e3a01e3af226fc4df14be28a42748a6489bf138c51384df1455138e27084e314c52abe3a88aaf15ba2aca225c44b1a8d51c602883d70076418c0338adb0b3e50eaa35d0fb233a48c2a06c03b07ae014403447518e4a1d428a0c7552281204618b8810818f086406353838062503299ec3ad270523ee9c988fa9143104c45048bd826e22f212ac04104a9224620b933c90ef03ac44846658cca51c20b4c16910ed4fbe21193eea247006c8a640cd819a448a7dec4231f79505e36f83fca8231eac9fcc70b21cd168e20a929f006e44a42d192b0a14b147c85253f780a24ce29fac03b0af608241dc81d3214e23aa095c12b1f954fc6356845e91a7100446988c6a79b238428050c980921ccc21186310c56092c2c090c8a0b3101c82c50818a264202981c53b2605478620880710f521ff400890fa9113109c04f91e111114f1631d93c4a1bb0eb49e64e3b8226104c0a58cef0f3a46ec0008005206d23be21188ee9b3338eca378d989193012c46490dca7c740e42d5898ea6f70f8c82848ab906222ac4175379807e23d29bbc44d21b54d0e12891d480b70f5402d51c7985a027c8e3532b90b6006c47a47ff8b821ffc7ef5327a1da4d341f0803b00ce01940d385ab08890c7618e88c6a60b0f947f352f5807e4c4a905c5c124154b2e43f803b0abe0ed42f084550ca14b161f985f48cff1a3c33f845ea56b089c31c85c127f54abe20a83d309d54a4e20c865523b9456e209915aa4ef13349b950f987be43e2911d2232161493620d9376a42b0f94906c669282d47fe7c494971f0547ee11093f4a3d708849f851d9824a4a4a817d02f248d46fe30f83790e7d45c612488509d9b007c01280669ad33b346b4417d86ee05f255ac0270042019a558c21904423be23abc9870ea31d2c5578add15611d2e3a887570e962ad256ec7610eaa2b72558c7510e922ac256ec75d15b945063a48753155144f69628094a223145c95a50e5823644f27e8c15520a63f448b3509da3ca0494a42508fa712047c899884f0002410c8dd430582160c12840d3e3085d41f68699081267d417608b901b11614166289842f2097463461150338abe498a453c25d114d3e86255807926550246128852d01213dd611e923691a7190c3d488d291571f043d488aa9cbf1ea47f64c43a3460ff261dc41d00a20f342cf806698631eac40d8831186130de1f08632986b0f846084c318c0e48ba30bc1310c2d30869bc816b26ea01549d39088983b170431e851c9823105c93b4c0d81c223fa603c15f23e9300629e8e5e97ef00c446e4bf580ea4dcc5d3d09d23a12e862938649258220c483d818f1f410bde11092dd0f4a1e8c3bb8ff11ffe0fb417b4b9d8a7248525ccc131257925ce02589729713052c8b34b8581021e943d187771fe22dfe7ba85e096db1a8c8a04b6b8afa4d32063c2231e09031606280c7013926163a48984933f0fac4cf45c98b9215725b0c49f20ba40cc40b4b5f9ff20ddc04e40398072444403448fb884223ea5a7c21d010514a629493f888a7114c06680b2966b106c2214b2d8d4600a24f4c03328490a7614e8bb1098701041028254853b062459686370c8a18ec5b58189044e00cc03f870b1062491405a8b3518860e8c14e91d90a3e) (ReplayFast.packedGroup 6 0xd0c63c40118f5217043fe80111fd90d0e2b58117021638542a0812302024d641f29215260a18cc22284eb0cda0fc4a1b877b11f2237c7378e4b1cce391c28a8221128e0d0c4cf48df8dd60f94222866d0c6e4c1401885c111be38f47218f1315cf119428a872710c115ae08b810b1c2a04045898ae726662ba464387170cc250dc1fb856a962715041f29215260a18cc21f844507e21984a1b8e6d1cd6399447c927a95e30f94330844495c3202c8a84ad78d821afc1e44ad58cda0f7c22248658a8221922b5c4a1094615ac2fa4aab8dd6482a548c10b1c612a0632481888abb128425188ed076611741f883f7101616342ae8027079929e656a8ad70eba2aaa535c371050929a64ea857b0ade0eec533c80b20d9294e08581251c6105ee15e82b902f529465338a530e922942533c7550e9e299a52aca6b14aa1d745344a3f8b56019a51bc4930de243c251ac3d508b60eca519c36d02f5026e9ec815b004a026a46cc72711b2184c1f6858109da1184a1d43ef8926103c1f74a25893e4bfa049c407012646749864a1f8a1a124c8cc4a1d895603e2503c50d092649724b8c657041e22041a249678cda09ea4b1c4552629257e1108fdf10da21d43d490431fda000493a491f807630ea45ec21b1e09229e7b8920e8d1b08843468e8890bb11ac1e84763882e129c1fe468d8d1a08642be8e708d1b087410c82150d1a3a143b191bd1d051d8e98e8e708eb31d8c512875914391d8e3aa8763143d1a365d48e711cfe2eac34648358a3e3dc4216482d884e1a4240fc493205a1bc428787efa36621c2196c2510c9221b443a8777001620ec1968837114209dc3ac92848e8b19248c240c38186038a352c3e326351a8e1cc87888d23133426384d121051a3685a91a328d1050e80081431f951a0e22e90a08c130f7c1db409da1460272302c28f06ba1fbc300460386ee4132300c69d063e0a922f9c6a326750aa635282a8898711348bb44778df6507a221c45520650f063369310869b40049d68fca869711941f683e90a260d2c42b84ed0c061824919918d07810d2e23283e9103e20d43004345868a013c02693de868b019403381ff1fa90c5620384051a290ade0548c08853717042098344853308140e94297978a2bdc02ec297179e51bc02e4297807604fc1f09311076a04fc34182c3056e1a4c10786a108bd09f6113920484f70f7c7f5405d853a01720ecc2a3120901760ec805d16960f7c0ec805d027e2d2c7f5827b13ee2d44348868d05860b0434982c526224c642228b4708ee2d642cb87450a822ce40bd831504f909ee0ec805d04f60ed401d8ae084fb119451a8a370c0a28ca13dc6930d06117a02ec6830d2600fc589827b179e021c13e805d099a117a02ec13f05860b14222844307c2106c02e427d87be0ed213dc13f26222f3a0ecc6830d2602d40ec8b3f1d2e247c5e541d9905a09f40ec94df016a06242e9868d0d06400481588bd010e1c841a5863b05360a0413d868517aa02d445e818905320a5c5d88bc917c22f6415186fb155a143454081a1151d0d2e34686830312174c3908bd5176204fc14b8bc905461bec548429b831202d431d864517c2229c5f2427d877a02d416182c5167e2c4c02e83e329a107662ad8b3e83a31bc4789413f84fa2e340e8813f17b6086c5d841d1971a04fc1a5813f042a0b0c16082b705360b1414b81d10b560d340ec41d1827e085416182c1056e0a6c162829703a20d3601e9482869708845ed427d978a04fc06f827d176204fc0c48227167d09f609f821528be2bda09fc189027e258c336895f0cd60b0434685f30e7e130c13e8bcf28de2c1c5f283ad0fea2f5405a85c128de3a5c527827f15c22bc458d885d15cd09fe212853702ce41ba13ec13f12c619ac2e980770be61a44346868305320a5c21091db04fe09f42e88967069a0d2c81e871892cf174c346868305320a5c38d89668987130c09f4967947e2f224b1c13f0cda2f3c09f829d12c6259c59f80b51d2e1a0c349891f87aa247a4b3c2c3058a01745898ae092c704fc4b1829d29bd258e01b80b512ce16a491783b492bf17cc5f0495984ca1a124abc51126bd095646c9397287d04fe16185f3027e09541608265140e2bda432c3df23f11d4e4ac895f0ea6258a09fc25507be04fa421c2770e9e228209fc5f305820b0c135813f12ad1d36121893c827f04fc5e246d384a2104c89e435f8e921d3453c42558586095415b85ab0b6221fc98d821284ab17cc5e7825517c2062405a83e3263e20c43858842801710142e0886d1076183443a832d0f5209444508fed012e09dc96c835f0016139c3fd86d324fd210e16182c1056e0b14a6889e129051b3620285c10c1a1ea412888a11fda025c13b92d90d9a0d7c00584e70ff649fa2b3d2870aa22194421856684ab17cc5e78255164e25c40c48af129162b824b8c0b50312174c4b84e5f8092397aa68d22f26e5533628f9284a4ef0f4c80149679096259a917c6830d26212c22f51cd8eee47324bad0ed21220f8493b49678d061a4c4b345f38be62bda4b8ce971f9640044ba897092f300c48c245f38be6082412a45f38ca619543268657245e17ca4b8c13704810c3e4b8830f12f148be0c4922f179d532e74e920ea45f02d4425868d0d061c6405a8be517aa1bc44a68241141304dc7e545f3a3be))) (q (q (ReplayFast.packedGroup 6 0xdcc22d802b20fe1a544768acc8e3741647434691985a006c043805323ee109c12e8aad0cae01d424f8b1b02e2385c841869103fa498c1458579238e1c6a389c6bf286907de12e8427110602d43898231185a014c04f8aad0cae10ac0fb4713a53230b234fc231246d18be2e38663084e18bc913858b041917de20091fc8723127c8e24295847e17da149c6490c863ada0edc12903b508362e3842700ee0e4438941f7a38e0a2c10681fd224a1cd42a4869e83170a4c14a8792830f1ac40fb41838f724e8a0c0c1810316061c0c189b081e31ab40784bb387b64a7c9a6856b0b3e2b6ca06488f892e223a1f5c6fb07d52a7615193a3270d0f9e94683e7240d2a5e22a9288923b1bc432289a308aa24742ef83e907da10cc75284b6923b21c43bb8ff1106e247425b49a38c8a498c2af93d528950b8654e8a9908fe2a5a0f0c74f0eaa268a060c0c11b76452c8768ec70202116450340c18a462ecc0249365012620c441788331072053c83d87b70f52206441f905f01ae046c22c84bf141a0f14247819b03c20b8430280bb8182001405d4d2b8092103481b800521ed34768c594a6987709144e24c098062042c04146fd863e1bf25f2c0f9021522f608592648fab089445e432d8b820cb42ee43698d2e0da2359c401112e3d2a1b4c2e10d660da497d4799857a1f5237ec69d0c021e6437e4be1826202125edd2ed0a912f663f585bc874b0afc16583a4949b4afc782431986b20c624eccf1d1ad227645264bd58d761af43c44bcb9e1209446e947d9806a1f6230ec3f70c39187e1bc861e8fc3069c3f0430182760c02512c535144919be20d866e979351bc65b447d881211f2495c03112552ec620b908c8ee3106c8f7456b87c215aa1b7c36f0ee12ea603a86288c2318ec3084803862e200a5d2c78f29812e8e20690c88e83107c3a04b9f8062502a5cdc63b25b51f6611187d8972700c49fd4783a8c21e0a5c8c3e327e92e3e08d906896c314d45b04a4f806642ca495c22928511eee0818d2a85cf0eb49e542b1949e24aa0f8c2d703e107de17382aa83e707dc15881f286f70dec3dd460185aa18025c6c6490ee92d8e24b90dc8c0f1ea440c860683cb07942cb4b598d620ab25a8c52705b92d2e0f680d300c52ce609b80869637109403b8a6b895246fa52ec2bd2081295e01d84a710fe4fc41da4a55a09648ca529ca5914ae11fc52e416382c640c2528c497021e4292083c517020d2926463919d24a5290610785ba93cb4dcc80184550abe4f9c25e46d38c7a0884369825100023fda4d2cfd71161267e2008489255210ba4cdc3d5205116260c7907b0a4a1bc4a198ffe856715442398829056616224bfc63d0016507a455c079009a4eca3f0c4cd0a9d0db61b6836b211107c634e81bf054a1f840f8488189a20eaa140c1a51ed509be1768281074907d60ef81f483e309bc0f84873893e135a3bac7a701011d76a0b91d68ea32e24a5f90fc83d718ac0f5863086b700cc92142dd880e22ac21941dd86b6077416e910e8ce7171c326862a8ad3197c8d345658aca19cc2b4474b842a42b4314c5af28e23542312c31713c916bea3884e28ad700ec1da436581520d922aaca5114a913ee1f8843e89771494a65902c87d7125c08a822527ce12ea1c8d34b11390dde11c85fc86ab08e4a2b43438a3e101c19e417d880e2902085c10b02fa31e2180c54325ed05f60be810b068638ba0d9c301069d05f6091810b022e3854529855528de06cc831817d171e2d8c5c98d1d20b214dc5cd417d82161554080812314a609b414b837702f906ce091810b1c5605f4091810b022e38545298555020209b414b81b30eea51bc1cb83550d7a2e945b1852b133e14dc2658b9b261e41645c943558aaa09b414b817d14a604041aa43779c560d5601d83e30ef6132c1da41b38a8606cc38883a3035e03741aa8377288d0d565c78873267105f608081230216045c70a8a530aaa09b414b839106aa150c0d781b328de0fd40be944686ab040408581171c2a294c2aa946f06aa36941fa8e6920b24fdc72a43558202048c08581171c2a294c2aa826d052e0e44018835507d50e46136839707222e3c6cc803b07ea07ec78d83d720b239221aac1010246042c08b8e150aaa09b414b80310d7614ac1aa84fb00760f8c4b8435585d608541aa8e2a89f751bc58d833c87d70fac27d946f163614ac2b5853725fa083c7df82850c6e085452044fb8a5615ac29b820f0cae0a2c44084fb0c4a18a42d7456b933a266c3ae897e87d7261c3a88657130e0fac29b856b1e362694725456b930e0fac29b85090e9651bc107856b163610cc418870b00fe08545358a489637101c2028da28ad72c6c4d28b9b0ad52c6e5d1856b80760f8c0fd45558ad6438c529811702163854018812302022c6c2aa85090a6e0f8c904931b0abe2ce47368e651c4a192c2018b3fa3da439a59cc649044249d446f91cd0f4915562aa8b389637150c58d8b3983123c745cf877a9637150c2aac649044249d43d28777230a155490483f90abe4d5426b45559c922e445c9877a87f34c3c22d845d269e01441eb803b07e20fe42518ad7200e155434a4b138806146446f4a918c9208848c148dfa4ea0bec907477b80760f8c90483b50ada15e422d880b259e135a067c03b07c6033a2b5c10b1c510d0e0928a910216) (ReplayFast.packedGroup 6 0x20bc83d87b70fae1ea48b3814907c648249b9855f08aa38d408d899d09723c74248813101f203ec5ee80b11c630c0c4764b219dba0e224b7c831107241ec3db905f097e02ec18f819a913f02740fb80f50a4e10ac6ec875b87c600dc025898b0a9205bc44f409d83ee03d404e8f3b1d8a48242af80b516421d6c31b864512dd2f5e7e580752026030c7e1914492df0f8c9b9845517ae3c2c79f820f26723f2c800806b009a013c080823101a6401478c828b0546092c05d94bf14191d6e904855f164248242af83e31e16083c800806b04621d6c78c832f05463cfc335896e96430124324821b28d62f4c79c832d1e7a4d94418882f031e1ea42ee8b890b7e404c7184a9d8ca62c824cec035042e2a7204ec1f701ea02d44ce809c986700549c3499d87c648244ce8dd528de4f8c5f5863b018a3d8a4ced20907c619249f18dd4813b00dc05a842b18663814a37804b1ec20f8c90480c5013a40e47d784250b5615243218fa90a3626620fbc0f5197a07dc6508cc1133a3ae407a8527080232dc11286fb0242491434c883108aa40cc5bf50118df600fc9b983b7200f11542af87ed29353ae60988fca933b01242ea8c789173124c8b794668f7f149c22c80d711721efc05d41f781ea32f42938401075a26740fb8b9b250a20c40c78ca11d72401c6338c5f293e31a423bc22508ed401e21580ab19693ae610d8c6501ea149c9428831031e50742af92630b8210041d68b9b0bfe01d463c8eb9084a12ac073867f29713ae607a8527075a10ac65f92350a92119490041f781ea328475c8cc30a4e32d46328af9200207dc10a891d19893ae632480f50a4e330c10d891d198a194c07080d71221267607a8cbd0a4e10ac6578c7116463ae466780ab200233fc11881f71e3a34042a7867d0dea267275cc0f50a4e10042178831106620e483d87b7107e417c75c4ff784ba2ab47e58101254a0a2a54ec11915393fae21192291c2d25b6281896d09f902b6463825101593f6e1c093be9faf02ac67f4085a1c602127dfc339050d021604284c918990ca615083289d2b20e482f939c810b3a540428fbda1c63132042d0e301093dae15184591d453ae608d845901ae429405d8699091e14a424a82a303892f8615180ba810b2f8407a8401232a20c43db907b0a4e00fc2ba83bb08aa4e8475c8085026231e275cccb702420a8c751c0d701752f8665180f50802465441c905f106241ec293803f0aea0eec22a93a118ee4f245f08ca49d2b438c65e4e81806a0e2a364c3810d911c263849024818b00dc0624e7f84964daa738c0732301392667a8643199528862038a208bfb08cc2fe40f581ea3a022fac7170be92b3618184e88d1b1b8c28345d98c6e2eaa07acc8f0d4a1a345668c8f0bb203d238dc5130679176632b946f21c617640188da90e362eae211840100fe0cf43ce85091401075e1f1820f007615ec0ea928903ae08ac8534acd991e0f8c07a931b159a0f8c87185d91ce2473c43f87a50abe1ddca0e8e8a8b731afc35d85b8956b05241258fbc8d1b39f45d583e326362eac1f190e3007603d43468e7f01ea1a3455a84011cee00cc8c2833d0c96147c2898eb91d623acc64fcb6107692eae07a8ab5193e2eac64d4c9f8aea00c432685c70d1a10048c2833d0c96392485c8c9e9b3336649b082090af601348ba9256956b03d455a8ea31ed63a5452786a51ce53dae55a8bab01e93a8e5d58c909cff19244bc4ab581ea2b342008c91193a1a343218a2085d300ec1f1857b041236649b08ab50046495c17480c29b330f8c7ed4bab8c921a344bc433589560cd450e40f581ea34a25d1d29528f10a56326889d26960a52557cfcb0202400410a820f07c64dcc035845501a602ec3de87b90eee2124965482d8a9e13fa07ac0f5105a20968fb855b191e39fc73882a3104920b607a8c8f159a174c7a5482587c6180c3e3c2ad12d10a9e3219342839f487486040f5991e03d480082310ab639fc73882a3041e0f8c03582a712d103d6740900101ea323c3e3823d1b32073c73e47c78f8e40047528c8e8f8f438c64746dd826602c436e460388ba15e493144cf855a290a229c5bf0bb9073e7428e89039e3854098808b042a2eac3248407016a48241c4855f0ada15e425d8e8d0ca60124203843123aa20bc12587a91032459c1e281490b0203e407d862d016240420e7d37b039e086c73841cf892e192420392090abe12ec746865300920eb42038071086220c441788250f5216fc8608ba31d0d0736418907b14a103d607a8da882ef1ea4417933681eb52bc6cc8c8f01ea400405a858b069a27547e5813d22b2109c8b1804b23c642f404f803f00ea39f45d58e89105a19249318571039a073c4059045005a180c03183fd261205dc22982f51ed6186c27e93b5099e2abc74640f59b32323c85e81491f9600fc07a9345026238547408e7d1d0a3a24200864920a61f1c96940f59b32323c800932f01ea3a922c5d159084e458c85e807512fa05dc168858a81eb42f444e80f521d9392628f8c969b3336647518c8f1d02174c7248f4ba6f60d32724ce7d1f9640042e98e8b1c9204c4752d37b0481392632483ad1c2a4ca47424d99991e2b368718e888e6b468c36bc65f217119ce42487b90175162e2e3889d0c9a109c03a897d041a4d2c2c585f521721b5c33943738e06)) (q (ReplayFast.packedGroup 6 0x3d41438181007e10ac07082dd01ae32d405586030d3e07660ec8c6886773c140ecc2ad03b10b7629692851072417c41887b7031e086c7ef941f0abe1bac9318455006a035c87e899f08c211949e48c65196e04f463c8cbf094a10940b591790d1a4e6215dc52d1039060614385c10c7603d401f818124120f8c2af93e30a5a035c942881d106220e410a818f20be022c91b85db020248446df41818b820eb42158c6301c214b405580d7250a328c417883920be0aec63b93eb02062de47ed8cad033632941be8387027a060429a8cb2857714b49428837118220c40c785c10c7604cc252912325aa231410a8455283e267c375846509ae32b429a842502d632cc73f80a2850f03d414382bb05ba05b48ac8e3686530c0c120416d82da4d9216ec82326ca33ec418882f093e1edc3d48b8922ce32240a481331d7203e466c82bf814a035ca4442bba6ca00fc41787a917124534713428781ea174c661828707c614b4081937313161334491428783ee45646d141f7a8de0d32049c17103f9024604280f5012602440fb8cc122b238d401a80d707c652ec3a842359e3a0ab408c89fa83ef14b465783e303ed0246042809301ea08d48dc90e3007e3dd4043914d020232dc65a8c7907020242137c643118e467483a4235a1c6330a0b6d19d1711024e07a809302da31c41f1852d03ef4dcc51490ec82db10ac0b6946f1fad05b60b69000838314b4667864307023a5421b416d848204f48768cc08127024c0e0900121c61c3405a865f02da05120e0d0e30381079e3648f13070a3c120e0d001046a08f41d380f5085614b40f3854d04de07047898f0503ee33320e0c23d0c861b2454c8aa50bde16c43018aa314720ab40e08a8284df340c67d8cd903ef0e142ba846504de498a0f3c0b502da07dc632416d846a05b2083c03700ea4584212804b210e09940f182bb03ce030c03140f78aea179c07b40938126197c38680b5018208d411e857524c605148d183a517a903062ba8568812703d405a842b02ee030411a823d074e041c0fb80930a9a438c6598ca3195a15d4931838708ca09be91a8a9e83ef01d44c041078bd6438c57a8a26818302d421580c10a9a15d40834177a1c6318a060c49f00ea42b42128af501820ff2083c03f1eea498c04592d520e6131c2f48bb71782041c5c3416d8bce17ac93180f7a3460afc167821312a103062ba8a26813b360c13740938a62146c77f408581ea10ac042809d03ee030416e832901261524293882318ae0f8c4c5409380921754049847702ee092c21184ab0b221ccc04680b50cae313401d820f07c6518444182870c5a091c0f49209076a0e64455859b11da2c843c4845102da0d2419d80f68b2310ac2a792e1266d05de0bb8a0c850f083c32b82870c5a0e7c1c9859103d222ac16944778856195c41193371a4620bc21187a91032435c50683c507ee092c2c08897221218b2049c42b00921754293824309c6346c4a393370a92153c4338092865303d406082dd010a02746988527189a23941368d53250a20c40c784770651239612184e307c6250a433c82f0e66052421184ab1032492428341f7810a02740fb8d068eb7194c4c743298802465441c905f106620fc418907b0a4e046c06b84590f7e4cd40cd848f22ae0ca20fbc75b010a02740fb946f1a8907de3ad946f07c603d416e85270182021404e8a9d03ee03d41f185270802483c418946f0856138c12188670a92353c4728d5309260b9a433c5270802483c41b887d0c92012ca378425095605ac4b9824b22a6354c40e93c510ce157c2c087252512130c2834a9d8a4e51bc1f18a9d03ef192421584e303ed2a7620083ad1aa62e6c68d491da512046c88f489f814a2e3a3adc085013a313216ec085013a35320fbc24314b24f0452d40c1810a354404ec0f503ee027416e875b0182247444f496ba8ca1e0a48ed20907c64dcc48e84550abe012429380b512d6527c0988bc701160e2410a881d02363c448998edd1e1925ae90483e326e611542bc855f0092149c01b842b265a083c99c8fe31f964004035804d055a040410a9133103a2a7432b8bd71e3615244b54a9d955e3c7a48ec4550abe149c2008b4a913f48242af8325028638a419280490a4e10044698649241e086ca358831105e24740c787a90bba28342df824b1c7238dc54e8e3281830c940608e1c8eb70b7404e81f70eb6227a4cec13121d91d6e07a8527080210ac1f192090eb64dcc4ce8bdd1b9a527c6e78aaf8df60a8c5574bdd88aa157c2938b4b8c92483c10d883102364c8a4cec3e326e61154200899d028637324cec527241e20c483d93a11b29227e07a852708561d6c6dd46c78d8e030a305c0370096421c823824b029209d45a5819285bb02740fb80f5113e3b2416e80f5104603d4192899d016a3ce40bb85ff241215e42b683e322ce28340a4824b1e1e083c99c949f1d9a013c5ee8f1d055a50642cb82a311c2182a79cc325133a0f8c9b9920900923d1c7a084ab1dbb2c840a48092964315b405a842b2026108c2e78fe501e2442a4cec1431c890b7605a82dd10460f8c904899d26e6192c31b8edd02ee15e405a9167141a05241258b211e724fbc61c4f39829202d47a08423221a3d2422691389dbb234c7a3499d8a4e4dcc22a8e35171244c49d042dd8a4e100496082dd1062) (q (ReplayFast.packedGroup 6 0x100407a857b26f6425c22a81c5009210dc29385d5232a20c4417907b0f52526c506824b04de234c526822d040a41ac65b8101293e513c8ab8e3884df4dec16841c58af6425c22a937b080203d40e28527232a20c483d949b257e31a20e2d37b18d906060628085038a354407a833f04de06041738d5284df3614687826f1ab90b9e4698d44838b4dec0448cc0818b021420080f5018a0714173852708fa1254942883120f6353c2bd8c4d07c6247224ac5271b12316c2bd849307c651bc9448d6308aa046c453447d81ea0b9c2938085018a0714194842b1aa242d491a92ac8653361c8718c5685bb0b746c642e7810a03146a681c581ea0ca40e281bd08b2074a0e2c3290ab6071407a852708020eb4215937b0af6152484b9195246a20c441c907b20be0b9c67c8ccf08ca190c1a588f3143d0b9e2bd909708aa149c9d0937b21d6040450384b9199a32149e482e6838b0ca407a852726f615ec67d909708ca071221bd37b19790ca621580f526f615ec84b937d0a9233c491a846501c2035c4ee42e78262335a062c0f5086e0ca404280c508020eb46a98b9b01ea10aca51857b241210941734437810a03146a64329810a03146a6804101ea149c0de842b0af60ca46c68c5901560f8c02582091ac24a2403492ef08aa034c4188839023641ec3db905f0a52066c25c84bf0176125437e43298a4e1094200842b21c642d462d845501564654418907b27420b9e6108c48846b51bc67a40c5818a03d40de84010af64dec84b84550a5a10bc418883310721edc41f905f046a074e2968401085e20c483d949b106620fc08d80d722ae074c3df42d199122e6466c42358a5a425c22a855b037a332c06b93c9091e335495e810103364ec405d41d38fe2123a062c0f50a5a10042bd855b26f6414484b8455018a33cc67f9195106241ec9d08c871732070478e40c588aa109405a842b047643ac08080c50d321bac992927125d2172c32f85b10a9e074c70b861d0d624dda062c52d037a39246658437106220cc41c87b7107e417c06b93c90176123c9d8819a810b03d42968401010a024406282e7085e20cc41f882f10320ca4168847d00760f8c1da8455046a208c1e2858101ae123c36184e90cae2902274c42b1abe262c324875b0a9908d629682351a210b4607a852d080210bc41787a9093e108c626803b07c60ed41688b3328ba3f92168c0b5117e2e9a0b9c2d1059605cc7f24329810a024406280b500ee109c626803b07c648241da856d0af22d0453342e7816a0b9c194847d21c6344c4118d8688fb315c4118c4688ef208c69e43299aa2438c06b897d01c222b2173cd51052b109c2e3864d0c5e22749138295269617d2062c0c501ea02140488d530c761004296842f106e21f42e0860d106620fc41788190f5220c40c783ad1a620ca4038804910462e2492383c505ce118c2c18c4d0b8218ec29684b300760f8c90483b50abe11542ed86cf104e00d406b818b091e1a5c33c432981ea14b4215832908ee02ac6238d1100760f8c232847c88ef03d429684771496313c01d83e308fb07141da447781ea14b410d833b903a157c9048c4c8653341c31d852d0ba610aca5183292412038406b890f122214d433843298abe18a440e40c58122031216ed0e318b50afe6898181a1c6311a062cfbd1aa1024e01d83e30769024604280f50122024c062818110464d94418882f0f6e1ea45c4916702920afc8ac8e32857f32140998eb90e3e0afc78d41d98dd20ca496a418190464d9441787a91712388c09990ed195903160c085d3012603140ec81f701ea14b4200842f10621edc1f1937308aa08d401a80d721fa45646cf41d9830203d42968401085e20bc41580c501260b74637847d18be3ae40ec41c588aa071216ec52d080210bc417882b103200fc2158603197e1194869847d008630b407080d7133e11541dd93730b520b7463d833b27fe472216ec6491221031604980f5016a14b465083e326e61154062823588ca071606b899e818b371c5e080c48303024c03a80f5016a10ac0c081c510460b7461c860319f20f8c90493730ada115422d803501ae202c34a875120fe39941fe8133046a1dec96783030a9a1cbc27441c585ba208c77d418181ea024c16e81c508ee0604a378c87266233e20e2c60301ea14b405a842b1c162e04638846507c648249b9856d2662035c22d92351b421a5455c89d702661b2c2a684cb141645d4a328a110e8e2af45438abb0232071223bc34d05bb171c3268575028a498c2688fca812701d407a80b5093e108c04982dd0b2200fc23b869f26ca20bc3d48819112e2e248b392470a6a05242308fe50a0e1a0c470939b09f232dc64582250de6268a2c8c0b508ee13e465042dd816a11dc27c807512fa3302049c0f5016a024c23b803f05ba1a7c0ec84f987c6195c107946117e90766070860301ae076216ecfcb04ba2ab401f842300ea25f432b86910a6a133427c83bb0b3a4dca049c401016a11dc296842f1072417c049946f05b9024e32b8c6315ea2ab47fb816f012511de03a897d06990b761f18b6917e90a1e2e390b88303448c6164091810a03d40488287030214b49b2882f0f522e2416e803f229a31e21d2c52d01be20720c0c28701ea060429682dda50a20c40c79001042a0b74a0e43859fbe0b762af92088303) (ReplayFast.packedGroup 6 0x438c548833d0a3e3812274c40123fa31b20ddc4010e3505868de8dc48167058c1de808509d20734030c42700ee00ec1f1804b1566413c07588c902c2027c03280670d0e1a2405981bb00c113a601e8d0689771914a3f43c78c964d5a13cc72f234107be11380330e89058e0f78279078e10041de90e300760f8c90483b50976062482c84e91eca058c27cc85501e913a601e91eb27e5058e211849f08b6058a25dc3e300760ed490483bd20b2123c25d84e3a93203d225dcbc508b60ef425d849f0846058e29b8e1711da1ce444c816309f912ee5e2856d0af201242008ed517da00cc11388ed10160cf4182942f0a12390c789812f0369123e324822112f10f1e13c81ef077a0214024803d21c600ec1f19209076a15e422d83c7031235845ab84bb091e0ca225dc03d077a13749f284650a2648d43258ab90a86363a1e3c3e300760ed422d92090af2438c01e9059078e2f145a18d5f091f4b0c5d4824311c50f1e1de80850c920f1c24f84230a6e1aca1e3c03d1a9d09e60e683c7091e328c01984bb199e193482c8278897708548d78f0e891f328c019822720b246142ec8ccc878f07340f7848f007a0f1c660448f8c92088488d8ca0878f171c32691af028a1c5c11f42b3807a34c20f7c48f056607bc024840121c612ec5e28beb1ec23b4c1138033239e1e743d48819012a459c125814920b250bc7af83c71e2512ee871803d156212ec77c9059006627a42ec8fa8897700f48718ab10c92446c76243c78846194c39988830c5a0bf42c083c70a0d123e8de82b288fb0864019864b0a4a05f223dc24314b50ace0f78049007a10041de808505662f146ae8b4321c600ec1f18d6120b2357c2119337106220bc0c787a9103202548b383c5049605242c08fc71aca3c4c322847b0c6a1cec1a2447b8b7e138c2ef42b3807a35340f782b308c700f48718d5088af01243d48819012a2ad48b343438a4a483c41884bb0b120cfe2af8a96856719242008431105e20641e286b7248e20dc4208831031e01248ea824f03de17fc01e851f1846118c698821b067e1bc42c484bb1ffe115c23d85c505661d94452872c867f192401e83e30eb6355217ec4a711da48220f7c1ef05fa0cfc6658ca3199e46bc019821506850cfe19f8cbc88a7100419e8bab248e1384678433f85fa4cdc418870b21ce328217ec1ef007a316401e85c70c9a05148d78c4f05fa192c2fc8c5c85fb00f42008431105e206486b84231846315a153c221171907be20081cd03de332c6518227006627a419e86370a1a09e65d58ccc83df088432489e91941073601e8c4c838b109c53440bda0b233e201ec0bd0d8a00f20e0cc070a6e057c36d80cd279906d638184d682db157c22941078aea31c2062c575199d02f603d83bd018a04ac01e4091854e33fa01ec1ef0ab600f47148107017a156c0bf807b077a0242083c03d039a041c09e90ed1969041e01e80bd266205b40bf81b5196a37340838f0c836b06d401e80bd266205fc05a81cd26f601d45808ccd174e15ec93141b5807a06d42e98241215a32d20b6c16d017906d605e817f00f60ef4042855b017a05fc1de807b010a06240e6808926f6070205ec3bd017a03d201ec1cd017a09e42008649086200f441c905f077a03d403d808525ae4dec0e28c7c807b09e432483bd017a03d4200843110621f040e6914f077a01ec042937b077a01ec04292d7007e02d403a81b5160600f478d41b5877a03d432481b4807b00f42bd8ba7077509e613c81ef01124dec64342df827a43b2150d061279109e605e83bd01ea07340f7808925ae3c7420080d70a5a497c7ed41c1a5ae3c7401f8075164607042bd933107762e9c67c41ef877a02f403d8090836b035c296907520c23f6a05ece970399006635b80350f2600640da82fd10d61f0c15081ef000e09e42af82df0776115405e42d19022402c44a422d907e123a0e6c07b077a031419f9001039a0b441168f0a85a307341688ec4867f0cfc9bd847c85a30cfc7e58137039a3c640de82a305a111f623e85d3092b09b414f447d867e073421bd0e31e750cfe65e81cd886e050c01f847d086e4a5c0e6833f1c6a156c70e8aaf1c5511f62648437886e07349bd8c788887149c07a42d1a4120f8c168443780f60ef4062829f21c60cfe0e68c7885d31abc93141cd880207348fe42d18af21f1a154c1cd08610a7e504932c853319ac8cf41cf8092073a101c4012101075687690ad0202085410141b9884629aa0dbc51f197900f620080f5007a4b5c2bd909708aa0b44116820520d60a640ea81b702020a7c15481b90b2e16d431b843110621edc75142d1a5ae03d404482d103823c72173c42526a10b46173931f196e32d408c82d085cf334466c83810c92046417342d187020b420e0c1c119fd0b9e83a82d19072417c2968f92818b021417480c483a7196c7e44181a1c609145c840c5810a031462680f5086e06042bd926308aa06f40e942039072417c41b88c1084e182a0e2c52d2791060607a81810a4e1004854857b26f6498c22a9195106241ec9d08c871732035c08d896f1e3906069bd90a919e5031604280f5018a06040e282d11a9a149c6a988d3250a20c4417907b0f5228341258c4d1a8a080c020857b07c60ee422a949b1a8e08aca27811b22ae3552168c2e9188d09be221949a838b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7cc29587df04ae2054157897a837741640dd849f0a6e2784101c4010f3a1c2c3d48897106230c4506842324f2092c65894471e0506ee65683e301ee25e431d8efc82c300641de80f5018206ec0b0946f0b0506ee0dd820308022bd46318cad0a6e46b41588043060a31da101c40128de083c1f193391b8e3b340218305180e364a0ddcca12672010c10140c1818200cc19d81bb069600cc1d182dc837746f41d183bd01ea00cc21890e3037510c603f879d0f52459c40c870b230a30c431b845319e90f0e0cd80d324350e8e113843719790d2e9b391ba8677030400c833b237a1f8a19dd1bd00660ef463690e307c638141138a4f05ba381c07b80f485130c5c34e879a818303041de84e284d31ce431840c1803200cc0608269020f438c9c68663080215dc03f833d23061e7428487a91032181c0839167248e13841448bab0a5633f2144c52b1a0509a6060801904d2089c66081bf841e00ec1f1893b00d60ed40df8d5712d109a60248033080201fc19e918303761e743d086370c0e1ea440c87b922ce491c2708269175633e4a17912f090233f418281ef190a3c6c252830084d3100467f8cfb0c8a44bc2408d03144a33640f7c2a3024602ea0ddc019041e00cc01e840100fe460c3ce86370f522834125828881ef195c1368297041e00eca3089708183006420080c101ee4e34a3780330aee0cf428481070a563312083c5750cc609b414b83a327021b5c3c791a281ef09b414b8033271a15d4871840115c615dc19e81bb0a5631bc0838c7481830064060946f04da0a5c07b81ef22fe30b4862804304062c7a0f7d46f080207bc5918cff0c7e34042a182b1190e09a467c8167251e010c182426988020eb4289834b288a10ba0f7d46f006610041138a4f067a2cac2848513056233ec6448167251e010c1e140f7a8de00cc20082692305030600c8c65018218dc1368297007a0ef4107803b07c64ce443f83b500da51844b8804f115215e42b68783051a202c2f98301048d030601984012306089c6ec40b38152073a00cc019016600f46a240b3803202cc06080f7237a3d8a07bc019016603046688ed9006600f420083bd21c60f8c9048f690af2089c42a833d037603d42958f671e2628947828249099d030607b80c1003246f46654177a3d24a0207bc0c1003203dc8de8ed281ef006406094ab0066438c01e84011ec2147c314833c818300640bb8ca302ee00641de80f701ea293c66780330aea0cec10a822301823c1478981ef0202347219dc03305b903de00c8177149e100466780330aea03dc8c1821504463c1409d81ee81ef15d45e286370c7e3c4c2b4938101ee1b5a0f7cbc528d217945e391a282ef00640bb8ebd077a07bc27142dd880247020f7c03303de089c1118f0502762f148718f6517de14dc3bd41ef80fe1e94385877721c648242af941d1eca437c6188de682ef137401d83bd07c60ed423292351311058e15194a0803300640b18219006605dc321918482ef00640b180b321ce1c2c4188219006600f420083bd02ee0a5487183e310fe15e40f781bb24f221547da8fbb01ea289412484cf1e390a5620083bd164e2cac3a28cff0aea461493c88550c6e340c07a8735270105de10c803308022a4419e851f19ea438c7d74163803202cc7658643250220bc3d488c71942058c0bb424f9942438c8de8ef8849b1bec32888da80330cec14a83bd010a02cc00c824d0c8600f452482bf02c63132126c21b263e20c40c7941d0abe48240e64019807a0b7401e8401075a192410d843118b620c441b882f107200ec0b19209031e1edc3eb88c10f52206468a855f078a491c038804914aa02542f184671b12093412786eb00320fd4054812f1a4d0cee14a83bd010a02cc01e8d4d007a100428f842f105e1ea419d82dd118e13e419482bf21be313227cc34b0b510cee10d851f007a0cec27c45a98802147c217882f075a4f0c10144f98c92147c01e8401077a316c01d83e3068613e468a804b21be362403284650192262227cc03d1b2229546c4853d13150a56059803d1a82190c5248d051896058e01d804b07c621fc51f898e820f1cd48c740b38166041c0b18401077a16a42da84f9178a00f42e58295199d172e0198401077a089c8c281bb067a1914666852d1e264f7407a45b58b5210041de85b50066018487180f50a5a0cf4217822710623d8438591ba8b6b00cc2008ccb0a3e0cf410a8227235e333a2d4cbc5176a46f47698ca30b3b00ec1f185ca82c7041c059816308020ef46de80330b3a06ec19e8c671bca14ac28f803b07c63c4c64f8de28b3b085411391af1bcd041e059810708020ef42ce8033043216d42d490e70e1620c410c8033007a10041de9185037649e4548833d150214b407a8295280233e22e5c42700ee0ed41db845d0ada299a2dac59d21ce1c2c4188219006610041de84a70b530cf4296806101e9129e20083bd230a06ec93c8a91067a18dc540851f0a5a33cc58b8cf119ee03d42e3889d028a501458d84a70e11167620083bd194213e603084f88b0746f465541078166058c20083bd0b06041c0bb803321ce08643858831037649e4548803b21c60f8c7098c9f1c1505de20081771b9216460188a90820f318c0198219230a18dc324864b18e2041c1438c748b07058401990e704321c2c41884e90802) (ReplayFast.packedGroup 6 0x416442a830519f603d46448a250381006605780ab013602340e68091053a00ac00c40af877a00640eb809101560594042809b009207342008cff18621c2c102857b20b2215418289e119f203d46438215219a301a055c1bb0156021404d81d7263e02ba055c0850122026c0eb81cd003206ec44280ab0f3a181c057d33719e902ae01891e500fa33cc67a930b0afa0e743328cf6810b026c04681cd01220a740eb8019077a02f405589d5015e22143228085039a1004057842f0a1202f444286450c6e006405589d501360234048829d0082075c3ce870b0f522064083824f141a0f1458f8cfd049616042bd856f0c5a09e41dd408591624e0c57c8cc501ea021463c40af803202ac05e8091013602340e6829d0057075c1de8831105e1c2c3d49167029222c44f0938301ea516463c8af923ea49f401580af03f102ae0eb81cd015610040dd842f0a12221431b809b03ae1e743858107049e4cdc67840bd8032024485781d71981024604881d7039a10042c88cb4812302f4060809b0092075c0e68019012200c40df88850c6e0ddc22b89e10f3a181c14a8cd0837f073401883bd0032075c2be90cb106220bc38587a91162278403e916701ea085422b810b029247d41bb85b1219902f60eb8cb508c6030400c89d503ae06240df88850c6e02f45808ccf0afa0b5c2e390be817b22140eb80190c9602f42be8357198902f604d81d71a020a3c05e41bf90621c2c06081d7039a006424783731981030606081d7080206ec442842f0a3e3922048c091199d030604d81d7018206ec4428649266e332a060c1cd03ae030422b81bb110a18dc04d8049080200c44f0930b21ea1e7440c933708a503060dd888503ae00642fb81f28157479465e409b83ae319404d81bf0156174c0e281d708020ef40fa842f263e494428980f5018233ea0fac0ab03ae0734418870b041a07140df88310e1607d40e6801904560e5c102857b051a433431b93d91179026e0eb809b18c908be2898c6e813706fc0e2801900ee109c04d8831110a18dc1368297008208142bd895114d1026e0e28019037e02ac0eb81cd077a1c2c04d820da8b2278204dc26d04ba43cc07a809f01361c2c14b822b22fa4e0c57441bf8156075c20081bb085e4c7c10681bf0a3e33d2106c1d709d106fe0dd8401085e0714136829703ae0ef428f8b17218a494407a41bb83ae32f4418870b041902ae0eb8019038a02ac660816593aa09b414b857d05ae08bc10286630df241e2055c1c503ae10040558831085e059428f8cf282cb100421781c503ae00640dd8c6d02ca06fa0ddc019038a10040eb83bd232a03d40b284e88157075c0e6870b0156479c67940ab8032075c21590af041a06ec6368165015508368f281cc838b006402081d708020d543858831110a10bc0e283550e1620c400c804103ae06242538239094e00640e681d708fe115c0c483550e1620c44428637080215f485a820d1602468c93c8436841b00640eb857d039a1c2c41888850c6e494c325820d00620a52106c2870ade31d4597820c894f07340eb847f08ae0d543858831110a13846658c6d1c9200c425344e18802480c1aa447f88020d543858831085e221400c804103ae11fc0e2d31f0c9233445808c67052e01dc28f81c5199511fe1aa870b1062221431b80190082075c0c485f703e60ddc11ccc711646333c03b9253038a33fa0f9c1f3047233ca1bbc57d06ed07ce679847f1c9215f40f9435586aa07344f081d7039a133e1108cb486ab07340eb8355091f278422bc48f19690d560eb8cc108ae07d40c481d7039a006411c857d219647940858cbd13aa0b5c1bb83550b6243349ec8ae283eb07341de81f4891f087465b41bf88560ef407a80ab0a3614c40df8cf488ff332c3258cf688cf01e425283fc88af44740e643f787ee115a231c48f039911860948f04886f42e478944318af6082474d81808643176c190939c86ef1c5c1bb402b894a0104115813528a61c7c07d8571005602c4181857e874701dc02081c48723108c24f83910a6a1c44360908286e7171c38b82390afa17ea1abc64f050d0d2e24b93da839b07340ebc6a50031009e99c83e3004e075c036433b825a0c0c07d42dd87c6500a16bc45b21690ace32f92708563115474042af98b651bc68a428f902e0e440a48461205e459a0e0c12f0381093e20087ab103620c47f74235996251bc6e5420390621c2c5b741f5916203d20f9c64f24cd06fe67b938519e106ee11a8e0682c302a408680be820f108c50040c1893e01dc8bf842502de22ec13f83fd20e21b7c8d540858a8604bc25291cb09ae0c041b9403d8a8e266200cc01901820aca00cc0c1007a313400c80c108c50066060803d189a0f8c1de80c1010a006403680dd041e24ec1368297007a00ec99c80f710fe06fc1da804f0abe15b480a89a70b2e25a44c4898d051e0b5c35c846703be07d43ee87f906ae07ec35d8b5d132211fc40e40c1a93203040b08107049e00641de80f520b2041c0dd8583041e0f8c1018ecd00da08a452b81f30346069c5f28922840741640dd83e314ae2784200870b234a080a0ddd1bd1ded041e82c83bd01ea00640dd8257093e14dc1018031020e01f4657812303e5095e65690e31df506ee82c8019077a03d40dd82291d8e14dc65081f384da083c1f1893b1316)) (q (ReplayFast.packedGroup 6 0xcb40cc836707aa4dcc2d881d70c8633fa0ebc3d526e633cc22a81d68c23035c64d427989d209e22c5c3010a3700cc0c18f1c856b09445394279856a0cb428d8c5903320cb41b3864319fe16c47e2857b04f232ba28dc1990a260d9a0e3c1c701ae4ef2196c19906ce1844196858b0c4a0b7c42580f50c9248c441c905f0032146c30546258b1618441b381990c4a3f2a316c67b298d189608084030032144c907883120f6524a308c4e90659182e9e48f14865b0cb40cc857d803232e20ebd01d03ad0cb62c594bd069a0cb2273c8a109ce456a196c57d297a162c0cc836707aa400c9b9855f08aa16c43248513065a075c080808b042a2074661432d8c9237545e994b3065a3cf22bec57d0b15181e2898b3e8c0b288c3a0458b83320d9c2c585910bf300646a442038406483a2c8c4030b21096e375825a8333066479942fd8ae60d3a0edc1292522076a0aec15d05fe0bf22fbc24311cd0a066c18280836b150c1e281b511d917d6a5e83d5256517a62668fca8b8f124c28586fb096d16ce08c925a8333066465d44f38dd64dba245c5430066157c2b6857910160c0478b8249055a0a8c0c187d906b6291c007942d0f3907962d981e50b79104606b890c833313a40cc41d9a6a602ea0ccc5e90b2e0f8c2f4937308aa0d9c0ff81991ba617d479141998bd20d9c2e381ff07c64dcc91a863d20064dec01d81d90bf23c8c2f485f707c64dcc22a90030abe0d9c741841102a6459c3d587ad0f5e063c41f87d310ae119428b933f09e60fb424887250bc21bac28b911101ae04040cc848b09ae0df436187890a9917e62a48f771d4e119428b815301ae28c44ee818d82f606320ecc5790ada01d47018db116e62ddc6f78dfb0c0e380428b880b14ce102422d84ef07e623b46ce87030e5e07622fac04923123a0a2e3c3e30bd24dcc9bd8367246a17e42a485c70a162b1c0ff8605043617d2303c4651bdd17d680185f51ba518162328ee08beb157c74185f51e4507fe1f1900326f601d401d804b207201940ff82110ab2030a2fccf4b0bd117de10a821f28ee3c5a2fac04902a643ec3d587af031e215c990933e8b8f15242e345e987c64c6c2f441838246060a2f5d2e726bd17a61f185b527e517961f185ad281a4c3c56d943b0b3648222d6c5ad24111766a4b8f988bab525c6fd45cb8442352a2e3cea71eee145ca4340699aae061c03445b58436088469c4577807601441eb906324d62d321b3cf0d1e6215dc798858b06cd16c61ea858f083e488c4cd45af807e0f5457e900326e649642d4c56d01ce03c22cbd00114123a922c5c3d50c92263a247c837091e20ba2c1cc33291115fe12893c48afb10841ea8057079a1634a5e803f256515de00c8f8909d233e2247c97f118221f4247436780323c9a15ac3d5131d01661ea885b2052006c02c916d0769077e1ea93ec808b088431e85c104a2104c4af86d31fda2284463915b25b2183c0ef9287008a0d9c15a434b869644bc25e4571817e449c25e456f8442090c4a4456980620e2a14dc7b30535157639083ab136513e61e294d30842310a274d34f06364c3a271c11702363612270c10b1b0a043c69344a18a9a1282253cfe70e7a1b841fe447f906e20bc43e882b08fd0d861b092ee89430e9c0f38aa4847314ac01982388133104c0aa84f125ce02621b4d0db219d0bf609680fa8123024478341c195360704544428d851a2b6403c83fc83ef12a417e4181a6f606020b2c16503ed0c6625086dc86230c4418c42dd893e295a030c2dd00c103de1f180f681e31b0407843278eaa0da20f8c32703e1071620081c4891f18f4366447f881e2362231cbd529611186202861088af1e1c810401180e200420eec27303b9114e2e985ae886f0b5430243c587aa157218dc3b1123d0a6e038829a859f49a418d4263859e098a1ddc1a700d5098e16582630e250e7678d8f1703ae3db21bbc5250a323e021b9cad902290d7e6ac84611e9d07367a68d59039a3d3a1aac3551e290d5e4a5894d0e92253a1aacf07043a35221a9c99306a64504951435395862b043a48abe86a337847ac8d5b1c7e1044531433d803e4e92192c3bf1e2d0c7e3cc8bbe862f09cc48c41e1930e07844c28982862729ec1af8a7c861f1a2c238430594f24504569874f154d0b96360938a85af0b5c5478a9485af0b5c18f831715250b5e53f8311150507ae0f582630c6104568bd830f06220c7c4b241119e2e044408a8d78853b431c07c4295862627c431289e6851f0d4c1a882e520290a363738306847b08f48004287854624fa05ed0e3017a4cac65c4279880600cc10c833c84bb044c717425b86fa096a127c2a308b2035c87441f58f463fc43e9879d1056047c0a9841103ea4e2211cc21902f908ae08c9110841b148c102c0d7056d07e67a783251c7907d623c895683e70874a1241d78a1a124c7b8928a839b17b47a841c58806101c6f941c1863e2b120dfcf2f292e3cc20c1c2a306b61f640c187a083770c0c1a74197892e3672002c1cf116a001485b4115822a34820b2c037109601d402588cd0b15041e3e99110818300c496340af809202ba05ed0e3003232ea057d413218102ae01990f6813728ac611409180323c22042c38704ee445c0cb402b8a42484a00cc0af0156021404d804903ae073420083bd0032221498f86451a06) (ReplayFast.packedGroup 6 0x3b1422b83d707ba035222bc0d5072a191c1fd801905c63b8a1fdd0e70e1620c4323904887cf00641a184071a150f761108384872b0f8c2da80d50c8e11ea0d9c13b00760ed422d887f0ada1dec47692cf035606cc1a243858c8e06b46c084550f4a4a243bb855f20590d2e19f902c85cb1d1c33e8f1d003242544d042d9806250ba163d47b0c9634f46a0851904a211fc21941ad824a1bc46c08b930f460fb4a1e40d581aa13a40d6867a83e707cc7048da51bf2384c24b84590802192441a41f3880e00647c38e551f22147c22c834a835b1a440f990e303590ad600c8dd083e7438c0f942a588aa1a2212dc0431fd907ce0f980d50d222f1478982b50c6907ce06a869121be0a940c4801903e635cc6898d8f04b610741eb88e923be0b746c6900d058d07ce0f98f49056b10741eb8051079611b447482dd05ca403416c41f3803200ec7c88c0b03e6190c7c7842307c607dc806834483e700c400c90df1bea0b8c7c18a2503e63c72152c0d50d220a942fc8d55083a0f5c02883cb08da0b7417288e921be40348ef8385083a23a486f92eb07ae192415a8d52870b2cc416c434b892e229a152c0d50d22437c1528ddd0d220354152834b23be00c411090df25a2376a1b1c64905c50d2e00c864921be00c41718df1144a023c54842e388b2147c1f342d98b261fac7ea940c808b300c02242c7a5d60ad2152c2210c92288212ec21f0c9204a446d83e90ee9096e32191df1b1901160228f8481ab438c79b80d50d2206b6504853d109600dc1f1920926e61ab431680e708be0eac349834505920b1c1ca8ba481ab438c06a8f0882bf0e6c29e815682231bec1d684971ce21ff440d8845069503566a58f371e66044434890df035a03540af8dfb1c02289478b8123044202043d287771fbe157c9a7415f8d2204440d6841d0a7a057c12d810b070a1e945b7425b87360354110853d01021e943bb887d07f628947cc415f9e2e048c0d680d5044214f404087a50eee230443e815f0c7a094490588a104b609da0afc0810f421ee420e8f9902be397401880a907ae23a443f930f0b3e1154171940c82bf10740af812f2732238483240d5883a437c1ee8e0104ba049406a415782be04b40d740d59e2e0e6c31e90df16e22dd4110853d09ba05fc04087a50f3a1e843d187771fa61ee49058fdf0dd61bdc376879108ae367424b803108b202a48298ce7242602fc05c836305b2120406a8157075e1f2c3f988290ac20a9222bc4b3025a47cc5b684b487bb049412e8f1707361074110853d01021e943bb887d070a0f741fdd20b284222821eec22101021e8c7f887a10f72097478b839b0a7a397424b803108b202a425e80b90dd6034c3c885ad28190e1643e84ab02be140c39288a11e69097611081290df602043d287a30eee3fc460e825d1cba125c47b425d844204a404087a50eee307461387a31fe21bec028841d05ca14f4255815f23e64034281846d08b212f41f683dd0bc24a742af859317b21dac22b41ada1be09741c28f1707f606b45128dfa835b042c0d643fb8a7a4d1c255815f019a3cbc2fa84fe835b0e6c110853d0102093435d86791f32052424f85f509b604ec0d689a709fd0e161fd812321be380411080810f4a1ddc1c243fb82460884040879d0f52093420688c71f3230a461386a524120fde2458ef2849b1e743d487a510fa2304126425d83d6049429e90df07ee097431e8f3487ef0884040839b0d723cd212ec12d04ce3cd45e589f4849b3df45fc8bfb008907ae86f81699e2e04a411086af0101044e09480810f463fc43ce881911b609341f6912f03b50446348811102263e5c8ef88170292437c6ff8f7b16c2459c26d87ab1e2e0974018870b169d044e088869102260144399842321be00ec1eb88e9169a1654797816910fe07ac1da83fb0b9e52540784113a1be09740898dd284bb3abc085411384420fdc79141118d22477c7998eaf044204441cd8c010dd61afc12e8e4d092e044c0408f6f0f451afe86f8dd284bb0884757825d07ed044679184b31d5e044411090df1ba60fde399853d081a19e404081490f3a0fdc43d46bb84a2170431e8049118e4a843d58725031e2aac3c6432384a218f410e87ab0f62063c460920b064609da357c6af1e691ae63d2887d0eee1e74037920b0dd61e3439288a11bde2d8c6ce46b38d5e020218ec31d18391abe3ce87a90f4a1ddc60e8dff118e3dea34cc0191e551a46871864c8d1b00cc394468b880e3832344c55f03051a1e054810d21c119ee00c8f2c8cf345cc040466588ca13ba32fcf5b0cb700647a9465182623c12327c4e90c6919360cc8091812213a465a463f80323b3a17dd28505f6473a31ac0191e0d18c600c8d588c5f089ca4b462580323d3c22c81cc8beb0fc418043cf8d7e0f3a2f6c8c110fa1ea4022458b820e1eba162c0d711fd0b0e16282c32441139e4258d4a86cf013c3c1429b8536231a196c4e700210a4e099884b01960c0c8af806884f335cc6058f911dce202c2c541b587c6141422a80191f0617b46b94199836a0cb40cc81d780323ca20dac4e90369032e0998303273646dc1a780cb146506d613c803f065a06240cc836703ae0f5480193730ada16c42fa81b50a263f2c8a684cd02ea266449b8293029a41f20dac3d520064dcc22d8139164606d468041d784f2))) (q (q (ReplayFast.packedGroup 6 0x1f642381da8017002c022c039008a503406d807d0b324d3a03ec3d700a250ec261930e808b16ac9a7400b807218dc87183e300fa19c4089800b008a212c352887f13b6157c2f680191bea37dc685812328e5011601c807d21c619c4089800b0c6e023c2cb85ed21c608e46878d15057e147c60e8e9d085d002e3a383e321c600ec09f86370032011442586a510fe115c1da855f0af215b422a82790016257c0948f72801700646ba8b4500165072094c95f0b963ba2022c0190e8e18dc871808f07c600ec09f80451f964dec8019373174604042d585790b4e115431680e700d60eec1a28721034a1e2c39b8375022a0e72022c01908ae04a40228f7317e63db424792d2825300647c78d731f06094428f8360808b00640228d75168a35bc24794cc808b006412e84811f0a0114000808106463fb2089c3e300763c5c0948113086237ea089cf1721c604a46ff821f07c600e431b86fb02d23f2c4bb8101022505a687181291bfe3c5c03e8e01183a21b46f783ad0b82343403781eb041504a678b803921c601f431b808f07c604a442586a510fe276c1248579055a0a1c0188169041249d47bd4169a1c60f8c352887f109600e43388287027e05a479941958546119452241698abe257c61483f682533c5c01c90e300fa19c41f1803b027e18dc1df81291f9625dc9bd900326e6114c5d185ab0af2169c31680e700d60eec1a28721034a1e2c39b837505ae05a40ca8f7682d305a42858f9c832b3e6472b83651f2905a637d937f13c904a603e90e302523dec7bb81691ad904a603e90e31e2e04a46bf8d79063a35f2094cf170b1206547cb8fa302521aca0cac5891e2e05a460c8c151f32231c1758323010101f601c863721c6023c1f1865300fa065c0ca884b0d4a21fc4ed85ed0abe00e432990e30c6e00646fa8d0b086a37e20cad0e30cfa17b41f190e30c6e0b647e589772006040415485ab03e6065403583bb0a560e0c0d28aa885b3438c1f182391a1e345c15f851f043e10b41a58830847300646fa825d1be1065e03e80390ca618dc87183e30032065c42586a508ae08e47908f1d05b2359a11cc03b076a115443f855f109617e400c8343047210d637984348687172c7754197807218dc871808f0ca600641f181971e423c742958f6d251a0d0c06f8d66832f00e432990e30c6e00640cb8f2907c6438c10f859707cd065e00c8589032e0b8c7c141978032097416c8f8680fb00e4329863721c60f8c01d8f1700fa37fc70181970863212c352887f1a1a0ed46e182e580620a920cbc6f3043e0efc6fd83851a1a25dc089c19713c901f678b83e321c600ec01c807d10961a9443f83b513b609242af857908aa0ab40898287948634e2089c2ad0492276c78b86530c6e044c1438ef0822700c403f87a50eee178c37981831de901f603e80390ca6438c2cb90e31af210c42f3407d9e2e0efc01c865307c6438c2c4807d1efe3dec1c28f7680fb162404087a31fe218dc04780491e5e01ec78b863702260b94290845900f9076e46d83ed03b517b600c8dea855338141548da0877f04047e583be87cf00646bb83e71ae5179e78b84530cfa35f412486fb1299173e1758b6e8b9700c40c14401880248aa2dac0191ea63d3c94d8ece8b5b179c1fe459588061a2a2c4c21d0d4d15fe2e58f328af7099c1218a3c8ac30a8c09180b68a3b04bc735451980d63b349b645038b6a03546be44db8df61fbc28e437780323e1c7718377167d12d6203928b09260044417448b8c6e0b8a240cf8324ea01163ce87a90f4a21f44608bff008a3e0a23fc22105d601fa23ec09708f709446a94457a1163c741108d6688a7085c10f8ef085d71e942f6879c85cb02f43298fa4841309347bd40d58b6a0864778407d9e2e0c94a364039a1c600e201ec03121ce01f40928eec807313a4104865f09d203543a38039007a212c06a84530c9608241728d731dce14ac4cc8b3f0a6e4022172c01908a508e611c8ee6807b0bac06a84530c96082401e8a0905c900f606a84530c9608243a3845721be14ac01e4457803235cc6fa8ee708fa3e0a229c2091e6510d62f183fb90ea410c5b742eb81aa1d1c01c42c780323c9201cc3e3007108261f180d50e8e0b1c01cc2090af614142de82eb0be600e21cac22112910b1e14f82c71a8a03541ca82c707f621dc21a8dbd0062114ca174435a69e157c32291cf0f4a1c2c3bb883124e610d21fdc395058e18fc06a8395058e0f7601982270c8a00648e7870b285e20c46ef923321be3d421e3c033044e473c7fd91ec872b3c24163c0d5072a0f741e383fb10ee0f5c1fc934f261e1ab422d8457043645545d48b3b167a341409d915d0ef614dc1634457a69e157c8ef852b103a354a1fdc3dd0bf20e521e3c3dd072a03541fd8d3b08ae21dc1eb8d05080e0f1c41b887d23be3504163857f083a160494e4457803234da1fdc3dd072a03541fd88770436191c22b8d0f080e14ac2198831106e063c460887d23be36141288843283d115e1eb834323be0c521fdc21b07c60f741ca83e701a90d2e0c7834b0b110f9e01d80191ade2d1c5a487f507ce23246ba43dd872a035432382210bee0fec1ee8457269e157c8ef89e10f4a1ddca0e8eca88af14ac1f1801917762ee4110803b10fe0ed42af8031103a2c4c7748ba71dc90f7606a839507f6) (ReplayFast.packedGroup 6 0x464151852d05510a061ea90030abe08e401f869f05010aa64e884cd13550a066618ca1196e14b415442399d2e323a114c14b16f1071614b805b0389076e5d383b4838b0a5c0bb8cbd047207146328077272613e20e2cc4d0502071467f8405295907161408c4d297a0714661842b03b507166398c610a5a0712060c22901810a061408c6484730a5c0bb8cbd05f60f54660857529a623d43318a3508ba006c010820b049a08e2077c0a902aa03bc3e484f085f705dc65e82fb189a101c1858c9d1162045c3d1870b0fa620c425d8d0301c214b406b9335121e054c29a8cfa861752f431d8c8f0a5a00c420391b102fa045c1138c8c85f70a5c6268cc3297a170431d8af9194200c41e28227239e0bec46e817d0f42042c63c86eb0a121ee405484d309ae115409d80bf054632da17dc033044e05f446e850909e50ba62898cf085b30ab422e82e8857f3f7405d42a9844a2072146c2cb06150a1e14b805a85030f54387858d084201dc9c983c507fa496493488fb057a0c3c2e84279844e08a476f425d89e62372126c6c1079d08e63828368841715d4a6983d5028a4b1456b91a2832f0dc40cb417782ee32d2104c5590059080e21586370c8a19320bbc1770af907f600c8ce283e71c2c3e093af237507ae0b5889283b7528c64741cd82d6227c50e4177852e05dc02d8cc282ef073457281cd099205dc800821503d6101428f8433106241ec0ed8a5118f9076e418818f277633020bbc1cd0992076c25985ff07aa400c9b9856d02ed076e01f8087020232fc28681db03d718ec66041db880a10cc418907b23e232fa0e6d1bd1899071663882fb18c506fe401885e8373035c47e41b587aa534c2ba8b6d0b79065e18386e5051905de89f8fa082bf18ec0bb4129803e0eda02dc129083e0f5456b805a8253195c21183d51336163c56b846d08d6288c31587f70e7207f447685b680b7195c1ea805b0c09044e9d0912721f9036e6fb80bd1be902b61ea90030ada4dcc03a899b0b6206e4078409d823619cca4d406189264782022c04b013a0a0403140398c7a02b2005c039027e002c50490e307c6011401e86a510fe15e42b685a700fa19c406d8f1300c200640948f5280c300e40058045007a438c09f83e310fe15e42b685a700fa19c406d8f1300760ed422d811300c216ac09d8a091eb22fa47a684650a2a1dec28c835081b704fc1f1887f0ada00ec1da845b022601842bc85a700fa1a9409d90e3141218dc06d81c50032057c2fc8169967e080c773415f803214242958c130ef5044e09d849f07ea14dc2118e17259d036e7918a0901b6352a088cd570365036e0308dd321c61a945048503006201fc3ce87a922ce2f440a483e300760ed422d887f0ada15e409f880b0d2a0cec71781551e6101f61cd87110602150c3c586bd101500f601e8045001628242fc800b022200f603e803d008a18d203ecf09007b011401c803d09160b1a01ec0451e461a94871806f00fa437c1f1800b141200e428180db007a1e743d488c71e6a438c01e87a50eee002c50485031e5e00e432990e31e660f8c01d80390c6e044c2af83b908aa06b479b4113a05a3cda06dcdff1bf60734329815f1b0238046ce80d596c61e7203ec0450016282406a85f901aa002c03e83e30a0a11540228a09037e035400c80451e4e035403e804521c6002c5048591036903560058a091a96002c50490e302263c2203ec0450016282406d81690c6205a4871800b1412036c02280d5007201f431b801903e505a6022800b141200e431b80d51002036c3128019032e144c1718f8081b7011406a803900fa438c0058a0901b6356c6be8d6d1af235ec6868d7f075a124c14d40db8072438c06a807d008a01bc06d8f4d1eb63b447ab8f5d1eb217040198227262e485a03ec3e30076012c03e40dba1c6002c504850301aa011406d81db007a1e7472f816883b717546fe41698bb23e7a06dcf7b1dc237bc12690e681ab01140058a09007218dc03080d502d2076c06d8d5883b705a406a80390ca601141f190e3001628240f5416980c2011406a81c521c6002c50480390ca6076c0b4865e83b718dc0ed40d5801628246a590e301aa3d6c7688f570c5e3d620f9cd711ade342c6b984b51ae907ae00c8d731a6e086c1f341db86ee065c00c85250a1a3e320e6cdff1bf60e1470141bf803207320cbc019251a2cfc77141138afe06fa088ca091a95035605e807b01aa06fa005c03b0072002c02583e300fb019c2d59208801701140058f05007601f442583e30d4a48241da855f08aa044c00c8d590b963b3a03ec07d00163c1487183e30222065c9bd900326e62e8c2bc80e70e4216d2088d0e31bc23d5c7a68f5b1eba01c4024840d0b82076c6ad8fcb12ee04040888e3e83b7438c7ad85c1007218dc46d419780163c2420080390c6e00646ac835f06aa1dd203ec00b1e0a00ec05e807d10960f8c3529209076a157c22a81130cb600e432981699e2604a600c8d5907ba3b3a089cd5b0b963b4206dcd0914aa357a03ec0bd001600e41f186531e2619f406d901f00fa01d47e5900326e615e42d385ab08be01ac1dd844f034a1864182407d801600e431b865f00323d3c782801900fa356206dcf0507c600e431b8f571eb6148406d897726f6400c71f8ed10abe0faa06dc5211eb63c1401c86371ab6)) (q (ReplayFast.packedGroup 6 0x182a115c22902ee10ac010800b045603d20b4c229007a0d3411481770856008400580f503d61014904855f04723d4c6b9852d02d108e62158021001603d4a268d371ab2086c15d422f8c9a1d1c29884a08457493c6a4422982ee008402e803d00761a941f19209076a157c22a822901ea212c0368d570456302c6b98ee70366146a115c0210d4a212c904855f1a923f3c760422982ee3ca4010803d2412157c02e946f289a0e94010803b07c60ed422d84552412157c2b686a51a1634dc5a4852d006a035c14088ed103a07146b382151a3e4b3c09a8303051d07f69a7930f08b60f5c028824d11da1c0c01d86a500d215b422e839908c617949eb86a3099a0bf20ddc703073204d40dd41ed823208ac15181d8838b43f49a98228807b00640bb8f25003205dc795801902ee00f401081c528de07ac202842b0016110c94641eb8c8618ec0af8f52838b05dc01e842b004251bc00581ff1a9100f60bb82c70042438c01e415fa1c6008201ec17700323cac00c81771e5200640bb81c501ea0084215803d02be3f2c4bb8a090ab63b040808f151c5a1bec1518497006a02a422c857082bf00640bb81eb02be342a0f5c51f02ee071407a8021085600f4942882f0f5220c40c7863b080a008402e933907c6083c02180950496511c0f587f5287208542af82850b7222a20f5c019251a35da0ebcf15173238b20e2c1c502ee1a620e2c1c50c7605dc0eb41df86fa0e4c1cf83c2838b05dc0e284050a4e10cc418818f0032008480082152412157ca0e8f28838b05dc2028527251a17e20bbc4e9004102c605888ec82731c94566408f87ae400c18d937280fb107447481e900a200ec03c802d014a0f5c10784f711d501661eb8051083a0f2c235900327e24dca010c02102ee19242e9842b003204e40f5840700b22c1c585808f271e31ac03b81fd19ba2e9c0ef81c5192614b403e41df96162c1c1d1407d80b205dc03e8019160e07ac9c7842b004219242e9808f080e31ac03b813903fa33741c88ce519260e1c03d826d07fe127c1108ca704860f1c1ca89410dd618641b683a905e20d5a02cc139045e01640f681eb045e101c09c81df18c907b611c8365047207ac20381ed045e04e405a807d00f605dc13680210c92174c03b91db055247444ea861b0add08be65e81fd82ee01f41b1802083db14b463041eb82ee008432487a702ee01f45b7802083bf01dc0b3849f11324c248ed413983be04e4202835e836f2c746378b190b9d04e60ef817700fa0064010822102722c1458481fd18d60bac4f0413984b210ac03e807b02ee09b40ef82390042088432485d3198617040db81eb0a56193409f867107aa52f411786d312be09440f6855f0b720ecc1db83c508ba00bc180807f11ba092415687a50d3624fc3bb88c110fa464c09c41eb847214240bb807d004219240f54259847214240bb807d00421924a24836506c207ae12c810103d509662e0822110e61bac5fb41eb84ea01f20efc17704da07ac0ef825883d708e40bb807d00320084110864903d60a9c289851f0a56337c66e8ce51176289406693d906a10a9e11c8cc303d601f40bb826d0042174c215805708424e4c15382e90a56193409f867105f60f14180876f27b24ccc13a42a782ee01f421081eb0042059c8ed824b04ea2dbc085870b095611820f5c01906ca07ac2968c9283d701f40f5810b04eb05dc1538020847305dc03e8021044227840bb80210c9240fa09cc17700320084110864904ea159c9e2407d8afa0d2c11c8c4d06aa01641aa817704da00842e9842b061e0d9409c808b0a56193409f867107aa45ac30190030ada01f2187cc65061e05dc010920f106e20bc43e8368865b1ea419643698f52330c1968cbe86ab0d54632802102ee192465f8cc3096a32f211ccc4d04720d5657b80ac847305dc136823906a90d96289852d19310d8628f852d192d0c9e4e68327139101f62d3807d04810d5601085d3007e0f541db85790ada0ed403a841d0687039c22f85d1089e0ff219dcba11e29082e329864c804300640108cb883130e9c4e9402199824de4a5e818906860cec1b08177085602f40108c5b196233ec873870b106248cc31b864b04161c34681402186860cec215817704da02f4321836504a2099c1aa895d127a17bc11f85f1061a2584215817704da0d0c05e826712b61a6c321818906760d842ca84b311ea0f54a698a3500360084126845d071a1a5436587011136203c2b285630aa61544307887927f231321b2c42b017a0d842ca817718c631bc3038c4686c352f421580bd198605dc1aa842b017a09b4133849f083a190c6328251116e25742d6893c86774de465e842b017a330c626833b02ed0d7e2038c7286870d0c6604355989a08646504351a6661dd21a5c05710b605dc13681de8147454c051434387aa10ac0bb826d017a4fb219dd1e924a50c8e136842b0c6e192c0cc43218d6a1adc309430b90560c2a18ec65718550c3e203830e85d3147c174430f880631ba185c49327d2441217dc3d10b420f2a0bbc17719690aa69c98057084e01dc8e891db2586188c42e4239807e23d4a5e834c838b04ec26a41778afa0a5c02d81c502ee32f42ad82388503170431d852d250a20744188839031e417c1904239847200fc34f82d91d2e03848dc83d526e60a0465786111e3a) (q (ReplayFast.packedGroup 6 0x30dc5d9416d806e42b49b88283256105a60038f2e82cb105401f91dd1f95057e0038e8282870dec27e4111800e352a07ac0d30079036e0908f6a819f002c73e4019894a0062060c8d51e4102d606b858281631164a4e4023a2aa34ca010c21528ee3afa00cc13309ad003e112844a800f10ac00380bd016a003c088801906460b8a00cc0210046193a007c02101b621dc07a80b10a4e036c2158007017a02d40108023001e030400c80cf064635cc7c481d52461036e00c80da819f3d4c43b8de6816b02d48de8110816b006400380c108560084011800b016a02f406d8877009609846b98c0b019e42f2088c1770046006400380c1001e10ac010800b016a02f46fa8c0b0b3a3e0a07ac0210032036c43b80f5018210ac00380bd00424dec6b940f5818210ac00380bd0042036c43b8d7302ca3e0a06dc0c1001e001c2ff842b02ee036a060c17708560084011800b01ea03040b4852d0c924aaa060c0c10bf210ac0108023001603d432481110a5a008400381d520e9044600782b4818310ac01080230016003c060801903fe377a060c0230c61003e0bb800f0856006400380bd1e51003e00794db0161003e0bb80b10032101c011852d01820c3400785f917324b5c0af920f106241ec0eb8a511e49003e2fc80b10a5a101c2158007017a008c0888203086620e482f882f0f5220c43eb80190042050c7608f270436054c87d8097001e0004904855f038d0446058852d0032101c0038021022205a4324920f16a220c40c78ec1043638b4904816d202505a600c814380463c1a088c0191e4a00841f181428183030405881110032101c011833b1e0d057e00c81f8822300640888f25004200ec1da887f016210ac011800b000e02f40a18203246a08ac32985a7074e079c2a682e08287006421580210046002c05a8007179a2fd2088c3e300410306058852d0032101c0118d59241e20e482f8168816310ac0108023001603d42bb8006807b052ca0340238042008c8ef800680470064010946f1ba2008c01e94db01e9027608b89fe80bb108c1f1820f0cae518401d88ef03a6220c0f4920901625212011c03d00460274010805d000e43b403a803b07c6083c32b920926723f8c035814328c20e2402680c305ea3f0c2dd828b0c4e188c1fe409d800e008402e805b0bf101a622c82a301ae027201ec00701ee0082011c02100ba001c1f1820f0cae5184904857900760ed42b680f726723f8c0358023009a030c53382b905ea0bbc2dd86270639001e01090e300421a94003803d003200840af92090abe13a42158021001603d47aa8f8f006247ec324852d022e237c1f4877e807b05dc034802102be00f400c82df1ae901a601086a50042057c01d806907c648241da855f08aa006427481c880d3001c2158021001600ec1f183b508aa006403481ff02be04446db8de91b9637b429693c905460302088c02100760f8c1da800708aa057c0be81bb080e060c08841bb82be3c7a0c1c0d70a5a046415180bb0f721f449e48f1082fb0084003842b0016057c7454111885600840058e791db23c0476f852d0542483a060c0d702320762034c02102be08e2003c02121c600843528021007600f4003815f0182006402e946f07c648241da845508b604440348e111b6e37dc5c18235239e045c29683f911da00cc06b87a120ba1ee40a490fd0172368c05294b480d3008401e815f0076001c060801924120f8c1da845b00ba044412c8051049a23b4107940d01a6115401880691d6e14b40e2905d030639aa034c03d02be001c0608021007600641f183b508aa044402e825900a201a4107940d01a6482422d824d11da06ec01891cf044e1e84a1787b902fa18dc0fe8ebb0be6045c0e285bb017239bc2c980a500f208220bec22702be05f42968e8a837700c42038e791e02045c29681c52362389c32281bb1e05096601e802100760f8c1da845b08aa48240af80f5181e00c4476852d01ae071482e8e530307052409a83032731044601e80210076057c003869f003208e2060c007004201740af803d00321a9401d83e309d20ed40368c0f0221001e010815f0032001c0478f2a800f0084352825902be0064010805d28de00f401d83e3041e48242b683b50abe15e422a845b000e0724028824d11da03046f685cb04690306010815f003200ec01e83b508aa0724a0680d300a2093412c805d080e030474c8f1d006222c408b82790a5a50bc3d191b120ba3c843e9863702a6077c38184631e350306010815f00760ed422a82590182172c78040c1804200ec1da845500ba057c13c840702be00f401881230182060c3d1870b1cf21f4c418852d285e4e7499a84331e060df40a986370e06118c77e41c99dd2172c7b94007804251bc5ef82af1a5e36345ad8d41062a35ac296822501ae0464151803501761ef43da87b90fb61ea43e881c9000e4a9c9ce800f03ba48e212cc0210d4a00f4010884b02be00ec00c823907c613a490483b51ee60b94774423989d235d20afc01902bd078e025928f084a05c47fc81e3291a0992117d24b234617ea115c42b0042002c1174229a1b20ab422e924a83d700ec1f1820f26723f8c1da806b28c2008c0278d570f0606cc36385f282d34f246b3415f82be00f40b4822b25ae00842158229001605dc07a81eb250220e482f8f070a5a) (ReplayFast.packedGroup 6 0xe8c0bd827702320a8c1c080d913f10a46876813d07ca30442d1817f241215ac1f59235088a19a42d381e7074e0b8213bc133074605ec2d9418580be04e4010816482f70ab435586b1273d05960bf817d019703840b240198266533c1ef937308b600fc304856d0c0623b4967830300324e64299817b0556032a0b2c3df26e600fc30481651822100a06cca0b177d00860bf85ff07c648249b980210b4643b48568c3507ae0fac09e9235088a19a42d381e700734b8c1704021a1c60dcc04883650c0648242af856d07c64dcc22a845b04a2104c31e802100720e8c06c84a5299e04f401b82e90d2a4b3c1818293273245e40a4828b070e4b7a06cc1d905ca035c01a814b21fa52fc8ad40398702094420985c10c7a087c01c827725be1f9c3f287e902a6052c0a8814f031e20243d4883b107e178c04a88a10c1a183c37986ef0e56011c45188a5100a11cc41e82910b0e19d433b84690ff60364246848905b60614195437387c64dcc01b807502fe43b41078ae526723f8c8ac8ba309a201ac1d1804d01863f0c15c83728897035c15189b88887105c21ac3df250504e609c8d4c8867157c304413982224c7409c443182924b22217c8231a9d10b629f9474883b054c20e413982723132215c66107be4a0c2228575083e132c962442181c2090c3148900883f0f7ca54441d8296348a203c3d313ed10164eb912b13790fe623b8d3687ef0f4c60842258cda224209cc11100be089468390e302710dae4118d5882730f9c6a283e50ad64d342bc855f0ada04e472783f706d6190431e8d8e86d70f94727825107f235cc1b58d8e87f3094410d85ff0af50fde1288d371a7e350c31e836b870e1d2c90f413988b6105c91a813906d6190431e8d8f1ae60ca429f84650a2e26521b5c41706d635cc19484650a2e265c21c899486d7086c6a79135217504e61288413167a34dc59d8d3f1a7a012401c86950b8218f428b846509de34d438392a1027234621a9c53310e50896088805f02fe17fc1f283e90cda083c03593ab03db1e0c17a86a0816b089405a41c181ae07b2086c14928a1017e0dd8e8503760fdc0b483f91baa4c741ef803f0c1228243198a0f21b210141ef803f076a11547e58101141e18cc504805f021a33c20b0c415262216641e4410d806a335464182a30152058202fc03f07be0ed4304857908be11343498a091f9643bc07388810c5a283c31985ff242a4c9c1a2873d05722cb4026803506d6043402f85ab090606a43ab8f131e42070431e8fb0821b11541dd806b01a63f0c1a98e63021a3c821b5cf5f1f523c6c7d6825105460e0c3798a6d06d62a12202ced31dee3b6c3438e2087f306ec1fb83f902d1100633690ed07ca083c1dd844487f319b41ef8fcb088a069c0368cbc87ef35340ddc1bb1a520fdc0b2815e87ef34a41fb8da902be100407083f918224dcc801840387d648d422285a7090510060af83f91822456470a90ed027a00dc03a85ff263a4dcc80183eb08aa134422286690b4e284c2d583a700d6034c06182b90e860d4c73d8f211d6a00d408643f987ca323a1fbc8251a510fd633683df088a0fae2f4937287af19b401b820f07ae3f821f4c66d26e10f9e1ef934d17664a7c29985990da10f761ef820f0cda4ce41ebc06b009e01344b543d58a2a297a0ddce9703750c966568ca7159632ca0ddc1bb0221050e0a184fe837706ec192837b188e315c627854107be4abc2228c530cd219846118c5d18b22084393887d11410dee1ef8c1086df1504a1b837b06de06ba192c54115a90436054810d064a12b20b0c161064b1f144314007800e0c921e8c00726010f3e0039408878f001c9ca43c5800e2e521e1c00716190efe0038b968773001c61243a5800e306a1d1c0071e2d0e7e0038d7e873b001c6be439b800e3ab21ccc007179d0e560038bac8727001c5d74391800e31521c6c0071a590e160038d2086ef001c6174375800e307a1b8c00719d50db60038ef086d3001c7bd4365800e3cca1b1c0071f390d860038eaa86bf001c7ae4357800e3d5a1aac0071af10d460038f968697001c60b433b800e3e6a191c0071f290c760038ea88637001c6744315800e3e7a187c00719d90c060038f9885fb001c7d342fb800e3d62178c0071d1d0bae0038ea685d3001c5e842e5800e38ba171c0071cb50b7e0038e5c858f001c70f42bb800e396215ac0071cad0abe0038c808553001c72642a7800e38fa150c0071e450a3e0038f308517001c79b4285800e374a141c0071e690a060038f7c84f3001c7bc4275800e336a132c0071dc109860038f7684b3001c7a6424d800e2ff211cc007192908d60038cc88457001c5874209800e3bba101c0071da107f60038ef483f3001c65441e9800e39d20ecc0071d85075e0038eec83ab001c69c41d3800e3bca0e4c0071779071e0038d5a838b001c6d841bb909606ec1f292150a824d6460881c50bfe342c6888ae71a2d07161f28541088a19b46089359242a212c2ff81c51aee35c46ac87270a2a094453892fd158507161f28541088a1984336813f18224d6490a856b269a00ec98e92350b56169c033806b009e355c42585ff038a071c0d982cb16862d4c135825108ca29ba0e3c24914a61f544ec41c58bfe34f4a3e8d4308ca145443041bb800e139a0c1c515131505f60038cba82ef))))) (q (q (q (ReplayFast.packedGroup 6 0x234008404d809a09b461b800a809b02340bf8011009a30dc2ad800a809b0a5c61b817f011a004401b800b252e0e8c8a3807b00be212c7e584e912ee083c99c83e30776013c026806d26e62e8c0ce81a501ba269c31680e705a6140444083090e6e0b5c290828a83db12bc149404586820112020c0410ab905861ec8160833309b40cc41eb88ba299a0d0c1a117b500460088145a63a001a008c01101a902fe1108364804f00c40fd4011800e009c0be4007817e00440038099028a3a120dac43f0cd2152a0a2d09d1d0d001e0038417086a02fc0038011013205145d88e851d1200cc95a8e8c828b32345d88417269a15ac871855f023207ac0a281ed08aa3a4c1558f12828b3ac44af8e9082330f7c4064099802234a200dcac511e21b6438c923d0af20eca008c145000e02fc008801b0132046465f909d197a04660bb934d21c6157c4af81190432439c3ce87a9118e47fa0bdc17b1f1104668718257213a3be204cc007017e0514008801b1e1a4274785401b827204641ef809904ee0954989841f0cc2006c1528415079a0f2c2c990b1036a0af410942a58272095420f80e70cc217fc62b92350a160a9439e8c5318ba11943209480854b09441ef85ff0a8a099c538425584a20a6c20a84f518ae316462e85c1043618f412a429b98ae314c24983ad0536316213bc1390232313c04cc3df00e205dc9a6856b21c648542af86ad0ada11549d48277054a02646b88d730436207a04cc64104a2438c01d84130092353c24984650e4e0264276885310b241ec4208a370ed22d545ab8d251e3a0d14863815c854b104c0388d8f1b16086c24987ff075a35da14cc30526d20c4a13bcd5f1ac235646b285c1075a0fba08cc139189634f42858493082601c40bb856b1a6e11541d690e3242a34fc9ad8d428023001c0a280bf0a7630dc20b83df1762474c21e8299002209dc015c0330c6e0f7c20982a504a2439c3d2879d10fa1ea47f688c7008604641e685810c1e0fb42e0802b1a010a960198ccf256a3c4a13bc53b082e474c61b8201994609dc657802f0866257a008c299082e14ec8e98bb1186e34c42098c4f18b231742e0821b1ffe21b43d4883b0022456c450849104010a6629d841723a630dc09c8cab051b00cc119cccb19e62c54588847e844718e414641458446001c05f814483fb338467281fd19bd05162ff82330cda0f7c98893032846111422083f3028a08ac14c82a48557089c31c81ac8533049422c8299292e026c1138ce0853333e414c8cfc854b01c46568caf194e32cc092849311aa4374422428d8b82089c5c94233851a19b41ef942308820fcc15281458cda107c83c823302890a96679945b19ed07f60fe9438844702fc00382230cce0f7c2ba841f28464a0c96288690467039c119871c8447001c09c828d00e219b41ef9311088a50aca118c590a12088a14cc6390de22adc97c8ac4844717046298c5718ba11641d68222851b17fc115c17707c215ac01d942300da3f84336820f0be60d9a111c6f107dd07f64688a3683f708d411583c308fe0dc2003c15f000e0356005817c800f09b414b8111017e07640fe817d21c601c4003820f07c600ec6cd8ecd05d20d9415081fb044e38646c080d505c9001e22c80070f421ee40f480d307c601b20fec0bf02d1001e0039241074507a60038be1074505eea0888c68233331c6708b09160a11fa057c209058e02bc13240c5a4ea1e943ce887d044502fe0dd803102f607a408c81fd017e32445768aeb085611fc64d40bf8a820a3405f80c50cc215d48e98717258903162ff8ccf04a208641ef857a817f0f7c2ff80c5017e19842ba841f23a64b144fb845d08b61054268870d11f20ab423794911e36334c5658f20817f031c0188f1d0492048c151835b03de1e743d087a90f723fb400680bf090a2962062c3df199e03147828661083e474c09182a3258a27dc22e845b082a134466682ad08de27f4663428da39e1e943ce887d196a088e3d4841311420cb48ad8725086206da0fec3df0bfe323413b85410cc215d420f86d1087a4b1422d84150e1a11bc47c832483d304640f4817a83df088c1ad87a50f421f6c3dc815783de258c0ab41e98cda0f7c95b8c8e82f704640be4157986605ea08cc1bb02ae07a408c90e3269a157c73e81ed92be3a220f5ce7312be39da08cc1eb07ca15042228661027e13ec3199215023217fc01d934d0ad6157c2d585a7246a01ac0338d57009e07b409d81b306de0b2c13581fd04a2257c3a98c4083fb3c4c5f38acb17d907b6063917083d70f942a084450cc204fc319811900624d342b585ab0b32169c91a806b13da355c0f581b315be2f0c23f8bb483d735a48b841e98016057a0abc5ff02ae072610781e882af438c0e4826d052e06ec0af93f7041e07b41cb813b02ae00ec1f183b500d614646ab84cb03660a341a7415783da04ec1cb820f0bfe07ac03c84a502ae0f8c2148ecd01fa0c0c43f83fd0ada17420f5c3e3021604ec1cb85ff140621fc0f5877b0cd6169c35e875906ed07b61d183e3006600ec43f82a5076907260dd90e3041e17fc0e481e987ca19b41f4806b088a07b42a093aa839309b414b820f039207a41b6803b07c60ed40368d570366091c1d18299125607f213bcca3195e2bcc577847e82f700cc2b04119a6b2002a06cc13302fe) (ReplayFast.packedGroup 6 0x20a062c56b269a1ab41ed83e708d6117a030c0d7203214a2019c02700564d342af8047011a2ecc019813912be018446387ab0e16012498e89a51df600c408b872880c33e240a990bb022e162a019c027008e00ac9a6855f176600cc29183e10076104c98e80c50b8218f403088c703861eac69e818f228501866b88d370236124c030821b298903b6086898e818b148c1948d7308ca094a019c2a512be05ec98e8efa8057009c036808d006600ac09c931d07be0804608828c805700cc00880e1004e148c0158c5901ae1164457890f04ae4c74625402b882e01b498e83df176208040158440806701b40468011008e009c98e80ed027208040198233018a184421040ed804e0f7c0088047096606d414d8011011a0a940db80ec83c301b465a41bf822e1722061c03b07b60f9c169408981ae0222023c027263a01b4008808d008e15ac27481bf0272030c61a92350e96090c4a28f0d08ca3c1a061c4e900da00740088f4f0186035c08b8049220e3d7a0dfc56b08aa007425980c31a8a423c78640c38ad64d342bc845f089e039c01d83df082e2ec42208f130b4e1c642d58a1300d6030c15c82ef0eba0782023c06d0022313c6678afb15fe328c07091cf044e035c08b8047120223f463d824906920d1c1a08339026a244c4828909120e332c3788359037d009e0368011011a077c12882d7004d07062ff81c085af17fc15fd0e30383038406b81c084d74eac135824f85924152013c06d03be009c128808d002217fc1f18d99049d0ab60a993b6854b047c29181532176423c12987af0fa611e2129c41302a617ac85d424f84ce18a43a64027804e0e4204cc5c10131088e20b8fe883d33c143ea86fb024e0a8c15f85e083bf01b404841c184ce240a0dac415036a4c420c2c66928c50436334854b1316145c29785231f59041e08b88b102a6041c3d1409d81ae0a92036c06d263a01b404ac6a502f901b604a806d055a02740c28cbd0cda148c08f8ca1006646ec3d18ff1021a33042ba841f08aa12fc12786eb0bfa32da086c03323761e742e0822300c233145d88cbe812b02740be825300da0ab403d84130b820f440b4811f1c764b743d2879d0f421e8c3bb87db0f5201843dc87d3287e076401982e5051e0a2c33582e90a46083c136829707c600ec0fb81df0a46035c5c780b5032602940068149143a03fc04a8339283502d61d181e9298602d204ec2d70bfe04340e4866d055a0f7c4fb809d19824e3420f8455197e32dc0a981c0813b01b415691cf0f4632fc3e9809c85af17fc08681c9194104360be81d905ae043201ec7a30fa600f216bc051041e004490490e300764c3ca06845501a64eac2ac836500da00cc15691cf0f421ee408b8e8101720b940528079005904360ec810d04a7438c1b2410da4120f8c01d855f0ada15e41da845500da00cc1368297055a473c3d2879d0f420ba415087db0f521ee440590f7022e035c05a80b922ce0b941d180a5021903b6670861119f2012408b9106816f337c87b8c84812f035c0f74047822e104c3ce87a9254e1e8c3e987a10f723f4c019814b0152465c81a8097032203b4a4480b7008e126c12982d50f290b4e1e9926f0b520eda165c08d000e4c7414c42ad853201b403d808d02890aae4e289cb0a9e1df44e342a59222242c21d890e853300440af42578236035c20980710b82022489b8c5d0a72315a0fec011191d070e1d6807111710426084814b291e4e820d4ce710f56465a04cc6fb07c6482480383b480db01b498e806d0ab60442036c06d013206140088071189a13247e59001020208c41ef83c10cda4dcc220844508aa105c2848c8f0352330403481c3075a334a0e1c41300e2170403491371e3506a66578ca7194a29946564185802217fc0b6c4e907b90266036817d0132451c08840998022044457283a302be0764291806906c9022608d85c10c721bc48ab884d10921ddc3dc943f0bb6070c05d406d8022023409c818502d232f42ff804f82da0f72008c17f011a013c008404da10a405a008c04d002202240364011811a0134008817f25ea0262008c0d502fe02340d4855b002106a6026817f011a132404c404f80f60042026c1a9011a05fc036807b00be12cc12b804f009a00fc50783df0c124dcc2bc845f089a05840fe429385323d4a0fecce1190e3f4467c41a9811a05fc036807b00be12cc12b804f009a00fc5048fcb2002283c080821507be18249b9855f0af2115422f844d02c248342e0841300e20a4c89b83ad03f903be4388ff10161013e03682a51096095c01b8b39242a19f420083e50b463c74876810112ee02340bf807b00be01342ff934d0ad64c9c828857921b218b491a80e7009e117c39e8693068a0ae401481a90926142c1558e5101de3e42155c4651fa2389473682a30dea2a3214ccfd11c8906a6026808d0bfe3d9477d8fb704a20a8c29083830dea0a640d48a84854b095c03690ad042a43b40808037167225dc046817f00f6017c0269215080217049a6856b0abe11541499017109a1ddca1f8fdf1e250a4e78d86fb0bc221c47f884bf097a148424b8e6884ef18dc811819884af05f4036804d011a05fc03d805f096601d42ff84e908520f8c904937304ab15e42b683428427307437d900e809b01340fdc3df0c650136026817c834b17049b1406d82fe)) (q (ReplayFast.packedGroup 6 0x1261ef80790ada15e41c4834307fa0ed42e8801f296d010e08f852308b2010a023d1cf1961010e8ab949b1e422ec478d401586ca025400a4027837a047c29180d71162116487487a30fa63fc40cd81930162455c25f82d50c0205444094015812205f414b8027007600c400383e3041e005402380430cae518408b88b10f3a1e843d187a90f721f4c4ff804921ee283415a82bb049621fc21183b50ada15e422d869520fe09a2024c26505523ff4740404780b6074c16f88b10f424c3c3dc82b0802b083c018807b00e212cc291811f237605043ce87a10f461ea43dc87d31fe2011c8ef865700a20eb420680491a5628340c592a7078a0b1c06b8459171e089c0cd84bf002a07747e685d713c5014629182050551011e003804705bd009e0be8297004d00ae06b8162804f01e401d803107c6083c013802b00a2195ca3083d100fe1e743d187a90fa601740369167029205a443f8135076a4e6422d8e3080db098408b89ff03b609e202ec03100fe1e843dc879d0f521e943ed807b074601b402490fb00ba076c0eb80d7016901b604b826480bb025c10440518062001c0e982810602035c08b88b1044e19e43d08149076a07bc3dc8455074602e409a91c28057083c1f18079007600c4028940d01a64eac08b88b110fe1e8498785590f721154889802c804f083c1f18031000e12cc8dd879d0f461ea47f8802b074601b4013865728c20a848b38a0d0292092c03e842303ee022401280cd00ba20b2044c0f901fe0cd47df407d806246ec3ce882b055a0a3a013d1bb0f463fc43e987a10f721e743d4811f0a4601ec003828101ae427422c9213171e459c506831522ae1244052814904960bf450e8027289d01b601891bb0f421ee408f805b213a01f418a4059823e12cc21192dd0cf21e740a48819112e491c89d854e808f052c00385231a5607cc14087cf01ea5032021c2df21ee0a02015c11d0a4648fc19f949a804f2e3c05280218966148c0a3819306724d72008c283000f0044010808d0056017c03d800700862dac0234011802201b4010808d0056017c03d8145004d00ae015804725ea00ac021937b002201b401080430056011c93690ed215a09040988e151cfa094424b82150bfe023413380750966104c038934d0ad6157c2b685790686105c0ba80590ffe3a847e88eb280b30eb446b81551d3d011e0108298808700840fe402b80420b2a013c38d05e20e4c1ca85cf06c10086013803f00424c4c015400188b2046c06b90e50002011a015c021008615ac22a802721da04041f0934d002200ac03685ff263a0a442b68059011218dc31e91291df2105c01a80471f5102263568075013203b202cc06d004e0a4498e856b08aa43b408090ad042a0f849a6801124da00ac128803f00ea17fc046852300b2035c15b8089118e1eac3d7907b0f6e1f4c25f80bb2792066c294869d1e3a0c4419c826712a502262918e511dce04c478e93c926a6036a02cc5230d5a117c22884550abe004431e898f01da4c8c50987630f56096ca424043804e059465e802700420f7c9b9803f0c121ab40b2845f089e113422a855f005601d429180d70236010c02c8ce10092231c36a87af19f21f4c5d885291a01016629180d70236094420985c10c7a32e402488c725421eac3d887af0d6a41ec3db932310fa1f4c25f80bb043606940c9819b0b0a053c21b404384a2104c20a83c915ba0f2c2cd85810b3216fc0218fed0f561ec43d7907b10fa1f4c25f81a50c2a066c29486eb0e4a0df43c48d00805707842b5934d0d5a009c876801124da01b45e280750bfe4c74148856d01ce03c40158f4f013201b476980d70022104c0468f5f0a2e054c23284ef1c8204c478290d9054628b40c689ce8057078401390ed0ad61154036829101ae4d342b6931d0d5a157c008926d00ea17fc291802b00b23b5c0448f650133105c1a1408985260ab409888531e3a1edc06d405980da009c00881e124da43b49a6855f0ad6115498e90ad042a0a4406b8523005615b4356803f00ea104c2ff85c1013204240e18f0502620d0c20b8e428057104c7a98ecf0b8207a408481311c79008603680110bfe023401081df04a20afa010c02b03be0314013808d26f60f8c904802126e6157c356856d00b21154316845f0d2611441508169118e1ebc3e987b110fa1eac3db818f20f6012406b82510826148c08d94c9279212fc0c9819b01760e8c0a4814f01120b8c098829c811318f40d28fdf0642161410d8436805700ac8718088805700ac04485ff04a2009c03a806d002202349bd83e3241200849b986ad0ada152422f844d021a10a41a1410d87c609dc2f2943b0906166413581990a5e29da044c0270022023407080d706363f2c28b8153121e068447f402b804e01b417d806d046a02349bd83e3040600849b9803506ae115408d8046804f009c015844301110316128808d002201b40e040898056009c00885ff0065011e06b9148806719841ef8435083e15d420a92c50856111433f854b0ef20792015c027005615ac9a686ad011a031409c84b308be11341ed803308aa157c023931d176202246b98d8f118e035c08d91010a51022604681390112231c3d5818f1fbe50e410d8d42811334dc0448d76818b009c023802b00664d342af895f263a031479488c70f561c2c018811723d6) (ReplayFast.packedGroup 6 0xd9400ec88b02fa01f400e80d7001e01640b485230236116415b801b07463ae4172405981ae001c2bb81690a46046c22c801b0746016448788fd0a9e1d1c399891505f2241c19c8901012b0884088405982d2148c06b82b708b2046c046842300b205041c29057124a24a490989a70a9e124489c405982d212ac15081110442016203ec01d00fa038406b888b0117152448785170a460c8a03ec01d00fa477c147800110460982036c13f080e0b0a00ec88b003a05f2034c533093e409c964401da60a003c0468049003a127c211806902e60f8c1cc8bf480d3533c1f182e917e900768ef80d724120f8c30186a50ada4dcc22a845b00d2007415d80af04f200d43a84069806e035c04694cf00da208c1ba8069041101b6a678037049a0f3c034c69501b21c1c0f64049801e09b41f186a50c524fca00ec0d70a2e208c90c82a880370e049e74015870e1bc43cf400f8036003c00a801d000e3344003835f21da45640808e4724da3d5461a905b1ecd007600d8015001e2f140468049003a127c21186c502e608d41ef8bf4803b003c00a8049003600744d6808d02ea038406b8235199a054c034853f03ce0e9c4dd40698a2e054c4df401d801e012400a82350832006c046801d25ae19541318018803b04cc00e8bc5011609044ea8b01094a0ff42e681eb063241fa024c01b002a012420c89748093003c0484015801e00546278015001e2d0c0038d63038e00745e2801b00922e9c2b54049801e00546af80071ac6477c1b5400f8036003c0248225004e001c61a828280930124007801b000e0234034855b23ee0384362817505b2001c67d8cb119b2054c2254069809e0a0a024c00f003600540248007073e016e61a8c5a8093001c6c48153011a035c62d8d89073e15ac1f08bb3246a35d42328405031a28ba007c01b001e012402d855b06e5016e0be804980360fd4007c00f100e0252007c01518b20054088801501ae038400d808d0cba003c02483d313ee05d420e89bc8093005400d8c530cba22444118c56801f012400782871a91003e32e83bd11224c741ef824707f2003c06b89c2809301241438c528093197421793070091006e003805b00360d5c7b1930500b6332c00dc05b0122016c036801b09d243b42918007013201f49bd8f671eaa3b647e88f6900d21944723407d87c210647ec807d212102662b5934d0d5a117c22a855f07c242b410a90ed0202007420b8763212211042df85390c6e3c4c04c93051ed102662ee807191a2455a00dc05b00da333c00380e101ae006c03880011ecd010636c804080e3106401f801d178a4c741ef80ad0c1215e49b992250abe117c22a844f07fa16fc03880011ea101c61d6840d038606a476a8e43023607a409889ae8037001c668841707be19545d890671e261bc4038801a80db016c00a80071116358a02dc01500da016c0b4800700fe201c6c2405b80da0054003805b06ca01fc4038d8c80b701b402d809915ca0e8c2ad852300d2076204cc06d00b6025204bd10322cd025600a811080ff201c027406d80da0dc4036861121f101b60be8015111601b2038c4590236035c29186f122ae1e7c424876104590176111805d07be4dca036c00719ea001c291806d0ab600fc7fa8231196201a466c406d800e316a013c007061d005601380151e1d00f698281c8802b005401e805b900e05b201eccc1004f005498e8015004e01b401e805b100e007414b808d00fe201c2b584190caa01c4131868280ff15ac22a880723be0254291807e812b3b4c0558f4e80ff0414695849704fa3b3a02dc807003a15ac22a83e1052e2e2c08b88b1020e1e8c7218ff1173a2e9c78991571c8100f600a806d004e01fc0a5803d0062041c44790f7199a332c1fb8cc6807b0054013806d00fe0a5c01e865d00b60f7c4fb8031020e02da01ec65d012a0f4c01e4095829600c444790f719b900f620c843d0a12035c01e88b080ff31ec03f865d1162041c3ce8c8513ee0f4ca188c7e80ff038403d81411c36320c291909d08b2035c45889b1190a1e8c29c8ff122ae322a03ec6590a9501b60138015263a0054021856b08aa001c036807d01ae00c445881070f421ee487e8c351ccd010e0038cc2804f0054021802700fd01c61f29066804f4c749a6856b0d5a201c20c829700f2023401384a507fa116c83f865504c5009e013934d0ad61ab42af880707c2106414b80791da618b433f8227239e035c08b8107218e419c3d287a31ebe0ff428487770fa62e742df85dd033601c47894027900e009c2b58455211e047c291934d0abe1d2c5c286f11e262ec4786407f8086005498e807e81130174111407f802a001c03680d71162041c3d287a10fb61ee403e856b08b64d3435683e1052e01e40e4856d17e23b647b38695044e055c20b85330db2503c782407d82da3d8a036c0150ad611549a6855f000e148c08f908f02da3b647b38227176207445c2404380da010a038c75f0bc101b698e80148087010c4458014809301e409a85330c423fac5d34043852e00540038cd10086001c06b80490a2e054ca20811700a3406c0404049800e19b41ef804713ee3d0a023c00719e9010e00380d70a46047c02387a30fa6064c0a480070966011c3d18ff103ea01e41ef804300a2105c25582231fca01241d9805d8cfe44fa028c00719f5))) (q (q (ReplayFast.packedGroup 6 0x5042128c20800f004400381c703fe08d4003c00700220e8c0118523005207fc1d180d706e20e040908523043e01643b34029873a0e7c0778c1c80470e341cd8361004621c422c81271fe2084c2e38497063a38548a58238800f0244871815f0a460e8c1c080e101ae010c0908007005208ec85a845505661bac3cf40438a9e0622014c523074604841c0819b0f9e1edc06d81f880470e6c60e8360802301ec0a3801105e200c429188b1213a484c3d082fb092e1ee40e682a680230e8c10e83c701021e8c3e9801102bd005607088fd01ae08e2008c5232791001e1d181470702248407288fc800b088432381ac8003001c00a8cc321c6001400081fb00210016002803f0002021c0808a0f000e0054011886f005200540038f43002a001c04d8f2a805300540038fab1f0a02cc7304023807e21bc0478b27061e49dc1698160800b00540218005002215ac22a8001186e005400380231b1a3ebc7da8031024a0132011c0110ad64d34002806d000200540bb8c37246a001c014931d21b209240118847002a001c7a19497008d00a6008856b269a1ab4002845f089e1a4c073862d00da00041f08c37002a05dc01d800700f248541a287190e7a0ae41c7815d005201f4121874b0aaa017203ec015000e35d46c48d851fa2349a03cd31d002101b60088001002a08aa02ecfb3292e3ee2002c001002a00440bb8c370ad648d4003805d1b1a3e3c7da8465007a01b47b48f1d0b12048c002851d124d0176000801107c21504222801502ee30dc2b59235269a001c02e806d263a08a41248023108e169c42840239aea36246a08d6b00460652036c00100220f842a08445027e424c00a8c37000e04ec2fa877b188a060c61e405d807a0042024c6f10039004600a8010808f017400ac88b002900ce31b86470c99009e3a3820a80371bcc37d833a802b005400d401d824a11647f98d80803703540004015800203dc0be400f88ce17340f54001800e0004745888b02be00060078015082e10d4000400f8036003c01380330001006e8718000802b0044007c001017a106421a400180f2003c00e806d0092000403e80d707020054070826d12122ec41d34001800e011c00d80008093003c024801504da3a94856400180023ed203cc015003a01e2036c07d009201b40654079800e3c7a036c07d186a003c00e807d002a01248ac90ed020249b4036838104da001c0468175015e24d418f82c480db001c7258f730152073c61a8f1a80930074024804280d3035c5b780310f421ee487e405d800e3cf202dc4550ad5006608f8050802b006402e806d00fa0074007800701ae01a402d841700f233d42918459041a39ac00a8bb11cdd01e603a934d04aa15aa02dc007003a035c036808d02ea02bc02d8c0c80d3046c0818e6080b7001c00e805b01ae01f4876926d0202025c034406d803a001c270814100fa023406b90ff00da01e41f089ae80f3105c270814121fe415c9a6856b07c21ab407382dd08be113428384ff0a72093c39f406d811a007400384e1028205d4057891680bb006403e801d00f201b402e808900da006403e801d001e001c06b84e301560df404c90ff06822404056852308b2243c0cd85390f9e1c2c8f28d8d002a3642056cfaf04423612055c007003a006406b808900da01f4007809912120e1c0558523121e14e468140ab97623eca044c06d003a038403c8019011201f204cc079011302242b5406d803200740038f3d00023d0a034c0071f1600047c2405b8a2e148c7d5401980fa016c09e90ed00ea007404680190132105c24f853306a618840b987110e0e050c2268069007e49dc03688ec8133006402d813d21da0384003801d01ae02340ba80af11fd006600e805b00fa023496b800717c60062034c49f0a66105c0a1806921a240c202dc09900b60df403e801d000e035c0558d8d1cd600c487b87bb1f1e0fdc7da40ab800e007404c80ad01ae016c1be800f016e2dbc3d187d30322052c062409980b601f400e800f04da001c2528135085a29740e58bbf0156035c04c40ab885a04d4252930700f2105c299822306a6188470b81430e2a0cdc226903115c203f41e985570251026652e8135094a12cc186808d278e28cc07d871f05fe0ccc19b833107520bb419e8629139226dc4e589cd0d2e0544243405b80fa00740078007011a016c6c68c3f0062035c04c8e6b029643dc7c783d30186038447f8c1102e902666c68117085a02641c38fba80b702ac058800f096601f400e805b016903160038e3680b7035c00388910c6e016c11088b100621e843dc80c50296221c87e83ed08aa4452062cc351911016e003805a816b001c00e80ad01ae003c1bf8387011a05d4057830d04da023447f891704d624bc138892d068e0ce41a4893112660b4449c40b1815601f400e800f000e035c05a80b0816f001c05680d71a4e052c0c887cf0f9a1f043d4903b08f902d64848c1107ca0382058c0ad015e06443e787cd0e162dbc69388b51b1102be0a581531ccd02b608b81031a4d02ae03e801d001e001c04680d701560e1c2168d91022e04d413688fd27fa09ac071891b05e60c5a055c01d001e035c04c811704da0234484826b08f6255204cc1351241006e090852301ae116400d407d803a004202cd07b0df609bc5bf401d803a01649828cc080b3) (ReplayFast.packedGroup 6 0x105c00380c907c201aa003c415083603541d6841701b60fc40bf809b0a12001c082805f07c201ac76680dd15e201f40618f13044217045cf8159025e4dbc8e580fd09b21aa43b688508137106c06a83e5075a106c20b80db08ca265420d806b1d9a105c06d83f107fe150421c83bb0346041487680f908b2040c0ac810b00de46d450b830b1089024e2b686ad0caa19841a14091875a102489b405d999a017463d8665198d023e07384b08103033c330827a80ff106c2754079883605ac9ba8617032e422201bc73f02e200da02dc05b240d001e2858007083601e40764007813212cc213800680f312cc20b8423002101c600e801501c501a620d879721124f4c0d7405d8812103c7aa40598022013e74b815e808f4bd405e80111d2e057c97a800c806f0de4844402d80f233d200ed2f50131005600a80ce8033400410a803f07be182400e93730abe18dc22a9455003100761ef89e4802f005c00a931d0225005e00b801500f6017c0bf806d028a00fc304863d0abe038400e80c100b226b4091401d81ae14fc3348bb113be145c072401787ea01e200ac5ff013200ac04c808926f6007431e802d01320f84801855f26e611548768101215a085403d8fdf10e23fc400a801701f500b687690ad046e04dc00e80f480571004027401d82fe026487685a3215a0f849b99003003a01e4266845b186a04f41fa844508de022433485a725c61b24170401d8b8202641f0802b09664dcc80186ad0abe11542e985ff00ea039c22f8047003900ae0bf809900fe0f8485682150252148c8088f05133a00d40a1401da1da040485682151fbe21c47f8909901d9005e02f86fb097e405c284925501dd005604c90ed020242b410a807b141218cc4bb805f242a005437d89e5092e124c09c4013802e004c9e840198fda12da007c071287d00360be809900ee024c04d802b084e03ac006801905d2003a00cc169017a023c08b805d0f463fc43e987a10f7200c4049867f001a03a404c803b08aa01dc02583652712088406b8523171e43a400c819b003a0294053814906ba054c0168aa10f9645a43f981bd0c01003604780bd0126115401b800d02fe01ec0558099084e02f404984550096035c018805d0f421ee487e82e3056a088429191210031017604091e500b900de1dc8069077d003604c80bd23be03ac03b8093174e05fc03d80ab0126115401b80810f3a1e8440c87b901ae00c405c90fd001a0aa486982ba8057026c08b80910136031c00880af005605f404984550132035c01880bf0f421e8c3dc87d30172029438f94a50292444414740bf806202fc04140c7811e05f2057c17d02fe026c03d80ab01ae02bc048d0e302f900ae0be809301220ec404d817d020200ac1d18011026a024c04c80eb09a2115406b8031018e045487e87230f46020c10a82e9045d045609a82e4818f035c057c0310126115404c946f008a020c3d087b921fa0b92048c17d01360404871887f0abe0264a37804501220d9414185c12259026e0be817f022207fc04c4045817e024201bc07b015e088404d402b82fa00ac186809928de012c0c081d880570c340bf81bd005605f40088099012651bc02580bd084e039c5ac83ab04822d7c8008307023a051c14a402b82fe05f404c809328de00ac8ac90ed006e13447fa8045061a06f40498b59013204540bc92f1233500ae04c946f018e0c340de823f061a06f4015411d823a04841aa40c7861a031c10b81c68067174c01940858a5e191c042400180022dea0acc0011b49055e0008c7082ab00046394153800205620a8c0011be9053e0008de6829700046da41458002319a0a1c0011b2d05060008c5e827300046cf4133800231aa094c0011b79049e0008c6c8247000463441138002318a086c0011b7104260008daa820f00046d0410580023822081c0011a0d03fe0008dda81f700046d640f78002071207ac0011b5103c60008dd081df00046d940ed8002375a072c00118dd038e0008e0a81b7000470740d9800236ba06ac0011bf1034e0008ddc819f000463240cd80023722065c0011b4d03160008dc08187000470940c1800231d205bc0011b8d02d60008b7c816700045b340b180022d92008c001002102560e380950739023e0478098815f0d841b4836320b60b8a056c24509bd02ae055810b071902ae081810b0709026e04c946f038e0a9c0678105013251bc15382fb019e416c12c40358a46035c01a8459022502660008284812f01e4180408fa8de0242046c001017a0042045c08900f218dc22280010c8214fc6ee408993de00046e6407d8cda505203cccbd000217fc00889ef00db00046ea405d842a0d44110900106a9014602883fc80b318e419740518c3a13f42549416808f1a3c2e88762808728247824029888e112405c40238d9e127437f4021a6360db200ac0c11e35002e005830e80230a14003c00728de05f2003c16901220354003817d0046267414180d5022200440be815f00460d9406b811b012a18f4291804b0062484c5b7909d00a212443d087a302921ee43e98b8f014a03e407f8021051e005417393ab274d008e0be81ff02be0b9429184972426044200ac9c5138e0aac2a785490f0a1dcc3c084dd064e2702008c007002208f40884011802200ec0f1909d051d00460af811f00f6038406b80150116)) (q (ReplayFast.packedGroup 6 0x20c3ce8fd30012430c63c4023a1aa150420d9089268201a423a861f027602b200fc0350092301463c400380f200d4018804902fa0174029924d191e038408b8003199e020c80c8022800700d40be924d191e045c0708079002600c4024800300ba014c00c80830f4a1ddc0128cd10a2e035c00f8f1328864ee49a48f04803f14fc00f4025806a0124018817d249a323c08b80830f461f4c07080790047145c06b890f033623f429f8028802705f40099293191d004e0118013006a00c4024817f022e020c07087a30fa600946028c790a2e035c0dc819b005304d43644025801e427c67e402380ba32d200fc42d1875004e0be841b04bd002624c8c788007003c02e805300d60134001803500120ef41d68013013200341b8831b061e00cc64782210b8248d42328031173e0abc9c8857304ba150c33894810515004e0298cc1002616fc1f6800f00120ef40019235006a12cc026806b08aa08842e085c50b86055467d8b29164a106c02184650062007c23384c1098e13143ce87a10f46042c6448a1514323f4c3dc80a925e603cc28a83af0511004e1ef8012803f00d40018c0922ca493464740138006002401a806f096601340358455001e014c00980e519f233ec03f82210c7a00c4647811701ae459446e877f0f3a1e843d1869b0abe43743dc87d30d0200a41c580bb24c232b415180228027004c0078009077a000c91a805302ae01fc23280e10c222432009c003009a01ac00986370c7a191c0aa8d030a7e2232009c00f00120ef4001923500d6004c0aa807f08ca323c0708410802700d40268221000600241d68013191e150403f8031173e09740a04013806a013411080130abe0fec2ee4013809a00d4110800f00120ef491a806f00ba014c00c8681076e007c01792750f3a4cf486e8c79002609242328944802700d40078009077a000c91a806b00ba014c00c8135085a1c7c121923b022e27cc27289ea80130134035800f00a6002413a8ce119be338c31e8013191e038428b809c8027002413a813310ca000a004c17d000610541e9845b00d6003c02e80cf00ae496423880d10145000e00c805100d6316c22a802d00a631640128c8f001e315c2888493023612e4422884900261ee45c7800300124f42012c01900d6014462d800f18ae103c0168493009a014c62c863d0b8205f4081841b08aa017428584db18a20154624812d00490156007801918ae142c249810300e6043c25c8091108a017c629405180d601f4016811f191e042c080817d00ba0144985841b004b1dc40ad802500aa4b3203ec06b005a05f40268455001e014c03e8cf9202e213c821868d263a32ba03ec04d044201ac01684550062020c3d18ff1202e01e60078cbe80a300640928102809b01ac22a800f00ba014c6668ccf19a217042078051005a017400c8a1b0099017e41583d32571013600c805d189e01bc0078ccd226e0024026405180ba051411a805110ca323a028c05d046a051403b841b00d6334400c8c4f001e33340bf80d7022e0384028853f099a129c4da8f1280a305fc070801900ba313c08b80d7001e333428b8053199e01ac66885c11362233c26890ab18f2503c61d804980ba014c2678cc0801f0064626805d00be133c01b8c8f001a0f7c01b8c8f001a061402f8037191e003402e800f028a030460882f7024d003e01b8c8f001a012432a863700be0174662805119a2170403c802d023e1bc400788cb08aa00bc1da407980be00dc647800d00ba01e48e7931d194501e601b8c8f001a14cc02f85c100ba1e943d087770f72177ca2186eb1e0a4464a0784550ad231e2028c037191e003432a813f0c6e01dc02f841705ee00b4299849f1352014403c85bf00fa1e943d1877711821f4c2ef86eb223221cc818810100ae0212024c037191e003420b843d0a1227dc662805f006e323c006805d263a01246658cab070e473c08b909a8093012402f407d96de017a03cc2bd05920b343ae896c80bf014c660405d82fa259c0674053810205f2021c077166d00d662680198032011c6604019819e05f44b3805300d600b401f817d010e040401a8cd10b8201e4666849300ba323c02186fb0031017601a8079199a01ac66885c100a600b4067817d2002085401f80870a22017463d813100be0f7c808405d80a601ac016803500f233342888cd1081e17040be803f010e0404074814d19de211484c845524de017203cc06b006a3344029802d019e05f403c8c7900e6125c03e884521ba16bc663407d806e323c029806b005a033c0be852300f231e422c93a080d7222c0be4053819e3a5c64780530019017e5e48f04806b05f498e80351941014e1ef8052806b09b40de8047069a00d2029ce9707d6323c8fc800c806b32f40298c8f00be3f2c098803518f1017e02381bd04da4cb2029c047037a125201bc1fb013200dc02f82ce806f49a4029801100d622ec02f8053084a05bc7e0803680d7014c13f801080bf017c14b826d0582014c0b384252682256202fc53d02ce1094029806b002241bc398849f00be4f8403b926902de06c483889a70d1e463ca5c406b8a7a19a459a405f80d6017c8d6406b8a7a059c8c380530cde004202fc53d02ce140439b805325761a12029d0df00a60b3c0be4053a35a014c02b816710f641dc29e9190808b011404a4007882a) (q (ReplayFast.packedGroup 5 0xa021c04300050106020800280a3081c001404d8422000a025c3e3000500ee01d8002803f007c0014031804a00c2013c0bd004d012613b80c6808b007c0324043803e019a020c01f00c5004e00980c6807b00341b04033801e031a009c013006500e600980448017004c00540278026009a002c005008100d6009864c800322240004031800a07aa017c70f000100b600288cc8057027c000402981420002012c4270001008e0098248803f012c000401da1120002007c00f000500660098047053d005e0098242802b00dc1474013800251bc001400f93de0002004c00d02bd001e01b815e800b01dc000c00f0132001c5d880050002040c00180070132005420b8037263a438c08c80cd0296030c0a780610d19001600081030132000c00a8007000a2ec42b5845523ca1e8c7f8915701a5001600081030006001c04c8417006e15ac08c800908aa00140844001800602641f28007082e110403a800126e6024c801400f800201b2003c00100da001c07680ff081e003c285809900062ecc00b8103003a42b40a88465263a00ac14f82410296267400940178006142c249805b0131003e00780fe802b040409290ed0205003e00a8103024a026400a810300de1704001856b08aa2ecc04880f080030004003c88b0131000604c800f00022ecc0014001800603fc00084b301324d341f0855f000e03648718151263a00f400a85c1018a022c0df8102800f003c04c856b246a03fc205800f09660264003810303760074038801722b2145c232801389de041a003c0ff01324d342af856b08b60f84000800f0966004c23280070a12145c28a80b30162438c08688ed02964c7401e87030946170406581090116135c10c9426802702649a6855f07c212cc07790e301c6045c98e803d0b8202dc009808b04321dfa003c00101ea02641f0934d0ad6000406b8007099a13444ee844515924c7401e80190b4e16ac6ab801304d628ec5458a7503e209cc01c8a5e800f045c493400181324abc078809907be03fc0bf81bb077a02642a0800f003e000405a931d000615ac9a6803b21264adc8718345242a48d42d385ab01c60ae40038483202a24ac0d98f1a803f000c07f817f03760ef400f8099001e15ac91a842b0132150427d92b72126004c9a6846500f6008c2c4934d263a48342d5824907aa001a011c541027617d41b785ab1596001a00fc0990cda02641ef92b6803302641f2853f0cd21112009c0890131003e1bd8098801300dc07b8bb10219000e0678003197a00d4024800f292e32fa001c01302fa00d4024800f00ba014c00c80790006007c6478023029200d408580310092) (ReplayFast.packedGroup 4 0x1140078001000e0442000c0030002001401b80090022009c84e8f448013000400180370676009c0084005801e057a000c00f00060234001800506960e94004803b012e0004025804d008500260018005001a0baa002c00b007a002c002839d006e0022005c0050016057c06382f70221002e378800500720054287849323b20442004d09d06c5001e0238004800700ec00f802d00123a5c01b8007001e00cc0258015076a0edc98d80430006116c2b680510b56061c502802f00260ee40108369073a00c410c84650092002a009c04b005e002498d8033001e3a5c009822104360752009c00f001200dc009845b140a012c98d80151d2e001c00b400b800e002401b8035002a002c39385150e8e3a5c5638a61159e1f8426581ab00461b8c1a74017802e48b41504009801e0022003c03b0aea012c1db4005801e0114002801902bd0016022800f00b201140078007008a003c027800f008a057c0128053001e282409592e50746001400d8747003a04fc01a401b8026031c459801b0a8e2b44145838323522aa4047819f0051007600792e514120ba400082bd004a001401583a1007e06740d382f51186007201fc001007e0102029c00f06c901462d2859f076d0116007800c80830144020403981be003c01c4003808a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32305 : (runProg 6 (evenMask 217) (s32305,get4 s32305 0) p32305).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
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
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4341 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4621 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5898 := (m.poolC false [17] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [58] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 46] [58] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [58] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 63] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 20] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 20] [58] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 29] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [58] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 34] [58] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6425 := (m.poolC false [20, 45] [24] 0 0 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 45] [58] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 54] [58] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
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
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h4 h8 h10 h21 h36 h38 h44 h72 h74 h85 h98 h102 h108 h116
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s32305 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3579,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1026,Z5136,Z1026,Z1026⟩,⟨(R u37 Z1959 37),Z6578,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2807,Z7150,Z2807,Z2807⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3833,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1238,Z5596,Z1238,Z1238⟩,⟨(R u44 Z2230 44),(R Z6771 u4 4),(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u121 Z2933 121),(R (R Z7414 u21 21) u85 85),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z671,(R (R Z4736 u8 8) u72 72),Z671,Z671⟩,⟨Z1477,(R Z5984 u4 4),Z1477,Z1477⟩,⟨Z2431,(R Z6882 u4 4),Z2431,Z2431⟩,⟨Z3183,Z7564,Z3183,Z3183⟩⟩,⟨⟨Z778,(R (R Z4855 u8 8) u72 72),Z778,Z778⟩,⟨Z1620,Z6160,Z1620,Z1620⟩,⟨Z2594,Z7015,Z2594,Z2594⟩,⟨Z3307,Z7782,Z3307,Z3307⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3649,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1111,Z5187,Z1111,Z1111⟩,⟨(R u101 Z1997 101),Z6617,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2843,Z7314,Z2843,Z2843⟩⟩,⟨⟨(R Z350 u72 72),Z3881,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R u10 Z1321 10),Z5730,(R u10 Z1321 10),(R u10 Z1321 10)⟩,⟨(R u101 Z2307 101),(R (R (R Z6793 u4 4) u21 21) u85 85),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z2974 121),Z7458,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z687,(R (R Z4757 u8 8) u72 72),Z687,Z687⟩,⟨Z1515,(R Z6018 u4 4),Z1515,Z1515⟩,⟨(R u44 Z2447 44),Z6924,(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3209,(R (R Z7587 u21 21) u85 85),Z3209,Z3209⟩⟩,⟨⟨Z807,(R (R Z4899 u8 8) u72 72),Z807,Z807⟩,⟨Z1651,Z6286,Z1651,Z1651⟩,⟨(R u116 Z2679 116),Z7065,(R u116 Z2679 116),(R u116 Z2679 116)⟩,⟨Z3375,Z7811,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3733,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R Z1143 u85 85),Z5432,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R (R Z2060 u72 72) u102 102),Z6708,(R (R Z2060 u72 72) u102 102),(R (R Z2060 u72 72) u102 102)⟩,⟨Z2868,Z7337,Z2868,Z2868⟩⟩,⟨⟨(R u10 Z485 10),(R (R Z4014 u8 8) u72 72),(R u10 Z485 10),(R u10 Z485 10)⟩,⟨(R u91 Z1383 91),(R Z5772 u36 36),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2356,(R (R (R Z6815 u4 4) u21 21) u85 85),Z2356,Z2356⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7492 u21 21) u85 85),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R Z719 u74 74),(R (R Z4802 u8 8) u72 72),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1540,(R (R Z6052 u21 21) u85 85),Z1540,Z1540⟩,⟨Z2476,Z6957,Z2476,Z2476⟩,⟨Z3260,(R (R Z7624 u21 21) u85 85),Z3260,Z3260⟩⟩,⟨⟨Z898,Z4955,Z898,Z898⟩,⟨(R Z1786 u36 36),Z6384,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u37 Z2703 37),Z7086,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3441⟩⟩,⟨⟨⟨Z181,Z3776,Z181,Z181⟩,⟨Z1194,Z5484,Z1194,Z1194⟩,⟨Z2170,(R Z6733 u4 4),Z2170,Z2170⟩,⟨(R u116 Z2897 116),Z7386,(R u116 Z2897 116),(R u116 Z2897 116)⟩⟩,⟨⟨(R (R Z613 u74 74) u108 108),Z4250,(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨(R u27 Z1401 27),(R Z5954 u4 4),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2389,(R Z6853 u4 4),Z2389,Z2389⟩,⟨(R u121 Z3143 121),Z7531,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z755,(R (R Z4824 u8 8) u72 72),Z755,Z755⟩,⟨(R u27 Z1564 27),Z6106,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2548,Z6979,Z2548,Z2548⟩,⟨Z3282,Z7675,Z3282,Z3282⟩⟩,⟨⟨(R u27 Z954 27),Z5058,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u98 Z1857 98),(R (R Z6442 u21 21) u85 85),(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R Z2778 u38 38),Z7110,(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3512⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3599,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u116 Z1031 116),Z5141,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u37 Z1969 37),Z6590,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2817,Z7162,Z2817,Z2817⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z3858,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨(R Z1250 u72 72),(R Z5613 u36 36),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u44 (R Z2245 u36 36) 44),(R Z6777 u4 4),(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨(R u121 Z2937 121),(R (R Z7420 u21 21) u85 85),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z675,(R (R Z4740 u8 8) u72 72),Z675,Z675⟩,⟨(R Z1498 u85 85),(R Z5995 u4 4),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2435,Z6889,Z2435,Z2435⟩,⟨Z3195,(R (R Z7570 u21 21) u85 85),Z3195,Z3195⟩⟩,⟨⟨Z784,(R (R (R Z4860 u8 8) u36 36) u72 72),Z784,Z784⟩,⟨Z1628,(R (R Z6242 u21 21) u85 85),Z1628,Z1628⟩,⟨(R Z2618 u52 52),Z7029,(R Z2618 u52 52),(R Z2618 u52 52)⟩,⟨Z3312,Z7788,Z3312,Z3312⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3666,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1115,Z5215,Z1115,Z1115⟩,⟨Z2009,Z6624,Z2009,Z2009⟩,⟨Z2852,(R (R Z7320 u21 21) u85 85),Z2852,Z2852⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z3888,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨(R Z1356 u74 74),Z5736,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u101 Z2316 101),(R Z6798 u4 4),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z2978 121),Z7463,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z691,(R (R Z4761 u8 8) u72 72),Z691,Z691⟩,⟨Z1520,(R Z6023 u4 4),Z1520,Z1520⟩,⟨Z2451,(R (R Z6933 u21 21) u85 85),Z2451,Z2451⟩,⟨Z3233,(R (R Z7602 u21 21) u85 85),Z3233,Z3233⟩⟩,⟨⟨Z819,Z4906,Z819,Z819⟩,⟨Z1657,(R (R Z6298 u21 21) u85 85),Z1657,Z1657⟩,⟨(R u116 Z2685 116),(R (R Z7069 u21 21) u85 85),(R u116 Z2685 116),(R u116 Z2685 116)⟩,⟨Z3382,Z7834,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3745,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1147,Z5441,Z1147,Z1147⟩,⟨(R u57 Z2083 57),(R Z6715 u4 4),(R u57 Z2083 57),(R u57 Z2083 57)⟩,⟨Z2875,Z7344,Z2875,Z2875⟩⟩,⟨⟨(R u91 Z548 91),(R (R Z4038 u8 8) u72 72),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1388 91),Z5821,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2365,(R Z6821 u4 4),Z2365,Z2365⟩,⟨(R Z3101 u108 108),(R (R Z7498 u21 21) u85 85),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z724,(R (R Z4809 u8 8) u72 72),Z724,Z724⟩,⟨Z1546,Z6068,Z1546,Z1546⟩,⟨(R Z2483 u108 108),(R (R Z6962 u21 21) u85 85),(R Z2483 u108 108),(R Z2483 u108 108)⟩,⟨Z3265,(R (R Z7631 u21 21) u85 85),Z3265,Z3265⟩⟩,⟨⟨Z908,Z4963,Z908,Z908⟩,⟨(R Z1812 u97 97),(R (R Z6406 u21 21) u85 85),(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u101 Z2732 101),Z7092,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3449⟩⟩,⟨⟨⟨Z191,Z3789,Z191,Z191⟩,⟨(R Z1198 u85 85),Z5507,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2196,(R Z6737 u4 4),Z2196,Z2196⟩,⟨(R u116 Z2902 116),Z7391,(R u116 Z2902 116),(R u116 Z2902 116)⟩⟩,⟨⟨Z618,Z4526,Z618,Z618⟩,⟨(R u91 Z1423 91),(R Z5968 u4 4),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2401,(R Z6858 u4 4),Z2401,Z2401⟩,⟨Z3155,Z7537,Z3155,Z3155⟩⟩,⟨⟨Z760,(R (R (R Z4828 u8 8) u36 36) u72 72),Z760,Z760⟩,⟨(R u91 Z1580 91),Z6116,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R (R Z2567 u34 34) u52 52),Z6989,(R (R Z2567 u34 34) u52 52),(R (R Z2567 u34 34) u52 52)⟩,⟨Z3288,Z7685,Z3288,Z3288⟩⟩,⟨⟨(R u91 Z977 91),Z5091,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1880 37),Z6464,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2784,Z7116,Z2784,Z2784⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3614,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u116 Z1035 116),(R Z5149 u36 36),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u37 Z1973 37),Z6598,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2830,Z7170,Z2830,Z2830⟩⟩,⟨⟨(R Z321 u8 8),Z3866,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5648,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2276,(R Z6781 u4 4),Z2276,Z2276⟩,⟨(R u121 Z2943 121),Z7428,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z679,(R (R Z4747 u8 8) u72 72),Z679,Z679⟩,⟨Z1504,(R Z6005 u4 4),Z1504,Z1504⟩,⟨Z2439,Z6896,Z2439,Z2439⟩,⟨Z3200,(R (R Z7576 u21 21) u85 85),Z3200,Z3200⟩⟩,⟨⟨(R Z798 u8 8),(R (R (R Z4865 u8 8) u36 36) u72 72),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1640,Z6258,Z1640,Z1640⟩,⟨(R u116 Z2627 116),Z7036,(R u116 Z2627 116),(R u116 Z2627 116)⟩,⟨Z3316,Z7795,Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3690,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨Z1135,Z5285,Z1135,Z1135⟩,⟨(R (R (R Z2034 u8 8) u36 36) u38 38),Z6654,(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R (R Z2034 u8 8) u36 36) u38 38)⟩,⟨Z2856,(R (R Z7326 u21 21) u85 85),Z2856,Z2856⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z3978 u8 8) u72 72),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u27 Z1364 27),Z5748,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2325,(R Z6804 u4 4),Z2325,Z2325⟩,⟨(R u121 Z2982 121),Z7476,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z705,(R (R Z4771 u8 8) u72 72),Z705,Z705⟩,⟨Z1527,Z6030,Z1527,Z1527⟩,⟨Z2455,(R (R Z6946 u21 21) u85 85),Z2455,Z2455⟩,⟨Z3240,(R (R Z7607 u21 21) u85 85),Z3240,Z3240⟩⟩,⟨⟨(R Z828 u72 72),Z4914,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u98 Z1752 98),(R (R Z6350 u21 21) u85 85),(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R u116 Z2692 116),Z7074,(R u116 Z2692 116),(R u116 Z2692 116)⟩,⟨Z3388,Z7841,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3750,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1158,Z5461,Z1158,Z1158⟩,⟨(R u121 Z2100 121),(R Z6720 u4 4),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2889,Z7367,Z2889,Z2889⟩⟩,⟨⟨(R u91 Z557 91),Z4114,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1392 91),Z5848,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2374,(R Z6827 u4 4),Z2374,Z2374⟩,⟨(R u57 Z3112 57),Z7504,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z732,(R (R Z4813 u8 8) u72 72),Z732,Z732⟩,⟨Z1550,Z6082,Z1550,Z1550⟩,⟨(R u57 Z2490 57),(R (R Z6968 u21 21) u85 85),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3269,Z7655,Z3269,Z3269⟩⟩,⟨⟨Z930,Z4984,Z930,Z930⟩,⟨(R Z1817 u97 97),(R (R Z6420 u21 21) u85 85),(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R Z2748 u85 85),(R (R Z7098 u21 21) u85 85),(R Z2748 u85 85),(R Z2748 u85 85)⟩,Z3471⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3814,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1203,(R Z5544 u36 36),Z1203,Z1203⟩,⟨(R Z2219 u108 108),(R Z6745 u4 4),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨Z2909,(R (R Z7398 u21 21) u85 85),Z2909,Z2909⟩⟩,⟨⟨Z642,(R Z4574 u36 36),Z642,Z642⟩,⟨(R u91 Z1427 91),(R Z5974 u4 4),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2406,(R Z6869 u4 4),Z2406,Z2406⟩,⟨Z3172,Z7543,Z3172,Z3172⟩⟩,⟨⟨Z770,(R (R Z4836 u8 8) u72 72),Z770,Z770⟩,⟨(R u91 Z1590 91),Z6137,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u98 Z2577 98),Z7004,(R u98 Z2577 98),(R u98 Z2577 98)⟩,⟨Z3294,Z7702,Z3294,Z3294⟩⟩,⟨⟨(R Z1011 u52 52),Z5100,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u101 Z1895 101),Z6488,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2794,Z7139,Z2794,Z2794⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3642,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1107,Z5170,Z1107,Z1107⟩,⟨(R u101 Z1987 101),Z6607,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨Z2834,Z7299,Z2834,Z2834⟩⟩,⟨⟨Z326,Z3875,Z326,Z326⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5710 u36 36),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u37 Z2291 37),(R Z6788 u4 4),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 Z2950 57),Z7442,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u10 Z683 10),(R (R Z4752 u8 8) u72 72),(R u10 Z683 10),(R u10 Z683 10)⟩,⟨Z1508,(R Z6009 u4 4),Z1508,Z1508⟩,⟨Z2443,Z6918,Z2443,Z2443⟩,⟨Z3205,(R (R Z7582 u21 21) u85 85),Z3205,Z3205⟩⟩,⟨⟨(R Z802 u8 8),(R (R Z4885 u8 8) u72 72),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1647,Z6270,Z1647,Z1647⟩,⟨(R u116 Z2674 116),Z7057,(R u116 Z2674 116),(R u116 Z2674 116)⟩,⟨Z3339,Z7806,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3696,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1139,Z5366,Z1139,Z1139⟩,⟨Z2045,Z6680,Z2045,Z2045⟩,⟨Z2861,(R (R Z7331 u21 21) u85 85),Z2861,Z2861⟩⟩,⟨⟨(R u10 Z481 10),(R (R Z3998 u8 8) u72 72),(R u10 Z481 10),(R u10 Z481 10)⟩,⟨(R u91 Z1379 91),(R Z5761 u36 36),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2351 u38 38),(R (R (R Z6809 u4 4) u21 21) u85 85),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7487,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z712,(R (R Z4782 u8 8) u72 72),Z712,Z712⟩,⟨Z1534,Z6042,Z1534,Z1534⟩,⟨Z2469,Z6951,Z2469,Z2469⟩,⟨Z3251,(R (R Z7618 u21 21) u85 85),Z3251,Z3251⟩⟩,⟨⟨(R u65 Z866 65),Z4924,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u98 (R Z1762 u97 97) 98),Z6366,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨(R u116 Z2697 116),Z7081,(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z3415,Z7848,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3755,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1182,(R Z5466 u36 36),Z1182,Z1182⟩,⟨(R u44 (R u10 Z2130 10) 44),(R Z6728 u4 4),(R u44 (R u10 Z2130 10) 44),(R u44 (R u10 Z2130 10) 44)⟩,⟨Z2893,Z7372,Z2893,Z2893⟩⟩,⟨⟨(R u44 Z584 44),Z4210,(R u44 Z584 44),(R u44 Z584 44)⟩,⟨(R u27 Z1397 27),Z5869,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R Z2380 u102 102),(R Z6837 u4 4),(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨(R u121 Z3136 121),Z7510,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z750,(R (R Z4819 u8 8) u72 72),Z750,Z750⟩,⟨(R u27 Z1554 27),Z6094,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u121 Z2523 121),Z6973,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3274,Z7662,Z3274,Z3274⟩⟩,⟨⟨Z934,(R Z5014 u36 36),Z934,Z934⟩,⟨(R u116 Z1850 116),(R (R Z6430 u21 21) u85 85),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z2768,(R (R Z7104 u21 21) u85 85),Z2768,Z2768⟩,Z3491⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3820,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R Z1227 u8 8),Z5569,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u44 Z2224 44),(R (R (R Z6766 u4 4) u21 21) u85 85),(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u57 Z2929 57),Z7409,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z666,Z4714,Z666,Z666⟩,⟨(R Z1469 u21 21),(R (R (R Z5980 u4 4) u21 21) u85 85),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2418,(R Z6875 u4 4),Z2418,Z2418⟩,⟨Z3176,Z7554,Z3176,Z3176⟩⟩,⟨⟨Z774,(R (R Z4847 u8 8) u72 72),Z774,Z774⟩,⟨(R u91 Z1597 91),Z6146,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u116 (R u98 Z2581 98) 116),Z7010,(R u116 (R u98 Z2581 98) 116),(R u116 (R u98 Z2581 98) 116)⟩,⟨Z3302,Z7771,Z3302,Z3302⟩⟩,⟨⟨Z1016,Z5116,Z1016,Z1016⟩,⟨(R u101 Z1902 101),Z6569,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R Z2803 u102 102),Z7144,(R Z2803 u102 102),(R Z2803 u102 102)⟩,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3589,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1027,(R Z5138 u36 36),Z1027,Z1027⟩,⟨(R u37 Z1960 37),Z6579,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2808,Z7151,Z2808,Z2808⟩⟩,⟨⟨(R Z272 u38 38),Z3837,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1240,Z5601,Z1240,Z1240⟩,⟨(R u44 Z2233 44),(R Z6773 u4 4),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z2934 121),(R (R Z7415 u21 21) u85 85),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u10 Z672 10),(R (R Z4737 u8 8) u72 72),(R u10 Z672 10),(R u10 Z672 10)⟩,⟨Z1483,(R Z5988 u4 4),Z1483,Z1483⟩,⟨Z2432,(R Z6883 u4 4),Z2432,Z2432⟩,⟨Z3187,Z7566,Z3187,Z3187⟩⟩,⟨⟨Z780,(R (R Z4856 u8 8) u72 72),Z780,Z780⟩,⟨Z1621,Z6164,Z1621,Z1621⟩,⟨Z2606,Z7024,Z2606,Z2606⟩,⟨Z3309,Z7784,Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3651,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1112,Z5188,Z1112,Z1112⟩,⟨(R u101 Z1998 101),Z6619,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2845,Z7315,Z2845,Z2845⟩⟩,⟨⟨Z352,Z3882,Z352,Z352⟩,⟨(R u10 Z1324 10),Z5732,(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨(R u101 Z2310 101),(R Z6794 u4 4),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z2975 121),Z7459,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u10 Z688 10),(R (R (R Z4758 u8 8) u36 36) u72 72),(R u10 Z688 10),(R u10 Z688 10)⟩,⟨Z1516,(R Z6020 u4 4),Z1516,Z1516⟩,⟨(R u44 Z2448 44),Z6927,(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3210,(R (R Z7597 u21 21) u85 85),Z3210,Z3210⟩⟩,⟨⟨Z810,(R (R Z4901 u8 8) u72 72),Z810,Z810⟩,⟨Z1652,Z6288,Z1652,Z1652⟩,⟨(R u116 Z2680 116),Z7066,(R u116 Z2680 116),(R u116 Z2680 116)⟩,⟨Z3376,Z7815,Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z88,Z3739,Z88,Z88⟩,⟨(R Z1144 u85 85),(R Z5433 u36 36),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R (R Z2061 u72 72) u102 102),Z6710,(R (R Z2061 u72 72) u102 102),(R (R Z2061 u72 72) u102 102)⟩,⟨Z2869,Z7338,Z2869,Z2869⟩⟩,⟨⟨(R u91 Z541 91),(R (R Z4018 u8 8) u72 72),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1384 91),(R Z5773 u36 36),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2359,(R (R (R Z6816 u4 4) u21 21) u85 85),Z2359,Z2359⟩,⟨Z3052,(R (R Z7493 u21 21) u85 85),Z3052,Z3052⟩⟩,⟨⟨(R Z720 u74 74),(R (R (R Z4803 u8 8) u36 36) u72 72),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1541,Z6056,Z1541,Z1541⟩,⟨Z2477,Z6958,Z2477,Z2477⟩,⟨Z3262,(R (R Z7625 u21 21) u85 85),Z3262,Z3262⟩⟩,⟨⟨Z901,(R Z4956 u36 36),Z901,Z901⟩,⟨(R Z1787 u36 36),Z6392,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u37 Z2706 37),Z7087,(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3443⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3778,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R Z1195 u85 85),Z5487,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u44 Z2172 44),(R Z6734 u4 4),(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨(R u116 Z2898 116),Z7387,(R u116 Z2898 116),(R u116 Z2898 116)⟩⟩,⟨⟨(R (R Z614 u74 74) u108 108),(R Z4330 u36 36),(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨(R u27 Z1402 27),(R Z5960 u4 4),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2392,(R Z6854 u4 4),Z2392,Z2392⟩,⟨(R u121 Z3144 121),Z7533,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z757,(R (R Z4825 u8 8) u72 72),Z757,Z757⟩,⟨(R u27 Z1565 27),Z6108,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R (R Z2562 u34 34) u52 52),Z6980,(R (R Z2562 u34 34) u52 52),(R (R Z2562 u34 34) u52 52)⟩,⟨Z3283,Z7676,Z3283,Z3283⟩⟩,⟨⟨(R u91 Z967 91),Z5084,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u116 (R u98 Z1860 98) 116),(R (R Z6444 u21 21) u85 85),(R u116 (R u98 Z1860 98) 116),(R u116 (R u98 Z1860 98) 116)⟩,⟨(R Z2779 u38 38),Z7112,(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3539⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3602,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1032,Z5143,Z1032,Z1032⟩,⟨(R u37 Z1970 37),Z6592,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2824,Z7164,Z2824,Z2824⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z3859,(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨(R Z1252 u72 72),Z5625,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u44 Z2246 44),(R Z6778 u4 4),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u121 Z2940 121),(R (R Z7421 u21 21) u85 85),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u10 Z676 10),(R (R (R Z4741 u8 8) u36 36) u72 72),(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R Z1499 u85 85),(R Z5996 u4 4),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u44 Z2436 44),Z6892,(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3196,(R (R Z7572 u21 21) u85 85),Z3196,Z3196⟩⟩,⟨⟨Z787,(R (R (R Z4861 u8 8) u36 36) u72 72),Z787,Z787⟩,⟨Z1630,Z6248,Z1630,Z1630⟩,⟨(R u116 Z2621 116),Z7030,(R u116 Z2621 116),(R u116 Z2621 116)⟩,⟨Z3313,Z7789,Z3313,Z3313⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3668,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1132,Z5221,Z1132,Z1132⟩,⟨Z2011,Z6625,Z2011,Z2011⟩,⟨Z2853,(R (R Z7321 u21 21) u85 85),Z2853,Z2853⟩⟩,⟨⟨(R u10 (R u1 Z415 1) 10),Z3891,(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨(R Z1357 u74 74),Z5737,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R u101 Z2317 101),(R Z6800 u4 4),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z2979 121),Z7465,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z699,(R (R Z4764 u8 8) u72 72),Z699,Z699⟩,⟨Z1521,(R Z6024 u4 4),Z1521,Z1521⟩,⟨(R u44 Z2452 44),Z6937,(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3234,(R (R Z7603 u21 21) u85 85),Z3234,Z3234⟩⟩,⟨⟨Z822,Z4908,Z822,Z822⟩,⟨Z1658,(R (R Z6300 u21 21) u85 85),Z1658,Z1658⟩,⟨(R u116 Z2686 116),Z7070,(R u116 Z2686 116),(R u116 Z2686 116)⟩,⟨Z3384,Z7835,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3746,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1148,Z5443,Z1148,Z1148⟩,⟨Z2086,(R Z6717 u4 4),Z2086,Z2086⟩,⟨Z2879,Z7351,Z2879,Z2879⟩⟩,⟨⟨(R u91 Z550 91),(R (R Z4042 u8 8) u72 72),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1389 91),Z5822,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2367,(R Z6823 u4 4),Z2367,Z2367⟩,⟨Z3105,(R (R Z7499 u21 21) u85 85),Z3105,Z3105⟩⟩,⟨⟨Z726,(R (R Z4810 u8 8) u72 72),Z726,Z726⟩,⟨Z1547,Z6070,Z1547,Z1547⟩,⟨(R Z2484 u108 108),(R (R Z6963 u21 21) u85 85),(R Z2484 u108 108),(R Z2484 u108 108)⟩,⟨Z3266,Z7640,Z3266,Z3266⟩⟩,⟨⟨Z909,Z4964,Z909,Z909⟩,⟨(R Z1813 u97 97),(R (R Z6414 u21 21) u85 85),(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u101 Z2734 101),Z7093,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3463⟩⟩,⟨⟨⟨(R Z192 u72 72),Z3792,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1199,Z5508,Z1199,Z1199⟩,⟨Z2207,(R Z6739 u4 4),Z2207,Z2207⟩,⟨(R u116 Z2903 116),Z7395,(R u116 Z2903 116),(R u116 Z2903 116)⟩⟩,⟨⟨Z621,Z4538,Z621,Z621⟩,⟨(R u91 Z1424 91),(R Z5969 u4 4),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2402,(R Z6860 u4 4),Z2402,Z2402⟩,⟨Z3158,Z7538,Z3158,Z3158⟩⟩,⟨⟨Z765,(R (R Z4831 u8 8) u72 72),Z765,Z765⟩,⟨(R u91 Z1584 91),(R (R Z6118 u21 21) u85 85),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u116 Z2568 116),Z6990,(R u116 Z2568 116),(R u116 Z2568 116)⟩,⟨Z3291,Z7697,Z3291,Z3291⟩⟩,⟨⟨(R u91 Z980 91),Z5094,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1881 37),Z6472,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2786,Z7119,Z2786,Z2786⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3615,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1036,Z5161,Z1036,Z1036⟩,⟨(R u37 Z1974 37),Z6600,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2831,Z7171,Z2831,Z2831⟩⟩,⟨⟨(R Z322 u8 8),Z3868,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5656,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u37 Z2278 37),(R Z6784 u4 4),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2944 121),Z7431,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z680,(R (R Z4749 u8 8) u72 72),Z680,Z680⟩,⟨Z1505,(R Z6006 u4 4),Z1505,Z1505⟩,⟨(R u44 Z2440 44),Z6898,(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3201,(R (R Z7577 u21 21) u85 85),Z3201,Z3201⟩⟩,⟨⟨(R Z799 u8 8),(R (R (R Z4867 u8 8) u36 36) u72 72),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1641,Z6260,Z1641,Z1641⟩,⟨(R u116 Z2630 116),Z7054,(R u116 Z2630 116),(R u116 Z2630 116)⟩,⟨Z3317,Z7796,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3691,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1136,Z5287,Z1136,Z1136⟩,⟨(R (R Z2035 u8 8) u38 38),Z6664,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨Z2857,(R (R Z7327 u21 21) u85 85),Z2857,Z2857⟩⟩,⟨⟨(R Z455 u74 74),(R (R Z3982 u8 8) u72 72),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u27 Z1368 27),Z5749,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨Z2329,(R Z6805 u4 4),Z2329,Z2329⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7480,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z706,(R (R Z4772 u8 8) u72 72),Z706,Z706⟩,⟨Z1528,Z6032,Z1528,Z1528⟩,⟨Z2463,Z6947,Z2463,Z2463⟩,⟨Z3245,(R (R Z7609 u21 21) u85 85),Z3245,Z3245⟩⟩,⟨⟨(R Z829 u72 72),Z4917,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u102 102),(R (R Z6351 u21 21) u85 85),(R (R u98 (R Z1759 u97 97) 98) u102 102),(R (R u98 (R Z1759 u97 97) 98) u102 102)⟩,⟨(R u116 Z2694 116),Z7077,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3390,Z7842,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3752,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1168,Z5462,Z1168,Z1168⟩,⟨(R u121 Z2106 121),(R Z6722 u4 4),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u116 Z2890 116),Z7368,(R u116 Z2890 116),(R u116 Z2890 116)⟩⟩,⟨⟨Z565,Z4146,Z565,Z565⟩,⟨(R u91 Z1393 91),Z5850,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2376 u102 102),(R Z6830 u4 4),(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨(R u57 Z3117 57),Z7506,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z733,(R (R Z4814 u8 8) u72 72),Z733,Z733⟩,⟨Z1551,Z6084,Z1551,Z1551⟩,⟨(R u57 Z2493 57),(R (R Z6969 u21 21) u85 85),(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3270,Z7657,Z3270,Z3270⟩⟩,⟨⟨Z931,Z5005,Z931,Z931⟩,⟨(R u98 Z1845 98),(R (R Z6425 u21 21) u85 85),(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨Z2753,(R (R Z7099 u21 21) u85 85),Z2753,Z2753⟩,Z3472⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3816,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1206,(R Z5547 u36 36),Z1206,Z1206⟩,⟨(R Z2220 u108 108),(R Z6746 u4 4),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u57 Z2916 57),Z7399,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z643,Z4621,Z643,Z643⟩,⟨(R u91 Z1428 91),(R Z5975 u4 4),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2407,(R Z6871 u4 4),Z2407,Z2407⟩,⟨Z3173,Z7544,Z3173,Z3173⟩⟩,⟨⟨Z771,(R (R Z4837 u8 8) u72 72),Z771,Z771⟩,⟨(R u91 Z1591 91),Z6138,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u116 Z2578 116),Z7006,(R u116 Z2578 116),(R u116 Z2578 116)⟩,⟨Z3298,Z7703,Z3298,Z3298⟩⟩,⟨⟨(R (R Z1012 u4 4) u52 52),Z5101,(R (R Z1012 u4 4) u52 52),(R (R Z1012 u4 4) u52 52)⟩,⟨(R u101 Z1896 101),Z6497,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2797,Z7140,Z2797,Z2797⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3644,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1108,Z5174,Z1108,Z1108⟩,⟨(R u101 Z1988 101),Z6608,(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨Z2836,Z7301,Z2836,Z2836⟩⟩,⟨⟨(R Z347 u72 72),Z3876,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5713 u36 36),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u37 Z2296 37),(R Z6790 u4 4),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u57 Z2951 57),Z7453,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u10 Z684 10),(R (R Z4754 u8 8) u72 72),(R u10 Z684 10),(R u10 Z684 10)⟩,⟨Z1509,(R Z6010 u4 4),Z1509,Z1509⟩,⟨Z2444,(R (R Z6919 u21 21) u85 85),Z2444,Z2444⟩,⟨Z3206,(R (R Z7583 u21 21) u85 85),Z3206,Z3206⟩⟩,⟨⟨(R Z803 u8 8),(R (R Z4886 u8 8) u72 72),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1648,Z6276,Z1648,Z1648⟩,⟨(R u116 Z2675 116),Z7059,(R u116 Z2675 116),(R u116 Z2675 116)⟩,⟨Z3341,Z7807,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3703,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z1140,Z5390,Z1140,Z1140⟩,⟨Z2054,Z6682,Z2054,Z2054⟩,⟨Z2862,Z7332,Z2862,Z2862⟩⟩,⟨⟨(R u10 Z482 10),(R (R Z4002 u8 8) u72 72),(R u10 Z482 10),(R u10 Z482 10)⟩,⟨(R u91 Z1380 91),(R Z5765 u36 36),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2353 u38 38),(R (R (R Z6810 u4 4) u21 21) u85 85),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7488,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z713,(R (R (R Z4789 u8 8) u36 36) u72 72),Z713,Z713⟩,⟨Z1535,Z6046,Z1535,Z1535⟩,⟨Z2470,Z6953,Z2470,Z2470⟩,⟨Z3257,(R (R Z7620 u21 21) u85 85),Z3257,Z3257⟩⟩,⟨⟨(R Z878 u85 85),Z4926,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),Z6368,(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,⟨(R u116 Z2698 116),(R (R Z7082 u21 21) u85 85),(R u116 Z2698 116),(R u116 Z2698 116)⟩,⟨Z3417,Z7852,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3756,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1183,(R Z5469 u36 36),Z1183,Z1183⟩,⟨(R u98 Z2148 98),(R Z6729 u4 4),(R u98 Z2148 98),(R u98 Z2148 98)⟩,⟨Z2894,Z7374,Z2894,Z2894⟩⟩,⟨⟨Z596,Z4226,Z596,Z596⟩,⟨(R u27 Z1398 27),Z5870,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2381 u102 102),(R Z6848 u4 4),(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨(R u121 Z3137 121),Z7516,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z752,(R (R Z4820 u8 8) u72 72),Z752,Z752⟩,⟨(R u27 Z1558 27),Z6095,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u121 Z2529 121),Z6974,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3275,Z7664,Z3275,Z3275⟩⟩,⟨⟨Z935,(R Z5018 u36 36),Z935,Z935⟩,⟨Z1851,(R (R Z6438 u21 21) u85 85),Z1851,Z1851⟩,⟨(R Z2774 u38 38),(R (R Z7105 u21 21) u85 85),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3495⟩⟩,⟨⟨⟨Z247,Z3823,Z247,Z247⟩,⟨Z1228,Z5570,Z1228,Z1228⟩,⟨(R u44 Z2226 44),(R Z6767 u4 4),(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u121 Z2930 121),Z7410,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z668,Z4722,Z668,Z668⟩,⟨Z1470,(R Z5981 u4 4),Z1470,Z1470⟩,⟨Z2427,(R Z6876 u4 4),Z2427,Z2427⟩,⟨Z3178,Z7558,Z3178,Z3178⟩⟩,⟨⟨Z775,(R (R (R Z4849 u8 8) u36 36) u72 72),Z775,Z775⟩,⟨(R u91 Z1598 91),Z6150,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u116 (R u98 Z2583 98) 116),Z7011,(R u116 (R u98 Z2583 98) 116),(R u116 (R u98 Z2583 98) 116)⟩,⟨Z3303,Z7773,Z3303,Z3303⟩⟩,⟨⟨Z1021,(R Z5117 u36 36),Z1021,Z1021⟩,⟨(R u101 Z1903 101),Z6571,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R Z2804 u102 102),Z7146,(R Z2804 u102 102),(R Z2804 u102 102)⟩,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3591,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u116 Z1028 116),Z5139,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u37 Z1961 37),Z6580,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2811,Z7160,Z2811,Z2811⟩⟩,⟨⟨(R Z294 u72 72),Z3840,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R Z1248 u72 72),Z5606,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u44 Z2236 44),(R Z6774 u4 4),(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u121 Z2935 121),(R (R Z7417 u21 21) u85 85),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z673,(R (R Z4738 u8 8) u72 72),Z673,Z673⟩,⟨(R Z1494 u85 85),(R Z5993 u4 4),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2433,Z6887,Z2433,Z2433⟩,⟨Z3192,(R (R Z7567 u21 21) u85 85),Z3192,Z3192⟩⟩,⟨⟨Z781,(R (R Z4857 u8 8) u72 72),Z781,Z781⟩,⟨Z1622,Z6238,Z1622,Z1622⟩,⟨Z2613,Z7025,Z2613,Z2613⟩,⟨Z3310,Z7785,Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3661,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1113,Z5191,Z1113,Z1113⟩,⟨(R u101 Z1999 101),Z6620,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2847,Z7317,Z2847,Z2847⟩⟩,⟨⟨Z406,Z3883,Z406,Z406⟩,⟨Z1329,Z5734,Z1329,Z1329⟩,⟨(R u101 Z2311 101),(R Z6795 u4 4),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z2976 121),Z7460,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u10 Z689 10),(R (R Z4759 u8 8) u72 72),(R u10 Z689 10),(R u10 Z689 10)⟩,⟨Z1517,(R Z6021 u4 4),Z1517,Z1517⟩,⟨Z2449,Z6929,Z2449,Z2449⟩,⟨Z3211,(R (R Z7599 u21 21) u85 85),Z3211,Z3211⟩⟩,⟨⟨Z815,(R (R Z4902 u8 8) u72 72),Z815,Z815⟩,⟨Z1653,Z6292,Z1653,Z1653⟩,⟨(R u116 Z2683 116),Z7067,(R u116 Z2683 116),(R u116 Z2683 116)⟩,⟨Z3378,Z7816,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3742,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1145 u85 85),Z5435,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R (R Z2063 u72 72) u102 102),Z6712,(R (R Z2063 u72 72) u102 102),(R (R Z2063 u72 72) u102 102)⟩,⟨Z2873,Z7340,Z2873,Z2873⟩⟩,⟨⟨(R u91 Z544 91),(R (R Z4022 u8 8) u72 72),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1385 91),(R Z5784 u36 36),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2361,(R (R (R Z6817 u4 4) u21 21) u85 85),Z2361,Z2361⟩,⟨(R Z3074 u52 52),(R (R Z7495 u21 21) u85 85),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z721,(R (R Z4805 u8 8) u72 72),Z721,Z721⟩,⟨Z1542,Z6065,Z1542,Z1542⟩,⟨Z2481,(R (R Z6959 u21 21) u85 85),Z2481,Z2481⟩,⟨Z3263,(R (R Z7626 u21 21) u85 85),Z3263,Z3263⟩⟩,⟨⟨Z905,Z4959,Z905,Z905⟩,⟨(R Z1788 u36 36),(R (R Z6402 u21 21) u85 85),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u37 Z2708 37),Z7089,(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3445⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3786,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R Z1196 u85 85),Z5493,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u44 Z2175 44),(R (R (R Z6735 u4 4) u21 21) u85 85),(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨Z2900,Z7389,Z2900,Z2900⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z4341,(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨(R u91 Z1421 91),(R Z5965 u4 4),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2394,(R Z6855 u4 4),Z2394,Z2394⟩,⟨(R u121 Z3149 121),Z7534,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z758,(R (R Z4826 u8 8) u72 72),Z758,Z758⟩,⟨(R u27 Z1566 27),Z6110,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R (R Z2564 u34 34) u52 52),Z6981,(R (R Z2564 u34 34) u52 52),(R (R Z2564 u34 34) u52 52)⟩,⟨Z3285,Z7679,Z3285,Z3285⟩⟩,⟨⟨(R u91 Z971 91),Z5089,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u116 Z1863 116),(R (R Z6446 u21 21) u85 85),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨Z2781,Z7113,Z2781,Z2781⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3604,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u116 Z1033 116),Z5144,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R u37 Z1971 37),Z6594,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2827,Z7165,Z2827,Z2827⟩⟩,⟨⟨Z300,Z3860,Z300,Z300⟩,⟨(R Z1253 u72 72),Z5630,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u44 (R Z2247 u36 36) 44),(R Z6779 u4 4),(R u44 (R Z2247 u36 36) 44),(R u44 (R Z2247 u36 36) 44)⟩,⟨(R u121 Z2941 121),(R (R Z7422 u21 21) u85 85),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u10 Z677 10),(R (R Z4743 u8 8) u72 72),(R u10 Z677 10),(R u10 Z677 10)⟩,⟨Z1500,(R Z5997 u4 4),Z1500,Z1500⟩,⟨Z2437,Z6893,Z2437,Z2437⟩,⟨Z3198,(R (R Z7573 u21 21) u85 85),Z3198,Z3198⟩⟩,⟨⟨Z789,(R (R (R Z4863 u8 8) u36 36) u72 72),Z789,Z789⟩,⟨Z1632,Z6250,Z1632,Z1632⟩,⟨(R u116 Z2623 116),Z7034,(R u116 Z2623 116),(R u116 Z2623 116)⟩,⟨Z3314,Z7790,Z3314,Z3314⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3670,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨Z1133,Z5239,Z1133,Z1133⟩,⟨(R (R Z2032 u36 36) u38 38),Z6627,(R (R Z2032 u36 36) u38 38),(R (R Z2032 u36 36) u38 38)⟩,⟨Z2854,(R (R Z7323 u21 21) u85 85),Z2854,Z2854⟩⟩,⟨⟨(R u1 Z417 1),(R (R Z3974 u8 8) u72 72),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R Z1358 u74 74),Z5745,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u101 Z2320 101),(R Z6801 u4 4),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z2980 121),Z7466,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z700,(R (R Z4769 u8 8) u72 72),Z700,Z700⟩,⟨Z1524,(R Z6026 u4 4),Z1524,Z1524⟩,⟨(R u44 Z2453 44),Z6938,(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨Z3237,(R (R Z7604 u21 21) u85 85),Z3237,Z3237⟩⟩,⟨⟨Z826,Z4910,Z826,Z826⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6317,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u116 Z2688 116),Z7071,(R u116 Z2688 116),(R u116 Z2688 116)⟩,⟨Z3385,Z7836,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3747,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1154,Z5452,Z1154,Z1154⟩,⟨(R u121 Z2093 121),(R (R (R Z6718 u4 4) u21 21) u85 85),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u116 Z2886 116),Z7362,(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨(R u91 Z554 91),(R (R Z4046 u8 8) u72 72),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1390 91),Z5829,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2368,(R Z6824 u4 4),Z2368,Z2368⟩,⟨(R u57 Z3106 57),Z7501,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z728,(R (R Z4811 u8 8) u72 72),Z728,Z728⟩,⟨Z1548,Z6071,Z1548,Z1548⟩,⟨(R Z2486 u108 108),(R (R Z6965 u21 21) u85 85),(R Z2486 u108 108),(R Z2486 u108 108)⟩,⟨Z3267,Z7652,Z3267,Z3267⟩⟩,⟨⟨Z916,Z4965,Z916,Z916⟩,⟨(R Z1814 u97 97),(R (R Z6416 u21 21) u85 85),(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u101 Z2738 101),(R (R Z7095 u21 21) u85 85),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3469⟩⟩,⟨⟨⟨(R Z193 u72 72),Z3810,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1201,Z5519,Z1201,Z1201⟩,⟨Z2214,(R Z6742 u4 4),Z2214,Z2214⟩,⟨(R u116 Z2904 116),Z7396,(R u116 Z2904 116),(R u116 Z2904 116)⟩⟩,⟨⟨Z639,Z4542,Z639,Z639⟩,⟨(R u91 Z1425 91),(R Z5971 u4 4),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2403,(R Z6861 u4 4),Z2403,Z2403⟩,⟨Z3166,Z7540,Z3166,Z3166⟩⟩,⟨⟨Z766,(R (R Z4833 u8 8) u72 72),Z766,Z766⟩,⟨(R u91 Z1585 91),Z6134,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u116 (R u98 Z2570 98) 116),Z7001,(R u116 (R u98 Z2570 98) 116),(R u116 (R u98 Z2570 98) 116)⟩,⟨Z3292,Z7699,Z3292,Z3292⟩⟩,⟨⟨Z989,Z5095,Z989,Z989⟩,⟨(R u37 Z1885 37),Z6476,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2788,Z7126,Z2788,Z2788⟩,Z3551⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3616,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1095,Z5165,Z1095,Z1095⟩,⟨(R u101 Z1985 101),Z6605,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨Z2832,(R (R Z7294 u21 21) u85 85),Z2832,Z2832⟩⟩,⟨⟨(R Z323 u8 8),Z3873,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5691,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u37 Z2284 37),(R Z6785 u4 4),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 Z2945 121),Z7432,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z681,(R (R Z4750 u8 8) u72 72),Z681,Z681⟩,⟨Z1506,(R Z6007 u4 4),Z1506,Z1506⟩,⟨(R u44 Z2441 44),Z6899,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3203,(R (R Z7579 u21 21) u85 85),Z3203,Z3203⟩⟩,⟨⟨Z800,(R (R Z4876 u8 8) u72 72),Z800,Z800⟩,⟨Z1642,Z6263,Z1642,Z1642⟩,⟨Z2632,(R (R Z7055 u21 21) u85 85),Z2632,Z2632⟩,⟨Z3327,Z7803,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3692,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨Z1137,Z5288,Z1137,Z1137⟩,⟨(R (R Z2036 u8 8) u36 36),Z6666,(R (R Z2036 u8 8) u36 36),(R (R Z2036 u8 8) u36 36)⟩,⟨Z2858,(R (R Z7329 u21 21) u85 85),Z2858,Z2858⟩⟩,⟨⟨(R u10 Z475 10),(R (R Z3990 u8 8) u72 72),(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u27 Z1377 27),Z5750,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2341,(R (R (R Z6806 u4 4) u21 21) u85 85),Z2341,Z2341⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7482,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z707,(R (R Z4773 u8 8) u72 72),Z707,Z707⟩,⟨Z1529,Z6038,Z1529,Z1529⟩,⟨Z2464,Z6948,Z2464,Z2464⟩,⟨Z3246,(R (R Z7610 u21 21) u85 85),Z3246,Z3246⟩⟩,⟨⟨(R u1 Z840 1),Z4920,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u102 102),Z6356,(R (R u98 (R Z1760 u97 97) 98) u102 102),(R (R u98 (R Z1760 u97 97) 98) u102 102)⟩,⟨(R u116 Z2695 116),Z7079,(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3412,Z7846,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3753,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1174 u21 21),Z5463,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨Z2117,(R Z6723 u4 4),Z2117,Z2117⟩,⟨(R u116 Z2891 116),Z7369,(R u116 Z2891 116),(R u116 Z2891 116)⟩⟩,⟨⟨(R u44 (R u10 Z569 10) 44),Z4182,(R u44 (R u10 Z569 10) 44),(R u44 (R u10 Z569 10) 44)⟩,⟨(R u27 Z1395 27),Z5851,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2377 u102 102),(R Z6833 u4 4),(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨(R u57 Z3118 57),Z7507,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z739,(R (R Z4815 u8 8) u72 72),Z739,Z739⟩,⟨Z1552,Z6090,Z1552,Z1552⟩,⟨(R u121 Z2516 121),(R (R Z6970 u21 21) u85 85),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3271,Z7658,Z3271,Z3271⟩⟩,⟨⟨Z932,Z5008,Z932,Z932⟩,⟨(R u116 (R u98 Z1847 98) 116),(R (R Z6426 u21 21) u85 85),(R u116 (R u98 Z1847 98) 116),(R u116 (R u98 Z1847 98) 116)⟩,⟨Z2755,(R (R Z7101 u21 21) u85 85),Z2755,Z2755⟩,Z3475⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z3817,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R Z1224 u8 8),Z5559,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R Z2221 u108 108),(R Z6747 u4 4),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u57 Z2926 57),Z7403,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z648,Z4666,Z648,Z648⟩,⟨(R u91 Z1430 91),(R Z5976 u4 4),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2414,(R Z6872 u4 4),Z2414,Z2414⟩,⟨Z3174,Z7545,Z3174,Z3174⟩⟩,⟨⟨Z772,(R (R Z4838 u8 8) u72 72),Z772,Z772⟩,⟨(R u91 Z1592 91),Z6139,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u116 (R u98 Z2579 98) 116),Z7007,(R u116 (R u98 Z2579 98) 116),(R u116 (R u98 Z2579 98) 116)⟩,⟨Z3299,Z7704,Z3299,Z3299⟩⟩,⟨⟨(R (R Z1014 u4 4) u52 52),Z5111,(R (R Z1014 u4 4) u52 52),(R (R Z1014 u4 4) u52 52)⟩,⟨(R u101 Z1897 101),Z6500,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R Z2800 u102 102),Z7142,(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3645,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1109,Z5175,Z1109,Z1109⟩,⟨(R u101 Z1995 101),Z6610,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2840,(R (R Z7307 u21 21) u85 85),Z2840,Z2840⟩⟩,⟨⟨(R Z348 u72 72),Z3879,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5714 u36 36),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2299,(R Z6791 u4 4),Z2299,Z2299⟩,⟨(R u57 Z2953 57),Z7455,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z685,(R (R Z4755 u8 8) u72 72),Z685,Z685⟩,⟨Z1510,(R Z6011 u4 4),Z1510,Z1510⟩,⟨Z2445,Z6920,Z2445,Z2445⟩,⟨Z3207,(R (R Z7585 u21 21) u85 85),Z3207,Z3207⟩⟩,⟨⟨Z804,(R (R Z4887 u8 8) u72 72),Z804,Z804⟩,⟨Z1649,Z6282,Z1649,Z1649⟩,⟨(R u116 Z2676 116),Z7060,(R u116 Z2676 116),(R u116 Z2676 116)⟩,⟨Z3372,Z7809,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3719,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1141,(R Z5421 u36 36),Z1141,Z1141⟩,⟨(R Z2058 u102 102),Z6684,(R Z2058 u102 102),(R Z2058 u102 102)⟩,⟨Z2863,Z7334,Z2863,Z2863⟩⟩,⟨⟨(R u10 Z483 10),(R (R Z4006 u8 8) u72 72),(R u10 Z483 10),(R u10 Z483 10)⟩,⟨(R u91 Z1381 91),(R Z5766 u36 36),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2354 u38 38),(R (R (R Z6812 u4 4) u21 21) u85 85),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7489 u21 21) u85 85),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z717,(R (R Z4799 u8 8) u72 72),Z717,Z717⟩,⟨Z1538,Z6048,Z1538,Z1538⟩,⟨Z2471,Z6954,Z2471,Z2471⟩,⟨Z3258,(R (R Z7621 u21 21) u85 85),Z3258,Z3258⟩⟩,⟨⟨Z883,(R Z4927 u36 36),Z883,Z883⟩,⟨Z1765,Z6372,Z1765,Z1765⟩,⟨(R u116 Z2699 116),Z7083,(R u116 Z2699 116),(R u116 Z2699 116)⟩,Z3418⟩⟩,⟨⟨⟨Z139,Z3757,Z139,Z139⟩,⟨Z1184,(R Z5470 u36 36),Z1184,Z1184⟩,⟨(R u98 Z2160 98),(R Z6730 u4 4),(R u98 Z2160 98),(R u98 Z2160 98)⟩,⟨Z2895,Z7375,Z2895,Z2895⟩⟩,⟨⟨Z608,Z4242,Z608,Z608⟩,⟨(R u27 Z1399 27),Z5871,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2382,(R Z6850 u4 4),Z2382,Z2382⟩,⟨(R u121 Z3138 121),Z7519,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z753,(R (R Z4822 u8 8) u72 72),Z753,Z753⟩,⟨(R u27 Z1559 27),Z6096,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R Z2537 u97 97),Z6976,(R Z2537 u97 97),(R Z2537 u97 97)⟩,⟨Z3277,Z7665,Z3277,Z3277⟩⟩,⟨⟨(R u27 Z941 27),Z5029,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u116 Z1854 116),(R (R Z6440 u21 21) u85 85),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R Z2776 u38 38),(R (R Z7106 u21 21) u85 85),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3508⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),Z3824,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1231,Z5571,Z1231,Z1231⟩,⟨(R u44 Z2227 44),(R Z6768 u4 4),(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u121 Z2931 121),(R (R Z7411 u21 21) u85 85),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z669,(R (R Z4733 u8 8) u72 72),Z669,Z669⟩,⟨(R Z1473 u21 21),(R Z5982 u4 4),(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨Z2429,(R Z6877 u4 4),Z2429,Z2429⟩,⟨Z3180,Z7559,Z3180,Z3180⟩⟩,⟨⟨Z776,(R (R Z4850 u8 8) u72 72),Z776,Z776⟩,⟨Z1606,Z6152,Z1606,Z1606⟩,⟨(R u98 Z2586 98),Z7013,(R u98 Z2586 98),(R u98 Z2586 98)⟩,⟨Z3304,Z7774,Z3304,Z3304⟩⟩,⟨⟨(R u116 Z1022 116),Z5119,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R (R u101 (R Z1904 u97 97) 101) u102 102),Z6572,(R (R u101 (R Z1904 u97 97) 101) u102 102),(R (R u101 (R Z1904 u97 97) 101) u102 102)⟩,⟨(R Z2805 u102 102),Z7147,(R Z2805 u102 102),(R Z2805 u102 102)⟩,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3596,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1029,Z5140,Z1029,Z1029⟩,⟨(R u37 Z1962 37),Z6582,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2813,Z7161,Z2813,Z2813⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3854,(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1249,(R Z5609 u36 36),Z1249,Z1249⟩,⟨(R u44 Z2242 44),(R Z6776 u4 4),(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 Z2936 121),(R (R Z7418 u21 21) u85 85),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z674,(R (R Z4739 u8 8) u72 72),Z674,Z674⟩,⟨(R Z1495 u85 85),(R Z5994 u4 4),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2434,(R (R Z6888 u21 21) u85 85),Z2434,Z2434⟩,⟨Z3194,(R (R Z7569 u21 21) u85 85),Z3194,Z3194⟩⟩,⟨⟨Z783,(R (R Z4858 u8 8) u72 72),Z783,Z783⟩,⟨Z1626,Z6240,Z1626,Z1626⟩,⟨(R Z2616 u52 52),Z7028,(R Z2616 u52 52),(R Z2616 u52 52)⟩,⟨Z3311,Z7786,Z3311,Z3311⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3663,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1114,Z5214,Z1114,Z1114⟩,⟨(R u101 Z2000 101),Z6622,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2851,Z7318,Z2851,Z2851⟩⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z3886,(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨(R Z1354 u74 74),Z5735,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R u101 Z2313 101),(R Z6797 u4 4),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z2977 121),Z7462,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u10 Z690 10),(R (R Z4760 u8 8) u72 72),(R u10 Z690 10),(R u10 Z690 10)⟩,⟨Z1518,(R Z6022 u4 4),Z1518,Z1518⟩,⟨Z2450,Z6930,Z2450,Z2450⟩,⟨Z3219,(R (R Z7600 u21 21) u85 85),Z3219,Z3219⟩⟩,⟨⟨Z816,(R (R Z4903 u8 8) u72 72),Z816,Z816⟩,⟨Z1656,Z6294,Z1656,Z1656⟩,⟨(R u116 Z2684 116),Z7068,(R u116 Z2684 116),(R u116 Z2684 116)⟩,⟨Z3380,Z7817,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3743,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1146 u85 85),Z5436,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u57 Z2070 57),(R Z6713 u4 4),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨Z2874,Z7341,Z2874,Z2874⟩⟩,⟨⟨(R u91 Z546 91),(R (R Z4034 u8 8) u72 72),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1387 91),Z5819,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2362,(R Z6820 u4 4),Z2362,Z2362⟩,⟨(R u116 Z3096 116),(R (R Z7496 u21 21) u85 85),(R u116 Z3096 116),(R u116 Z3096 116)⟩⟩,⟨⟨(R Z723 u74 74),(R (R Z4806 u8 8) u72 72),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1543,Z6066,Z1543,Z1543⟩,⟨(R Z2482 u108 108),(R (R Z6960 u21 21) u85 85),(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3264,(R (R Z7630 u21 21) u85 85),Z3264,Z3264⟩⟩,⟨⟨Z906,Z4962,Z906,Z906⟩,⟨Z1791,(R (R Z6404 u21 21) u85 85),Z1791,Z1791⟩,⟨(R u101 Z2729 101),Z7090,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3446⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3787,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R Z1197 u85 85),Z5506,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u44 Z2179 44),(R Z6736 u4 4),(R u44 Z2179 44),(R u44 Z2179 44)⟩,⟨Z2901,Z7390,Z2901,Z2901⟩⟩,⟨⟨(R (R Z617 u74 74) u108 108),Z4354,(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨(R u91 Z1422 91),(R Z5966 u4 4),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2398,(R Z6857 u4 4),Z2398,Z2398⟩,⟨(R u121 Z3150 121),Z7536,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z759,(R (R Z4827 u8 8) u72 72),Z759,Z759⟩,⟨(R u27 Z1572 27),Z6112,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R (R Z2565 u34 34) u52 52),Z6983,(R (R Z2565 u34 34) u52 52),(R (R Z2565 u34 34) u52 52)⟩,⟨Z3286,Z7680,Z3286,Z3286⟩⟩,⟨⟨(R u91 Z973 91),Z5090,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 Z1879 37),Z6460,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2783,Z7115,Z2783,Z2783⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3613,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u116 Z1034 116),Z5145,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u37 Z1972 37),Z6596,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2829,Z7166,Z2829,Z2829⟩⟩,⟨⟨Z320,Z3861,Z320,Z320⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5636,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u44 (R Z2249 u36 36) 44),(R (R (R Z6780 u4 4) u21 21) u85 85),(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,⟨(R u121 Z2942 121),Z7426,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u10 Z678 10),(R (R Z4744 u8 8) u72 72),(R u10 Z678 10),(R u10 Z678 10)⟩,⟨Z1501,(R Z5999 u4 4),Z1501,Z1501⟩,⟨Z2438,Z6895,Z2438,Z2438⟩,⟨Z3199,(R (R Z7575 u21 21) u85 85),Z3199,Z3199⟩⟩,⟨⟨Z796,(R (R (R Z4864 u8 8) u36 36) u72 72),Z796,Z796⟩,⟨Z1635,Z6252,Z1635,Z1635⟩,⟨(R u116 Z2626 116),Z7035,(R u116 Z2626 116),(R u116 Z2626 116)⟩,⟨Z3315,Z7794,Z3315,Z3315⟩⟩⟩,⟨⟨⟨Z35,Z3689,Z35,Z35⟩,⟨Z1134,(R Z5269 u36 36),Z1134,Z1134⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z6628,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨Z2855,(R (R Z7324 u21 21) u85 85),Z2855,Z2855⟩⟩,⟨⟨(R u65 Z443 65),(R (R Z3975 u8 8) u72 72),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u27 Z1363 27),Z5747,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u101 Z2322 101),(R Z6803 u4 4),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z2981 121),Z7467,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z701,(R (R Z4770 u8 8) u72 72),Z701,Z701⟩,⟨Z1526,(R Z6028 u4 4),Z1526,Z1526⟩,⟨(R u44 Z2454 44),Z6944,(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨Z3239,(R (R Z7606 u21 21) u85 85),Z3239,Z3239⟩⟩,⟨⟨(R Z827 u72 72),(R Z4911 u36 36),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6319,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u116 Z2690 116),Z7073,(R u116 Z2690 116),(R u116 Z2690 116)⟩,⟨Z3386,Z7840,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3749,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1156,Z5460,Z1156,Z1156⟩,⟨(R u121 Z2096 121),(R Z6719 u4 4),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2887,Z7364,Z2887,Z2887⟩⟩,⟨⟨(R u91 Z555 91),Z4095,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1391 91),Z5834,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2371,(R Z6826 u4 4),Z2371,Z2371⟩,⟨(R u57 Z3111 57),Z7503,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z729,(R (R Z4812 u8 8) u72 72),Z729,Z729⟩,⟨Z1549,Z6078,Z1549,Z1549⟩,⟨(R Z2487 u108 108),(R (R Z6966 u21 21) u85 85),(R Z2487 u108 108),(R Z2487 u108 108)⟩,⟨Z3268,Z7654,Z3268,Z3268⟩⟩,⟨⟨Z922,Z4983,Z922,Z922⟩,⟨(R Z1815 u97 97),(R (R Z6418 u21 21) u85 85),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u101 Z2740 101),(R (R Z7096 u21 21) u85 85),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3470⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3811,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1202,(R Z5543 u36 36),Z1202,Z1202⟩,⟨(R Z2217 u108 108),(R Z6743 u4 4),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨Z2905,Z7397,Z2905,Z2905⟩⟩,⟨⟨Z640,Z4546,Z640,Z640⟩,⟨(R u91 Z1426 91),(R Z5973 u4 4),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2404,(R Z6862 u4 4),Z2404,Z2404⟩,⟨Z3167,Z7541,Z3167,Z3167⟩⟩,⟨⟨Z768,(R (R Z4834 u8 8) u72 72),Z768,Z768⟩,⟨(R u91 Z1586 91),Z6136,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u116 Z2571 116),Z7003,(R u116 Z2571 116),(R u116 Z2571 116)⟩,⟨Z3293,Z7700,Z3293,Z3293⟩⟩,⟨⟨Z1000,Z5098,Z1000,Z1000⟩,⟨(R (R u37 Z1888 37) u38 38),Z6484,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2792,Z7137,Z2792,Z2792⟩,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3620,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1106,Z5168,Z1106,Z1106⟩,⟨(R u101 Z1986 101),Z6606,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨Z2833,Z7298,Z2833,Z2833⟩⟩,⟨⟨(R Z324 u8 8),Z3874,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5709 u36 36),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u37 Z2285 37),(R Z6787 u4 4),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 Z2947 57),Z7435,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u10 Z682 10),(R (R Z4751 u8 8) u72 72),(R u10 Z682 10),(R u10 Z682 10)⟩,⟨Z1507,(R Z6008 u4 4),Z1507,Z1507⟩,⟨(R u44 Z2442 44),Z6900,(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3204,(R (R Z7580 u21 21) u85 85),Z3204,Z3204⟩⟩,⟨⟨(R Z801 u8 8),(R (R Z4879 u8 8) u72 72),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1646,Z6264,Z1646,Z1646⟩,⟨Z2646,Z7056,Z2646,Z2646⟩,⟨Z3331,Z7805,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3694,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1138,Z5291,Z1138,Z1138⟩,⟨(R (R (R Z2037 u8 8) u36 36) u38 38),Z6670,(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R (R Z2037 u8 8) u36 36) u38 38)⟩,⟨Z2859,(R (R Z7330 u21 21) u85 85),Z2859,Z2859⟩⟩,⟨⟨(R u10 Z480 10),(R (R Z3994 u8 8) u72 72),(R u10 Z480 10),(R u10 Z480 10)⟩,⟨(R u91 Z1378 91),(R Z5757 u36 36),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2350 u38 38),(R (R (R Z6807 u4 4) u21 21) u85 85),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7486,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z711,(R (R Z4777 u8 8) u72 72),Z711,Z711⟩,⟨Z1530,Z6040,Z1530,Z1530⟩,⟨Z2465,Z6950,Z2465,Z2465⟩,⟨Z3247,(R (R Z7611 u21 21) u85 85),Z3247,Z3247⟩⟩,⟨⟨(R u65 Z859 65),Z4922,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u102 102),Z6360,(R (R u98 (R Z1761 u97 97) 98) u102 102),(R (R u98 (R Z1761 u97 97) 98) u102 102)⟩,⟨(R u116 Z2696 116),Z7080,(R u116 Z2696 116),(R u116 Z2696 116)⟩,⟨Z3413,Z7847,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3754,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1180,(R Z5465 u36 36),Z1180,Z1180⟩,⟨(R u44 Z2129 44),(R Z6726 u4 4),(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨(R u116 Z2892 116),Z7371,(R u116 Z2892 116),(R u116 Z2892 116)⟩⟩,⟨⟨(R u44 (R u10 Z578 10) 44),Z4199,(R u44 (R u10 Z578 10) 44),(R u44 (R u10 Z578 10) 44)⟩,⟨(R u27 Z1396 27),Z5852,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R Z2379 u102 102),(R Z6834 u4 4),(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨(R u121 Z3132 121),Z7509,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z749,(R (R (R Z4816 u8 8) u36 36) u72 72),Z749,Z749⟩,⟨Z1553,Z6092,Z1553,Z1553⟩,⟨(R u121 Z2519 121),Z6971,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3273,Z7661,Z3273,Z3273⟩⟩,⟨⟨Z933,(R Z5013 u36 36),Z933,Z933⟩,⟨(R u98 Z1848 98),(R (R Z6428 u21 21) u85 85),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z2764,(R (R Z7102 u21 21) u85 85),Z2764,Z2764⟩,Z3489⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3818,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R Z1225 u8 8),Z5568,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2222,(R Z6765 u4 4),Z2222,Z2222⟩,⟨(R u57 Z2927 57),Z7408,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z665,Z4710,Z665,Z665⟩,⟨Z1447,(R (R (R Z5978 u4 4) u21 21) u85 85),Z1447,Z1447⟩,⟨Z2415,(R Z6873 u4 4),Z2415,Z2415⟩,⟨Z3175,Z7552,Z3175,Z3175⟩⟩,⟨⟨Z773,(R (R Z4845 u8 8) u72 72),Z773,Z773⟩,⟨(R u91 Z1596 91),Z6140,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u116 Z2580 116),Z7008,(R u116 Z2580 116),(R u116 Z2580 116)⟩,⟨Z3300,Z7770,Z3300,Z3300⟩⟩,⟨⟨(R (R Z1015 u4 4) u52 52),Z5115,(R (R Z1015 u4 4) u52 52),(R (R Z1015 u4 4) u52 52)⟩,⟨(R u101 Z1901 101),Z6526,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R Z2802 u102 102),Z7143,(R Z2802 u102 102),(R Z2802 u102 102)⟩,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3647,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1110,Z5177,Z1110,Z1110⟩,⟨(R u101 Z1996 101),Z6612,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2841,Z7312,Z2841,Z2841⟩⟩,⟨⟨(R Z349 u72 72),Z3880,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1307,Z5725,Z1307,Z1307⟩,⟨(R u101 Z2304 101),(R Z6792 u4 4),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z2973 121),Z7456,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z686,(R (R Z4756 u8 8) u72 72),Z686,Z686⟩,⟨Z1513,(R Z6012 u4 4),Z1513,Z1513⟩,⟨(R u44 Z2446 44),Z6923,(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3208,(R (R Z7586 u21 21) u85 85),Z3208,Z3208⟩⟩,⟨⟨Z806,(R (R Z4888 u8 8) u72 72),Z806,Z806⟩,⟨Z1650,Z6284,Z1650,Z1650⟩,⟨(R u116 Z2677 116),Z7063,(R u116 Z2677 116),(R u116 Z2677 116)⟩,⟨Z3373,Z7810,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3727,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R Z1142 u85 85),Z5431,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R (R Z2059 u72 72) u102 102),Z6702,(R (R Z2059 u72 72) u102 102),(R (R Z2059 u72 72) u102 102)⟩,⟨Z2867,Z7335,Z2867,Z2867⟩⟩,⟨⟨(R u10 Z484 10),(R (R (R Z4010 u8 8) u36 36) u72 72),(R u10 Z484 10),(R u10 Z484 10)⟩,⟨(R u91 Z1382 91),(R Z5771 u36 36),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2355 u38 38),(R (R (R Z6813 u4 4) u21 21) u85 85),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7490 u21 21) u85 85),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R Z718 u74 74),(R (R Z4800 u8 8) u72 72),(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1539,(R (R Z6050 u21 21) u85 85),Z1539,Z1539⟩,⟨Z2475,Z6956,Z2475,Z2475⟩,⟨Z3259,(R (R Z7622 u21 21) u85 85),Z3259,Z3259⟩⟩,⟨⟨Z894,Z4930,Z894,Z894⟩,⟨Z1782,Z6378,Z1782,Z1782⟩,⟨Z2700,Z7084,Z2700,Z2700⟩,Z3420⟩⟩,⟨⟨⟨Z175,Z3763,Z175,Z175⟩,⟨Z1193,Z5481,Z1193,Z1193⟩,⟨(R (R Z2166 u74 74) u108 108),(R Z6732 u4 4),(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,⟨(R u116 Z2896 116),Z7376,(R u116 Z2896 116),(R u116 Z2896 116)⟩⟩,⟨⟨(R Z612 u74 74),Z4246,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u27 Z1400 27),Z5898,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2388,(R Z6851 u4 4),Z2388,Z2388⟩,⟨(R u121 Z3142 121),Z7520,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z754,(R (R Z4823 u8 8) u72 72),Z754,Z754⟩,⟨(R u27 Z1560 27),Z6098,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2541,Z6977,Z2541,Z2541⟩,⟨Z3279,Z7673,Z3279,Z3279⟩⟩,⟨⟨(R u27 Z945 27),Z5038,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u116 (R u98 Z1856 98) 116),(R (R Z6441 u21 21) u85 85),(R u116 (R u98 Z1856 98) 116),(R u116 (R u98 Z1856 98) 116)⟩,⟨(R Z2777 u38 38),Z7109,(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3510⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),Z3830,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1236,Z5591,Z1236,Z1236⟩,⟨(R u44 Z2229 44),(R Z6770 u4 4),(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 Z2932 121),(R (R Z7412 u21 21) u85 85),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z670,(R (R Z4734 u8 8) u72 72),Z670,Z670⟩,⟨Z1476,(R Z5983 u4 4),Z1476,Z1476⟩,⟨Z2430,(R Z6881 u4 4),Z2430,Z2430⟩,⟨Z3181,Z7560,Z3181,Z3181⟩⟩,⟨⟨Z777,(R (R Z4852 u8 8) u72 72),Z777,Z777⟩,⟨Z1614,Z6158,Z1614,Z1614⟩,⟨(R u98 Z2587 98),Z7014,(R u98 Z2587 98),(R u98 Z2587 98)⟩,⟨Z3306,Z7775,Z3306,Z3306⟩⟩,⟨⟨(R u116 Z1025 116),Z5125,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1958,Z6577,Z1958,Z1958⟩,⟨Z2806,Z7149,Z2806,Z2806⟩,Z3577⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32305 ok32305)
