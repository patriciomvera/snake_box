import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s14719 : Store4 := (node (node (node (node (node (lf 57349) (lf 3825541145) (lf 3277089) (lf 7305631306099873546252)) (node (lf 147336437276676) (lf 1794253) (lf 3342701) (lf 78072573984782)) (node (lf 50031738707987) (lf 105785658228184424664186958) (lf 9530433550) (lf 891800692518862880)) (node (lf 88255274378863047984037892) (lf 8389566565) (lf 8190984947447971807240) (lf 901200))) (node (node (lf 1335435) (lf 4362592303) (lf 3506487) (lf 8191237151226128269324)) (node (lf 87970460827784) (lf 7449731087) (lf 3383707) (lf 720657309608706068)) (node (lf 33537319477269) (lf 6913040483) (lf 87968917078048) (lf 103365099356196)) (node (lf 1333096278779002888) (lf 17114816699) (lf 6051252706886319079432) (lf 1333096278779002888))) (node (node (lf 11074084997) (lf 11953940559313576148996) (lf 3195211) (lf 999876091680899084)) (node (lf 83418980840616371656237060) (lf 1531287650685304900) (lf 98415686901772) (lf 81372451045396)) (node (lf 122608365609119) (lf 61029808365639) (lf 999906881429028932) (lf 90168544296996)) (node (lf 3154436111) (lf 3514795) (lf 891787500258377736) (lf 3154436111))) (node (node (lf 11208351879) (lf 44535120437257) (lf 3539287) (lf 720654012952870926)) (node (lf 31338296188949) (lf 1117015867253129368) (lf 882803942651101196) (lf 84669643751450)) (node (lf 10625756967207516225560) (lf 1639378441399517284) (lf 1466476) (lf 13154238532)) (node (lf 1482805) (lf 3326223) (lf 8190993956846249820172) (lf 1482805)))) (node (node (node (lf 286727) (lf 94905178124558541550665754) (lf 3309861) (lf 720652914783420428)) (node (lf 918820095354028164) (lf 8634058124478226382986) (lf 3309935) (lf 9530343438)) (node (lf 6862900449933387776138) (lf 8265145767599913156766) (lf 12013699092) (lf 87968178634784)) (node (lf 125355399856260) (lf 1040503) (lf 7305550239107557474312) (lf 14899052638))) (node (node (lf 872488965) (lf 70922862567457) (lf 3326269) (lf 891789697402585100)) (node (lf 82814444134824463330082835) (lf 1513262256791076936) (lf 702645107706527768) (lf 738671709997269012)) (node (lf 103914386186389) (lf 59930162520133) (lf 11006271524) (lf 891802891542118436)) (node (lf 1342130966965354530) (lf 70926889492541) (lf 738665111048454152) (lf 1342130966965354530))) (node (node (lf 13221601413) (lf 1630279) (lf 3211601) (lf 7231790287708884205582)) (node (lf 7822230220957683957892) (lf 14295802005) (lf 882803942382665736) (lf 999880488385232916)) (node (lf 122608365592731) (lf 15504007367) (lf 13289021510) (lf 12617121852)) (node (lf 7449468943) (lf 3227913) (lf 74775381278728) (lf 7449468943))) (node (node (lf 7305658333200028598407) (lf 1646791) (lf 3391845) (lf 90169483231246)) (node (lf 10805780631) (lf 8255168603) (lf 12013633548) (lf 7231862355198526914592)) (node (lf 319523) (lf 61030076833839) (lf 974958) (lf 13288210502)) (node (lf 101716973625493) (lf 3178773) (lf 7231790286609372577804) (lf 101716973625493)))) (node (node (node (lf 9518817198302440767492) (lf 35738222026805) (lf 3506473) (lf 738667312084975628)) (node (lf 1216014783430770703) (lf 6376005711) (lf 3473779) (lf 999877189984567310)) (node (lf 8043618172539877081226) (lf 9371950412022486253726) (lf 84670381948954) (lf 10738303008)) (node (lf 6912548903) (lf 2089207) (lf 6051198663690790535176) (lf 1048684))) (node (node (lf 1409392645) (lf 581699) (lf 3178821) (lf 9395896332)) (node (lf 46730922074131) (lf 184724396580936) (lf 810734797835304990) (lf 882786898207604756)) (node (lf 720662262378037388) (lf 64328745918501) (lf 98417297424420) (lf 90167336108068)) (node (lf 7315234853) (lf 140204511772862) (lf 103363220307976) (lf 7315234853))) (node (node (lf 1105927) (lf 7896134315035445444742) (lf 3375445) (lf 666610817424326670)) (node (lf 5838659603) (lf 12618104422856248672278) (lf 74774777298952) (lf 87971265249306)) (node (lf 8191210140627843104918) (lf 136354878750920) (lf 974928) (lf 891820483728162884)) (node (lf 434227) (lf 3244301) (lf 9127854088) (lf 434227))) (node (node (lf 9740205152082650513412) (lf 13490495625) (lf 3408231) (lf 107761669537806)) (node (lf 12416393365) (lf 16846151899) (lf 76973196337164) (lf 738678307201253408)) (node (lf 1017911383462019235) (lf 13503584176538181550126) (lf 8590909550) (lf 108860241739846)) (node (lf 1515699) (lf 3293461) (lf 666609717912698892) (lf 1515699)))) (node (node (node (lf 1335429) (lf 139100905971869) (lf 3309867) (lf 846753703142064140)) (node (lf 1319055) (lf 7449731143) (lf 3449251) (lf 78073916407822)) (node (lf 33537319477275) (lf 70925010329633) (lf 98417028759584) (lf 999887085589217312)) (node (lf 22542605918217) (lf 8389615707) (lf 81372987424776) (lf 122054381518942))) (node (node (lf 4630683653) (lf 1859779) (lf 3162439) (lf 9396125708)) (node (lf 83417800140907063963435012) (lf 6107619411) (lf 1008908577555300392) (lf 9932767252)) (node (lf 18144022421519) (lf 15369789637) (lf 103361341259827) (lf 11006754852)) (node (lf 33538124849165) (lf 3227907) (lf 107761266884616) (lf 33538124849165))) (node (node (lf 1543626759) (lf 1646665) (lf 3359063) (lf 7231844330904412749838)) (node (lf 1253401) (lf 14430036119) (lf 98415418540040) (lf 891797393983979546)) (node (lf 53328528777241) (lf 909419) (lf 7248412723) (lf 107759387934788)) (node (lf 1482931) (lf 3162383) (lf 5903597691702104670220) (lf 1482931))) (node (node (lf 1155211) (lf 745539) (lf 3178861) (lf 108861181181966)) (node (lf 1269787) (lf 1826911) (lf 882803942785318926) (lf 8191237162221244547104)) (node (lf 55528357404707) (lf 2007219) (lf 7231754255613330292744) (lf 999907976310145094)) (node (lf 1466519) (lf 3162395) (lf 693631315811188748) (lf 1466519))))) (node (node (node (node (lf 155653) (lf 1531963) (lf 3326241) (lf 87970325725196)) (node (lf 147337511018500) (lf 1794255) (lf 3162479) (lf 78072708202510)) (node (lf 10404224882845128286226) (lf 105785658228184424664121374) (lf 81369229582356) (lf 108862389141536)) (node (lf 88255274414894044026257412) (lf 7852564565) (lf 630578721870413832) (lf 1048656))) (node (node (lf 1335443) (lf 4228243487) (lf 3522871) (lf 882782500026875916)) (node (lf 1204243) (lf 14966972615) (lf 86870747086878) (lf 87970862596116)) (node (lf 33537319477261) (lf 7181475939) (lf 882803944261713956) (lf 107763145932836)) (node (lf 3154485283) (lf 16846250171) (lf 7305631303900850290696) (lf 3154485283))) (node (node (lf 13221568645) (lf 7822338331541218279556) (lf 3260747) (lf 76973196804108)) (node (lf 6641530511650192507012) (lf 1531287650685304852) (lf 806221308240166920) (lf 122055723565076)) (node (lf 87421577519247) (lf 61029808136231) (lf 107764152909892) (lf 90168544313380)) (node (lf 7449468967) (lf 3383707) (lf 891787501600555016) (lf 7449468967))) (node (node (lf 13355835527) (lf 13490512069) (lf 3162463) (lf 720654013087088654)) (node (lf 31337759285257) (lf 1117015867118911640) (lf 891811141905858572) (lf 84669777969178)) (node (lf 1008894837821505688) (lf 1639370194860933164) (lf 974956) (lf 13154385988)) (node (lf 33538930286613) (lf 3358995) (lf 639588120282644492) (lf 33538930286613)))) (node (node (node (lf 548871) (lf 105016045559963) (lf 3375401) (lf 7231862344203410636812)) (node (lf 1171471) (lf 13758931085) (lf 3482023) (lf 9530359822)) (node (lf 8043492070650799079562) (lf 9371954918371161194654) (lf 81371108630548) (lf 87968312852512)) (node (lf 1026919682161262724) (lf 974951) (lf 639585919246123016) (lf 14899069022))) (node (node (lf 1409359877) (lf 70922862534689) (lf 3350935) (lf 108861046964236)) (node (lf 10403094675) (lf 1513262256791076936) (lf 711654505984540700) (lf 7305793440084505690132)) (node (lf 103914386186381) (lf 59930162520101) (lf 12013830180) (lf 108862657576996)) (node (lf 1342130966965370914) (lf 16980590836) (lf 90169080578056) (lf 1342130966965370914))) (node (node (lf 11074183301) (lf 98530627489893313900199942) (lf 3244369) (lf 666610815545278478)) (node (lf 1677910035) (lf 16443416725) (lf 891811141637423112) (lf 81371243315220)) (node (lf 122606218043535) (lf 15503777959) (lf 13288529990) (lf 12617351228)) (node (lf 61026049777679) (lf 3326217) (lf 122054918258696) (lf 61026049777679))) (node (node (lf 1122313) (lf 13490512009) (lf 3457381) (lf 738668412804562958)) (node (lf 10268893321) (lf 6376087579) (lf 9396215820) (lf 738678305187987488)) (node (lf 811043) (lf 13503584176538450182222) (lf 1466496) (lf 999907975236288582)) (node (lf 103915996881045) (lf 3195157) (lf 666609716033650700) (lf 103915996881045)))) (node (node (node (lf 1106053) (lf 68723570860085) (lf 3162411) (lf 738667313292935180)) (node (lf 927828394254614662) (lf 7449747535) (lf 3506547) (lf 999877191192526862)) (node (lf 1286173) (lf 1843297) (lf 12013748250) (lf 10738319392)) (node (lf 6912598055) (lf 2023655) (lf 7231790284410349322248) (lf 1048686))) (node (node (lf 2483134469) (lf 680003) (lf 3195205) (lf 999876089399083020)) (node (lf 46731190509587) (lf 5839167571) (lf 1026907583170314270) (lf 882786899415564308)) (node (lf 1302559) (lf 59930162274341) (lf 882808893070671932) (lf 90168544067620)) (node (lf 4094009357) (lf 70927023611969) (lf 846751503984590856) (lf 4094009357))) (node (node (lf 1006706695) (lf 8486430125394151096454) (lf 3391829) (lf 666610818766503950)) (node (lf 5838725143) (lf 12618104419007622332438) (lf 12013600776) (lf 90170288537626)) (node (lf 8191210140627843072142) (lf 7449976939) (lf 2023504) (lf 108864805060676)) (node (lf 483379) (lf 3260685) (lf 999873892657643528) (lf 483379))) (node (node (lf 9740205152083657170950) (lf 13490495625) (lf 3457383) (lf 8191237152325639897102)) (node (lf 12416458905) (lf 14967070875) (lf 98415686828044) (lf 103364830920736)) (node (lf 1351717) (lf 110621361574202983892762670) (lf 5460866824533992112136) (lf 13288439878)) (node (lf 1564857) (lf 3326229) (lf 666609718046916620) (lf 1564857)))) (node (node (node (lf 1138823) (lf 103916332548252) (lf 3359031) (lf 7305793435686459179020)) (node (lf 1155209) (lf 5302181903) (lf 3187075) (lf 693635711844433940)) (node (lf 15944730714125) (lf 70925010214945) (lf 87968916832288) (lf 87968313081888)) (node (lf 31338833158153) (lf 8389615675) (lf 8191020976244990836744) (lf 31338833158153))) (node (node (lf 4630814725) (lf 1613893) (lf 3211591) (lf 9396142092)) (node (lf 83418980732527781374738436) (lf 5839151123) (lf 900822184887795756) (lf 999880487445594132)) (node (lf 34636831121423) (lf 15369543845) (lf 103362079850556) (lf 11006902308)) (node (lf 59927477723173) (lf 3252619) (lf 8191237149027105013768) (lf 59927477723173))) (node (node (lf 2617368583) (lf 44535120453701) (lf 3408215) (lf 720654011073822734)) (node (lf 18143619768341) (lf 14430150809) (lf 806222408020246540) (lf 108861986488346)) (node (lf 10625612834976808796184) (lf 876643) (lf 7986839632) (lf 107760730112068)) (node (lf 1532083) (lf 3211535) (lf 6051171644292049518604) (lf 1532083))) (node (node (lf 1171595) (lf 876635) (lf 3195245) (lf 891790798793261070)) (node (lf 17044376608787) (lf 69825498701915) (lf 891811142040076302) (lf 882793495143153696)) (node (lf 55528357437477) (lf 2056371) (lf 7305541231908302716936) (lf 108860241985606)) (node (lf 9076653869361316282518) (lf 3195163) (lf 6051252709085342334988) (lf 9076653869361316282518))))) (node (node (node (node (lf 286725) (lf 4228358203) (lf 3227941) (lf 8191075021639542636556)) (node (lf 147337511141389) (lf 1925327) (lf 3211631) (lf 78073916162062)) (node (lf 10404368998033204142098) (lf 105785658228184424395685918) (lf 81371847065620) (lf 10738073632)) (node (lf 98967120789636) (lf 16712114357) (lf 630578722004631560) (lf 122053173428304))) (node (node (lf 7158066364012550996100) (lf 12819325087) (lf 3359035) (lf 882782500161093644)) (node (lf 1812111379) (lf 13893165199) (lf 107212987269150) (lf 738671708118220820)) (node (lf 33537050976269) (lf 15504023779) (lf 891811143516471332) (lf 8191237164420267802660)) (node (lf 1342130966160048162) (lf 70926889607277) (lf 87970057289736) (lf 1342130966160048162))) (node (node (lf 10000375941) (lf 8412634141899923931268) (lf 3293515) (lf 76974404763660)) (node (lf 7822122132367603810436) (lf 14295916741) (lf 806225706286743560) (lf 9932996628)) (node (lf 105014032031887) (lf 13208400242012121219110) (lf 108859637760070) (lf 107764756545596)) (node (lf 4228243471) (lf 3178761) (lf 9127460872) (lf 4228243471))) (node (node (lf 13355901063) (lf 13490512069) (lf 3318163) (lf 720654014295048206)) (node (lf 31338296188937) (lf 1794139) (lf 98415686582284) (lf 10335649818)) (node (lf 1335331) (lf 1639378441399517228) (lf 901171) (lf 999906876798517316)) (node (lf 33538661720085) (lf 3391763) (lf 5903624713299868942348) (lf 33538661720085)))) (node (node (node (lf 286739) (lf 1126004373065261234) (lf 3408169) (lf 738667310071709708)) (node (lf 1216014782356905990) (lf 13758922892) (lf 3359091) (lf 9530507278)) (node (lf 8043618172539944263818) (lf 9371954918371161129118) (lf 81371847294996) (lf 87969520812064)) (node (lf 125356406513796) (lf 974935) (lf 78074452492296) (lf 14899216478))) (node (node (lf 2483101701) (lf 11806492703664705601592) (lf 3375425) (lf 891789699281633292)) (node (lf 1220629) (lf 184723389923400) (lf 900805692213264412) (lf 882786896194338836)) (node (lf 103914654638229) (lf 55531981545509) (lf 11006828580) (lf 11006509092)) (node (lf 4094009381) (lf 2089087) (lf 738665112927502344) (lf 4094009381))) (node (node (lf 13221666949) (lf 98531217785703672605851654) (lf 3293521) (lf 81373390077966)) (node (lf 2080579607) (lf 1761367) (lf 74772159815688) (lf 81372451274772)) (node (lf 122608365592719) (lf 1892581) (lf 655411) (lf 12617367612)) (node (lf 61027123585039) (lf 3178765) (lf 9127690248) (lf 61027123585039))) (node (node (lf 9740061028098481635332) (lf 13490512009) (lf 3506533) (lf 103363622961166)) (node (lf 10805780629) (lf 6107586587) (lf 999876089398845452) (lf 90170691190816)) (node (lf 11208532131) (lf 13503516619794991923246) (lf 8590819379) (lf 108858899562566)) (node (lf 9002857885867424759972) (lf 3227925) (lf 81373255860236) (lf 9002857885867424759972)))) (node (node (node (lf 1138821) (lf 95509714830349899516968988) (lf 3195179) (lf 103363488743436)) (node (lf 1171597) (lf 5436465167) (lf 3539315) (lf 78072708431886)) (node (lf 18143888236565) (lf 70925010329681) (lf 98416626335770) (lf 10738466848)) (node (lf 15503515811) (lf 2023639) (lf 7305577260705321746440) (lf 122053173543006))) (node (node (lf 4630618117) (lf 1614019) (lf 3227973) (lf 76974404534284)) (node (lf 46731190542357) (lf 6107603027) (lf 109955994976296) (lf 891794095449096212)) (node (lf 18144022454287) (lf 64328208785445) (lf 12617932860) (lf 122056797306916)) (node (lf 7315365933) (lf 3162371) (lf 7305793433487435923464) (lf 7315365933))) (node (node (lf 2617319431) (lf 8486466154191170060422) (lf 3473749) (lf 84671925010446)) (node (lf 10671562903) (lf 14430134471) (lf 999897532694511624) (lf 882790194729222170)) (node (lf 1318945) (lf 893035) (lf 122057803939920) (lf 891820486949388356)) (node (lf 417827) (lf 3293453) (lf 74775381508104) (lf 417827))) (node (node (lf 9740205152083657170948) (lf 1646729) (lf 3506535) (lf 882783600880680974)) (node (lf 12416393353) (lf 14698569883) (lf 76973800800268) (lf 846764698124124192)) (node (lf 29139809902627) (lf 811091) (lf 5903588682303826657288) (lf 13288456262)) (node (lf 1564851) (lf 3375385) (lf 666609719254876172) (lf 1564851)))) (node (node (node (lf 1204359) (lf 138551150198964) (lf 3408183) (lf 882782498147827724)) (node (lf 1319053) (lf 7449862223) (lf 3219847) (lf 84672327663636)) (node (lf 33537051025421) (lf 15101321377) (lf 12013797408) (lf 87969521041440)) (node (lf 1333096278779019300) (lf 8255135803) (lf 666607520231620616) (lf 1333096278779019300))) (node (node (lf 9463472261) (lf 55531042054213) (lf 3227975) (lf 9396289548)) (node (lf 83418980840616371656237074) (lf 6107586579) (lf 109955995140140) (lf 81371108868116)) (node (lf 52229017165839) (lf 1099004218327990436) (lf 891820490371940420) (lf 999889284478255140)) (node (lf 59926403915789) (lf 3318163) (lf 891787498379329544) (lf 59926403915789))) (node (node (lf 4764852231) (lf 40136939708425) (lf 3473751) (lf 87970459942926)) (node (lf 18143619768329) (lf 15101255833) (lf 806225706555179020) (lf 10335420442)) (node (lf 10625756950164884652056) (lf 1007723) (lf 14899634270) (lf 122058944790596)) (node (lf 1466531) (lf 3244303) (lf 7231763265011608305676) (lf 1466531))) (node (node (lf 1269899) (lf 1486246157188972610) (lf 3244397) (lf 891790798927478798)) (node (lf 50029725442067) (lf 53332690001951) (lf 9529876494) (lf 882793495277371424)) (node (lf 55528894308389) (lf 1859763) (lf 630578719991365640) (lf 14898937936)) (node (lf 3825639465) (lf 3277083) (lf 6936696424625011425292) (lf 3825639465))))) (node (node (node (node (lf 155655) (lf 4094124059) (lf 3260709) (lf 720652913575460876)) (node (lf 1206988891270258692) (lf 1925339) (lf 3285391) (lf 122055320911886)) (node (lf 10404369013426501156891) (lf 9371954918371161194702) (lf 135799618797588) (lf 999887084515360800)) (node (lf 125356406513826) (lf 16443416757) (lf 630578723212591112) (lf 7382859856))) (node (node (lf 1089541) (lf 17114325179) (lf 3440955) (lf 882782501369053196)) (node (lf 5570207763) (lf 14966972559) (lf 900806796221415454) (lf 90169885884436)) (node (lf 86322065875085) (lf 1876069) (lf 90165322604580) (lf 882795694166409252)) (node (lf 1342130966965370924) (lf 70926889558125) (lf 720650714552205320) (lf 1342130966965370924))) (node (node (lf 11074117765) (lf 8412670170696942895236) (lf 3178833) (lf 76974404780044)) (node (lf 7822230218758660702340) (lf 16443416773) (lf 846775145363636232) (lf 9933013012)) (node (lf 122606218076303) (lf 13208400238163494748198) (lf 13288128563) (lf 108864268189756)) (node (lf 7449600047) (lf 3211529) (lf 74774039101448) (lf 7449600047))) (node (node (lf 13356032135) (lf 110514274869385) (lf 3514795) (lf 738668409583337486)) (node (lf 10330428900450345598996) (lf 6376087635) (lf 9395658764) (lf 10335666202)) (node (lf 303139) (lf 13429788191944845590572) (lf 1466478) (lf 999906878006476868)) (node (lf 103916265447589) (lf 3522835) (lf 6051198665889813790732) (lf 103916265447589)))) (node (node (node (lf 548883) (lf 1548349) (lf 3457321) (lf 90169349013516)) (node (lf 1216014783430647814) (lf 5436465223) (lf 3391859) (lf 999877189850349582)) (node (lf 8043618171440365453450) (lf 9371954918370892693662) (lf 806234503587856410) (lf 122056528871456)) (node (lf 3154452519) (lf 2040055) (lf 8190993954647226564616) (lf 901228))) (node (node (lf 4630585349) (lf 565315) (lf 3547567) (lf 891789699415851020)) (node (lf 15944596496403) (lf 184724396580942) (lf 86864371712030) (lf 8191237155624174780436)) (node (lf 103914386137229) (lf 64328745918533) (lf 999897534573559844) (lf 90167201890340)) (node (lf 3020201997) (lf 70927023726687) (lf 738665114269679624) (lf 3020201997))) (node (node (lf 13221798021) (lf 8486466157489772093634) (lf 3342673) (lf 8191020979543525720078)) (node (lf 5838675991) (lf 52232641372183) (lf 98415418146824) (lf 81372451291156)) (node (lf 7010483411371519295630) (lf 2040037) (lf 1466448) (lf 103361475870780)) (node (lf 1466419) (lf 3195149) (lf 9127706632) (lf 1466419))) (node (node (lf 9740205143286557491204) (lf 1646789) (lf 3359079) (lf 7305793436785970806798)) (node (lf 10268876937) (lf 8255135771) (lf 999897532962947084) (lf 738678307067035680)) (node (lf 15235063971) (lf 13503584176538449985582) (lf 8590909548) (lf 108859033780294)) (node (lf 93696104730989123072213014) (lf 3277077) (lf 8191020978444014092300) (lf 93696104730989123072213014)))) (node (node (node (lf 1204357) (lf 103916399665309) (lf 3244331) (lf 846753703007846412)) (node (lf 1171593) (lf 6375989319) (lf 3252619) (lf 78073916391438)) (node (lf 18143888236557) (lf 53332689952801) (lf 87966299349024) (lf 999887085454999584)) (node (lf 126455045701766) (lf 2039993) (lf 666607517010395144) (lf 122054381502558))) (node (node (lf 2483200005) (lf 1630403) (lf 3342661) (lf 122055186694156)) (node (lf 46732801155093) (lf 5704933395) (lf 963872580610506792) (lf 108861583835156)) (node (lf 52229017165851) (lf 13134604257418382426148) (lf 16577429564) (lf 11006738468)) (node (lf 7315234829) (lf 3195139) (lf 882780299124572168) (lf 7315234829))) (node (node (lf 4764803079) (lf 8486466157489704943750) (lf 3490133) (lf 6051252710184853962766)) (node (lf 14429659287) (lf 14967038151) (lf 98415418376200) (lf 107762474844186)) (node (lf 53328528793625) (lf 8255299691) (lf 135804584968272) (lf 13153992772)) (node (lf 417811) (lf 3326221) (lf 74775381524488) (lf 417811))) (node (node (lf 900803497552822404) (lf 745551) (lf 3539303) (lf 891790796914212878)) (node (lf 6789122479188201341064) (lf 16846119067) (lf 98415686975500) (lf 107762877497376)) (node (lf 55528088969251) (lf 111830139851395718072385586) (lf 6051162634893771505672) (lf 13288603718)) (node (lf 1466535) (lf 3490073) (lf 84671790792716) (lf 1466535)))) (node (node (node (lf 1335431) (lf 4362592315) (lf 3424567) (lf 107761535320076)) (node (lf 1319049) (lf 6375989263) (lf 3416479) (lf 693635715065659412)) (node (lf 18143888187405) (lf 15101313184) (lf 87968312614944) (lf 87969521057824)) (node (lf 1333096278779019272) (lf 17114816747) (lf 84671522357256) (lf 1333096278779019272))) (node (node (lf 10000343173) (lf 11953868501719538221060) (lf 3162443) (lf 999876090338721804)) (node (lf 83418980840616371454885892) (lf 1744981) (lf 1135017065582231596) (lf 81371243085844)) (node (lf 52228882915343) (lf 1892455) (lf 13154803780) (lf 999889285820432420)) (node (lf 59927477723149) (lf 3326211) (lf 108860778528776) (lf 59927477723149))) (node (node (lf 13355786375) (lf 44535120453641) (lf 3490135) (lf 8191075022739054264334)) (node (lf 18143619751945) (lf 16711950549) (lf 846775145632071692) (lf 999883785980477466)) (node (lf 10625756967207516225564) (lf 16779141346) (lf 884787) (lf 13154222148)) (node (lf 1466515) (lf 3293455) (lf 78074720927756) (lf 1466515))) (node (node (lf 1155085) (lf 1695949) (lf 3309933) (lf 9530114062)) (node (lf 50031738740763) (lf 52232909938719) (lf 12013649934) (lf 882793496485330976)) (node (lf 88253503491431971867082756) (lf 9224480056518695862450) (lf 76974940848136) (lf 884816)) (node (lf 4362543145) (lf 3211553) (lf 7231844329804901122060) (lf 4362543145))))))
set_option maxRecDepth 524288 in
private def p14719 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xf141fd87a304ed210e09a84a0829b098c12140f583c20612075c0f501d607ea0a5c14b029a07ea40cc0ab021d1ff61e387f90ef10b16121824506720b120f9c33b050d05460f981508f6f04dc175810482eb05d41da445b823e206441441e981e207a222bc35903490bbe0a287fc85db0bb417784418586115c220445383221edc243438585660b44161845308b507b61c2839703d921061648242833f106c205819e8f530d540db81a90f52021241fc7a1012120f6099808c8f7700fc3dd483b808201da41cc06703f520d614f883484ef04d413b808c906f029405d4835827a0232419c05d053604d408b808d0f4a0202418c35306c520be0518110905b0724048482b80a601ba3e1c7c3010120a606f806e8f871f0c120482787b61fe40414825835e1eca411c4150f670d640b387b290430c9c120481f86b210823f2c04d0fc92076011818885eb0bd41bf481b8096062401180c4902f205c04048198ff60202409c8130fd9205e1e883c900dd20563f683cd0f460b1a24ac3d5079a0ef43d18494893b0f6c3fc808487fb09a424142c78542127213ec3fd04f90b1616282c706fd204e01a825d031a202e0bd8240900f1e8c046480180be009216dc2db04a11f7616b824e8f9f0d5421047bd8f7a09021f9c3f309011ece0e481a482db05b401247ad867e0eb41b5479f840606a23cdc0ab02151de601480808d470d5420e44a180a6023224fc1b70fd9127602981c9011d126e029808e89330a940318092841b0e84113820c827f04fc3e780070119125e1348252892b023c00481a4892700a440343bb806a0eea248c28f1001123e14787ac891708bc405448787161f7208dc11b0d45120e15187b288cf0e2c3cd434787160d1a1a2c38b068908fe117823e848308bc12042d1871a0b42217c38d0f3d0b4e1c682d2849b08c4126424b8462092a215c779051e121a1f2c42f07c90f9e24c83e6877f10ac1df4429885610a21f9c42b07e50f8621583e0884312742104011893a004222fc46708bd115e233845688d7122c2354469893e123a1dbc49f076d118e24f84688153128405443b9892e0ee221ec4970879107624d841c876b126c1da44458936120a221c49b08c50dde24a83768883124c1bb443f89220dda13ec44304f91086220827c883f111413e441d887e09f20f7c42103dd0f9e20f81ee87c710740f740a987c602a21f2c3e701510ede1f280a880230edc00843bf877e00421dcc3b900210ed61da80108f4f0a6c3d343b180860912185c07906150a1e11a8286821b01f4086410980fa0422087c07d021d044603e811084af08dc12b424f846e093a049c07b01250e461c883b0821701f4085408980f20222121c2350485095611b825484a308dc1284247846a091a122c235048905c60ee81708f3b08d43ce47bd88660f1a244c2a30f791196232848890230d540db847e901f0ebc1b7417582ea02e21e7c49d079d203602e8231078e0f6c21d806f00e20234047824b019e088c0c78806901700d40de833307750f3e1e78809836e020a403c7eb00de1eae10087aa8f6f1edc0ce480588fa0d8a401c25b006a1ffc1564801805220021e5c42b079520063d687ff88921fe404047ad84be0ab20c6c0570fd5061e0f783770f5a107200cc18d0032061a3fec14303f51de63bc829705321e12211c1ef085e108a1fdc49d07f51fee1e387f9893a0f3a29bc5350a6e07ea3fbc235009e09123fac33b0315123e247837688f7007c0c443eb88f612742244075893a0faa039c075000201ca3f9c031005615ea1f6c49707d908360ed820c880710ac20147f1846a010c13882448ef3121c3b7829d0ed5121e14982910ef107a60f480c684ef09dc3e643d788560f5a200c48708011fbe11a828b00920cec12247ed8052020a3f5c02900e11fa60db808487fb121c1fe47e7808601da3f2c2c901891f8e0ef81dd00491f8620283648f8b00d43e247df8062047c04047dd83221e6a23fc031010e10141b1430f88ca11fa185c28b01110a1e027824685070c3c141830a850b0a14143830887b301bc1ec849b07891f6e21984488fb300d43ebc0830fab0aac3e9c3d70856113a1e4c49707911f4624e847a8413074c10447cf85d604fc08247cd814a04123e5c7c301051f261ed8433893a10ca3e3c3f907991f16040823f0f870f5c21584368f8310f424b83dc8f7f1e940464425894210923dec2d706111eae0ce81ef0f56102a229c49f08a5123603580a0881f122c20743c185660f0422b82c288e705741ffc3cf093a0ffa22ec45d091611ca1e1c3c3091a0dda20dc3c3083607ba237c4a108dd0fd607381ef0f560fd2351c1170d450fde1e083f683db07640f647bb81de01da3dcc17b03391ede23784a108151ed60db835506c911662508458832f05b40cb43ef890e0fba216c1ef0f5610b23d9c2d704a111f623e8435892e10d23cec0490f39094e11b82528827126c20943bb81060f441dd843504811ec61178333048110661178333007609021dec3bd083110262328408882b127420a47af811e1e863d08414830300cc0c080828f5b127c2474439893610e23d5c4a108351ea6209849b07991e9e02e808e8f4b0f343d1c49b07b10fe624d83f88f4312741ed440588fe11941ea418183020f4424b84048f3f0acc168479d851609123cdc3210689) (q (ReplayFast.packedGroup 6 0x21f608f81170d76051c34d435786ae0ba420e42fb836e0d4c04183d5079a1fe4232887908920dac17d82ae86db0a4c1b6485590aa21f248bc28f0875245643e83cf879e1122158c31b05610b861cb82e092270dac1d786349223002442648e7853a239a1b6c35306d9125e1528496921f0d4c14c841c921b0d4c14c8420885f0d4c19981b1100905a6217845d02d1041e08c8207020d1c661d087189217108c15a837692130d4c1b2418b83160322058c0b1076920660938818920f010413a8076920b0ccc47f4903882a2132480c399030d1eee13a87ba821f04a4087464186360c5c32040eb84ea03aa47fc353100923d615288f48f9b04543e64429885212021c8c879088d09f6175827d072123f605581270189030e05581290185237617988dc9147228c45648fb888a11e2368c12302bd1a86114815e8d3b048c09286a08237046c34e811f0da11a7608d869c903b005c40e48f982461c1247bc72d08ae1e0247ac393072a018c12b48b5806a047410388b5010d23ce14982910f1523c601a88ef90aa0ab2476c71f062a1c6222bc16708ad23ae14c88708fb71f6c46348e98522239e175841c826f037c41480070171041e1758137020d23960ef81db021d238e18b831b0f19238612d887c85eb0bdc17a48ad862e22b2076c0ed0185237e3e9808083cf079c00c48dd81560442293c527035e074a407c29d101d236e0f58018858b09bc162483f839220fa458c29d11611ef613087bc83a300ac0e8424b8536092a452c029114902ee01580ba8153075c05443e583ae0f9243bc29b10ed0536026814c900b201412048978092225a0e9c1d303aa23661ac81a891af0ab43edc7db048122d61ea8359116923160e981d5036606a2412c8c51049035606a81528773075c0ea8035077209da459c04b116507ce16481f2877f0a5411781d703aa014c130802f055a0efc227430b80920c2a0e8c1d703a2235606f80b88763099c1d848c5877a2312469c05711112346147825f113920b614a87a3105903ae0758076919f0a8c144441984b61062463c291118d23360298834872304541c848cb84de1fba41bc115106d1f7602b88288f5b228c247428385460b5c3ee87ad050523260318482918f0c5c155424b84ba092a0b6c23700ce05b2069c2fd01a523161ea8082884b10941044021836e1bba00ac021002a06223dfc2950f7e1de241fc2a1107e1eca1b7c2a106dd1ff601480530ffa01c21f3c05900b60f9a461c1b7010d23061a58196917f079c0c24089808e022245cc05704be22e4247430380c61134181846504f60daa42fc2a30fb90dbe1b7808e9093212422342a990be0aa209cc05902720232432c86500dd11ee009847a86df0f7c232836e917b0a6444e48bb852a014c15688b990b601c245bc25f091e216c0c648b5877a06a2459c1eb030922c61ac889486070a942238443060622be0998092915b0a4415744fb839213ea0acc28f02b122ae0218246868f0c841a3413b82761282454c293055d229e14982ac914b048c04348a387d60d8a450c02f04c208fa44fc035047d05a60b48466913b015c1264483846e098c241489b80c6226611b84828fef09943fb40d381a610ba41cc0651071225e1458242912b0ebc1b543f584c2014c14a83cd07a21e8c1e4808f011a01c444480cd0446063c10083f481e7014c14a80f300dd224e02b825d00dd1f563ea80809123045c13b488f84c20aaa0c5c0230315223614d824a91170a54155417f801205fa3dec02f0f7a2226130802f00dd221e01a8082910b0a5404744fb852a0f6602983d9011d0a7e029805709f504fe1fc87a3053e04fa3e1c0350f85220e14a809091030a54156487f807208fa3e5c0350f9608fa43ec28f055921ee02980708187012c06143bb845e0eea43cc353052610723dfc0530f7d0c1609982cd06090c26099830890ef01741264845822a21123f0c7e1010d092e02e824a8fa71f4c15748758052014c24d808d0fd601bc11180cd031e124a439c355035121c602b824a90df1f6c11f4277806a020205dc0df022a029405d83e90f460fe413b443f881e10fa1a7c34f031121b612d82aa8f630a5415683e1011d10ee1e887f9086a1ec421d824090d700cc0de808290af215c2474869868a0dd4168416982d2064c0d2445382ce05ae0b5816908c510ee02b83c7087601bc038824d0402114a112c2250f35118e0ce8463066d056602b845b005e08bc1e3843b089201bc12582ab01ba0c5c0ac80810f8a0f441c2843507060902231c463081920a6015882890cf0bcc093879a81e7216c15540e981e603a40fd4865900e0f123cfc4150ff20d540db842101060b94002879f021d218e0b2801086b70d6c1a243b987720f42430c807088d0f861f0844e90bf1074223485d826a023242dc3cb089d0ede1db83e290b3015c22dc02908b5215e21e844a90ab1f4c0414853803a01da428c2f302a51f26017829b04ba12843e48240903f0a6440f4841808a0a2c42042f185e20a22427c05d0536023216cc2d904a121061378840829b0b240a6484d86aa0692425c05f046e09ac24148498f4610b60e487a687fb018c1d0c23707f90e4605287b6844f0e841138390844b0894087422d885a08b2423c7b30f421e9a0cac46507bd05c60ca833b02e109de0298276908b00ac0298829078e) (ReplayFast.packedGroup 6 0x204089821901b213ec3a740ed804606bc390402382da07ac0258185004601fc050812d01d9058e41582951116023406c831302c5087e0d7872c83d3229c34a416d823a05160d78736824b04f4427411d80c2025c0b6811d0e9206fc1aa8125032e1e02092c035023a05143a481bf024a1a0a069c877111a213c3d3819308ce1174069416d836e00d448b840c828b018404b81e9043e06dc030816d006a020c1dd87cb07aa0f341de87a3087210ac212868306aa0512212c1b7006a020c1ea830f023a087c3a4835308fa1092215c42b08761dba215c353085610ee02f89188857065c33b4425832e1a120f4c061012e07a214bc7a1034d087e0db80611042025c01a8855006a020c3fc8449118e247c47882950cfa212c3484219848208fc19382bf103505b6030809702d9085e02f87ba83431a743a4411d80c2025c0b6806102e606dc107806b006a07a4212808307760f4419383ed08f6006446d81e1052e10ac08f8275120e12d425680d90432085c05c84bd097e12ec05281ff0736087c08e81a088570d540cb86be884b19fc206c1b703d200d404187f90892247c158869883d307a40db83ad06aa065c3858297836e07f601a891683d30eb432d81b7075a00d448f866283c704a43cd416d836e122c0b6866706aa065c398416d836e00d404187f90892122c0b682b1122e19aa0cbc035124505b60db83ad006a122c32b89170dd505a60ec81dd0309052e459801f1231051614d805d10ee22342168139106a05a20a1c11f0b3104de09185b0823b109420540b7819e0e12039c8bf03f5018621d85c50876162c28b81b70e0202dc03980350106018408e82970f09047624c876880e700d42c58517036e0eec04183d107921c0421d8061016e12641f683d5077a0f34194832f0f96122c11783530856107415a811d023e037c22d81d1026e01cc004805700aa07f40d48545033a0e7421f411d8f9608bc01a8083079a0d4c215841d056a0f441f683c907aa0ef41dd8329065e0c9c24581d3023a0d5c0a185050881050e21c88db0e921da445e838b03c5047601a876b00ae175c06e806e816f162c21d8517036e1c0403083bb064e0a9c23d809280c300d404183bb064e04742068749026600d404183d308020f441f683c907aa0ef41e687cb07760ca4197848b045e052c0a2814306aa231405b878108720afc2458035045e01842a881e280c301ec2aa85570d76012c05581e903f601840cb816d067e22f43b5440d87a20fb41e483d508ca0f3401a822f11b6079c23d801903b2078448886c10d7e141c35d835508da0bbc458833f032d052e091808307a20fb41e483cd07f20f541de8355118a2054371851103c61b7a08ec03507760c9c3e58083079a0fe41e883c907da051c17c813307aa0ef4194832f045e052c3a481230db2015c22d806f01ba175c08e86e28297051c17c88db029611ec00c887d1182078409b85030a0a1a6c35f840d0d691b6640a83fd0db1052e17c88db03ce006443e81d903c2052c09b85068e0310ec49445d788720e144754297806a0a5a206c057121e116c17641e382460a7420e835705ce11a41e1840d08a20b0c06f845b026e01cc02a81e30339146e21c83cc8a2f1c1c0b9843b075a175c38081b70e16015c1d6851b0a2e00d411783bb0f96020c197832907aa0f341e8830f0872243c1e488bd056a0634037834304020674386840b12120e941e1470788760eb424586ea8baf10ec2c583ad0e160eb42eb829d0e0d175e01a83ad036e020c1ea84650bae1c32383c3fd0e0d175e1a9806307fa125c383833f112910ee21d892d036e00d404187f908920ac448f85d6925b10ec49681b7075a168c01a88548ef706dc48f443b836e24b421d892e816f047c06f8137016e056a21dc03501061fe422482b1123e10ec3bd492f925a00d40db8083123e10ec1d68702823b047440a492d836e162c410803501061fe422488c70562247c1fe87989223047c09b4821836e0eb401a891f0e2520561038873001a040a325c3f91222024a114c8db0866208210ac3a9045208522c5c07f01420eb604c83ac88fb0ea4484436188fa0d822a6c33306c50eb61d68781006a06dc2a683ad0b160a841a989208b17027c2c5454d836e20541d6867e824b0d4c34281250c950eb62a68261075a027c2e743ad8a9a09840db8035075a027c2c6492b80be09521b0c35306c121960298864922304cc081454d836e15321c8c391114d21d61e383db10e915362a680351222247c34549118cfe153604f80350106122c48b892b0f0215442a68910925700d448b85c4843707640ed821a9253122c396492786aa04942cb492586a604961d481250fc11fee3f687fb1055245e14a88ee92230a8402983cd07a21e8c1e4808d011e245c03743ad8392244205bc125016e084403780090f510dce1d6837292470a84490c1c9092b125404142f585ea0442488c29501060f541e683bd0f462442437c86f05592446488808e82c704cc0b14917819a088c0e58492887700d448b4297852e10ea1b9c33f06e50b2e07882cb05c50946031825087130e241c5836a818707ac061491f852623ba48ec1c70386061a48dc1e100312466077890688db1aec473869a85670acc1cc8440878309740c640b1816201ba0f4c04b03d108e619b83c108d905be11c816f0049))) (q (ReplayFast.packedGroup 6 0xf920e1c05704621d2431888f90772070c39641d384ba008404b823903a6018415981b30e95074e056861503a618e211cc17304ba008405682990462025c3a4863100c223e411c4213840e0cdc20b83bd086a107c45082130481074e0da81d284731f1413b87c3079a0e0c21c889d11d60d0411c42b3805e097404187f902b1074e1ac802f04ba0a6411888ff114e0cbc1948449089a111c3e884150866243423284391212074c4508389056623aa160c0570477123c42d882884270cd419682ec834b096c2dc40db85621e42036c2bf112d008604a806d0c6201b401083ca814f029c1938810814f025c2cb85c9023a047c04b84cd09a200d400c81e1014e230a05fc1bf124d029e1e883ed07aa0ef41878353023e00d40db87b510220e9c1d2823d0652030405f80db01c20034053891d03490086010806d04261c12010c06d079601b435c823b023e037c160806d00421f7c1e883ed07b20cec3ab43d984b200a43ab804f048e0afc48d80c0858301b435c8859047701b438241d185d20b42068c1b50bf901b603680d102f3025c2bf40d181a201b40e840d18c0601b603680d1012e166414c8097084a1f7a068c02904be216436281b7058101b61fa802904be1dec3884021812e008403680d10d4a1bac2d483d90c19034614c809704b603442bb85e70bf6015c41483c908960eac30940d1812e05e411d80d10b2108ee1ec86a682f3096c14c816d11e101b6010823b06ce05e4036802104b6025c0f5858300ae096c14c85f110520f2422583ab0c8905e6036802104b6059c04b857500ae179401d8231114e1124223844b08660f2405888a081a30a6408f8802810f096c01d823100ae21640ac87f90866020c40988a104820f141e4833502f210e422583b511d6231c068838480db00840d7825b053223c2010c06d0e5a025c01082990b4215dc2c88031023e02043fc8449075616ba010c25f00ae00842f385fb01be00ac215806e8043097c014802102ea21640db86a88043097c14c8021005223ba036c42900da10bc04381af0c05021e217860304be00b4043442f805a0b040d781d184be015c0e8842b84be0f2422582b10c790b060ba825f00ae229c22583c903a320a42f6417584be021e14c88ee80db1c1431886b90852087c0b1802d010e0f441f6823100ae0f3406f83c900da05d405381d107aa11943bf82990462243c1a987e108fe0e241c0839902fa0cac1e180c108a20b02214c3cb012e15fc04b85cd037a169414c8143010a10963fc8449081f0eac2e844078ff211241d585d487b3097442c439d8c4e0ebc310436787b21dfa0e1c55100ae097401d82990462087c1ac81670f96020c1ea83cd07a20ef421c841d076a0f2421a88f7066e227447582b501a201bc12081c703860e741a080e5066a061a109c25d10b21ae20c1c16706a60c3c20483bd06ce060c109833687b30f643ab43f5812e16921f7c0970b550f661ec872c87d700340d543d9879609740f543cb812e17121ddc23500861f8a1d5c31b055d0d3e0d881b70c150c8e35683230e91085623e842904290cde0b388d8864724943ad42b78fbe08763fc8449055e22b418d8766843307940c141fd87d620c20f6c03b120907ae01d842e83d301040b441a387de101a0c5c1af0a6105ee08b86dc82d70eac10e4163823e1ae205ac7d30105012e0f5804b016904b6029882881f706cc37a40e38e96048c38840b5848208fc19382bf031502ce147886c804704743bf8023025a02cc05a811d0e221f7c3fc8449110102ce04f811d0b9a008c059812d00a6047405a845b0e2102d608e86c48167008c059812d023a00d411780830f960f341e883c9086a09041c180b50b8e1af43fd805310f6080407140b582aa04742e6803501061f2c1e8843504820e0c1e483cd045e1fec029887b040202d4071c453016102d6285850d07e902ce011812d023a17343bf8053023a00d4117829501661f0c3e280810ffa0ee405a87f902f6143443a40b3823a044c14a8035045e014c07d823f01661b1205ac08107a20f241e6838300a61ff441580b102f6038c0b540b3816a02cc41583d9078e068c00840fb80a610c421b84350f460f2c2258162818b0c54332403f85261a42011c02301f607a401f811d006a020c3e583cd07a21fe415f8439086a1124120832703fa109413a87bb01de007400f805f018e03143b6883310ee1b8419f812906a20d3c0f641fd823a07f410c419786b2065a0f4c023023a1a0401a80830ff211240f440fb81f6008c096814b023a00d43fd87cb045e1fb41e6805302e60f441e4887b086a0904100838302d60ed415b83d5077a02b4161820102d61154235840f066e0674191818f0349052e08e85cc81f704b4011807f014204742e680ad023a00d411787ed00a603ec1dc877f02aa158c1fa40fb815a00d43fd87ed07a20f2443d8201086a09041e687a30f96014c08e822f122e1e1c397855b0ab20a840cc8177093602341da81cd019a0adc07d83b6804706cc011814b023a0eec3a544259116103618d8790877704741dd87c3064e236c0a243bb823a045c37281af0e6e03bc061414b8046052c04f86f28433027c384416d835e1bb20a5c14b013e04740d786ee825b047434440ed86361742011c02301da19b43a4829502e6047401a853b0b6614e443a87f90866) (q (ReplayFast.packedGroup 6 0xa94131806304a60b240268247064a08dc03d80ab02e20092007c02900c20d4c146808702f602041e6800f0ef9021e01488090a9e0f54187831f00c6125c1a588f5054a09a41288093072e0b541a480ab046e01ec165837f05ee0a241d1810f03a61d22007c6dd07f2239c117800f0f6e1b52030c0610042021c31586b705261f7c3fc844907561dda053c3cf1159018603080630906029c043806100c60a94149809704c6094c19f80d70b360c5c4568303075e167206bc0970afe0a4c04b87df0ff2112405fc3ab115a174a053c06300c2120c053808700c2018c152829304c6094c19f80bf0bde0c5c4568303075e17d205fc029017e0f3c45440bf862e1b0a053c06300c2120c0308087017e018c152829306a60994129833f0c8222a42268465014d02fe03187df0ff21124454848311c5021e04b85c50d7218c404380210ed1021e0308087053a018c241877c810f018c152806104ca094c19f87df07a610041ea8465023e037c1a9836b093204cc0ae815b07661e0a030c0870042025c03080bf0af2164c2da87df0ff2112445683fd0b7502fe1498097045e02fc2ca8573054a018c01a811d04b2094412982d7067e0bec2cd40bf8526025c05f857b0fbe1fe422483ab0b8502fe05f80d7012e018c1498353055a1134232849707fa0cfc2c088950b0d035e04b829304b20ff42c08317115a025c1fe858100c60a94129833f06060ebc2c340bf8526025c3ef87f9089222b41d583fd0ba501860438293004202fc03086ab0c361f7c3fc844907561d52030c09704c2018431540bf817202fc2f480290ef6018c152829304b2094c19f83fd0d5e0c5c4568303075e1aca05fc29306a602fc06b82ad089a11941498063092e0ff419f839d06d5035e03182a505260964129833f07fa188418b88ad073a0c0a05fc29307fa0ada05cc26105260ab42268465012e01841a98063092e0ff419f80a78c6e0dac1d7863c810f0d4c010808701721ad431487510e52047c05340b9810e02e4306861d0666018c1a9849707fa0cfc31980bf01a306c41b140bf853a0d4c23c8445122502e6043875702c61ae41a9872d014f0ccc0de847e810f025c043857d012e16dc04b8597023e029a043c631036e18c401087690eae021c0b182a5012e018412c82510d72037c05f8131017212a425580d701ee0ff40a840bf812e018412c8063054a094c1a5816311ea0d4c23f854f064e079c04940b9854a018c45740878e92025c04385970afa00c405f85c8810f1d240da87490042025c04380b901a2018c152825904a61d241a9802f01f6068445283d507a20c3c1f6847d069a00641b186c103c208f406f80c081270bbc04940fb80c60a94129833f07fa18cc31a847d11f622c2068c61d00520c8a05cc6b50c521fcc4928770810f025c01080870e920d4c05c802f00c217ac4028121064e006431a81e1042902e63a4861d0d5a00a40d088a501be116c1e883d30012001c1f6840109321ea405c81330422056a043c62900c21d42010c095012e021c2d280d1010e00840bc813702ea03ec0c1816c81f706dc07d41a592120c3c226848e81a3021c068871082f3021c3014175805205d2068c137010e0084068825f034a06dc30140d181a2097c0bc8602834b0d4c0bc85ff005e07b440285fb064e236a068c1b701a105e6014891e826f1c14043c095010e00840d283cb012e05e40f98147067616b40d78299012e101c09b41f3812e06dc09b83d5061e20c41938146826f020c0428033026e060c2d541a5810e025c0f981a5012e021c2e241f3810e025c2dc8097029605e20e3c4330095063612d811c82030d4c3d64087812a04040e38087004206340c1825f005207cc10680db08921fe40a28082841b06f448f41f38052097c3bd8736831b00a412f8147067606340f984490ff21de404181bd01c507ce12f88a6831b1c840c68736838f00840808087038e060c0a383270c7207cc30742058676051a0e3c147064e0cec30781f3038e185a0f9c35903621eb20e3c359035a1eb431c4147809a0b241378246810f021c08081470c3d070e08b86d6831b06fc48f41478052097c3bd875e8203021c0108147031a18c410f877f00520d6402b8299046220241ea83cd077a1074172872d02ce0cdc1da82030146040408786dc831b1d5c0c1c33b11b5051e010874903e60d9c318877f015a06cc45283d5077a149c0a3825900520c3c026847d0e66060c19381c2828f06cc45283d107920f3421c83d5077a00a402b82990462051c475824d031a01bc0b38457066e0e341a1819b01ba0ed40e3820705760eda0f9c749010e00840b986310366051c452825907aa0c3c0e981f30eb1074e0d9847d0f05070e1648246828f0d6402b8299005206cc45283d5079a0f441de84390792231444e806f07160d0c06e8493038e08140d34087812a051c01081c303a6097404b820d010e018439b420d84ba183c0f5863883a700bc12e88a7045211220e1c09704ba18c4030877e828f025401081d30386051c04382b303661c820a3c61504ba02b414c82310c1e13ac27381ad042617dc11c8637054e051c17988dd0406083419b830d077a0c4c226888e842706b41ac802f042508e60b38359005e097402b829904621f6c4638335065a112422384330842004421c835711420ad44758377059e) (ReplayFast.packedGroup 6 0x137c130824107520d82034c087036e1382030c1b709c900962b080250ace025404c800f02f900962a7807900c200942b0856701ee01a44188481061e0f5c2268131114e0204270406980c200942b3856101ee0ccc03484e081ef158400380f7075a130c26d80cb80a60542012c02500f614aa012c567004a01a609883d5077a1ecc27f402580c2159c012806909fe159c2b082650f3a0c9c418847908261eca034c56700c200942b083530526130c26d805304ca13dc41183db0892121404688a902660c4c18a828309dd00962b081f7039e07e403480250986136c26084e3020200b414f848f01f208c445c825f06620cac2248191033605dc3d8814f0fa2243400881cd019624241cc82bd030d03de27080f70a45089613088ba843f1e8444241a184c200bc0298295055a1ec40a788bb088e063c10087a303420234205821b8446033420d421984c2053a10ac0530f79070e0e1861e829f0a540a741c383861bda109c0210b45084630380210c0104de1508353026d08361c7839306a101b612c806c83fb1e8c20e808d05ca0c220f9c7a5106907b601a8827106903a607482e0827f07241b740b3909e0f840594117822e04fa0f3c87901ad04fe09f83cd1121077e0fe88a883b706c43d941d3866602fa0dfc281046a0bc416241a1831e1ee20cbc8c707c220d20c5c83507c222b20c1c231103d02ae055822482fb001c28c417b853620320bcc29d060505d61ff827682e3014c0b6c1c91109034e3d1843901a505ae14a805310c2223a0b4c231121d058e133805f06761f9c0adc3b1115609fc16d415381b2241a0a8c26103921ec20a7c2ad10b620aa0a3c02f079210d4405887a826f06dc49041318066020a094c7c11119049e08f84730fbd02c601580b0821f0264010407d85e601f411b88ce821304d4427410592060f6a07dc1b7032d03e642b88d081ef001c2b083ad01ee01ec03084c9005203e41ed87f901061de40df8113043614ca07cc07b000e15841d6806109920b1c2a140f7800e15841d6807b09f103261bd837903b607640b5407b809e01ea049c7a108ad020613084c280f302740034061813e001a026c12b0125010e12f82c0807b097c4144007809a001c28e402580f208d402487e2800f001c27f400b8592225a003c03d001604d408b87bf00c207d40fc800b01f2053c01e8117026a0a5404283cd0ff21e8c1fc813f089202344278007020a0b9401280430556008c18980810a7a12242a0408181921522021c03d0016045c0428025052a04d41e687a3011a0144427813f03ea07e407c814f0102010c1be83790102010419e825903b212cc25884af02fa149444c852e8103129425187e2804b002c09a803d022e0f3414a87a3011a0144427813f0f7e03dc265400b807a002c012805d0102144a063c25b0045020614a8093022602141e687a3018d009601e802500c306dc26b81e90315009603f848c8017144c005803d0126044c03083cd0f46134c02980250f7d018608987df0ef2021426284d7025206fc263400b807a002c1e680fb00fa024c0898081004e00cc03081e90a4903ee28a886b03d2143a005c7a3052a002c063c0250119002e3d1810f0ac2002c14a81f503f2076c0ef85131096054c08882e50d4500f607d84e9018e04243d18079007a0184087c54900ba00944274109818e1e8c07d829509a6014c01284a0818f13a407d83c507d2042406381130a26134c093812b00a6142429a882901be00ac12c82610a7e225c3f782bf0a5607940604109813613a201bc167006e086207dc4e901f601e409a829502121e8c421884f09a6152401e806082130f14084809b09a5042602980df108a02ec4448259057e225c29f40fb813614242698135052a12843d1844701f60ac42b540fb84c2210429f40f1808e05a206bc4471151032602f83bb04ce129a063c513012707d40fc81db03be042442888e4804b20d409981db03be144c012855c80f707740ec87f4809b1474049809501e21574464804d00f6097c2a4407b812e134a026c09709a6035c11a807b009a1f8c02884e9009a07640ef80290592031c06480d90226205a06bc54901f6025c26184c50996047c14780d70636136207dc05701f608ec26e40fb90b21422078c09501e103de1d084d481e3158404b853f09a6021c27440d780621f52049c09301ae025427440d7812e134c18b829100520aac22487f90102044c091821b0a69024e04b84d300f6097c13085490a7e08dc03187e30ace0124007856080c307740ef8237100100961798110801f0084030800f004a18ac0498147064e0cec39580bf837a21ac20288308127025c2df80870ea50096030802500c60a941328253069a051a012c0630742003c01280970afe01840078025012602fa056c00b10f1024e30f84e9089210cc056822f04c200bc4508241057e0ca419780d70bee0a940318497069623d404980f1054a09a40318497069623d40498397063e0b8a06bc29306a611342328389088e23a443c84ed05d902fe45688a704c21882012c0630742009405f84490ff2025c40480350b7102fe1498097017d009601483cf0049021e130811c804b0a4c15683ab115a09843b3400f80421da41e5863100c60e840148061001e00940bd808107aa0c3c13182c9009a091c193835306760d8c0de872c804b)))) (q (q (ReplayFast.packedGroup 6 0x24e04180a3049202c40498737018306dc014825f00ba08c43f681f9079a1fe41c580bd02f5028e0418249018202c2041c18f035e064c05181250066020c1e687a31066213c09983d5077a017411881ad0f1e1b9c1aa82f302ce073c0d441258066020c1e687a3024a1fe4224828f07561e320e7c3b5040620ba051c0a3032506b6019882481470924058809f0066020c1e687a3109e04cc1ea83bd00ba0a3c11885cd02ce0d5443983b5083a080c07f80a305ca04442cf418f84be06bc0c7419b8ff211241d587628327064c12f8033007a0a3c47781bd0289064e0cd8193012e0a3c2e6842510d5066e0c9828f0d1221ac3fc844907561a320c9c2490162027c059417782ee1f5a0c7c03310a905b601e863882530c5405a4101807a15fa057c0af002100f603f82490079030604c8668816702642c64093813e16aa022c46f08b221a201ec09d004100e60f58668804300ec0588021012600e42ef863b0c7a10b41f081d8807302c4465803d0072040421687a3088e07643b140398ec200e404d85ce8073017412d81970f1600e401786c7016603040fa884f065e0f6c1ee8433079204a4450403d8ce21a2c04d825b114e112c1e48447087211242198353051e08c42c681cf00ae00bc4508871007a222412082bf019e03641978045070a239c32a40938076008431c88cb01621e3c344875f1092024a0b4c02f0fb5008604a80210c75055e04b85ce82530c5c12d80391056055c06e884f070a04a2079c1b103bd034e1a9828f04b6229c2268465071207ac01783bf031d00e601c805d04b620a406f83c7078a1ef4079843301a621fa09dc31b062e1e62073c31b062e1cfa01dc03b0c1e039c0b680e7007602c42ef800f0c75039e01d863881b7025c34a409384b60a3c20682aa8077026c01d4043835a1d2a01dc0b10076010c06d85cd0126173a06dc0db091e097c02e8197005a0a3c118844708961e8c21c80bd07921e9c09c813b11a221c443d838b0326066c211847708c20b441ba82b902d20d1206dc25f01ce097c06d40e780ba111c22587a3079220d4084884f10521e24372813310ce1b12021c5ab0e72097c073403b807602c4021858d0042173a021c0950ce209bc00580430c9902de1ae8420807702c412d803b00ba065c0e880b711c107d63e481570429075621e824a83a3096c2d5802f03a20ac439d41d18a5a14a40e0418f80ba229c22387b10f46063c427403b84b60a3c0e8803b012a1a2419988d683a316ac294852d0cd21cdc017802103a102de22480b7086610642e64017802e214a05bc02f00ae096c1478449088e112c219843907922284120887111a620a419a80b6839f16343ee864c8167096c345805d0166065c0d2c0c10f1505de18d8762818304cc09a88670dcd02c60bb80b101821c4432e80810e25068e04086f082ef05dc30141998346000a0bbc0b101361692080c25b01cf10b41f088a681631c44073802d0e06015c147825f046202c40d88177114e069408088b901f21124223844b07020cac0cc819b071610e41e4887100de033c32e87b1039e02f40e682b9120105de12f851f0a42084c33140b183aa1c4a038c02d0892111c22584330792090411f807102ee02c2062c0c50cbd06b60d681d6806f06b401b40e781ce01ac0508703051e097c0ea821100521c6c0db88ee81cf039c46586ec831f03e40c9825f1172053c100818e81cf07d437d80e70bfe086c381825f122907d6073822083a30a3c12f8231091e03e446b886f11721124223844b06420cbc24387cf08720f242388475056a21c40fa846908be033c0e842218e061c440c6860281cf1c0c37686f704be0a3c2478447087221c422583c901f2011c02b8231005e235c43781f511720c9c10080cf032206240ce816508220fdc05880e6843f0a3c12f88d710de238407c88b906420e0c22581910792118c10081f4843700a401785fe8427014c14a802d1176053c15687b10332066c22484470fa210543d1808d019a088c1f1816703620d54439836506c60e6c1c0832b08d208cc00882bd0f9d075e0e4821f0f6507060298295088e112c3d183c9011e023443d882b038a070406687aa83ab008438140c1812e084c2d340bd83aa075c1da40038182000c05e42198ffe07620ffc49d021107e6468851b0fd905160a2863883ef00bc10c415984ba05620fac02f112507ce01a824083e30cec3fb4045808a23f20f4c067118105ee014817a83bb00ac46a41d985260eaa007c155001d073e118890c836706cc45a419f869e188c0d78726831f086c205819c830f0c5c0c2c8a9105a111a0bec1c9110505b6049863a82a307cc3ef41478442063c0ff819e816b0a5405a4131872a0e4c127412f825e0222068c35501a103de095830a81e306bc41f40c9875e203c1b8827b067e0c04166892a81770bcc0854093839206c4423408186a60a540db81c9092a0014000821f109901de02f826d00ed01e60e4888500f2024a03dc33b04de0a1a03cc26100a6051c1ee888480db014c22387a302d901a614a82930bc501860e48033035e1252003c09f000e153a013c84500da02ea012c561004e00940648061037614aa030c1f703ea07c40fc8536804f00940ee81d903d203c403d8561030a0064013832700c2133c26184c9075a001a030c061019201a427984e109ee) (q (ReplayFast.packedGroup 6 0x27432e80df006e195407b866d0242000c4658668800706ec0f2883107e6000a01bc14d0c9a037c015868b064e098c12182bf106e0fc418781f1106206c4334402984c61e74193828b0092090c04e806d01ee00a4389874d006e232c39c4037829a1b1c09080368053232c02980290316098c3ce828b024a1cd419c80568053232c014406d813a0a2c0a6806d0e261b1c01386e680db232c04e8053051600a40368027024a1b4a036c053029a0494353402980a60494376402580da229a00dc01b004a1d8404c86f7001e1d7a012c01b0ce2187c3b080810ebd006e00d8025005100b600a862c805303bc00a8775001e026438140258036009404c88c90f1e1c443c4807d0f2100960128029005a2324479878b10121fe42248793062a0aba016c0250052232404c88090ff2112401688a8804b18ec00780990c05006e06b80cf004a006c05040d781a600543ba867901021dca067c0cf007e035c01480e50d0e1a3418a83cf055d039606b81b7005202d407280810f15039618a80810f25035e2ef863b0c6e014c1a9863d075e04fa06ac39501a9033e3c786890f12014c0e4835906de0ebc3c840b781ca1e22046c0cf0c6d01f605b81d880c30d64030405785260a8c16b811105e601f4099835f073e023418387a30626035a00dc2650546120c16b831d0262019c00d814101d2015a01bc2bf01be07940cc803680370a8c18e848305ae1224009801b050a06fa088c2a3022104ee02981258362075a088c3a105ae0bcc00e8311044e044208dc7a302e1043e00f83a0815702ac0f1403f852200fa083c315020d042e14a82910bc1041e03782ae8203005433c40fd802a1dd201fc295007d03e617581e681ab0e4c12a40c3805e0892010c0d9062e0082055c0ab01aa030a077c0150ee5039618b871081a7005431540cf862e180a064c123017903061508842817b00d410c406f889a111c232844300dd02de1528063075e0a4418a844702f2110c19f8499060a095a00cc019024605d2059c0150b7d02be00a8752815300543bb40a384c205a203dc13b11d901be14e80c8805b00b4037807b0ef900b6016878280f70c64382406f86360c54387405790720b640fd404f85ae0c4201ec3170b4900b64718714803304f40918018804304f4093401986321a8200bc7c7020d005601680170676006401680170676008400a802900ae097c0168017009e05cc1478231116e124415680f90892111c2258191031210e41e4816510e201bc0088201019e0aec0ce840b08de02a407e841d03060d6a00cc021002a00a402b825f005a005c027828f046212441568449089606241e481650031005600a8021007a01ec042c0810b9d01ee0168017040a00f400a8021051e09242cc807b0ff21124059840f016101ee0188808803302bc0374017804200b40b98017003201ec060875e80f7008404580c6802f01ec00b80990ce101ee00b8021003200a412f828f049202c43af81b702ed006600c8017804200b412d811d00f6005c06380990226096c08e8035049202c40718093038e056203dc25b0042047401ec0150b99006600a85b8802f008413b802d02e6028a00ac02d002a081412480bd002a008403d818d005a00f40aa8017016d0056016807b004200540898019010a0cec3f8881d013e0a0408d810b01a604cc1ed884e810b092405e802100f6063400a811f003202043584019802a025c0108249013e02c408f864c802b092405e802d016e09cc19d847b0fce036400c81e1008206240b28015103a05bc4558387057e0834072800700f6008414781b70f5202140ff8203079a0f443fc87a307da11244278003075604cc17a869e816f008403d818d051e06dc05b40e5805a025c03d8021051e0394139833b115611ec00c82bf0fce078406c81b7010a0f443fc83ed0892000c1d5865281cb008403d818d012e19243ef87f90892008403d818d012e0a3c1d58674802f048c08980ef002e1d1407780c30385005e13880170fc9034e0898021051e08c43cf811a816f066c042407b80f602dc102802c816f008412480b7012602f604f80b0816f0924010878f013e02c4362803104321e4203dc07b0041024e08f86c480f7025c063875e8043092403d81550041020e17480b680f700f431d810f02da0924058803d013e01ec08085df01a6187a03dc2490162027c01e8083005a0cec027826f048a09fc03d8353007a0a3c11888a7088e10e4080805701f221c419f82cd06a20b7c04980bd03fa177a05ec03d0c6d024e01e80930bbd020e12f857e808b161404b85e28077055c345402d808a00f4307803b01060114016805704be00f411880f9091e0e2c22380bd042618e2049c25f051e08c407c848f088e1e8c21c87a7109e21c41b482fd05fe0aa201dc249008a00ec01e80990bbd020e1248045007600f404f857e808b01140c680350106087c04940a384b60a3c1e683d108720f2421a889d0782234c44f81f303220804190838308c5024e041804504b60fbc011404581061cdc04980a30052015c12f8083051e127c1e683d10ff2049421c83c908920be444e887100de1fac45380cf01ca06440ce80450815049612f828f0ff211241d588c70e7d028e04180930e461cdc13785ab024a1a9c07780170fca044c3f4828f0145049614787df01471fe422483ab0e75) (ReplayFast.packedGroup 6 0x12404b803900aa018c00b85df0006010418b8007021608bc035813d002a0114107803704ea01a402f80d500ee085c2b284f501b217cc1aa827d0bf2191c1d5818b0892111c227805900b61f3c04187a308060b9c0488161038a051c11581e907ce07bc075842708be082c10482d309720b7425b4069802a18ba022c037027a0c5c001818b115a01442278919120e100c06c815d0c3204842f9401780aa018c0018049012e01ac00b85db008a0ccc18b80f2802f0124001809700aa01a430883330072042c00b864680d3018c01b805480c700e431b40558072000c04b810b00aa007405885d904da181c046860900af0abc0e4806e80ab000c04f8604809300e400d8621003600742ff83170006025c2ee813d030a189201ec01b05220a5433940398006026c01c403b803602ba01cc0031096034a013c05102a50096425873c8013220c0af8009004d006e00180970036040407e801b002a1dcc001809b010218aa00dc01d00361c44012800d003a006c3c78003012e1a243c4813d02c603c439b40258006026c00e801b0c71007604f80028037000c00e801b02c61ce200dc00d003a1e2c389801b0d1604f418b85690006026c31d8565007e017c133806b10d606f41e683d30f46100409c8835110600243f380d9004a05841938027828e060200ec0030136003400d826700be007441d8025064e009c01c80810cb900e61a98039036e228a01cc0810d0d007601c801b0006099c02f87e7004a0c9c05f801c8073000c04d800d0036009e31b8603006e177a012c05f04ce056a00ec0810cd1006e04b8002801b212c001c00d0005005e1d584490fa20342006c01b001a173a009c0c500720c6c349400d802e0054024800d0036004c012812b004e16fc2d281c90076096402a829310be226419f801d032a0db201dc1c906a608bc45383910f62112422382e5001210543d181ab02fa080c099810c803b0074028883d0175009e01d803c804b005c01d8049003608bc01e802504b216942cf8057004e03e42e54057802a16fc149885f07420cfc028885d07be11940e4836c804b00ec01e8017003600942cf403d8036163201dc0950025009e01e85ca802f006c2e64013802a006c02480130b8202c400780268027006c2bf8003003600340248017045e00d401d80130b4a172c2c685cd007a045c2cf85cf03a6079c46f85ab05ca044c05581428077022c00d80490b4a1734007803a802f006c001801704b2226c2bf85cd010a163200bc14b0afd004e14a82910b1d0036024801b0006003400b85a50b62173c04a858d002601562e5803d027a0612009c58d0b9e00542df82a30b9a0b5c08883a104d2093c0998013003e01542d5834d031101561a98293002a16fc02a84790742014440340178092006c001857f0b6216942e780c90ba10036024801b001a167c2d882070b4a015c04a858d026a173c1ac81c902fa0f6c1fd841507d6040a006c01b0092015c001800d0b6216942cf857f0b96005c13b400d80920284024801b00060a9c02b80150b62167c2bf85bf0b9e09dc031820703660f34006864a80af16c42d281190b3d01560dd854c8093027400d80030afe0eb42e64039862e031200dc01b012a00e400d800300ae1a1c34482610d16027432e80a3005e231c2248433047e0e0c22583c9089a1194223850109fa0054024822f06521a8c04182e7078611a4228847100d201541a388b10d1901a641482c280af000c130803900a6006c04e80cb0e26065c3c540398006006c04e803900ae1a2400a802f04c21e3c3b983a108f60c9c120811b0861015e344873700a60be40248261045e015c38987930636223c0b58071034a1b1a02bc05300f100e6024803902e601a40178261074211ec19388d68073098402b80390d15015e017826100da1ce4296852900ad01b613081eb0aca15a41094069805e005413087750cf2151c2a580578382229a024c29505261a2a00dc0490036000c02b80150f1e1dcc149809907fa1c440178261016e1f6444784490ff210cc13b811301c6024c025814480af006c31c404980060984011863b0006098401180030196177a00dc0030036021c069401b8006006c05c80870c75006e001808700d2006c02485e309ea13c40b9802f04c2070415640498006021c034835304c2229c22684650712111c3d184490fa200bc46b8329065e21bc11784e70bbe014c06181f703421284442839104020d9411180cd03960e64485401b8006021c130863b03d6183a001c003003616e201bc13d030d00a60c580010169006e001801b0165009e2bd80810b11006e001801b051607c404e85cd0b56173c2d280ed04c61e7419380f28037000c00d402583920d4c14a88a70f6211242238009082a1e8c05681ab01fe024200dc5cd0b9e006c2c6800f0132169200dc0810afd002e082808e8007000c04a801a8007006c01480af020200543ba8773002a0274058800b0d6e00ac01380df0db6053c07b82590e8e1e7444b8121064e0afc3f780030e55002e0058259004900a600d803700521d7a01bc0290ce2014c04e86f703161d7401b8723008709a41d0885f069a11ea01bc13b0ec100a601486890f1e232c04e803701ee014c0218736806f1c4401b80270dc900de145814d0d8900a6131879d064e0a2c0248243057e0534014868b0c9a))) (q (q (ReplayFast.packedGroup 5 0x36001872c8013000c33f400786a60a840e481b5040e0a5c0474003800600340048097000e006c06380130cf6085c06d8651023e02f434b40138006002404b801b004609640038295002a005c42582170d961b240e480130d990056006801b002a000c00e80171096006200ec003062e04f40a88027024d005600d8003012e001c00b8015003a085c328401d8006005c0038295042e1b2c03086a8802b000c006801b002e212c04b80070fbe1fe4224801d003600343ef83d308020f343d1811f0006005c4258015041e002400382950272006418b813d106a049c441815f00b61e3c2af856301c2073405e822c8033047c00480070f2a02f43cb40158012000c04b8015000e1d2c09182770ff2112400c867b10960076456868e80330024003874b0006005c00c82170d9603243664019800600244258295024609dc1e687a302720f4c20083d5081200d4003806b004206e40f28025062e006409e81510ada15bc00e40258012001c3ca80c90f2d00860018009000e009400c8740803b220c368814702fd006e0068003012e001c34480030136000c003802d109618fc18b80070006190c425863f04d60a5402b8644802f001c077400d8006002404b8007001a008c12c801d0cc202c414a884b0e2e1c6c0e4871d0027041c001400d8006026c02a4009800e006c3af4007800e005c00683ad006a000c04b80090202212c10b803f0026029c3274013823e004c46f40178006001c00683ad016200d404b8009109600fc40487f90892004c157400d8012001c001800d012e000c425801b0ce600f404f82170cb2192418b8031023e237a006c009002a006c00180970cdd00260048003002e017c48c8003002e002402f80070042047412c883b01b20a5401a8029001a03ec40487f908920eac019813d062e049c367403381f61e62014c00300be0eb401a80fb036e00ca010c0030012005c003809f00720204001805f0036212c13582170eca20ec01086b08013000c00b805f000e0a540358029006e00ec0e981bd10d60ccc2b283cd07a61fe43d18401089204e41d5884b0f7601043cc85710d9e04f40f6811f0011010600383ad00f500ee01b8017000e00a414a800d036e221c3fc844907561d0c07388a8806f000c00b800700520eb401a805f0346074c0de80338e3204a438f4029800e0a5400d803b006e00cc014821d10d500a600d8725062e00a2019c04100660114094801b003a1bfa022c01b0006027c37c40418006006c04f86e88077000c42580168073006c04086fc806f001c03f801b033d005e003803b036e0eb40588295110e1fe422483ab0151001e001809b0006) (ReplayFast.packedGroup 4 0x641ed83dd05e610541e481a7025a080c40c80208023000401a400b804e010c0124003806e0004005801301160554008804d02560a8401380290002014c012800300760bcc01181c9002e00cc24d8433001a0f7402383c90056097400a83a10222007c0338065029201ca015c02f009604b40104011803200fc0068013008e009c014805301820f6c01280110516008c117802f0056008401c88b3021e0052015c075014a0454431803c80230fec03a8053008e04d409780890042044c052802b007a1f340b28010807f004c002c0050051009e01680410036026c00988cd07be1194014801d039200fc0134041813a00b6000802c807f0d4c407401787b60724150849b002d00f607a81dc802f0d640e482a107b61214047842d0122014400b813305460b5c12b83730546013a000c0290002007201dc0f7005900e612e829b005e006409a81090f9221941ed83dd065e0374219823f070a075201bc09d003500d6009800b813600b2002c0530065000615081c9026e06dc0028001001500ce1508032802309e4008403383921ebc0ed40038006154a018c0030e9100b600186308053000c3bf402780061e0a012c0030ef9008e00187568043000c35c401d80061e0200dc0030e09006600186dc802f000c2de401580061da2009c0030b89)) (q (ReplayFast.packedGroup 1 0x400d800f00390006004801d005a00dc0018001006a001c002800c800f00c400580151196008c008825d00ba009c012802906a6072400381b5085a) (ReplayFast.packedGroup 0 0x202640008029012a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14719 : (runProg 6 (evenMask 217) (s14719,get4 s14719 0) p14719).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1043 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [24, 58] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6147 := (m.poolC false [6, 45] [58] 0 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6223 := (m.poolC false [9, 53] [58] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 45] [58] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 53] [24] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 53] [58] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6661 := (m.poolC false [45, 53] [24] 0 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6663 := (m.poolC false [45, 53] [58] 0 0 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6667 := (m.poolC false [45, 54] [58] 0 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6705 := (m.poolC false [53, 63] [24] 0 0 (by decide))
  have Z6707 := (m.poolC false [53, 63] [58] 0 0 (by decide))
  have Z6711 := (m.poolC false [54, 63] [58] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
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
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h24 h38 h46 h52 h72 h85 h88 h108 h110 h116 h120 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u87 := (R u120 (R u88 (R u72 Z1237 72) 88) 120)
  have u86 := (R u120 (R u88 (R u72 Z1243 72) 88) 120)
  have u84 := (R u120 (R u88 (R u72 Z1246 72) 88) 120)
  have u96 := (R u120 (R u88 (R u72 Z1247 72) 88) 120)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u56 := (R u120 Z2859 120)
  have u119 := (R u120 (R u116 (R u88 Z2892 88) 116) 120)
  have u118 := (R u120 (R u116 (R u88 Z2898 88) 116) 120)
  have u104 := (R u120 (R u116 (R u88 Z2904 88) 116) 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s14719 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u27 Z1402 27),Z3472,Z6937⟩,⟨(R (R (R Z269 u5 5) u8 8) u38 38),(R u101 Z1891 101),Z3817,(R (R Z7149 u104 104) u118 118)⟩,⟨Z637,Z2403,(R (R Z6147 u46 46) u110 110),(R Z7453 u104 104)⟩,⟨Z906,(R u57 Z2951 57),Z6726,(R (R (R (R Z7806 u46 46) u104 104) u110 110) u119 119)⟩⟩,⟨⟨(R u65 Z29 65),(R u27 Z1558 27),Z3578,Z6996⟩,⟨(R (R u72 Z401 72) u104 104),(R u37 Z1974 37),Z3881,(R Z7194 u104 104)⟩,⟨Z683,(R u57 Z2490 57),(R Z6343 u119 119),(R (R Z7516 u46 46) u110 110)⟩,⟨(R (R Z1015 u24 24) u52 52),(R u121 Z3144 121),Z6779,(R (R Z1015 u24 24) u52 52)⟩⟩,⟨⟨(R u65 Z64 65),(R Z1735 u38 38),Z3663,(R Z7030 u128 128)⟩,⟨Z485,(R (R Z2138 u44 44) u46 46),Z5879,(R (R Z7271 u104 104) u128 128)⟩,⟨Z760,Z2606,Z6550,(R (R Z7565 u118 118) u128 128)⟩,⟨(R u21 Z1160 21),Z3337,(R Z6853 u118 118),(R u21 Z1160 21)⟩⟩,⟨⟨(R u65 Z126 65),Z1831,Z3724,(R Z7079 u118 118)⟩,⟨Z577,(R u108 Z2274 108),Z6062,(R (R Z7374 u104 104) u118 118)⟩,⟨(R Z802 u8 8),(R (R Z2774 u38 38) u56 56),(R (R (R Z6662 u46 46) u110 110) u118 118),(R (R (R Z7757 u46 46) u110 110) u119 119)⟩,⟨Z1307,Z3390,Z6896,Z1307⟩⟩⟩,⟨⟨⟨(R u1 Z10 1),Z1470,Z3495,(R Z6945 u128 128)⟩,⟨(R Z298 u86 86),(R u101 Z1904 101),Z3824,(R (R (R Z7160 u46 46) u110 110) u118 118)⟩,⟨Z665,Z2430,(R (R Z6210 u46 46) u110 110),(R (R Z7465 u104 104) u118 118)⟩,⟨(R (R Z932 u84 84) u86 86),(R u57 (R u27 Z3012 27) 57),Z6739,(R (R (R Z7834 u46 46) u110 110) u118 118)⟩⟩,⟨⟨(R u1 Z36 1),Z1622,Z3604,(R Z7001 u104 104)⟩,⟨Z429,(R (R Z2032 u38 38) u56 56),(R Z4906 u86 86),(R Z7212 u118 118)⟩,⟨Z703,Z2547,(R (R Z6377 u46 46) u110 110),(R Z7531 u104 104)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z3173,(R Z6798 u104 104),(R u21 (R Z1067 u5 5) 21)⟩⟩,⟨⟨(R u65 Z68 65),Z1765,Z3690,Z7043⟩,⟨Z510,(R u108 Z2158 108),Z5990,(R Z7284 u118 118)⟩,⟨Z766,(R u116 Z2623 116),(R (R Z6578 u46 46) u110 110),(R (R (R Z7706 u46 46) u104 104) u110 110)⟩,⟨(R u21 Z1164 21),Z3353,(R (R Z6862 u104 104) u128 128),(R u21 Z1164 21)⟩⟩,⟨⟨Z139,(R u116 (R u108 Z1852 108) 116),Z3776,(R (R Z7089 u46 46) u110 110)⟩,⟨(R u108 Z598 108),(R u37 Z2290 37),(R (R Z6078 u46 46) u110 110),Z7401⟩,⟨(R u21 (R u1 Z842 1) 21),Z2819,(R (R (R Z6667 u46 46) u110 110) u119 119),(R (R (R Z7770 u46 46) u104 104) u110 110)⟩,⟨Z1347,Z3412,Z6907,Z1347⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1501,Z3514,(R Z6957 u119 119)⟩,⟨(R (R Z324 u5 5) u8 8),(R u37 Z1960 37),Z3839,(R Z7165 u119 119)⟩,⟨Z670,Z2434,(R Z6263 u104 104),(R (R (R Z7476 u46 46) u110 110) u118 118)⟩,⟨(R u27 Z945 27),(R u121 (R u91 Z3038 91) 121),Z6750,(R (R (R (R Z7841 u46 46) u110 110) u118 118) u128 128)⟩⟩,⟨⟨(R u1 Z40 1),(R u37 (R u1 Z1672 1) 37),Z3632,(R (R (R Z7010 u46 46) u104 104) u110 110)⟩,⟨Z463,(R (R (R Z2037 u8 8) u38 38) u56 56),(R Z5209 u86 86),(R Z7255 u119 119)⟩,⟨(R Z719 u110 110),Z2559,(R Z6390 u118 118),(R (R Z7544 u104 104) u119 119)⟩,⟨(R u21 Z1102 21),(R (R Z3259 u119 119) u128 128),(R (R Z6833 u46 46) u110 110),(R u21 Z1102 21)⟩⟩,⟨⟨Z88,Z1813,Z3707,(R Z7050 u118 118)⟩,⟨(R u27 Z528 27),(R Z2193 u44 44),(R Z5999 u104 104),(R (R Z7301 u46 46) u110 110)⟩,⟨Z773,(R u116 (R Z2697 u84 84) 116),(R (R (R Z6607 u46 46) u104 104) u110 110),(R Z7733 u104 104)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z3375,(R (R (R Z6873 u46 46) u110 110) u128 128),(R u57 (R u27 Z1258 27) 57)⟩⟩,⟨⟨(R Z164 u8 8),(R u108 Z1859 108),Z3786,(R (R Z7131 u46 46) u110 110)⟩,⟨(R u108 Z607 108),(R u101 Z2316 101),(R Z6093 u119 119),(R Z7409 u119 119)⟩,⟨(R Z878 u85 85),(R Z2831 u56 56),(R (R Z6711 u119 119) u128 128),(R (R Z7775 u104 104) u128 128)⟩,⟨(R u91 Z1378 91),Z3418,(R Z6914 u118 118),(R u91 Z1378 91)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1545,Z3524,(R Z6990 u119 119)⟩,⟨(R u88 (R u72 Z387 72) 88),(R u37 Z1970 37),Z3861,(R (R Z7172 u119 119) u128 128)⟩,⟨Z674,Z2445,(R Z6318 u104 104),(R Z7481 u119 119)⟩,⟨Z992,(R u57 Z3111 57),(R (R Z6758 u46 46) u110 110),(R (R Z7848 u119 119) u128 128)⟩⟩,⟨⟨(R u1 Z44 1),(R u101 (R u65 Z1704 65) 101),Z3642,(R (R (R Z7024 u46 46) u110 110) u118 118)⟩,⟨Z480,(R u57 Z2076 57),(R Z5356 u84 84),(R (R (R Z7266 u46 46) u104 104) u110 110)⟩,⟨Z729,(R u116 Z2570 116),(R Z6521 u118 118),(R (R (R Z7555 u46 46) u110 110) u119 119)⟩,⟨Z1112,Z3321,(R (R Z6842 u46 46) u110 110),Z1112⟩⟩,⟨⟨(R u1 Z99 1),Z1818,Z3716,Z7072⟩,⟨Z565,(R u108 Z2205 108),(R Z6026 u128 128),(R Z7362 u104 104)⟩,⟨Z790,(R u37 (R u21 Z2716 21) 37),(R (R Z6617 u104 104) u118 118),(R (R Z7745 u104 104) u118 118)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z3382,Z6886,(R u121 (R u91 Z1284 91) 121)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),(R u37 Z1882 37),Z3810,(R (R Z7139 u46 46) u110 110)⟩,⟨Z618,Z2382,Z6130,Z7448⟩,⟨Z890,(R u121 Z2934 121),Z6721,(R Z7789 u119 119)⟩,⟨(R u91 Z1385 91),Z3441,(R Z6930 u119 119),(R u91 Z1385 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1447,Z3475,(R (R Z6940 u46 46) u110 110)⟩,⟨(R (R (R Z270 u5 5) u8 8) u38 38),(R u101 Z1895 101),Z3818,(R (R Z7150 u104 104) u119 119)⟩,⟨(R Z639 u5 5),Z2406,(R Z6201 u104 104),(R (R Z7455 u46 46) u110 110)⟩,⟨Z908,(R u57 Z2954 57),(R Z6728 u118 118),(R (R (R (R Z7807 u46 46) u104 104) u110 110) u128 128)⟩⟩,⟨⟨(R u65 Z31 65),(R u27 Z1570 27),Z3579,(R Z6998 u118 118)⟩,⟨Z406,(R u101 Z1995 101),(R Z4194 u86 86),(R (R Z7196 u46 46) u110 110)⟩,⟨Z685,(R u57 Z2493 57),Z6362,(R (R Z7525 u46 46) u110 110)⟩,⟨(R u21 Z1043 21),(R u121 Z3149 121),Z6784,(R u21 Z1043 21)⟩⟩,⟨⟨(R u65 Z65 65),Z1760,Z3666,(R (R Z7034 u118 118) u119 119)⟩,⟨Z506,(R (R Z2140 u44 44) u46 46),Z5954,(R (R Z7278 u46 46) u110 110)⟩,⟨Z761,Z2613,(R Z6562 u119 119),(R (R Z7566 u119 119) u128 128)⟩,⟨(R u21 Z1161 21),Z3341,(R Z6855 u128 128),(R u21 Z1161 21)⟩⟩,⟨⟨(R u65 Z127 65),(R u108 Z1846 108),Z3750,(R Z7080 u119 119)⟩,⟨Z579,(R u108 Z2275 108),Z6066,(R (R Z7375 u104 104) u119 119)⟩,⟨(R Z826 u96 96),(R (R Z2776 u38 38) u56 56),(R (R (R Z6663 u46 46) u110 110) u118 118),(R (R (R Z7758 u46 46) u110 110) u128 128)⟩,⟨Z1319,Z3401,(R Z6899 u119 119),Z1319⟩⟩⟩,⟨⟨⟨(R u1 Z11 1),Z1476,Z3508,Z6949⟩,⟨Z300,(R u101 Z1938 101),Z3830,(R (R (R Z7161 u46 46) u110 110) u119 119)⟩,⟨Z666,Z2431,(R Z6221 u118 118),(R (R Z7466 u104 104) u119 119)⟩,⟨(R Z933 u84 84),(R u57 (R u27 Z3014 27) 57),(R Z6740 u104 104),(R (R (R Z7835 u46 46) u110 110) u119 119)⟩⟩,⟨⟨(R u1 Z37 1),Z1625,Z3613,(R (R Z7003 u46 46) u110 110)⟩,⟨(R u65 Z437 65),(R (R Z2033 u8 8) u38 38),(R Z5058 u86 86),Z7248⟩,⟨Z705,Z2548,(R (R Z6378 u46 46) u110 110),(R (R Z7533 u46 46) u110 110)⟩,⟨(R u21 (R Z1068 u5 5) 21),(R (R (R Z3205 u110 110) u118 118) u128 128),(R (R Z6800 u46 46) u110 110),(R u21 (R Z1068 u5 5) 21)⟩⟩,⟨⟨(R u65 Z69 65),Z1787,Z3691,(R Z7045 u104 104)⟩,⟨(R u27 Z515 27),(R u108 Z2159 108),Z5994,(R (R Z7290 u118 118) u119 119)⟩,⟨Z768,(R u116 Z2630 116),(R (R Z6579 u46 46) u110 110),(R (R (R Z7720 u46 46) u110 110) u118 118)⟩,⟨Z1167,Z3359,(R (R Z6869 u46 46) u110 110),Z1167⟩⟩,⟨⟨Z141,(R u108 Z1853 108),Z3780,(R Z7094 u128 128)⟩,⟨(R u108 Z600 108),(R u37 Z2291 37),(R (R Z6079 u46 46) u110 110),(R Z7403 u104 104)⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z2827 u56 56),(R (R (R Z6670 u46 46) u110 110) u128 128),(R Z7771 u104 104)⟩,⟨Z1350,Z3413,(R Z6909 u104 104),Z1350⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1507,Z3517,(R Z6958 u128 128)⟩,⟨(R Z352 u87 87),(R u37 Z1961 37),Z3840,(R Z7166 u128 128)⟩,⟨Z671,Z2435,(R (R Z6270 u46 46) u110 110),(R (R (R Z7477 u46 46) u110 110) u119 119)⟩,⟨(R u27 Z954 27),(R u121 (R u91 Z3040 91) 121),Z6754,(R (R (R (R Z7842 u46 46) u110 110) u119 119) u128 128)⟩⟩,⟨⟨(R u1 Z41 1),(R u37 (R u1 Z1677 1) 37),Z3633,(R Z7011 u104 104)⟩,⟨Z466,(R u57 Z2067 57),(R Z5216 u86 86),(R Z7256 u128 128)⟩,⟨Z724,Z2560,Z6494,(R (R Z7545 u104 104) u128 128)⟩,⟨(R u21 Z1103 21),Z3274,(R Z6836 u118 118),(R u21 Z1103 21)⟩⟩,⟨⟨(R u1 Z89 1),Z1814,Z3708,(R Z7052 u128 128)⟩,⟨(R u27 Z531 27),(R Z2194 u44 44),(R (R Z6006 u46 46) u110 110),(R (R Z7314 u46 46) u110 110)⟩,⟨Z775,(R u37 Z2703 37),(R (R (R Z6608 u46 46) u104 104) u110 110),(R (R Z7735 u46 46) u110 110)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z3376,(R Z6877 u128 128),(R u57 (R u27 Z1267 27) 57)⟩⟩,⟨⟨(R Z166 u8 8),(R u116 Z1860 116),Z3789,Z7132⟩,⟨(R u108 Z610 108),(R u101 Z2317 101),(R Z6094 u119 119),(R (R Z7438 u46 46) u110 110)⟩,⟨Z883,Z2832,Z6714,(R (R (R Z7784 u46 46) u110 110) u118 118)⟩,⟨(R u91 Z1379 91),Z3420,(R Z6915 u119 119),(R u91 Z1379 91)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z1547 u86 86) u96 96),Z3572,Z6992⟩,⟨(R u88 (R u72 Z391 72) 88),(R u37 Z1971 37),Z3866,(R Z7180 u104 104)⟩,⟨Z676,Z2455,(R Z6319 u104 104),(R (R Z7486 u118 118) u119 119)⟩,⟨Z1003,(R u57 Z3112 57),Z6759,Z1003⟩⟩,⟨⟨(R u1 Z45 1),Z1712,Z3644,(R (R (R Z7025 u46 46) u110 110) u119 119)⟩,⟨Z481,(R u57 Z2080 57),(R Z5444 u86 86),(R Z7267 u104 104)⟩,⟨Z732,(R u116 Z2583 116),(R Z6523 u118 118),(R (R (R Z7556 u46 46) u110 110) u128 128)⟩,⟨Z1113,Z3322,Z6843,Z1113⟩⟩,⟨⟨(R u1 Z100 1),Z1819,Z3718,(R Z7074 u104 104)⟩,⟨Z566,(R u108 Z2253 108),Z6030,(R (R Z7364 u46 46) u110 110)⟩,⟨(R Z798 u8 8),(R u37 (R u21 Z2719 21) 37),(R (R Z6619 u104 104) u118 118),(R (R Z7747 u104 104) u128 128)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z3384,Z6887,(R u121 (R u91 Z1293 91) 121)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),(R u37 Z1885 37),Z3811,(R Z7142 u118 118)⟩,⟨Z619,Z2385,Z6134,(R Z7450 u118 118)⟩,⟨Z896,(R u121 Z2941 121),Z6722,(R (R Z7796 u119 119) u128 128)⟩,⟨(R u91 Z1393 91),Z3443,Z6932,(R u91 Z1393 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R u21 Z1449 21),Z3491,Z6941⟩,⟨(R (R (R Z271 u5 5) u8 8) u38 38),(R u101 Z1896 101),Z3820,(R (R Z7151 u104 104) u128 128)⟩,⟨(R Z640 u5 5),Z2407,(R Z6203 u104 104),(R (R (R Z7462 u46 46) u104 104) u110 110)⟩,⟨(R (R Z930 u84 84) u86 86),(R u121 Z2976 121),(R Z6729 u119 119),(R (R Z7810 u104 104) u119 119)⟩⟩,⟨⟨(R u65 Z34 65),(R u91 Z1591 91),Z3589,(R Z6999 u119 119)⟩,⟨(R u1 Z411 1),(R u101 Z1997 101),(R Z4196 u86 86),(R Z7207 u104 104)⟩,⟨Z688,(R u121 Z2516 121),Z6366,Z7526⟩,⟨(R u21 (R Z1065 u5 5) 21),Z3160,(R (R Z6787 u46 46) u110 110),(R u21 (R Z1065 u5 5) 21)⟩⟩,⟨⟨(R u65 Z66 65),Z1761,Z3668,(R (R Z7035 u118 118) u128 128)⟩,⟨Z507,(R u108 Z2145 108),Z5962,(R (R (R Z7280 u46 46) u110 110) u118 118)⟩,⟨Z764,(R Z2616 u52 52),(R Z6571 u104 104),(R (R Z7691 u46 46) u110 110)⟩,⟨(R u21 Z1162 21),Z3351,(R (R (R Z6857 u46 46) u104 104) u110 110),(R u21 Z1162 21)⟩⟩,⟨⟨(R u65 Z129 65),(R u116 Z1847 116),Z3756,(R Z7081 u128 128)⟩,⟨Z582,Z2276,(R Z6070 u104 104),(R (R (R Z7385 u46 46) u110 110) u118 118)⟩,⟨Z830,(R (R Z2777 u38 38) u56 56),(R (R (R Z6665 u46 46) u110 110) u119 119),(R Z7761 u119 119)⟩,⟨Z1324,Z3403,Z6902,Z1324⟩⟩⟩,⟨⟨⟨(R u1 Z15 1),(R Z1495 u85 85),Z3509,(R Z6951 u104 104)⟩,⟨(R (R Z322 u5 5) u8 8),(R (R (R Z1957 u104 104) u110 110) u118 118),Z3833,(R (R (R Z7162 u46 46) u110 110) u128 128)⟩,⟨Z668,Z2432,(R Z6223 u118 118),(R (R Z7467 u104 104) u128 128)⟩,⟨(R (R Z935 u84 84) u86 86),(R u57 (R u27 Z3015 27) 57),(R (R Z6742 u46 46) u110 110),(R (R (R Z7836 u46 46) u110 110) u128 128)⟩⟩,⟨⟨(R u1 Z38 1),(R Z1628 u24 24),Z3614,(R Z7006 u118 118)⟩,⟨Z459,(R (R (R Z2034 u8 8) u38 38) u56 56),(R Z5092 u86 86),(R Z7249 u104 104)⟩,⟨Z709,Z2551,(R (R Z6379 u46 46) u110 110),(R (R (R Z7540 u46 46) u104 104) u110 110)⟩,⟨(R u21 Z1100 21),Z3211,(R Z6803 u118 118),(R u21 Z1100 21)⟩⟩,⟨⟨(R u65 Z70 65),Z1788,Z3694,(R (R Z7047 u46 46) u110 110)⟩,⟨(R u27 Z518 27),Z2170,(R Z5997 u104 104),(R (R Z7291 u118 118) u128 128)⟩,⟨Z770,(R u120 (R u116 Z2674 116) 120),(R (R (R Z6605 u46 46) u104 104) u110 110),(R (R (R Z7721 u46 46) u110 110) u119 119)⟩,⟨Z1168,Z3372,(R (R (R Z6871 u46 46) u110 110) u118 118),Z1168⟩⟩,⟨⟨(R Z162 u8 8),(R u116 Z1854 116),Z3782,(R (R Z7122 u46 46) u110 110)⟩,⟨(R u108 Z604 108),(R u37 Z2294 37),Z6081,(R (R Z7405 u46 46) u110 110)⟩,⟨(R u65 Z859 65),(R Z2829 u56 56),(R (R Z6705 u118 118) u128 128),(R (R Z7773 u104 104) u118 118)⟩,⟨Z1355,Z3415,(R (R Z6911 u46 46) u110 110),Z1355⟩⟩⟩,⟨⟨⟨(R u65 Z20 65),Z1526,Z3519,(R (R Z6986 u46 46) u110 110)⟩,⟨(R u88 (R u72 Z382 72) 88),(R u37 Z1962 37),Z3841,(R (R Z7170 u118 118) u119 119)⟩,⟨Z672,Z2443,(R Z6282 u118 118),(R (R (R Z7478 u46 46) u110 110) u128 128)⟩,⟨(R u91 Z977 91),(R u121 (R u91 Z3041 91) 121),Z6755,(R (R Z7846 u118 118) u119 119)⟩⟩,⟨⟨(R u1 Z42 1),(R u101 (R u65 Z1692 65) 101),Z3635,(R (R Z7015 u104 104) u128 128)⟩,⟨Z472,(R u57 Z2070 57),(R (R Z5317 u84 84) u86 86),(R Z7257 u104 104)⟩,⟨Z726,Z2561,(R (R Z6510 u46 46) u110 110),(R (R Z7552 u46 46) u110 110)⟩,⟨(R u21 Z1104 21),Z3317,Z6839,(R u21 Z1104 21)⟩⟩,⟨⟨(R u1 Z91 1),Z1815,Z3712,(R (R Z7062 u46 46) u110 110)⟩,⟨(R u91 Z544 91),(R u108 Z2198 108),Z6010,(R Z7354 u104 104)⟩,⟨Z777,(R u37 (R u21 Z2710 21) 37),(R Z6610 u104 104),(R Z7740 u128 128)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z3378,(R (R Z6882 u118 118) u128 128),(R u57 (R u27 Z1269 27) 57)⟩⟩,⟨⟨(R Z167 u8 8),(R u116 (R u108 Z1864 108) 116),Z3791,(R Z7136 u128 128)⟩,⟨(R u108 Z611 108),(R u101 Z2320 101),(R Z6095 u119 119),(R Z7441 u118 118)⟩,⟨Z885,(R u57 Z2926 57),Z6716,(R (R (R Z7785 u46 46) u110 110) u119 119)⟩,⟨(R u91 Z1383 91),Z3432,(R Z6916 u128 128),(R u91 Z1383 91)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z1548 u86 86) u96 96),Z3574,(R Z6993 u104 104)⟩,⟨(R u88 (R u72 Z393 72) 88),(R u37 Z1972 37),Z3868,(R (R Z7182 u46 46) u110 110)⟩,⟨Z679,(R u108 Z2468 108),(R (R Z6326 u46 46) u110 110),(R (R Z7487 u118 118) u128 128)⟩,⟨(R (R Z1011 u24 24) u52 52),(R u57 Z3124 57),(R Z6763 u128 128),(R (R Z1011 u24 24) u52 52)⟩⟩,⟨⟨(R u65 Z62 65),Z1726,Z3645,(R (R (R Z7026 u46 46) u110 110) u128 128)⟩,⟨Z482,(R u57 Z2083 57),(R (R Z5454 u86 86) u96 96),(R (R Z7269 u104 104) u118 118)⟩,⟨Z733,(R Z2592 u118 118),Z6534,(R Z7558 u118 118)⟩,⟨Z1114,Z3326,(R Z6848 u104 104),Z1114⟩⟩,⟨⟨(R u1 Z101 1),Z1822,Z3721,(R (R Z7076 u46 46) u110 110)⟩,⟨Z570,(R u108 Z2256 108),Z6034,(R (R (R Z7371 u46 46) u104 104) u110 110)⟩,⟨(R Z799 u8 8),(R u37 (R u21 Z2720 21) 37),(R (R Z6654 u46 46) u110 110),(R (R Z7754 u46 46) u110 110)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z3385,Z6891,(R u121 (R u91 Z1295 91) 121)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),(R (R u37 (R Z1888 u5 5) 37) u38 38),Z3813,(R Z7143 u119 119)⟩,⟨Z625,Z2389,(R (R Z6145 u46 46) u110 110),(R Z7451 u119 119)⟩,⟨Z898,(R u121 Z2943 121),(R Z6723 u104 104),(R (R (R Z7803 u46 46) u104 104) u110 110)⟩,⟨(R u27 Z1396 27),Z3446,Z6935,(R u27 Z1396 27)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u21 Z1455 21),Z3493,(R Z6944 u119 119)⟩,⟨(R (R Z272 u5 5) u38 38),(R u101 Z1901 101),Z3823,(R (R Z7158 u46 46) u110 110)⟩,⟨(R Z642 u5 5),Z2429,(R Z6204 u104 104),(R Z7463 u104 104)⟩,⟨(R (R Z931 u84 84) u86 86),(R u121 Z2982 121),(R Z6730 u128 128),(R (R (R Z7815 u104 104) u118 118) u119 119)⟩⟩,⟨⟨Z35,(R u91 Z1592 91),Z3593,(R Z7000 u128 128)⟩,⟨(R u1 Z415 1),(R u101 Z1999 101),Z4214,(R (R Z7209 u46 46) u110 110)⟩,⟨Z702,Z2541,(R Z6369 u104 104),(R Z7528 u118 118)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z3169,(R Z6791 u119 119),(R u21 (R Z1066 u5 5) 21)⟩⟩,⟨⟨(R u65 Z67 65),Z1762,Z3689,(R (R Z7036 u119 119) u128 128)⟩,⟨Z509,(R u108 Z2157 108),Z5986,(R (R (R Z7281 u46 46) u110 110) u119 119)⟩,⟨Z765,(R Z2618 u52 52),(R (R Z6577 u46 46) u110 110),(R (R Z7699 u46 46) u110 110)⟩,⟨(R u21 Z1163 21),Z3352,(R (R Z6860 u104 104) u118 118),(R u21 Z1163 21)⟩⟩,⟨⟨(R u65 Z130 65),Z1848,Z3763,(R Z7087 u104 104)⟩,⟨(R Z588 u44 44),(R u37 Z2287 37),(R (R Z6077 u46 46) u110 110),(R (R (R Z7386 u46 46) u110 110) u119 119)⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z2778 u38 38),(R (R (R Z6666 u46 46) u110 110) u119 119),(R Z7762 u128 128)⟩,⟨Z1344,Z3410,Z6903,Z1344⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),Z1500,Z3512,(R (R Z6953 u46 46) u110 110)⟩,⟨(R (R Z323 u5 5) u8 8),(R u37 Z1959 37),Z3835,(R Z7164 u118 118)⟩,⟨Z669,Z2433,Z6238,(R (R Z7474 u46 46) u110 110)⟩,⟨(R u27 Z941 27),(R u121 (R u91 Z3029 91) 121),Z6743,(R (R (R (R Z7840 u46 46) u110 110) u118 118) u119 119)⟩⟩,⟨⟨(R u1 Z39 1),(R u37 (R u1 Z1666 1) 37),Z3620,(R Z7007 u119 119)⟩,⟨Z460,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R Z5193 u84 84) u86 86),Z7252⟩,⟨Z714,Z2558,Z6382,(R (R Z7543 u104 104) u118 118)⟩,⟨(R u21 Z1101 21),Z3219,(R Z6805 u128 128),(R u21 Z1101 21)⟩⟩,⟨⟨(R u65 Z71 65),Z1812,Z3696,Z7048⟩,⟨(R u27 Z522 27),Z2188,(R Z5998 u104 104),(R (R Z7292 u119 119) u128 128)⟩,⟨Z771,(R u120 (R u116 Z2684 116) 120),(R (R (R Z6606 u46 46) u104 104) u110 110),(R (R Z7730 u118 118) u119 119)⟩,⟨Z1254,Z3373,(R (R (R Z6872 u46 46) u110 110) u119 119),Z1254⟩⟩,⟨⟨(R Z163 u8 8),(R u116 (R u108 Z1858 108) 116),Z3784,Z7128⟩,⟨(R u108 Z606 108),(R u37 Z2296 37),Z6082,(R Z7408 u118 118)⟩,⟨(R u65 Z866 65),(R Z2830 u56 56),(R (R Z6707 u118 118) u128 128),(R (R Z7774 u104 104) u119 119)⟩,⟨(R u27 Z1377 27),Z3417,Z6912,(R u27 Z1377 27)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1532,Z3521,(R Z6989 u118 118)⟩,⟨(R u88 (R u72 Z385 72) 88),(R u37 Z1969 37),Z3854,(R (R Z7171 u118 118) u128 128)⟩,⟨Z673,Z2444,(R Z6317 u104 104),(R Z7480 u118 118)⟩,⟨(R (R Z985 u84 84) u87 87),(R u116 (R u108 Z3098 108) 116),(R Z6756 u104 104),(R (R Z7847 u118 118) u128 128)⟩⟩,⟨⟨(R u1 Z43 1),(R u101 (R u65 Z1698 65) 101),Z3641,(R (R Z7022 u46 46) u110 110)⟩,⟨Z475,(R u57 Z2074 57),(R Z5355 u84 84),(R (R Z7259 u46 46) u110 110)⟩,⟨Z728,(R Z2563 u52 52),(R (R Z6512 u46 46) u110 110),(R (R (R Z7554 u46 46) u110 110) u118 118)⟩,⟨(R u21 Z1105 21),Z3319,(R Z6840 u104 104),(R u21 Z1105 21)⟩⟩,⟨⟨(R u1 Z92 1),Z1817,Z3713,Z7068⟩,⟨(R u91 Z548 91),(R u108 Z2201 108),(R Z6018 u118 118),(R (R Z7356 u46 46) u110 110)⟩,⟨Z784,(R u37 Z2714 37),(R Z6612 u104 104),(R (R (R Z7742 u46 46) u104 104) u110 110)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z3380,(R (R Z6883 u119 119) u128 128),(R u57 (R u27 Z1270 27) 57)⟩⟩,⟨⟨(R Z191 u84 84),(R u37 Z1879 37),Z3792,(R Z7137 u104 104)⟩,⟨Z612,(R u101 Z2322 101),(R Z6098 u128 128),(R (R Z7447 u46 46) u110 110)⟩,⟨Z887,(R u57 Z2929 57),Z6717,(R (R (R Z7786 u46 46) u110 110) u128 128)⟩,⟨(R u91 Z1384 91),Z3437,(R (R Z6926 u46 46) u110 110),(R u91 Z1384 91)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u27 Z1554 27),Z3575,(R (R Z6995 u46 46) u110 110)⟩,⟨(R u88 (R u72 Z396 72) 88),(R u37 Z1973 37),Z3875,(R Z7187 u128 128)⟩,⟨Z682,(R (R (R Z2485 u104 104) u110 110) u128 128),(R Z6341 u119 119),(R (R Z7488 u119 119) u128 128)⟩,⟨(R (R Z1014 u24 24) u52 52),(R u121 Z3142 121),(R (R Z6773 u46 46) u110 110),(R (R Z1014 u24 24) u52 52)⟩⟩,⟨⟨(R u65 Z63 65),(R Z1734 u38 38),Z3661,(R Z7028 u118 118)⟩,⟨Z484,Z2117,(R Z5471 u86 86),(R (R Z7270 u104 104) u119 119)⟩,⟨Z739,Z2594,(R (R Z6546 u46 46) u110 110),(R Z7560 u128 128)⟩,⟨Z1115,Z3327,(R (R Z6850 u46 46) u110 110),Z1115⟩⟩,⟨⟨(R u65 Z118 65),Z1825,Z3722,Z7077⟩,⟨Z576,(R u108 Z2261 108),Z6058,(R Z7372 u104 104)⟩,⟨(R Z801 u8 8),(R (R (R Z2748 u85 85) u118 118) u119 119),(R (R (R Z6661 u46 46) u110 110) u118 118),(R (R (R Z7756 u46 46) u110 110) u118 118)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z3388,(R (R Z6895 u46 46) u110 110),(R u121 (R u91 Z1296 91) 121)⟩⟩,⟨⟨Z247,(R u101 Z1889 101),Z3816,(R (R (R Z7146 u46 46) u104 104) u110 110)⟩,⟨Z634,Z2395,(R (R Z6146 u46 46) u110 110),(R Z7452 u128 128)⟩,⟨Z904,(R u121 Z2945 121),(R (R Z6725 u46 46) u110 110),(R (R (R (R Z7805 u46 46) u104 104) u110 110) u118 118)⟩,⟨(R u27 Z1399 27),Z3470,Z6936,(R u27 Z1399 27)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14719 ok14719)
