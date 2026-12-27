import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1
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
private def s39640 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3252619) (lf 9445777908613570691140) (lf 57349)) (node (lf 3154436131) (lf 1117019164512288870) (lf 3154436131) (lf 3154436131)) (node (lf 35738356162593) (lf 1112516660705427468) (lf 35738356162593) (lf 35738356162593)) (node (lf 57731139018789) (lf 8560136005003482988558) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 81605370723245044522893318) (lf 3211591) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 11611185293) (lf 7895990175650529263644) (lf 11611185293) (lf 11611185293)) (node (lf 7896134315035445444742) (lf 135801497845808) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1007723) (lf 8781532969282489057306) (lf 1007723) (lf 1007723))) (node (node (lf 102815008776339) (lf 878288798956634136) (lf 102815008776339) (lf 102815008776339)) (node (lf 12416622757) (lf 9298167906335885885470) (lf 12416622757) (lf 12416622757)) (node (lf 134705007206597) (lf 1071984262045827123) (lf 134705007206597) (lf 134705007206597)) (node (lf 2056371) (lf 8781641058972081029152) (lf 2056371) (lf 2056371))) (node (node (lf 8191075032088930599054) (lf 963877534318641198) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 33539064438813) (lf 9298023803242437673012) (lf 33539064438813) (lf 33539064438813)) (node (lf 139103322218653) (lf 7305793435686459179020) (lf 139103322218653) (lf 139103322218653)) (node (lf 8389369917) (lf 8117459201921619902512) (lf 8389369917) (lf 8389369917)))) (node (node (node (lf 1597603) (lf 3277083) (lf 1071977664975962192) (lf 1597603)) (node (lf 89464347826477860678582308) (lf 900818891721572376) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 141300197744817) (lf 806234503587856410) (lf 141300197744817) (lf 141300197744817)) (node (lf 1099005867796758692) (lf 999877188910710798) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 1269907) (lf 3178845) (lf 1269907) (lf 1269907)) (node (lf 16040468655) (lf 8412553052910864777244) (lf 16040468655) (lf 16040468655)) (node (lf 1679555) (lf 103366106153020) (lf 1679555) (lf 1679555)) (node (lf 1957999) (lf 9445777885523826507802) (lf 1957999) (lf 1957999))) (node (node (lf 51131384602653) (lf 878294296783290396) (lf 51131384602653) (lf 51131384602653)) (node (lf 1564839) (lf 1035937876733116456) (lf 1564839) (lf 1564839)) (node (lf 9076798001593970114710) (lf 6051225687487578062860) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980582645) (lf 7305757420083579682852) (lf 16980582645) (lf 16980582645))) (node (node (lf 10805829789) (lf 878307492936286266) (lf 10805829789) (lf 10805829789)) (node (lf 95509714830349899516968988) (lf 9298276011418640646208) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 105785658228184424664121374) (lf 1071933684510752780) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 115457138711704186634616894) (lf 9445732861622180626480) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 11208351879) (lf 3440943) (lf 11208351879) (lf 11208351879)) (node (lf 12416589993) (lf 6346391615862070296604) (lf 12416589993) (lf 12416589993)) (node (lf 565315) (lf 87968916832288) (lf 565315) (lf 565315)) (node (lf 9076870068535266164902) (lf 8191075029336124031002) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 116558702772370) (lf 3457383) (lf 116558702772370) (lf 116558702772370)) (node (lf 35737416622121) (lf 8265096193911231774748) (lf 35737416622121) (lf 35737416622121)) (node (lf 6376005711) (lf 1044942877702815812) (lf 6376005711) (lf 6376005711)) (node (lf 909417) (lf 8191147090228696973344) (lf 909417) (lf 909417))) (node (node (lf 14832345229) (lf 1008913529518686238) (lf 14832345229) (lf 14832345229)) (node (lf 8120639513) (lf 7084387488397454164012) (lf 8120639513) (lf 8120639513)) (node (lf 6241869851) (lf 720652911562194956) (lf 6241869851) (lf 6241869851)) (node (lf 2023639) (lf 8560181053094384680996) (lf 2023639) (lf 2023639))) (node (node (lf 11208532131) (lf 1144021520621748288) (lf 11208532131) (lf 11208532131)) (node (lf 103915996946589) (lf 9298185950421209350228) (lf 103915996946589) (lf 103915996946589)) (node (lf 53332690051105) (lf 693632413309550606) (lf 53332690051105) (lf 53332690051105)) (node (lf 70927023841401) (lf 990895278289190972) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 122891) (lf 3277117) (lf 122891) (lf 122891)) (node (lf 128655344124066) (lf 8486258964412544385052) (lf 128655344124066) (lf 128655344124066)) (node (lf 125908377247941) (lf 135800692539428) (lf 125908377247941) (lf 125908377247941)) (node (lf 136904835915977) (lf 792718202181648410) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 2214797335) (lf 3424633) (lf 2214797335) (lf 2214797335)) (node (lf 12953460905) (lf 9298275991627431346204) (lf 12953460905) (lf 12953460905)) (node (lf 14430150867) (lf 122057803939920) (lf 14430150867) (lf 14430150867)) (node (lf 8657707057) (lf 8560172043696106668064) (lf 8657707057) (lf 8657707057))) (node (node (lf 88521357615247) (lf 1116999921246863400) (lf 88521357615247) (lf 88521357615247)) (node (lf 12819341499) (lf 9371900847131911159852) (lf 12819341499) (lf 12819341499)) (node (lf 68725718605909) (lf 7231916387398939181068) (lf 68725718605909) (lf 68725718605909)) (node (lf 16980599019) (lf 7231970450385677025328) (lf 16980599019) (lf 16980599019))) (node (node (lf 99517145063587) (lf 1144030866671910996) (lf 99517145063587) (lf 99517145063587)) (node (lf 8523341883) (lf 806232303625043980) (lf 8523341883) (lf 8523341883)) (node (lf 141302345474209) (lf 8560027918612425900046) (lf 141302345474209) (lf 141302345474209)) (node (lf 8657838145) (lf 8117459212916736180292) (lf 8657838145) (lf 8657838145))))) (node (node (node (node (lf 548869) (lf 3195149) (lf 1044943972181082182) (lf 548869)) (node (lf 11745435815) (lf 1144050657881211000) (lf 11745435815) (lf 11745435815)) (node (lf 70922862567457) (lf 1153019920293822476) (lf 70922862567457) (lf 70922862567457)) (node (lf 128108474425541) (lf 882783597659455502) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 1171597) (lf 3162443) (lf 1171597) (lf 1171597)) (node (lf 103915728511117) (lf 9150368772665060474908) (lf 103915728511117) (lf 103915728511117)) (node (lf 128106595147973) (lf 1044933531652653104) (lf 128106595147973) (lf 128106595147973)) (node (lf 1925347) (lf 8560181047596826542106) (lf 1925347) (lf 1925347))) (node (node (lf 981886983952629915) (lf 878300893584719896) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 9002857885867424759972) (lf 7822194198753371848744) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1098999269653364932) (lf 6051171644292049518604) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 9224480056518695862450) (lf 9445777888822361391136) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 8191210140077751713934) (lf 1135014320159031342) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 35738221977629) (lf 1135017069743407162) (lf 35738221977629) (lf 35738221977629)) (node (lf 8265136760400524181660) (lf 8560172032700990390284) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 139105067049149) (lf 9445624775231123537968) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 4630814725) (lf 3178785) (lf 1153043558988234832) (lf 4630814725)) (node (lf 10920940896786848227364) (lf 963880281621315608) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 106115557105825) (lf 891811142845382682) (lf 106115557105825) (lf 106115557105825)) (node (lf 108203214782563847118798886) (lf 8560280120191559106574) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 14161240211) (lf 3293533) (lf 14161240211) (lf 14161240211)) (node (lf 11745419407) (lf 7896071240443822080028) (lf 11745419407) (lf 11745419407)) (node (lf 1794255) (lf 1112511166368432188) (lf 1794255) (lf 1794255)) (node (lf 61030076833839) (lf 7305649331493499338784) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 121506840682651) (lf 954870333855924252) (lf 121506840682651) (lf 121506840682651)) (node (lf 2023591) (lf 8265105207707556298792) (lf 2023591) (lf 2023591)) (node (lf 8120967255) (lf 7305604284502109274124) (lf 8120967255) (lf 8120967255)) (node (lf 16980549861) (lf 8560136017098110894116) (lf 16980549861) (lf 16980549861))) (node (node (lf 15100813471) (lf 1035935129162006586) (lf 15100813471) (lf 15100813471)) (node (lf 139101174472891) (lf 1135023667752697940) (lf 139101174472891) (lf 139101174472891)) (node (lf 140202833862815) (lf 8781641047976964751372) (lf 140202833862815) (lf 140202833862815)) (node (lf 141304358985919) (lf 7305793462074738245692) (lf 141304358985919) (lf 141304358985919)))) (node (node (node (lf 1253511) (lf 3473717) (lf 1253511) (lf 1253511)) (node (lf 8560118009301034123428) (lf 7822131141761518780444) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1614019) (lf 1071944679626792992) (lf 1614019) (lf 1614019)) (node (lf 66527500755045) (lf 6493992588950267789338) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 2080579607) (lf 3285391) (lf 2080579607) (lf 2080579607)) (node (lf 3288703017) (lf 9371900838335818137628) (lf 3288703017) (lf 3288703017)) (node (lf 7449731143) (lf 1112519962998456388) (lf 7449731143) (lf 7449731143)) (node (lf 7449944145) (lf 7231970441589584003104) (lf 7449944145) (lf 7449944145))) (node (node (lf 1302559) (lf 1144021518340046878) (lf 1302559) (lf 1302559)) (node (lf 16711622837) (lf 900825490133614636) (lf 16711622837) (lf 16711622837)) (node (lf 104576584825608357357961242) (lf 8781370831999322030092) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 141303956185273) (lf 999889283538616356) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 15235080355) (lf 123158725681248) (lf 15235080355) (lf 15235080355)) (node (lf 7084401006900703232156) (lf 8412724221582542372950) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 6510321745) (lf 7231844330904412749838) (lf 6510321745) (lf 6510321745)) (node (lf 70927023808577) (lf 1153024867290447932) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 1206988890263601156) (lf 3375425) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 3288703013) (lf 6641602571436743295004) (lf 3288703013) (lf 3288703013)) (node (lf 1026937276964839618) (lf 1071946878650048548) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 136904835899561) (lf 8781442897289941483546) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1319065) (lf 3187075) (lf 1319065) (lf 1319065)) (node (lf 417827) (lf 8264916051025648255006) (lf 417827) (lf 417827)) (node (lf 14430134419) (lf 127551335628880) (lf 14430134419) (lf 14430134419)) (node (lf 111830139851395718072385586) (lf 8117459193125526880288) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 122606352326807) (lf 878300894926897196) (lf 122606352326807) (lf 122606352326807)) (node (lf 138001394393243) (lf 9150611975841031946284) (lf 138001394393243) (lf 138001394393243)) (node (lf 68725987057693) (lf 8191147079233580695564) (lf 68725987057693) (lf 68725987057693)) (node (lf 17114816731) (lf 8191201142220318539824) (lf 17114816731) (lf 17114816731))) (node (node (lf 125906229436579) (lf 1035945575126450262) (lf 125906229436579) (lf 125906229436579)) (node (lf 12953575611) (lf 891789700019830796) (lf 12953575611) (lf 12953575611)) (node (lf 140752589652128) (lf 7231916388498450808846) (lf 140752589652128) (lf 140752589652128)) (node (lf 141304358969569) (lf 9445624786226239815748) (lf 141304358969569) (lf 141304358969569))))) (node (node (node (node (lf 286739) (lf 3326221) (lf 8560280150977884684358) (lf 286739)) (node (lf 15503515811) (lf 7084252369413516525592) (lf 15503515811) (lf 15503515811)) (node (lf 96718788228421268288241696) (lf 806241099852414990) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 134705812644005) (lf 8781532962685419290638) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 11879587983) (lf 3342667) (lf 11879587983) (lf 11879587983)) (node (lf 26941189316623) (lf 7084360458003596869660) (lf 26941189316623) (lf 26941189316623)) (node (lf 127556839325892) (lf 1071953476324278320) (lf 127556839325892) (lf 127556839325892)) (node (lf 876589) (lf 1044919782925271066) (lf 876589) (lf 876589))) (node (node (lf 18143888236557) (lf 954870333587488792) (lf 18143888236557) (lf 18143888236557)) (node (lf 1515699) (lf 9297942731852075089960) (lf 1515699) (lf 1515699)) (node (lf 5839052823) (lf 7305550241306580729868) (lf 5839052823) (lf 5839052823)) (node (lf 8121131093) (lf 7305703376888051138596) (lf 8121131093) (lf 8121131093))) (node (node (lf 35736342732825) (lf 954870335466537012) (lf 35736342732825) (lf 35736342732825)) (node (lf 68723839311901) (lf 9372080998813587701818) (lf 68723839311901) (lf 68723839311901)) (node (lf 9298167940976408625308) (lf 8117459182130410602508) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 139104664395965) (lf 1071953475720052784) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 4764852231) (lf 3227941) (lf 8560289170271767347292) (lf 4764852231)) (node (lf 128104984289447) (lf 8265096191712208519192) (lf 128104984289447) (lf 128104984289447)) (node (lf 141300197695649) (lf 806234503990509600) (lf 141300197695649) (lf 141300197695649)) (node (lf 131407277777063) (lf 8781695092272004923406) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 12147990675) (lf 3244383) (lf 12147990675) (lf 12147990675)) (node (lf 16040452239) (lf 9298023790048298139676) (lf 16040452239) (lf 16040452239)) (node (lf 1925339) (lf 891820490371940420) (lf 1925339) (lf 1925339)) (node (lf 140203773452463) (lf 8560027928508030550048) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 103914386186381) (lf 1116999920441557020) (lf 103914386186381) (lf 103914386186381)) (node (lf 4362543157) (lf 9150620980841263448104) (lf 4362543157) (lf 4362543157)) (node (lf 6510256153) (lf 8559982881516640485388) (lf 6510256153) (lf 6510256153)) (node (lf 16443547829) (lf 8117450188125295378468) (lf 16443547829) (lf 16443547829))) (node (node (lf 12953329817) (lf 109964250579008) (lf 12953329817) (lf 12953329817)) (node (lf 139100906021037) (lf 1135030264822464608) (lf 139100906021037) (lf 139100906021037)) (node (lf 9371954918371161194654) (lf 9445732841830971326476) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 140204578824415) (lf 8560172059089269456956) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 13490135175) (lf 3424567) (lf 13490135175) (lf 13490135175)) (node (lf 15772000419) (lf 9150296715071022415900) (lf 15772000419) (lf 15772000419)) (node (lf 1613893) (lf 1112485875990003748) (lf 1613893) (lf 1613893)) (node (lf 66527500754985) (lf 8117306067439661121562) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 14429659287) (lf 3359091) (lf 14429659287) (lf 14429659287)) (node (lf 106114751783085) (lf 9150593952646429409308) (lf 106114751783085) (lf 106114751783085)) (node (lf 7449731087) (lf 135802974240838) (lf 7449731087) (lf 7449731087)) (node (lf 1056873) (lf 8191201133424225517600) (lf 1056873) (lf 1056873))) (node (node (lf 18144022421519) (lf 878304193193394216) (lf 18144022421519) (lf 18144022421519)) (node (lf 16711622825) (lf 1026930677746794540) (lf 16711622825) (lf 16711622825)) (node (lf 14832853147) (lf 7231862344203410636812) (lf 14832853147) (lf 14832853147)) (node (lf 1121531563521933496) (lf 8191345250811324891172) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 55528357437477) (lf 138551888470140) (lf 55528357437477) (lf 55528357437477)) (node (lf 9298023808193998979228) (lf 9298185957018279116896) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 53332555735073) (lf 8781370833098833657870) (lf 53332555735073) (lf 53332555735073)) (node (lf 8658067577) (lf 9445723861019995635772) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 13758603405) (lf 3547567) (lf 13758603405) (lf 13758603405)) (node (lf 33538124849165) (lf 7822194192156302082076) (lf 33538124849165) (lf 33538124849165)) (node (lf 12027736546106338197510) (lf 1112496871911751728) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1117020816129425576) (lf 8117414153830718210074) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 32437673631771) (lf 3539325) (lf 32437673631771) (lf 32437673631771)) (node (lf 1466515) (lf 8412526032412612132894) (lf 1466515) (lf 1466515)) (node (lf 6241820755) (lf 130849870561360) (lf 6241820755) (lf 6241820755)) (node (lf 2007251) (lf 9445624766435030515744) (lf 2007251) (lf 2007251))) (node (node (lf 87421577519247) (lf 1026927928967725100) (lf 87421577519247) (lf 87421577519247)) (node (lf 1548349) (lf 1117002670428586030) (lf 1548349) (lf 1548349)) (node (lf 12839492374438441861148) (lf 7231970430594467725324) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2072701) (lf 7305793455477668479024) (lf 2072701) (lf 2072701))) (node (node (lf 810742502202319010) (lf 1026943873429831776) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 12819325103) (lf 135799081926668) (lf 12819325103) (lf 12819325103)) (node (lf 15369789603) (lf 8191147080333092323342) (lf 15369789603) (lf 15369789603)) (node (lf 141304224751809) (lf 1071964470836330564) (lf 141304224751809) (lf 141304224751809))))) (node (node (node (node (lf 1335431) (lf 3260687) (lf 8781695123058330501190) (lf 1335431)) (node (lf 8486285992611741450374) (lf 8264898033328603856920) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 106115691421873) (lf 78073312182286) (lf 106115691421873) (lf 106115691421873)) (node (lf 1099005867797004452) (lf 8560181040999756775438) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 1450145) (lf 3260753) (lf 1450145) (lf 1450145)) (node (lf 11142328850567662002214) (lf 7084387479601361141788) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 647179) (lf 1153018270221000752) (lf 647179) (lf 647179)) (node (lf 1024101) (lf 8781641055673546145818) (lf 1024101) (lf 1024101))) (node (node (lf 51129237069837) (lf 1035935126880305176) (lf 51129237069837) (lf 51129237069837)) (node (lf 2023609) (lf 7896071247040891846696) (lf 2023609) (lf 2023609)) (node (lf 1108007568553951430) (lf 8559928838321111941132) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8389566517) (lf 8560081973902582349860) (lf 8389566517) (lf 8389566517))) (node (node (lf 10625756950164884652056) (lf 1035935128759353396) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 68723570745373) (lf 8265105220901695832128) (lf 68723570745373) (lf 68723570745373)) (node (lf 69825498701855) (lf 9445624755439914237964) (lf 69825498701855) (lf 69825498701855)) (node (lf 1139548161054572732) (lf 8781641067768174051376) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 1237127) (lf 3424553) (lf 9445804943405474496604) (lf 1237127)) (node (lf 128104984289445) (lf 8412724187497681911832) (lf 128104984289445) (lf 128104984289445)) (node (lf 9445602264933595545760) (lf 891811143248035872) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 131407143297191) (lf 6936696432321592819738) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 14295474329) (lf 3514795) (lf 14295474329) (lf 14295474329)) (node (lf 1450033) (lf 1026930676673052700) (lf 1450033) (lf 1450033)) (node (lf 14832738445) (lf 107760126132292) (lf 14832738445) (lf 14832738445)) (node (lf 1076488969238724782) (lf 7231916398394055458848) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 12684894365) (lf 878300893987373086) (lf 12684894365) (lf 12684894365)) (node (lf 4362543145) (lf 6862999537914772619308) (lf 4362543145) (lf 4362543145)) (node (lf 12691900407449786155032) (lf 6493974566855176880140) (lf 12691900407449786155032) (lf 12691900407449786155032)) (node (lf 974951) (lf 9445615761434799013924) (lf 974951) (lf 974951))) (node (node (lf 8265006124671624773784) (lf 1026927930309902400) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 139101174472885) (lf 8265105231896812109908) (lf 139101174472885) (lf 139101174472885)) (node (lf 1843297) (lf 5903651735997144842254) (lf 1843297) (lf 1843297)) (node (lf 9445881521099733975230) (lf 8117459208518689669180) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1646761) (lf 3391803) (lf 1646761) (lf 1646761)) (node (lf 102266259734690) (lf 900812294920142876) (lf 102266259734690) (lf 102266259734690)) (node (lf 11953940565910645915652) (lf 1112496871106445348) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 8121032745) (lf 9445471640749164757018) (lf 8121032745) (lf 8121032745))) (node (node (lf 14429708439) (lf 3539315) (lf 14429708439) (lf 14429708439)) (node (lf 12953460911) (lf 9298185919634883772444) (lf 12953460911) (lf 12953460911)) (node (lf 16040845519) (lf 120952453726259) (lf 16040845519) (lf 16040845519)) (node (lf 1056817) (lf 7305793446681575456800) (lf 1056817) (lf 1056817))) (node (node (lf 52228882915343) (lf 963877533915988008) (lf 52228882915343) (lf 52228882915343)) (node (lf 34638710399003) (lf 8412670155297269645356) (lf 34638710399003) (lf 34638710399003)) (node (lf 14698569883) (lf 8191093036038052151308) (lf 14698569883) (lf 14698569883)) (node (lf 8389615675) (lf 8781650068370359042084) (lf 8389615675) (lf 8389615675))) (node (node (lf 88255274414894044227608610) (lf 1026937276360065108) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 4362592287) (lf 9298276032309361573990) (lf 4362592287) (lf 4362592287)) (node (lf 8657838113) (lf 7305649321597894688782) (lf 8657838113) (lf 8657838113)) (node (lf 70926889394241) (lf 8781695117560772362300) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 9961448981879698046982) (lf 3260741) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 11879686309) (lf 9150359765465805717532) (lf 11879686309) (lf 11879686309)) (node (lf 127008023060679) (lf 1112497971423395888) (lf 127008023060679) (lf 127008023060679)) (node (lf 1117020815994978472) (lf 7305793443383040573466) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 85232590957989897477251082) (lf 3441023) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 11363716799950966136882) (lf 1026930676807270430) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 7852433477) (lf 1112516666074136668) (lf 7852433477) (lf 7852433477)) (node (lf 2023635) (lf 1071944679627030560) (lf 2023635) (lf 2023635))) (node (node (lf 122608365592731) (lf 1135014320024813612) (lf 122608365592731) (lf 122608365592731)) (node (lf 68723839311931) (lf 8264979113515059462196) (lf 68723839311931) (lf 68723839311931)) (node (lf 123709890928845) (lf 8191201122429109239820) (lf 123709890928845) (lf 123709890928845)) (node (lf 8658067517) (lf 8560172052492199690288) (lf 8658067517) (lf 8658067517))) (node (node (lf 1026919682631073957) (lf 1035953271707844708) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 17114325167) (lf 999897532962947084) (lf 17114325167) (lf 17114325167)) (node (lf 6778806341) (lf 7231970431693979353102) (lf 6778806341) (lf 6778806341)) (node (lf 1157564759124410560) (lf 8781641078763290329156) (lf 1157564759124410560) (lf 1157564759124410560)))))) (node (node (node (node (node (lf 90117) (lf 3547567) (lf 9445804930211334963268) (lf 90117)) (node (lf 6912598055) (lf 1135033563021803622) (lf 6912598055) (lf 6912598055)) (node (lf 35738222010401) (lf 1071933684510515212) (lf 35738222010401) (lf 35738222010401)) (node (lf 7852564549) (lf 8781496933888400261134) (lf 7852564549) (lf 7852564549))) (node (node (lf 11745353871) (lf 3227975) (lf 11745353871) (lf 11745353871)) (node (lf 12684992653) (lf 8264925057125391384604) (lf 12684992653) (lf 12684992653)) (node (lf 8486430125394151096454) (lf 990890336124108848) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040943843) (lf 9445615755937240875034) (lf 16040943843) (lf 16040943843))) (node (node (lf 120409073901723) (lf 878294296514854936) (lf 120409073901723) (lf 120409073901723)) (node (lf 12685058213) (lf 9371954882630858309662) (lf 12685058213) (lf 12685058213)) (node (lf 14832804037) (lf 1112519965414375528) (lf 14832804037) (lf 14832804037)) (node (lf 1859795) (lf 8560289137286418513952) (lf 1859795) (lf 1859795))) (node (node (lf 8191210140627843104918) (lf 1026927929101942830) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 68723570860077) (lf 954873084245606452) (lf 68723570860077) (lf 68723570860077)) (node (lf 139103053717709) (lf 882782498147827724) (lf 139103053717709) (lf 139103053717709)) (node (lf 114852675792889672658288700) (lf 8191246178216592326704) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 106663500726406) (lf 3293467) (lf 1153042459476590672) (lf 106663500726406)) (node (lf 10920940892388331929636) (lf 8264952076524132401176) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 141300197744801) (lf 806241100657721370) (lf 141300197744801) (lf 141300197744801)) (node (lf 1892455) (lf 1044913185855504398) (lf 1892455) (lf 1892455))) (node (node (lf 1728659) (lf 3195229) (lf 1728659) (lf 1728659)) (node (lf 131403519221927) (lf 9150422815860589019164) (lf 131403519221927) (lf 131403519221927)) (node (lf 1794253) (lf 103362079621180) (lf 1794253) (lf 1794253)) (node (lf 8523735143) (lf 6493992592248802672672) (lf 8523735143) (lf 8523735143))) (node (node (lf 51131384569869) (lf 878300893853155356) (lf 51131384569869) (lf 51131384569869)) (node (lf 1564823) (lf 1117002670025932840) (lf 1564823) (lf 1564823)) (node (lf 6510272597) (lf 6493947545257412608012) (lf 6510272597) (lf 6510272597)) (node (lf 16712114405) (lf 846766895268331556) (lf 16712114405) (lf 16712114405))) (node (node (lf 106113677910169) (lf 109964250529850) (lf 106113677910169) (lf 106113677910169)) (node (lf 106115557187765) (lf 9372062987713613070400) (lf 106115557187765) (lf 106115557187765)) (node (lf 105785658228184424395685918) (lf 1152998479011381260) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 115457138711701987074490430) (lf 8781695110963702595632) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 13355835527) (lf 3309873) (lf 13355835527) (lf 13355835527)) (node (lf 128105521225897) (lf 6420178592157042720796) (lf 128105521225897) (lf 128105521225897)) (node (lf 581699) (lf 135800424103968) (lf 581699) (lf 581699)) (node (lf 9076870067985174806694) (lf 8560009910810986151962) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 116560313385106) (lf 3195245) (lf 116560313385106) (lf 116560313385106)) (node (lf 3288719401) (lf 8412670146501176623132) (lf 3288719401) (lf 3288719401)) (node (lf 7449747535) (lf 1112516664463523908) (lf 7449747535) (lf 7449747535)) (node (lf 1056879) (lf 8560081971703559094304) (lf 1056879) (lf 1056879))) (node (node (lf 14832607389) (lf 1026927928028200990) (lf 14832607389) (lf 14832607389)) (node (lf 12953526453) (lf 7822257251347178405932) (lf 12953526453) (lf 12953526453)) (node (lf 8255168603) (lf 8117288045344570212364) (lf 8255168603) (lf 8255168603)) (node (lf 2039929) (lf 8781541981979301953572) (lf 2039929) (lf 2039929))) (node (node (lf 1351843) (lf 116561655914580) (lf 1351843) (lf 1351843)) (node (lf 139100905971885) (lf 9298194957620464107604) (lf 139100905971885) (lf 139100905971885)) (node (lf 6510338129) (lf 8559982882616152113166) (lf 6510338129) (lf 6510338129)) (node (lf 8658083965) (lf 999902477678149692) (lf 8658083965) (lf 8658083965)))) (node (node (node (lf 221195) (lf 3309885) (lf 221195) (lf 221195)) (node (lf 1417261) (lf 9150341751067296202780) (lf 1417261) (lf 1417261)) (node (lf 954875284611965122) (lf 1112510065246175268) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 136904835915945) (lf 8117360110635189665818) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 3825475609) (lf 3449251) (lf 3825475609) (lf 3825475609)) (node (lf 864788446912544936) (lf 9372062967922403770396) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 14698586323) (lf 135804584968272) (lf 14698586323) (lf 14698586323)) (node (lf 13577380159482652917808) (lf 8781532972581023940640) (lf 13577380159482652917808) (lf 13577380159482652917808))) (node (node (lf 105014166282395) (lf 1135014319756378152) (lf 105014166282395) (lf 105014166282395)) (node (lf 105016045559963) (lf 8265105209906579554348) (lf 105016045559963) (lf 105016045559963)) (node (lf 68725718605853) (lf 7305703363693911605260) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980599003) (lf 7305757426680649449520) (lf 16980599003) (lf 16980599003))) (node (node (lf 125905424130211) (lf 1008923970718318603) (lf 125905424130211) (lf 125905424130211)) (node (lf 4228243487) (lf 806241099718197260) (lf 4228243487) (lf 4228243487)) (node (lf 140752589668572) (lf 8781388847497343172622) (lf 140752589668572) (lf 140752589668572)) (node (lf 141304359002361) (lf 8191246189211708604484) (lf 141304359002361) (lf 141304359002361))))) (node (node (node (node (lf 155655) (lf 3244301) (lf 1071965570347958342) (lf 155655)) (node (lf 11342766215) (lf 1144052856904466556) (lf 11342766215) (lf 11342766215)) (node (lf 35737953509409) (lf 1153057303689166860) (lf 35737953509409) (lf 35737953509409)) (node (lf 128108474425509) (lf 8117450176030667472910) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 11879440525) (lf 3195211) (lf 11879440525) (lf 11879440525)) (node (lf 103915460010125) (lf 9297942725255005323292) (lf 103915460010125) (lf 103915460010125)) (node (lf 13490512069) (lf 1112516663121346608) (lf 13490512069) (lf 13490512069)) (node (lf 2056427) (lf 8781541976481743814682) (lf 2056427) (lf 2056427))) (node (node (lf 981886983818403986) (lf 878304192119652376) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 516153) (lf 8412490009113151242280) (lf 516153) (lf 516153)) (node (lf 1761367) (lf 6493893502061884063756) (lf 1761367) (lf 1761367)) (node (lf 2007157) (lf 9445804910420125663264) (lf 2007157) (lf 2007157))) (node (node (lf 1318945) (lf 1144021519413788718) (lf 1318945) (lf 1318945)) (node (lf 68723839311925) (lf 9298113878533520130106) (lf 68723839311925) (lf 68723839311925)) (node (lf 9298167940976811344028) (lf 8781532961585907662860) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 141304224719069) (lf 990888681219424304) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 1105927) (lf 3211553) (lf 1071984262045827152) (lf 1105927)) (node (lf 11342766245) (lf 1008916277895102488) (lf 11342766245) (lf 11342766245)) (node (lf 141300197728433) (lf 98416626106394) (lf 141300197728433) (lf 141300197728433)) (node (lf 131407277777123) (lf 8781641049076476379150) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 10537345171) (lf 3342685) (lf 10537345171) (lf 10537345171)) (node (lf 16040452263) (lf 8265006121918684200988) (lf 16040452263) (lf 16040452263)) (node (lf 1925327) (lf 1112516663926652988) (lf 1925327) (lf 1925327)) (node (lf 69826438324271) (lf 738678305187987488) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 10537361549) (lf 963877533110681628) (lf 10537361549) (lf 10537361549)) (node (lf 2023575) (lf 9298167911833444024360) (lf 2023575) (lf 2023575)) (node (lf 6510272537) (lf 693631313797922828) (lf 6510272537) (lf 6510272537)) (node (lf 16980549845) (lf 9445579732637779984420) (lf 16980549845) (lf 16980549845))) (node (node (lf 12953329821) (lf 1116999922454822970) (lf 12953329821) (lf 12953329821)) (node (lf 103916399665309) (lf 1008923977697722454) (lf 103916399665309) (lf 103916399665309)) (node (lf 140202699579551) (lf 9445723834631716569100) (lf 140202699579551) (lf 140202699579551)) (node (lf 141304358887647) (lf 882808886426894396) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 1384583) (lf 3522869) (lf 1384583) (lf 1384583)) (node (lf 11745468579) (lf 7895918118056491204636) (lf 11745468579) (lf 11745468579)) (node (lf 1630403) (lf 1071955128343183392) (lf 1630403) (lf 1630403)) (node (lf 57731273498665) (lf 6936714446720102334490) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 10268893331) (lf 3441009) (lf 10268893331) (lf 10268893331)) (node (lf 4362477613) (lf 8265105201110486532124) (lf 4362477613) (lf 4362477613)) (node (lf 5302181903) (lf 1153029268759904324) (lf 5302181903) (lf 5302181903)) (node (lf 7449944113) (lf 7305757417884556427296) (lf 7449944113) (lf 7449944113))) (node (node (lf 18144022454287) (lf 878296496611885096) (lf 18144022454287) (lf 18144022454287)) (node (lf 12953526441) (lf 8265006130714777223212) (lf 12953526441) (lf 12953526441)) (node (lf 14967087323) (lf 9445453618654073847820) (lf 14967087323) (lf 14967087323)) (node (lf 1153058410315284712) (lf 1044925280483409956) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1859747) (lf 125357748936804) (lf 1859747) (lf 1859747)) (node (lf 9298023808194401697964) (lf 9150593984532266614870) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 8657838173) (lf 720654011073822734) (lf 8657838173) (lf 8657838173)) (node (lf 8658083937) (lf 8191345264005464424508) (lf 8658083937) (lf 8658083937)))) (node (node (node (lf 1206988891270258698) (lf 3408193) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 33538393350157) (lf 6862963500321660567580) (lf 33538393350157) (lf 33538393350157)) (node (lf 1630279) (lf 846775148047990832) (lf 1630279) (lf 1630279)) (node (lf 128108474212521) (lf 9445525683944693301274) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 12416458905) (lf 3219847) (lf 12416458905) (lf 12416458905)) (node (lf 1482931) (lf 8412490003615593103390) (lf 1482931) (lf 1482931)) (node (lf 14698569875) (lf 135805256138832) (lf 14698569875) (lf 14698569875)) (node (lf 2023669) (lf 8191246169420499304480) (lf 2023669) (lf 2023669))) (node (node (lf 105014166282383) (lf 878307491996762156) (lf 105014166282383) (lf 105014166282383)) (node (lf 12819325083) (lf 9297996778346138517550) (lf 12819325083) (lf 12819325083)) (node (lf 68725718556701) (lf 8560081960708442816524) (lf 68725718556701) (lf 68725718556701)) (node (lf 17114816699) (lf 8560136023695180660784) (lf 17114816699) (lf 17114816699))) (node (node (lf 99517413531813) (lf 1117010368419266646) (lf 99517413531813) (lf 99517413531813)) (node (lf 12953575599) (lf 76971183071244) (lf 12953575599) (lf 12953575599)) (node (lf 6913040483) (lf 7305703364793423233038) (lf 6913040483) (lf 6913040483)) (node (lf 141304358969537) (lf 990899676335702084) (lf 141304358969537) (lf 141304358969537))))) (node (node (node (node (lf 548883) (lf 3162383) (lf 8781641079862801956934) (lf 548883)) (node (lf 11745419399) (lf 8264843990133075312664) (lf 11745419399) (lf 11745419399)) (node (lf 96718788228421268288176160) (lf 1112485874513608718) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 128108474179749) (lf 9445615749340171108366) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1319053) (lf 3178833) (lf 1319053) (lf 1319053)) (node (lf 34637904994319) (lf 900818891990007836) (lf 34637904994319) (lf 34637904994319)) (node (lf 647235) (lf 1112519961656279088) (lf 647235) (lf 647235)) (node (lf 8389484645) (lf 1071941381092147226) (lf 8389484645) (lf 8389484645))) (node (node (lf 33537319477275) (lf 963877532842246168) (lf 33537319477275) (lf 33537319477275)) (node (lf 1564857) (lf 900818892795314216) (lf 1564857) (lf 1564857)) (node (lf 122609976631495) (lf 639588118269378572) (lf 122609976631495) (lf 122609976631495)) (node (lf 8121131061) (lf 792723699739787300) (lf 8121131061) (lf 8121131061))) (node (node (lf 53330676293661) (lf 963877534721294388) (lf 53330676293661) (lf 53330676293661)) (node (lf 33538661785629) (lf 963880284305670208) (lf 33538661785629) (lf 33538661785629)) (node (lf 1826911) (lf 8191246158425383026700) (lf 1826911) (lf 1826911)) (node (lf 1153060609606975708) (lf 1153018270220681264) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 4764917767) (lf 3309861) (lf 8781650099156684619868) (lf 4764917767)) (node (lf 15637749927) (lf 9150539907251877609496) (lf 15637749927) (lf 15637749927)) (node (lf 141300197630113) (lf 806241101060374560) (lf 141300197630113) (lf 141300197630113)) (node (lf 128108608413863) (lf 9445777878926756741134) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 14295474323) (lf 3277151) (lf 14295474323) (lf 14295474323)) (node (lf 131403384938639) (lf 954873082634993692) (lf 131403384938639) (lf 131403384938639)) (node (lf 1053962173398220994) (lf 891820486345408580) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 140203773255855) (lf 8781388857392947822624) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 121506572230797) (lf 1135014318951071772) (lf 121506572230797) (lf 121506572230797)) (node (lf 3825639465) (lf 9298194933431208296488) (lf 3825639465) (lf 3825639465)) (node (lf 8120868889) (lf 8781343810401557757964) (lf 8120868889) (lf 8120868889)) (node (lf 16443416757) (lf 8191237164420267802660) (lf 16443416757) (lf 16443416757))) (node (node (lf 15100813465) (lf 954870336271843392) (lf 15100813465) (lf 15100813465)) (node (lf 139100906021021) (lf 1035953272043389028) (lf 139100906021021) (lf 139100906021021)) (node (lf 9371954918371161129118) (lf 8781695091172493295628) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 140204578693311) (lf 8781532987974186729532) (lf 140204578693311) (lf 140204578693311)))) (node (node (node (lf 13490266247) (lf 3473719) (lf 13490266247) (lf 13490266247)) (node (lf 15772115117) (lf 9371657643955939688476) (lf 15772115117) (lf 15772115117)) (node (lf 1459221260487139394) (lf 846775147242684452) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 8121032805) (lf 8191093043734633545754) (lf 8121032805) (lf 8121032805))) (node (node (lf 10671546515) (lf 3391859) (lf 10671546515) (lf 10671546515)) (node (lf 11879702701) (lf 9298167905236374257692) (lf 11879702701) (lf 11879702701)) (node (lf 14966972615) (lf 1112519963132674118) (lf 14966972615) (lf 14966972615)) (node (lf 860241) (lf 8560136014899087638560) (lf 860241) (lf 860241))) (node (node (lf 34636831121423) (lf 878307491728326696) (lf 34636831121423) (lf 34636831121423)) (node (lf 16711622809) (lf 1117002670294368300) (lf 16711622809) (lf 16711622809)) (node (lf 14967070931) (lf 7305649320498383061004) (lf 14967070931) (lf 14967070931)) (node (lf 1153058410315186360) (lf 8560280132286187012132) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 55528894308389) (lf 139651400097918) (lf 55528894308389) (lf 55528894308389)) (node (lf 1564735) (lf 9298276029010826690656) (lf 1564735) (lf 1564735)) (node (lf 70925010313249) (lf 6493992582353198022670) (lf 70925010313249) (lf 70925010313249)) (node (lf 70926889590849) (lf 8560289152679581302844) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 13758734477) (lf 3178821) (lf 13758734477) (lf 13758734477)) (node (lf 4094009381) (lf 8264916049926136627228) (lf 4094009381) (lf 4094009381)) (node (lf 12027736550504384708614) (lf 891809487940640816) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1049465172316979368) (lf 8191201130125690634266) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 50031738740763) (lf 3359103) (lf 50031738740763) (lf 50031738740763)) (node (lf 1482805) (lf 8265006123018195828766) (lf 1482805) (lf 1482805)) (node (lf 5704933445) (lf 135805658841168) (lf 5704933445) (lf 5704933445)) (node (lf 2007219) (lf 990879885126402080) (lf 2007219) (lf 2007219))) (node (node (lf 122606218076311) (lf 1035935128222482476) (lf 122606218076311) (lf 122606218076311)) (node (lf 35738222026805) (lf 8265105211006091182126) (lf 35738222026805) (lf 35738222026805)) (node (lf 12839492372788973043740) (lf 7305757406889440149516) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 8389615709) (lf 882802289357127728) (lf 8389615709) (lf 8389615709))) (node (node (lf 1026915284316102818) (lf 1117015865977405536) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 12819325087) (lf 990890333708189708) (lf 12819325087) (lf 12819325087)) (node (lf 15504007331) (lf 8560081961807954444302) (lf 15504007331) (lf 15504007331)) (node (lf 141304224555201) (lf 1153029265336959044) (lf 141304224555201) (lf 141304224555201))))) (node (node (node (node (lf 1597575) (lf 3326223) (lf 9445777909713082318918) (lf 1597575)) (node (lf 1384489) (lf 900814493674995736) (lf 1384489) (lf 1384489)) (node (lf 106115691421857) (lf 135799216144398) (lf 106115691421857) (lf 106115691421857)) (node (lf 1044961022799544484) (lf 8781541969884674048014) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 96767761825932) (lf 3342673) (lf 96767761825932) (lf 96767761825932)) (node (lf 91277957943850287122137102) (lf 900822190524940316) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 876635) (lf 1153057306105086000) (lf 876635) (lf 876635)) (node (lf 827437) (lf 8560289133987883630618) (lf 827437) (lf 827437))) (node (node (lf 51131384569883) (lf 1116999920173121560) (lf 51131384569883) (lf 51131384569883)) (node (lf 1564851) (lf 8265006128515753967656) (lf 1564851) (lf 1564851)) (node (lf 1108007568553951382) (lf 8781289767206029213708) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 7852564565) (lf 8781442902787499622436) (lf 7852564565) (lf 7852564565))) (node (node (lf 10625756967207516225564) (lf 1116999922052169780) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 95507501207548606221221916) (lf 9150593972437638709312) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 69825364418591) (lf 990868890010124300) (lf 69825364418591) (lf 69825364418591)) (node (lf 1153060609204125884) (lf 9445723854422925869104) (lf 1153060609204125884) (lf 1153060609204125884)))) (node (node (node (lf 1368199) (lf 3457321) (lf 8781695136252470034526) (lf 1368199)) (node (lf 12416524453) (lf 9150593950447406153752) (lf 12416524453) (lf 12416524453)) (node (lf 9445602264933595480224) (lf 1112497970349654048) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 9076870068535266394310) (lf 7231844337501482516506) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 14295670937) (lf 3359079) (lf 14295670937) (lf 14295670937)) (node (lf 26941189365801) (lf 1117002669220626460) (lf 26941189365801) (lf 26941189365801)) (node (lf 120960037978252) (lf 135802840023108) (lf 120960037978252) (lf 120960037978252)) (node (lf 1144045712696787118) (lf 7305703374689027883040) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 14832378013) (lf 878307491057238046) (lf 14832378013) (lf 14832378013)) (node (lf 4362543129) (lf 7084360466799689891884) (lf 4362543129) (lf 4362543129)) (node (lf 1549304248956272664) (lf 6936696424625011425292) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 2040055) (lf 891802891542118436) (lf 2040055) (lf 2040055))) (node (node (lf 1335331) (lf 1035935129564659776) (lf 1335331) (lf 1335331)) (node (lf 106115557073053) (lf 9150548947436481200212) (lf 106115557073053) (lf 106115557073053)) (node (lf 6510338141) (lf 6051225688587089690638) (lf 6510338141) (lf 6510338141)) (node (lf 9445881518900173848766) (lf 8191246184813662093372) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 13490266265) (lf 3440955) (lf 13490266265) (lf 13490266265)) (node (lf 128654538801314) (lf 7822176177757792567324) (lf 128654538801314) (lf 128654538801314)) (node (lf 117111747322053) (lf 90165322604580) (lf 117111747322053) (lf 117111747322053)) (node (lf 136904835916005) (lf 6936768489915630878746) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 14429642887) (lf 3252619) (lf 14429642887) (lf 14429642887)) (node (lf 106114751766697) (lf 9371972895929856196636) (lf 106114751766697) (lf 106114751766697)) (node (lf 14966972559) (lf 120958292295760) (lf 14966972559) (lf 14966972559)) (node (lf 663601) (lf 882793493264105504) (lf 663601) (lf 663601))) (node (node (lf 52228882882575) (lf 1008913530189774888) (lf 52228882882575) (lf 52228882882575)) (node (lf 11585104751533025091634) (lf 8486457131592242069548) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 16846119067) (lf 8560027917512914272268) (lf 16846119067) (lf 16846119067)) (node (lf 8523833435) (lf 8781695104366632828964) (lf 8523833435) (lf 8523833435))) (node (node (lf 88255274378863047984037892) (lf 1035944475614822484) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8523358271) (lf 9372081032898448162936) (lf 8523358271) (lf 8523358271)) (node (lf 141302345490653) (lf 738668409583337486) (lf 141302345490653) (lf 141302345490653)) (node (lf 8658034785) (lf 9445777904215524180028) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 9961593097067773902854) (lf 3293509) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 12685025453) (lf 9297933718055750565916) (lf 12685025453) (lf 12685025453)) (node (lf 127007083520135) (lf 96762392371248) (lf 127007083520135) (lf 127007083520135)) (node (lf 1925227) (lf 882790194729222170) (lf 1925227) (lf 1925227))) (node (node (lf 85232590957988797898440714) (lf 3473791) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 11363716797751741530148) (lf 9298113863140357341214) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 121510330785989) (lf 1071977664975962163) (lf 121510330785989) (lf 121510330785989)) (node (lf 2023603) (lf 1153009474127659040) (lf 2023603) (lf 2023603))) (node (node (lf 122606218043535) (lf 878300895061114926) (lf 122606218043535) (lf 122606218043535)) (node (lf 33539064504365) (lf 9297996781644673400884) (lf 33539064504365) (lf 33539064504365)) (node (lf 139103322218709) (lf 8560136003903971360780) (lf 139103322218709) (lf 139103322218709)) (node (lf 70926889361469) (lf 8781532981377116962864) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 1368103) (lf 1117018065000661092) (lf 1368103) (lf 1368103)) (node (lf 17114325151) (lf 999876091076919308) (lf 17114325151) (lf 17114325151)) (node (lf 6778806309) (lf 7305757407988951777294) (lf 6778806309) (lf 6778806309)) (node (lf 1157564759124213952) (lf 9445723865418042146884) (lf 1157564759124213952) (lf 1157564759124213952)))))) (node (node (node (node (node (lf 155653) (lf 3383707) (lf 990900775847329862) (lf 155653)) (node (lf 6912532487) (lf 1144040762276560998) (lf 6912532487) (lf 6912532487)) (node (lf 35738221944865) (lf 1071955127001006092) (lf 35738221944865) (lf 35738221944865)) (node (lf 7852564517) (lf 9445579720543152078862) (lf 7852564517) (lf 7852564517))) (node (node (lf 13892837519) (lf 3260743) (lf 13892837519) (lf 13892837519)) (node (lf 103915728511141) (lf 8412499009715336232988) (lf 103915728511141) (lf 103915728511141)) (node (lf 8486466154191170060422) (lf 1112510066051481648) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16846282987) (lf 891797393983979546) (lf 16846282987) (lf 16846282987))) (node (node (lf 837756402579759250) (lf 878296495538143256) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 16443220149) (lf 9298194927933650157598) (lf 16443220149) (lf 16443220149)) (node (lf 16443482325) (lf 5682236762817187397644) (lf 16443482325) (lf 16443482325)) (node (lf 1859763) (lf 8781650066171335786528) (lf 1859763) (lf 1859763))) (node (node (lf 8191210140627843104910) (lf 1035935128356700206) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 68723570860061) (lf 8265006138411358617658) (lf 68723570860061) (lf 68723570860061)) (node (lf 139103053652125) (lf 8117450174931155845132) (lf 139103053652125) (lf 139103053652125)) (node (lf 141304224768221) (lf 8560181059691454447664) (lf 141304224768221) (lf 141304224768221)))) (node (node (node (lf 2483134469) (lf 3326235) (lf 1044957166320730192) (lf 2483134469)) (node (lf 10920940896786378440740) (lf 8264979098121896673304) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 106115557171377) (lf 1112485875318915098) (lf 106115557171377) (lf 106115557171377)) (node (lf 61029942616135) (lf 1071934784022380558) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 10403111059) (lf 3244381) (lf 10403111059) (lf 10403111059)) (node (lf 131404458762415) (lf 9297996768450533867548) (lf 131404458762415) (lf 131404458762415)) (node (lf 1925325) (lf 135802303152188) (lf 1925325) (lf 1925325)) (node (lf 7449927727) (lf 6936714450018637217824) (lf 7449927727) (lf 7449927727))) (node (node (lf 10805813403) (lf 878307490923020316) (lf 10805813403) (lf 10805813403)) (node (lf 2023615) (lf 8265096200508301541416) (lf 2023615) (lf 2023615)) (node (lf 8120885333) (lf 6936669403027247153164) (lf 8120885333) (lf 8120885333)) (node (lf 16712114389) (lf 8117414159328276348964) (lf 16712114389) (lf 16712114389))) (node (node (lf 123705863954585) (lf 1008913531397734458) (lf 123705863954585) (lf 123705863954585)) (node (lf 106115557187757) (lf 9372081002112122585152) (lf 106115557187757) (lf 106115557187757)) (node (lf 140202833862871) (lf 8191345237617185357836) (lf 140202833862871) (lf 140202833862871)) (node (lf 141304358985967) (lf 9445777897618454413360) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 13355901063) (lf 3375413) (lf 13355901063) (lf 13355901063)) (node (lf 15637815465) (lf 7084261378811794538524) (lf 15637815465) (lf 15637815465)) (node (lf 680003) (lf 999897534305124384) (lf 680003) (lf 680003)) (node (lf 1908841) (lf 8781370839695903424538) (lf 1908841) (lf 1908841))) (node (node (lf 116560313417874) (lf 3244397) (lf 116560313417874) (lf 116560313417874)) (node (lf 4362477615) (lf 9150539909450900865052) (lf 4362477615) (lf 4362477615)) (node (lf 5436465167) (lf 1071964470836232243) (lf 5436465167) (lf 5436465167)) (node (lf 909393) (lf 8781442900588476366880) (lf 909393) (lf 909393))) (node (node (lf 121508719730829) (lf 1116999920575774750) (lf 121508719730829) (lf 121508719730829)) (node (lf 12416622761) (lf 8264979109117012951084) (lf 12416622761) (lf 12416622761)) (node (lf 6376087579) (lf 8191075021639542636556) (lf 6376087579) (lf 6376087579)) (node (lf 113643749955258445950943288) (lf 9445624768634053771300) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 15235063971) (lf 117661167542358) (lf 15235063971) (lf 15235063971)) (node (lf 139100905971869) (lf 9298276022413756923988) (lf 139100905971869) (lf 139100905971869)) (node (lf 6510338081) (lf 6051252710184853962766) (lf 6510338081) (lf 6510338081)) (node (lf 8658083961) (lf 1044938474622943292) (lf 8658083961) (lf 8658083961)))) (node (node (node (lf 1155085) (lf 3326269) (lf 1155085) (lf 1155085)) (node (lf 33538393350181) (lf 9297915703657241051164) (lf 33538393350181) (lf 33538393350181)) (node (lf 1026932878649893058) (lf 1044933530847346724) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 128108608430249) (lf 8191147086930162090010) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 10805780631) (lf 3473785) (lf 10805780631) (lf 10805780631)) (node (lf 434227) (lf 9372080982320913285148) (lf 434227) (lf 434227)) (node (lf 14295916691) (lf 127550328799283) (lf 14295916691) (lf 14295916691)) (node (lf 958563) (lf 9445615759235775758368) (lf 958563) (lf 958563))) (node (node (lf 122606352326811) (lf 1144021519011135528) (lf 122606352326811) (lf 122606352326811)) (node (lf 12685107355) (lf 9298167914032467279916) (lf 12685107355) (lf 12685107355)) (node (lf 68725987057749) (lf 792710505600253964) (lf 68725987057749) (lf 68725987057749)) (node (lf 16980598971) (lf 846773492338098224) (lf 16980598971) (lf 16980598971))) (node (node (lf 99517413499043) (lf 1008923977362178134) (lf 99517413499043) (lf 99517413499043)) (node (lf 8523341871) (lf 882803942651101196) (lf 8523341871) (lf 8523341871)) (node (lf 123709958095008) (lf 9445471634152094990350) (lf 123709958095008) (lf 123709958095008)) (node (lf 141304359002337) (lf 8560181070686570725444) (lf 141304359002337) (lf 141304359002337))))) (node (node (node (node (lf 286727) (lf 3260685) (lf 1153030364848586822) (lf 286727)) (node (lf 15503532199) (lf 5829873772398985314328) (lf 15503532199) (lf 15503532199)) (node (lf 70922862469153) (lf 806232303759261710) (lf 70922862469153) (lf 70922862469153)) (node (lf 125909316706469) (lf 8191237152325639897102) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1319055) (lf 3244363) (lf 1319055) (lf 1319055)) (node (lf 846773498580074636) (lf 9371729701549977747484) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 15638012103) (lf 1071953475719815216) (lf 15638012103) (lf 15638012103)) (node (lf 876645) (lf 990876586591518746) (lf 876645) (lf 876645))) (node (node (lf 981886983952621714) (lf 878307490654584856) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 516135) (lf 9297933724652820332584) (lf 516135) (lf 516135)) (node (lf 5839151175) (lf 6936615359831718608908) (lf 5839151175) (lf 5839151175)) (node (lf 8389599349) (lf 6936768495413189017636) (lf 8389599349) (lf 8389599349))) (node (node (lf 35736342749209) (lf 878307492533633076) (lf 35736342749209) (lf 35736342749209)) (node (lf 35738221912093) (lf 9298194943326812946490) (lf 35738221912093) (lf 35738221912093)) (node (lf 9298167940976811278492) (lf 9445615748240659480588) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 141304224719037) (lf 999895880608383024) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 1543626759) (lf 3277089) (lf 1153049056546455632) (lf 1543626759)) (node (lf 128104447402149) (lf 1117002668952191000) (lf 128104447402149) (lf 128104447402149)) (node (lf 141300197728417) (lf 135800021450778) (lf 141300197728417) (lf 141300197728417)) (node (lf 128108608643271) (lf 8560289127390813863950) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 12147957907) (lf 3162463) (lf 12147957907) (lf 12147957907)) (node (lf 12819226767) (lf 8412580074508629049372) (lf 12819226767) (lf 12819226767)) (node (lf 1794243) (lf 1071960072789655603) (lf 1794243) (lf 1794243)) (node (lf 69826438291503) (lf 8117306070738196004896) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 12684861595) (lf 1008892084880957468) (lf 12684861595) (lf 12684861595)) (node (lf 9076653869361316282518) (lf 8486529186987256873000) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 8120885273) (lf 8117261023746805940236) (lf 8120885273) (lf 8120885273)) (node (lf 16980549813) (lf 7305793448880598712356) (lf 16980549813) (lf 16980549813))) (node (node (lf 15100813469) (lf 1135014320964337722) (lf 15100813469) (lf 15100813469)) (node (lf 139100906021045) (lf 1117010368754810966) (lf 139100906021045) (lf 139100906021045)) (node (lf 9371954918371161194702) (lf 8560289126291302236172) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 141304358887615) (lf 8117450201319434911804) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1646727) (lf 3359031) (lf 1646727) (lf 1646727)) (node (lf 12550791341) (lf 8264852999531353325596) (lf 12550791341) (lf 12550791341)) (node (lf 1728707) (lf 1153019921635999776) (lf 1728707) (lf 1728707)) (node (lf 8121032807) (lf 7231862351899992031258) (lf 8121032807) (lf 8121032807))) (node (node (lf 10671562903) (lf 3457393) (lf 10671562903) (lf 10671562903)) (node (lf 4362477609) (lf 9371909845535072895004) (lf 4362477609) (lf 4362477609)) (node (lf 7449862223) (lf 1153057307447263300) (lf 7449862223) (lf 7449862223)) (node (lf 8657952849) (lf 846764696245076000) (lf 8657952849) (lf 8657952849))) (node (node (lf 34636831121435) (lf 878297596123529256) (lf 34636831121435) (lf 34636831121435)) (node (lf 12953526425) (lf 9298023798844391161900) (lf 12953526425) (lf 12953526425)) (node (lf 14832853203) (lf 6493992581253686394892) (lf 14832853203) (lf 14832853203)) (node (lf 9445854497302812360888) (lf 1071946878650286116) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1351717) (lf 126457260564582) (lf 1351717) (lf 1351717)) (node (lf 9298023808194401697948) (lf 9298167937122211463254) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 6510321697) (lf 8117288046444081840142) (lf 6510321697) (lf 6510321697)) (node (lf 8658083905) (lf 8560280145480326545468) (lf 8658083905) (lf 8658083905)))) (node (node (node (lf 9887652997285959254020) (lf 3440961) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 4094042157) (lf 7084324429206577840156) (lf 4094042157) (lf 4094042157)) (node (lf 12027736550504854511682) (lf 1112492473865175088) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 136904835670185) (lf 7231970438291049119770) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 1515673) (lf 3391869) (lf 1515673) (lf 1515673)) (node (lf 1532083) (lf 9297942726354516951070) (lf 1532083) (lf 1532083)) (node (lf 8043744303020015894674) (lf 130849266335795) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2056437) (lf 8560181050895361425440) (lf 2056437) (lf 2056437))) (node (node (lf 122606352326799) (lf 109964250415148) (lf 122606352326799) (lf 122606352326799)) (node (lf 16845856923) (lf 8265006131814288850990) (lf 16845856923) (lf 16845856923)) (node (lf 12839492374438441861204) (lf 8781442889593360089100) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 16846119099) (lf 8781496952580097933360) (lf 16846119099) (lf 16846119099))) (node (node (lf 125906229469349) (lf 1135024766928781398) (lf 125906229469349) (lf 125906229469349)) (node (lf 12953575583) (lf 98415686582284) (lf 12953575583) (lf 12953575583)) (node (lf 15504023779) (lf 792711605111881742) (lf 15504023779) (lf 15504023779)) (node (lf 141304358772929) (lf 999906875724660804) (lf 141304358772929) (lf 141304358772929))))) (node (node (node (node (lf 548899) (lf 3211535) (lf 9445723866517553774662) (lf 548899)) (node (lf 15503581351) (lf 8412417942723020161048) (lf 15503581351) (lf 15503581351)) (node (lf 96718788228421268019740704) (lf 78070694699022) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 134705543946405) (lf 891790796914212878) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 1450125) (lf 3211601) (lf 1450125) (lf 1450125)) (node (lf 61026184060943) (lf 8264952078723155656732) (lf 61026184060943) (lf 61026184060943)) (node (lf 745551) (lf 1153018270220443696) (lf 745551) (lf 745551)) (node (lf 7181475885) (lf 1153006175592775706) (lf 7181475885) (lf 7181475885))) (node (node (lf 51129505521691) (lf 1008913529116033048) (lf 51129505521691) (lf 51129505521691)) (node (lf 1515687) (lf 9297969753449839362088) (lf 1515687) (lf 1515687)) (node (lf 122609976631447) (lf 8117206980551277395980) (lf 122609976631447) (lf 122609976631447)) (node (lf 8389566565) (lf 8117360116132747804708) (lf 8389566565) (lf 8389566565))) (node (node (lf 53330676293657) (lf 1008913530995081268) (lf 53330676293657) (lf 53330676293657)) (node (lf 68723570810925) (lf 1008916280579457088) (lf 68723570810925) (lf 68723570810925)) (node (lf 69825498701911) (lf 8560181039900245147660) (lf 69825498701911) (lf 69825498701911)) (node (lf 1153060609606975676) (lf 8191345257408394657840) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 4765048839) (lf 3375401) (lf 8781695135152958406748) (lf 4765048839)) (node (lf 101716705222821) (lf 8265105198911463276568) (lf 101716705222821) (lf 101716705222821)) (node (lf 7121298999747529801888) (lf 1112485875721568288) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 131407143526599) (lf 6051252716781923729434) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 14295670931) (lf 3318163) (lf 14295670931) (lf 14295670931)) (node (lf 131404458745999) (lf 963880281889751068) (lf 131404458745999) (lf 131404458745999)) (node (lf 14832738501) (lf 107757508788275) (lf 14832738501) (lf 14832738501)) (node (lf 1144045712696983758) (lf 9445471644047699640352) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 121508719730843) (lf 1144021518205829148) (lf 121508719730843) (lf 121508719730843)) (node (lf 3825639449) (lf 8264925065921484406828) (lf 3825639449) (lf 3825639449)) (node (lf 8120967193) (lf 9445426597056309575692) (lf 8120967193) (lf 8120967193)) (node (lf 991351) (lf 8560172045895129923620) (lf 991351) (lf 991351))) (node (node (lf 123708011454617) (lf 963877535526600768) (lf 123708011454617) (lf 123708011454617)) (node (lf 106115557138605) (lf 1117018065336205412) (lf 106115557138605) (lf 106115557138605)) (node (lf 9371954918370892693662) (lf 9445777877827245113356) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 140203773386943) (lf 9445615774628938547260) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1384601) (lf 3522871) (lf 1384601) (lf 1384601)) (node (lf 12550791331) (lf 6346436651858344083484) (lf 12550791331) (lf 12550791331)) (node (lf 1459212463387459588) (lf 1112492473059868708) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 7047258153) (lf 8560027925209495666714) (lf 7047258153) (lf 7047258153))) (node (node (lf 14429642899) (lf 3424627) (lf 14429642899) (lf 14429642899)) (node (lf 106114751783081) (lf 9371954881531346681884) (lf 106114751783081) (lf 106114751783081)) (node (lf 16040714439) (lf 1153030368271532102) (lf 16040714439) (lf 16040714439)) (node (lf 860209) (lf 8781496943784004911136) (lf 860209) (lf 860209))) (node (node (lf 52229017165839) (lf 109964250382376) (lf 52229017165839) (lf 52229017165839)) (node (lf 9150449853405299277976) (lf 1135017068803883052) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 16846151899) (lf 738667310071709708) (lf 16846151899) (lf 16846151899)) (node (lf 2056315) (lf 8781641061171104284708) (lf 2056315) (lf 2056315))) (node (node (lf 55528894341157) (lf 963886881576763476) (lf 55528894341157) (lf 55528894341157)) (node (lf 4362592315) (lf 9372063005305799114848) (lf 4362592315) (lf 4362592315)) (node (lf 8657838161) (lf 6936714440123032567822) (lf 8657838161) (lf 8657838161)) (node (lf 8658067553) (lf 8781650081564498575420) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 112161730035853) (lf 3195205) (lf 112161730035853) (lf 112161730035853)) (node (lf 3020201997) (lf 8412490002516081475612) (lf 3020201997) (lf 3020201997)) (node (lf 98531217821735768159698950) (lf 891811144321777712) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9150634525732254580904) (lf 8560136011600552755226) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 85231410240267290920763402) (lf 3383707) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 33538930286629) (lf 963880282023968798) (lf 33538930286629) (lf 33538930286629)) (node (lf 6241820741) (lf 140749501890640) (lf 6241820741) (lf 6241820741)) (node (lf 2056439) (lf 999887084515360800) (lf 2056439) (lf 2056439))) (node (node (lf 105014032031887) (lf 1116987273641484332) (lf 105014032031887) (lf 105014032031887)) (node (lf 35738222026797) (lf 9298276001523035996206) (lf 35738222026797) (lf 35738222026797)) (node (lf 12839492374438441811996) (lf 846753701128798220) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 8389615677) (lf 8117450194722365145136) (lf 8389615677) (lf 8389615677))) (node (node (lf 1026919682362613922) (lf 1135030264486920288) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 17114325179) (lf 1112510063635562508) (lf 17114325179) (lf 17114325179)) (node (lf 8634112179769926238370) (lf 8781442890692871716878) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 141303956119745) (lf 8191345268403510935620) (lf 141303956119745) (lf 141303956119745))))) (node (node (node (node (lf 1335443) (lf 3162395) (lf 999920069864292432) (lf 1335443)) (node (lf 26940786663461) (lf 8264916047727113371672) (lf 26940786663461) (lf 26940786663461)) (node (lf 141300197744829) (lf 1071934784022142990) (lf 141300197744829) (lf 141300197744829)) (node (lf 9003056068993060733092) (lf 9445624756539425865742) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 1204243) (lf 3227993) (lf 1204243) (lf 1204243)) (node (lf 11879702695) (lf 7822257242551085383708) (lf 11879702695) (lf 11879702695)) (node (lf 12175328519692063621130) (lf 1112496872717058108) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 1024045) (lf 8781650062872800903194) (lf 1024045) (lf 1024045))) (node (node (lf 33537319477261) (lf 1135014318682636312) (lf 33537319477261) (lf 33537319477261)) (node (lf 1466535) (lf 1008916278968844328) (lf 1466535) (lf 1466535)) (node (lf 1108003719927611542) (lf 9445372553860781031436) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 7852564533) (lf 9445525689442251440164) (lf 7852564533) (lf 7852564533))) (node (node (lf 10625756967207516225560) (lf 1135014320561684532) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 95509714830349899919622172) (lf 9298167925027583557696) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 105785658228184424664186958) (lf 999876089399083020) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 2089087) (lf 8560289146082511536176) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1630343) (lf 3522857) (lf 1630343) (lf 1630343)) (node (lf 128105521160357) (lf 9298167903037351002136) (lf 128105521160357) (lf 128105521160357)) (node (lf 9445602264933327044768) (lf 87966299349024) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 9076870068535266394278) (lf 720660608143589402) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 14295670941) (lf 3408231) (lf 14295670941) (lf 14295670941)) (node (lf 35737416622125) (lf 1135017067730141212) (lf 35737416622125) (lf 35737416622125)) (node (lf 1695823) (lf 1112510067393658948) (lf 1695823) (lf 1695823)) (node (lf 1144045712428351662) (lf 792721500716531744) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 121508719763613) (lf 109964250300446) (lf 121508719763613) (lf 121508719763613)) (node (lf 8120705081) (lf 8264952087519248678956) (lf 8120705081) (lf 8120705081)) (node (lf 1794139) (lf 7231844329804901122060) (lf 1794139) (lf 1794139)) (node (lf 2089207) (lf 8117459195324550135844) (lf 2089207) (lf 2089207))) (node (node (lf 2617548835) (lf 1116999922857476160) (lf 2617548835) (lf 2617548835)) (node (lf 139101174472877) (lf 8412724220483030745172) (lf 139101174472877) (lf 139101174472877)) (node (lf 53332690051153) (lf 6493947546356924235790) (lf 53332690051153) (lf 53332690051153)) (node (lf 9408965512754617893054) (lf 8781541995173441486908) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 109962438312070) (lf 3522875) (lf 109962438312070) (lf 109962438312070)) (node (lf 128655344124076) (lf 8264898035527627112476) (lf 128655344124076) (lf 128655344124076)) (node (lf 125907840344261) (lf 98417297195044) (lf 125907840344261) (lf 125907840344261)) (node (lf 128108608659657) (lf 7231916395095520575514) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 7895918115861830975622) (lf 3375481) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11879686313) (lf 9150620974244193681436) (lf 11879686313) (lf 11879686313)) (node (lf 16040714383) (lf 120954265763920) (lf 16040714383) (lf 16040714383)) (node (lf 8657903697) (lf 8117450185926272122912) (lf 8657903697) (lf 8657903697))) (node (node (lf 86441664369572614550798358) (lf 1026927928699289640) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 94905178124558541550665754) (lf 9150539918246993887276) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9224371956933029675162) (lf 8781388846397831544844) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8523833403) (lf 9445777891021384646692) (lf 8523833403) (lf 8523833403))) (node (node (lf 88255274414894044026257412) (lf 1117009268907638868) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4228341807) (lf 806222408020246540) (lf 4228341807) (lf 4228341807)) (node (lf 123710025212065) (lf 8117306060842591354894) (lf 123710025212065) (lf 123710025212065)) (node (lf 8658034753) (lf 9445804925813288452156) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 9961593105863866925062) (lf 3342661) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 11879686285) (lf 9371720694350722990108) (lf 11879686285) (lf 11879686285)) (node (lf 127008023044231) (lf 98418102501424) (lf 127008023044231) (lf 127008023044231)) (node (lf 909419) (lf 8117450182627737239578) (lf 909419) (lf 909419))) (node (node (lf 85232590957989897410068490) (lf 3539327) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 103916265447589) (lf 8265105202209998159902) (lf 103916265447589) (lf 103916265447589)) (node (lf 14832804051) (lf 1071977665580089436) (lf 14832804051) (lf 14832804051)) (node (lf 2056419) (lf 8191345248612301635616) (lf 2056419) (lf 2056419))) (node (node (lf 122608365592719) (lf 109964250431534) (lf 122608365592719) (lf 122608365592719)) (node (lf 33539064504349) (lf 900825490670485556) (lf 33539064504349) (lf 33539064504349)) (node (lf 123709890928797) (lf 8781496932788888633356) (lf 123709890928797) (lf 123709890928797)) (node (lf 8389566557) (lf 9445615768031868780592) (lf 8389566557) (lf 8389566557))) (node (node (lf 3154452519) (lf 1135032463510175844) (lf 3154452519) (lf 3154452519)) (node (lf 9371810785588751483038) (lf 1044912086343639052) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 7047258181) (lf 846754800640425998) (lf 7047258181) (lf 7047258181)) (node (lf 1157564758855778496) (lf 8781650085962545086532) (lf 1157564758855778496) (lf 1157564758855778496)))))) (node (node (node (node (node (lf 286725) (lf 3178765) (lf 999907975236288582) (lf 286725)) (node (lf 11342766243) (lf 1135043458626453624) (lf 11342766243) (lf 11342766243)) (node (lf 70922862567473) (lf 1071933685114978316) (lf 70922862567473) (lf 70922862567473)) (node (lf 6778560549) (lf 7305793436785970806798) (lf 6778560549) (lf 6778560549))) (node (node (lf 927837191354310790) (lf 3342663) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 97318390243469) (lf 8486285986010308657180) (lf 97318390243469) (lf 97318390243469)) (node (lf 8486466157489704943750) (lf 999897535378866224) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1958123) (lf 8191246166121964421146) (lf 1958123) (lf 1958123))) (node (node (lf 981871590655615122) (lf 878297595049787416) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 16443154597) (lf 9372080983420424912926) (lf 16443154597) (lf 16443154597)) (node (lf 16443416773) (lf 5903597691702104670220) (lf 16443416773) (lf 16443416773)) (node (lf 1728691) (lf 8781695102167609573408) (lf 1728691) (lf 1728691))) (node (node (lf 8191210140627843072142) (lf 1116999921649516590) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 35738221977645) (lf 1008916280176803898) (lf 35738221977645) (lf 35738221977645)) (node (lf 9298167940976811344076) (lf 8191237151226128269324) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 141304224768189) (lf 8781541988576371720240) (lf 141304224768189) (lf 141304224768189)))) (node (node (node (lf 4630618117) (lf 3440927) (lf 1071978764487606352) (lf 4630618117)) (node (lf 10920940896786848227366) (lf 8265006119719660945432) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 141300197728441) (lf 846775146571595802) (lf 141300197728441) (lf 141300197728441)) (node (lf 61029808365639) (lf 1152999578523009038) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 14161207443) (lf 3277149) (lf 14161207443) (lf 14161207443)) (node (lf 131403519221903) (lf 900825489059872796) (lf 131403519221903) (lf 131403519221903)) (node (lf 1695939) (lf 999902483382517820) (lf 1695939) (lf 1695939)) (node (lf 8523735087) (lf 7231862355198526914592) (lf 8523735087) (lf 8523735087))) (node (node (lf 103914654638235) (lf 109964250284060) (lf 103914654638235) (lf 103914654638235)) (node (lf 1368215) (lf 9298113868637915480104) (lf 1368215) (lf 1368215)) (node (lf 5839167513) (lf 7231817308207136849932) (lf 5839167513) (lf 5839167513)) (node (lf 16712114357) (lf 8191201135623248773156) (lf 16712114357) (lf 16712114357))) (node (node (lf 12953329823) (lf 1026927929907249210) (lf 12953329823) (lf 12953329823)) (node (lf 106115557187741) (lf 1008922878186094676) (lf 106115557187741) (lf 106115557187741)) (node (lf 123710025162911) (lf 8560280119092047478796) (lf 123710025162911) (lf 123710025162911)) (node (lf 141304358985951) (lf 9445804919216218685488) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 13356032135) (lf 3391797) (lf 13356032135) (lf 13356032135)) (node (lf 15637881001) (lf 900806797361922076) (lf 15637881001) (lf 15637881001)) (node (lf 811075) (lf 1044933530578911264) (lf 811075) (lf 811075)) (node (lf 7047274597) (lf 9445453626350655242266) (lf 7047274597) (lf 7047274597))) (node (node (lf 116560313417880) (lf 3309933) (lf 116560313417880) (lf 116560313417880)) (node (lf 35737416605737) (lf 9298113862040845713436) (lf 35737416605737) (lf 35737416605737)) (node (lf 6375989319) (lf 1071964475467087940) (lf 6375989319) (lf 6375989319)) (node (lf 909361) (lf 9445525687243228184608) (lf 909361) (lf 909361))) (node (node (lf 8117414157133615939724) (lf 1135014319085289502) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12416622745) (lf 9297996777246626889772) (lf 12416622745) (lf 12416622745)) (node (lf 8255135771) (lf 8560009903114404757516) (lf 8255135771) (lf 8255135771)) (node (lf 141303956283625) (lf 990882084149657636) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1368227) (lf 123158724870211) (lf 1368227) (lf 1368227)) (node (lf 139100905906333) (lf 9372081013107238862932) (lf 139100905906333) (lf 139100905906333)) (node (lf 53332689952801) (lf 6493974567954688507918) (lf 53332689952801) (lf 53332689952801)) (node (lf 70927023808609) (lf 1071960072789819452) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 1206980094170578948) (lf 3350935) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 26941055082509) (lf 6420241642551826022428) (lf 26941055082509) (lf 26941055082509)) (node (lf 1026937276696404162) (lf 1112516662316040228) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 136904835899593) (lf 8560081968405024210970) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1253527) (lf 3539321) (lf 1253527) (lf 1253527)) (node (lf 483379) (lf 8412471989217083588638) (lf 483379) (lf 483379)) (node (lf 14698602707) (lf 127555362160720) (lf 14698602707) (lf 14698602707)) (node (lf 1007715) (lf 891800692518862880) (lf 1007715) (lf 1007715))) (node (node (lf 88521357582479) (lf 878297596391964716) (lf 88521357582479) (lf 88521357582479)) (node (lf 16845873339) (lf 8486529189186280128556) (lf 16845873339) (lf 16845873339)) (node (lf 53332555767837) (lf 8117360102938608271372) (lf 53332555767837) (lf 53332555767837)) (node (lf 17114816747) (lf 8117414165925346115632) (lf 17114816747) (lf 17114816747))) (node (node (lf 125905692565667) (lf 1026938375871692886) (lf 125905692565667) (lf 125905692565667)) (node (lf 8523341855) (lf 891789696731340812) (lf 8523341855) (lf 8523341855)) (node (lf 140752589668512) (lf 6936768483318561112078) (lf 140752589668512) (lf 140752589668512)) (node (lf 141304359002305) (lf 8781541999571487998020) (lf 141304359002305) (lf 141304359002305))))) (node (node (node (node (lf 548871) (lf 3293453) (lf 8191345269503022563398) (lf 548871)) (node (lf 11745419427) (lf 6346382606463792283672) (lf 11745419427) (lf 11745419427)) (node (lf 96718788228421268288241712) (lf 1112479277443743758) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 134705812644037) (lf 8560172033800502018062) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 1450127) (lf 3260747) (lf 1450127) (lf 1450127)) (node (lf 1433647) (lf 6862999529118679597084) (lf 1433647) (lf 1433647)) (node (lf 15638012101) (lf 1071955129416925232) (lf 15638012101) (lf 15638012101)) (node (lf 1024107) (lf 999883785980477466) (lf 1024107) (lf 1024107))) (node (node (lf 1286173) (lf 109964250251288) (lf 1286173) (lf 1286173)) (node (lf 93696104730989123072213014) (lf 8264925063722461151272) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 6376054855) (lf 7231763265011608305676) (lf 6376054855) (lf 6376054855)) (node (lf 8121131109) (lf 7231916400593078714404) (lf 8121131109) (lf 8121131109))) (node (node (lf 53330676293663) (lf 109964250480692) (lf 53330676293663) (lf 53330676293663)) (node (lf 68723839311917) (lf 9298276008120105762874) (lf 68723839311917) (lf 68723839311917)) (node (lf 9298154428528259072156) (lf 891789697402585100) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 141304224522429) (lf 1044931877553176624) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 2617368583) (lf 3326241) (lf 1153052355081388112) (lf 2617368583)) (node (lf 11879653543) (lf 7896161310237346398232) (lf 11879653543) (lf 11879653543)) (node (lf 141300197695665) (lf 999897533902471194) (lf 141300197695665) (lf 141300197695665)) (node (lf 131407277777095) (lf 8781650056275731136526) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 14295441555) (lf 3211615) (lf 14295441555) (lf 14295441555)) (node (lf 16040583343) (lf 9150449837458353291292) (lf 16040583343) (lf 16040583343)) (node (lf 1925315) (lf 891820483057057843) (lf 1925315) (lf 1925315)) (node (lf 140203773485231) (lf 8191093047033168429088) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 14832345243) (lf 1008913529384468508) (lf 14832345243) (lf 14832345243)) (node (lf 1515577) (lf 9150611973642008690728) (lf 1515577) (lf 1515577)) (node (lf 8120967253) (lf 8191048000041778364428) (lf 8120967253) (lf 8120967253)) (node (lf 16443547861) (lf 882795692287361060) (lf 16443547861) (lf 16443547861))) (node (node (lf 123708011454621) (lf 1144021520219095098) (lf 123708011454621) (lf 123708011454621)) (node (lf 103916399599773) (lf 1117015866312949856) (lf 103916399599773) (lf 103916399599773)) (node (lf 8265145767599913156766) (lf 8781650055176219508748) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 141304358756543) (lf 8191237177614407335996) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 11342651527) (lf 3408183) (lf 11342651527) (lf 11342651527)) (node (lf 12550774947) (lf 8412426952121298173980) (lf 12550774947) (lf 12550774947)) (node (lf 1859779) (lf 806241101328810020) (lf 1859779) (lf 1859779)) (node (lf 7047274537) (lf 738675006653104154) (lf 7047274537) (lf 7047274537))) (node (node (lf 10268893319) (lf 3482023) (lf 10268893319) (lf 10268893319)) (node (lf 11215908654132681343016) (lf 8412724189696705167388) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 6375989263) (lf 108863664291910) (lf 6375989263) (lf 6375989263)) (node (lf 7449747505) (lf 8117414157129253093408) (lf 7449747505) (lf 7449747505))) (node (node (lf 52229017165851) (lf 878300894658461736) (lf 52229017165851) (lf 52229017165851)) (node (lf 16711688377) (lf 1008916279237279788) (lf 16711688377) (lf 16711688377)) (node (lf 16846135515) (lf 6936714439023520940044) (lf 16846135515) (lf 16846135515)) (node (lf 1153058410315284664) (lf 1153011673150914596) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 29140078370853) (lf 136352865214584) (lf 29140078370853) (lf 29140078370853)) (node (lf 9298023808194401632412) (lf 9372081014206750490710) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 70925010313297) (lf 8560009904213916385294) (lf 70925010313297) (lf 70925010313297)) (node (lf 70927023611969) (lf 8781641074365243818044) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 11611119757) (lf 3522881) (lf 11611119757) (lf 11611119757)) (node (lf 3288702989) (lf 900814493943431196) (lf 3288702989) (lf 3288702989)) (node (lf 12027664488512300269574) (lf 882803945067020336) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1117020816129425608) (lf 846761397710192666) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1269787) (lf 3416479) (lf 1269787) (lf 1269787)) (node (lf 1466531) (lf 900818892124225566) (lf 1466531) (lf 1466531)) (node (lf 1744981) (lf 130853897093200) (lf 1744981) (lf 1744981)) (node (lf 2007267) (lf 8781541979780278698016) (lf 2007267) (lf 2007267))) (node (node (lf 122608365609119) (lf 954870334929666092) (lf 122608365609119) (lf 122608365609119)) (node (lf 9224227824150620029082) (lf 1008916279371497518) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12839366271999406669852) (lf 9445525676248111906828) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 9372081034554964132026) (lf 9445579739234849751088) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 125906229502117) (lf 1144031966183538774) (lf 125906229502117) (lf 125906229502117)) (node (lf 17114341567) (lf 76973800554508) (lf 17114341567) (lf 17114341567)) (node (lf 15772459235) (lf 8117360104038119899150) (lf 15772459235) (lf 15772459235)) (node (lf 141304224751841) (lf 1044942872669454404) (lf 141304224751841) (lf 141304224751841))))) (node (node (node (node (lf 1204359) (lf 3244303) (lf 8781650087062056714310) (lf 1204359)) (node (lf 15503515783) (lf 8264852997332330070040) (lf 15503515783) (lf 15503515783)) (node (lf 96718788228420168508112928) (lf 98415820800014) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 1099005867797004484) (lf 8117459183229922230286) (lf 1099005867797004484) (lf 1099005867797004484))) (node (node (lf 11879587981) (lf 3244369) (lf 11879587981) (lf 11879587981)) (node (lf 61026049777679) (lf 9297969746852769595420) (lf 61026049777679) (lf 61026049777679)) (node (lf 876623) (lf 1153019922709741616) (lf 876623) (lf 876623)) (node (lf 8389484589) (lf 8560280126788628873242) (lf 8389484589) (lf 8389484589))) (node (node (lf 33537051025421) (lf 1026927927625547800) (lf 33537051025421) (lf 33537051025421)) (node (lf 1515671) (lf 9297996775047603634216) (lf 1515671) (lf 1515671)) (node (lf 122609976533143) (lf 8190993956846249820172) (lf 122609976533143) (lf 122609976533143)) (node (lf 8389566549) (lf 8191147092427720228900) (lf 8389566549) (lf 8389566549))) (node (node (lf 10625612834976808796184) (lf 1026927929504596020) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 68723570810909) (lf 1117002671636545600) (lf 68723570810909) (lf 68723570810909)) (node (lf 53332690001951) (lf 8781541968785162420236) (lf 53332690001951) (lf 53332690001951)) (node (lf 1153060609606779068) (lf 8560280138883256778800) (lf 1153060609606779068) (lf 1153060609606779068)))) (node (node (node (lf 1171591) (lf 3408169) (lf 9445777921807710224476) (lf 1171591)) (node (lf 11879653541) (lf 9150548914451132366872) (lf 11879653541) (lf 11879653541)) (node (lf 9445602264933595545776) (lf 882803943993278496) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 131407143526567) (lf 6493974574551758274586) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 12147990681) (lf 3342687) (lf 12147990681) (lf 12147990681)) (node (lf 8781505959783715618958) (lf 1008916278163537948) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 13758931085) (lf 107764152664132) (lf 13758931085) (lf 13758931085)) (node (lf 1144045712696983726) (lf 6936768493214165762080) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 10805813389) (lf 878294296917508126) (lf 10805813389) (lf 10805813389)) (node (lf 8120639541) (lf 9297942734051098345516) (lf 8120639541) (lf 8120639541)) (node (lf 1549291054145634328) (lf 6051252709085342334988) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 1040503) (lf 8781532974780047196196) (lf 1040503) (lf 1040503))) (node (node (lf 15101075617) (lf 1008913531800387648) (lf 15101075617) (lf 15101075617)) (node (lf 106115557138589) (lf 1117019164847833190) (lf 106115557138589) (lf 106115557138589)) (node (lf 9371950412022486253726) (lf 9445804899425009385484) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 9445881521099734106302) (lf 891816085681651772) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1646745) (lf 3359035) (lf 1646745) (lf 1646745)) (node (lf 15772016803) (lf 6420223628153316507676) (lf 15772016803) (lf 15772016803)) (node (lf 1459221259480481796) (lf 882803944261713956) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 66527500738601) (lf 8781388854094412939290) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 10671546503) (lf 3506547) (lf 10671546503) (lf 10671546503)) (node (lf 11879702697) (lf 9150611967044938924060) (lf 11879702697) (lf 11879702697)) (node (lf 13893165199) (lf 1153057307581481030) (lf 13893165199) (lf 13893165199)) (node (lf 1056849) (lf 9445579730438756728864) (lf 1056849) (lf 1056849))) (node (node (lf 52228882915351) (lf 954870334661230632) (lf 52228882915351) (lf 52228882915351)) (node (lf 1531963) (lf 8265096202707324796972) (lf 1531963) (lf 1531963)) (node (lf 14967070875) (lf 8117306059743079727116) (lf 14967070875) (lf 14967070875)) (node (lf 8523849851) (lf 8560289139485441769508) (lf 8523849851) (lf 8523849851))) (node (node (lf 88253503491431971867082756) (lf 1008922877850550356) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4362592303) (lf 9150621013826612281444) (lf 4362592303) (lf 4362592303)) (node (lf 6510223393) (lf 7231862345302922264590) (lf 6510223393) (lf 6510223393)) (node (lf 8658067521) (lf 9445732868219250393148) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1171471) (lf 3227973) (lf 1171471) (lf 1171471)) (node (lf 4094009357) (lf 8486276978811053899804) (lf 4094009357) (lf 4094009357)) (node (lf 127007486189767) (lf 891809491229130800) (lf 127007486189767) (lf 127007486189767)) (node (lf 1117020816129196200) (lf 9445579727140221845530) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 85232590831888008332066826) (lf 3408255) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 93091568025198314593337380) (lf 1008916278297755678) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 7852499029) (lf 140754065293392) (lf 7852499029) (lf 7852499029)) (node (lf 2023651) (lf 1044923081460154400) (lf 2023651) (lf 2023651))) (node (node (lf 122606218076303) (lf 1116999921515298860) (lf 122606218076303) (lf 122606218076303)) (node (lf 35738222026781) (lf 7084387492795500675124) (lf 35738222026781) (lf 35738222026781)) (node (lf 139103053766869) (lf 8117414146134136815628) (lf 139103053766869) (lf 139103053766869)) (node (lf 8658067549) (lf 8191237171017337569328) (lf 8658067549) (lf 8658067549))) (node (node (lf 1026919682631049378) (lf 1144037463741677664) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 12819226783) (lf 999876089398845452) (lf 12819226783) (lf 12819226783)) (node (lf 1876069) (lf 9445525677347623534606) (lf 1876069) (lf 1876069)) (node (lf 1157564759124410592) (lf 8560280149878373056580) (lf 1157564759124410592) (lf 1157564759124410592))))) (node (node (node (node (lf 1597587) (lf 3195163) (lf 1044956066809086032) (lf 1597587)) (node (lf 57727649128485) (lf 8264925054926368129048) (lf 57727649128485) (lf 57727649128485)) (node (lf 106115691323553) (lf 1071955127135223822) (lf 106115691323553) (lf 106115691323553)) (node (lf 1099004218327990436) (lf 990869989521752078) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 1237139) (lf 3490139) (lf 1237139) (lf 1237139)) (node (lf 12819243183) (lf 8264979100320919928860) (lf 12819243183) (lf 12819243183)) (node (lf 1695949) (lf 103359462211635) (lf 1695949) (lf 1695949)) (node (lf 1639378441198141484) (lf 8781695098869074690074) (lf 1639378441198141484) (lf 1639378441198141484))) (node (node (lf 51129505521677) (lf 1144021517937393688) (lf 51129505521677) (lf 51129505521677)) (node (lf 1466519) (lf 1026930677478359080) (lf 1466519) (lf 1466519)) (node (lf 1108007568553853078) (lf 5903651734897633214476) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 7852433461) (lf 7231970443788607258660) (lf 7852433461) (lf 7852433461))) (node (node (lf 10625756967207516209176) (lf 1144021519816441908) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 95509714816837451367415836) (lf 9371954901322555981888) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 105784551419033653416149022) (lf 1044912086343876620) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 115457138711704186634747966) (lf 8781650074967428808752) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 10134610055) (lf 3359023) (lf 10134610055) (lf 10134610055)) (node (lf 15637749925) (lf 9371954879332323426328) (lf 15637749925) (lf 15637749925)) (node (lf 9445602263833815416992) (lf 98417028759584) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 9076843046387410583718) (lf 8117288053041151606810) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 98966516727954) (lf 3424615) (lf 98966516727954) (lf 98966516727954)) (node (lf 3288719405) (lf 1144024266984898588) (lf 3288719405) (lf 3288719405)) (node (lf 5436465223) (lf 999906881429028932) (lf 5436465223) (lf 5436465223)) (node (lf 9372022478413690945710) (lf 8117360113933724549152) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 12684861581) (lf 963877533244899358) (lf 12684861581) (lf 12684861581)) (node (lf 8120639529) (lf 9297969755648862617644) (lf 8120639529) (lf 8120639529)) (node (lf 6376104027) (lf 7305631306099873546252) (lf 6376104027) (lf 6376104027)) (node (lf 2023655) (lf 8191246171619522560036) (lf 2023655) (lf 2023655))) (node (node (lf 6644080675) (lf 1135014321366990912) (lf 6644080675) (lf 6644080675)) (node (lf 139101174472861) (lf 9150593983432754987092) (lf 139101174472861) (lf 139101174472861)) (node (lf 70925010329693) (lf 7231817309306648477710) (lf 70925010329693) (lf 70925010329693)) (node (lf 2105473) (lf 9445624781828193304636) (lf 2105473) (lf 2105473)))) (node (node (node (lf 106507) (lf 3178813) (lf 106507) (lf 106507)) (node (lf 128655344107682) (lf 8412471988117571960860) (lf 128655344107682) (lf 128655344107682)) (node (lf 125908377215173) (lf 90167940087844) (lf 125908377215173) (lf 125908377215173)) (node (lf 128108608659625) (lf 7305703371390492999706) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 1253401) (lf 3408249) (lf 1253401) (lf 1253401)) (node (lf 12953460909) (lf 9298194926834138529820) (lf 12953460909) (lf 12953460909)) (node (lf 184724396580942) (lf 135804450734160) (lf 184724396580942) (lf 184724396580942)) (node (lf 7047094321) (lf 8191237162221244547104) (lf 7047094321) (lf 7047094321))) (node (node (lf 88521357615255) (lf 1035935127954047016) (lf 88521357615255) (lf 88521357615255)) (node (lf 11585104751532957909018) (lf 9298113870836938735660) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1810525) (lf 6936768482219049484300) (lf 1810525) (lf 1810525)) (node (lf 17114833147) (lf 9445804912619148918820) (lf 17114833147) (lf 17114833147))) (node (node (lf 88255274414894044227608580) (lf 1135023667417153620) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 4228341791) (lf 806229005090111500) (lf 4228341791) (lf 4228341791)) (node (lf 141302345490593) (lf 8191093037137563779086) (lf 141302345490593) (lf 141302345490593)) (node (lf 70926620958785) (lf 891820483728162884) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 9961593105864873598986) (lf 3162439) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 12684992677) (lf 7822203199355556839452) (lf 12684992677) (lf 12684992677)) (node (lf 8486466157489772093634) (lf 96765009854512) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 876643) (lf 8191237158922709663770) (lf 876643) (lf 876643))) (node (node (lf 102815008792731) (lf 878287699444989976) (lf 102815008792731) (lf 102815008792731)) (node (lf 12685090997) (lf 9150593953745941037086) (lf 12685090997) (lf 12685090997)) (node (lf 14295916741) (lf 1112516666208354398) (lf 14295916741) (lf 14295916741)) (node (lf 2056403) (lf 8560280130087163756576) (lf 2056403) (lf 2056403))) (node (node (lf 7010483411371519295630) (lf 954870335063883822) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 68723570860085) (lf 8265006135112823734324) (lf 68723570860085) (lf 68723570860085)) (node (lf 139103322218701) (lf 9445579719443640451084) (lf 139103322218701) (lf 139103322218701)) (node (lf 8389566525) (lf 891809488611885104) (lf 8389566525) (lf 8389566525))) (node (node (lf 6912548903) (lf 1144039662764933220) (lf 6912548903) (lf 6912548903)) (node (lf 1581121) (lf 1044912087350706188) (lf 1581121) (lf 1581121)) (node (lf 7047258149) (lf 8191201123528620867598) (lf 7047258149) (lf 7047258149)) (node (lf 1157563659344150720) (lf 9445732872617296904260) (lf 1157563659344150720) (lf 1157563659344150720)))))))
set_option maxRecDepth 524288 in
private def p39640 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17640cd51eb8ade47a68bc8894a3cf05dc8a851e5889212d48b751d9896a47628f1c4f50add47861918434a3b311248ec8586a3bf140c8eec44908d1476e17983570735476628084fb2395438e3a090e2a3af070c0fa51d5889e1a2425951d18d1647428e9c1cb004547463448708a39f20744748828a38f176c25c854b238d47361589176a213152c884482f90ce20ba8e5d1c9096543863a090e0a3931a143418708a38f05042c651c582da44e28e1c78120094706202819aa37f098400c8086a37b0d0c21a51bb851a29ba8dcd1b72016133480351b78986130480b51b5828246028d9c54b22ce431c2d951b18aaa1a1425951af803e12ca8d6c0df018146ae2ab8108a353072c13051398bbe44e28d3c7b50b65469637786fd0f31468e3d586baa3431c843cc519f8bba426625a9098a33b113c384519b8d0e465a8ccc54b22dd465e14090a4a32b070c12c51938256028405f5191838607c28c7c34d086946362df8570a31703b419651899dce044c74251878bfe076a8b6c1c322d946162ab810c90c32324430518390ce20428a9c49922a546061408074a2ff1e9435d482d919220b28bec35722f71a1c89fc261227e09728bcc8eb114545de34386baa2eb1a1c1308021096545ce08d85c90ae145c683d8570a2df1a1c259516d850207c28b5c037010d459e2a587ab22cd45a62a591678bb616ca8b2d16504da37ea8b2c26304da3ef41348f2122c70ac48b0c6872149457e0908570a2b7112425b915aa2bb1ca4338515b8c2611928acc0a10f35455e1ab91558d0e09828a9c11d00d54546050914f8aae041a8a6c06f1699452e3a0873d0b6d45263a0873d0b59451e0e18022a28b18bc35c514386ca04228a0c0c1076e030a410c8c9104144fe0e1828ca27b070c130513b8bae34f289cc7ab0b6544de3c3878d0e1144d601e848b090544ce252849f0c5e1ad2898c27f225f070c0f9512d8ae617dc2778466a257445c4545129884610c4196512785e20bbc01151258b92175c77e51238c5e122424151218562021a421c8b51085447e88e82330659447612380ed00b9446e25a850308c505ae0b3816b065944660ff85eaa22f22d446345b5896e01d22d8c5b5095216c288ac0d50a3542d639e83f521691ee639e87b8a2270ec4888c7650f29443e3ab87370f861a9c3cf510d9a72046475f510b862e0c4c0c451098bba1632448c8910939441e220802709be1154882c8751129440e013910180d2137c87fc81110ce226a866c349017d422639d90888ea71cec3a948f3a19a23ca461c8eb1185419639d9064a16f42dc17c50fd86a6419287dc11f1cc50d7617380f106b943e6173835ca1ef0c5c189817ea1eb21a4879c8f511e543c62a2815901ed43be191843ca1db06ac21d50eba1ba01a2874c81510eb23ac43a50e7a0ae201a872c44121bf009c86f8066a11319b484450e381b24386270851ca1bf115486ec81110ce21f286dc6071e394366193817ea1af220c46d8816a1ab22b4474889290af23d442b50d3841a18fa868c18505f11d3639d86690e99433e1f6843c90970fe435c48039006212a17cc2e505f1433647a88dc919f4314113483b919e20ea865c5a92155432643688e191c62382863c75f0f29431641d88cf11c9061642388de830306041918184a187066440490c191d620aa437c80310dd42fe1f7843ca17b3a5c6d381111dfd42ee2f686169183233c46048d18e761c9c1a4874c900b201446886e8a17317b431f50b790d6211e4778846a16b1dac3dc484d900a213418750b390da20e64718838917723d445d48cd919e2332858c701065942be3af8708a15b18c419650ab81ba0cb2854c2ed0e7a1dac384430985d60c221adc2e706b5429e45d88f5106942960e1825aa147287434d8a38a143070410c479b8aa2041a3cbc79b0dda1e5a84fc74101a2138428d509d8e761c8c519509b8e76426a82ec72b0f3128d61eb8415061e417443446218e7628d230dc73f042217cc31e443f8c361bbc310443b887e0c4c21d509b86a21c943a850998276140c2c4509782ca42560508106a1271cbc30b50918fda0fbc3dc508f885e108419648c5918a21de46d8876a11b0d3c3a9429b85360c3c42088e310a1120e2258482a1171cec844c3510ea528de37686ff0a111906106864094670d443a84a31946228cc51b85231475421e1a98752946b0d4c3a84a31945e28d42928a30945f14a42978a2ea10b08542f6863ca1071c8c3a5508185421ae2400c0691016200443b8456a0ff0d0c21c507d901a41ee46488a6a0f311043038456a0ef1104303802908ad41d62718708a0e703a405f50718052110422b81dd20df21ec419c8b5106541b62a9870886c70d8c0b18104a0d700c4834c29500f9419e2ab84b290630094418806980be01a2832c7210e9d01f6030807ca0c700a410f860103b541861a6843ca0bf23bc469487f91d221fa82ec8f51099416e018807ca0b3201c409c8e91025415e474881ca0ab207c47588149063076c40588db106102ae0558022a0a7136435e50518e7e0834196504f87ea1dac1b7504d89ba021a825c1e30045412625b8464a08f0f640c78414a08b1cf43589043842a190a598c6470caa2cc2820c20d0c7940fe19882e503aa0e1c17b424381a2146a118c24304620cb281ec33106e6103a2f5c5eb0c51) (ReplayFast.packedGroup 6 0x492e2f88022a45f143c24e846f111623ac4405213893e12a42c452118c12183c384520f84c617dc89752098c4a3f1a400c02704ea181c40052038eca097a900c03900760cb28fec13b01d2284a8fbc30f10a2238c4208298a3b313642a585dd0b5d429e8538220a387070c586511b8892446a8a9c76120bf1ca43ca4b0d8d0e0a8412d48c7892a229e3c085708933126436d84bd1f6e13247e386d91f92131c8fe8fc291470c3c374905f109d126646386db0932494c26386d92051217e11e832c903b0bcc1ab925a8933023424c48118e521e6224cc8c70db62c3442f84c7203a454c8dc92030292020c0448498901310d41a1855d869a02fa271c4e30ab912662638ef50242101413682b9092a47dc4078811100e202445a886711d223ac43188ab103a20ac1d085730932065c17984ef1d1e037c05080c290bf1b6c8a991b904da12548038ee7200a170420281210ae222a445388a3116a23244758863101a20ac1d0920105e6217c6c7518982e20cb242fcee7080a066c0cf814901be464c42f5153a386131c3c0901c961b231c36d91b923b2480c8a9808916192cde2a68708961b131c36a90251dea10146718ce10106052413682b9097a36748fb811d101e201c45a88e910c620741ce849906ae3a3c90e8175161a04bc9048a6d094a1f9c35d4b0d85722cdc5a682c3086a091c5865153a406020c46386db237209b425e8ccf19a2454c25c91890aa204cc904858f09fa14148e4917f23f148262a8878b0f0a47e4343924ea313454c25c8cd1199e020c8dc84bd209e1a1c12e91a922ea49048bf826100de15340c1801d0e12033428280c0a09f413c8e6485f9dce101425e91891d0a053c909885ea3b3231c36d91b90ee2480c0a4808324121a6404484c71dea338c670826d057212f42498d9d23ee0474403880911d223ac40e882b238216e424c8e8f0aa247647f6920d804e200224cc499092a03e41ab921d2445482636d826d0112454e77390070292363c8a9811d101223ac41592058b8a4702901c8c70db648448dcd1b9098e1324813512ba2561a7a8e3c247065946868d0811d241146866a081171c792156187887110a9231e04688c69c731fec8d087fc918f38e415c84bd118e494c25f84c924ba471c202826d240a1e04090843b0f2e2d34901806f1561481636c9022a40710ec9078177028e29b490e92492399231e25e88c723fb1eac8e6481f91d6207a8fac28122c534ee69d811b024238f269dcef302263a32463cd3b099212fc71c90210112231a8d4c689235144b60cf90c1a182228a6bbc6790cee17b432148c7899212fc36a902b04da3be409084050f02125c24a91f51aee203c4088ff1116a219c224848f118e22ac896869e9a7738e436d91c3200a022469d516585621aea69dcee7024201dc69d86a122ca12546c792011022219c455922e9c73023471c4ecf8e8e1ffa71ccecf24a612fc92e8e39021e044c901817723f9480e36c920c9c7338e47679253097e13248e384bd24ba101415c843b0972152c90251fd8db23a528e3c6d9205d3b3e25e8ecf1c7234ec25f84c919e633bc2ed84b90a9612f48e3878b0f0a05048fe4e39a4aa12fc92b925d1c72047436c8da29c73495425f925724ba38e490185b90db209b425e84991b4601ac40488eb1056492a92ec6d91df549663908794a49747040a4920ea4070ae492b8e3924aa12fc136854b097a126436c86d51b463bec816806b080a203c40888b510ce218c43e92592406368c2a584930ee21a6492585871fe613bc0138458a4b3126425f8da300d6203c45a8863096a3fcc92c85f70d32181c1ce83a11e9e0d5c179823f24b748740fc5259897e368c7f98027093201ac408886710fa124c22b52579c7212f476752559c7212f49298ecf8d0e3b3a929c6d90db64032767c7ab22ce39c604186ba9c7334ec25f84c91b423be413586d5080a40ac08e91ff1fe235de25f84c91b42126424b806b101e22d446388631aee0e8434f82f30bee181c7a6823f23ad35de01384930d32200269dc6c70db6402a692ce391a76349408a8d769c7338e4088811f1ce138e676781191c7149464758808a49f1134259524d9f5a1ddc7da524b8a96140c2c3524985da413a923c8a7119221e2922c5310ae51da63b487b8a4870ab419652418f5a0ad435d51fb8b1a16243b2872b23f548c61f69231030d0dbe17683f306dd48ee91d811d02260484696523f802e48f6158904ca47748ec091811b1a3d48ee6a181171c7d48e637e86850c7e1afa901d203073948de2e98570a46b0bb41b7523385621a1c12d5231862e10d228ec7410a3948be2e68570a45b04648a88e6ea4570a04914c1c304bd489e3a487fc917f238c45f5225a43a0ac4911c68704b9488618081f0a43f1384384521d851a0ac490dc6872279234e46986e890bf126424a885ea29b453455852198f5645da90bc12b0142031290ac01903e5484e1ab91bf85621a1c8df5211897a483e158916a955314b4554520da2b23a52905c50509fa4722904c1131a55481e147814922d548163438141124a12ca42fc39d01f2415c42f520386ae45d2900c49900d547fe224848f223547f62c491fb89fa47e68ea8708a2eb0ac48ba51f7898e12fc6ce91531de947d626484bf1df2454c6d051f3804e17f440051f189de47be2e6856ea3db)) (q (ReplayFast.packedGroup 6 0x3f0493b929f1f6e4a7442984411f5600f44468fc50daa499294fc05f02ce3f04403844310a64a7629e85411cde4a6e0929094a533009c7d55277a4ee3f1a94bc74301be14e294ac4f508b145f6137926490d705847378149100e415c07c82b1012245f242cc85910d54a4e0b38fc10232019402f9057088e03e433e83571f8e0ac4048917aa5231afc2d8928f8c46124e2858474847b327c6518493088e0f7c11e528d821e48b2945c4f508a945763bb915d0bbe3f22944c1c10045040e0a481671f8201946508ca5100e204c82b80e9013201fc03d828f005600c47db868722f6112c26a8357020639bc08c92878a8203e2081c1250142040c1b680c1017e008c2598733039612ec47ec4ff0e11217642e88fca38709bc8e18f64a50b13bc0605283893615c2940c12524d149fe30686150e1149ee2ab88e8a4eb1c8c32d85ed0c3148962478466a2bb1dc43bb8fc9086644863d587faa09f188c23a4447a0ae150422380f690a3214447c4493a0ae150407d84478026214a222c62508e108f682b854110a6111c009844501f61ba442e835a82d7425473741679942329409d904f092612f489080991eca1b6413786d50d8e3f247e28fc70bc245746fe816d02ce1264021862f111a121c7d5851b09ce13f42c4858b241a200425291330fc617dc79186b90ce20acc11e816aa2bb178425e8ca1194a132c2678fb71f8618bc2a587ab0b5a44cc35a851322121e2c8e45121a09e12f48ae8f650db21b1c7e48fc710e23f0c26784c71bfa3edc0219120a2bb413c25e813b194232940488dfd09a2132c2678fc71f6e3f0c2ee854b10e2236c2d792751f92145c40586d110ee3f14118862f244a437c390915ca3bf12d48ef5279868e0cb2912d1090b1612d42778fab236f009c22a504fa4ea46dc0328ca1100e204c93b8fc724f237f426e816124f6413c912527d8912446a93dc807102649dc7e3926f24f3052404c8f650daa3f1403f807b051e00c47db8687228b13548a252778d8e49928dbd1b724eb02647b2826f0daa3f14034923f804e47fc7d551c384c609d48e18f2281d70394075832ca36f04ec4038813113e46dc2f08fc90da21b0c36c8fc51f8e3d9493785dd1f8616e491f91b8a4e71354240523f82b215142cf850b0a1e3edc26a862f090e00ac03d51b7900e460c09d92650d8e3f1c8db923f1bf946de93286c71f8e1b647e488711f8604ec4038065236e46e2938c60b0c5617d28dbc2b920ae204c8db815900fe0a3c8bd526f812237f2932c0991ec948fe932923f0f35499643f82b11cde137415c806500be413401580431f6e110c9378fc30a8a224433d917b24924992937c54b0b5e49b6285846ea4d7135c0218086a4d3028406052678a9a153c3068708a36f0d5c8db854500f6002c07e52658d7e188c2878474a48318c410c5239806247ee287846ea3e708fc02e51cd852a416a8e2c15911b246fe005807aa373456473751b7829203bc0ac92491f8617742a584d90b6546ce3178482a34f010c446517f845e09041965167806211ba89cc5f70bfe181c7e28fab091a448e25a8464a23300f42259146a22b126c33e80fb1f8e0d5c878c4dd237d439617691faa1bf13648d9503d8dea48e2517c05f21bd23d622091f291df017c872480188822002476c4dd248123ae342917e91d3136489c48e389ba471246dc4d9234d236603190f091af1ce488c47458a6a28ba2f5c7390bd518a639c862888ab110422a445988821162229c44108a5115e220845686bf0b9c1af47358e6a1d123d0c7370f411e8e39b87a28f3f1cdc3cf4475888611d207ec06301f903d603180f481f7018c07d40f980c603e2236c44308d911ce221847288e3110c23840f780c603da03fc06100fd0bde17282f685f70b9417d407980c201e2040c061010101ee030807a88df110c23748d587aa40f2033c05f00cd01ae02f806a80db017c03648b9917246e2469c4dd239922e625f91b6911b1354891487189b2459a42ec87110b920f6438883c90cf238c446485191c62142432c86710c9209643388249037219c40d488991d622222a4c8b90a9122d647788d2915b23bc476485991de216241fc8f5107d218e45a8862913b236c44e488391b6220a429c8e910a5227e47488ac8dd32364374488f91ae1ba2446c8d50dd1152644f8548893b223c24e488b911a1272444c88b0939214e444849c861f214c187485190a20c3a427c84f061d416e265806120b543f639d90fca21f0f9488750d38e7e434a85cc4e922291d361a8874ca13b1cfc85c50918e7a4242843c73b210d420e39d9082a11b1cec8464a338e7628ca842c73f2109190639f8640890f112c243447f889611fa3dec73d0f791ede39e87b689db113427647518e761d423a5c73b0e95118e22484628f771cf43dd474f8e761d3a31fc73f0c7d410e39f90428c871cfc321463b8e7e18ea81fc71d207d410639f90408c7b1cfc31e448588961212240c44b090117d622785f488cf1124233446588921192121c741048514663a085188a431d04290451b8e82146a28fc7410a3d11a62248468a09319a484e48c988924122459c8c91165498e00e824f0215498613c90a4a4bf0cb4075925d860202fa92dc27903e5495e11c81f288d312d4280861508d1495626a84b2966f153c59b525382be0cb2927c36d0e11) (q (ReplayFast.packedGroup 6 0x4c7408781111cde154405090950216008c1f993351e4609d489c8069101e202c419887703ba116417984ef01894cd699581c101da4cca98ed3290056009c03c8ecd00ce4b9c403880d1f8a204c41691b31f8e134498e807f051e0a547b2824500ba037c0cb83ff05c609e44008f22a63b01e4766814b263a46e2934c12f24d14cae02e823701354ca6995810f00f23b340888e6f0aa24254050810b07e6112c6508ca510024ca47918fc5007a08fc88e802300ba0704999c0e706594cae9738fc5004e019c4058877100e204c40084571e4617dc01e823f23663f1c268932b00f94cc6023832ca63f133c98f532fa47e446c7d5531f82aa01ea95bd23f1aea4c7c88d8fab004e4cbc40a925110ea01a4131827504de3c8c7b281c326623f1411c92b6a66300c4994532fa63e00c4265816aa65b00c4265814b02224c8e03d905900cd4c7e6ba9323263e3eaa995c2951eca496e0e1925aa63f01e476684cb0062043c98f5323a23648fe91f8d74a37301e47668149029646e298fc027263d48fe03c8ecd247e3edc2259327022239bc050848b1f56200479193230056451a991d23f1f6e4c9c087848b1f564c8c994c0270bfa23d422b91c310e63f1c40984d102d54c9e2458fab264b4b9c991c48d1f894b9e01385fd25a74c04033523f899600c491f92d31f8a05ac40a925110ea123c7d580271002115c0348f230bee098c1378f650386495a969c03109964b4c7d580270bfa23d422b91c310e63f1c43f8444a5a748fc01884cb00f23b3422484b52646201c0b58817110611bc23886251f8e470c343806b022239bc83392d282d701e476692e700f605240a5816aa47f00c426580791d9a043c9928fc5247e4c7e033880710264c7c03d53258062132c03c8ecd264a201c409887f20b601ec238828f02aa188c3128fc31f8e136434386b8a64b043c01884cb00f23b3403591c3025e3f1c7378625029611c486b807aa64700c426580791d9a204c43f807b08e2052c0aa86251cde3f0c7e393218d0e419a98fc14b263b04bc737531b84b6097c10483f1056d46ce26a91b2a633099c0345317803a027405082611cde0d5c2a0811901f54c560e585f4a5cb1c9c97252ffa5fe416a989c50f26094c4614e825aa61f13d4517530d899e056403f530b814202fc0f08022a61302fc39980c086df1d941b75307868a0c22982c4c90c4a11b2981c0a122314bf6013826725f94c0686e8456a5ff20549288068a5fb43ac30052fb817e030439983088c3b072c30e52f988e20a3c31186b8a5ef220c45252f58d963f1a979c0a125d14bc68c18890a5df0ab404352ed85620982975c889115d4ba62ad836d02154b9e2a585511f8639bc96ac4cf25a94b961a4874ea5c700740f952e188e2435c82d52df8142451a96ec54f0aa248d296dc26300d14b662779264a5af156438452d582b201ea969c50f1f854b4626c86b8a59f416482d52cd902a494403552cb900e01b2964c7ff0ffa1ef63af87bca58f0fd43b587bca58b17b431e48c191820c3a961c4e10a354b062a080faa57f14fc2b752658a7e499295ed18300cd4aee22a92b990fe21ca300c60108ad4ade0f985f708ad4ad61f89234a567167c958c8b311094a2e43b928aa2671b6436a8fc91f8a1eac899517d91d21eac8be52af8f5616b2956d24911a54a56014860725294aae3b6836ea5530cb4953c0d301ae008a952c873253f204c03d48219042206403d529d8db23f2294cc27d16194a4e317847ea0cf1364833528da46a46a293bc46324df1cbc30c52658b7615ba8aed09f0901415691590a5051e0d5c03e905501f501e603c80931ae92236060873103de21ae1a383088b7f181c1408f2282cf22842b7410389de118a03cc06502ce3f0408184950b7e49947e391c300f237f40b681611f8639bc26381191f6e010c0488f650daa21ac7e2806d111a4a6203cd2651f8e470c0a48497092a132c2678fb71f860594737811900d6201c8ae881320ae3d9407b86d90daa002c7e48fc500f21eac317828f20a5499626684d11f8605b46fe45bf8206059c7e085bf1f8e470c932926f099e01ac9468fc2a4cb040c0b38fc124ca49be0468dfca4cb16fc7e384bd092e125426584cf1f6e3f0c9328f65251a4572932c6d90daa3f247e287ab11d218bc8bec4b10d694576406907b101e445c8e1915d0d3e15cc2fb84ef22fa3f14122862f091a19ca8bec5f70bfa4a7c7d545bf8d8e13449378f648207059c7e092772386040c2df8ca1194a01ac087811901d239bc0b1815f014202647b286d51f8a01a401380251f563c8c247823f24be00ec02e4103a4ee16fc0a481671f82201c0818dfd02da05847e18e6f0a7e4a4a2dfc08d24ee059c7e0917d194232942df80e900d6043c08c8e6f212a028425885590ab6030405f87330e12499436a8fc500d200947919271838a49c2916c01924020c040fa845f018516fe6fe927702ce3f046508ca5100e2034409907b253a126c34792a5021e04649168e6f1f86425405084ad0ab2156c082836b01d2030405f84ef0e6615b438485b90b7e072c0dc8fc9004610c490052a58d1e19ec24d85710b763f0c26c92a51f8a02647b286d91f921eac35d86b5051e18bc82d8fb6a54b136433d86d10daa3f247b292a38f560a8435d52a1916a22f294fc48b08cd4a7602f880702ce) (ReplayFast.packedGroup 6 0x415c8c18fc100a637f401b80791d9a39bc11e808f1eca12640e18a15095a152c0118fc3013a473a50ac5f71f8a08fc6528ca100a637f404791d7060e0c040e18f6510fe415c2778fc1006e47c450a8023094a027404f9243010e09840a4835701e9490e1549242a3e313bc7e080531bfa00dc03c8ecd19423294226844f094212bc38491f1010e09840a483570eca03d42c3800b0b7211bc95fc527033147c615891c38d8e3f1a89cc17b02fa0cb250ac0531bfa3f1411f85f7088600dc6ba805f096619ec4298545268e3f0a11ec0531bfa35d402f84bd09b613747e18fc70a8a19f444841e780a637f401b844925be4cfc7e0823d1aea01e4766811f1cde051c89c854100d6203483d91f10892014c6fe803708ce184c30a8a1501ce188455d8a6f156614940f38ab5004613a6274851c942b119c02e81ed018d11762e092be847b11240298dfd006e4b7c99f8fc11cde150403c81471aea08f400280011f6e4d6c76685cd091e3f1408f8ca1194a44e40358807101a285482b907b0946473c2b78fc309de117289cc0531bfa35d4137808f1ec928562a080791d9a17346ba811f1f6e014c6fe8037100e203482b887f20f6473c07b80fb088a15bc2b88fc302920d5c7e38777010e470c153921d1f92015c9828a0e847b11240298dfd006e4b7c6ba933f1f8201e4766811f00ce203483d882d100e415c2e68ca1194a39bc2a0856f09de4c9c7e1823d094611762aa8553227108f699f8fc11aea01e4766811f00ce201c82b880d105a41ec2e68e6f0a8215bc27793271f8615c43bb8fc90ee613dc0a3887f1f6e4d6c2478fc500a637f402f934908ba4c1404780571eca285424c869304794c162778fb701be149c0609305013a028c04f8fc701ee14743d581490b6d4d2622480531bfa00dc25991dd2692028c9aa535b891e3f146ba844300a637f402f84bd09b613747e18fc70a7e143c98288810cfa222299fc44900a637f401b8d7500f23b3499f810f022239bc050850323be4d5601181e901894cfe88d8fb7267e4d529acc82d26af1544281934f825e028484a80c101be4d3a9aac4b508d211240298dfd006e328465291df0c1a2cdc25993490146451a99fc48f1f8a014c6fe8d7500f23b3425484db09ba3f0c7e3850f260a2204928881f00ce00148e78e6f267e4d4e09793518142042a9a7c0791d9a05240bb81990b8a3f0a9a6c8011f554d1e9a391468a2b145427653478a9600740fa8307016216249a3858ea697028c28984eca6933284652868b24fd4d1e2ed87610f294d1630991dea68701e4766814902ee06642e08fc2a683027400880c505e6077299dc0df03314c9e6ba80791d9a047c2af8e6f028e4c9a99ac1e900454c9e03c8ecd0b82053c8e78199235b02748d65209a5d21c228e7c14f0a8a03da01fc03f00820cb28c4c4a30ab6156489cd27f23b911162648444a14f05d48c4420183fe429c46b40539aea01e476691391f82047c03b8ca1194a014c7db844b264e173401e82010002001401380251f563c8c99580df256e3f0c1208e6f01424cfc2ab8023021a05e499a42418a82052c07b91cf033108060298fb7007a44e47e080791d9a17346ba811f264e112c03b8067101a20b410080a1004606ec12092090292066406f932b00ba3c8c04d821b04ea091441885ff1f8948267e080791d9a173408f9327241217947e1815515ed48266508ca509a6155c2408483021a145c108836b06590906076805d0482026a100c80d20f620b4403905722723f0403c8ecd0b9a35d408f8e6f028e15040a580f70ade066404e84ef2359014e6ba80791d9a44e47e0811f19423294265803100a64c3c7d58201000a009479186251cde4824251855b0ab249fc23252099aea01e476691391f82047c9878fab0402009479184cb006200143128e6f267e028402980770216043499d81491f8a482403d533f814211246508ca506d60db40e18023240203b411d830123ae030c27f927e8c4b15040a5882101ed08066ba80791d9a44e47e0811f261e3eac2e680530062132c99680670c4a39bc403881320b601ec98f814902a2054c7e1855701424254100810ca61f110c98742019f8a35d489c8fc100f23b3408f8067101a41ec03b8ca1194a4cec1b5820109de02e405e85750eee3f2499f803900764804123874906aa423c04d533f80ba091404d42019aea01e476691391f82047c791836b04ea11247e280a100ce203c41980771942327c6518ca508ce17dc307933f040203b4900420181860bcc18481dd03be0cbc100884d106a026c15c8226a67f02846508ca500464474184836b0186039c99ec1c706594cee309823f08ce02e405e932b267300640fa5337909a20d4113532fa392419a916c5ff14e9014e2218d7500f23b3489c8fc1023e014c9878faa80a73f0403c8ecd023e00c4265848f1f8a18940128f2300a6482640a881724a2220c035847123864822029c4490062132c03c8ecd1942329403d931f0292052c7e18e6f0aae0284086836b0386008c02980512459189601884cb00f23b347e0811f265a019c7378807102621fc03d931f08de11c40a48fc30a1618942ab8fc709b216dc2d793298f5617a298ec14900f54ade0aa85c5247f4c7c0cc882d103144e695b8fb7089648fc03c8ecd1aea01dc6508ca5265e009c994800d0056)))) (q (q (ReplayFast.packedGroup 6 0x152c04a8f65241212f426884cb1f8e3edc22584b324163f12904c053012a3d942a580791d9a052c6508ca50b7e3edc22584d309663f1428284fd2392470a7e2c0530282152c2c485db253916fe029814100ea152c018807b102a206443a882d1162162427785bf08a522c603c8ecd0b72176c45848059bfa014c6508ca508923f147e19357025602844028fc10a7e4d247db803d0916008c46484630be21cbc27f9208a6af01e47668fc51f8637f42e281551cde06042a293491f6e122c8c385e515ed4d2603c8ecd260b17140aa84cf0062143c2cf88b725fb206c98f488d8142485c44685b4a3df07bc1844fc5889237f40298fc51cde04ac05085570b6a47bc01e9346a3df01e476680531bfa3f1473780a1100a3f042e68557025642540a492fd1eca11246508ca51f6e4d2440c882d0332037c060850709fe4cbc9824805a236140c0a088049f8b01e4766814b089201840298ca1194a3f147db803d0916134c8c38483090223242318fc10bda144c39784ef0a821734384856f0aaa2284259867b0d0a111c2688fc69f8b01e4766814b0062132c03d8815102e20648bc8883105a4d5c7e2848f2236118c7e084ef0a8247ba9abc05300f23b34222846f1f8e13648a98fc10a82173495f856ea2a7112428191df0a9605042c4858f0966176c8a953558b9a06629a7c59f0a1612028e5c4d523954d3614a807ea693155c265803100a601f4834807b051e3f1c0a4868720ce007c010810700de096a2dfc5bf00a54d1e9318022a68700f436a9198a0d3134483448b19162066a9a0c3370e6941be300906f20c54cfe2c685890e561d8438453278ed60fd43db532587e6042a96fc48f25bd4c167e392fd0d8e3d9297ec09500a54bd683d849ca5bf11147e251f188ba4c7c6bac81b1155079e34584b282eb148c23740858c2607d2029c0791d9a32846528d7500a637f401b80850896135c0f3810f0222047c7378fc10142461c011879b1f5605dc0b88175011e3d9497a84810906146c10884fd065a221607680c083cf014c6fe808509ae112c6ba81e7004a00dc03c8ecd1942329497e8fc125be3d941338067101e2034419882d20f622147d592f509024c1405080230376418c7e2911d23e2021c9218517262f3f0c27a845ca60b22147d58d7525fa3f040f3802500f23b34033880d20f646ee7378541145f13d48f7488580a637f404292df1eca112c01b848b2376028401181bb110a28ba8ddc085091635d497e81e700f24b7c7b28267039a051c8dd52fd810a35d40f38025230e3eac033880b10ee41e297acd75010a079c24692fd1f8946667e2848d2365461e245911a810b35d40f381cd00f23b34042810f0222047c7378fc101424d34435c50323be0304062873110d502160428fab03ce20046ba51158a1e167a11ec17d22d502166ba81e7004a021496f8f6500ce203441688071f6e110c0298dfd006e017c224823d0142008c0dd93571f8222147e2848f23e2126404382b104aa3f1c086867d0a7a214a442cd7503ce009496f8f6500ce203c4198267043e461a11ecd7503ce009403c8ecd010a4b7c7b28067101a41ec4039057101e20cc1338fb70886014c6fe805f1cde08f47e081470a8217342b784ef110a119c2fb84992682214c07b814922292216277848f1f8a4bd40298dfd1aea1a1c1589317100b015c060423d889235d40f3802500f23b3496f8f6500ce201c43f905704ce12d488d91df091e17dc7e2821f106200340088445239e3f1c8cc8fc28207052484a40859f6e35d40818fab047a014c6fe84a91f6e2014737812f010a4252402c0531bfa136c7e184bd1aea079c01280791d9a019c403905710fe473c00591fa8207014c6fe84dd1f8e136c7e1849f1f6e35d40f3802500f23b344428fc100ce201c406887f20f62014081845ca603036428f488580a637f426d8fc30a1e01e476685c509ba3f1c25e8d75223620143ad888526b239ba96fc053011e37f28f8c0531bfa00dc6508ca502e205d49a19085238f037c02e50858466471a0b3c541239e170482b8166900b123c9898fc483cf3c8c0f3930300a637f46ba80791d9a39bc088808f1eca20144068c9f84de01aa402cc9f1f8201e476691f10b9a039c07680df1cde15046ba80531bfa00dc0f384d7100a120c6528ca11e460444416907b033215bc0a484ef09ea021c7d5821508ce0cb430982b5210947c640280531bfa3c8c0478f65006e017411f8ca38daa3f1264fcd7500f23b340298dfd03ce023c7b28e6f0222201488d8fab006e4b9c517cfc52366470a50ac4cd10a522c62068fc8900b079c2458fab1aea01e47668e6f02224c923adc1110a8a053c2cf88af1162207c44180f7001611ba29dd30100d908f69878fc083cf35d479181e71f563edc03c8ecd047a047c987440b85660ad4196423d9e46014c6fe8d7500f23b347e0823d021e04447378551212a02840bb8fc31f6e131c0a48d7503ce3eac013844300a637f403c8ecd193e328c0478f6504de483447a80690c0617e4403880b101a227c43b889d105a115427985c50a1e13bc2d1859f01821d6c06f8805033a14ec46e840d08161cd211ecf231aea079c7d5802700ce20344168fb7088628bc2778fc100a637f411e8551269d08f60f38fab1aea3edc2218a2f25ce009c033880b10ee115c406882d100e) (q (ReplayFast.packedGroup 6 0x9dc34a84ef1e52222429e85450b1e4e2c72a539b8b92137a64fc111193d4e3e9288813271e019a9ccc10f017d4e5e01391eea72b22842b85247a48e15ca432c8651155470e34c868d23854e4e263850f0eb54e3622a92470add454603d931f029245447ab4c6581da0bfc05f41618142043c251810b02c23ac408e83651e51058608784a3212a028408583f3094a127c6338c6501d205940b080bf01823d5c6f084ef099e4e3490082ff1e52048c7a9936f1e6a3d2c9c8c5c3220d4e3608784a3014203a40609309021612849c68022a71f000403d538d8142043c6338c6506ca4ba40e58f290e12048c27e8f52a7171294251836502164e2600e825ea70b1294251849f270a3d4c9b784b91e6a3d2c6ad84df004e22549288069270f09bc04c8f18a70b128c9c28f35096e3d2c6ad84df00be2254449925122f24a6c72a85410232019c035857100121a5c429538589464e1494d8e54a70b4e1444a84df1e954e162a080630882128c8bc88890cfa3d6c4748f5d0eee4e0e27a856ca703172427a84df220a11529bfc02700cd42ce19c90b2a6fb1b6c78c537b81420d9408553798dda1d3a519c66d1465083e0119127041e0cb2859c227082b42cc20a53778ec21d8c259537587ca1e7a9b9c01903ed4dc6246803d23654dbe22484b50965426e824909b08cd4db63fe87fb0e4228ca906c44124194dae3439260a6d31d7c3f28792a1f31d7487c536787d248d29b2c7170ad61e0a9b1c7570f3d10461ec84108c934d8c5918b210c922c7a9b1d3630cae19445d95363976e192c5da536188a611043498852a31b14fc8c6535f80c205642a2919900f54d762a584d90965495e0e1861324ad4d6e012827500d14d660008066a6af17fc41850538f56414a9a4c28700e93d9608f8f651f81212641d8848a64b4c9484a4e6f8a9639ba9a3c5510b114d0e2588588a62f1a6c22b52f582964a7a976c7352192103a96fc5db23954ade0a08074a55f3f1c26f52a58a0e23f294ec557241704ac84a5209a1fe3f028f7c11f00cd472e26c92aea387127483d856ca12f049484b51bb8e7619c28a9d2650a7e4bd283cc89509bd418e94f88929f8f206c44d4fc3829601ea7e0c5d109bd3ede3d585b09f57220c44b4f65a1fe019a791d1e90ae939be26d85ae994715044444079a6121c22029c053012a3d9403c803d1cde1b1c7e391b319453b3622585f10bda008c242848309a642e2737c053012a3d9403c848d194537f62ed858c994b112c8e548b18c660cb22b0c4d3090501e67db8ca500f10fc640985be82d7005c02e41678aae061a03ccdfd0062132c1f88f230ac201e47d58029254a41e203cc0791d9a059c0b58fc1022a39bc6fe84cb0062014c22484b71162025440b8f65110611bc2878fc32642470a0b5cdfd07e23c8c265803102ce043c0b58815102e21d4441846f20c641dc7d5506380a612e488d92df0a1e3f1c7e184d922a50fc60298167021e01e476691810502070c25084a5097212dc852825f1f823eac14783f1022a416c7378815014221d401180390092418a8dcc1ef018d466640d8890a2671cc48f7506f8d0e4bb2652c08900a532863b2923491b300a4837416780a602240b3482389ea28bc923845483cf15540f348058aaa12ca0b3c05300f23b340b384b9096e3f047d58823102a45e498b88d91046205443a805302ce12dc7d584b91f82128c2508ca1194a201473780a1212a042c1f9817320c603b4900832d09ea008c7e281c11e45418e6508ca5018202fc2778fc51e460c04900928906593f16014860708b12366411881522f2014c0b384b71f5612e47e080791d9a04ac8dd482380a6059c25184a100f22014737812b0142425408583f31046061c18b80d7019a008c0e192fa9047014c0b38dfd0ac22014737812b094602842df8fb7094200f4011909502e602547b2882300fe13448998fc69047014c04a8f6502ce01cc25180a10256042c84a83f3096e3eac2528ca1194a0a3c85281cb038e3c8c196860704d203b453a93090c3d16fe01885be900b014c0b384b91f8215046fe8561096e3eac03c920b1d9916fe265807a8ac301e4766814b104639ba0b3cdfd100a3eac2df8fc102ce39bc46c88b1102a45e4029812b00ea01e47668561093628ba2b0c8751186098c220806100a622248c08f230052181c34f856108b122c64118053025602547b280a11942329403f807b052a00ac0188fc71f6e135434392e90896419c01184b303961564384930900ae090c240482380a604ac03c8ecd0292055484a85571f8516fe0298dfd100a3eac0b38e6f025602547b28075014201e42a8879b02160fcc46c8823103220b42df8187062e03348c092fa8b7f46e465285bf11623edc26990e491b3014c04a8f6509a2132c7e393431f6d208e2a88053025602840b5802b00623edc225934682cf01e47668fc51f8615144118fc1241201e47668fc51f86208c7e0931f001613d40b3482380f23b340a58fc51f8615142678823102a206440f887511662364002800b0b8a4adc2cf852708a9208e02980951eca050403a826300f23b347e28fc3263e4c34006802b001600c414a91cf1f6e3f1c411918110663c8c83191989f8b3f147e0854100f23b340a5920b89ea28bc45088a520ae21dc07b800508a9482640a9179145d3f160298ca1194a) (ReplayFast.packedGroup 6 0x1f297ed23900624bf444353ed8a82045407b53eb8242170429f88a6a7d3175426f53e7891e11929a7c53f113e204c2e0931f02aa00ac9a7516790fe204c018916700f6238e28588e2a7cb070c1b2825ea7c709bc03452bd8ae24af445540a9815213b2153c2a700d94f8645293df90ee114a9eed0e700cd4f6e08f9331854e01aa022c04526614f6625b8462a68f04cc9a353d7822e228a9eac01d01854f4e0e181f6a7a3475c14653cf90920bea9e6c2d904b549562259254a797010c26b8480a527135494953c9869a10e29e3c0d10a3946be8d7810aa78b0b7c21d53c3897e4f062eb84dea77f00740fa53bd896a47729ddc4cb22cd4ee626284dea76f09c403653b58286031a9d9c4b9028a01d22b0c51d0ac2146a057c0af00454a2e36d86d71edd2dde28d874496a70e341c9838116ed2ce659c8b2314d20dcc5364b2396720ddc1be8b3a96434a2c591864d16412d065a8865316a52ce65358b3907122d0283cd0791ac53b3e3c58ecea76304f41e753afa75e2d3459f8373168d4ebe9d78b4106fe2cea9d7c37907162ce29d6c42d0ffd2e5e70c81591d112e4e5ca8b970a522e4a067d2490d7d032e06780cb00454eae92486baa753480401153a7804e01a29d2c4c500f94e8e17582f10189035e07480d6a7430aac157832ca70f04f4969c78f0b154aae304862b2629471609d858a81af04ec06b50b38c0e17fc6c448a3a0ae204c26791c4843b08744514bbb804e4b4a211c0d50045035e04685510846035c8598bbb255542ce06b854b0aa2108c88584b104be00740e18bbb25f528c613b82751e19035e2a58551084628c406b878b2166162a518c4ad07e6093c953818881af15442a584ad270e062419580d701a628c41258022a167069c39287fe977715442a584ad085a1e3c1e883cf0b160bac39983f303120cac06b80d317752ebe3038d5a975b0fdc1f9915494570f5c16081fd216528a65148bad145614a45164bad8a5a14ac5d74a29975628a429a8baca70f0c941fb8a30a70b131403f537d8062132c04045778c7e1922211c5770b1614142115341a20a114a951c71326814a2e32c864f176d474e01390eb08a930be25884a917971cfc39e86b48aff045c0354433808a120a211c1b90afe2e1c2bb85510a9e10b49b38423086212c425487f70d721cf41558bcb2516097c21985f5166e0bc417580be886706e45c3843108461fdc39e843303de30bc196809f017d43a66f98d0b11ea37a2617c2f1017d10ce0dc842d0866024c1464c2988a643a482d4bcb970e1fdc39e854d0a9612b485c851b063e036c5ddd1d3166d2e1e25884a90fd61ad22bfc577037215442a7842d26ce10c42a6854b0e7e28c42bf8b870a3218bc3a84b87837210c42bb85510a9e10b49b3873f146215fc5df828f0c4610cc2a58bbb166e1d443178bcb170e333c60b8ce120b6132c018850f102e220c23a4b87970e170c36d8c86970f2adc57b80f1170d2f2e6178c2b1852143c2e18baa977f19843a84bbb8e7e28c42bf862b0ea12ee6409905a946345548d482ef166d15fe35887f68aef06e425884a90aee1e2c3f887e70d6a15fc3a2ca310e8a2ee42958527177d2ee65dd853117951d1629987450a5a2ee2945c4ad003a006406e820ea2a3480402e4b1f963e195432c8bb4963f2c8c3298b1ea0f3143c6b4457f8e7e15342a5851b063e2cdc31a851882db201c034416182da3cd425a8f531e9615fc75885d102c241e47ab84a5093e1b5c8a8457f9e964a2c9288895254615fc26f53618cfa130c42952a382da3cd425a8f530b923d2a945c16102da3cd425b8d5b270e01aa8f1c68f10a505860b68f35096e356c25a8f530232058472a51519eba1b1436d8f5b25463c6283cc16d1e6a12d47a9853f1e9612dc6ad84c120f215c4904869d00d541e602f88a11156460c033806b00121a44429416d82da3d2a471c1490b5d1a568df80f68b0b4a2c40542a7a0fa15ba0b6c16d09863d6c2608f57098a3784252849f0dae3d743d586bb054e4df22bfc4c51bc2130c7ad84c11eae128c47180911eba1b8478c416d8afe3d5c0b6810f0b0a2254928917926fe356c25c813f02563d4c7948e550b921e042a085708b0b15fc7ab816d2736137c7a9813b0bae3ac22bfd1511ea612e42bf8d5b0276161475886950b8e41e28a8d39b0b9214fc44a889322a221d48bc93830ad611540019360a2a345e48f145918a7e1304444416d8afe3d4c9cd889522f205b475885911caa150408a8a2e8b2315fc7a9816d1d624e6c449881323ce37842c8915082db4e6c44988130b924e140a4816d1bc2437e03d859180024e022bfcf4b0afe1b5c7ae457f8972356c7a584a50946127c2bf84c50982130c25f8de11eae3d6c7a088e30bb621c48e587ab1d6205dc72a81110bae2adc04184790d7d15fe25a8f350972356c0138f4b0b221e3c794827700d2494436d86c5112a3c647ad84df0afe170c7ab457f8972356c25a8f35004e1e3c794827700d2201c409878b0afe129424f90df0f56052435d828f054e01fc6f045919e961b147ad86d71eba1b6c78c84b51e6a12e46ad84a5093e0a842c886bb0f563d5a9cfc80b24a221dc44a845509be13bc2dc858aa73b00c4238459189821a5444a85c309bd162e2c584a30b211a56013805f0882494443a937f00d2115c22a810f04c6))) (q (ReplayFast.packedGroup 6 0x1e742d0486180da21841cd54b786da4672a5ac55126f552ce050812d06060312a58c55b25ad4ad612f92b504b552be0bb8fd0a95b13049c054ab803a04129e9c30327a552a60b1928924bd529e01081f0a94b136c04354a38e620c22a3dc74101b20cb28ddc73f23754d7e84782e28f3704943cd4ecd8dee3b3297ec4cf26bd189608a862484830454120475b898e1d6a223c063088d4bb616692eca1cf04648734b5389964bf2591cb53164551c625f8fc0911b2234a14517d89b245f20c2c3370309501e08a9406a87f177ca1f54698fa251c291cc4cb247115fe13b857e946309bc51840d78bc2035a300c0290c0145d626e9174a8b7191ca3d539d89964e729f2c3e128b54e1e13f93e4977f1c945df52ab8d124aaa93dc5e1270d495e13c9256a1f30f8487c48d782ca49ea325c64b11ad4ade25c92b6a83f12e4a0f543d877251a2a14c4b723b94c563449314a4e3034487050b98d0649c260ec74121711d36391874c85cb0b9460e54118aa24952981d10508ad4b6e0668186a2b31544094858ca1fb0fac15b50d5912a41ae2eb93b8a08314fc2cf4fdda1aa1682214c0a106c610a4092937b06ca09ec258947d04be0f2412e815f00320bfc1074fd789de32b27e4c7310c2d34061318b0c99f70a849f74cc5898a4e02656c0e92501212e42586b485cb0b946764c698bda197c8204c49814250a2601c5dd0b110b9662486db191a3f2460182e5195a09d46344cad846e09dc65683032321312636d8c8d1f92300c7eb925100d2009c6628d0119f650d46244d01a236123c3698d009fb7184c2334fd7912a1b6c64684c509be175c6244fc9812a3f246464fd1825e4562172cfc9191a0b9413c8c6885d3122c23242e59f92323413e8c03004a3f4467d826305d20b947eb880f106607742fb86070bfe331468084b527cd3f5e7e48c8d04fa300c01292da9fa33f24646827d180609e46348fd1023e312604c8c489fa33f24646827d1806098c012806d101e218c1318fd104f632b27e8c2e705ca048c3c0839e9f931b6c6764fbf8fde43f209ac551026a163a1b1c12706c53ed613d8361053e09627b7c5c50a1e131c2cf4f2b8062132ca1e906a9daf188c24985ae8d9f1b3c7e44e7786a61d3a367d28b0d9e026476b4e05806205d26bfc4c527351b7e01393808d9f528c6bf805f0dbe3f4408f86cf112a224c928887f286a4e5c033826304de3ed40008009004a3dbc795936b24ae3f747ed9361088a15047df93031ced1b3e36f8fd10ba23f0436784c51ede023c70246df8dbe3814047928a8dbf131436f8fb50bae137c449881310fe461c7df8031247201ec7eb81490296152ca088e768dbf528c6bf88011e564a2c362936b1fb91b3e3678fdd0dbe137c7ed84bf26e23efaa51c095291d5286010825aa93f134c259549d815a008aa4dc4c10b7a137aa4cc4ef23a552162609484a92f14fc2b8549584de23d28cec44d2339524e25c92b7028202842a892170182163c396834705020c22a48c6db00a5523e94580528e971c943a5548da84a416a840c6872101522e221853f098e214a84bc557212d522644b93c0a90f122c231534789724d1aa42c5c709bd50260aa84cf0b8214fca04548381420432a40c4c51f8151fe27791b6a8d7138428c4a158a7e285291fc26700d921760aa923e8d7b0f843ae835b10ba1e7a35bc6bd09561ada0c2d46b030a4a8aa3ec0a102094a262258047251147ee26391fa8d671abc35984b2a6d70a849b5523b8eb21e0a692d23b1a4951ee10186a50bd551e6387865728ef0cfc39a545787c2515aa3ac0d903114bb619c86590e261f7497654738e4a28caa38c70d0cb21cd2a37c1fd044151b638c82f8a8d71c4c17b54698686519e3968308a8cb1fc41a79064a8c704f4a2e5461846e07caa2fd0f326c51e863ab87a0a117422c0fa50f5a1e61e7a208d0f508214fd60a185e8a1cf15049fa90e700d551763c7858ca8b71d743d05459a1fe01aaa2bc75d0b321e82a2ac72728a95136a2680f6882b0ce420a8220a8ab0d243a8545386921c9c184545189964be2a27c3c30b1d2186430880ca89b125403d544b90720882a24c8771115511e225844d278d51163f19064a8871c943105441842a0adaa1fc7af02de16caa1ed0d7088950ee191851aa81350242cf48b7903622daa1cc3bb087550de8b38892a22b14fc88a5435823e01aa17ec2fd047607c2a0fc145283d50ce0998074a863504c29b5319804a4c62a17c26322c51e463c88708a287154409a9142a85b0c0c0fc542b865a490c1b08258a8530d94082537b825a4deaa13c58d0b1212cc3c8878909fa4672a12c28f2335508e38491c9089e4d72a10c14509720a0c03a541f851601d2a0ec6870d7d506e1b58258a833142c243541781be067a8f4d1e90ae150562578022a827227444b5411825e4252016c02d02a201ea936d26d0b6d1e6e050929b0ab21e6ca07d3090a120302a06c0190c36120aa05c5ed0c75502645b881b00f5501e2a0814b01f10a6e1eb829aa80b043400e8258a80702940af8106a0ab0a0482a5401860607c29ffc27f21494ff602191b2a3cf04b48f353fb827210b41e853f9845607040f853f7813e039c06153f5823203da9f9d07d00d54fc626e80430c6a120a9f7c36504b946be2ad8369235d459e2659166a5f300c4409887f25f2) (q (ReplayFast.packedGroup 6 0x447cae2d5090659570e25884ed2391525e2e09496903b014c202839d103a0e82ae0d3d300a556fe26085c3220556f611f848d00ba2d3c55b80b702864f42969c14325a556ee2eb84bf220555fe277957f0d3d559e04f9566ab5f09bc08e84052b654f7608893dd2b5d56deadb825aab73113c0e28022ab6f0d9414655b58c0e17f47a555b38d320e82ad8c6c7204d56be08891cea3c7478c2b855ad8e52187aad5c8f30f3d216e42d835aab5323b419655a786860cb2ad2c87520ed568e2fb920cab430bb41779154ab3f0bfc063559da48e41daacdc4cd29855666051850891b717742a588daab2f1a1c8aa825b04fe4ab2402d1c9100956563588670ab27130c25f8f86ab2314742db558f9f5647ea0b8c08d02e1489e2ef87ab2252489a42fc2ad0552008c04f832d10be0c048eb40cf8562070c0679162ab1b1e0408d85709893049c624558b8f1e1ffaac4c3eb086d561ea7b8e60918b115c462869eab0b027c0115583880e3beaac0c6c71e9955fe3b8858aaafb05247e8512d8b824fac090912caaf7207c8e755798e5e1422abbc6c71d2555d61b38708aa0704fc18195032ae7007405f55718cfa132442940cf84fe033c8aa556f85621ae2432c865074155b63628f98a8471e143c59422a91341dc43b9488aad7053c2a285a0aad318e424355678142060aab2c09f285552e626e82b111a652e404355638786031aab0c4a5232d557e252825aa6c3018c9b04dfd8a9637f2897c281225d557622986930ad9556e4758708aab312e40a0858ea6a304ac9a854c580c65312a82c7492a9d05c60b8950501122fc2a82c1710db650743628c92a83b137439e873f056250720b8d50502e202246b24171811205c2aabc6c71df1545636a86c7205505c6a8286c71b4205c46c794eba6e2492636a8d9e82e354140b88d5520ee1b1c6d084dd006e0ac482681490d0e21cc44f887f1a8249246ce84c70b8a143c23685a30c461e7435f5249aa0a1b1c9248da0a2af007404e915682e354140b892eb8d8e368292ec4050226545c2988196a07b018c9754b9981da49720b8d50502e253ac01b82b1209a2fb4a8a817b02ee54e40e191552a664ab20b8d5051b1e05c481e8d9d0a1e0ac46a08d9d0b8a08fc26e8037209a070c8aa9533175a040491a8053030623ac20280d90bce10ec5cc52eb8a8a4baca7c503d806e0ac40e1916322aa413413f8177255905c66c784dd006e114424882b1209a555c6ce850f0386458c8aa827f01a640f401181710a3e2712aabc037056241345f68d4102f605f40bb953900ba03b419681c12a66014c21a840523422a9c4d880aaa4931b6446987ab1b4540f60e19155175a48d49248183064e40f2aaac00520ae4fb2a82c0892a094d862a09360aaa71b1476255518c0e17f4758554f8f56176c3fe554d814a008aaa5d0c50e69552617582ef03e9551e25f84c11f05551630385fd1e31550e17882eb018555062e88f94aa7f00149f6553d80524e02a9dc0e7013e03022a1c037247900d67b7850f0a8600d2950c0ed05fe4ed201ac46d08de000401a845708aa17ac38d84f3254154e611d822b065954be02b9308aa0b54bc36d8d631a7254146a69537a0ee21dc44b93c2aa0b1b6ca9082b12a6a08fca9786db1ac612fc69c80370882175c26f88931136227c41786d70d8a35bc6b684dd209a53f40a495372a0a126c33d8f6f0d761eac6b45537847e0c04076874906aa0ffc213819b1abe043c08980bf0142348aa82cbe3214e348ca6191391ad12c3e096810a858f143ca7c42bd858e0af4587410185da08fc01b950501da541408080ff24b954ce0e19532aa6b1b6ca8d54e781ce027c06e40d381a6539aa99c27f280154c613f9162aa5f0224a91552d8da63b0aa95d0a71fa154a68829076aa4f1b4c3628fa2aa4b1b4c36b8fa4aa471b6ca8ed51d2a431b146b6551f89de114a458c48d223a22c4241551d8db64dc4a8dc6d31ad54b8e88c809f0386112ca6f922125c6490e921926aa44308ec91054e9803a07c29e9c27f27a54b8e01b817d02f60cb4921822b214253a4971551986064ed2a8bc113238154560be9513856a49aaa75c4d722320ac40e1926b01a653aaa68c4d729a154461818052a2af455c07e550d8a825432a49c7ab11a5513e90b812b0972154495b944f2925543e25c91b4aa1b04542b75505a14e18c4a825433897250caa85c2b502fa4132a84c1c72481541e45093eaa9ff070ca7f5505a14e020c85055038516500242fc22d10bd5406052810ca9ff0d9413f8258a9fb18c485054fba22e1a7aa7cc14f0a8a167aa7bc28302624e2c03a54f5814204ac06054f3814204b405f423d865a490c11e54c380c6530aa41c557290553c63088708a9df4cfc25954ed87da10d2a75c2b122aa45ac0808bad030553a62f692c50c2e1cc49fc54e787e604040c154e5825651f2a71c1210b824fac86091c0a82312e4a0854e1823a066a9a9c55126a5537e01b9126a9bb0bac17781f6a9b704740918ef2a9b3520c0a354d7804e0464a6994d5a0fa01b2a69c541023215c2a68c73f0e82010c24354cf9daa048c78054cd89c2142286ec06d21ba1152a65c73f090d532608f845ca98f4c0ca4254c58982530e2a28852a983150429f8e8e81f3053c07c54bf85e20bb408554bd81a6033405f54bb9d5a046471a54b98292) (ReplayFast.packedGroup 6 0x3714b008eab0dae050c2628eb50f1e4e7aaf4c2eb05de07c243ec08f10f9574eae98f5aabbb3f440a485be90fb21f411b95fb2bb921f6aee86452bd209d49738111004e17f422b887d23064e5c36995f4abd309d404c95e91d55581e152832cabbb5774b01c2372a65577613a80992bba3ac4af281112c0652d472a5605a1fe4e5aaeec027013209d4aee96012bca580e13a82630222047cafa8e5127de0a843628f54ac033aac6e28cc51d595776aee95e5296a157c1228275022257d43628e572b9e10acaf0c6d71cb1577613a80991d560264af082452b9e10acaee55ffa0b61a949ce55fd84f64fbaafdc26325ce043c32284512be157e6832874f0e4a163aad3c2eb2b4d57de1509154abeb09dc0298f47296a393aaf9c7ab22ef0a848bb55f186064ab4a00801d038a424c06255efa6d61b4c3628f06abdb1b4c79455eb874e02faaf4c80101321b4c75855e790fe201a9f7d37b09624fbaa7ec42b25c9010602094fcabcb1a6c5dd55e388560b8aaf0c6c51d65577e8e985312205577636b8eb4abb754cc36755d98c3e19baaebc2ed05de0982aeac123022e3a32ae5c6c52b95574e3628f4a918b181c46252f18cfa4bc2219c62f252610cc35a884b0a361bfc3dc55d1899e214aae7c2a104f60b8aae6c27b1619572e36086c32059572630f8674893b127483d8572ab8f00f424255c5875a097aadec5f72b77070c13c9460ab5f1b4c029559b8e7a1adaac9c53f0ad955ce13a82771ba954ae181952aaaaf00740625547847254caaa2c2eb05da0f227afc6c510023d7aa95d573280153ce84b8e8c8b0b161403654a980d2131401888072206474c43f8174a85f42846ee542d8bee44c2a15c6d70d9d500e09d9212a76b4ae49ce53998aa2500c09d855125360284a54531789de4a02971c73b0e7a1ff2956c285285905960b2812706ca46aa944c8011bb546a6944832c8ac746a438444f980be21ec439887d222e214c8c1869f0ac601b2264c4d50c5e13e421984c904614a7e43f9238a46f17dc34f51b3902e220c91c516b847248342fb925aa143009c27a812321b925461e687290cf124de27a91d2916b052494f485faa66380a27cc4d50c5e46cc33b8433008e1d2419684c9854a1eb435b43cd8cf219dc2f6861e86b309e417142a989aa18bc84042058eee48da0b8c0270b0e1634277810f21b9040618194f2806b08fc898403382e200d40198101011a08141318a3104ea3a8c1548f110d8a3c6c9b882b10d0e55149f78bbb02223922154c5d7004e12fc9c084df1e2a22549288067022252d47244205900223d436282051e324dc478d420590023a8cadd8f1082030234019803502e21144080826304ee0814a6884d70086112c0e19163004608f49e9953318d2120c243866b25c6307211ec6c51ed908160b8810104c600cc01a8027040a175c11e84df112a21d498b423da85e564a102c033006a458caa94101806600d40b888f50d8a081401b8100840b56fc7cf8ec11f3a175c9b89547220504060b880330d8a48342fb91d309ea23d401a81010bae440c36b84bf040a112c0e193d30046028411e82b1255a486a11ec0651f463e9c7b68f990bb60474ade4205806a3e1ca498f88820305c401986c511ea00d476181011d8a4dc475d4101806605c401a802700d2494444a84bf27d21b1476394931d8903ce2bd83cc806700cc01a8f13100205c2019c035190205c407988f500663e3c0808f9081e7320463e826304ee014c18181c327a64fe491085f728562eec073809f273100ce33e8035190231f40468ebd006e05c4013805f088201a48e9920d11ea201c40684ef09f213d427985f70bf23e3c4168f8b27a6014c08e80f31f1a136c0198f7f091a1204241911d0a2e18cc11e40339d7a19f427780f31f1a21fc82b84c9006655c2079c5c52b363984050812f1fa203040a4933a80673e3c11f93d300a600dc01984db1f1e08fc0e68037190231f463d8c7f0386475c42f82a903e60c1c180919d0106093411e952b0eaa539c73088b50a1620dc237846d040a088c49b80f312a100ce26d8ebd190231f463d8c7f22d605240be817b02ee39842a388b5047611bc236800b040a00cc31180f521420d64196832f109d217e0e1885ea57f17748e251db8a321bc4270953b27ee04e41844035811a05c401a91daa4bb050ca9d52439e964dc479d52078292490a88fc5c5058d08ee29192be806b05c436d823b240e09bc8e9802727c62034416880b10ee201c44f887f0c0e317c6308c5b18ba17e4ada85fd006e13bc27a8f472b021a849b882b11e7641340a480351e92447c0bb817d02f6015c727925d00a64ed417f80592b89481e3038eaa847705c4137920d04761b6c9039556ab2f08fc2469119015a0172903c5f702e208ec36d802727c6203c4319597240e475aacbc23f2a29481e2fb93d300a60bccad7423b82e209bc11d920ca3b709bc906481d8222066211dc6db0bfa08ec6218ef7020300dc15881c3243641340809596847705c401393e3101a20b44078863108617f42fb826f0db6474c27a869923b613bc26e8ceb19ce407c40e821b047608aca958e912b8e014c202925d240e0b3a40ec06527a6014c08e881ca3b708fc8ed4035898e00d2ae3c0552a31476e9e98053023a1014158921b23b6475a88fc037223a0ac4826817d02f6))))) (q (q (q (ReplayFast.packedGroup 6 0xbac54a8b7f170a26dc1be837b1556591c5a54a9585de0bb417582f1152a2de44d28389070e2a7c5a2806f013600dc0114a9585d60dcc1bb8375167a2a544ca964780de5916a6f809a8c07145c289862d0c66180a767c82903312c3e2fb84ef08cd0da60508369161d214609088508f5f44dc3ff87fb0e921ebc1964603a11e176c76787090f4e180ab21c7310e1159060cc9041113e20a2b1fc6132245547e3648d469ecb00947b2540b8bee547a320c6412816186c0f94e7d822239f2b1ec28504720c0cb1b563b81460312b1cc4a90b1d58de062801d280158d611c86132559585eb0b880aab1710acac5563382ee520ab18c0a1161d58be2a08115040958b619f822090a31e042ba440388062142b15c6d31e0d58a692888952785589e9288895290958962249126a76f00949db5623888e2282b10d10500d12d9e2ff8b66ac3f25a40e98970ac3b034428f561b84ee09d478f56198d8a1b046cf561790ee11625b4cd7b0226351a5b3cb67161619445b453938b8a4e4aa5dc11f297558162be80c28f235814a3847898f121e42ae4c73b0e7e1bac37b95c8ac2b09ec12d50b18dea42c2b09c38b14f5584627e80a3018147b620491eca73304ec9cc560f82ce042ab06c3c10185506e31190808dbb1b7436753ed853e506a8dfc14b237e4fb2b05c68726b958269b88ef8ac0f12fc26f5601841e084c19655ed86ca0432af3d5e72471450e0a49142a7d3224c9f455e58232228aadad203256956ce02993d71d21568e35a87e30ce155ce050812502155546a9d80c505e20cb2601c54b0276300aa6ac027024653543bd918caa0b053c6e054a98962163aa17c4c31c5d4f0601394a8a7531dec2ba539f8c8619c297cc0a12483049405f40798396033403c520f90ee225c835516b875a0312883c48d0901441692888952781435692890d49d6b155c9bd4b13a20a4ee2366c6cd0d9d1be637c8508916b05542df487d84f208dcaf495bb038607c491087310c2e1bdc22786fd0bde4ad412d80a1053e4ea242fc8132bb90a96047885f054a21f401388b51626014c08e806d101621dc22b85f72b7656d2589c8b510be0a9401388f5100201a492888952b4641ac6f048b590be568c42f82a52aa1217e43e827700a609d413b82a510fa57b413b86c526d61b4c7ec484f8a464eea25ec3ef0d750a9625e916b0549180e3c287fa897b21f413b8053011e0a949b584bd04ee0a941228027109e115c43b88970c05213e1528245241d180e362906b10bd12f6152827710fa02649b58ed5061f1b1402942a5811e21f475a82a5061e12f4322802700a6047403688071016204c43b90772486376c2df930f220e3d1a187c80110fa3ad415284bd116a09140138069241a201c2fb887f2bea19cc33c862328a6180c1878f4c8c07376c9ce8f3a861f3ad48e984ef27ee009c034880d105a201c409920d0c060a94122864510fa0ae401e863300ba44740298ddb18ba317c62d80df023a134419684f5005a0f4c7a39107032e01fc2018297061e213c41d884704460bec58951078292052c7e88e4e916b009c2468f4d00a6376c79d90a116a61344996803100d23d1c7a48e4f100e155c050812f116a041a25ec801054a026475542a5854a0b7c25e4e058996136497c44bd90fa381440080271d6a1b148e984ef00d2494444a86d7273e4dc490685f7048a490433986790c62514c9fb86870542575c8dd802700d2494444a9505220e0cb43d69177097a3d7a920d371004e01a49288895290a541492087ab20d6377a920c2a10d6e45dc33084bd0ffa16e48815107804e01a49288895290a41aca1742a59c0a20040138eb50d8a474c277806924a222549cf920d0bee091443e82a5220e017433c801728a6030a883ceb51c0a474c277920d1002009c362806924a2225436b939f054a550c43e910726e2203c43185f7048a0134a82957324824fdc179945328ce579417183ff20d656cc6ea55e585b256543fc5241a3760a8c171908f248218c49ea94530ce10a8e1519606aae7013475a8e05241a200401386c523a613bc0349251112a4e7c15282450bee46ec18b9572aa0b3d146f285d70996137aa17cdd5285e377ca828de4aae71a1c58682a12a1209749ea82e307d2569a883c10f0222047406080a11c950a9612285f72376039c076804900ae25b43398679224e1a643188b55065a519415282e29c0b3ad404c920d004e181c6e28069098a474c362880722063acc43f93711c0a3aa275ac08f013221f413b805304ea09dc752957318a63154af284c5021e044408f8e4b1e4a02842a8810b020e0dac0a485d72772441c44984ef102654ec2df807b030e3c8401584d3116121f60478eb510fa568ead195baabf704b484a55f58e7e1cec33b4f5f8bae440a75acf5f10fa3ad401388f5100201a48e98de11e96494427786d7098a22547ae91031f8216e49698f52aaa30264aa8920c9ebf3ad413d887d004e200403491d3100e204c7af8ddb2bea3cec996905b1c9e0a3c9f755f584f621f4220805f055212347a6867d09a2214c27a853d1e8e4dec0a18e4f022229ba7afc87d004e01a492888951002091413d86c50dae57d47af82a12bc641ac6f24f5f804e21f43628069100e204c40082451bc63d7c7a1905b051e578aafac2a9273f41ac6f14eb590fa0264013880100d2) (q (ReplayFast.packedGroup 6 0x19ec449889f10260564af9930d0b423d0414786ab0f3a3d6c26a86baa563563c0008f5d1eae170c9c795f71ab6137c44a92512562378404793e31e314ac601892b0abef563c8c38f41011200c46f0558f9eba3d5c2e1938f230e3d04ac784dea563461c7a05255a3f64ac47b7486b814204bc281886b22d745ac09a46838aa23d747ab938f02c21b6c3628f191eb6023c6f095f31e824954341926f1e6a0a9404a8d5aabe7170c26f8fab2471575e204819eaba7155cafd55a188ca118c3979396aaa3141ca14554582924a728d5d4d92355527e2ab844b293d467e2a5919ea94b009c220805f0a825292a5fc815110257fa7aecf5d2ba55296429880718a54e5e34486189ebb3d2c9cb8f1909b21b5caf98f5ca7e305dc2d953a389b257ca890c5df22414e5e36d8f4aa71f4e3c6f084c51e954e3e9c78f4b09863d6c0b08c271e6a49bc24593f0a4df0ba49379486a71f3d0425f8f4aa67300dca5252b3842217cc31f52af829616fa941c06b101e203488b907b24834a0c34f516b828602848b59352a3b7133c28792b32775468e8ed851ea28f034423c84e90c7e01445eac21100452ce61a787230fea1d3a591c2f71092089254cc33505f528de0508b990df21c1c51b9201153202ec073832d2a7207040fa80230e5e467254cc0a10df21c1c51b9309233a451a37cc6eb0df11c1e38386f30a110df65098a2506fa288a548cb3916462a64547837515212a661c3837b15312e7e5cf91a317361f345ea51a38f961f845d14b9f8fba1f6c3e28b9ea30b0c0c0fb50e38a96472c87188709f6f112425a935c990f4ce402e4c838eba0d6a629c11900cd3136392874e989703cc65b4c4787de0fa43b74c45813203ca021c04309ae120a61cc81f01ed30de17582f101d24902619c4d923452cf60948b3c986303a4aa14c27811e00ca610c2ed05e23082611c28f2b4130860938104983f0bbc176906e981b013c0114c05806e413224ac49527192df638286f305de0bac14581f703e208fc30b4a95880a25aa098c13102cd2a4e18e831b05de0bb412c825f0d0e0ada079c6db01e51e4624d857281e703cc3c88a9515262df257ac28715e92df65c286c5183d2a4e2628b7d1526052c088906b17e722549c7889297cb43540354a9395262df486a8be500d6043c0b34a9396fa098c13b827515263084629812d02cd2f969ad8c2115260a141318c2717c304740354b7d812a2df25efc12b02cd2df65f082ed17be2df49a984c517e617449578bf3098a01ec01580012c4a33145f24be1898a2f8404a8bf316ff2dfc449948097f345e426280610ba204542a088890d1e15c25f0cab117bb2e143628c04970b0bbc17695f69707140caa14b7f9026415c8df4b7d82920bb41788bdd17be0554086855717f1059e18d831f05da0bc40828167297d0fc61f8880696f30524a414b458296066254aca95012a03ca57ac2392bd12ac613e92b6952b1e4460680f317c22a5461b8ab10da6311a577c27915252ac6122808518624d6c4039251102621fc44a8ab10d8a312a558c707063e4dc461c851d006216fc8fd81490dae4ee46228c4d0b723eda042c2ef05d6021254ac2a517c12a4e11b95e88f23023c079ca930896449c6198a9301e6321c3c885b90056010c608931f1026224c9dc4a9381e61e442f28707063e148463a8c8718660c6c17693531846060c0a7850f15ea24fc54a40f381e631d437dc44b007a449a079cb79097e03cc6418c3318223f0444d82ed05e21bea510c0372c4926461988373216e235237dc81b104a46fc2df8c2302924612079c79106360c4417582f10bb610f464b80f301be581405f40f393221e442dc8c3305da4d4c61180f318d610240898a210df605045f1819f105649442bf46fb95620dfc54c40f3863a0c6c18886fb05da0bac0a180f32aa1288618e831b06221bec17585810af655424c8caef13220c6c188843d18660bac5498a2116f92a4e5778b832c8928865c18c9705de0bac1788089004630440248a2117060bbc1788023098a00ac2048c6b0322063403d881311260baca408a93028a320a577c31b0622264421e87910b7230cc1758a9500ae112c224898d121231d46378191031a12fc26f889511264944409937f0b7e2f8c0448c10932326445a28b7f1706449c6438c3306360c7c17580371822061c0aa8aee97070bac4c74b7f80ae550a5a2c991190e1e44619831b063e0bac2778b7f19062d146118183029e24e454a8aee96ff1e442dc8c331706043c08a8b7f18452e0e643853f18660c6c177831f05d60bc42b788ab23062e0c608818702aa47c449c802b00452e0e044803717c658949cb8c6e96ff0c6c18f82ed05e252fc08284b1030e020caeb4b458afa2cf24c8c79118660bac17885db19062644b1280370092304404d84c51f82225444980bf103e204c09591bf1845264664186f30e0e0bac637850909ea2e0c4c88a95809a449a3c8ca95168a1e44379870705d60bc409f93a3017e0124b1285088f232d146418c3305de0bc404d8be3006e5894637879118ea112c0114b45968a026c5bcc0372c4a00cc6374b459866175c54a831b0622051425c8b3d168a152c2c6878f087a0a0caa24b45984630cc18d82ef063e0bac1788c870306053c4a080bf0092008a59ec551297d2a5661985d718d60c6c188843505da) (ReplayFast.packedGroup 6 0x4ee423388950c264944ad755719f123e4c25f808d1d8e3f0444a9251286a4d6c78e823f07214ff6af984892c0a37dc9fe95711f4d5816af995ed1f3635bc7c984c516761724b028f1d2c970094b0bc2752201581624486131132119a59dc0770135226659f8fa1212e39ac2a0811909de17242b7907b1132023459d55f3a8563e4aaf6cb3f1f423e4c3628fa72bb71a1c7db55afa6b63c7259fcb3f1f1256bc7d28f9326e21b147d355af8da63e4aac2c0331bed55c63628f92aa0f14fc7399506a36f3f447354b3f967e37dc26395f31f252cfe59f80891add3ac695c91b6967f3e4c59f8f271bed2cfe04685c30a1e131c763875b09be39ac44a889324a221fc237800123de019c7cd811d167e4d4a5c0c1492bd92dee8b38b4d8962514259fc3650d9d2cee9dc8df6952f09d46ad484f909e201a547d3711f4d0ad615a904c8733156c2ac9210872309dcaed438d871a0e441cc839317010e461c68b4d072e2cea1c6c38d07220e2459f48cb917e232a3dec34528cd105e1048eb088270fe43de430b882e0c2c209437b951e0dec1ca839315492a3e54b8a8f07322dea54bc38307022a5aaaac1b70869434638990d12545549e36d823caa4b00c4a8ad4851f8e4c7aa84c48b007a0172435c607000508b625a886a808308b402054e78db65452a34c6db2a4d51661559508a8571b6ca92488d82562232992c0a126492a6638f8a98a697154c9a548db82de236aa13c03929cd33ee3438cfaa5870cfca3444e981b24b0a06ac0d509d130fe0798c3ea5bb050ca13529189b24a42872d2dd21c94cfe258933ea6b317349984a2f8296173427a8541145e4e34aaa88a0a69f02849928a36a5c348e418752818c2608fc23381f90176017287fd34f2812201c9ac50b18f4a1ad27eac5510a063f4484c81a52501213e43f884e9fa7155c0a481069f9705249054fbb8b2e0c3a7d7c0310f5613647b4c6bb0d6a0a3c31192e09e4f1314af94ed1899e01844098853001e4c7a458c03d116139ce22195709bff0464268814b088e201c8f78001000a189207dc0650db603ec36e909701361a1c1508c33285503ee012859301f6396c9b58e4a9af351646bf4ca9a1fe35fa5bbc17906d6520a07dc30f01f6014c0028b77195237549b58dfe99530ac40478c050292439c131916314612dde0028001098a1894752936b0db63ada07dcb77011a014c2a0811901de00140008ca900d6201c928881320ae225407d83571af24dac90d828f274a37fe36d8de69af337546bf8052995311241318ca7013228c2653c68726d6070c8528a9324424ad415782ab0dea42c4900958496ef009c78f8b771cda150408c8027000a00049b58f6104de01ac87388070292204c82b80fb06ae486c878828f1bf201f4262805296ef009c84b8ec9023e4dac7b0826f00d6494444a86dd1bf241ac02946dd856205dc99c430f861e56bc7e9430f861e3f2cb288dff2c0a3ebc029964b1af21b74768811f20d6225404d92512c2e01aa36ec0992c9d0c3eb028faf061e47fc7e9430fac0a3ebc0298645061e16e42eb8ed10dba426409d80e90a9a54ec063945516ed1b76b0285031f5d0c3eb028faf0a060c3c08796511bfe014c6538fbb2c9635e49dc889310fe4eec28588130b7e05243228fd11ce6044476880e9018e51543a285e10db90c3eb288dff00a6592c6bc93b9112a49441878fd500ce01ac0128f2704de4dac7b44ca7ac0a3ebc25a830f1faa32a4653803d09aa122c2418481290e18d42708501166e3292b28c08f2c9f52447b45605ac9658146bc564d891600f411f861300ba45761748467093e45728adc48f22b5592e02986db012a3da2b24c14b1499591e0458032ac8b028c93f44c989121322b0bc27524ae3c9ab02c053054a1b6c7b455f7854a00caac7c7030c314e3e35a884b0ed14df620686ce8f2311942fb84630d3e13bc3c8534d89a24d32967c449007a122c011805d03c24c1a961c5a7258533ee13d8cfaa45309fc9145001a0023de43688f7ca0031b6436a9000a5634b9405f51f182464eda86bc02500d13d7686b93ba91c7128c24f937d11c64eea7abc5410b7605648ed4f53a1261cbc38185089e970e9c12f4585804e16127a0ce5d1eee05646f44f35a59e4c6278cc7dd1e312e863e287cd0f862e82794c3f7056d3c663eb8bda9d630fdca3d4e5585aa0d2cac44de19b0200c46874d5b804e356a5d7c5fd175d356eb0b806c98cf09d41378f0e8d07140ca27400380063d2a214c551025e16220b0d4c9023e47c44558001230647ba001c0031ab637840b08f4080073ca49588f5d1eae1a0c7a9949b112a49440018f350892319c8f793e318a63ac478c84291ca905867948f5d1eae1a0c7a9949b00063cd40b0930d850616d2794cf5d1eae1a0c7a9949b112a45e40018f350a7e170c79487810ae215b40878123023613bc6ad888d1ca937867ae8f57271e57cc0448de0a5633d747ab86831ea6526c449887f000247ec9588f4086d3156c1b44161912a45e40018f350d063d4c7ae8f5702c2043c93284ef290d4ac60018f3502c249be174848b007a3b3493740038d063d4c7ae8f570a7e170c9c7844127024e6c27a8003112a45e443a955d0b213d6e34984528d071a0c6f092b1184e3cd2341d2b11e6a11047ae8f570d0639542a28063271e170c26f88951112))) (q (ReplayFast.packedGroup 6 0x17f422944959e463d8c01e844b03b2357c02980891bce024c75b814f1ece03ec7b084951e3a01747b5948109e6225472d8875025618049858f0c9e4707646af80530112379c0498eb7029e3d9ca38803109e6224ca8a8e5b10260c3c09580a11fa616fa78ec1d91abe02246f3805301f63d840a78f67007a125402e823f1e1a37de0148cc4892b00f40a78f6703b2357c02980931d6e02246f380fb1ec21254285848109a60c3c636ccc518d70004a8a46a9915620bc0cc449581be07646af80530112379c262814f1ece024c75b85d101f63d84222c4f528624e6a0ecc1d900a508f628b8b771161076607d8f61004e053c7b381d901f63d84013814f1ece023475b85d1023e125207dc14f1ece08f46f380611bee22544499251102621fc02984c5088a024c6af8c6b1ec6110c82d8f27273a0c3c84b8e5b0a82314c42980fb0d523db2635c4451bee225492880931abe03a40298893102608f46f3848b2a1231b4033806b18d60004012826309de4e94786948708ce0a3c0f1955e98db11140a78f670126357c074810f0232396c65680a10a0e4b3c05f4c6b829e3d9c6fb8895088a024c6af80530b9208f46f384c522f22fcc2b781490a7a150494d8e5a888b37dc4498813047a379c02984c5029e3d9c44a881f1d6e46fc72d809b096e21fc2248c6d18d6223428384ff1e3a122c2478f631ed600c491c8445061e4cbc7b64f1d847a026c6fb88931026379c02984c5029e3d9c44a881f1d6e46fc72d887f119204ac44684ff014212dc2248c6d18d6460497492110d8a56849378f6d1ec6419c9704df7847a379c029814f1afe3d9a11ec14f1ece023475b80530ba208f47b184bf1bee137a763d48b1cd71a3ca4b4df780a608f47b18443029e3d9c0448d5f011a3adc01b8449112a224c92891ef286a0094786826322c6070c7b6802326c2028472d423d80a608f49b89526942f150492294d28d9b172c3bb94d283bf1ddc8c641d9998a379a0a7c14f2a4e014a0a7c14f1abe07647b084b918da31ac0ef8f630d9a4f64464850109f632942a7921124fe49ba366c1d91ec2077c7b18053091208f63698f6a83bf077c1878053029e357c04980891d6e54946f341df83b23d84224814f1abe12e40ef960b1ed9077e0ef80530bb61b320efc14f1abe07647b081410a06484c2a58449097205048ef85030b1255642ed937720bd0766029814f1abe024c0448de703b2152c0ef8f6309a608f42ed928a847b050425c844b096631b463586ab0a0a13f4652823c83bf152c75b906b1126204c95785bf1cb605240a0909483b3053c6af80930112379c50b8eb7061e055402985c703be11042f3906b0f7e545444a88930002002c40f88751026227c22a807f09de513c72d8545298616840ec80fc942f053c6af80931d6e02246f3830f02aa014c2e381df20d6545444a8893000221d444f845509de4d1c72d818129f22bdc2938057142d053e0a7805283bf13140198de6829f053c7b0806503be329e019809a83bf077c7b1814f1ec203a401e88010da63c347b5848d23e5077e0a78e6b011a379c0ef8f27061d077e6f380e9027658447b08c6b212e17744008f0d2782098c0e181df2212549c2508ca6829f019422484b52236140c245848f00ae3d8c7b59269097e396c7638eb70136175c08884df029e2254449830f24a221fc2a584db00ce00042228df69d8f467c1878f27011a379a735c065013600cc7b04df7a2de3db26b7c4cf21fd2fe601884cb1ed1004e262814b0c4a01ec0098bf91029326e0aa934c993313144398877102621fc44b85bf2776165c26f4c978542488a3dec1eb0f79081e10380228e1f1c3c329873491e74c0460e851909ce04323d1c6a70f8a0f9439a88f30f4532566f381011b79125627a849527012a5e3038a9696ff082415b4b3f8ba23c8c7e046ab894a4d0a0efc26304ee56d463684a50d124cfa0ecc6ab0d79001e0ef800703b12cbe3b692b4965b181c2ff8ff6858f48e495c9076829f15140a784c7058e4954457800b2af52c1e2d39300918745e4461924095db13d49f08574951f41dc4628879093645c2462c029118923ee57686a7160d233638186ef0a11226e3278b2e913305540a58e9a90ab196432686531659201633190d28dd31a8c374447d983a008c23e80db0a3d1ba63cf86e3119a23ea2fcc1d300050e461c88f9289e713145bf439189e63df41c886e90bf22322374c39109e63df425b8449167e3e8464b8c9b28561b14307848f1f4e4f6426c84ff100a48422fcc48f2855151e09f930c89e756141c884c511323e6c0498ec720d6225444988751026151c2df807b1f12000427984570d9e507c86d45478292052c8db44f3888213141c8806111323e6c59f8fa10972024c763906b1126134c2a5844b096619ec4298813005a226c417889510ea175c64c8c9508aa115c277871b09e6513c735814b0226151c2fc807b00fe066c0cc86e9005e0cec1eb885491332a3c44c8ec6951f13141c88b3f1f42520444a8893103e204c8df8e6b0aae482c0a490de9133024c1c8484f91de4944427957087233e4c44c8f7d1ade00cc6fb86d310023e9478e823f07224f043628a8f1f1156be2df8fc72c0d55c644a9606a7fb05a40b7953891334ff46b795ed1f3657ccab88df71f2622640c5809a91333b1c24785c91132) (q (ReplayFast.packedGroup 6 0x19e435d854d011212b4a4e8a9b048650341af8b970a1e2ad254dc35f1e0622647164a838b162a7c56a87bd14c71d74531422383d602ec1a385b90b163df495b946703ca2b320f5c25112ae0fb41e9918d1ec608bc05d834703d61cb405b9467039a1e5c3cc87bf0fe61fc43aa805514c62a741118a4914fe2b245628a5b28ae07f419f82c30cb2512c47c4a6395aa2a0c5608ad114ba1c4435395ab14b31964a3b422383d61cb405b834728ce1e5c3f887f312ae1efc0e6825107da46347b1822f01762a7402a8a590a5e29445718a8914c6515c0fe82c311f220e41114a59a31a015c7b441eb85aa07ac523c1b1087507ae128895707da02dc0f5835f80ae291a0abc1fd0e6e0cfca3b88dd10ae43cc426835f02ae1e820f5cf6304a20bac4ab8325225202dc0f5822f231a02b43df8a9b068e015402b804915a6082c89780b7068e0c24a2986f10e162afc52c85930b3616642f28243159529669f288f911c22964a3b8aba9537015c54d41eb8c8a0d1c05b825105aa51540f594a30492015c32b41eb8c8a51544ab8325016e0d1c05d82511ec608bc692913303d6079492280510cad349605b864528aa02b4128834700ea128402a80570092082c32b4bb3816e2eca5e8c5c10b7a3af22bbc6450aed195e32b8ab8976708bc4ab876187da51f2128c95707da08bc087947d04a11bae3758bb284a31d8416a81b508761fcc087918d045e02ec5e88d25094a01d469284af00920944a4e4d25845e463412e834705aa3d8c8c68761036a10ec3f987f52266349402a80571ed934961a391330176043c5e086bb00ae015433c8b1f1a4a3eac089949101f53eae74f86c51d21349678386c51ded2f460878d2515ba44fa5e0c49f2c711d86087895707da463411780bb068e06c4a3e87611a4a162c35591a09753170c8924ba7974e159c2b58bb0974f2e9c2b48ba8977b2ef42b3856917812ef65de856b17a11d860878761045e0b540d8843b231a3d8c9208fab00e949061409240a48b0c1c05682eb293a56e425684af288e3d9a920d4530fed1d861a394672a1e0d1ca33872d045e1e643b0922a9edb2c7c33c8f6ca3e703ec091811b1a452c96592856b165546de24f84a30b65468689e946692af0b544ab518d85aa0d1c1f58f228347068c1f68182a2e3068c5a05109853a071ca0a8260a1ff011c26a95689547384c1528d1c953b2a74551852f153d437e0478f6b1a313f4e8ca94a29f57129412e4fa7823a045c71d4f7d894212b42c442d580ae0b5256ec4a529510b5616a822f01763df439687270e622b7405b8fab26a63f4c86f82df05c219e47d38002a1bf162c0da8b69048a19e286dd1a100a53f4e16f92b69f573df43988add016e02b439382d5045e06c417082df05b219e40018fa71eda042c258825c9f4f296455c81d114dd3e9624f84829f43571c24084d50c353e6e3a78f93a8ca1fd42c54b699f262da46984f939f2639d408e8e429f27045c0888ed29f131de49264ab7ab861aea559cab3157a159455b4f6d9eda3b4c73a81151f993db67b68e4302363bfa7bec34706122b761178adc9edb04840898e969ed3191405d8b1f164217b430b844908c62f5c24f84a51ec61aec31e42d5845e0b5456ec2d905be4652530cadd0cb219345304add94c6193c56e4b4187da2d027b3c4ed0ede1c227b1c73d07de569a5dbc0ad2b725274225863e976b0fac39f82152b4d2d06794817e88f717b45eb847b0c7d1bae3238653176d19562fb86530ca9195e52c865715750b561a383090dde1baca2994a30c8a08bc16a95a71682098c1708855192e18f25d9cbb50c9a2eca5a0c34728a6528c7b182db00b62d027b1c3ef068e0c2437794532946191442a863f0c7a13548bb42d5868e02b4a2994a3045e0b541038bd710a93ca6b07810487072b64550838314e92f5e1088f6685ab00842578bd705aa09825ebc855042a2b4e257889b8042098232ac9610caa27ea117c34707d22b4ca51830928a61bacad381c7045e255c14e889b095e2cc616f825a9137071c056949d040e085c42ac8551662226c5eb4957868e3c8a117c3e915a60d1c18486eb2b4e071c4ab822f1e4706c421a4957868e0bac2258045293908be1f4834715a60c2437595a70dda071c14e93670de202dca1e945301760bac9e38f690b26425c2ab93c9045e480404a949d089212842578f231e52163c6198f630ad63db44ee87ed12ad3d8e7b18d851f5a047476e4f6d8ad615a44eb4f69ab4e071c04c8f689ed70a947074f69816e0d1c1759201011e52740c384ad21293d9e10b949c951f04841398781151d3d8e15289819b521b146cd497f8d8a40d24abc70d130214944ab89e11ec625fa4c0c9ef130225647b1c33f0f453ca64ef89ed0a4a281a791c92b125214944984ad387d203a41a381c3086a2b4c16c926095a712bc566c0492939294e13b8781250529363c08ad29497292c5268acb0b362b52526c5990b2e2b32525ca4d149616545294f1d8eca1e62786c76526cd3b3e75b8f7b0d8a3dca75bc6db1cb71b1c7f84a7194e629ec2b28a7084174cd4a5142078416081a6f3c20901063ca26afcfab2775180629593ba892b052c4518ece83b305542e0853f23b5053e012910081f7053c7b380fb1ec207646af80930112014c75b8de71e463d8c24a848d29023dac44a84f510ea) (ReplayFast.packedGroup 6 0x119c0ab80ad05ce013c1da83b707460d1c6c280750942129465e80490e350b9e02a805702ae195c0d8870300ca013c1da83b7068e0bac173841905b218f458f93ef05aa29ba173c05708ce055c18180ad0cae06c4381804f076a0edc1d1834705d629bc3b0832910aa57241828065076e0e8c1758ca70c920b9a42ac157060a02b403283b707460d1c1758cf905aa1926a3e885507da0f7a194c2eb068e055c1d183b7076a015c38186570606119c0d88a6f0ec2019402783290c92255c21e83ed28fa23d4173495780ae195c0ab83b5083a569c4b68bd68ec32c7c08c811f036201946538ee11c761d8431e465783621c0c02b8157076a0edc1d183471496255c056830308ce015432b826f04ea000c52b86752b92319c7518bb504264dfc9f795a7101a392420e907b0a8208141c84a5785d6106431e91310005255e0278157015a0c0c03283b5074609d44ab4a4b80ca013c0ab83b50746295c13a80ad0606255e4ab8c631495295e0d8804f02ae0ed41db83a3015a0c0c52b947d2c6245c4258808304b9295e13a94ba92af255c78a4a4b883215a2523d4fd02ad1c0e393805702ae0d1ca2a874f083a1fac02a804904a219ca2b4c2132b4d15960568212845f2ef411742138e06071c109825887a729c42b283d316c915962b5856916ad1536523854d0ad2159452d4a47964e2cac2b38a6492af09bc1348d5690ab58c41b492d68e07071c2f9d41504bd15365928a5c87a7159c5af438382962fca194c73f190a2fd4631826716cd09460ab8305015a0e8c1dc82eb0e7e569c1088251282a1dbc8ce8bd684a312b4011404f82ae0edc1d183b9068e0bac1c180bb15ba094402784ad0a9a153c2a58243212202b41828f9b0652107431e805b00a219c48dd80230be60f4a31ec67920a219ba194c383036a013c2a585e6809f055c1d1963102ae0ee41c181b501760edc2c784a117822b741da83a3068e18f42ed80ad0652452c381804f0e351c0e1a38383036a18f42ed870306530fb4194817e8e07055c1a383830c7a02b42ed92e5077202ec1db858f094209441da8bc115ba0e8c8a587030cea014438dc25d041f0fac107470382ae0ed41d18bb504b918f60ab83b9070606d405d83b704a22f0456e85e70fda10743fa847b0e7e46ec02d866e88f7055c18280ad07460ee41a382eb07be22c4b0e8f6684a3055c1da80bb07720edc56e83a327120942194c08f087909461a3815707720edc1c181b501760ca43a0944707460ed456e847b0c7a58742f3803d083a094231ec1b50bb618f223dc34702ae0ca43a083a305d61064ad3920122110ca60ab83b9076e0e0c05d8bc1074611ec39e885509460ca4047870322e216da194c34702ae0e0c0da80bb076a4ecc39d8329064a1cfc9de843d0bb61c6a42ac34702ae0ee41c180bb076e0ed49d9847b0e760ca439f93bd0b1e152c381871b8606092442a8c8b000633fc6758cc31802099cadf4703836a10ac2f3447b82ae0e8c1c181b508f60fbc1a387ed087a0bac90091091ec511ee0ab830508f518f623b843c88f7055c1dc83b701762b741da83a3068e0bac1e983df08ef0fac12e43df889e0bacad392010392008a1e9cb371ecd0e0e0ab83b7077202ec2c5435d8136012404342d5a17a0b54698811f1c850b5616a90bc85cf39f476e42d5822a04646a34251841e0972117cad91586159456741e987be0d720abc34705aa055c1908f2283c30e1491d415782ae1914a2a8157016e02b412882d503d219141a38249009e016c0f081eb924e008a0f4c157016e09448c680bb068e07ac39881e9294507ae12881eb016e055c5308645231a0b54117834705ce0c24377917b0c790b9e12880b702ae2c7c53082e702ae19140568957064a46347b1822f0176014418382eb248a56e401092b30c36451c23b8ab685cf02ec8c68251016e055c396834728ce07a4173864503c2013c02d8bb70dd50b9e05d918d04a202dc0ab872d068e519c0f48057163d07a63228f6303d207b4530909d0bda18f485d844b09aa1aec5db84a508f6118a0abc34702ae1cb417387f10e9d0b9e16a8157070607ac05b825112ae0fb41e98325231a3d8c11782eb0e061efc894871b05ce49ac04d471b8176015c02480550e36026c99c8c0524d6021c6bb9213224a4092521c6a726e91c6e54f8a6315a91c0e16a8a46870706d4111c7f30875055e1118f6302ae0b5407487f708750b9e2c9961d1495088e1c18957064a3d8c11780bb28a60794024924482af0d1c1c19133016e09444ab83ed07a646347b182d5045e02ec0da843b0f7e1fd4541815714fe290c5468a89150a1c6c02a8a5728ee237487987a126c6164c2cd86a10d462a0454382432c3a1c0c23c86790c79055e1a380bb07a644cc5418a9b1542293c56d8ac315ae088c0ab8a5f00b62ae20abc75905ce055a54dc34701760f4c899869915072a945728a8b158e2b64570875d0e361a9c3cf88f911c251dc38bca6500b62af21c1c0b704a20e0c34c869b14f50e0e05b8251231a0b54117838301f60d1c7e98a85057e29d21c1c0b704a2463411783471fa60e0a1afc66728a9088e388871715c107ae05b81b103d60b5405d843b1f260d1c0f5918d04a22ecc25c82d508761efc95b9133044602ec4ab83ed07a63d8c1178a830bb61fcc02b8add1782163c02a8049163e)))) (q (q (ReplayFast.packedGroup 6 0x1c14379831b05de0c7c17682eb050e0a2430f8c5d0c0e04c4615856b0116096460b817f02962bc416b81cf15cd15ae0428289187e2ac409f8cdb022a29d2098d647026109f6042856b012e15ac1438085011609f2143c2f1010a1c14379828715ea185ca6e427d88ee3174139860705e21c14379861f187e15ac042831b063e305c5ef817f1856052c13e8aea8ad711dc2a6c085054a2fb223bcc45010910760428095010a11dc152841d0d8a2fb223bc2f1010a0264625441d810a2e140428c4519dd0f8604c808485e3021409bcc450a9a04dc04782f119b6017c012841d185604642a08b850df633bc667827507c1107660b82f119b60bb461b86fb187e333c8f78807102610742df8b7919c10bc622482ef05d60bc488d85031706031402880aa883b204c20e931e87c339cc96543dd8a7e16f495e435d900e4d6a09bc13717da1c0437982ef05da0bac13e825905b20b5c8b68c5d1562151c3cc856b00a504de5ee809701e5021663e80850da63222042c2ef06ba313c175823f03e2098c0428c6f2a9217dc63e80f318620f84277810f026e356c5f1435d8be611dc5108c110cae2f8c01283dd04c60bbc1768069100e204c8aa86fb051e0d7223bc65717c600941ee826318de192423b880a8caf31f404980f28be717cc63e464980d22f8a2f9c6c5191d17c65d08f19174915ae13993ae87bb31f436283dd191d159636b83908a9b2bbc62e447b8b82410223bc87720ed116641e88e728ed1076015962487c30bac178907287bf0cdc86843dd983e2a4a1e9cc27144232da1aed05b18e9084e2d583fb01b21ee437f852082af122494984a50d0a118c23284e1242103261f180c91099013e074804e80b73b045e88ebe809f02b402d8157009e15341da83a307721fdc1098f6284a3009c8758458809f055c181804e83f71dbc8ce404f868e013c05680bb00aa15343988157076a0edc1d182eb03f6106412880570cee57d4ad382e724022f52128c15707460edc1a3804f015a0ed4398854d00aa02ec0fd825100a20d742f8861886bb0ed41d185f284a310643988251007603bc30c85ed0be20862128c73104a2569a0fdc43d07da0fac17381fb272e11da0fdc1fb00a2123c01185f10c3d07ee33b85ed07a6187c231849f06b9016e02a805b036a02ec027873102ae0edc1dc830303f601442f485e715ba2f042a5936f0c3e113c2f8949c84a31bdcafa861883f7055c0da805b009e1cc42a683030bd2446c0d1c3cd087d03be1f582d90879016e05d854d02ae0ed41d187bf0fda09441ee805b0ad60154077873f0d3a2c245b08b5d16862d6c96183e10d46517c46e40ef80aa09441ee805b0ad61fb40ab841d0f7e02ec2a683b50746569c0fd869d16122d845ae8b4325860cfc32c875707c2237447290f310761e7c363822680b71fb40ab841d0f7e02ec1d183b906e20d1c175805b17162f1c0778b2720a22f0c35186bc81df055c1b883b901761efc1ee805b07462e2c3f68bc707be20d42a68bc5076a2d7c20e82c9067e196411381fb03fe569c39f8bc280b71fb40ab87bf0a9a0ed41d183b901de2d1c5c78b9100b6068c58b405b82ae0ee41d180ef00b62e22077c7ed02ae10742a683b901de2f6c23d95a70e8214945e7447b82ae0ed41d1856481df0f743f68157083a1efc1b880ef11ba1af42a6815707721a9c351864908f62dd45da8bd88c93055c1dc83470c920154599464985d62ed48288b1081df215c87980ee87bb055c1dc83a3076e0ed42a687bf0fda19241ee8a7914f629f4386875907c2195c46e90f30f3e443c3518a67176a29da32bca7914b2295402d8a6e87bb055c1b883b907460edc1da87bf0fda192434e8ae507ba237432b871687bb1d741f0885721e60f743cf8a8b0d462ed456f465782ae1efc05d854d076e0ee4570847b158d1926535869d15490f761ee835a83470b2432c833f08f62374472883f1076068c5b58bb5171a15a60ff822683470b2435381fd07ca0a62077c15707720dc41f0875d03d243e49f2879f01de164c0d188fb176a1a8c582447b8e2229621efc75d10ae43cc0f490f927ca2bec077859303450946128815706061fb420e80bb009e1cc42ed83df0dee18648ff861e87bf055c1dc83b717822b7418180ad009e1cc41a382eb07be2cdc23d861884a3055c18180ad0fda10742a6804f0e620d1c02b80550092094433b8b2119f20f7c30c454d82ae02b439d83b50746153497243d38b6a187a194c3ef0f710b9e224844f0c3d08be1f787eb0879013e05d804e841f0454b24404f82ae0edc10780570772013c5d38ab2809f06c40ab804f076a0edc1178075093e128c17383a3015a02242f29171229615a2173c41d0bd108be107805702ae0c0c173804f076a0edc1dc834705d60154194822f0c9208bc215841d0fea2c7c31e8d6b000609a45aa8b590ad629d2194c34702ae0c0c02a820f00ae119c173804f076a0edc1dc82eb0652354485983d30c9210743fa863c8c9306c42f4454d883a15a2194c15706060b9c1948bae87a70f4c0e8854c865301540d88057194e291c33c420f85ce013c0ab820f08560254324420f82ae0e8c1db83b5009e015c19480ad184e012402a81b108ce0c0c1a3809b00ea127c25084a5293a071c12e81cb176a083c241873b2b9215dc67c46499b561b5c6cd432980ae) (q (ReplayFast.packedGroup 6 0x132c5f18d8d01223b945da84ad003e09fc79c8025265a4c8c5c08e82986f11245f18d8d01223b9425784a1094e043c08891af1d0530c6409887f2bfd3046326864f12c1190e1068642976b2f8c224844b182230c41c88bb51b322f6e1528fe8976b2f6c6088be304c62a2461883910d9e11245da8d8d1c2604745f24bb581222f8c2578449094e0a9468e86c51b6e51444498bb527712a265f180910892112c6a58ef11dca4f045444c1197b62f7e0478bde97b72f8c6d184491fe630445ed8c3197c6024460fc2b9013530462248ff3006611247f98be3054a368a5f1c091095a007c5f18efb19ee33d404a8391182201bc14186cf08761014492811302423a54811810b289e1414a5b4c11894201d409f809507222f8c0488efb0d9e10ec202826d12d530061d9825e97eb257432c89fa97c71b6c04a839097bb26f4486852d13692ee6901919c95470b244b54455a8a2224a048c09101322f7a048c0910126368a048c091054a2f72048caa301220e445ee8be3004e11548e98873057e2ee25f1cbdd01222a8c5f1884f021e03a400f9284909f213c9bf4be395462f745f1810f02764c3c8114be381d20e445ee801f018202fc27791d316c2099c1818f4e9547112c5ef900c812302440468e26812301942248bdf01222a8a5efc6db07212f765ee839108921b6c7f94bdd889611247f48ff3095e129c04b80911b1a384c5ee8f390d8a09d486b900328a2201a5eec4491fe64dac362900284530cfc1144bdb854a0e425ecc44b089212425ebd49520352f564e485230a622f464e29447121d2f3e2278449089a332c6668788978f14ac294891a93bb275c4ee8bc5889a112c29a852912224f1c4ea4bc38e52185a5e0c449089a007c074940e96d70044006905710262daa5dec4db23612ede8bf935e976b2ecc2eb8ee5054a352a5d9cda3054a3fca0f2c1e500452d761758b5d2aea082a5d3c03d007214725d2c31721dd2e5e01e91069303309c2dc85df1b36345426289811b4a1b146d4937109b21eac6c880312b5e581c0a48bf9112612c443f926c971b1b146d44981930234546a1937117192e462f48b74971f136490c4b8d96a636425c5c00304ea09cc6bd4a6994d2584c5364b89894a56825c2c01f020e0ebc0864b838b0e02f42c64b79818e566405f4b75a86e4ee25b5c14b28992d9e28d949f0a392d9626c86b496c309dc3674b5f9ed637ca5aec44f24952a960618aa528a52d6e157868704c2096c1b0828c96b3197c24f93e696af12fc29b941309bd2d562449292969b1d7c39087e30f292d1e19e870f162f432458b4b4387d60b6459bc1b1231d0bf60e1827f05f92cce75f85c91d792cb6910801d173108a6aa58228962b00e4aa64b098aae136c9f8488ba7be222a424c33f066e2c5217bc719039e0bdc4248b0896571fd473b4b27908e0bea592c7d7059a103a371c6470dc5192607f83f30c911ef61e187bc85b70d2c16d843696430d2c16d8434962f0f5c2074b118cb2073c0c248cb86860ed421a46e38d4a516c46586e296130aeca374b058a96163201fc03f010d0cd619a946c920324fc4a2852d12012bee00e915495eb0d3c6264af183624182577c01f017d2b961a183b5086d0396072804e842b1cfc10a832c95c71b6c69c4ae1a1ee53b256fc6b5042a1aea56ec02504e201a256dc1e723f12b66959863f089e008a56bc3d703fa0ce499b4ad58ba64ea2569cb2d1e6121ae2fe886a95a30dfc5344acf85425852566ceb1247111a68ef909908d2499a564c02727c52b1e181827f27f52b162f0945c958706e43a8808d2215153e25a948709f61404174803d091612a42a7847f0df63b343844ac1a1061d2c9de4abf885a448255dc4b5091e4f9c23186090c1e13ec59b87890b19003e409867d10a6003c8344ab984fe458255bcb3729dd11fe3a0873f08fd2ad659b84fb23924dba559c3170626061a552d60d01812a8625a850322d52a761f582609513372c36d8dc700422a24683929915371b146e84a8d8db6371a545c3ab04bd2a2622482a51b912a1e257844f089a129c308865d21621c22542c72b0a112a0e3e889bc8097012c52b904a950307f4161962c8d5b080c35685ea94ff152ca314a77898a01ec7e3948094e314fc38b4a67898a33149cd800120c5299625b926e94b713644398b4d14b5298e01e848d00b9298613480fa94bf1fac3db4a5d9872205252dc87310ee459c44b85b92c0d295ea99809f2a711a2e34583672451292e0518143060613f40624a4786c20ada4abc13f230105b6013816c8c73011c31c848282db51440b6483f907e38dc36d8e3c91f71724880485588561fe241fc83f0da638f2426c68728a120fe71e8e43011e36e404a8d1f098a0a9471d9257091e38d488d802504ea38fc36291011c8a1b5c2de82a10d0e391c6198e408f7308fca9946978a8204642e4805f0886137c44a925122f22224035869729a51da66628dc68ec3009c08c854127191c6e3698dce8e2f0184ae843a987d21fcc1d484388e0b0d3c3fa8c4c8e070fbc3b4465787ee4aa2211c7251ced081e103805c81b7036c211456189c21582324c3b3194117ce06080c30606051a2b5c49b0b764e0a2a6c4c50986346a23bc57d0a110f862bd8508850f19f4268889084fb1c644c8413188ee153423b827d00a60f8461f82f1010a) (ReplayFast.packedGroup 6 0x26dc3e587db138226f43908b4d215215720fbc4bd00420ecc2c7874d078a0f1c0fb458f8b1e1d3607283b301222a0c3a692e519a91d3601088d12115163e0e884bd01ca02442c089b70f961f6c4e08b4d13790ece0e884bd01ca02441d9858f0b021ca43ca89b70ebe19b63e589c08b1f0394048844f08922a0c3918c4f0c2d0ece25e83b3078e0a1407280910892313c80043b3897a039425783b30b1e0eac914458f812200840f8874d15050ece25783b32451074625e858f095e03940e887d3137d0746072809108922f7c0e8843f13721ddc56941d1889202445ef8be31f12039466687d9137219b44a981d303a225aa336c66d136125ae4b583c113192f7e048877101ca2a0c04884491f121dc4257802117be2a2e1e08a8a97bf0394224802119aa40041428bdf03ed33560488021189e26c433681f48b1f248c2c74ccd81221dc4600c0e515052f8e3bb8f30954b11342258be292471f5c048458f895e163c25e87d38f2e1c761e380211801163e2c78b750121163e25e858f0fa624d438e83c128a51c7649a899d0662248c4ce87d913fa1c74048896303a62a941a9875313a20bec3308845140632f645d86c30c952a96224844d154a312e3928508954b007c55247d9889e11243ec4935889e112449a87231896185a49ac02125ca07d4491d08913a11f4e2c789790fa6248c497c69b13f9248e010874d25ca07c23e9c44f08921f4c3ecc7230c3d1f4e2c789fd0d3625e22c7c4bd095e00843cb87210f261d942aec3c704bd12f60728091124a12f42ae89310b1e1f643e78933126a1c843af87928b1f163c491855d25ca24c22c7c92f003e0bcc05f855d1262039449280911f7e1f5c499455d897a039449280910fa61f7c3e48933125e24d49b4872b125214cc47f85e9036624ba25ec0e5124a024425e87dd126112f60728925012212f43f0892e897b039449284bd1f7e23fc2bd8929095a1284226844b2bf20c5c28e8527125512f604884ad0942007c499858f0fa624c421192b081cb15740d58ccd0aba0244224801f197a12f466b834301ca4bec9b58436999b157466684af00423d2c66a8cd78aba007c8394cd5895e00846444ccd876a0eec1de8ccb8122007c05f80c5036a108c5d9455d8aba0b7c66543b9877241fa25ec4af094e0fac25e4ccb8122112465e855d198b00845864cbd8dae1b0c7f84a9d8d3225c22aec01f087632f4a1c83b5074a2a742ae843c953b12bc0108a9c997b12bc0108cbd087a0fac12d4cbd88760d0c1a684af0042007caf5825e994325e43e88976991f12bca504bf58da21b5c7f746558caa2fd2644c3a304bd31f6541809098eb03c47364c63ac3e073c0e88996989f26c43338a829897199c4e84c47803e030a622c52513c930e6854825e986f0d4483243e18e560f82203c4071ec210347644407880e102475c4c0b8a5a240a604c9630fa225825f1c5a50a31194e500865313f12f8639e875f23392f7e01088d10e9a07c25edc9870fa226225ebc9cf0cb225525e7cbcb19912ed625784ad069e311c21c4bb3976627cc3e889f497671f543ed8a06972327243ea89d0970b26543e7899e95072dd454189be96eb1f743eb8a06952b1f744f943f3931e0f7c4e7417182aa4c8a09ac11f1d8d02460b88be30122113c224844b026a36647788fe9152a0e441f9837116ea3d14133860712e210fc30f86450e621c8c4b483df12ed2dd6225813517c6366454a839108923fa45eb844b026a05c45f18d9901223bc454a83f300422d8611f9400952b112c09a8be31b3211245ed43f396c20e440b88091152a1b3a09acbe308922dd409a8bb3072104d609a83f302e2007c137896d23a6015c2778905018614cc972897696eb0fcc09a8171097e2dd41c8826f12da577c02b890496eb04d415283f2826b11241f98091095a129c7728ff3097e175c26f8895112649444098135011e384c5a985bf255e3ffc0a48e8316ea3f442f441358122112477281710042006c00f844b07224c6479c8b85280204d411f849113924fd40f54b858d9e2d845f04a9588762a525c0c9cf0a522712544c90f0a6a273a1f9cbe307e634d42248bdf1b190fce5f180911a962a241f98d1d1b46175c5f18da32afa56ba1f9ca8917c6302c6048091095e12b425084a726a652bc7e8812f07e6179c96e90e495132f8c2248d8d170a2f8c0488d4b1b56173425684a716a636c45c88da282e305c45f18a891b5602446a585cd170213d42258d99176a1124226801f0bd22f3c4eb89c91a6a1424096952e95132ed40a18be302e22a2469a844b1b322e045efc091179f352c6d193c31126204c9578b85984e3472544cbb5089e11345f18171181630243c484ad094216342dc844b1b3202445c281490bce368c54495af1a3905c60b88c2717012a260bb8b8482e32e045da8263095a1284227844d08962f3c66a8cd71c3a40342628a89202a1e2488185b902e12a262258bcf1c3a4034544826317024e9c928889529012f3e5e78b81176a09fc4008de4979f2a241318b81274e201c4098027176a4cb42df8149170a09fc4008e58970b12b45c24a8984c602445e78a891df52f3eafb8b81976a04d42248bcf1702384a5e7c44917be3fca09ac44917c6363466680911dca332c250811f022230dc7fd8e83233a2f3c28281349703112c2248fe90062))) (q (ReplayFast.packedGroup 6 0x2384436890d061a26ac49ac227218a4b0a486c33912190c3619c830d03fe2c941bc89a8924726f44dd88cf867e4b0c0ff88ce91c3238441c92c3044e07fc500490d87aa0de459248bd8cb6226e34c89ca908b0f541bc840e906f253c1c5895283f70fbc0fd41a58b720692402c52f17891f260888b6a8e3f04f456242f98e3e0be23e3c65915011bb62ed8a7e8c7300f47d045af8f9a3c622bec4c7223d0ace16b8de680830acc020443989aa18e2219c13118dd06be3b881ae883f132c7d7441b8b8259021dbc4d508650e9e252933e869b57d46bb4333891e4a02194c115145d0bde2ed90e285472cf49cc422f807a565a0e7c44f089620120d7c0910fa20e9c04884bd045e0a8c1f781af039e2f6c194843d062a0d2c17b844f08961914608863f14010ca60e783a703d312bc0108b30839f0e9c16c822f074e024425e82a307de06bc21e834313361c64225844f208a28041a58c0903fe0d3448d8c11065e10ec1b88ba5003e2c8c0e78ca128720e9449889ab0eb20cd4422885703d225140418b4085ef08bc1d38091097a0a8c1f781af087a0d0c4cd834d12360d2c604832f08760dc416181fd044e20dc423833485471f44504422f874e0d3c39d81af097a08bc5da843906360fbc8ce872305ed08be1d3834f035e12f4257802105462f64333874f0dda0bdc1f7822f159e297a0eacc6312ba253c0ea894a85ef1a644ff42a3897a274c0d783a705460dc41a7822f05c20d3c00d805d16564b9484380ef05be1c8c3228699130625744b8899706660bda151c091172203940d783a7069e024425e87c7045e0ae409883ef0e7612bc256844d094e112c1db908d278e1d3c33086ed06521edc2d786b9019a0a8a1dbc3a7069e31340d78091097a1f1c1f78439003e106c20f83b70181107e3ea899488370bcc62343a798fa0ecc4d88bd90cce080634c89b88367056441f41af876606bc04881b30faa26da0d9c1af076615f410084bd13822a944da81b31366149c48641af8afa0e9c0d78201003e06d406043a78afa12f4256844d094e112c1d3832306360fbc1f683e903f6106c4fb89af129216cc3938521133e27bc1bf8fba874f107c2be834f086e12bc01087c904be0e9c25780211912332a3e4c41f0afa0d3c21b83bb15ca332a20fc091097a1f1c20f857d069e1f249bc8a5e8f9312bc66282d11136024425e87c700424c9c16f8b0c8f8f1f544fb457d8afa1f4404847c387d20d0c1d184368afb02441d989bd036e2eca25ec091097a15f23a6c533123907ee25784ad064a0fa40fd466d836e10f22bec7c50f86281a25ec091097a15f4100874d25ca1f1c4ce871f211a2ce433689d08f8f1f0c048466da1121984336474d8f86277a336c0910f8627f44ce896314060ccc0e986a30c962c9c45e457d8f861f2c4fa44bd876602443e189be87670ffc04883b31505101e85489ac8767248c1d989d10cce2f621d9c923012227f44e88bd921121914330896325ca280c19c82cd03fe26740e98221197a20d2100c01f0846313486681f7889211342be8c4a83a306cc2f441a58f9e19b2072c1a501ca0744087801f018a108c05f41a5a5ca03960728091150607dc49a87df03a2039404881a504021e5a0d2c2eb0e5a2f8400f810f095a042c2578021076627044d087c7136e15ec06084bd068e26dc08784a10612460422481a503663e9c69e81131a4d06962248e6d1ae203c4088893b034a3b221d9c2eb0e5a2f8400f810f095a042c25084490f920ecc4d7857b06ee03041a382011cda1d341848407129124d60e8810f01ca024400f844b018a02fc93889350af61f744da8529136d24d60e8810f003e03143e9c72b08921134284474d86ee31d20fbc1d1021e0394048801f137a1f4c0fb857b018a02440e880e5137a1f4c2bd87df021e007c3a680c08fbf1cb43b283ad0f291d361a3872d0fa6043c25684a10892007c08589ab06ee08041848e6d01e22514203c1a5080e3b249a481111ae108062578021097907de224844d150a1e5c0e884af004207dc3b28201097b0f0c12f4201821e007c06241f783a2043c00f87930e5a03120e8c1f701221f7410081f703a212f4048874d0b021f4e3f089f28e9b08043a6455d889e11247e442018aba07dc0e884bd012208042c08b4d0f9f1f843e689f6840308040fb87cf012115760fb80910aba08043e7c7d7126908060e884bd04021f3c0a194528f9f08040fb81d1097a02443e7874d0b021cb486383b28f9f12bc0108a8a8e9b3004048420181ca02441008a83040207dc0e884bd012216042c7c7e115290ece1d989f70f9227ca1d9c7df0f9e2822100c201076612f40e8858103ee024461b87e112b5157639d81d1089e11343c4831120c90ece1008721097a07442c083b30bee07dc04884490aba1c0462b8795078e318a2aec7210e76113c224844d0f1246745a68765170a074c78f8373134a1f3c4d74201876615744ce89d1040242244b1420183ee0cc404881d30b1e000c3308a03059a1b0c100458f8da202422aec92303ed0ece0fb81d1097a02441d9844f089216042ae95ad13e21f7c4fd455d8fb21f844f843b383ee02441d987d713f90ece04881f70fb22dd20fbc0e50122113c22481f70766187c21f8729189d0ece07289b903a212f4072809107661a644df43b3895e113c010844d0b02) (q (ReplayFast.packedGroup 6 0x13c4e487cb01220be43f881fc85f312841df83bd085a01d465340c981de274c02789c903d2032417c8321889e112c35086a32086273217cc7cb01221fc4257844f089a129c0fe91371796324a0fecb431511032607789d3009e27243e580910fe2129c39b81e9095e113c224844d12fa1aec3538c931f22323489b94690192190c3378729047e187a064c9cf0892112c4aa834d12a207f419f83150642073421a8b370f8e069c4878835019224f2104c2d9166107b63f38be101221c843ed89ce81df03bc0f4c2d903d103be07789d1035e07b4226844b04121eac28c420993a206bc0f682f912fa1fac4e7844b089e41144e6864d0682082433b8458868300cc87e42f993a206bc0f687eb009e272454489d1035e07b43f589cf00aa25545eb82c305af07f449a40ef93a206bc0f687eb009e03ba0f6c04f095a129c4d285ad138a07b44e689d31392165425784a70d6a1a8c813852b0bae243c0d88f0483db26944e880ef117a24ea077cb81139103464d28b80809f03bc17c89cf06a207b419e8341066e26c4487898f0176013c4e180d10a4a27120f6c9cf13a61f1404883a903da26c417081b70fe60d2c4e8870d0e6a2374879910f12fa0fac21a869d12da232c1d2837e83db273c4e987c501220ea425783ff0ff21dac46e88e71176215c43783b906e2103c4d182ed0eca17e44c7834528ce07b416b92608bf3103c4d1876506e2274c25780210036129c00f8389070e07ac4b68581049a204435d897d1396190c35689cc83db273c1d4844f089a1cb41a287bd28ce1c244b681ed06560c94165863d1915103e1b98375131e1ef44b643b987b61f1420782c5059625f44b6824d1906268a1d4c44f0896191432690d313990d46077805505f2273c07783510fca27441d489c30772226c17c89cf01de0d443f289d10e1a1fb44d8833d0f7e191439a88e710de113c226872f2152268c42282cb12da28141bf43b993a2113c22486992126272a1d4c90f0a66273a1a8c0910fba26c417081b7069642fa17cc0ef06a20be44e887ef20c90be607781a39222226a077c5b9089625540d189cf01de27440d787bf0fea1fa44d889d306720b343ab83db05f224ec4d789cd0d46193c0ff86e926c64064b0388f9112a20e443a907704410be60d189cf01de27440d787f513621fa44e983db0eae255419c87bf05f22c9443490f30f3e1a8c45e89cc85f3255407789d10346273c0d787f513621fa44e983db05f2263c1b8838f28a625b40f7889a85f30ce438c838b216e2c92077c1a3139e12bc01087ef01222a0c4e987cd136206dc1a780ef075209820d1c95500421d0c32c81a30cf2272c44d89d105f202443ee87c51362274c0db83ef0772263c0fa85f885f31efc3f2947913a624ec46e864b1399068e0d18091035e1f743e289d11362274c39481b707de2f841888131057210f20d1c9550e861efc17c89b10fe61fb44e889d325861d5c46e88df21e622b488781a312f91e861f3859b0f41068e1f582d913a206dc010801b003e243434e8ca712da01bc0d181eb0e5e4d944e141a388920a040d1490d80360dc459b805c85f31efc4aa833f0cb2113c22682cd02620be44e887290fca274c1ed876b11ce21bc2078a8b0e121e141b88729121a263c5028f1d12da0dd44d14a8b895e129c39f8bcb2bea340c35189cc921b0dc439483731e3a268a3b5c7350e220f844e142f987fe0cfc3a1844f089a1dc496189710ff2237c473884710de24344d1876b215226ac397898f13860e2c17c4a8586ea03ea23bc449089a1cbc23b49ad8a4a14cc5e849958c8a113c22586f30e5226b44ca4a838e422f8418894448ccb113c225866495030bac3968708936f02f405d88fe933326943e9837892f7113c2258a430f3e25ec35086a320862662185c053136e0c2a4dec37311aa014c4dbc8690d8a43d24cbcf1d04bd1f3e34d89968b1f163c4db87db137906960d287cf136d1c76257871c94ff20144ee94470a5e31121f0c449089a0f824e0c72b17c12656227844d1382195439f893b0e5242ba49dc44f089626bc31d46518d4e24ea22cd46929ce3e3a113c33f03fe194422c8226928f164c2cc8595128e26544f6464b91761a8c3254a5f889211343998508945f1a644ef4a0583de0b9a4ebc0331be906d60da9060821712bc25684a1089e1134253801f021646bc1d289710e1127569da90768a77009c29d4837906e258a4e0cc1112be196450049bb9366074c34c899c93671a644b149af895e006c253801f08962b7c56c86b4935b434c32949ab889e1134175964292e31cec39e87f8922b27ec48b852d13cd194e32986470c9a27ea489c0331d9d0b9e39882e6922319a44b84643889e112c3214665841a199431f480593ba2014299853113e5201648a880512350de64d5891306f224424d5c9ab06f214ac4eb49ab93ca14c44ea49a9934a1d664d4875913ca14d44f549a9922a246c2948912934b12b422684a7089614644d0c51d01b216ca4cac44d08960364290498d8e321c344cd47598a5a14ac4f943798a4e148c48a435b8eb20f541bc835a930b181c7b943b3876606bc4df44bd835e12f45054971889e1124391861692d724bc54e8978925f1a74497437f835e1efc4e789a3131e0dfc1ef495b8b2e27ba49ac33f126924ee3528a0491c31a8c4c2430d8672) (ReplayFast.packedGroup 6 0x191417d839505c20ae416c82df12ce25dc16b894a85f706bc3df898d00ae0bec504891b0eae0cd440188f10f061a642af80f113f50bee0d787bf0892112c248864507bd0b8604881930e0a013c224844b092201640f481af0f7e26343228057036e0dc41cb83950aba438417d833705c10bee498897700de329a170c73511be211c17d85930a5a23fc17089028b27256449582e183a611dc48a41e98892112c24880590c8a015c38281b7089a281c48e899d109214b438989ed154a147428c84bd14160c5c19185930f7e1e8c4c482d907be0dc421a41b5a21e1e844c3894505b2020c0c0809b119650ca0d8c321068612bc25691bb233a1dbc1d1896b05be55520c9c09105c20fbc0c981e903621fb40da8aa5035e103e4f68a070a5a24720d8c193036220121dfc01f077e103a0d8c1e905c20fbc2578021003e06c459b864d0c9e3224062464f836207a425782e107de2cdc32680211e95193600f88cb07760312325d0a904c1185e51789d88b2b1a6448b458180424f320c9c2e1012212bc01082090fd606bc4ef834f07de064c5788580868311241a042b38892529c21f82b28b03247429889f485c30b8404884bd0fea013c02b81b70b2a07a4653861700de160230bc057097a1fd430b440f803e030c20791bc8c2f03bc30b869d0c7b25bc29989048c2f1d344ef4595809e015c00f810f01810c2e19183ed06150b86027805705c1160649888ff0a6624a2170c2e11009157618b91e085c3024400f80c30e7612bc256801f05d61c9c8ce876f074603040d582e0881f007c8a042e1869e008400f954301861c9ca29852503f610d417082df03e50efe0d580c08713113c225865321a619521a8c44d089629fc4ee880513e6148c9e389ea8633113c2248bc2834b199c0274091881e0c641df8351034a02421a8c04f081e0c641df81fd00b20d4439085252a9216543c283888a4b113c22486670c2d0d4618c840f077e07f431e804f00b2160429284af0042514c12f858f095e00841a8855c8c7b0bb43b285948b031c7429243bf877e148602c804e877f14940d583bf0a420ae421d87f10b01148629283bf03560c64207804f095e113c01084a7089607a421d87f1194e00cc03785210c7a10d418a834303e2163c6e98f110caa2fe49cf80028c931f3c4b4463d839a163ca1e81d48a43015c0fe84ad089a129c225832307da16cc29087588bf30c4409882b908691496027801f0a4a015c2c0873b017e063c3c292e48b030c640278057081e26a2292c04f00ae0c642078998878b23fc498852d12550e2602b89988633013c00f805707c2030429283c5035a01bc2c083190712063a2c0c525078a01bc1e181ad0f7a1cb4184913324b6329a1e2c01f078a013c02b83e101810f16292872d0b020f142578021132d166e17182a1208514962928581009e015c00f87d301851666224844b0922016433845958e761c848ce43bd877a4f122c7c44f089256b22aec3c700de4f42292c04f003e104602b80be881f013c224844b081e270418f831121c2015ca2287070af61d62207c04f00ae007c39e875f031e030a1fcc4ad094e1e9c2d643b9895e008461c43a9937e0b344b14389895e00843b28ca706a30b4c13043459a76014a1a0c43f0aba529a19cc2cd15450cc649082cd12490c8618d81fa861712b422684a708965642077c0ef140d0a5614a82f9804e4bfa159c1d5000507f62c787fd012107b60f689f712b625220f6c1ed1282165449f41ed8b32166c4f241eb86c242120e7c4ad094e26942d641a3936625720c9c66d0765063e227844d150103c6224844d2af103be34e897681931c3419e8b170e6902de3948be0809f03244d8804f139212bc25387e1012203bc3fd89d30ffa0f6c05b82cd058a0b2c4aa897d12da073c190824d0f7a1ad44d1898f05661d742078331127a1e7c0c78410816f013c4e480c913621f8404880ef0ff61ff439089d307b64b8c2278021089a006c00f8131226e1c243aa87650f0a268c4de898f01e20c2c1bb81eb016e2662078c0210036007c0c9819503d602dc48740ef81e2032402789c913621f8404880ef0ffe27442278449089a068c48887230c2e1f644aa90a90c8a196c0e683391346273442281ff289621b20d1c0ef030b226c4e840f181de03c4064804f139226c43f080910ffe4b8c227844d05720b34162895512fa0fe40198b7f0f4a1c243928bd5138503c6064804f139226c43f080910ffe274409882cd03462552077c0f102620ae407740f1819226c402789c90fc202443f189cf067a4b8c2278021089a006c00f8be1226e1ca439689951396263c95188df11ce211c437903f12da03c44d1824d12fa0b145a39047071224f432481ea81e34a8c473886f06e6524446a40ef809e272406489b10fc202443f189cf089e112422582eb05da0c4418e86f30262263c4d182cd058a0dcc4aa897d075241140c281cd2bb20922064c04f1392008400d801f01de07a406483ef0fce02440f682ed062204c44d1843d086e1b840d381ab184230ac49e80f103d503264e981e901de013c4e487cb01221fc44e782f901920c6c59b8535121d032607789d3009e27243e580910fe2273c25784a7019207f44be86bb0d4e0b0c15f895512da0ea432187bd139a263c10192a311ba22ec87986290dce290a0fec0ef03d2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11343518c3914150806164822083f707a40f781ff009e03943df844f0892163c30f82e70e160804a3b88e5107607ec13682732c5907ee0fd820184c603ba0fdc04f01ca1efc588869d133907de22784490de657a430f41ef81a201640f7869d12c507be131862301a2013c25784490042129c18c858f0e5219acaf480b70d6a25943518cc9177107a6322826301a201641a041af823a09dc03541a5a9ee20fa0b8c11f02e1061632888e11315034606889c3034a03444e18bd5009e039425784a70fd21fbc4e989d1030a07a44e686b50d4606ba0f4c65b1275061602780e50fde06120d2c9ad139d068e3c2919c832707ec17040f18b2a2472068c0d10e5e1c940d140d181e206940c980f1089e11340f490a91346013c07281a5032246743c289d10f7e12b425080d10fd624443f489b112aa2e0c166827d131d07a60f4893b03de196c06841ef81e206940c941e981e2274c0d284af094e273435a81930d46013c07280f1034a06448ce878513a203440d7c04f08921a7476787d912da0b7c14281ef13623ecc1c5898e834b013c2578449094e1cfc39e8bcb139a274c3518cc881a303c40c881a50af6270406889c8834b273c224844f2126191439780f1009e03943df89d1034a1a7423b896d124e28144c7839707bd064602784490321069602780e5095a1284227844d13a21fdc5c190a906fd068e078804f0892068c1c48cc30325068e078866f0e7e064e02780e50892272c34c89d10e561e148ce8191996e1b6c20e40f18892113428487250fa603c452f8021032207d458f8679000626ec4e541918892113428487250fa603c452f804f01ca007c02a930903261ffc3fb83ef0321064e27780f10892297c22685090e4a007c02a9309021e013c07287bf089606b42f281930cde1bac7f78ee11fca3fdc25f8b3f0f020fca0c9c449089a142400f805526121c943e980f114be013c07286430f561fe4185819185c225aa027c521009d06362de95ae81231e9c28e831f2339013e0488057009d02460d181a5012225ac0d78193076607a43a3864512e212bc2568449089a129c22581910a32147418f80d9233a1e9c3fd91690ede142412681f7054a02544c0818d09ea28ba0c6c1a50122064c1d987bf1372245c4c18943031a28aa0fbc1a5012225ac226844b035e064c1d981e9032214743a38971063e467428c87a7094e1fec22480d922d214242ef8ca700de54ea0c8c19103ee06940c9820083ef06440d1809103260ecc0d781e90e8e0694227844d03ee0f6c1ea869913fe42a44d341a3834a02440d141f7834a06442ca82cd035e02440c983b303d21d1c3228971034a1efc2578449089a129c2258131233a1d5434c89e70a56149c02789f113b2114c33087e90a1221dc4fc86b513fe176c44b86e91172137a0c8c1a50122064c1d981af03d21d1c32287bf137e258c1d4891d13fa27b411282290c0e14ac293841513ea277c0c881f7126508a6227844d07b60f542038a0a844b02444b181e9035e07fc5018661009d07a60d2809103260ecc02787ff0ff2015c55289150d3202440c983b30ff2013c3ff8aa500ae103a0d2c44f03d21cbc22681a5215206bc322809103260ecc02780570cd6199c32e87ff154a08a417d82d7044a258217dc19317b90b5e166830c8453024420741a5835e02440c983b3034a1fe20f4c1e9140a113c0488193076606bc02786670ff211340f48731077107a60278057188d07861fa82ed095e008400d84a7003e1ae410c90cb258d06de32c8228836300c4a0441af8892112c248804e832702440d8804f0326007c0db8411095e02440c982d70e5e06c40db81e1035e07a43fb83ef00420b849e6802105c206ac2578f4b08962cdc2ae90e10eb10b860d582df077601bc59093d085af02440c981b103c206bc0f487f707de1cf425684a10892113422585090b1a050c0d580b90bf246743d385190eb107a60d88193012212bc25684a1089200842268725069e0c84284858d028606ac104843483c306c40c98091095e12b401084a713ea07845038725069e013c6268bbf28e61fac3a881b71406258c4d28a0b0b5a1ad4333899d03ea251c35189fd03a63d620f0c091036227d4226844b03d227b49e381e083d306c4048852913e9078629a891c836f12b425081b5817a163452f41b183260244226844b0e0a013c02b81e914be06c4503891d0a5a27b455285190bb612f20d8c1930e0a013c0f48a5f0abe024439983210892112c24880590c8a06dc22681af0fda176c28c81e1141225844f581b511ee23e445688bf03621b9438a89fb0cba280435181ff0c5106c60d787ed14121d5c3df834305d606c43c18371226603ba0dac1af0f7e06d20f0c193009e113422581e914be06bc2ed851900b2015c0f08225981625620f0c70d03261c14027844d089607a452f81af0bb614643f687bf0abe1ccc17982eb0122112424880590c8a015c0db833f2586237447288df117643cc41d88ad036217dc32e82250a5a26dc48f891903c2443c3d085691216241c48082b90746020c918422593de27a435181ff0ad2089431482c9037e41c20f4c09103261c14027805900ae07a40d7898d0f7e1fb416b899f1212253c4cd875714b214b446e899321e613a44bd83e712710b5e04881930e0a013c224844b092201640f481af0fda) (q (ReplayFast.packedGroup 6 0x146428e91690bbe0c7c8ce876f049a06140438fe71dc638447f88ff91abe5202010c0b701a2112422584910cce068a00fc30b031e02dc068804f01ca03243338747004202440c8801f0326063c077852b0a4603c405d8a2f039d068e0c7819283230c2c027844908960bac6589549197e315c28781ec8123008405b873b009e0394256844923960fe48ce8191198d008605b873b009e0394226844b0a3202444d2401f831e02dc39d80d1009e039422480210896199c3a381f5233a0fe400f8f2d1e66143c0c9c9ed0d32279a00fc04f01ca02dc39d87470042034433384a1095e063c256844f08921134253801f03aa07b40f48509034602fc0a092dd03264f443fd82d30c9507b64c989e703a625620f4c18f1376073e4f8852313b1068e0c784ad094211242268509017216320c8c6c70839063e05b80d1009e03942578449094e1f8c3f78721031e073c4d28a330322198435a81a305d60c6c18e8cc72a9232fc0c28c5703da075404182d3056d068e05b80d1009e03943f787e3134a1cec0d1805706f1064602780e5016e1fbc3f189a50e421cec0c8875106f20c440d1419180ae03420c7c0b70e42149406840ef93ea1a644f840b781a2063c05b866b0cca089205bc18f01de02dc068804f089200840c8865d03ee257c4b982c90d3a280c2c781f103d2323c0f783eb16860b641df8c71034507be0778191016e063c068865d12e61a7450180210b1e07c450081ff00ae0f8448c853313b50646077896b01de063c8dd8021095e0804077818f237600840f9804f095e11240ea8c57177203bc01081f303aa07ec1b88649031e19c4322844f08961cac0c8859b01de12bc2c04191809e03943df84491e1e09f44bb894b12de4a8c161833911be259c5a18847153224120c7c0ef009e0394227844908960c2c1a086550322330c159896b0c7624ec3d2818e832302dc0778973071207bc497410b96a63cca077c10b04c6013c224844b01de01bc0c88d81097e07f4441889709be44ec36d80991ac107f608580ef00de112c027844904c606446c080b7273a07846874191821e034402b804f0892112c035880724a221fc44a86c503223f9c0fe93b91c0e1b6c104c08f1ee107f602780e50892112c2eb85c30b923b647f18fe10356553a0c8c0b7097e11b45e384de81df034402b80ef15dd042e07780d1003e015c05f80d10892112c2488645009e02dc131810b1b06015c02c80ef1fbe113c00f810f00d6201c43f939d1c12023c06181fd0cba1cbc0c8861e83fb013c22484ad09424f441d791751d9d042e05b820881df013c072844903fa32ec077810b0bc206b45e0410b83fa1124027844b01a228147ef80b704c608246c18edb0442201c43f939d1c12023c7b9880d105a203c4318cbb01de16e402b85990cca0bcc07284ad02161264029846d023a1014285850f073647041e28fed06ae05242ed94d88217013c2248cbb05d60394227844d226e0ed41e0830502160cc40888e7a8443013c224935b00d63cbc08e95108413112c02784491fbe03942578093012a022476d8f731c124e745a988871fda206c20f91cd1fe107fe175804f01ca0c343ff41fd940a03442cc873f03fa025404480b7009e112407785b903fe12fc26f889310fe4e7436d8de883ff013c224844b0db63dc20fec263009e0394224844b03fa360407781ff098613042628fe71fc6524c70341ff8b72013c07284490896440426f8025112a3cb4928830300d63ea40d781231db217847f041fd84c602dc25f81fd08e2220c44b84df0b7203ba0fec001097e013c224844b01de16e48808de103c3023c0dac6db1ac103be17584ad09420d440d181b481931124225849101a102de06880590632188c02784af0892129c06480ef03c2013c0728449089a112c05b87e7063e32c421986c70a3a331c3d58cbf0a1e256416689b483c31ad476740ef8632032407780d103c20b64169897703ee02dc0fe83e100ae18f20f0c3190192163c2579260819307fc02780e5095e008406482090ffd0326068805703fe0ae460883190c46013c07287bf0442281416982df0ff225c41aa8aa503c2089c4b08963106e254c064894c844f188c02780e50f7e0b5c503899d0e26089a16bc2d712450886077897712f2233c4a541ff863203442278449003e07fc30f82e70e5e015c06141ff98220c64077862301a2013c0728449039a06444bb89790682252c0fb92c303fe0cfc472883b04421b1c1708a871d9d0646068804f01ca12bc22484a7140a06447678bcb150e0bec35c43198c460892186c72d17c207f2185c05901a10bee068804f089201647f782b30db60b4c7bc41a3809e0394224844d0e56068c28442e1809e12bc22484a7179d03be31180ef044909f6027844904523c3c1368f1e845309cc53042258b320342100d203031d07ee02780e5089e11242268c571e3e316489b41ef84c6013c072844f089200842268cc3198244dc7d8826d04e63de4a30800283d3098c25780212b8903be13181e901de098c0f481ef043607eca5381f70c46013c25784490042129c05b86b514121a8c6649203135507a613181ef04360d040fd8611294e07340fb81e903fe013c07287bf067e080441a883d1176239c39a86e50e221c343148225016e08a435189e0845302ec1f089a8844b098c257844f0042) (ReplayFast.packedGroup 6 0x47fc15f42fb8b86440215fc68707aa0afc012935b0782494417d83c4857f371475682bf1afe136422a43d5897e098c13a8277192e3ab475283650d2e20fa1e2cf27077e3bf21e0c4bf11f637321dfc4d9097e01a488088070b722dea1ddc78107b90c660c68041011e341c13e83a91e4e351426c86871f6e514418c8d4287731eac2f49166875309f402083a924ae47fc36284bf1e023acc1dac5c92c950ece13d95e28753063418f43a386ce0972020c041031a026a16cc73f0e7619d2165c149051e4a42020c6db2a5a1b6c01b827d186a0b6416584bf01e6123c1d184df112a49449ad8ea3047e184c020963f00ba119c75f80df09de1a5c5ab883f0a1e028488e80b91d8244e48a743a3966617542e184b507220e8c76043a7896a0e8e17b8462872f07b435c41e583da55ba00dc01b03c90e5600d8b5c8727006c58a438b80362ef21c4c01b15b50e1e00d8ab6870b006c95342078036081a1c0c01b0cad0dfe00d960081b7006c06d437d80363032065c01b01950de600d949c8417006c1054377803611f21b9c01b26690d4600d94de869f006c35940af803602ba1a0c01b22dd0cfe00d9320867b006c893433980364d720f3c01b03cd0cde00d9066866b006c8254331803612ca055c01b0155008e00d8022806b184c01a432f8036123c11f805d0c26119c0e180ae86431eac2f242cb831a2b8a13ec2cb04fa0a943628ee326d60a940478dc91d4e4d6c92883350dae3b9213ec2cb04fa0c8440086d3065e098c1378ea31d86070c5b0432f80664f04546427d865e0a94764827d06610cd601884bf102a220444a85bf20b611c423784df0b2e0a3c31190531dbd0cc6152808f1b9200c413b84bf1d4e009456e86c52202201c9288ee30dae204c43f88951dca16fc2378d7f0292165c76e88711dbd0cbe19080330db603ec6e3827727810c8636d8eb885970634571831f26d60c7c69e8c271a0e0b2c69b431f8d8a352218ed24708a50bee44a8d7e85d71b14771418d812a0632114d2ad281658f20c6c6db1d7602246e3818d04523ae47938ec10d8a576c76242298db602246e38ebb031a1b1476282eb2a1e3a8a0d2c23f225d063604482290db63aec6e39553031a151c75c418d831a0692175d07705f63264760418d9d7e063476082fb1d460baca9642fb94b641da025c01b233654cc9e982af009508a604480f305f61b6c61a8dc7063a12dc3628ec50da63b0c9f383990452006c25b810f0b6a4c840c9431d8db6022475d84bf1b8e3ae4aa9831d1666137a18ec895112621d4409907720b65094751431b9afe224c409948c8633224c6bf42299d7e03ec3c084b722b64f9c5998ea30bee4ee411488c311290c462e491eb1afd0c36451889285f70b6441f80890db63aec6e38ebf01f6150408d818d1d820bec185c391060b1a1c20f42fb8ef6173c8f493b885d71a1c01884bf0a8208fc8cd912f051e17dc82d8815102621d4449845708a6581c002856720a906360ac818c85cf0fdc86c82b685c32cbc12f42dd90424a1a16cc6c505b10b6e29f85bd0ae10b6636d8ec4859734f4165907685130a2409f85b485af1cfcacd42d185124eca165ca5b19323512164c6c91d650afe7938eae85671b4c6a3403fa27200fa13ec6c526d63b8a130c54b25bd093695b8503028246e48ef4227aa3e3522112c7ab16c9088609188a6840334fc10088011d51080610082178db63aea106c541107d08069b586c51ddd07fe26c917683fb0ac491e868721e20064adb41fb8036028401141f78d62104a0f9c12528f907be1e1946683db083432f909c83d349dc23241d582b2133c08c932283a71cbc90f41cf82824adc2a8819283571b4c7ce41a3806637c20c9c01b0142041c992818724c64a9a0c8c03109961894002932c831f1b4c00141858a2e22c2078c18501e2523a0c2ca1d031e061407d82bf0592064a0c2ca1d031e10ec0c28a250f863c345118393024a284a0c2c185031f289c0c882cb150a2892078c37101e2289c0c88a2506e6288c3de8a19059a0e443e687dd147e2d3451d40f186e210ec07883710f2e1cb43ef8795144a04ec0c740f186e2288c0d183e9049a03c488982db086e287c51d870b0e5228641978a3903a64f3c3e341a386e210ec0d5837c8327286472a8a1e83231d940c892591475064651387dd0d9e06441268a1d070e288c39691108323289c3ee833d0eca287c162839120be28e438788e51076428c3ef8a2305ba28640e987c6831f0d5c37f86f50dfa1c041d38a1306e20ddc1c2838106fa289c51e8a1d287a1ef41a191330ebe1e140e68a19147228fc0c782d1143e0644a328a3a83231f143e390c528f1063eac4913c830b0e048768a1281e31fc4390911281df006c108821700450396435920c81a3110c29f922e8193044496692ae816f02dc08890fa816f443441f409180760862027c48b279500861b281272956098200fc25b214a187200dc021009e039405b801f095e1fa425380d10892112c24886610d6a006c2878fe70d8a3f7a010c04f01ca02dc00f84af0fd2129c06884490896124433086b50e8e113401085090bb63ff43628fec8043006c05b80d10892112c2488667031e015c07885270c2d006e02780e5016e007c25787e9094e0344224844b0922198435a87470cce063c39d84ad089a006c4b58021160e))) (q (ReplayFast.packedGroup 6 0x2d4c9578dad067e34c2284c4b509ba00dc3438341247a3edc29e81491ede36b20f0c04102a20c6422583f303c214a48ff85088a5301042eb84bf09be224c2a584d923ca14a2192c32b064a05fc8a5452989b2343c1a381fd894a51420f0c04102a20c6422583f301e613740f081fd096a123c9f384630c12183ca0e8ab48a4b1e7435b41fd89ba175c25f84df1126227c43f8d870a1e15f42368d27011e188c34382b103fa1afc290c1490f3a168a0f0c4dd0a9647940f0451989ba0d02284cd8716a6343a274c4dd097b12d41ea444b8082054418c86c507e636cc8ff8d8a87e7175c9e18895112621d44099077184e3424ad792af02920fca219cfd11a650fce7e88d2086330544020831908660ee41f9844b20d6224c40985bf00ee073c8ff8898889701dc5a9906b1126204c95781cf1cfd0fce1dc8433097e01041f985d709be224c44f808923fe38b42be844a87e712fc2eb84df1126227c1f9857d0112073c6df444d8aa20d02225c1cf1b8510ce0208433077254dc018951500ee175cad7814b039e394a219c041077254dc02096471bbe521444981cf113e15f46dd44098cc6212c84243f3811238321eac54b06810ee625c83478d0e0ce218cc1510d8a01041a383b907aa1a0c8ff8e9f063241aa1eacb5320d63ff4449854b10264abc2df8fcb1d010ee60208347077202248ff8e308773022470843478d8a0ee4a9b8346877354dc2194347806254547ac85d70a9656bc0a4814b2416395a18ccfc7255d0b7e1a38391081203ea0a9c31506fd05460208319089600c41dc85d10026054c22683d5167612f427485e5054233ec1f98b5314ee2fec5fb830f02a209cc6d6848f16de0ae4122848f163a2d3c56b82df172913a60188013167612f426c85570d0e0a8461985e9286e35fa25ecb531afe34bc44984d9102621fca28905b273a12c4147862322ce4ca435b44b396a636b21f9cd7107e6361a226c031002634845a98d7f1ab2224c14cc4d90aae204c43f916720b64e742f4828f0c46414a0a9c44b00820ee418c844d094e0ae43628031002617446998b531afe29dc6d788951126054c2ab881310fe416c9ce82030532210445f85eb095e4dec6be44af84e61e0409088c2895b14f49bd44a78db65482250c6c51b15126613d836528090ee62258319008212645a9906b1b4a224c26c881310fe4abc2df93bb1a5a05242858557077216da24cc319171911f62df905b02920a3c57d810c88970c642258d1908ef023c238c6db1ad5112e020844b063212fc23884771f8222548bc86c51a361b6c685868719f60a8468693eb0dae345c6198d1c88ef12fc22180411a0a04542a086c51a361b6c6858fc1112a224c8bc818d113e081433d857d1a3a0a846198d1688e311c4020844b0ba20c6425f808f006e1b6c7e08893113e11dc3628d6d247a1b740a48d6920f2410223bc4bf1f82224c44f808f01e6348c362857d1ada35a401b923d0562507426e848f02f605f48429459223a00fa238c44b063201042388d0907aa343a238c31908ab023c227cc27036911363628d5c88970c6468a808f081f1b6c6b343198082103c22584b70632113422786db012a53dc07d83f31f3a0cfca34444f808213cc36d80951ccd1136020840f08960c6425f848f27b213bc22786db0899113e24793d9096e4f9c307860909e603cc04a86db0a8e309407d86c507e639a420a8e648633112c20783190db602540448df286330104247808906321b6c9ec84ef097e113604a94f701f61e040908b3e8633123c9ec84ef096e4f9c30786090ba203cc36d80951b7a1b14a868df51142227c2be83191be1112e020840f08961b6c2268df7089e53dc22a83f3012a1b5c7678391060a3dda22ac09501f5113e020844b0062004c04a8e5c889b00c400985d12b5e54540a4844d012a4a7478b444d812a3922225c6db089602241ea80951bd10f5630383d4889710dc61380951ba5112627a8850886f375c0478f0e8867309c6f1441389fe0da4908440f8082103c20986db012a3e5a209c0f3082612dc24793e727b2182430780950db63214ab6841516a63e5218cc68709b2079c18c441589b20d040f3907488271b6c2099537012a3dd2209c0951e29104636d8f96881f025436d80891bdd101e3c084b727b211941fcc4ef0bee44ac42843f3916a35d49f543eb8a7e466445a43e18f02457a1efc4d9185e45221eed2112852554447e43db80661b6c6f743d5a8e200a498143c58292150a1e0c12115a90ecea9d832d01da567a100ce2b006256bca8a820120650d1e202937c83cb13740f2431989b22f2c8368330857f04844329496842f53d490b834728cd08060a4814b253a3a620c6c0631945010636980411dda085c15f8041031a080210bc0411dda085c0c68d3f054a3b6436b8ef10d8a3bbc1228c3b01e60c64754861307530b241698333a42a0cca18cc0411dda3ba42e48217031a34fc36b8ef10d8a3bbc122935b101a41ec150868718663bac29f822107663b2a164c48f27ce119c339849f09fe141c315955a857f47fc76c42178082085a13ec4d903cd089e67d883e808309f402095ef0082023c13e818d044e0acc38d86d30006009413a8f27077e3c0a113c08f044e0afc0128a9b04ea01a44038c312c550afe164800284fb01041d4936b00820ea413e808f0632) (q (ReplayFast.packedGroup 6 0x48a417e93ff27f20d849d083812402295c06580db01b9022e23581510316022a18dd2a508c5080e0e1868b27a6591401140d3811e00dc0e185432a62458c01180d3243905460a8810b26d6192a0a8c3db0db6124c0a8864b08d6010425f8f271ad213642a585dd0c4a459c9f4839083fb0f6c18d415d8bc211a20a8c3db081e07f42498f270c961a8425f84431afe2254449917910ea204c43f905b0b7e4eec9ce83e30a22080c0a884f508aa114c0c685fd02b905466bf889310fe4e7431193bb0a16204c2df814920b60a3c1ed84bb00ee042c0a884d90c7a079c3da868727fe486c19f92348cab13d49a046538f622fe2067c687019d07f608586530c26192c1ed84930db6359c6bf93e71126127c0fe465387b654d2249c3db08d6124c02046518b7a564a067c4dd019d192e23580410132192a327c5412b1919363698db28c970f6c25346498da63622321c0ef15b118f626c85b709621afa31dc08f1a3518a6959854122ae008a312c87104c205242858f5d0b7d185e0478de28c2358cc12a9338886310c43a8410b8da6042a15ac3fb0569148652e85be874f13645bd41b581d642aa0a8c3db1a1e3c9c6c3410b88d6042c29081508217042c15281b4821718442eb84bf09be224c43f8813112a49440da83a70006042c30b8f2720b616fc95793bb273a0524311850b051e06bc0c580f3000609148ff8625286a098c314863b1c96578caf0463b8aae520cafd8c5506da02a427f92a524224c52314ce5327de0c3a312cf251ea2574c72846178bae12fc26f889524a206bc0c580f3011e123c6078dd52236185c34b94351b76098c096938b26f618761cc93e68c2f023c6ee410b857212fc2eb84df086e2254449810b24a2204c2df92af029239347e885571e6257ecb0d943486231504188461188d6148402045f9833e037c8a845d5a1aa47ba2e7c1390371166e04c80408b330e140c34595a0d6217c44943a784ea148423583a70081148604c81b488af1b1470841b5836a1b6c22b83db1a9a0f6c01990771a16129c64c8a5b1ad1115e29081b5004e1b6c0198dd327821b1436b869b1e360e4422b8687083e326478b4581a70237ba290c801036914761308871027658440b4851c85f704e41d941b587b606d425386db036a1b1417d8f991e36009425f858085f71b6c0da86c51f4647fc17d43a7804a12fcb1042fb8db606d43628f7a82bb05742f588bf104d06d625f846b0a421b6c0da82fb1e1e009463391010bae023402042fb85f612fc2358025011a01042eb961685f702140018c5105f63c54247858e85f712fc23585c909be2254928808d008250d434b8a3104c6392415893ee836b1b6c29081b5097e11ac6f48dd31be6009413a82fb220237c42ea85c9091e0e441d38dee8b2750742c7c4b509ba118c23285010c122ad22bdd1ff00050bee25f82fa8a4306d4235815107b6124e36d808d1a150efe469852124790b3610d82cd282e01720dac1b50926000c01282750db63c9c1df8f9c892706d424983db1b120f6c79395db1b5906d624981b523fe319c79386db1e1e3ddc01283be836b124c1ed91ff0369159e26c8031102621fc03e85bf051e052435c928f23b1124e2bd856709263e5c001802504ce3c9c1df90308927159c2bd84931eea3cc401282671e4e0efc7fa4493806212fc36d8085190a3c549ad8807102621fc03e85bf051e052479386d71f2a124c1c845818b92585a2b3c6db0af63c9c2b38580892713643d588eb0d6e15a431184930b6d160603b83db097e3c5c34b8e49212e026a054c48f08ce0e64054921088fb156c23e457b87b611ac0a886db1ace3c9c6b48d7f1126204c43f85bf273a0524311917d0ac9149644088af0a490b2e018881310fe01f416585be8a4b11d42ce86230a4915a6251855324224f9a2b3cca926b511f61b6847c8a6b46046e9452d89b20d0434382e08a571744020430d861a526a1edc3db0126050425c8065230211ac3698150849b446c02b824c8097255c18184a527f24ffc915804b148d14a636d8f7887b71b4c032846b07b50aae285919b03860a0415782ab24420cb41c094268a1304fc1818055018d11de5bb832c81171b4c045432f8bfa0cba238cf271f29115624d85c909ea5572227c5410f0245ca1edc09301150aeeab0918084030aec5b6408b82a2022c10083db26d611c49b581e183c2026a1edc151011608049b58b3b07b5112636d8d6887b74dac18dc44f0db6342a185c4bb067d0806100831b26d60c2c8ad86db23ea37ca185c0f30db60c2c6138c1306330a040e1919b24420aac9d0838101b6509a185d1f51bd10806020820126d600c4a8a86db0dae0c2c7ca42018402456c8fa8e2884034dac1ed91f51c15022e020808b04021124362831902a111262258b8d0d8a00c400985d11b1634cca3895af2a2a22540a48daf22f2155cafd84491af9112e3628d1a847308dca99887c84030104362823904021744ad781490062545400986db012a39a494e8f9e84031b142eb820084731b142254229847208a2225c6db012a37d21f9d2212402008a197c4f508a50c6618c8db281170544045847702a2022c22a86c50633495c36d8d6c83c300dc197408b83c2022ca3441e1a2b6022cb238ece82a312fc02081510632112c1f985d709be224c409889f03c2362425a85091a32) (ReplayFast.packedGroup 6 0x51eca3a85ab15bd046e08d80528e0f55240fa801d038202fc5cc933287ef0fec1fb86ba8e0b1cac857411babaa046c6cd4701a962041a1bdc37b14f62b4453545f18f56177c3fe4375953e29cc1ba8aaa8b5f2834524853314a10e3e55e8a6f071e2a9a11acba10be216bc3e88ba2808b08d402283348df34f549fb918a8deb02849a780c48de751ec02292728ca31944a4d46e989823f7426f42cf87fe0b3a107c14b041e01bc57446e78a820e0a351c80d20f620b4403889f023e055426786a329911a564158829103e204c34a46e581ea002c7e146e180164c8a364cc6b298d1ace0a581551d0d1ac620294e08d5b175c0a746a79f0213cc72f46a3847611ea34bc3911f1653547c64675824e03a43cd92f9195a0284984816302be0bfc37c94cd21fe0cb2138c2710ce91a0ea848249062e146a33ac26701f50c3608c830c8ca322548bc86508ce313dc2788866854f150408c82a68cdf03a465681250f36058c51b446b8b7e06cc045846b1de919b6779931f2039149628785248cd7127ca2842dd899600c416e4667811615946ce411b823634aa332cddb1c1219860148822836705540d94565806215922f5c73903ae20c417a88c10bd5197608c8a168cb33e3432bd0971cc11806a1a93a71db5174e76d931f1fd91656050812525f5160620685d3033515968d992d48967314c8f7883e88e32d4c75e446b8062022c98f92af1d1d0b760a582dc87b718040cb43a1aace190a1c1c11f26b10b7e17983a08417014c16f95831d7907f6369897e83c354c46f941a381420ae417882850606112cadc860d26e502de13b826f01f5022e08580b703fa495c05b846b0b36022c05b82a5011e07840d1811f023a04446fc8fad0b2a39b20d1c1e1011602dc15284bf0346082c835889517e649440a4814b035e1592105c1e1011602dc152808f097e12cc6fc41a3816e042cadd81a30706022c105826317c9068e1c181e1011602dc15281a31f59082e1c181e1011602dc152810b03222f9415c841d046e09dc64e8e6d038646449f680a124424804105438383c2022c05b82a5011e12fc6fc84691c1507f608580b701160f6c23581fd07060784369859b021e062c08f811d16d23f3405091df0a06446c5cc80c1018a01441054383816e11ac2cd847101162f9423881e10da602dc045810b097e098c13b8cab038648842c083831ce9160615c841d0a3b4fb490081fa88e302dc045808f097e11ac0f086d31c0212cc2cd4469a41206ba1c0c50307010fd614295f083fb02dc085887d03c311a405b41a3a1aa06ba05bc08b02160f6c36d81fd047e02dc03b81a3268a123c0f0809b01d205ac31280fb0246045c33341e1834607f4247810b0c26119c27f93e7094a128c24f823f05b24d1405b86db010a022c1ed81e101d205ac02e8c870c4a00ec01c8ba7242a0bcc05e80fb24be098c035880f100e218c409905b0b7e0a3c0a4913d06ae0fd41cf85b70f0211c20d1c0b7021607f411f86db0116196407481a3021e0c049e08f271eee425c72e81170cad0c0613182772a5603ea0d1c659016e01dc36d808b109e068c7ba830101f609dc0358807102616fc0a48fd11e8217742a5916709b23b3a180c10b0f7207f20d1c6db011602dc08581fd047e54cc33040b7821607f436d808b07b611ac0d18301268a02dc074808d0b0237ba05bc041023e047405b80fa8603068c087810b03fa08fc36d808b08d61474074808d1bd21604180865d01f609dc08b91d3262e36f232ed52b2a32098ca4c45818246046464a451d847e010408e8656860337bc6138f748347042c0fe823f0db6021404583db097e068c9a2848f0c264f9c23382d909460784074808d190e37bc18080bd0d2e45449928dbc83471b6c04584bf088611ac32c80e9011a37a401388ef26fe2eec27788070d1a1b5c3628cad0722275c6de94c50b0214740d14659821607f411f86db011611ac0209629035e195ea9980fa83fb1b6c045810b08d6195c32c865d0da607f433586651ef119ae36d86d319161964042808b02164f0413b80fb019651a2333ce63212e11c232ec6590cae1b6c045884f0da63de432e8f970ccb467c7938f9c8cbb1b6c04586590cba198607d82771af119760458659109e195c07486db021612fc18181390202031c3698e671ef2140c34b8f968cb31b6c32b86d3011a37ca32bc6db08d6010432c865701f5196604584bf096744140d740b7810a02dc64284b31bdd195e36d808502161b4ca348c8b0195192e3698f788c7b3de40198df28c4b0c0c09c80be8acb3f4473644e986e60312259c037014256e4225449389620b2a199c613066511a6b01810a88ab048c07d41fd9f2e047c08c812303fa01021c0c28507010e0e1c1906a88970da495294b28867047c08e8fce87c703a428e41fd9cce03ec0a8c0e90201022e36283e303fa022c0a883db0bae56bc0a4814b086511260e1802287c707f41ed844b03fa0f6c04784a683fb022c0a8810b07b61b4c0fe83e308924d1425944498116042c0fe93450da60f6c1f1808b0c4a103e36b8db487c7022c0fe810b268a0f6c085815103161b4c68c80d3011613a40fec3e3021607f49b583db02a200c4a8a844887c7042c9b581fd0116189436d856483fb042c9b581fc8453050c1144381a802050c181955681970c0c0e1868704fe)))) (q (q (ReplayFast.packedGroup 6 0x1c3c749403b8d8e4dc46d08ef901364c64406882d0d8e4dc42e2802519de00f4247804f008605b41bb9021037614fc08f92bd059a1a644184039806a00ec6d18083024a16ec6c786c71b42023468980310a1e131c5f88bed01d200e4695815925aa22dc8204039a556123c052805d02d6006401c8b5b0a3e48043a486791452183c0d681a90e010296343848f0466091c05293a1225242143d68162814b00e40af8393014a0374a3588f308c6119c12a849f072d020e01d8d8f006a143c3638da117e22fb46a085c50106344c0d88125a3fe366a041c48f0b1e1794041961d00aa2ca416182b116e500ee0f280e923fe123c01a81ab03ca00ec04681a703d6068402e802b02d607cc79d8e15200a00940ea81251d0907ce02e80190a1e07cc5ad915083e70174015816b03e6201c98c806b1e8e043c0918c6500a507ce263881310fe11d431186770e920d2471392f925aa3a52092d2ab024a32b497492a483d70b5c6308c1b19a20a3c79a41a7982e31746678c231e6906868ff803503ca1dec01d81a1210a123c0d393e708ce127c2528409109628a431585e3254a0abc47541a78cd207b451485e30f5a0af20d0c247091e509c04f81a1034e06a406092fb261213fc8e48a292092198c9f3849f0d721ad41c2824b04aa4aac2a983ce82c7058c1b583fc80771b1c45c900b205e1dec074850f0d8e3d340128cef19e6123c0468e2500624f8c403881320b607ac16282c300ba2c6401d8039225107ae7a68025011a38949f18807113e33bc67981f3204214fc2dd81d50b3e3a4c0a481ea83e7123c89185e10b2507ae12394270b2a07ac0f941e5813600d40f287a900aa0f4c01b873b06361d3a1a9c35317251d3e24795f527ce19cc2338679094a18c439283532b521d3a18dc48f03ca00d402a87a9006e1cec26e83d32bea182488e840b180a1ef4252868506351ef635c83f721591cee066923c83cb00d40f2809a8b2719a451441e5891e0f4c3d4859301071374247803700ba17940f2946b14521cec824866327ce129420486b90106509a0f2c48f006e01742318467094a07923d4c6c71e9a4c648ff81348f4700444184135901a41ec403805f1df2402c09a90208f433be4a6490208f3f03642a1465b891e1e54a84879b213e2e5cae3849f0cb64f9a3cdd48708ce127c93a91348f2b00f424790490cc63e949f342ab80be376c71282ab26311e0e80292391c3d1dee28f8317234511be3d487fc8557133497841ab84d209bc6aa4035806a11bc15581aa8edb2004001476b891600f488c8c1d24e6571c240849f08ca31a407495088ebf052ca8b4335866a54223aed119016646023acc48b009e135c3ac80428cd709bc10f9356870f141427e83868cbf08fc23ec0e914c511be01a82ab01163e0c36293711f3d0aae36d803482db12d4247846309f64f9c307854f29a2135c8e8936e806b40a43ae80351fda11f41558093006638847c68d9d0d8e409c13785e126e2401c34391d302da13bca0142ab9f1a56c47f6847d0cbe00cc7109371200e19ac7a4948d102e220c71090070062132c6718ce1055611ba335d3711fda11f432f8033200e388483b88731026073c235465f9f1a00cc6ce826f0d8e409c7108d9d004e01a4403881326e2401caee846a88fb407423e80930cd6197c813466b9fda00cc80e847d1c4240749b890070cd63d24a468815102e220c43a91791dea40747f6823f200e13d42e68329273a114c4288e8f0c4617dc029867300ae0402335ce211dea3fb427a85cd20ee0ca443c8e8f20f653dc428830e88fb3fb47c68d9d015309bc49b40358eba47fc3ae8035012602a2203c64f02ea15ca054d01d1f1a123c9ec915b1e9209a425b93e70c1217dc77a8ce319c2151c18792a50b9a101c2578815015219f481340a9a6e202248038e2108fa11aa01ad01d1f1a02a4ad88f8d1b3a1d740468e2104de4dc424790070d0e00d41878781024601ac4078807101a445c83d866b0f2100d63af80351e911d7e814842d0996110c02f9319100e2034409907b20b616fc147814900423a3c08c813901d206e4a6085b923c502a67c686c70151197e3638f8c81531d7481490270136123c01b91a709ba338c67086872556234c158854311da1e9435c875f08ce197c02e961d019a02a40c1475f99c63384952475d9f1a1b548124759a81a0dda3abc4d501ae0d023aac81b050d1d3607486248e7b022c7b84705804e52b2084c127021108061008b4b058a2cd22b4c4a9271d0b7608a82dc8a5b15542b444eb867e14b2219c433299d0bb617684ea8aa71cf43824333847e0cca0e9c74103a50b8625882e08a2b154c28a410b839a042a1cac7310729003e030800e8d6f0b0456b42078076081a143c061050d06261c281888a2b029c28a42bd855e1ada100c2bd04022c6a3a3c0b5277d1ce60208ee68e6f0d24074915088ab358c22a8f8089d71db427587088e6b50642ce4733836654146e5472d96062c043e08afe8e53135401e8711087203ac02e405b80b6171caa041e389aa00f4388805d24e6078c06d95388e4f2a4402943218ffe0c843fc471d816253a2379c4390de51c6e5088aa9155d1c6626a83f72a251c5638a8bd30fba2e7234bc6971ee51c563eb87d50fa22e6a389c02721b91c463a094ca8e1f0284380470d9f2e35ac49b8f788e17) (q (ReplayFast.packedGroup 6 0xd404980a90096014c36a87b90096014c37d8ceb0196539a025c26d0f02012c0ad40a981521b54711937102c502a604980a90a7e03949b8816b04d21b1c77c85e50b760554a7b828303022ba20b5c4411d563d343aa8c9a81cb024c05486d501c902a6029826d0f0202a40adcdcb080a538c89682bf02d61cca054c053009707943638ef926e21b5477b403b806600e401a803b1c3e4014018804b236619b2025d005009615943378e8c809740141638f46807700cc007803500763854049873902aa079402980a91e760a2c6688ccf009503464ab95330196129498d40a98e7209a414194f71d0a060408a813f148100ee01a853f006611040078039098e034401d80a91b9617040ad80530516179404184f5060604fc06e8b6313c61a4434d888a82b7372c2e0853f04da1e041f08121080a538c45481490e66218c1ce835729c902a6263853f08820184018815b0152014c5be82930b8205540d8931f0a16205440c8889116619ec2d086bd05ba53dc17e919703023a4c616942727410a4e77c8c43019502a6220853f02b6079477c8c43187e0c6201dc53f0bca16ec0548dcb0cca048408a803a8153131c29f844100c202a4029828329ee0604399846b15d22054348888885231ffc1f787f681cb10fc43580031dee0a0ca7b826902aa060457540d18126003a054c78100620184263923901a24bdc2b5402181163602007c6db001e00d401080330152363c6898031099e01846cd80e510e6228427a80d11eb615aa0adc75523990396689929f1b1d02a613780210066003c01a93a7100e21fc3c180a90043003c01c80351fd6360c1378fdf01ca382401880210ba6416430040219b063f7c26380e51c1200c429f826f00be32d41558f2f004a4c644078807101a20cc431881310fe522c739802120f6416c2df867b1fe2014c146828f05260a440ad81230f0208848bd825b0b2e0d5c0dd8475073a19ac16085ea855714fc7ef85bb0496014c010880700d6046407482aa8043017c40995e52916416c2df8e7b0cf60082155c1011cf50396263853f04de017c01b808d1db618042e08807113e39cca5c8ff0801f1b6c01c8035057a0e84072937125d600cc22081ab274e201c405880d10ee41ec09a853f07ba0aac267800f09ea1e821eec4410a7e0aac267800f2bca3d341e9ce9307933f5c7e240e5a49200e415e83a1035603921dbd371072d0e861cb93711cb50af601c82bd26e208fc5318eb701d2329a15ec035249209bc36a82bd29cd0e5e36a8fee866b00f405980b90669049e2da91b92851042625a948709f6122c232872f0a9e135423f8ca4820b0d940938109020a12a460e8b96870b10b409c8377035231221bbc7fd25920fec0dc4349896e1d74a4340398db600e218dc4310fed0b5e0ab83b683ef1ffc0fb87fc846700f427284e10c72008a0d3c49f290d05768e8931a81bb307406e80c48073069c01c80350daa08cc0ae80931b3d057636a94e704de33ac673902d02ba0af66758ce7203e14fc2dd80cb00a6092e091824a8467024ca738233007a122c21c82bd24e508ce36a90091b3e023411942c38ed603be245803d24de127c2409135183a03bc15ec2bd09c206b423342bd84861a0a125d3f3044108ce0018e23004a07ceaf393e283d717843c793ac835b1bc4ac741a7834e12dc01c803529ce06b401e848b05d2521c9398a65183a427c19a41ad8daa02240d641e582aa538a0d3c039249200e40d39187091600f401a826f0daa539c6738ceb1dee407c26a843924e6049408f85c1286a44d428584ef101a35bca438467105a388c25285f7059a1c6460e837703761be441883730005069e01c8035034e1b540d6cef720122d4c71141a7807249240d384b5007200d436a94e71dee402426e850f0b8a1d6c2268e90834f00e401a81a7035a1b5477b900903b2388a0d6d0051de62d4c70f41a78072539c26e803711a60ac43438543056a0e8435c41a187921c9a0b5c0df05e6464a0afd42100a5049629f838281bb427c05f4021851e05240104039806a00e4092808901264dc40af81630d8e037477c41638d8e38920afd37124fa04d63639020824b00e4049848f00724f6427788c90c1e18248ad80350d8e51ac04481250abe16ec2f284ff026a133c06e8efb188630fc77c8eab0e720f748e482690a1e1e945b1815f0ee21e043fb87fb00a649d41d28b870edd057e29f856d179a22843b28763113e4d443999040826b4f642af85e50b7651ac0418baa824b00e401a8089091e4f64a3588c90c12456c8ff84ff0bca336c66f8f47200a3bcc70f850f0b8a0f74134815516c62bf403792f3030103760aa854729c6014a041c50f1c2900ee02994f71b8100e624780350d8e00e4b1f86132c9a119c277803b1b1e36846cd8443098e14fca3585bb0a1e020c05285e481072f244f191c28077123c01c861308ce13bcb1f86c7006a00ec04180a5891e184c11f86792a9246ec8eb92e50e6e0abc164408384de408429f85bb2662048cae0403b891e5934b1f803b01a6026a01dc26f0d8e408409a94351df100e63638035035600e49b88f4d1b42009401d93e3100e203444f907b010647fc8104083a6e20234712803d091e14fc2dd822100a603a409c8a6301062e5c5ac95c6810716ec2678cef19e6142c60e904100464c240a481590396) (ReplayFast.packedGroup 6 0x329c7b98ebd1aca017c7c5853f0b821794094848b058259349b88f131f224d6c266867d100e271c42942c1994e3dcc75e809b1aca3e2c2f281290eb2034c07741298b82047c7bf850f02520af63ad8e60825304b40508acb2c3a51ac060410584ea1e8c873404b801e00ec1c88035085a3594640841d009604147c5878f0bc204f493d81eb096a2aec28091590c422b0a082cd65009610b4094808d1bda03a409c9509058659349b887951e260ddc9ad81a9100e57940828e6082530f246b28f7f1eae48e4730888102a249449ad8f12809710b47b980331bda012c3c785e1027a07ac3fd81290582098c9d882bd07a10b060b6927b09de3dcc47a82511f1e181c5cb8f13183a1d320b6c49f09521c7a094d27b09de2b347bf404b9ee600cc6f68f8b01d204e402582751e262b1c181878d16f1012e27a853f08824e9c1288807101a1c5c83d86930ad500ee0078391006a012c01d82c1025203ec20e808b0812042422a8d628213042404d816d0eb111560458ebb2c4e06ba218d3711ef104a6160803b086212d4094808b1ac61b143ab8d6c825302348c38128889b1cfc2424129811603ec7ea812888630b04204c08b1ee20ff63698f7907bb4dc476742c180763dcc16083dc87df477c1168503025e028427443dd9d7a461c07d8d65023a02dc035880710260f7444f887f096a3dfc2be8e61077e15446f693130a323e421eec1550b7e0f4e8c38f7e85830b041e4c08d1bd90efe8ff8f8e8583359407d82c11faa3982183cf8102b71b14369827e8077056c1df83071ace35840458d630076469c253403b8116358c2608d0b2736224c409889f0076129a183c3bf02b6191407d808b060e0c647c043bf82b6546c07d830707771b4c7cb415b9aca02dc07d8f8b0a7e16ec125404b994e003c01a804b0116056c1d0d51d1ac504a66f582c11cbd012e01a800f0722012c07d80331bda35941608e61025202dc9d3880b10ee203c88b88070bc20e8447a8f8f26e23e4433e83bb0cbe3c4a1ddc451130a55fc7e243a190fe48e47bf43198d8a09fa025c00f009600d2183c0b702d509fe7cb93711f3105ae29f85bd0495056e05b95be8097012c01984c1088203ec0ad85c309be224c0b582770d22342c5388d6682d71b4c22895bf0e1a4dc4253415b811603ec22a8d631f02009c1dd404b8066110407d8f8b1aca37b429f87810246017c01380b7099e01b4403880d0096214a06bc041023a3ea2041c303006e070c13f82fd00464fe4ab24039973246a2007c6db010600e40078e090112035c01c8083001e382404680d31d6d035e01c8083001e38240448039010605ac01c80831e5e360c01a800f1c12023498c8807113e3b6c01b8fdf098e1b1c7f885c50a1e0efa007c0390106003c01a80d7060e056c7ef816b8daa0c64767415b9db6055403b85bf102a206492888b302b63b6c03b8d83193e39ec0e1816b1fa10c1e1d0830686334dc47f743079e5e3b6c0aa80771fbe16fc40a881924a222cc9ad8d8302b73b6c2be81cf1cf5035e01a80390106003c1cb815b1fbe00c42b291fb01ae39ea160d3d7100e15fa15fc1b300f5020e36d808282bb54642829533038609fc065815c857b4b1c9b894548557171415541aba64a4b6c080416b8aa204bc9928598810700d401c800f0106329c25c91b502d600cc0d587331b82329c6e58ddb0b8a508402995172b4a20aa0b5cca7097246d40b542ab899e151408982bc8547159439c4293847e298a0b5cca70282329c0d580330e6605ac0c0815f099e1b54363829305564dc4749854505450af634a9516855710fc4358e910226293a149d6091ded05ae267816b05261514a1080530547044c34a920485272d4c74241ab994e062601981ce82d73aac163873882074254992953b030d020e01980350126020c6d18e27004e4f8c403887f0d8e40bca4a902d26e248e4806408382d6003c0498033006a062411f80831a2611f40498d8f0cce48e469580d7910e04a42a8881b020616fa041c23f00661b1c23e826f047e020c0d580d68107009c034880710fe178470a8e250106131c90691d308da17dc27786230276471490986ab2b45035e029802704de01a4403887f27ae48e46678cd120163a1485c80d7025203a4b08957325f20c1c92741aba4f613bca168250831305ac049818926e24bac0b5818926e2003c04981ab006600d40138069100e202c43b81f300a61b1c7128f4d27ae0f4a0f9c80b10ee49ec2778fc52b0106260078093006600d40f980332512009c04981ab00d2202c43b880710fe062401381ab00d2202c43b880710fe014c9eb92391e760f2474241f39b1e344c1638d54831349ec2778fc524723cea0b5c16b0066388c04994951a2505ae01a816b001e00cc0d881f301262fb45f885e101d204ec15186c71b4244640e18c1d013e43fc89481b9175a06220f9c03d04de009c9f18807292a070c8e984ef24f607ecad941b1812606ac43586d5241a367a0b5c093006605ac68994951c4505ae01a80930daa367c804802703e5039627a92bb247100ee29f85bd09821a1c8a2862f09aa0a3c35a93a50f3a00ac39a400f8db6003c01c80350076024c1cb80e51fbe056e9b88eb681cb3fac07280891c1103960ec8eda809741ec2b5403b8076012c054c6d50d8e407c9b89020809700ec019800f0072))) (q (ReplayFast.packedGroup 6 0x10b4363815b029203a42e740ef9fe203bc7ef40eb8d8e402a054c08d02c6014c0548781024609bc035880f100e2034363911710c6204c83d900b1fe2416c14794e7058a123c1ce879106ae129489f40a9824609bc2c240a5814a00d40b680eb085a44843c780a881d7014c01a80a502da09bc46b81b101d6203c035857f0236461c73d40eb814a00d40b68053036209bc46b87ab0bbe0f7c26c8843076e00f4b1280ea83634dc4137803511ae06c408b88f51d2106c69b880350f56177c1ef84d925ce339c80f887104c2236c0d881692a721ca423c86870d6905b63d585df07be02340b6842d22421e3c66d90051c3e132c34382cb100e032c9ad8f4682db02340f0816d07c6387a0dac5fd0a7505b60b681b483c3235c1f1811a82db09bc46b87ab0bbe0f7c26c816d199e4014438826111b605a43438adf244e1c2a0dac05304de235c2ef81e1036a08ac8cf811a845709bc26c816d097a40120dac26f11ae3f7c0da8e7a83c34e9c40388f5074e40220dac11702d9029601a87ab0bbe02949b881b5085a17c4890936d0f1a1884a84826f126e0e5a075d3710d0e056456f828f055e03aca84821b059e4db20dac05304d6157c01a88d7023601ac406907b0f0202949b8803d0f56177c26c8159055e06d42a0857309de13d41cb848b290e58949398729236e105c1a5936c836b1b5474840a591ae177c1ef826f014a10b4890877103c206d47428541023201ac406907b0cba15cc27780e90272558c50741e191ae02346e081190a82305c21691210ee21eac2ef83df09b21a1c6198adf055e07842b988ab230605440658dda83c3305c27782fa836b09bc46b87ab0bbe132c0b6811918561a1c06582cb06ba393a052c26f0abe235c3d584d90bbe014c08d878103c23a140358541101a41ec32e857309ea3f7c07486870d6a2b7c0da848f014a0a3450d41e180a6157c46b811b04de02340b68dc1214238240c4c7ab0bbe136434386b50c4606220dac63f0dde1bf48d2831b1c7106262a0878100d6092c4078807101a445c43f907b0ae613bc291847308da002c24b90e70d3e05242fb91b723b905b63d585df0996016c0358149100e124c474415f9d263a146e082951cf5056e805805b1c49056634393ab22f50546012923e81fb1314a1740ef9ee64734704405b87e201aa01dc12f020500d601a8089007500d607e8151001e00d402d80ef230e0562077cded08e20f4a02dc00f02b6022c183800f02a2056c01d803502be016c3698df326e20af202dc15b02a2179401a800f00b61b1401d80fd02be06d40aa848b01de4dc46488c8d03d603eca7b818115ed03be1a480ee82bf022c6f5804118e631dc0f580fb29ee1a9a0adc1510076003c01a8c7f18f63af47c58ded0b8214fc0f580530bca53dc7308181022a083c451869d272904f6a7b80fa81fb04f400780fd006a00ec0a8815f07fa05b207ec035001e00ec0a8813d02be06240b6803302b603f425c9485112a050443a90770a6903f622085c309821b4c0e780fd26e241aca8a889300021b14a638e690d1a530a07ec1551cce5214a8a8545112a224c00586c50dd2207c45180fd02261af20c4c5c31d723afc0198dc709724ee444a814110ea41dc8c08ea282bf05b47c58ebd1ee600cc6f681550882062473081810a8a07849b88f910cfa0a1c97e8825001603dc089815e83c312e40a0815f1ee63e3c2fe8113149e460421f416d82da1cf4020808b290a3e0444a84b910ea41dc0a081e082db3dcc7c58033045615140e78e60827b05440078035058205b4019813d1ee505b601a800f0076054416082c302da0ff463686c50da6275c9b8863c82db3ae46e3844102d90b0e75e8f731bda31ec63f81eb00a60ca4ac342c1858200cc39e8f72858314fc115804101163dc46368dea84573af47bf93051bd907ae26785c10a7e4fac0f588a10cfa3b420f5c1550a7e4fac09088a11156204c44f8ed1105e4c7c016807f0b421a040cd802f26ea0f9420141e1a3023c420b6c06109ea526c32888950d1e16420a8c09300750426045812880971b047c7403b801e012c01d80dd81160e8201dc0dd009600d4260803b001e10740a8809b02da04240da81e12c9a4dc43628f991eca3c6a0f0c0770eb203bc36981e0836b1b4c76181a9a6e2554a0b6c15901163e043628f8702da54c4788416d89820ed20acc08b23fe04a20a8c08b013600cc7b8813d80661b4c218891281bb00d4025803b001e0e4406e951d006a003c1c8803b009603740458d6281bb107406e85e1085a1e3c3fd897102da07ac93d8151011a1c9409e80e903720fec0ac88b101b22e5a0acd4550ea24be48854151a4f6022c27784c10a064e447b841298da63e1206ec129083a023421680e902720544a8480dd2c9a4dc432d8377035206d4ab6822b02b20af63628df482b30464af2815911424b642d7422b8d8a39a20dac0e90709037601e848b01de0c0c11580dd090249cc242849f258a11920a8c08b1f0231e46f585bd0da63e1424781511cbe0464af28807114201ac34e94d282a304e4074815101421dec1b18c65040e480492981b48253023409482bd1eea37a4160830d1cb90b0620e86751d9d0af63698705063104a604584c11ee21b7c7c0404b8076003c01a804b1d7a359420e8ca71ee604a40848f7f0b8a143c55082bc8253) (q (ReplayFast.packedGroup 6 0x18440fd413989a608f45cb413587d20fb4a41411b8aae46aa07ec08b1f0103be0458d9081cb122c01e91352b8e15840d340c189f23f12052c4c31be9024e26080fc80fb029436b80a50f7e030403e808d01de1b447c7408d891e08fc3098fdb0cf24b942118c8680fb024c05286d701de029403e86c30da203947c8407d81de0304052807d0da20efa03ec0ef1efe35947898f8b014a172c9ad8807101a4944409907b0d861b347c88e61011a37b4265803100fa0a3c08d90971f19046e29f8524822f022c6a940f1898a3442060c0c10dae0292074c6d31c1d030604980c081cb4dc47c740c181de3dcc6b28c271bda029407480c102721b0c3688f911f1e4dc47bf80e501e23e2a072c02709ea172c07287610cb103c6b0880f1274e20044058f1310ee51fca8c40f19902021413a815d1e25030607480ef1ee635940138c271bda02943df8053016e1de408d80c11cc2045c0368807036a21fc3618f8f1f224dc47bf84cb006248e438993bb1f1a13bc0ba85270bba03c495f411b9ee61efc7c586970b96425ca6b8e6081df1b6405240c18f7e425c9a992f9216a4b943ef87c30469029604980a481534b8c3d740a5814a00d4074813507220214054919f018232140458f81007a134c24591352a12046c2408c690a2e0ba4251943f11620eea060c0a5006a02a409a8391018203a42ef842d027206e40b7816902924b8c0429097011a058c04580851bd6397c6b184c502be09d43628f1101963e1a060c135006a02940548391212e47cc074808b0742022c07d8085016e01ac406907b0d8a030401e84d30e22046c2278e688183113c72f40a9806a04d41c880a501de02a404583a101d2177c09c842d037205bc0b492e3010a04ec26988b10c96023404284d3116203a440080c121d205946e940c1810a134c45880e90da603040018165aa720c0209dc08b1ee23e04400878f158e3c42054c55f01d2177c09c842d037205bc0b4814925c6021404680a9011637ac5338f7081df059401a8135014a0e4404583a1011a03a405b816d01de37a440090e90526374a077c16d007a134c388808501823dd42a5943f0da603bc7bc40c1898a00f426987110bbe021407486d323a6483488186c509de14bc2fb853104fe4714601934b0a9604ec3c2878b094a50fca9d80c701821c244589455003a17d43a28479145905b60458f8107c61b147c34165826a00d4052909723e602340b28d611a16348c27a831082cb03ec05b806b101a41ec2e489370c9e39720b1c03d09a6122ca8488b1090216ac9b6415f8232439c00286e0815300f426980a911621ffc3fe85f10f1a16ac5bc848707860eb430d944104b1056e3698d7a826b1b6c052c093014902a626980e9037205a44589455018e1c945bc40a5806a02941c88d65015204d47c5815b00a61e3c93d86ed09de12d47b98ac71e26261413a825082b7045c32b41358232195a054c035014a0e446b280a9026a056c3c7927b0dda13bc25a8f73152e2b1c789415b8a963e441c8815b09a650fc2698c81010a1b040778f8e82b702dc0468ded1efe152c1c885df21323dcc01387130a7601b427788071806204c43f88e30dc64e7209ac08d1bda3e44268867d0bbe3e2c09a815b085a320404280e9212e04e473081b9029252942238f73100e54249ad93fd1e25056e029878109a600f40468ded1f22134433e805f1902021407490971cc215040ad8f73091644d4a84848118d2145c17486c108b2128ca1f88b082b7110427a849c826b3e2c2ef8f7f02b610b40468ded212e39842a0813482b702346f68f7f00623e2c7c884d10cfa017c029865701d71e042218541031a214c44088a1080d02a66408d65010a02a49b8815b1f1e4b9c7b940a981523e2c43881491aca02346f68f7f05ee49ec05b805a8153235c7308d65190202142a080a926e23e3c0ad8f73036a03ac05b8771157d056e074811a8153235c73085411aca177c0468ded1efe02a42168135899600c40748139037205242908005264502a67bf88d71cc2359402980b7214206247b940a5806a02946d192eb29d602a208dd3710f5600f42ef848b2a1249cc21c936d0a2e44a2075c4f50bfa0c72054d2eb011a344c1828d8e814b00d4052826f0152425c74a81192046152c2ee90991fe623d481686c7205e4dc401a80eb00a602347138cf519ee4034265868702ca3a5408c80cb20463d3c2b3835c81d7045c84b8e9481530294363902f015200d4052808d1c4e09bc03588070d8e40bc26c884d201902a69b886d52059029601a80a5015203ac137811b0d8e408493d86ed09de12d48e98ff08237014c08d81170d8e425c749411b815203ac36384d32042152ca1f8cef007a134c38891871fe24b9c81580ef830a2e5a075c0eb00a6059436380eb00a610b42ef8e9319de00f4269871104de03a409c81b9029205a40b790e711620274008902b0c4a19ac7a640eb89a609bc091878100d6203483d86c7212e3a4c2a0857309de13d47f880e9091644d42338c692a1102a605480eb00a604d437684b50d8e1e3c1378ff1158e07cc9d340eb81d602340b140eb84de0234075811701de467ca7940efa12e057a075c26f0bbe02340358807102621fc07591cd2042152c08d909901dd046e9dd91d30a4e148c8fe40a98152046c08c81652aed046e2ef808d04de) (ReplayFast.packedGroup 6 0x49a0cece0123e2000a049c0090126003402041619ae64d6c79040938126002404586c502371b6c7c340938d8a00240458e1b012602546cb409381161744004811f0126405c0b086d309de40642478fdb08ce3d0c2fb827526b64a0c403868f0369024e004808b098a11a47de8cd3031603cc36990190a5a58d47a1935b100e204c82b91bf26f63a2a027c1990056471a022c3ff084210bc2fc4009801a0022009c32d0c1e1824847829103ee11bc17181ef254a48443cc83c72c75003604c807c8013004c157804f007a122c04a80090d8a00340228f54801b002400986c520663c040278e2b02aa171c67e80951b520b94049803d09164d6c13a8807101a204c41686d303fa00b498f9385048a003402e80df023206742fb86b710610116995801584f2079a004c095009e004c079848b007a02f436282e500124cac08d80151e0a16f429f822b008a3b5200ac2e50012122c01e80952656046cb2681f10029046e04a8daf0c76352460381eb048235f2004c0f3091600f405e811b001237447828eb30b7a14fc9ad822b100e3b54af286d3107e3c1c122805d02320e649bd40098012005413a818e802b047ca1a8807101a1b4c83d903b04fe38c2004c5d1023e00f42458645048a017406f800904ea06e47ac885d0a7e00041434009891600f4122805d01be04642fb809308d2174408f805f017a50d4941880f100e20348c187710d1e20cc4099057105a41ec0cc819f02920ffc1ec82590a7e055422e88911c06185c2778015001209ec3cd883103ba4bb44ba42599c5e0c3c8df827b1d3a0b8c1cc8365053e0a74a8092790795046e04a8d4902361932120c28503cd07c613181e7846e00f40d7c1c303e1046e2e882e501e6122c01e80bd048a025402e8daf0c76301c06f811902aa07ac6be811b033220ac414917904fd046e3078609021e045469984132962040a08cc03d09164572009c48b007a134c240850b01e6079c02786db0d8a004c7cc8da91e02175c08c8363050a3f3c0d7880b113a0d74369903482331b140098f010bae013c71580f303ce36a436d8f99091600f426984810a26145c2859135017a3d549ad880b101a1b5c44e882d03fa40e43198245211e017406f83970cf2183c90887a70ffa1fe42d387871e3a10cc08d819902963a62009c0f303ce013c04d838504b21b14245803d09a6120428985170a1644d4079804f017a004c6e88eb3098a4d6c13a85c910161b5c44e86d31e163c1c2968633048a423c02e838901be20fc1cb815f023205240e888b080270e1412c86c501e600f424585d1074209d430b86d3000609141c4805d1cae037c009800b04810e8612c86c509a6013c01e848b286a201c369881320ae0e84718940d098a46fc01180a11d3d0e8612c9435101a20b4405889d0ba2047c1c2848b007a134c24085130a2e142c07980bd0a5a091402e80df0332067c0a483ff11620e5c0e8438581e6079c027809b04b21b14027836304c60a14219806b24a222541c28d7f1ba10e16027836304c609643628285086601ac405889d0da60e147188fd9098a11a21c2c5d10c260e120e8c6790bee484494187b30ee216cc3fc81d0872f122c3a1879b09de14e212cc04f01e6079c36286db1ada0d346a48d1b0a9a122c01e86d31b66091402e80df04b20e26245803d017a04e212ccd330296150408a8258870b122c233803d09a612042859135046e1d1c011835d0c350dde230872f07110d8e245803d09a603cc0f3823726560d8c309940d03e30de40f843638916119c05d81f8809f023c15780f3011e013c28b848b09ae00f405e9469055a22c21aec48b047e184c7ed82930cf213bc94b42ad82fa0ab4935434d8b92175c6a141e7891600f426984810a2644d405e84b711924f642f6872f03ce1c221a4c1cb29610b86a0f84d509721a1c1a081c305025044170431d89720d0200bc01700564c748a74311a41e41da0bfc54b09b20c942ed826110e21eac28b851302fe508c188431b8b0e1e2c1c4431187da1fea186c0330ed10c1e36289d6860b1b146d743018d8a346c04582a91a210beea8a8f3e85ef4e8c11a42e98d164f4c52594f085af1b4c6d342cfa4b63f248c842cb8b8636b2162c6d31b290b0e13a82771e410b0604586c51b2d049e04586c5202502f63a0844c816312d42818428815b1b5c1c89493055d006e00d80b1015a02d4093401b80360dcc2da80bd28510af63698df2855f1b5c01a40a5898a02920f5c6d703d50a56928881f2a7e47ba143c69d257909fe73581b484b31a540cc42518dfa4a32125c1cb04b5080e27f934a808b070c7da827b27a6080ca008017008908f6277857484631e748bb415782ae08c211ac6d71b3108c626a848908fe08d20abc4d909122d54317847f0a2e144c0ab86b510961ec411892110ce506e613a81b8846b122426482d6845709dc12541f38f022144587928283c31b5c71693a31c6506e600182a91bc506d629f8ed083631d241a641ab8da63b820d3c365014204b4a3e8c65214d0626181813f0a1258da068c1c3152603420c2c3030de90076145813f060646140fc801d00aa02fa0bac303165a57ec99293f9297a0cb20b7c1ab2bf505b6435843f02da01bc527416d887e21ac575416982564d3a0b2c78102c7181c7e2959d10f6126ca7d415d8f7e00d209dc03702ee))))) (q (q (q (ReplayFast.packedGroup 6 0xa4c06f81e3290107ae9b8807d014b1b1405241e1811637ac53395450d4d037607880dc81fb191418c80fc81df03c401486db01dd06a60209371063d03be03e81a9008102b636d800101160f747b8402981e2078407781eb00521b6c00086d30c7a0ca453395451ccd00a600d80f10052078401981eb00fa548c05641eb803603c40f5412785020622014c0f103c2006c03e800103d61b4c00180290db60c3431e84c5024d07ae369841083c303c40f041e9961601645a841e180021b4c29441d38bfa2bb2078c09501e2061404c801b03a607841a6808f015a134c9b88b970526153428580df0889078e44b889d09ea14da056c34d0116000402080ad1a223f0427984f5112a34a48bc855702c221446b941e1811606746c841d381e204de11b9533026d03c60c28099003603c40e94127aa523f02078c34d01e2023c09393710a9a134c01e87110572107426f889510ea41dc6848d37065204e469041278116049a078c08b01e1074e0c2809900362ebc1a682d703a619549dc41d380021b4c86f418582d600040458d8126e212820b5c0010c9105860968184824f02b4a9e8d5281e336449b88b8c815b12fc078401b8a9602b426c831d0036022c093952300372ac4056936b015a0034000801b02c24dc415986d3031e0c4486f41618036045c020808f20ee21dc44b808b20d6344200dc00100364dc432440ad801a02b40b0950f0d8a05ac36d80a580663b1478d80a5291105ae0008ece82c3129c056c0ad05a202b4006800102c208dc3628d491b1618ec835889510ea08a40a183f4815b2ac40b0816b0159067611b8279045e46420b5c237000209e48c8822f10f9058600680010d8a35246c5863b0622357209bc00110f902b655882c0804300040458fa88037000401040098a2644dc21387f88003000403e80090036022409b80d3015a002400d8137025300f4245927326e2046c094413780360004056800926e2524ca1541298f3e146a08dc48b035a08cc233401b8db6006a079c67111f1006e056800900024dc400d82bc815b1b6c000808b003600240568dea80cf135489a8635007a122c9399371096e23249ec81d3046609f484f943b03c5006e000807d00ee006c032809a8037002408d84d5226a18d403b8067007a122c939800100fa03cc00d811b0db60004a8e411b8236151c09b411b8116000408d813722b61b6c094415f83860a04275411b800204dc15784b702be058423284630e5e022c000807d01e6002408d86090db612dc63c84148237157c08d800100122e2419b86db01161a9a0b0c08b091e1b6c000812882bf022c000815f22361b6c7c0415f81160004247815f1f021b54808415f823613142eb84df1126204c24784b70116015c0af91df0a0608b40a080c729461cc4189861904a20a3c359938482bf0d1c004413781160004093411b800201f4020800926e203be03e86db2a59006e25b88c927b2074c13e8335183a427c00d80be80cf002426a91350c6a4dc4245800100fa07a425b809a809f052c40e4001800203bc032808f00124dac13d8cfb2b9a325c00c83570da6013c245937124e6024c001850b0132009416a806724a2225408d8dcf290a078208dd37100ca0b549b58003004a019c403905710261354262811b0dae04dc8df8d6f1d424e8c74d4137907e3c24451816082373a5c77f814b0dc9013e3698001011e013c045811b1c31013e3698009000257340e58cfb26d603bc262808b0132010408d80031d12013c13a814b02bd046e00495cd038e00640ad8137091e0914afa805d2b9e1094999404f8006404413a84b5009e07a2000c6d302360024000937101de023c9b5816b1c0206740918781101a41ec16d81e082d703bc369800900024dc49b58003004a046c04c816b0baa3b4a0b5c099023603bc369800900024dc49b5806517161b5c262846902d63c240b0d3a31e05046e000918700124dc404786d31c5203bc26286d30012000426a803d091649cc285937126d6024c001935b100e227c04c8eff0dae40dc9d1811b22ee40c43ce81550b45046e004937126d6024c9d18ba88003022c00080ef011e00249b5811b1bf6376409193b701322034020852b20f6231c234411b81de022c004936b0002019408d81610132201c40680410dae41ec08f86cf04fe4e8c187411b81de1314234859a809f123c35680028003022c04786d30002385c8ff8e1880031b4c07780990082022c004936b0002404479e8fb9091e09149ad85d70dae0474403880d202a204c41693a3201e0554027931e800303bc045800926d60b0c3438fb70bae131404591010002009417d40ef8012046c0778289026e055c045824504f60a84af18234823703bc1448099011e002467d811b0da6351c68c84f31a61079e95283b307561be208dc0ef0512046c16b415b84f60d8464b410b82aa106a077c0ef26d60022077c099023604dc0478009012a056c0ab804101de042c0458be717d234440f582f71b25056e0ad80090236026416b808f0da62ff45ff8d471a3207ac6d693a303cd042e6a7810b1ae5079e369840e823700249b58009023606e69b88092823747fc04580950589002604586c500121b4c08d9345230e406208dc6d30d8a022c00491ff2032024e25a926e8013022c36280090126023c08d41278db6358a049c0930012) (q (ReplayFast.packedGroup 6 0xa941874433854a07c2204c6c105110e1e1728f2b01261ce204bc27700d9020604b8001081247fc55884332842014c25c86c7083a07ac1d583ad074e02040a081fd0d860e4401a85db0a96134c1c3858888671a84767443182aa0b02204cab10d421b0422c44078daa07aa1fed42100a5000600083a0879f51548249190809709e40254387a3aa0e1a000c0010d8e05d2000c0972c3202a4000825d085e4d140c28409029e08ee13c81c32a8e488428e95bb0bee062c21285bf102a205c40c8875110620b4229823b277509760ce82288003025cb0c80a923fe06140d482450812053c0c583fd028652d413d83cb080e08a4246803d14c6447401480e7065a10647da8361053e072c12e8001079e578c25284b101761e242c4934b0bcd101e268803120ee4bd443943fda3fe06141228409029e101c1fe8053010208a4246803d14c6447401480e7065a10c41b5c36b26a510c60c583cb084a10240a790770d8621cc1e488a300360d8a040c2730cfa1104268806100620b1c83b88c510e61dfc3ba881310fe214c9dd939d0a1a189c352888f0102052c2a4442f8292052c7e883ca812f10b421782d5012e1b1c1d9442f874210b600683d11562068636382e4800300040d0420b8002082a214c00129810d160008344884b000486d44238002490a210c00129b5106e0008cf0882f00048154413800233a2208c0011859103e0008cde80a70004029440980022fb2203c00117d5100e0008da087fb00045f743f5800233721f8c00119b10fb60008ef887cb000467743e3800230621efc00119d90f760008c5a87b3000461e43d78002317a1e9c00118810f460008d408797000469543c98002368a1e3c00119e50f0e0008ce2877f000462143bb8002306a1dbc0011ee50ed60008f90876700047c543ad800231fa1d5c00118f50e9e0008c80874300046cd43998002407a1c4c00120450e16000901c86c700046ce435d800240a21a6c0011de90cde0008cb4866b000465c431f80023f7a18ec0011fd50c660008fec862700047f9431180023fba187c0011db50c360008e08860f000465d430580023fc2180c001204d0bee000902085ef000481742eb80023e32172c0011d790b6e0008e9085af000477d42d580023bca168c0011cf50b3e0008dc08597000474942c58002393a161c00118550b060008e8e857b000474642b380023a52157c0011d090a4e0008e60852300047c7428b80024092144c0011ded0a1e000902c84ff00046724259800233aa120c001201508d600090068467000479d422f80024022114c0011b1d0826000900483fb00047bf41f7800240320f8c0011e5d07be0008f4883d7000478941e380023d3a0f0c0011d5506ae0008f46835300046aa418f80023d320c4c00118c106160008d8282eb00046b2416b8002367a0a7c00117e104de0008e24822f00046e541098002388207ec0011c4503be0008dda81d3000470f40dd8002305a06bc001182902b60008e148153000468940a58002389a045c0011bd9012e8ea82ce808300040254039800201f475e402f81be013a014c1c701b90086210829f05c5007e01e84d30e2204ac94e80a10aae4c940b98038803b0a2c00e8f530311006e26984830c061202000c6db003600840068c27003e01940008029005e067404d402f81160a946f5400180360084613801f00021b4c5af40298036008400f82a5100203ba010c6db0002007c04580210052023c1fe4029800203a49b88456804300041048e06803f1b6c00d807700ca007c03e809a803f00a4010819d005208dc010841d000209e488c82cf0dee027c11b80012b76070c8c882cf0e621a2400f9311053e48841964029804200a403e802f0da601049b880a480831db400d402f8052008400083fc8053006c15280210036010401780ad01ae02a4045802881af035c01284c52202091400085c308fa3b7a06bc245000211f475340a9a1aa4d6a020c021083a006c0178041015a00f4269848d090618b43198b970a2e144c9b8871101ae09ec12280010dae1b14801842b015244dcaf185a510aa0a7c3a4821481af022c06b80250051035e2eb803d09a64dc41228711000201a440686c5105a3ecc08e813914c63a0406f8b44815b0104017801b098a175c0a7818e808300840209371000202641754041813200040d5402f8036022c13a86d3000600a636280ac8043006c0108029021201f4000808b1ee23aec2628f5f047e54cc05b40298042006c152808b00024dac014402181160004010807d1d763c441888f70804303f400d82a5011613140008f2d1fc632bc659802526b6201c4068813105a1b147f38099008205542e3802d263e01fc005802f27ba39e467d802101ae53840cc83d7067647da07ec01b054a022c00086d71fd24e8c014c6c51fcd006e00d8029055d03be0008437184e374a056c0011e5a4dc479b4029812a006c1578185184e00a405680ef01fa0c04ade86c881fb00a40c28c27060202b40778029030a1b1407e86070d9103f608b93711ab903c6096817481df006c014808b1b264dc418240dd8c660a7410c40ad813206a4014c01b00521b6ca8d8137015a309c00d86d3031e0b2c68c8b1320ed02b600d816b00530254157401b8db603bc078801b005202b401985d701fa03740f09371060e134c5cb850b03d6) (ReplayFast.packedGroup 6 0x12dc1d38085091e4f9c9ec860909de4a940c6829302564bca016c001001a2cea014c12d02ce008613d80a126f657f41b4812d06ca12c42ac829f1e5251f412f832b00f1004e2ec85cd0711002e13d83a28003002c0008021005217340169257023e19f46ff82b9083a09e40e195bb0bee004c1c993ed14a6014c17e94ff053a0cb41528306805b08e400a81c304f200840148001023e08dc350867d0d8237fc01682db100e204c3618045050d005611b80152a1101160e1827927da0e4c12c82b9083a08dc117864120b60a3c0488bb6805300040149257085a067492b800108b2008400082a500b6014c08e804480b7495c18382b9083a0ba2022d257060e0ae420e82e900a609dc02d80c9021500a622b80010d82113c36080010042461c1178b53051600a4ae5402d80d609dca008052805356ec13c83cf0bb6562c02982770162030200dc2772a66014a009c2a505a1002e00d8001001603ac05c82b9083a0084268867d26b6201c009807b1bfe06d41688307063204e4618831e8027000400d842c801703ac247801b0172091415c841d00020084006867d26b6201c022803d017a00a4a84911d01ce0394196800b0bca196c08c80130d8608f2005c2452a12037c247803d017a0004010935b101a20b4405889d04ea0ae420e801b0d82134409c820309a614b45cb850b0016047c2e68199033e0e5c0a483ff03a1002e9ad8807102600b4406882d20ae203c4198275004a0fc41fa82bd0222052c3e48fc3009e01fc0cb800b0bb21adc07a81db03ae18144c84045800200849ad880d20f620b4403881304ea19f424782450572107400680610d42048c05080ab0bca06c408f85cd0d8606d41ae83c3046a011402d8e73029214f4afd810d06da4b1c71c41b1841222d41c240ab8002123c010800d0d42155c5bb937b00a6108436180ab0b9a07ca055c0a1048a0ae420e840f04120e2402d8149212a06c407380ed00924cf405541b1891e081c0d8915082470004010867d26b6201c409812318620aba11ec389036a0d720b0c209070a055402d4123a55e37fc10440b9800206ac21980010042173408f824505721074268867d1bfe0b1405c81ef02aa09cc0da823310524cec53140b98cfa123c0c4855702722ddc9bd823300a609dc3c086c32506078c2fb80b9047a119a075c01b0d820004227839900060004010802523de201c40984d120ae46fc16d880d20f6173408f867d04ea06d4145855726f6014c3c08851250613bc2fb8467091630c4117401b80020a9407586c103e20c44122830705721074010800126b6201c406882d02460c7c01e848d0052447453180df01ce0cb400d836b05a1006e18382b9083a04440a588a303320c642ec801b0625048e9ad88071026009499685bf021755f416840eba30e000401086c101d6044408e8053154247fc16d40eb8d8215ec010800100ca08b48ff80c1171608bc13a805b2286030611780c905b5012e24f926e80430084000800d086d008600080650042495c006840880030254060804b04ba134403b8001001a0f442e680eb09ea19f40c683cb0abe030422881d906c6155c0b0805302421e04ade8aec8097134403b8001001a0f442e680eb09ea19f40c683cb08a2157c25d80c1046e01840b585fd065e048c43c853d20f621440258052818303ac04a8077004200040d484f506520f2c2e68a8f018212b402940eb821603ac92b838684e7110c03083ea831b04540a596232a1903ae17a80eb021702540c240eb870e025401085cd0cfa053c0d48245091e0ae420e84d101d608a401e8a630052447406f80e7065a0a7c085805304f61064171410b807a053c0d4848f024209cc1c6849f0902142c085836302720f2c327814b2c4503ae04a867d029e0ae420e84d1088600c4075818d07964dec251861c831b0634083c8151f8503ae24782b9083a091404a814f00c2014ca8383630cfa00c4268812101d60f2c5bb852d0f0209cc2e686c3079202e442884ef08ce17dc25794be8173123c05088a91142445c409869f0b7e17dc0a484670cf2041c3a480b922a10e363c0848f27ce0fe42314387812a586217ac077012a0002025d3870956012a177c6d9001d0ba6174860b27a5002639f800881a30254068416f825a05ba0c9c12b03250afe26782be803f1bec00f416584e6059214bc38d14d10836263911481070d440414067a10e111a023c6fb00cd00a60238028801f0ae400741a1896215a2091c4411115043e17786f8807f136c01f40c188821344030867d08a901ee27a8441004a19f413a86070181008600681a1001a0e1c1e886c105120b540f0867d088a01ec39c935b101621dc36182d700424a54187402183c24d6c406907b101e445c1228a6301ce00f488e8275187e0efc0728633065a008413d805302461e0434f85f708ce04642778139041a15ca03dc2750cfa0ae41ec83d309a20184221803126b6203c4038863102621fc7398a150d86416c03d853d0a820d341478297029220fc84a94830932043c1ab80530f021a941ce839f08ea0bd42888a3488b30a9418f44578d820e6222ad4491f8910b6152831c870f0e1c00681a1061e0a94216445390020eda227c2a50621111e468874b018d0e1e8ff844700fa0e1c1444447a3fe111a226c1ef058a1594119444781321022222c48f086f))) (q (ReplayFast.packedGroup 6 0x140c8c382292bb60d8c982853d0a8a00ec1e54015802a06e200bc0170766002c014801702ea13d42e6807b00a604843c0816515da07ac2fb85fd034a0a4203dc32900f5005e0058081012a002c0008403005213d42e6800b08a212ec19480b107960d8c0ec822926e205ac197887920f6214400b40b186520cfc1e5402980520ecc014800b000205d41da83b701620bac02381d903f9011e25b804726e249ba058c00b02ea12dc00083b50b9a02c404283a7096e09f405e829103d629942ff81fd0062132c25b854700a60cfc2578107052502f625b848f27ce182495293d88163255c0af4029801600a4040c095074100a604a800b0b9a000403b8403030a02042f2836302aa133c01481d90452122c01e92730a1611ec457917901564fac27f84e700a6119c0d6816f26560f2c02d80df092902ae245851b01b22bda014c001080600a40ec8228803308dc00c408180160204000840301274e8c0b5808d8da20f22040c00b0002100c01482290002100c9d180010806091424785cd079217a43bb84d901022ec43c987210c1e19e2040c6850ca501a69b581a880a317fc082402fa18601aa014c2f102ad002e014800b004e000415283b50526044499692e703fa4dc414840298052002c013841d01420a941d3911903fa2d4c1758557005e24dc03483b3009f217c40340298052002a025c39926e20822014c451054a114c0f5401799f6014a005c0170002002c027806500ee00a404d402f84c603c405b4029a6d600a2016c27700fe41f4a1a4029846e000420b8029059600b417d8381230e014c1208277019100b60a580010b9a064414a8241105600bca84402980020f1c0d1805300520bec88d850307de0144934402984ee0474035880d20f6201c43f80010b9a01fc529848b0c8e4e74120400b802e1074000807700160c1418381f1087e0c4413a935b0bfe201c4098029063a00b41688111255e228c18f831909aa2fd4189817f04c221c43d584a50a2e43dc1fb8adf065900b60978fd10aa205242df831f007a07eca5a926300a6047453a4029a6b62034416880f1066201c18885ff04ea0edc00083050abe173408f928314a61dc43bb877d00a60c4c040842b05a20c84050812d28aa02fca2180c48017019403b809b083a02340058029045a024c25a8347089a00949ad880700964cb4016823480970abc5a982c080530e640d5827526b617fc403880d105a06ac012840f00520af499687c9041220c424584390436012ca84805301ce03b40ad832c8097052c08e93d723da0e149d183888053204c20781ab0052082414c81b08053122c025803d090210e408d81fb037620c410d950901ce03b423b82428017023420e811f00164d6c035818904c609dc5868c9700a6071c0e5836706c2079a005c08d083a201c82b880f106601dc34382a10156014cae6802904f6056c00581bb038e072c64b8357280e0b6c1628411004a09d42ff92a503ba0bcc08740ab901a41ec403811f0b9a01fc5298851091617dc27791dd093e514411985ff045d02360008417031e17fc012808d05f608b404982cb265a0902046d35b101a20b44078833100e09d400080770b9a047c9418a530eee1df4029808100520b2a040c11f20ae00940a594070f92066c4c881dc8033184c1d4808c802f10740008077002e0064027c30526d60eda00cc23f00ca4d14247861301364ab416c80530666047413b82d300d6023440682c920f601fc17d4017883a000400b83b5074e0edc0f5937123fe123c012935b03fa0ecc996880d099600c408f829320f605c4991807f05d6052407d852d2bf5005e0008245010247fc247804f01be298c02e8019002e02ac122848f23fe037c531805d002e0064406907b100e1a1c150825b2b9a098c029811d00fe05847028208802f00ac000818f05f60904012935b09960644403880d02e20b2c409907b0602005c03f812d00a50206032830503e24dc4012935b063e4cb4403803105a2204c2df931f02920c647e8830a809f191420e807723fe013c040804901624d6c21181ab032250d41628277017300a402940b1810203b4073841d009e47fc406907b048a123cafa937128b20cb40ad8053023a09dc03f81610f6a07fa040c41d009e123c8ff824500ba006404080aba6b606ac68094348103123c122805d00321074027937123fe203483d882d2b9a2c340298263023a01fc0b093a30026575c1c4407f823a173403f404f891e47fc00083c7031e0bec9ad85cd023e2034416907b0332013c0a4815505960c0429695fb00a601fe5298b0f10a100b608888a280031b1c0168001007101868c788cb017d01060508b77056e0c9c0a9402d8d8e01fc0328077008201fc030802d0cfa000426883b30b9a0202030c07f00c200b433e8001010a114426883a70766173427a818d05264a742ab817902e602440f5816502790246050812b02d22e6437a94f5065a48040e0837880c3019403b8061008200b433e800109a20bac1d985c5010313d40c68121027a0a4a030c06500ee0184020c55f00810186016867d00021344030844105d60ecc27a915280ff00b4000800d194d01eea7b829280f32d4c0fe402d8d8e00b202dc115023e0f2a022c14b08610106a878080805b00b400083b70082000403280770766093404040418002173433e84d10082) (q (ReplayFast.packedGroup 6 0x9c14493710e720a9401c880104de0be42b281e1241a0a3c1a6823f243617dc3438ab9083e475c1ab8053084a082c17988608083002c1e8830f001e0a249b88739054a00e40278ac8801f0f4415294950071002e007800b0572000403b804100920bec03485cd00a607941808c1f009a028409a812b10110126020800f00160ae4000807700e6014c21d855d010212e40a092b700920b2c57080670602152c2ed8dfd0b121f9c8b485b109a64382024c55101424c9403040418002003c1f283c700160ae403b807500a61014136804905f6173409081e50f020c04040914d0082013604682ca8083155c095804126a20aec1b6905d042d0126000800f001601e404084b9001601d402984050002003c1f283c7057201dc02482cb0296044c03383010a96176c0a08a45160a162417387850f160dbc27e85628093020425c800b00ea014c2028001001e0f941e380770aa204cc9a98fd1264a073c95b944f0142094c12781730bb607ec27e8b670092013490090cd172501d6007800b000201a403a80798db20bda034c0810a8e003c00082fb00d20b2c194830480d3000400782fb29ee0004007800b080609bc0348eb5060101d63c78093010212e40a28dfc80e7002c15c80772842026a037c781024213d40b1406782960aaa025c2b9080a1e040908a6d14f6088c539401d822a58bc8608580801f0074007800b00ce012c02983450102011c03985cd096e014c13681e500ea136413e83410a7a0f84455882f0ebe0b0c20880bd00dd01d603b81810bca083c1604073880a0af4104814b255e205c40c8883105a0f6ca8b406f8daa0b6a033c01d001e01dc04084b7008e04ac03a804b00a6223419f85e50052064c2ad905d00ce0484526406784122d4c1c2404b8102151c00e401f8142112c18181010c1a07141be81f4803b003c00582b900ee007c03d809b003a19140338053068a1014136806f0096173404687810b9a0b4427a816510a22bb416288a90bee08fc43182df03f1012e029826d080a0d1415c807701360c7402582bd255e052c40a80bf10ea01c4058406f80de01cc03c85cd011a0b4427a816523020b1203cc31d00960af4957881510ea0a040484067a6e21364000807706e204fc141807509460c9403385cd00f2052c08a854101820ca40f8831f04d2132c16e8a4114e61a542d485810d7a29f2060c115024e08fc27795032a1a037c354407980ee136409f807509460c94252937105a20abc20f85e922ce21cc83b80d10589019e322828300ee0c7402582bd255e205443a907701a206aa00ec00b057201dc04d807b09b2007c007801d00a60d14202826d00f20c741cc82bd0296019c05f807109d6057c0dd88d9035502fe5368ae11481019e005801f001e01ec26c801d068a014c03c8399063a17f420282b900ee026c03780730502019c21f8ae11559007600582b900ee026c09f80c1050601d42518325017e045400e843f018a0c44001886b04d229d2062c115065207c4134922c817f01dc16882db0bfa034421f80bf0589030603b831d081e0e642fe828301a210fc0d580bf84d2087c0f440b182be024683b81aa80f317343c08079011b193c860875e80f30b440e982da80cf014c136831d057a052c0af816c808b03b43a4824705fe109c1aa401f801e002c15c8077014201ec26c8557008a04ac94e8167264a05cc00f806700f2004c2f491490122421419f8073011a03b44428c65261202fc46690e10876187c97285ad2b2a0802046c2b9219e0dfc1004079a53a05cc2ab812b264a4d4426c80a10f560cfc25286b50d762f2c10a8091210a03b43a4825526120f3402681fa80cf04ac0b3801f0922155c095932501420ae419f807329ee4ba4029840500ce10d41368b4880cf014c248831501da2e644429309017e10fc466905d06864c1ca298577071e04841cc401fa53a05cc2ab812b264a4d4426c80a1007a007c38881fb067e1294a7b81c704aa014c196840501da221498480bf299a0d0ca29871b024230cc36c8388808b01ec185800f810212e4007834709724adc0a0800b00ee073c022818100f2179c033840d0bb22bcc1de858b0b1a1c0c57a872c80cf0d745a981f6801f020425c84d507aa01dc040808d26e24adc0a0800b008a060404985e700ce003c20685d915e62bfc1de87d11601024e03c800a811b12e419f81ce8103002c15c8b3a80f70bbc00540798f7e003a034c6a3286900a62e285cd0709005e36a816a8017000401483b50016005c25c8347001600a41758069076e011c03c406980520bac005801700ee073c1498181256e098c228815516a607f49b882e102da044c1fe400b8052002c0ba4029802e2ac4014800b0002100a014c0171562005c005842f005204c403484d901264dc4114814f047642040d4862313a901a6005802900d208a49b8807a80d30d8c163806880f7002c0b5808d001605ac0a780290262114400b80770102154409780a11fa24d4c081807b264a2acc0c385790a0a13f42c192db07261d443fb80bf2b1642a40e28308810300a40058363099e171400b842f079615148ed822909aa020445782312ad50206228887520ee08e40d4407b8aa204bc0508fd126a6040c9928ab30a0a13f496d92010ea2329405f864309220e54375403ba8364e72014c0171562005c0058077030a) (ReplayFast.packedGroup 6 0x254054801b0002009c0778061046e09e414f919507d20d62030c001004e03bc0e1800100c2009c077823704f200041dd80dd0e3a0fca030c001222e009c0778063046e0254030818b05720eec06e936b2b76070c13c91912a6604dc2fb922114aa014c33e86c30d3e48043bf81b7035e29e41af932a80c7000404a80a900c20eec06e8111023a047c167805301d2154414280f0804f000404a80a900c600040338027223603a2013c00100ce0254054802504ea018408f806d101e203488b907b004e014c3c093eb021201a409b93a3014a0f0410284ef093648dc23340698002157c3508016804f00042af8017000202540548275004a018408f806d101a41ec403905719f6009c167962f0149009e0008cfb004e4e8c167842906ae03e408440678002018404a80a9054a0c3424780fd091602b4033805300d203a425a80730d8204da039c00119f61a1c19c82cf27260422034c001004a09d41f180d70abe047c00b86c1009a04249d186d10149019e000809501520a94186848f01fa122c0568025039a018408e80970d82201c4068137113e41ec36880a5274604249f5857d01d208b41674063854a0c32030c0010132045a023c04705f5016e000801700b603a415e83a1070a06ac0888a9726b60c74403889f0afa04a4104405b800200a400b842900b615bc45088a51156415c44f88772306018405483cb06c606a42be8fc5045204a40c240618966001401282c5239e07ba02cc35b10b22112027c001002d013602f804900d900ae1588687098e143c2dd84dd0a7e21fc44f820d0b3a05243ce80870d7e00ac8274049898e143c2dd853f100e203444f948b20f608342ce867f0d0249940ef857107ce03cc9b14047808e0ecc000808f01d1011e350800105720102022c6ff0aaa010c4d085ac808715543b38330805b47441258708802f005c04a8040802f005c0208047009202e400b80e90152011c08b8043026e0114247802c8093005c07480a9008e045c2e68043008204dc1678049008a19f40748541022e047c02f848f2c6a03bc0128275054e01b4277880f100e118c23391171ce6127c2fb86c30d3e02b45cb80a50ee21e6c21587ff10aa16942f24049802e011c16780e90a82045c2e680a90456014a023c0990081011636080fc8087005c054830d054a010600b808b00671b1c09b4017811e005c020401f809e014a00bc07d002e00cc1db83b50092010c14991e70bca151c8f382eb025a0b942e6867d074e02140ba805f023e007c49681eb142a09d401292ca8087151c17285cd02ea150408a8063074e02141da808303d609d49ad9331100e13bc739804303f9005e03e804906a2011c00b86c70112100c1e3803706e2020c0c78045009a0b2a027c1c7034d01161ef841b006e047c137806b101a41ec2e694d30ee65434416880720ae539c34c848f059a20c40828011037e0534960867110b5010e01b84d7091644d42338c6900ba037c07380ed240e00ba00bc04700660124182830706a200dc0448185002e013416840178a82018c183808303e209a433e85cd06a2005c36c86c1100e0c4c1888e73008a0c7c26b848d172e010c2858633009e0ab428b8215007d013e2f28319138e133481e404d834e071c0fd4049809201340448174809b012404486c70805012602984210066014c02483b505ca0edc05b85cd00d6294c40686c10bee41ec148885109de4892024c26f0066014c035880d20f6011c75b807f091e539a023c6c707d901061d986c705f500f62478fda80631a1c12d9155051a0d9c1b284e2804f09ec64b401980a652d41684017a6b601ac753811f1e61003e20287810739002e00b817480030034000800b07da002c00c8031001e009c17292ab096e0efc61f848f27ce4f64307841500771b6401a400f8d0e00c4005800f05aa0c3c27a803b05ca00f40f08fc510e621fc36c82d702ba0894311862f273a1ce201ec6870032465c147800b001e0b5427a803126e208fc39c912f0bee30a201dc00b001e0b5427a803126d60aa40f087391f8a0b1c439834d10fe136401d403180160a2401386d505c9009e04a801980ee006404d402185ca1b54144401980421364005800f05aa009c1e883bf187e00f49b8852d00321ce40f084cb00624d6c403881310fe16fc0a493a3210217a476b403d8042002c14493a30da20b5a010c0770136002c00782d5069a14fc2dd802707a20efc61f802102ae006439c81e10062009411581d5044e014a010c00b001e0b54013834d0a7e16ec2f283d100421ce426a803d09161204115805319f606cc055936b02350086005800f05aa14fc2dd8c3f00ee143c9dd91db110206cc8bc82210042014a013c30f09ea0f4415291d304de0b92007c00100160fb400784b9068e009c007800b00ee073c41f800b069a011c1514027804e003c0058077069a0a249b88739006248e4443881b039e0afa013c00f0972002c187834d004e1ce416391b503c1009e1878ab100721a1c2fe834d0c8a01dca0882e1030206cc21f81e115f2087c02c8ae6801f002c000800f07d9005636c82d6801f003c25a800b002a0d1c1a640158016005441f800f230e0a8a00ac00f096a0cfc013800b001e00541778038802b002c1a680150e7248e4440925126b64dac0f0402780160f42007c041001620fc1e8830f001e)))) (q (q (ReplayFast.packedGroup 6 0x29b453980178176065450740118036000c007c5030017309c000400586e209c41328174800300040478ecf076e000415886d906262e3c0ae40038036005c1e2801b184e000c047807d061e0edc005818504de0064035880f101a20b436c8313001e0c742e6907b003e0b442a085710ee60e0c27884f7100e415c4198335066e00bc07b819b01be038c070809d0022001420080c30be60bcc0f881d703ba17ec10e400f8032008400780528043006c00b8c270006023c03e830f076e002c0c28019003e0b44137806b100e415c1838351006e050c92e92a125a6102c2dc85db209a0c640a491cf235a00ba00fc0030036309c00c830706a200dc0fd800f003d0006000830c8033002c001801b184e0614047807d061e047c088811d00320c72007c01b002e150c0a482b10016000c6138185011e0edc137807d061e01ac406882d100e415c407886306e21014358917b032e16e41ab80df001e0e741cd831d0ee20bcc2c580ff05a2030c04e80f4802f000c00a801b011e3b3a00acc270035002e044801a8007006c0448002800f54c402940038036001c26e8003011e01f4069953105621b740ac40078002006c04780330081000e00d8089000200cc00d808f00820054001801b011e002a001c01b0a86052402386a1002a00cc047805f0006122c003811f002e0eac1d6829103d607f42ff935b04ea17349418807101a0124017877720ae20b401380e3033601649434017800e047c02f801b0a86052401b868705621a8400b83dd07ae08cc1379435100e012482b81ef02ee4b4431482c4802f001c08f8151100e415c13380250036150c0a4868705621a8401b86d5007605dc968862905b5001e00d85430292023c03e80390512078439c9319043e0144403883f005605dc1a6400380360054047807d0042000c00a804708ce006c01b803d0b9a006c01b802523de203483d882d101e20cc08f84670bee150c0a482b10332037c02e821b002e5324a868007004f006c04782eb02ee0a4a00bc001003600dc08f802523de203441685430292066406f805d0436066c19d880f10660ac4350808f002e0eac1d682750a6603840ed8b71037a0a6a00bc01b023e00948f7880d105a150c0a4819901be203c41982b1000f099c35881db000e014c0dd82f322aa48cc1d780c68007006c00a808f080e000a00ac047002e00cc00d8a21011e01f42478463093e129401381e103d606a408f826f00d6203441680150085009e000801b011e012c020848f0036023c03e8a21029e0f4401b82b10a86469c35d82b5009a4214013821300ba51642f48af106a60cb2025c48f003628840478037004a012c1d38039023e47bc406882d009e0ac42a186bb02920ad40269085072201742e5933a8097000400d808f263220344168041002b006c047807d006e0ac42a1941d0d7605241fd908500ba037c026804b002901363d5815c8097047c9aa4047802e00cc00d8a21011e00dc1d98047081e13742a186870daa0e642478e7107f6421402e94592315010e0f586c7031d00f684d87230c42017201dc01b011e01f41cc841304fe0a24117816b0516047c026403583da4b4200bc0010066006c00b803b0002006c01a8033002e010c1938317011e01f42f2879f0e8a00f48249225049100f600080330036023c03e85e5002e1e7c0218745062e00f4247815d0ea5010e02b8055007b0cac1918317144245440668542806b0004019801b011e010401a801b007705ec2a140358036023c03e8035096e034a01ac01b007a0cac193831700662884047807d290e477484e86150bca1d4401a9189019d00d600d84dd06560c8c18b808f00fa00dc19891c9014e13b406c904d069e00d43df843d173d00ce25a93bd290e118c247803b00860c5c00d808f00fa0c8c21e8ac1064e427419584b51442012c03084db0a9600fc9b7825702f6036c01940618036023c03e87bb0bce2e7c14383910d960bda025c01b096a28842a1832b064e0c5c89c81a10a31010e3df801b011e01843df803b065612d400d8a21011e00d426d854b0a2a0c6a01dc01b011e00dc01d804b02ba12d4231848f1582006c0219487006e00ec025851f00ae1d12025c4db02fa4bba021c01b011e010c02580618bb600d2025c043009500ee25a8463091e006c047803b0036023c03e80370096018403183ef0305018e25a8463091e521c9de8a2109b6152c2ed804526de161c8a485ef0f16186438480a3006e008c1b981c1021d018602584b508c6123ca4393bd003600dc03084db0a964ce42ed936f0b0e00cc2f7878b01aa112430c40618036023c01a404b8036023c1c884b508c6123c36a82868087006c25a8463091e023c01dc6d10db20a42019c4db0a960cc473785b70bb61abc02187b6804f05d420683c88037006c03e809b0002009c00d803b0115009e000802701d2006c04583b90065009e000801b00fa045c01380ef0096014ca7b82cf0a8204542a386610619012e000801b0116012c36a80fc8097000400d807d022e157c00b808b04d201bc18684b70776037405e827d0075009e000855f002e006c03e81170b9a022c140802700a609b4025803b00e2057a013c0010abe005c1dd80dd0195006e0308001004e03bc11b8095003602a2030c001004e03bc030880f00c6025403580a880c3000401380ef046e) (q (ReplayFast.packedGroup 4 0x141c01b833d09fe472400384dd0396008c04f8543003244e42058637226a17d401a821880330014029801b006e0cf4001818b184e00042818507000e479c37e81cb004602d42a18149015e13fc8e48011056241bc01683b1074a30cc00185e90e961c541aa81e307120a1c159821b00a10046247911c800f000c0c5801b184e000428184dd00ca00dc19e84ef000a014c003805b025a02840fd836918ca0044a0e90a703924a92008c03703f6021c12a947c800f0014003801a800b006c001800f0036001400881ab003202240d440198036023c0f5800309de09ac09281ef02761b9c162401186e2062c00d800b003600dc0e180230146027c00180b3016a07ec19e85070112013c26e80d3283a150c158906f175a54e412882ed06ee1c1a002c011000a062c00d804f184e00041a8800309de023c0e683710a0e13fc044828d283a0ac4911802d06da016a002c04f031600142f487ab002f234c00d4005809e006c01b950b0316309c00084dd011e000c1b88005087610d48c787ab06860d2c584805d2a120d1422d845f011201149e8814720ba4d9c1bd40058316006c027808f000607341b880190f2e1cac82e87a51e3a2c240448345000a0a340a3837514da005c54840198036023c001813b01120dc40c58345039a00141468147052e) (ReplayFast.packedGroup 3 0x140c27f8507009e0ac49118367283a00b2005c00b0035001e00d800b000e000c281804f0006141c27f8503003600dc19e85cd0052004c20787ab2392006c26e9164800f006c00180070013003c02740078036000c277800500a6309c0008503000e479c00895310011004620784110a824f6a004c0070006062c00d8c270002141c27f850309ba00dc19e800500a6472400c92a50aaa0e2c3d8845b003e03b4008805d213639c418b85b72b2216cc2b080090bd1007e00d82b10006006c6138001006e0cf4952838b08b61ec428384ff2392542c26e8c050d7e00fc379863121a60844057805c8033000c00d8c270002))) (q (ReplayFast.packedGroup 2 0x2c8f3800f079600741e4400b8316001402980070012006c01b8c27000202240a780030a0e140c19e84ef00b6002c9bd400f803600dc1588003184e00040448507067a13fc0a791c91865002e00d82b1000613bc047818b00b60d240184009803600240014007803600dc19e8003000a014c00382630016) (q (ReplayFast.packedGroup 1 0x2436c82d7002e001c026400985ca001e047801a800b006c0028053001254c400d800500a6001c0048c270002022400185030742023c0ba85430292) (ReplayFast.packedGroup 0 0x68005002a00040018503009e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39640 : (runProg 6 (evenMask 217) (s39640,get4 s39640 0) p39640).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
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
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1075 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1081 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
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
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 46] [58] 0 0 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 29] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6487 := (m.poolC false [23, 54] [58] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 51] [58] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6667 := (m.poolC false [45, 54] [58] 0 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h8 h36 h38 h44 h54 h56 h68 h72 h74 h85 h104 h108 h118
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u74 (R u68 (R u65 Z63 65) 68) 74)
  have u4 := (R u68 Z141 68)
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s39640 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3322,Z7765,(R u1 Z3 1)⟩,⟨(R u27 Z947 27),Z4700,(R u27 Z947 27),(R u27 Z947 27)⟩,⟨Z1614,Z6088,Z1614,Z1614⟩,⟨Z2557,Z7124,Z2557,Z2557⟩⟩,⟨⟨Z326,Z3644,Z326,Z326⟩,⟨(R u85 Z1127 85),Z5107,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z1813,(R Z6464 u104 104),Z1813,Z1813⟩,⟨(R u54 (R u37 Z2708 37) 54),Z7360,(R u54 (R u37 Z2708 37) 54),(R u54 (R u37 Z2708 37) 54)⟩⟩,⟨⟨Z656,Z4056,Z656,Z656⟩,⟨(R u74 Z1347 74),Z5296,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2160,Z6693,Z2160,Z2160⟩,⟨(R u121 Z2941 121),Z7477,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z772,Z4392,Z772,Z772⟩,⟨Z1508,Z5606,Z1508,Z1508⟩,⟨Z2371,Z6992,Z2371,Z2371⟩,⟨(R u54 Z3178 54),Z7654,(R u54 Z3178 54),(R u54 Z3178 54)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3446,(R Z7806 u104 104),(R u65 Z33 65)⟩,⟨Z1011,(R Z4981 u36 36),Z1011,Z1011⟩,⟨Z1641,Z6238,Z1641,Z1641⟩,⟨(R Z2593 u118 118),(R Z7147 u104 104),(R Z2593 u118 118),(R Z2593 u118 118)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3742,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u85 Z1178 85),Z5132,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u101 Z1890 101),(R Z6502 u104 104),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2806,Z7394,Z2806,Z2806⟩⟩,⟨⟨Z687,Z4128,Z687,Z687⟩,⟨(R u91 Z1387 91),(R Z5377 u36 36),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2222,Z6918,Z2222,Z2222⟩,⟨(R u121 Z2973 121),Z7513,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u72 Z805 72),Z4472,(R u72 Z805 72),(R u72 Z805 72)⟩,⟨Z1526,Z5750,Z1526,Z1526⟩,⟨Z2406,(R Z7014 u104 104),Z2406,Z2406⟩,⟨Z3234,Z7681,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3539,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u68 Z1032 68),Z5058,(R u68 Z1032 68),(R u68 Z1032 68)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z6319 u104 104),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2645,Z7302,Z2645,Z2645⟩⟩,⟨⟨(R u74 (R Z507 u66 66) 74),Z3789,(R u74 (R Z507 u66 66) 74),(R u74 (R Z507 u66 66) 74)⟩,⟨Z1206,Z5158,Z1206,Z1206⟩,⟨(R u37 Z1960 37),Z6554,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u56 (R u54 Z2860 54) 56),Z7429,(R u56 (R u54 Z2860 54) 56),(R u56 (R u54 Z2860 54) 56)⟩⟩,⟨⟨(R u74 Z715 74),Z4228,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u27 Z1404 27),Z5443,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u37 Z2285 37),(R Z6938 u104 104),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7535,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u65 Z859 65),Z4552,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1543,Z5805,Z1543,Z1543⟩,⟨Z2439,(R Z7060 u104 104),Z2439,Z2439⟩,⟨Z3265,(R Z7706 u104 104),Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3602,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z5083,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨Z1755,(R Z6372 u104 104),Z1755,Z1755⟩,⟨Z2681,(R Z7335 u104 104),Z2681,Z2681⟩⟩,⟨⟨(R u44 Z572 44),Z3860,(R u44 Z572 44),(R u44 Z572 44)⟩,⟨(R u72 Z1244 72),Z5190,(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨(R u121 Z2093 121),(R Z6610 u104 104),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u56 Z2879 56),Z7449,(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨Z752,Z4304,Z752,Z752⟩,⟨(R u85 Z1475 85),Z5480,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2335,Z6972,Z2335,Z2335⟩,⟨(R u121 Z3136 121),Z7633,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z911,Z4620,Z911,Z911⟩,⟨(R u27 Z1566 27),Z6042,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2477,Z7091,Z2477,Z2477⟩,⟨(R u56 Z3284 56),Z7735,(R u56 Z3284 56),(R u56 Z3284 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3373,(R Z7772 u104 104),(R u1 Z7 1)⟩,⟨(R u91 Z967 91),Z4728,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1622,Z6098,Z1622,Z1622⟩,⟨Z2570,(R Z7129 u104 104),Z2570,Z2570⟩⟩,⟨⟨(R u72 (R u68 Z380 68) 72),Z3661,(R u72 (R u68 Z380 68) 72),(R u72 (R u68 Z380 68) 72)⟩,⟨Z1135,Z5112,Z1135,Z1135⟩,⟨Z1847,Z6478,Z1847,Z1847⟩,⟨(R u101 (R u85 Z2745 85) 101),Z7366,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨(R Z668 u69 69),Z4072,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1355,Z5318,Z1355,Z1355⟩,⟨(R Z2164 u108 108),Z6887,(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R u121 Z2945 121),Z7485,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z776,Z4416,Z776,Z776⟩,⟨Z1512,(R Z5670 u36 36),Z1512,Z1512⟩,⟨Z2377,Z6997,Z2377,Z2377⟩,⟨Z3194,Z7659,Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3469,(R Z7811 u104 104),(R u1 Z45 1)⟩,⟨(R Z1015 u4 4),(R Z5013 u36 36),(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨Z1646,Z6258,Z1646,Z1646⟩,⟨Z2616,Z7159,Z2616,Z2616⟩⟩,⟨⟨(R u65 Z450 65),Z3747,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u85 Z1186 85),Z5140,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u101 Z1895 101),Z6516,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2819,Z7402,Z2819,Z2819⟩⟩,⟨⟨Z701,Z4156,Z701,Z701⟩,⟨(R u91 Z1391 91),Z5390,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u44 Z2229 44),Z6923,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 Z2977 121),Z7518,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u72 Z812 72),Z4496,(R u72 Z812 72),(R u72 Z812 72)⟩,⟨Z1530,(R Z5759 u36 36),Z1530,Z1530⟩,⟨Z2418,Z7025,Z2418,Z2418⟩,⟨Z3241,Z7688,Z3241,Z3241⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z172 68) 72),Z3568,(R u72 (R u68 Z172 68) 72),(R u72 (R u68 Z172 68) 72)⟩,⟨Z1037,Z5064,Z1037,Z1037⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6341,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2649,Z7308,Z2649,Z2649⟩⟩,⟨⟨(R u27 Z518 27),Z3823,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u56 Z1214 56),Z5164,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u37 Z1970 37),Z6564,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u56 Z2865 56),Z7434,(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨Z724,Z4252,Z724,Z724⟩,⟨(R u91 Z1424 91),(R Z5454 u36 36),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2299,Z6944,Z2299,Z2299⟩,⟨Z3096,(R Z7541 u104 104),Z3096,Z3096⟩⟩,⟨⟨(R u65 Z872 65),(R Z4564 u36 36),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1547,Z5817,Z1547,Z1547⟩,⟨(R u44 Z2446 44),Z7072,(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3271,(R Z7711 u104 104),Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),Z3614,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u54 Z1108 54),Z5089,(R u54 Z1108 54),(R u54 Z1108 54)⟩,⟨(R Z1763 u66 66),Z6393,(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨Z2688,Z7341,Z2688,Z2688⟩⟩,⟨⟨(R u74 (R u68 Z602 68) 74),Z3866,(R u74 (R u68 Z602 68) 74),(R u74 (R u68 Z602 68) 74)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5215,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u121 Z2106 121),(R Z6615 u104 104),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2929 57),Z7455,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z757,Z4320,Z757,Z757⟩,⟨Z1483,Z5496,Z1483,Z1483⟩,⟨Z2345,Z6977,Z2345,Z2345⟩,⟨(R u121 Z3143 121),Z7638,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z918,Z4632,Z918,Z918⟩,⟨(R u91 Z1580 91),Z6067,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R (R Z2487 u104 104) u108 108),Z7108,(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,⟨Z3296,Z7740,Z3296,Z3296⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3380,Z7783,(R u1 Z15 1)⟩,⟨(R u91 Z977 91),Z4910,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1629,Z6122,Z1629,Z1629⟩,⟨Z2582,Z7135,Z2582,Z2582⟩⟩,⟨⟨(R u72 Z387 72),Z3670,(R u72 Z387 72),(R u72 Z387 72)⟩,⟨Z1154,Z5116,Z1154,Z1154⟩,⟨(R (R Z1865 u104 104) u108 108),Z6487,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R u56 (R u54 Z2757 54) 56),(R Z7373 u104 104),(R u56 (R u54 Z2757 54) 56),(R u56 (R u54 Z2757 54) 56)⟩⟩,⟨⟨Z673,Z4088,Z673,Z673⟩,⟨(R u91 Z1378 91),Z5338,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u44 Z2179 44),Z6892,(R u44 Z2179 44),(R u44 Z2179 44)⟩,⟨(R u57 Z2949 57),Z7503,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z789,Z4436,Z789,Z789⟩,⟨Z1516,Z5707,Z1516,Z1516⟩,⟨Z2381,Z7003,Z2381,Z2381⟩,⟨Z3203,(R Z7665 u104 104),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3491,Z7833,(R u1 Z101 1)⟩,⟨Z1022,Z5022,Z1022,Z1022⟩,⟨Z1651,Z6294,Z1651,Z1651⟩,⟨Z2627,Z7168,Z2627,Z2627⟩⟩,⟨⟨(R u74 Z491 74),Z3753,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u85 Z1190 85),Z5146,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u101 Z1901 101),Z6534,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2850,Z7407,Z2850,Z2850⟩⟩,⟨⟨Z705,Z4180,Z705,Z705⟩,⟨(R u27 Z1395 27),Z5409,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u44 Z2236 44),Z6928,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u121 Z2981 121),Z7525,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u72 Z820 72),(R Z4516 u36 36),(R u72 Z820 72),(R u72 Z820 72)⟩,⟨Z1535,(R Z5772 u36 36),Z1535,Z1535⟩,⟨Z2431,Z7030,Z2431,Z2431⟩,⟨Z3251,Z7693,Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u68 Z176 68),Z3575,(R u68 Z176 68),(R u68 Z176 68)⟩,⟨(R u85 Z1075 85),Z5070,(R u85 Z1075 85),(R u85 Z1075 85)⟩,⟨Z1712,Z6356,Z1712,Z1712⟩,⟨Z2656,Z7314,Z2656,Z2656⟩⟩,⟨⟨(R u91 Z548 91),Z3833,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1229,Z5175,Z1229,Z1229⟩,⟨(R u37 Z1974 37),(R Z6572 u104 104),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u56 (R u54 Z2870 54) 56),Z7439,(R u56 (R u54 Z2870 54) 56),(R u56 (R u54 Z2870 54) 56)⟩⟩,⟨⟨Z729,Z4268,Z729,Z729⟩,⟨(R u91 Z1429 91),(R Z5467 u36 36),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u101 Z2311 101),Z6949,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R Z3102 u108 108),Z7552,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z896,(R Z4584 u36 36),Z896,Z896⟩,⟨Z1552,Z5841,Z1552,Z1552⟩,⟨Z2450,Z7080,Z2450,Z2450⟩,⟨(R u56 Z3275 56),Z7722,(R u56 Z3275 56),(R u56 Z3275 56)⟩⟩⟩,⟨⟨⟨(R u72 Z288 72),Z3620,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1112,Z5093,Z1112,Z1112⟩,⟨(R Z1788 u36 36),Z6456,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2695 u120 120),Z7347,(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨Z621,Z3879,Z621,Z621⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5241,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u44 Z2118 44),(R Z6623 u104 104),(R u44 Z2118 44),(R u44 Z2118 44)⟩,⟨(R u121 Z2933 121),Z7460,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z761,Z4348,Z761,Z761⟩,⟨Z1500,(R Z5548 u36 36),Z1500,Z1500⟩,⟨(R Z2353 u38 38),Z6982,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3158,Z7643,Z3158,Z3158⟩⟩,⟨⟨(R Z930 u66 66),Z4652,(R Z930 u66 66),(R Z930 u66 66)⟩,⟨(R u91 Z1590 91),(R Z6072 u104 104),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u121 Z2523 121),Z7113,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3303,(R Z7746 u104 104),Z3303,Z3303⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3386,Z7792,(R u65 Z26 65)⟩,⟨Z985,Z4945,Z985,Z985⟩,⟨Z1634,(R Z6139 u104 104),Z1634,Z1634⟩,⟨(R Z2589 u118 118),Z7141,(R Z2589 u118 118),(R Z2589 u118 118)⟩⟩,⟨⟨(R u72 (R u68 Z396 68) 72),Z3692,(R u72 (R u68 Z396 68) 72),(R u72 (R u68 Z396 68) 72)⟩,⟨(R Z1170 u21 21),Z5127,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u37 Z1881 37),Z6491,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u56 (R u54 Z2764 54) 56),Z7386,(R u56 (R u54 Z2764 54) 56),(R u56 (R u54 Z2764 54) 56)⟩⟩,⟨⟨Z680,Z4104,Z680,Z680⟩,⟨(R u91 Z1382 91),Z5365,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2217 u108 108),Z6897,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u57 Z2953 57),Z7508,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z799 u8 8),Z4452,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1520,Z5725,Z1520,Z1520⟩,⟨Z2392,Z7008,Z2392,Z2392⟩,⟨(R Z3209 u118 118),Z7676,(R Z3209 u118 118),(R Z3209 u118 118)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3510,Z7842,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1028,Z5036,Z1028,Z1028⟩,⟨Z1655,Z6314,Z1655,Z1655⟩,⟨Z2639,Z7296,Z2639,Z2639⟩⟩,⟨⟨(R u74 Z498 74),Z3763,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1201,(R Z5151 u36 36),Z1201,Z1201⟩,⟨(R u101 Z1940 101),(R Z6539 u104 104),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R Z2855 u120 120),Z7424,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R u74 Z709 74),Z4204,(R u74 Z709 74),(R u74 Z709 74)⟩,⟨(R u27 Z1399 27),Z5431,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u44 Z2246 44),Z6934,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7530,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z826,Z4532,Z826,Z826⟩,⟨Z1539,Z5789,Z1539,Z1539⟩,⟨Z2435,Z7053,Z2435,Z2435⟩,⟨Z3260,Z7699,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z186 68) 72),Z3591,(R u72 (R u68 Z186 68) 72),(R u72 (R u68 Z186 68) 72)⟩,⟨(R u85 (R Z1089 u69 69) 85),(R Z5078 u36 36),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R Z1737 u38 38),Z6364,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u56 Z2665 56),Z7319,(R u56 Z2665 56),(R u56 Z2665 56)⟩⟩,⟨⟨(R u91 Z557 91),Z3841,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u72 Z1235 72),Z5181,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R u101 Z1998 101),(R Z6605 u104 104),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u56 (R u54 Z2874 54) 56),Z7444,(R u56 (R u54 Z2874 54) 56),(R u56 (R u54 Z2874 54) 56)⟩⟩,⟨⟨Z739,Z4284,Z739,Z739⟩,⟨Z1450,Z5475,Z1450,Z1450⟩,⟨(R u101 Z2320 101),Z6954,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u57 Z3112 57),Z7559,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z905,Z4600,Z905,Z905⟩,⟨(R u27 Z1559 27),Z5866,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u44 Z2454 44),Z7086,(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨Z3280,Z7728,Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R Z321 u8 8),Z3637,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u85 Z1122 85),Z5099,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1799,Z6460,Z1799,Z1799⟩,⟨(R Z2699 u120 120),Z7353,(R Z2699 u120 120),(R Z2699 u120 120)⟩⟩,⟨⟨Z642,Z3883,Z642,Z642⟩,⟨(R Z1330 u10 10),(R Z5271 u36 36),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u44 Z2131 44),Z6660,(R u44 Z2131 44),(R u44 Z2131 44)⟩,⟨(R u121 Z2937 121),(R Z7466 u104 104),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z766,Z4364,Z766,Z766⟩,⟨Z1504,Z5591,Z1504,Z1504⟩,⟨Z2366,Z6987,Z2366,Z2366⟩,⟨(R u54 Z3173 54),Z7648,(R u54 Z3173 54),(R u54 Z3173 54)⟩⟩,⟨⟨(R Z935 u66 66),Z4676,(R Z935 u66 66),(R Z935 u66 66)⟩,⟨(R u91 Z1597 91),Z6082,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u54 Z2547 54),Z7118,(R u54 Z2547 54),(R u54 Z2547 54)⟩,⟨(R Z3312 u120 120),Z7757,(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3339,Z7768,(R u1 Z4 1)⟩,⟨(R u27 Z954 27),Z4704,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1618,Z6093,Z1618,Z1618⟩,⟨(R u54 Z2558 54),Z7126,(R u54 Z2558 54),(R u54 Z2558 54)⟩⟩,⟨⟨(R u72 Z334 72),Z3645,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u85 Z1129 85),Z5108,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z1814,Z6470,Z1814,Z1814⟩,⟨(R u101 Z2738 101),Z7361,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z660,Z4060,Z660,Z660⟩,⟨(R u74 Z1350 74),Z5297,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u74 Z2161 74),Z6696,(R u74 Z2161 74),(R u74 Z2161 74)⟩,⟨(R u121 Z2942 121),Z7479,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z773,Z4400,Z773,Z773⟩,⟨Z1509,(R Z5608 u36 36),Z1509,Z1509⟩,⟨Z2372,(R Z6993 u104 104),Z2372,Z2372⟩,⟨Z3181,Z7655,Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z3447,(R Z7807 u104 104),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨(R Z1012 u4 4),Z4984,(R Z1012 u4 4),(R Z1012 u4 4)⟩,⟨Z1642,Z6246,Z1642,Z1642⟩,⟨Z2594,(R Z7148 u104 104),Z2594,Z2594⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3743,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1181,Z5135,Z1181,Z1181⟩,⟨(R u101 Z1891 101),(R Z6503 u104 104),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u56 Z2811 56),Z7399,(R u56 Z2811 56),(R u56 Z2811 56)⟩⟩,⟨⟨Z691,Z4140,Z691,Z691⟩,⟨(R u91 Z1388 91),(R Z5379 u36 36),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u44 Z2224 44),Z6920,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u121 Z2974 121),(R Z7514 u104 104),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z809,(R Z4476 u36 36),Z809,Z809⟩,⟨Z1527,Z5751,Z1527,Z1527⟩,⟨Z2407,(R Z7015 u104 104),Z2407,Z2407⟩,⟨Z3236,Z7683,Z3236,Z3236⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3550,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1033,Z5059,Z1033,Z1033⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z6320 u104 104),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2646,Z7303,Z2646,Z2646⟩⟩,⟨⟨(R u74 (R Z509 u66 66) 74),Z3811,(R u74 (R Z509 u66 66) 74),(R u74 (R Z509 u66 66) 74)⟩,⟨(R u56 Z1208 56),Z5159,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u37 Z1961 37),Z6556,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u56 (R u54 Z2861 54) 56),Z7430,(R u56 (R u54 Z2861 54) 56),(R u56 (R u54 Z2861 54) 56)⟩⟩,⟨⟨(R u74 Z716 74),Z4232,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u91 Z1421 91),Z5445,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u37 Z2290 37),Z6940,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z3052,Z7537,Z3052,Z3052⟩⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R Z4556 u36 36),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1544,Z5809,Z1544,Z1544⟩,⟨(R u44 Z2440 44),Z7064,(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨(R u56 Z3266 56),(R Z7707 u104 104),(R u56 Z3266 56),(R u56 Z3266 56)⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3603,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1095,Z5085,Z1095,Z1095⟩,⟨(R Z1760 u66 66),Z6380,(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨Z2682,Z7337,Z2682,Z2682⟩⟩,⟨⟨(R u44 Z584 44),Z3861,(R u44 Z584 44),(R u44 Z584 44)⟩,⟨(R Z1249 u120 120),Z5191,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u121 Z2096 121),(R Z6612 u104 104),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u56 Z2884 56),Z7451,(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨Z753,Z4308,Z753,Z753⟩,⟨Z1476,Z5481,Z1476,Z1476⟩,⟨Z2339,Z6973,Z2339,Z2339⟩,⟨(R u121 Z3137 121),Z7634,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z913,Z4621,Z913,Z913⟩,⟨(R u27 Z1570 27),Z6054,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R (R Z2482 u104 104) u108 108),Z7093,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3291,Z7736,Z3291,Z3291⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3375,(R Z7774 u104 104),(R u1 Z9 1)⟩,⟨(R u91 Z970 91),Z4732,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1623,Z6100,Z1623,Z1623⟩,⟨Z2571,Z7131,Z2571,Z2571⟩⟩,⟨⟨(R u72 Z382 72),Z3663,(R u72 Z382 72),(R u72 Z382 72)⟩,⟨Z1138,Z5113,Z1138,Z1138⟩,⟨(R u68 Z1848 68),Z6480,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u101 (R u85 Z2746 85) 101),Z7368,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨(R Z669 u69 69),Z4076,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u27 Z1363 27),Z5321,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2170,Z6889,Z2170,Z2170⟩,⟨Z2946,Z7488,Z2946,Z2946⟩⟩,⟨⟨Z777,Z4420,Z777,Z777⟩,⟨Z1513,Z5678,Z1513,Z1513⟩,⟨Z2378,Z6999,Z2378,Z2378⟩,⟨Z3196,(R Z7661 u104 104),Z3196,Z3196⟩⟩⟩,⟨⟨⟨Z88,Z3470,(R Z7813 u104 104),Z88⟩,⟨(R u68 Z1018 68),(R Z5014 u36 36),(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨Z1647,(R Z6262 u104 104),Z1647,Z1647⟩,⟨Z2621,Z7161,Z2621,Z2621⟩⟩,⟨⟨(R u74 Z486 74),Z3749,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u85 Z1187 85),Z5141,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u101 Z1896 101),Z6520,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2821,(R Z7403 u104 104),Z2821,Z2821⟩⟩,⟨⟨(R u74 Z702 74),Z4160,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u91 Z1392 91),Z5401,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u44 Z2230 44),(R Z6924 u104 104),(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u121 Z2978 121),Z7521,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u72 Z817 72),Z4504,(R u72 Z817 72),(R u72 Z817 72)⟩,⟨Z1532,(R Z5761 u36 36),Z1532,Z1532⟩,⟨Z2427,Z7026,Z2427,Z2427⟩,⟨Z3245,(R Z7689 u104 104),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z173 68) 72),Z3570,(R u72 (R u68 Z173 68) 72),(R u72 (R u68 Z173 68) 72)⟩,⟨(R u85 Z1069 85),Z5065,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6342,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2651,Z7309,Z2651,Z2651⟩⟩,⟨⟨(R u91 Z541 91),Z3828,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u56 Z1216 56),Z5165,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u37 Z1971 37),Z6566,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u56 Z2866 56),Z7435,(R u56 Z2866 56),(R u56 Z2866 56)⟩⟩,⟨⟨Z726,Z4256,Z726,Z726⟩,⟨(R u91 Z1425 91),Z5457,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u101 Z2304 101),Z6945,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R Z3099 u108 108),(R Z7542 u104 104),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R Z4568 u36 36),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1548,Z5820,Z1548,Z1548⟩,⟨(R u44 Z2447 44),(R Z7074 u104 104),(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨(R u56 Z3272 56),Z7718,(R u56 Z3272 56),(R u56 Z3272 56)⟩⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),Z3615,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1109,Z5090,Z1109,Z1109⟩,⟨Z1765,Z6450,Z1765,Z1765⟩,⟨Z2689,Z7342,Z2689,Z2689⟩⟩,⟨⟨(R u74 Z603 74),Z3868,(R u74 Z603 74),(R u74 Z603 74)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5216,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u121 Z2109 121),(R Z6616 u104 104),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2930 121),Z7456,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z758,Z4328,Z758,Z758⟩,⟨(R u85 Z1487 85),Z5530,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2348,Z6978,Z2348,Z2348⟩,⟨(R u121 Z3144 121),Z7639,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z920,Z4640,Z920,Z920⟩,⟨(R u91 Z1584 91),(R Z6069 u104 104),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u57 Z2490 57),Z7109,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3297,(R Z7742 u104 104),Z3297,Z3297⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3382,Z7785,(R u1 Z16 1)⟩,⟨(R u91 Z979 91),Z4914,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1630,Z6124,Z1630,Z1630⟩,⟨Z2583,Z7136,Z2583,Z2583⟩⟩,⟨⟨(R u72 (R u68 Z390 68) 72),Z3689,(R u72 (R u68 Z390 68) 72),(R u72 (R u68 Z390 68) 72)⟩,⟨Z1156,(R Z5117 u36 36),Z1156,Z1156⟩,⟨(R u37 Z1878 37),Z6488,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R u54 Z2758 54),(R Z7375 u104 104),(R u54 Z2758 54),(R u54 Z2758 54)⟩⟩,⟨⟨Z674,Z4092,Z674,Z674⟩,⟨(R u91 Z1379 91),(R Z5342 u36 36),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2207,(R Z6893 u104 104),Z2207,Z2207⟩,⟨(R u57 Z2950 57),(R Z7504 u104 104),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z793,Z4440,Z793,Z793⟩,⟨Z1517,(R Z5709 u36 36),Z1517,Z1517⟩,⟨Z2382,Z7004,Z2382,Z2382⟩,⟨(R Z3205 u118 118),(R Z7666 u104 104),(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3495,Z7835,(R u1 Z103 1)⟩,⟨(R u68 Z1025 68),Z5026,(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨Z1652,Z6302,Z1652,Z1652⟩,⟨Z2630,Z7169,Z2630,Z2630⟩⟩,⟨⟨(R u74 Z492 74),Z3754,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨Z1193,(R Z5148 u36 36),Z1193,Z1193⟩,⟨(R u101 (R Z1904 u69 69) 101),Z6535,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨Z2852,Z7409,Z2852,Z2852⟩⟩,⟨⟨Z706,Z4184,Z706,Z706⟩,⟨(R u27 Z1396 27),Z5410,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u44 Z2239 44),Z6930,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u121 Z2982 121),Z7526,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u72 Z821 72),Z4520,(R u72 Z821 72),(R u72 Z821 72)⟩,⟨Z1536,(R Z5774 u36 36),Z1536,Z1536⟩,⟨Z2432,Z7032,Z2432,Z2432⟩,⟨Z3253,Z7695,Z3253,Z3253⟩⟩⟩,⟨⟨⟨(R u68 Z177 68),Z3577,(R u68 Z177 68),(R u68 Z177 68)⟩,⟨(R u85 Z1077 85),Z5072,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R (R Z1733 u36 36) u38 38),Z6358,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u56 Z2658 56),Z7315,(R u56 Z2658 56),(R u56 Z2658 56)⟩⟩,⟨⟨(R u91 Z550 91),Z3835,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u72 Z1230 72),Z5176,(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨(R u101 Z1995 101),Z6596,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u56 (R u54 Z2871 54) 56),Z7440,(R u56 (R u54 Z2871 54) 56),(R u56 (R u54 Z2871 54) 56)⟩⟩,⟨⟨Z732,Z4272,Z732,Z732⟩,⟨(R u91 Z1430 91),(R Z5470 u36 36),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u101 Z2313 101),Z6950,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R Z3103 u108 108),Z7553,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z898,(R Z4588 u36 36),Z898,Z898⟩,⟨Z1553,Z5850,Z1553,Z1553⟩,⟨Z2451,Z7083,Z2451,Z2451⟩,⟨Z3277,Z7723,Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u72 Z289 72),Z3632,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u54 Z1113 54),Z5095,(R u54 Z1113 54),(R u54 Z1113 54)⟩,⟨(R Z1789 u36 36),Z6457,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2696 u120 120),Z7348,(R Z2696 u120 120),(R Z2696 u120 120)⟩⟩,⟨⟨Z634,Z3880,Z634,Z634⟩,⟨Z1307,Z5261,Z1307,Z1307⟩,⟨(R u44 Z2119 44),(R Z6624 u104 104),(R u44 Z2119 44),(R u44 Z2119 44)⟩,⟨(R u121 Z2934 121),(R Z7462 u104 104),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z763,Z4352,Z763,Z763⟩,⟨Z1501,Z5559,Z1501,Z1501⟩,⟨(R Z2354 u38 38),Z6983,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u54 Z3166 54),(R Z7644 u104 104),(R u54 Z3166 54),(R u54 Z3166 54)⟩⟩,⟨⟨(R Z932 u66 66),Z4664,(R Z932 u66 66),(R Z932 u66 66)⟩,⟨(R u91 Z1591 91),Z6078,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u121 Z2529 121),Z7114,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3306,(R Z7747 u104 104),Z3306,Z3306⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3390,Z7793,(R u65 Z27 65)⟩,⟨Z989,(R Z4956 u36 36),Z989,Z989⟩,⟨Z1635,(R Z6140 u104 104),Z1635,Z1635⟩,⟨(R Z2590 u118 118),Z7143,(R Z2590 u118 118),(R Z2590 u118 118)⟩⟩,⟨⟨(R (R u72 Z403 72) u104 104),Z3696,(R (R u72 Z403 72) u104 104),(R (R u72 Z403 72) u104 104)⟩,⟨Z1173,(R Z5128 u36 36),Z1173,Z1173⟩,⟨(R u37 Z1885 37),Z6492,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u56 (R u54 Z2766 54) 56),Z7388,(R u56 (R u54 Z2766 54) 56),(R u56 (R u54 Z2766 54) 56)⟩⟩,⟨⟨Z681,Z4112,Z681,Z681⟩,⟨(R u91 Z1383 91),Z5366,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R Z2219 u108 108),Z6899,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u57 Z2954 57),Z7510,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R Z801 u8 8),Z4460,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1521,Z5735,Z1521,Z1521⟩,⟨Z2401,(R Z7010 u104 104),Z2401,Z2401⟩,⟨(R Z3210 u118 118),Z7677,(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3512,Z7844,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1029 68),Z5039,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨Z1656,Z6316,Z1656,Z1656⟩,⟨Z2641,Z7297,Z2641,Z2641⟩⟩,⟨⟨(R u74 Z501 74),Z3784,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1202,(R Z5154 u36 36),Z1202,Z1202⟩,⟨(R (R Z1957 u104 104) u118 118),(R Z6540 u104 104),(R (R Z1957 u104 104) u118 118),(R (R Z1957 u104 104) u118 118)⟩,⟨(R Z2856 u120 120),Z7425,(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨(R u74 Z710 74),Z4212,(R u74 Z710 74),(R u74 Z710 74)⟩,⟨(R u27 Z1400 27),Z5432,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u44 (R Z2248 u36 36) 44),Z6935,(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7531 u104 104),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z830,Z4536,Z830,Z830⟩,⟨Z1540,Z5793,Z1540,Z1540⟩,⟨(R u44 Z2436 44),Z7054,(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3262,Z7700,Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u68 Z187 68),Z3593,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨(R u85 (R Z1091 u69 69) 85),Z5079,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨Z1749,(R Z6369 u104 104),Z1749,Z1749⟩,⟨Z2675,Z7332,Z2675,Z2675⟩⟩,⟨⟨(R u91 Z558 91),Z3854,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1238,Z5182,Z1238,Z1238⟩,⟨(R u101 Z1999 101),(R Z6606 u104 104),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u56 (R u54 Z2875 54) 56),(R Z7445 u104 104),(R u56 (R u54 Z2875 54) 56),(R u56 (R u54 Z2875 54) 56)⟩⟩,⟨⟨Z742,Z4288,Z742,Z742⟩,⟨(R Z1469 u21 21),Z5476,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R u101 Z2322 101),Z6955,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u57 Z3117 57),Z7562,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z906,Z4604,Z906,Z906⟩,⟨(R u27 Z1560 27),Z5872,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2464,(R Z7087 u104 104),Z2464,Z2464⟩,⟨(R u56 Z3281 56),Z7729,(R u56 Z3281 56),(R u56 Z3281 56)⟩⟩⟩,⟨⟨⟨(R Z322 u8 8),Z3639,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u85 Z1123 85),Z5100,(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨Z1801,(R Z6461 u104 104),Z1801,Z1801⟩,⟨Z2700,(R Z7354 u104 104),Z2700,Z2700⟩⟩,⟨⟨Z643,Z3884,Z643,Z643⟩,⟨(R Z1331 u10 10),Z5283,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨Z2148,Z6665,Z2148,Z2148⟩,⟨(R u121 Z2938 121),(R Z7467 u104 104),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z768,Z4372,Z768,Z768⟩,⟨Z1505,Z5596,Z1505,Z1505⟩,⟨Z2367,Z6988,Z2367,Z2367⟩,⟨Z3174,Z7650,Z3174,Z3174⟩⟩,⟨⟨Z936,Z4684,Z936,Z936⟩,⟨(R u91 Z1598 91),Z6083,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u54 Z2548 54),Z7119,(R u54 Z2548 54),(R u54 Z2548 54)⟩,⟨(R Z3314 u120 120),Z7758,(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3341,(R Z7770 u104 104),(R u1 Z5 1)⟩,⟨(R u27 Z956 27),Z4708,(R u27 Z956 27),(R u27 Z956 27)⟩,⟨Z1620,Z6094,Z1620,Z1620⟩,⟨(R u54 Z2559 54),Z7127,(R u54 Z2559 54),(R u54 Z2559 54)⟩⟩,⟨⟨(R u72 Z335 72),Z3647,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨Z1132,Z5109,Z1132,Z1132⟩,⟨Z1815,Z6472,Z1815,Z1815⟩,⟨(R u101 Z2740 101),(R Z7362 u104 104),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R Z665 u69 69),Z4064,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u74 Z1352 74),Z5305,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u74 Z2162 74),Z6885,(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨(R u121 Z2943 121),Z7481,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z774,Z4404,Z774,Z774⟩,⟨Z1510,Z5656,Z1510,Z1510⟩,⟨Z2375,Z6995,Z2375,Z2375⟩,⟨Z3187,Z7656,Z3187,Z3187⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3449,(R Z7808 u104 104),(R u1 Z41 1)⟩,⟨(R Z1013 u4 4),Z4995,(R Z1013 u4 4),(R Z1013 u4 4)⟩,⟨Z1643,Z6248,Z1643,Z1643⟩,⟨Z2600,(R Z7150 u104 104),Z2600,Z2600⟩⟩,⟨⟨(R u65 Z443 65),Z3745,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1183,Z5136,Z1183,Z1183⟩,⟨(R u101 Z1892 101),(R Z6504 u104 104),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u56 Z2813 56),Z7400,(R u56 Z2813 56),(R u56 Z2813 56)⟩⟩,⟨⟨(R u74 Z698 74),Z4148,(R u74 Z698 74),(R u74 Z698 74)⟩,⟨(R u91 Z1389 91),Z5383,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u44 Z2226 44),Z6921,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u121 Z2975 121),Z7516,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z810,Z4488,Z810,Z810⟩,⟨Z1528,Z5752,Z1528,Z1528⟩,⟨Z2414,Z7022,Z2414,Z2414⟩,⟨Z3239,Z7684,Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3563,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u68 Z1034 68),Z5062,(R u68 Z1034 68),(R u68 Z1034 68)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6330,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2647,Z7305,Z2647,Z2647⟩⟩,⟨⟨(R u74 (R Z510 u66 66) 74),Z3813,(R u74 (R Z510 u66 66) 74),(R u74 (R Z510 u66 66) 74)⟩,⟨(R u56 Z1210 56),Z5162,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u37 Z1962 37),Z6561,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u56 (R u54 Z2862 54) 56),Z7432,(R u56 (R u54 Z2862 54) 56),(R u56 (R u54 Z2862 54) 56)⟩⟩,⟨⟨Z717,Z4244,Z717,Z717⟩,⟨(R u91 Z1422 91),Z5447,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u37 Z2291 37),Z6941,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3074,Z7538,Z3074,Z3074⟩⟩,⟨⟨(R u65 Z866 65),(R Z4560 u36 36),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1545,Z5814,Z1545,Z1545⟩,⟨(R u44 Z2442 44),Z7068,(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨(R u56 Z3269 56),(R Z7708 u104 104),(R u56 Z3269 56),(R u56 Z3269 56)⟩⟩⟩,⟨⟨⟨Z247,Z3604,Z247,Z247⟩,⟨Z1106,Z5086,Z1106,Z1106⟩,⟨(R Z1761 u66 66),Z6386,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨Z2683,Z7338,Z2683,Z2683⟩⟩,⟨⟨(R u74 Z592 74),Z3862,(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5192,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u121 Z2100 121),(R Z6613 u104 104),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 Z2916 57),Z7452,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z754,Z4312,Z754,Z754⟩,⟨(R u85 Z1481 85),Z5492,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2341,(R Z6974 u104 104),Z2341,Z2341⟩,⟨(R u121 Z3138 121),(R Z7635 u104 104),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z914,Z4624,Z914,Z914⟩,⟨(R u27 Z1571 27),Z6062,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R (R Z2483 u104 104) u108 108),Z7094,(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,⟨Z3293,Z7737,Z3293,Z3293⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3376,(R Z7775 u104 104),(R u1 Z10 1)⟩,⟨(R u91 Z971 91),Z4904,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1626,Z6110,Z1626,Z1626⟩,⟨Z2577,Z7132,Z2577,Z2577⟩⟩,⟨⟨(R u72 (R u68 Z384 68) 72),Z3665,(R u72 (R u68 Z384 68) 72),(R u72 (R u68 Z384 68) 72)⟩,⟨(R Z1147 u118 118),Z5114,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R u68 Z1854 68),Z6485,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u56 (R u54 Z2754 54) 56),(R Z7371 u104 104),(R u56 (R u54 Z2754 54) 56),(R u56 (R u54 Z2754 54) 56)⟩⟩,⟨⟨(R Z670 u69 69),Z4080,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u27 Z1371 27),Z5325,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u44 Z2172 44),Z6890,(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨(R u57 Z2947 57),Z7501,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z783,Z4428,Z783,Z783⟩,⟨Z1514,Z5700,Z1514,Z1514⟩,⟨Z2379,Z7000,Z2379,Z2379⟩,⟨Z3197,(R Z7662 u104 104),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3472,(R Z7814 u104 104),(R u1 Z99 1)⟩,⟨Z1019,(R Z5018 u36 36),Z1019,Z1019⟩,⟨Z1648,(R Z6264 u104 104),Z1648,Z1648⟩,⟨Z2623,Z7163,Z2623,Z2623⟩⟩,⟨⟨(R u74 Z488 74),Z3750,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u85 Z1188 85),Z5142,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u101 Z1898 101),Z6525,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2824,Z7405,Z2824,Z2824⟩⟩,⟨⟨(R u74 Z703 74),Z4163,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u91 Z1393 91),Z5403,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u44 Z2233 44),Z6926,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z2979 121),Z7522,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u72 Z818 72),Z4508,(R u72 Z818 72),(R u72 Z818 72)⟩,⟨Z1533,(R Z5765 u36 36),Z1533,Z1533⟩,⟨Z2429,Z7027,Z2429,Z2429⟩,⟨Z3246,Z7691,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z174 68) 72),Z3572,(R u72 (R u68 Z174 68) 72),(R u72 (R u68 Z174 68) 72)⟩,⟨(R u85 Z1070 85),Z5066,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6346,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u56 Z2652 56),Z7310,(R u56 Z2652 56),(R u56 Z2652 56)⟩⟩,⟨⟨(R u91 Z544 91),Z3829,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u56 Z1219 56),Z5171,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u37 Z1972 37),Z6568,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u56 Z2867 56),(R Z7436 u104 104),(R u56 Z2867 56),(R u56 Z2867 56)⟩⟩,⟨⟨Z727,Z4260,Z727,Z727⟩,⟨(R u91 Z1426 91),Z5462,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u101 Z2307 101),Z6947,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3100,(R Z7544 u104 104),Z3100,Z3100⟩⟩,⟨⟨Z883,(R Z4572 u36 36),Z883,Z883⟩,⟨Z1549,Z5821,Z1549,Z1549⟩,⟨(R u44 Z2448 44),Z7076,(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨(R u56 Z3273 56),Z7719,(R u56 Z3273 56),(R u56 Z3273 56)⟩⟩⟩,⟨⟨⟨(R Z272 u38 38),Z3616,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u54 Z1110 54),Z5091,(R u54 Z1110 54),(R u54 Z1110 54)⟩,⟨(R Z1786 u36 36),Z6452,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2693,Z7343,Z2693,Z2693⟩⟩,⟨⟨(R u74 (R u68 Z605 68) 74),Z3874,(R u74 (R u68 Z605 68) 74),(R u74 (R u68 Z605 68) 74)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5233,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2112,(R Z6621 u104 104),Z2112,Z2112⟩,⟨(R u121 Z2931 121),Z7457,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z759,(R Z4332 u36 36),Z759,Z759⟩,⟨(R u85 Z1493 85),Z5535,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R Z2350 u38 38),Z6980,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u121 Z3150 121),Z7641,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z924,Z4644,Z924,Z924⟩,⟨(R u91 Z1585 91),(R Z6070 u104 104),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u121 Z2516 121),(R Z7110 u104 104),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3300,(R Z7743 u104 104),Z3300,Z3300⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3384,Z7786,(R u1 Z17 1)⟩,⟨(R u91 Z980 91),Z4915,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1631,(R Z6137 u104 104),Z1631,Z1631⟩,⟨Z2587,(R Z7137 u104 104),Z2587,Z2587⟩⟩,⟨⟨(R u72 (R u68 Z391 68) 72),Z3690,(R u72 (R u68 Z391 68) 72),(R u72 (R u68 Z391 68) 72)⟩,⟨Z1158,Z5120,Z1158,Z1158⟩,⟨(R u37 Z1879 37),Z6489,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u54 Z2760 54),(R Z7376 u104 104),(R u54 Z2760 54),(R u54 Z2760 54)⟩⟩,⟨⟨Z675,Z4096,Z675,Z675⟩,⟨(R u91 Z1380 91),Z5350,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2209,Z6895,Z2209,Z2209⟩,⟨(R u57 Z2951 57),Z7506,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z796,Z4444,Z796,Z796⟩,⟨Z1518,(R Z5710 u36 36),Z1518,Z1518⟩,⟨Z2388,Z7005,Z2388,Z2388⟩,⟨(R Z3206 u118 118),Z7673,(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3508,Z7838,(R u1 Z104 1)⟩,⟨Z1026,Z5029,Z1026,Z1026⟩,⟨Z1653,Z6304,Z1653,Z1653⟩,⟨Z2632,Z7293,Z2632,Z2632⟩⟩,⟨⟨(R u74 Z495 74),Z3756,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨Z1194,(R Z5149 u36 36),Z1194,Z1194⟩,⟨(R u101 Z1936 101),(R Z6537 u104 104),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R Z2853 u120 120),Z7410,(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨Z707,Z4188,Z707,Z707⟩,⟨(R u27 Z1397 27),Z5424,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u44 Z2242 44),Z6931,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7527,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z822,Z4524,Z822,Z822⟩,⟨Z1537,(R Z5776 u36 36),Z1537,Z1537⟩,⟨Z2433,Z7033,Z2433,Z2433⟩,⟨Z3257,Z7696,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z184 68) 72),Z3579,(R u72 (R u68 Z184 68) 72),(R u72 (R u68 Z184 68) 72)⟩,⟨(R u85 Z1079 85),Z5073,(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨(R (R Z1734 u36 36) u38 38),Z6360,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u56 Z2660 56),Z7316,(R u56 Z2660 56),(R u56 Z2660 56)⟩⟩,⟨⟨(R u91 Z554 91),Z3837,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1232,Z5177,Z1232,Z1232⟩,⟨(R u101 Z1996 101),Z6598,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u56 (R u54 Z2872 54) 56),Z7442,(R u56 (R u54 Z2872 54) 56),(R u56 (R u54 Z2872 54) 56)⟩⟩,⟨⟨Z733,(R Z4276 u36 36),Z733,Z733⟩,⟨Z1446,(R Z5471 u36 36),Z1446,Z1446⟩,⟨(R u101 Z2316 101),(R Z6951 u104 104),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3105,Z7555,Z3105,Z3105⟩⟩,⟨⟨Z901,Z4592,Z901,Z901⟩,⟨(R u27 Z1554 27),Z5851,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u44 Z2452 44),Z7084,(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨(R u56 Z3278 56),Z7725,(R u56 Z3278 56),(R u56 Z3278 56)⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3633,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u54 Z1114 54),Z5096,(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨Z1791,Z6458,Z1791,Z1791⟩,⟨Z2697,Z7349,Z2697,Z2697⟩⟩,⟨⟨Z639,Z3881,Z639,Z639⟩,⟨Z1318,(R Z5269 u36 36),Z1318,Z1318⟩,⟨(R u44 Z2128 44),(R Z6626 u104 104),(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨(R u121 Z2935 121),(R Z7463 u104 104),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z764,Z4359,Z764,Z764⟩,⟨Z1502,Z5584,Z1502,Z1502⟩,⟨(R Z2355 u38 38),(R Z6984 u104 104),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u54 Z3167 54),Z7646,(R u54 Z3167 54),(R u54 Z3167 54)⟩⟩,⟨⟨(R Z933 u66 66),Z4668,(R Z933 u66 66),(R Z933 u66 66)⟩,⟨(R u91 Z1592 91),Z6080,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2537,Z7116,Z2537,Z2537⟩,⟨Z3309,Z7754,Z3309,Z3309⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3441,(R Z7803 u104 104),(R u65 Z31 65)⟩,⟨Z990,Z4959,Z990,Z990⟩,⟨Z1636,Z6161,Z1636,Z1636⟩,⟨Z2591,Z7144,Z2591,Z2591⟩⟩,⟨⟨Z406,Z3727,Z406,Z406⟩,⟨(R u85 Z1175 85),Z5129,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R (R u37 Z1888 37) u38 38),Z6496,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u56 (R u54 Z2768 54) 56),Z7390,(R u56 (R u54 Z2768 54) 56),(R u56 (R u54 Z2768 54) 56)⟩⟩,⟨⟨Z685,Z4116,Z685,Z685⟩,⟨(R u91 Z1384 91),(R Z5375 u36 36),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2220 u108 108),Z6900,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u57 Z2955 57),Z7511,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z802 u8 8),Z4464,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1524,Z5736,Z1524,Z1524⟩,⟨Z2403,(R Z7011 u104 104),Z2403,Z2403⟩,⟨Z3211,Z7678,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3515,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1030,Z5040,Z1030,Z1030⟩,⟨Z1657,(R Z6317 u104 104),Z1657,Z1657⟩,⟨Z2642,(R Z7299 u104 104),Z2642,Z2642⟩⟩,⟨⟨(R u74 Z504 74),Z3786,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1203,(R Z5155 u36 36),Z1203,Z1203⟩,⟨Z1958,Z6548,Z1958,Z1958⟩,⟨(R Z2857 u120 120),(R Z7426 u104 104),(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨Z713,(R Z4216 u36 36),Z713,Z713⟩,⟨(R u27 Z1401 27),Z5436,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2276,Z6936,Z2276,Z2276⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7533,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u1 Z833 1),Z4544,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨Z1541,Z5796,Z1541,Z1541⟩,⟨Z2437,Z7056,Z2437,Z2437⟩,⟨Z3263,Z7703,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u68 (R Z191 u66 66) 68),Z3596,(R u68 (R Z191 u66 66) 68),(R u68 (R Z191 u66 66) 68)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z5081,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨Z1750,(R Z6370 u104 104),Z1750,Z1750⟩,⟨Z2676,Z7333,Z2676,Z2676⟩⟩,⟨⟨Z560,Z3858,Z560,Z560⟩,⟨(R u72 Z1239 72),Z5184,(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨(R u101 Z2000 101),(R Z6607 u104 104),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u56 Z2876 56),Z7447,(R u56 Z2876 56),(R u56 Z2876 56)⟩⟩,⟨⟨Z747,Z4292,Z747,Z747⟩,⟨Z1470,Z5478,Z1470,Z1470⟩,⟨Z2325,Z6957,Z2325,Z2325⟩,⟨(R u57 Z3118 57),Z7563,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z908,Z4612,Z908,Z908⟩,⟨(R u27 Z1564 27),Z6030,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2465,Z7089,Z2465,Z2465⟩,⟨(R u56 Z3282 56),Z7732,(R u56 Z3282 56),(R u56 Z3282 56)⟩⟩⟩,⟨⟨⟨(R Z323 u8 8),Z3641,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u85 Z1124 85),Z5101,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z1811,(R Z6462 u104 104),Z1811,Z1811⟩,⟨(R u54 (R u37 Z2703 37) 54),Z7356,(R u54 (R u37 Z2703 37) 54),(R u54 (R u37 Z2703 37) 54)⟩⟩,⟨⟨Z644,Z3886,Z644,Z644⟩,⟨Z1344,Z5285,Z1344,Z1344⟩,⟨(R u74 Z2150 74),Z6667,(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨(R u121 Z2939 121),Z7474,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z770,(R Z4384 u36 36),Z770,Z770⟩,⟨Z1506,(R Z5598 u36 36),Z1506,Z1506⟩,⟨Z2368,Z6990,Z2368,Z2368⟩,⟨(R u54 Z3175 54),Z7651,(R u54 Z3175 54),(R u54 Z3175 54)⟩⟩,⟨⟨(R u27 Z941 27),Z4688,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1603,Z6085,Z1603,Z1603⟩,⟨(R u54 Z2553 54),(R Z7120 u104 104),(R u54 Z2553 54),(R u54 Z2553 54)⟩,⟨(R Z3315 u120 120),Z7761,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3372,(R Z7771 u104 104),(R u1 Z6 1)⟩,⟨(R u91 Z964 91),Z4724,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1621,Z6095,Z1621,Z1621⟩,⟨(R u54 Z2560 54),Z7128,(R u54 Z2560 54),(R u54 Z2560 54)⟩⟩,⟨⟨(R Z352 u69 69),Z3651,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1133,Z5110,Z1133,Z1133⟩,⟨Z1817,Z6474,Z1817,Z1817⟩,⟨(R u101 (R u85 Z2742 85) 101),Z7365,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨(R Z666 u69 69),Z4068,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u74 Z1353 74),Z5312,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u74 Z2163 74),Z6886,(R u74 Z2163 74),(R u74 Z2163 74)⟩,⟨(R u121 Z2944 121),Z7484,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z775,Z4412,Z775,Z775⟩,⟨Z1511,(R Z5665 u36 36),Z1511,Z1511⟩,⟨Z2376,Z6996,Z2376,Z2376⟩,⟨Z3188,Z7658,Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3463,(R Z7810 u104 104),(R u1 Z42 1)⟩,⟨(R Z1014 u4 4),Z5005,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨Z1645,Z6250,Z1645,Z1645⟩,⟨Z2606,(R Z7151 u104 104),Z2606,Z2606⟩⟩,⟨⟨(R u65 Z447 65),Z3746,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1184,(R Z5138 u36 36),Z1184,Z1184⟩,⟨(R u101 Z1894 101),Z6514,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u56 Z2815 56),Z7401,(R u56 Z2815 56),(R u56 Z2815 56)⟩⟩,⟨⟨Z700,(R Z4152 u36 36),Z700,Z700⟩,⟨(R u91 Z1390 91),Z5388,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u44 Z2227 44),Z6922,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u121 Z2976 121),Z7517,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u72 Z811 72),Z4492,(R u72 Z811 72),(R u72 Z811 72)⟩,⟨Z1529,(R Z5754 u36 36),Z1529,Z1529⟩,⟨Z2415,Z7023,Z2415,Z2415⟩,⟨Z3240,Z7687,Z3240,Z3240⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3564,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u68 Z1035 68),(R Z5063 u36 36),(R u68 Z1035 68),(R u68 Z1035 68)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6334,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u56 Z2648 56),Z7306,(R u56 Z2648 56),(R u56 Z2648 56)⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z3816,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨Z1212,Z5163,Z1212,Z1212⟩,⟨(R u37 Z1969 37),Z6562,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u56 (R u54 Z2863 54) 56),Z7433,(R u56 (R u54 Z2863 54) 56),(R u56 (R u54 Z2863 54) 56)⟩⟩,⟨⟨Z721,Z4248,Z721,Z721⟩,⟨(R u91 Z1423 91),Z5452,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u37 Z2296 37),Z6942,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨Z3089,(R Z7540 u104 104),Z3089,Z3089⟩⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R Z4563 u36 36),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1546,Z5816,Z1546,Z1546⟩,⟨Z2444,Z7070,Z2444,Z2444⟩,⟨Z3270,(R Z7710 u104 104),Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),Z3613,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1107,Z5088,Z1107,Z1107⟩,⟨(R Z1762 u66 66),Z6388,(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨Z2687,Z7339,Z2687,Z2687⟩⟩,⟨⟨(R u74 (R u68 Z593 68) 74),Z3864,(R u74 (R u68 Z593 68) 74),(R u74 (R u68 Z593 68) 74)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5202,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u121 Z2102 121),(R Z6614 u104 104),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 Z2923 57),(R Z7453 u104 104),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z755,Z4316,Z755,Z755⟩,⟨(R u85 Z1482 85),Z5494,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2342,Z6976,Z2342,Z2342⟩,⟨(R u121 Z3142 121),Z7637,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z916,Z4628,Z916,Z916⟩,⟨(R u27 Z1572 27),Z6065,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R (R Z2486 u104 104) u108 108),Z7107,(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,⟨Z3294,Z7739,Z3294,Z3294⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3378,Z7782,(R u1 Z11 1)⟩,⟨(R u91 Z973 91),Z4906,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1628,Z6116,Z1628,Z1628⟩,⟨Z2581,Z7133,Z2581,Z2581⟩⟩,⟨⟨(R u72 (R u68 Z385 68) 72),Z3666,(R u72 (R u68 Z385 68) 72),(R u72 (R u68 Z385 68) 72)⟩,⟨Z1148,Z5115,Z1148,Z1148⟩,⟨(R u68 Z1860 68),Z6486,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u56 (R u54 Z2755 54) 56),(R Z7372 u104 104),(R u56 (R u54 Z2755 54) 56),(R u56 (R u54 Z2755 54) 56)⟩⟩,⟨⟨Z671,(R Z4084 u36 36),Z671,Z671⟩,⟨(R u27 Z1377 27),Z5333,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u44 Z2175 44),Z6891,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u57 Z2948 57),Z7502,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z787,(R Z4432 u36 36),Z787,Z787⟩,⟨Z1515,Z5705,Z1515,Z1515⟩,⟨Z2380,(R Z7001 u104 104),Z2380,Z2380⟩,⟨Z3200,(R Z7663 u104 104),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3475,(R Z7817 u104 104),(R u1 Z100 1)⟩,⟨(R u68 Z1021 68),Z5021,(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨Z1650,Z6274,Z1650,Z1650⟩,⟨Z2626,Z7165,Z2626,Z2626⟩⟩,⟨⟨(R u74 Z489 74),Z3752,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u85 Z1189 85),Z5145,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u101 Z1899 101),Z6533,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2847,Z7406,Z2847,Z2847⟩⟩,⟨⟨(R u74 Z704 74),Z4164,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1394,Z5405,Z1394,Z1394⟩,⟨(R u44 Z2235 44),Z6927,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u121 Z2980 121),(R Z7523 u104 104),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z819,Z4512,Z819,Z819⟩,⟨Z1534,(R Z5771 u36 36),Z1534,Z1534⟩,⟨Z2430,Z7029,Z2430,Z2430⟩,⟨Z3247,Z7692,Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u68 Z175 68),Z3574,(R u68 Z175 68),(R u68 Z175 68)⟩,⟨(R u85 Z1073 85),Z5067,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6354,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u56 Z2654 56),(R Z7312 u104 104),(R u56 Z2654 56),(R u56 Z2654 56)⟩⟩,⟨⟨(R u91 Z546 91),Z3830,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R Z1222 u8 8),Z5172,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u37 Z1973 37),(R Z6570 u104 104),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u56 Z2869 56),Z7438,(R u56 Z2869 56),(R u56 Z2869 56)⟩⟩,⟨⟨Z728,Z4264,Z728,Z728⟩,⟨(R u91 Z1427 91),(R Z5466 u36 36),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u101 Z2310 101),Z6948,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R Z3101 u108 108),(R Z7545 u104 104),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z894,(R Z4580 u36 36),Z894,Z894⟩,⟨Z1550,Z5837,Z1550,Z1550⟩,⟨Z2449,Z7078,Z2449,Z2449⟩,⟨Z3274,Z7721,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u72 Z287 72),Z3619,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u54 Z1111 54),(R Z5092 u36 36),(R u54 Z1111 54),(R u54 Z1111 54)⟩,⟨(R Z1787 u36 36),Z6454,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2694 u120 120),(R Z7345 u104 104),(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨Z618,Z3875,Z618,Z618⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5237 u36 36),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2117,(R Z6622 u104 104),Z2117,Z2117⟩,⟨(R u121 Z2932 121),Z7459,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z760,Z4336,Z760,Z760⟩,⟨Z1496,(R Z5544 u36 36),Z1496,Z1496⟩,⟨(R Z2351 u38 38),Z6981,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3155,Z7642,Z3155,Z3155⟩⟩,⟨⟨Z927,Z4648,Z927,Z927⟩,⟨(R u91 Z1586 91),(R Z6071 u104 104),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u121 Z2519 121),Z7112,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3302,(R Z7744 u104 104),Z3302,Z3302⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3385,Z7789,(R u65 Z25 65)⟩,⟨(R u91 Z982 91),Z4930,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1632,(R Z6138 u104 104),Z1632,Z1632⟩,⟨(R Z2588 u118 118),Z7139,(R Z2588 u118 118),(R Z2588 u118 118)⟩⟩,⟨⟨(R u72 Z393 72),Z3691,(R u72 Z393 72),(R u72 Z393 72)⟩,⟨Z1167,Z5125,Z1167,Z1167⟩,⟨(R u37 Z1880 37),Z6490,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u54 Z2762 54),Z7384,(R u54 Z2762 54),(R u54 Z2762 54)⟩⟩,⟨⟨Z679,Z4100,Z679,Z679⟩,⟨(R u91 Z1381 91),Z5361,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2214,Z6896,Z2214,Z2214⟩,⟨(R u57 Z2952 57),Z7507,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z798 u8 8),Z4448,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1519,(R Z5714 u36 36),Z1519,Z1519⟩,⟨Z2389,Z7007,Z2389,Z2389⟩,⟨(R Z3208 u118 118),Z7674,(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3509,Z7839,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1027 68),Z5033,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨Z1654,Z6310,Z1654,Z1654⟩,⟨Z2633,Z7295,Z2633,Z2633⟩⟩,⟨⟨(R u74 Z497 74),Z3757,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1199,(R Z5150 u36 36),Z1199,Z1199⟩,⟨(R u101 Z1938 101),(R Z6538 u104 104),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R Z2854 u120 120),Z7423,(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨(R u74 Z708 74),Z4192,(R u74 Z708 74),(R u74 Z708 74)⟩,⟨(R u27 Z1398 27),Z5429,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u44 (R Z2245 u36 36) 44),Z6932,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7529,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u72 Z823 72),Z4528,(R u72 Z823 72),(R u72 Z823 72)⟩,⟨Z1538,(R Z5780 u36 36),Z1538,Z1538⟩,⟨Z2434,Z7036,Z2434,Z2434⟩,⟨Z3259,(R Z7697 u104 104),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z185 68) 72),Z3589,(R u72 (R u68 Z185 68) 72),(R u72 (R u68 Z185 68) 72)⟩,⟨(R u85 Z1081 85),Z5074,(R u85 Z1081 85),(R u85 Z1081 85)⟩,⟨(R (R Z1735 u36 36) u38 38),Z6362,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2662,Z7318,Z2662,Z2662⟩⟩,⟨⟨(R u91 Z555 91),Z3840,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u72 Z1233 72),Z5180,(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨(R u101 Z1997 101),Z6600,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u56 (R u54 Z2873 54) 56),Z7443,(R u56 (R u54 Z2873 54) 56),(R u56 (R u54 Z2873 54) 56)⟩⟩,⟨⟨Z737,Z4280,Z737,Z737⟩,⟨Z1447,Z5474,Z1447,Z1447⟩,⟨(R u101 Z2317 101),Z6953,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u57 Z3106 57),Z7557,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z904,Z4596,Z904,Z904⟩,⟨(R u27 Z1558 27),Z5854,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u44 Z2453 44),Z7085,(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨(R u56 Z3279 56),Z7726,(R u56 Z3279 56),(R u56 Z3279 56)⟩⟩⟩,⟨⟨⟨Z300,Z3635,Z300,Z300⟩,⟨(R u54 Z1115 54),Z5097,(R u54 Z1115 54),(R u54 Z1115 54)⟩,⟨Z1797,Z6459,Z1797,Z1797⟩,⟨(R Z2698 u120 120),Z7352,(R Z2698 u120 120),(R Z2698 u120 120)⟩⟩,⟨⟨Z640,Z3882,Z640,Z640⟩,⟨Z1329,(R Z5270 u36 36),Z1329,Z1329⟩,⟨(R u44 Z2129 44),(R Z6628 u104 104),(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨(R u121 Z2936 121),(R Z7464 u104 104),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z765,Z4360,Z765,Z765⟩,⟨Z1503,Z5587,Z1503,Z1503⟩,⟨Z2361,Z6986,Z2361,Z2361⟩,⟨(R u54 Z3172 54),Z7647,(R u54 Z3172 54),(R u54 Z3172 54)⟩⟩,⟨⟨(R Z934 u66 66),Z4672,(R Z934 u66 66),(R Z934 u66 66)⟩,⟨(R u91 Z1596 91),Z6081,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2541,Z7117,Z2541,Z2541⟩,⟨(R Z3311 u120 120),Z7755,(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3443,(R Z7804 u104 104),(R u65 Z32 65)⟩,⟨Z1002,Z4972,Z1002,Z1002⟩,⟨Z1640,Z6162,Z1640,Z1640⟩,⟨(R Z2592 u118 118),(R Z7146 u104 104),(R Z2592 u118 118),(R Z2592 u118 118)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3739,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u85 Z1176 85),Z5131,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u101 Z1889 101),(R Z6501 u104 104),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u54 (R Z2778 u38 38) 54),Z7393,(R u54 (R Z2778 u38 38) 54),(R u54 (R Z2778 u38 38) 54)⟩⟩,⟨⟨Z686,Z4120,Z686,Z686⟩,⟨(R u91 Z1385 91),(R Z5376 u36 36),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2221 u108 108),Z6917,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u57 Z2956 57),Z7512,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R Z803 u8 8),Z4468,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1525,Z5737,Z1525,Z1525⟩,⟨Z2404,(R Z7012 u104 104),Z2404,Z2404⟩,⟨Z3233,Z7680,Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3536,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u68 Z1031 68),Z5041,(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨Z1658,(R Z6318 u104 104),Z1658,Z1658⟩,⟨Z2644,Z7301,Z2644,Z2644⟩⟩,⟨⟨(R u74 (R Z506 u66 66) 74),Z3787,(R u74 (R Z506 u66 66) 74),(R u74 (R Z506 u66 66) 74)⟩,⟨(R u56 Z1205 56),(R Z5156 u36 36),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u37 Z1959 37),Z6550,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2858,Z7428,Z2858,Z2858⟩⟩,⟨⟨(R u74 Z714 74),Z4224,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u27 Z1403 27),Z5441,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u37 Z2278 37),Z6937,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7534,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u1 Z840 1),Z4548,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨Z1542,Z5799,Z1542,Z1542⟩,⟨Z2438,Z7058,Z2438,Z2438⟩,⟨Z3264,Z7704,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3598,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z5082,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨Z1752,(R Z6371 u104 104),Z1752,Z1752⟩,⟨Z2677,Z7334,Z2677,Z2677⟩⟩,⟨⟨Z565,Z3859,Z565,Z565⟩,⟨(R u72 Z1241 72),Z5185,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R Z6608 u104 104),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R u56 Z2878 56),Z7448,(R u56 Z2878 56),(R u56 Z2878 56)⟩⟩,⟨⟨Z751,Z4296,Z751,Z751⟩,⟨(R Z1473 u21 21),Z5479,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨Z2329,Z6971,Z2329,Z2329⟩,⟨(R u121 Z3132 121),Z7566,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z909,Z4616,Z909,Z909⟩,⟨(R u27 Z1565 27),Z6038,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2471,Z7090,Z2471,Z2471⟩,⟨Z3283,(R Z7733 u104 104),Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R Z324 u8 8),Z3642,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u85 Z1126 85),Z5106,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z1812,(R Z6463 u104 104),Z1812,Z1812⟩,⟨(R u54 (R u37 Z2706 37) 54),Z7357,(R u54 (R u37 Z2706 37) 54),(R u54 (R u37 Z2706 37) 54)⟩⟩,⟨⟨Z647,Z4052,Z647,Z647⟩,⟨(R u74 Z1345 74),Z5295,(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R u74 Z2152 74),Z6676,(R u74 Z2152 74),(R u74 Z2152 74)⟩,⟨(R u121 Z2940 121),Z7475,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z771,Z4388,Z771,Z771⟩,⟨Z1507,Z5601,Z1507,Z1507⟩,⟨Z2369,Z6991,Z2369,Z2369⟩,⟨(R u54 Z3176 54),(R Z7652 u104 104),(R u54 Z3176 54),(R u54 Z3176 54)⟩⟩,⟨⟨(R u27 Z945 27),Z4692,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1606,Z6087,Z1606,Z1606⟩,⟨(R u54 Z2554 54),Z7123,(R u54 Z2554 54),(R u54 Z2554 54)⟩,⟨(R Z3316 u120 120),Z7762,(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39640 ok39640)
