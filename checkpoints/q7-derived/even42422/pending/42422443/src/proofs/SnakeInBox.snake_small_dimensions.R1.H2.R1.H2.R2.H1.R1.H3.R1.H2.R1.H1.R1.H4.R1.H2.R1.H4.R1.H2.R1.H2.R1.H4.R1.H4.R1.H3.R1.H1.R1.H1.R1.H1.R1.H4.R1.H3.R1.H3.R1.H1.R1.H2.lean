import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1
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
private def s38244 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244315) (lf 8117288053041151606810) (lf 57349)) (node (lf 10773348927599102173218) (lf 954846693550620696) (lf 9445732885811436437596) (lf 10773348927599102173218)) (node (lf 9445602264933595545760) (lf 1135006073687605300) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16846282987) (lf 1071986461069115443) (lf 16846282987) (lf 16846282987))) (node (node (lf 6346382602072256233604) (lf 3342667) (lf 846764694902751264) (lf 6346382602072256233604)) (node (lf 61026184060943) (lf 1116991673299042356) (lf 61026184060943) (lf 61026184060943)) (node (lf 6241820693) (lf 135803645820940) (lf 6241820693) (lf 6241820693)) (node (lf 132507057660081) (lf 891809492638236684) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1677910037) (lf 105562444947520) (lf 990900780679266340) (lf 1677910037)) (node (lf 9002857884217955877012) (lf 7822176175558769311768) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 139103322218653) (lf 135803645935642) (lf 139103322218653) (lf 139103322218653)) (node (lf 16846250171) (lf 990879885126008846) (lf 16846250171) (lf 16846250171))) (node (node (lf 52228882882575) (lf 963857191004717086) (lf 999907980739330096) (lf 52228882882575)) (node (lf 139101174472891) (lf 1080959578550435886) (lf 139101174472891) (lf 139101174472891)) (node (lf 15504023779) (lf 990890336124108848) (lf 15504023779) (lf 15504023779)) (node (lf 70926621089889) (lf 8781343814799604269076) (lf 70926621089889) (lf 70926621089889)))) (node (node (node (lf 1335429) (lf 3309861) (lf 999883785980166170) (lf 1335429)) (node (lf 6912598055) (lf 116558702706772) (lf 6912598055) (lf 6912598055)) (node (lf 126458200121478) (lf 1135043457082949752) (lf 126458200121478) (lf 126458200121478)) (node (lf 139104127590573) (lf 1071933684510212108) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 96767761850508) (lf 3391845) (lf 891816091050278944) (lf 96767761850508)) (node (lf 1071961176731410598) (lf 1144019868133081152) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1108003719927611542) (lf 135800692178958) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2056403) (lf 1062958373106712588) (lf 2056403) (lf 2056403))) (node (node (lf 50031738740763) (lf 117657408987222) (lf 8781713118765142343716) (lf 50031738740763)) (node (lf 2023591) (lf 9371729699350954491928) (lf 2023591) (lf 2023591)) (node (lf 69825364418591) (lf 999897534305124384) (lf 69825364418591) (lf 69825364418591)) (node (lf 139105067049149) (lf 103358119886862) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1318945) (lf 105564659540032) (lf 9445804919216218685488) (lf 1318945)) (node (lf 9298023808194401697948) (lf 1008900885134966814) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 15369789605) (lf 114361826730044) (lf 15369789605) (lf 15369789605)) (node (lf 141304224751809) (lf 8117306064141126238228) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 11074117765) (lf 3326257) (lf 9445579727140221845530) (lf 11074117765)) (node (lf 101716705222821) (lf 1116979578671136798) (lf 101716705222821) (lf 101716705222821)) (node (lf 128657491869834) (lf 9298167925027583557696) (lf 128657491869834) (lf 128657491869834)) (node (lf 140203907735783) (lf 8707556834106585333772) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1220629) (lf 3309935) (lf 1153035864554602528) (lf 1220629)) (node (lf 106114751766697) (lf 1135043455203901560) (lf 106114751766697) (lf 106114751766697)) (node (lf 991329) (lf 135804450734094) (lf 991329) (lf 991329)) (node (lf 16712114405) (lf 9445795892225754628108) (lf 16712114405) (lf 16712114405))) (node (node (lf 86322065875085) (lf 837753102903230488) (lf 1071960072789655594) (lf 86322065875085)) (node (lf 12416622745) (lf 9371909843336049639448) (lf 12416622745) (lf 12416622745)) (node (lf 9371954918371161129118) (lf 990882085961695268) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 115457138711704186634747998) (lf 108864268107790) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 123705863954585) (lf 1008911878976176192) (lf 8781650081564498575420) (lf 123705863954585)) (node (lf 12953575583) (lf 8264952085320225423400) (lf 12953575583) (lf 12953575583)) (node (lf 16040911047) (lf 135804451602524) (lf 16040911047) (lf 16040911047)) (node (lf 3260675) (lf 8781442893991406600212) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1188972293469028356) (lf 3178813) (lf 8781650062872800903194) (lf 1188972293469028356)) (node (lf 103915460010125) (lf 123156846215264) (lf 103915460010125) (lf 103915460010125)) (node (lf 131956429430990) (lf 9372063014101892137072) (lf 131956429430990) (lf 131956429430990)) (node (lf 70926084186161) (lf 936838891842076684) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 7822230218758660702340) (lf 3187075) (lf 1071946878649974820) (lf 7822230218758660702340)) (node (lf 1466531) (lf 1134992878205894680) (lf 1466531) (lf 1466531)) (node (lf 16846151899) (lf 108861584236564) (lf 16846151899) (lf 16846151899)) (node (lf 2023639) (lf 738675003700232206) (lf 2023639) (lf 2023639))) (node (node (lf 6936696433977169445004) (lf 105563586388032) (lf 1153042459476590634) (lf 6936696433977169445004)) (node (lf 1126004373065261234) (lf 94569275555880) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 123710025212065) (lf 122053777408042) (lf 123710025212065) (lf 123710025212065)) (node (lf 2105473) (lf 130855843250190) (lf 2105473) (lf 2105473))) (node (node (lf 8265006124671624773776) (lf 1117024658312331376) (lf 1153043563686133854) (lf 8265006124671624773776)) (node (lf 70922862534689) (lf 8486457129393218813992) (lf 70922862534689) (lf 70922862534689)) (node (lf 1117024664420122792) (lf 130855843250227) (lf 1117024664420122792) (lf 1117024664420122792)) (node (lf 3326221) (lf 1062963871201722388) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 155655) (lf 3408159) (lf 738675004102967322) (lf 155655)) (node (lf 99517413499043) (lf 1035911486843437080) (lf 8781713150650979549278) (lf 99517413499043)) (node (lf 680003) (lf 1135009372222488634) (lf 680003) (lf 680003)) (node (lf 13429788193594314408036) (lf 1153052358504087662) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 774704907278172292) (lf 3178845) (lf 999887084515049504) (lf 774704907278172292)) (node (lf 61027123585067) (lf 1026922979286351930) (lf 61027123585067) (lf 61027123585067)) (node (lf 16443482325) (lf 1112518859728715788) (lf 16443482325) (lf 16443482325)) (node (lf 141303419117745) (lf 8707655913298387664908) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 2214797333) (lf 10470162499) (lf 990906278237405220) (lf 2214797333)) (node (lf 1515699) (lf 9150341748868272947224) (lf 1515699) (lf 1515699)) (node (lf 1135030266232520860) (lf 1071941381091909658) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 70926889558125) (lf 1153009474127265806) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 88521357615255) (lf 1080950779504255006) (lf 990906279042711600) (lf 88521357615255)) (node (lf 103916399599773) (lf 1116994972639232058) (lf 103916399599773) (lf 103916399599773)) (node (lf 15772442787) (lf 1071955129416925232) (lf 15772442787) (lf 15772442787)) (node (lf 116061638510497148659695712) (lf 6493974571253223391252) (lf 116061638510497148659695712) (lf 116061638510497148659695712)))) (node (node (node (lf 1204363) (lf 3457321) (lf 6936768489915630878746) (lf 1204363)) (node (lf 15503515811) (lf 131951865495664) (lf 15503515811) (lf 15503515811)) (node (lf 876623) (lf 8855301942174068244526) (lf 876623) (lf 876623)) (node (lf 1135039063399366828) (lf 666609713483513868) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 114361021759633) (lf 3457383) (lf 8707709967489032486944) (lf 114361021759633)) (node (lf 62125695688745) (lf 1026943870007279712) (lf 62125695688745) (lf 62125695688745)) (node (lf 8120885333) (lf 135801497583630) (lf 8120885333) (lf 8120885333)) (node (lf 1728691) (lf 999913475881549836) (lf 1728691) (lf 1728691))) (node (node (lf 10404369013426299748362) (lf 131951060148336) (lf 108863462703146) (lf 10404369013426299748362)) (node (lf 4362543157) (lf 9297969744653746339864) (lf 4362543157) (lf 4362543157)) (node (lf 105785658228184424395685918) (lf 1071955128343183392) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 141304224522429) (lf 122052099260430) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 53330676293657) (lf 837765197531136046) (lf 1062958376327938108) (lf 53330676293657)) (node (lf 4362592315) (lf 837764099965665320) (lf 4362592315) (lf 4362592315)) (node (lf 2007269) (lf 999902483382517820) (lf 2007269) (lf 2007269)) (node (lf 141303956250849) (lf 108861583605780) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 1351813) (lf 3473717) (lf 1062958374046236698) (lf 1351813)) (node (lf 58827831894059) (lf 783718703803252776) (lf 58827831894059) (lf 58827831894059)) (node (lf 7449731087) (lf 9298276011418640646208) (lf 7449731087) (lf 7449731087)) (node (lf 140203773485231) (lf 6493974566855176880140) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10182981044251920580612) (lf 3457393) (lf 9445723845626832846880) (lf 10182981044251920580612)) (node (lf 132503030833297) (lf 756690509506084888) (lf 132503030833297) (lf 132503030833297)) (node (lf 12691900407449786155032) (lf 129754385448974) (lf 12691900407449786155032) (lf 12691900407449786155032)) (node (lf 16980549845) (lf 738671705165299726) (lf 16980549845) (lf 16980549845))) (node (node (lf 121506572230797) (lf 1080947482781679640) (lf 122059079008298) (lf 121506572230797)) (node (lf 16711688377) (lf 9298239960631389061144) (lf 16711688377) (lf 16711688377)) (node (lf 6510338141) (lf 1112518861339328548) (lf 6510338141) (lf 6510338141)) (node (lf 141304358985967) (lf 1062952873400696846) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 106113677893785) (lf 1135012668542779456) (lf 9445804925813288452156) (lf 106113677893785)) (node (lf 17114325179) (lf 7084387486198430908456) (lf 17114325179) (lf 17114325179)) (node (lf 9076870067985174806694) (lf 129755661099116) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3547567) (lf 8191201126827155750932) (lf 3547567) (lf 3547567)))) (node (node (node (lf 221195) (lf 3326269) (lf 9445804907121590779930) (lf 221195)) (node (lf 846773498580074636) (lf 810743600102408238) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 131956429430928) (lf 98415686041612) (lf 131956429430928) (lf 131956429430928)) (node (lf 132507192107217) (lf 8781388846397831544844) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 2080579607) (lf 3416479) (lf 936845490522554404) (lf 2080579607)) (node (lf 33538661720085) (lf 7084261376612771282968) (lf 33538661720085) (lf 33538661720085)) (node (lf 9224371956933029675162) (lf 990890334245060628) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1153058410315284664) (lf 108861986127886) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 8117414157133615890572) (lf 123155772432480) (lf 1071986461069115434) (lf 8117414157133615890572)) (node (lf 1548349) (lf 864783497901375528) (lf 1548349) (lf 1548349)) (node (lf 141302345474257) (lf 130849266098218) (lf 141302345474257) (lf 141302345474257)) (node (lf 70927023841345) (lf 1071977664975962126) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 2617548835) (lf 1144046255204073539) (lf 999920077514719324) (lf 2617548835)) (node (lf 96718788228421268288241696) (lf 9150548923247225389096) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 136355549839528) (lf 140751448465536) (lf 136355549839528) (lf 136355549839528)) (node (lf 3260687) (lf 8707854076080038838292) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 286731) (lf 3211553) (lf 8117306067439661121562) (lf 286731)) (node (lf 8412490009117514285188) (lf 1143997877900525592) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1736836) (lf 1144019870012129344) (lf 1736836) (lf 1736836)) (node (lf 1639378441600868452) (lf 738667307118739468) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 9961593097067773902854) (lf 3293533) (lf 6936768493214165762080) (lf 9961593097067773902854)) (node (lf 91277957943850287122169894) (lf 1144016569598197818) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1098999269653364884) (lf 1153019920293822476) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 111830139851395718072385586) (lf 936852085981806604) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 101715631349909) (lf 11543904323) (lf 1153035864823037988) (lf 101715631349909)) (node (lf 2023609) (lf 864785696656195608) (lf 2023609) (lf 2023609)) (node (lf 53332690034775) (lf 806241101060374560) (lf 53332690034775) (lf 53332690034775)) (node (lf 68727329366109) (lf 108862657298446) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 122608365609119) (lf 810740295393411083) (lf 1153035865628344368) (lf 122608365609119)) (node (lf 139101174472885) (lf 1135012669683630144) (lf 139101174472885) (lf 139101174472885)) (node (lf 64328745918501) (lf 1153018270221000752) (lf 64328745918501) (lf 64328745918501)) (node (lf 141304359002305) (lf 8117288049742616723476) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 1089541) (lf 3260715) (lf 8781442897289941483546) (lf 1089541)) (node (lf 2751782949) (lf 94568604368926) (lf 2751782949) (lf 2751782949)) (node (lf 876635) (lf 8855274923874838855732) (lf 876635) (lf 876635)) (node (lf 69826572574767) (lf 8707529812508821061644) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1812111379) (lf 3244397) (lf 990900780410830880) (lf 1812111379)) (node (lf 1369155862660497448) (lf 1144037460319125600) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 6510272537) (lf 16577511438) (lf 6510272537) (lf 6510272537)) (node (lf 8121131093) (lf 8191345237617185357836) (lf 8121131093) (lf 8121131093))) (node (node (lf 8043492070650799079562) (lf 138548129792067) (lf 1062946276330831914) (lf 8043492070650799079562)) (node (lf 4362543145) (lf 8855301930079440338968) (lf 4362543145) (lf 4362543145)) (node (lf 123710025162911) (lf 1112485875990003748) (lf 123710025162911) (lf 123710025162911)) (node (lf 9445872513900345131228) (lf 846773490995822606) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10625756967207516225560) (lf 1135002772938129454) (lf 999913479102775356) (lf 10625756967207516225560)) (node (lf 4228341807) (lf 1135001675372658728) (lf 4228341807) (lf 4228341807)) (node (lf 16443547813) (lf 1071960072789655603) (lf 16443547813) (lf 16443547813)) (node (lf 9482770506747171700960) (lf 1062930883167993876) (lf 9482770506747171700960) (lf 9482770506747171700960)))) (node (node (node (lf 319495) (lf 3424567) (lf 999913476821073946) (lf 319495)) (node (lf 10994736881380117200906) (lf 1080956279210246184) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 16040730831) (lf 9372026969911710318676) (lf 16040730831) (lf 16040730831)) (node (lf 8855513644349823500462) (lf 8191075021639542636556) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 117110136283283) (lf 3424627) (lf 9445795903220870905888) (lf 117110136283283)) (node (lf 8855301943827497287824) (lf 837755302798901272) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 8255152219) (lf 140746078707726) (lf 8255152219) (lf 8255152219)) (node (lf 16443416757) (lf 108861583425550) (lf 16443416757) (lf 16443416757))) (node (node (lf 121506840682645) (lf 86871888715806) (lf 120960238452778) (lf 121506840682645)) (node (lf 33539064422427) (lf 94568604467230) (lf 33539064422427) (lf 33539064422427)) (node (lf 6510338081) (lf 98418102239274) (lf 6510338081) (lf 6510338081)) (node (lf 141304358756543) (lf 120959567364110) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 123708011454621) (lf 1135023663659057236) (lf 130855843971182) (lf 123708011454621)) (node (lf 1581121) (lf 9371783751342576058408) (lf 1581121) (lf 1581121)) (node (lf 16712081639) (lf 140750776959095) (lf 16712081639) (lf 16712081639)) (node (lf 3227913) (lf 114362498056212) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1155085) (lf 3440961) (lf 891802896910549024) (lf 1155085)) (node (lf 1062952877763625100) (lf 1035923581471342638) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14698602707) (lf 1112473779751305228) (lf 14698602707) (lf 14698602707)) (node (lf 16175194289) (lf 108861046734860) (lf 16175194289) (lf 16175194289))) (node (node (lf 10671562903) (lf 3408255) (lf 8781442902787499622436) (lf 10671562903)) (node (lf 93091568007182266614972436) (lf 8855148807692109463576) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 12839492374438441861204) (lf 1071955127537877012) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 8523833403) (lf 1071941381091704846) (lf 8523833403) (lf 8523833403))) (node (node (lf 18144022421519) (lf 138548935221372) (lf 936852088397725744) (lf 18144022421519)) (node (lf 68723839311925) (lf 1134999475544096808) (lf 68723839311925) (lf 68723839311925)) (node (lf 1153045214564942032) (lf 140746079264810) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 70927023743073) (lf 1153043558988234766) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 11208532131) (lf 85772108693528) (lf 1062971571809648734) (lf 11208532131)) (node (lf 106115557171361) (lf 9372062974519473537064) (lf 106115557171361) (lf 106115557171361)) (node (lf 7315742763) (lf 1071977669606621276) (lf 7315742763) (lf 7315742763)) (node (lf 3178773) (lf 8781650059574266019860) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178789) (lf 846761396367867930) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 95667981778990) (lf 1368103) (lf 1368103)) (node (lf 127008023044231) (lf 1144037462198173792) (lf 127008023044231) (lf 127008023044231)) (node (lf 130307900350637) (lf 114358604644364) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 97317584773261) (lf 3277151) (lf 8191147090228696973344) (lf 97317584773261)) (node (lf 104465417232550) (lf 1035933477075992640) (lf 104465417232550) (lf 104465417232550)) (node (lf 122609976631495) (lf 98416625664014) (lf 122609976631495) (lf 122609976631495)) (node (lf 2007251) (lf 9445579719443640451084) (lf 2007251) (lf 2007251))) (node (node (lf 101165338640532) (lf 102264245608506) (lf 9445723847825856102436) (lf 101165338640532)) (node (lf 1564839) (lf 1144008873553674264) (lf 1564839) (lf 1564839)) (node (lf 69825498701855) (lf 114361223086112) (lf 69825498701855) (lf 69825498701855)) (node (lf 114852675792889672658288700) (lf 1062939679260966926) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 999887088878043286) (lf 1116985074618007563) (lf 8781650074967428808752) (lf 999887088878043286)) (node (lf 103915996946589) (lf 1144037461124431968) (lf 103915996946589) (lf 103915996946589)) (node (lf 15906676963) (lf 108864268591164) (lf 15906676963) (lf 15906676963)) (node (lf 141304358904033) (lf 6493992585651732906004) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 1409392645) (lf 3178801) (lf 8117414153830718210074) (lf 1409392645)) (node (lf 3825606697) (lf 864777999537930270) (lf 3825606697) (lf 3825606697)) (node (lf 1695883) (lf 8855392024062220468288) (lf 1695883) (lf 1695883)) (node (lf 110620845065368920025317422) (lf 693631311247785996) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10403094675) (lf 3162479) (lf 1153030366996463648) (lf 10403094675)) (node (lf 106114751783085) (lf 1144040758854008934) (lf 106114751783085) (lf 106114751783085)) (node (lf 794709) (lf 16577593358) (lf 794709) (lf 794709)) (node (lf 8389566517) (lf 8707863078881247084556) (lf 8389566517) (lf 8389566517))) (node (node (lf 88521223397525) (lf 711652313336627224) (lf 114361826246698) (lf 88521223397525)) (node (lf 8120639529) (lf 8265105198911463276568) (lf 8120639529) (lf 8120639529)) (node (lf 140202699579551) (lf 114360216117284) (lf 140202699579551) (lf 140202699579551)) (node (lf 9335178535360133824700) (lf 999895880608120846) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 106113677910173) (lf 1080966174479351866) (lf 8707854098070271393852) (lf 106113677910173)) (node (lf 8523341871) (lf 9297942731852075089960) (lf 8523341871) (lf 8523341871)) (node (lf 1612353544697692198) (lf 1153057306910392380) (lf 1612353544697692198) (lf 1612353544697692198)) (node (lf 9482770504547611443392) (lf 936845489448812564) (lf 9482770504547611443392) (lf 9482770504547611443392)))) (node (node (node (lf 13356032135) (lf 3359035) (lf 8707854079378573721626) (lf 13356032135)) (node (lf 130304007577765) (lf 98967590404148) (lf 130304007577765) (lf 130304007577765)) (node (lf 132506252353743) (lf 9150666042126304673878) (lf 132506252353743) (lf 132506252353743)) (node (lf 1974385) (lf 738667307521572876) (lf 1974385) (lf 1974385))) (node (node (lf 117110136348821) (lf 3408249) (lf 114360215486500) (lf 117110136348821)) (node (lf 417827) (lf 1008892088639291416) (lf 417827) (lf 417827)) (node (lf 14832853203) (lf 738671706172063764) (lf 14832853203) (lf 14832853203)) (node (lf 974935) (lf 1062930883167813646) (lf 974935) (lf 974935))) (node (node (lf 103914386137229) (lf 11544002627) (lf 140751448047658) (lf 103914386137229)) (node (lf 94905178124558541550665754) (lf 1008893188419354654) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 70925010313249) (lf 13960110122) (lf 70925010313249) (lf 70925010313249)) (node (lf 9445881521099734106302) (lf 140750776958990) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 123708011454609) (lf 1135024763170685014) (lf 1071977670881689692) (lf 123708011454609)) (node (lf 35738221944865) (lf 9298023796645367906344) (lf 35738221944865) (lf 35738221944865)) (node (lf 16175112361) (lf 122059750793310) (lf 16175112361) (lf 16175112361)) (node (lf 3195149) (lf 1071965572898340884) (lf 3195149) (lf 3195149)))) (node (node (node (lf 147335430619140) (lf 3162443) (lf 8707601881097975398432) (lf 147335430619140)) (node (lf 61026184060971) (lf 837768496401563700) (lf 61026184060971) (lf 61026184060971)) (node (lf 6241820755) (lf 806241099718197260) (lf 6241820755) (lf 6241820755)) (node (lf 17248952557) (lf 1062926485121482764) (lf 17248952557) (lf 17248952557))) (node (node (lf 10671546503) (lf 3277185) (lf 8191201135623248773156) (lf 10671546503)) (node (lf 6936804533563976614036) (lf 6420223625954293252120) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1567320846489067604) (lf 1112477079225761818) (lf 1567320846489067604) (lf 1567320846489067604)) (node (lf 16980598971) (lf 792721498568917006) (lf 16980598971) (lf 16980598971))) (node (node (lf 52231030448159) (lf 810734803673841694) (lf 8781496952580097933360) (lf 52231030448159)) (node (lf 1423205656265465908) (lf 810743600907714606) (lf 1423205656265465908) (lf 1423205656265465908)) (node (lf 1153045214564843680) (lf 114361020866608) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 70926889590881) (lf 6493947549655459119124) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 29139809902627) (lf 783709907710230552) (lf 1153051260938616940) (lf 29139809902627)) (node (lf 141300197695649) (lf 1080959579624177710) (lf 141300197695649) (lf 141300197695649)) (node (lf 16040960235) (lf 1062971569863491678) (lf 16040960235) (lf 16040960235)) (node (lf 3293461) (lf 720660605593452570) (lf 3293461) (lf 3293461)))))) (node (node (node (node (node (lf 155653) (lf 3277083) (lf 8191075029336124031002) (lf 155653)) (node (lf 10773348921001831055364) (lf 963853892805378072) (lf 8781713149551467921500) (lf 10773348921001831055364)) (node (lf 9445602264933595480224) (lf 864793394579767354) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1126030764565946594) (lf 1071986465699643500) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 702640716170477700) (lf 3440975) (lf 108862388912160) (lf 702640716170477700)) (node (lf 25841409253391) (lf 1135006071808557108) (lf 25841409253391) (lf 25841409253391)) (node (lf 14832804051) (lf 990890333708189708) (lf 14832804051) (lf 14832804051)) (node (lf 17248952529) (lf 936845488911941644) (lf 17248952529) (lf 17248952529))) (node (node (lf 2214797335) (lf 83572548526104) (lf 999907979934023716) (lf 2214797335)) (node (lf 466983) (lf 8264898033328603856920) (lf 466983) (lf 466983)) (node (lf 139103053717661) (lf 990890334647713818) (lf 139103053717661) (lf 139103053717661)) (node (lf 16846119099) (lf 999887084514967566) (lf 16846119099) (lf 16846119099))) (node (node (lf 52231030431759) (lf 1008893187278503966) (lf 1062958375522631728) (lf 52231030431759)) (node (lf 103916399665325) (lf 1008905283047260212) (lf 103916399665325) (lf 103916399665325)) (node (lf 15772459235) (lf 1112511165563125808) (lf 15772459235) (lf 15772459235)) (node (lf 70926621089857) (lf 9445426601454356086804) (lf 70926621089857) (lf 70926621089857)))) (node (node (node (lf 1138823) (lf 3326245) (lf 1062934181702877210) (lf 1138823)) (node (lf 88859811084653856798556166) (lf 117658214334550) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1035945575865442438) (lf 1144050656337707128) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1135039063399416036) (lf 1152998479010840588) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 114359947894924) (lf 3424613) (lf 936852087323983904) (lf 114359947894924)) (node (lf 130854635823270) (lf 963886878154211412) (lf 130854635823270) (lf 130854635823270)) (node (lf 1108007568553853078) (lf 12012830734) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2056371) (lf 1071965572361469964) (lf 2056371) (lf 2056371))) (node (node (lf 10404224882845061103626) (lf 123154967126112) (lf 9445795905419894161444) (lf 10404224882845061103626)) (node (lf 2023575) (lf 6862999526919656341528) (lf 2023575) (lf 2023575)) (node (lf 105785658228184424664186958) (lf 1062947929088426016) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 141304224719037) (lf 13287899150) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 35736342749209) (lf 123156846174304) (lf 114362498383932) (lf 35736342749209)) (node (lf 9298023808194401632412) (lf 8265006123018195828766) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 16443613413) (lf 135803646214204) (lf 16443613413) (lf 16443613413)) (node (lf 141304224686305) (lf 8707601874500905631764) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 1155205) (lf 3375413) (lf 114362498105370) (lf 1155205)) (node (lf 11879653541) (lf 1134993977180651550) (lf 11879653541) (lf 11879653541)) (node (lf 1695823) (lf 9150666030031676768320) (lf 1695823) (lf 1695823)) (node (lf 132507192058031) (lf 8781343810401557757964) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 29138736029715) (lf 3342703) (lf 8191345248612301635616) (lf 29138736029715)) (node (lf 97318390276241) (lf 1144050654458658936) (lf 97318390276241) (lf 97318390276241)) (node (lf 794649) (lf 122052099334158) (lf 794649) (lf 794649)) (node (lf 16712114389) (lf 9445804899425009385484) (lf 16712114389) (lf 16712114389))) (node (node (lf 103914386186389) (lf 864774700667502616) (lf 1153024867290284074) (lf 103914386186389)) (node (lf 16711622837) (lf 9150593950447406153752) (lf 16711622837) (lf 16711622837)) (node (lf 9371954918370892693662) (lf 1112510065246175268) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 115457138711704186634747966) (lf 114361826246670) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 106113677910161) (lf 1080969473014235200) (lf 9445732868219250393148) (lf 106113677910161)) (node (lf 17114341567) (lf 9150395800859894513704) (lf 17114341567) (lf 17114341567)) (node (lf 15503777959) (lf 122059079008307) (lf 15503777959) (lf 15503777959)) (node (lf 3293443) (lf 9445525680646158417940) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1138699) (lf 3195197) (lf 9445732849527552720922) (lf 1138699)) (node (lf 130304812884133) (lf 131952939237488) (lf 130304812884133) (lf 130304812884133)) (node (lf 123159329751184) (lf 9372081028500401651824) (lf 123159329751184) (lf 123159329751184)) (node (lf 1657386792662171696) (lf 8117306059743079727116) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 7822230220957683957892) (lf 3219847) (lf 1153011673150603300) (lf 7822230220957683957892)) (node (lf 1466515) (lf 1144000077460652056) (lf 1466515) (lf 1466515)) (node (lf 14967070875) (lf 135802974797844) (lf 14967070875) (lf 14967070875)) (node (lf 2039929) (lf 84665214124046) (lf 2039929) (lf 2039929))) (node (node (lf 8117288054694580748428) (lf 105563585798208) (lf 1062971565098647594) (lf 8117288054694580748428)) (node (lf 9224227824150620029082) (lf 783718704608559144) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 141302345490641) (lf 135804584968234) (lf 141302345490641) (lf 141302345490641)) (node (lf 70927023841401) (lf 140751448047630) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 8265006124671624741008) (lf 1135039056821846128) (lf 1071986466974711916) (lf 8265006124671624741008)) (node (lf 70922862469153) (lf 9150539916047970631720) (lf 70922862469153) (lf 70922862469153)) (node (lf 131956832239784) (lf 130855843815534) (lf 131956832239784) (lf 131956832239784)) (node (lf 3162383) (lf 1071971070456479764) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 286727) (lf 3440927) (lf 6493992588950267789338) (lf 286727)) (node (lf 125906229502117) (lf 1080947483117223960) (lf 9445804944504986124382) (lf 125906229502117)) (node (lf 811075) (lf 1080969475228827712) (lf 811075) (lf 811075)) (node (lf 1639371844329750628) (lf 666609712007069708) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 43432789794823) (lf 3195229) (lf 1062937480237760544) (lf 43432789794823)) (node (lf 61026049810447) (lf 1080966174814896186) (lf 61026049810447) (lf 61026049810447)) (node (lf 14832803989) (lf 1071933684510515212) (lf 14832803989) (lf 14832803989)) (node (lf 9445818464107209818288) (lf 8781442889593360089100) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 204821) (lf 86871083409438) (lf 999913477492162596) (lf 204821)) (node (lf 1564857) (lf 783720903363379224) (lf 1564857) (lf 1564857)) (node (lf 1135028616763703452) (lf 1153019921233346586) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 70926889492573) (lf 90162772344846) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 105014166282395) (lf 1116979578335592478) (lf 999913478297468976) (lf 105014166282395)) (node (lf 139100906021021) (lf 1144016570403504186) (lf 139100906021021) (lf 139100906021021)) (node (lf 1053968771944571042) (lf 1112519961656279088) (lf 1053968771944571042) (lf 1053968771944571042)) (node (lf 141304359002361) (lf 6936696429023057936404) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 1335435) (lf 3162411) (lf 891809493577760794) (lf 1335435)) (node (lf 15503581351) (lf 136349912006776) (lf 15503581351) (lf 15503581351)) (node (lf 647179) (lf 9298023799943902789678) (lf 647179) (lf 647179)) (node (lf 1957999) (lf 891794099475218444) (lf 1957999) (lf 1957999))) (node (node (lf 936845490254913676) (lf 3539303) (lf 8781496943784004911136) (lf 936845490254913676)) (node (lf 62126769446959) (lf 1080987065535823968) (lf 62126769446959) (lf 62126769446959)) (node (lf 5839167513) (lf 103366105989134) (lf 5839167513) (lf 5839167513)) (node (lf 9224480056518695862450) (lf 1062963870664851468) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 85232590957989897410068490) (lf 131951059927107) (lf 114361020842026) (lf 85232590957989897410068490)) (node (lf 3825639465) (lf 7084387477402337886232) (lf 3825639465) (lf 3825639465)) (node (lf 123710025195735) (lf 1112519960582537248) (lf 123710025195735) (lf 123710025195735)) (node (lf 139104664527037) (lf 129749620178958) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1297071879269629976) (lf 864786795295408174) (lf 1071965575582695484) (lf 1297071879269629976)) (node (lf 4362592303) (lf 864785697729937448) (lf 4362592303) (lf 4362592303)) (node (lf 1876133) (lf 1112511166368432188) (lf 1876133) (lf 1876133)) (node (lf 141303956250817) (lf 114359141744660) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 1105927) (lf 3522869) (lf 1071965573300994074) (lf 1105927)) (node (lf 10994520702000933650442) (lf 837761899331797032) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1504262754990153742) (lf 9372062987713613070400) (lf 1504262754990153742) (lf 1504262754990153742)) (node (lf 140203773255855) (lf 891800696545083404) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 10182981059645284720658) (lf 3482023) (lf 8707863089876363362336) (lf 10182981059645284720658)) (node (lf 106114751733905) (lf 94568470216728) (lf 106114751733905) (lf 106114751733905)) (node (lf 1794139) (lf 135805524606990) (lf 1794139) (lf 1794139)) (node (lf 16980549813) (lf 81366679191566) (lf 16980549813) (lf 16980549813))) (node (node (lf 121508719730843) (lf 1116976279800709144) (lf 129755660517418) (lf 121508719730843)) (node (lf 12416524441) (lf 9372026936926361485336) (lf 12416524441) (lf 12416524441)) (node (lf 70925010329693) (lf 1071946878650048548) (lf 70925010329693) (lf 70925010329693)) (node (lf 141304358985951) (lf 1071960072789655566) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 123705863938201) (lf 1144019867797536832) (lf 120960239321180) (lf 123705863938201)) (node (lf 12819226783) (lf 8264979106917989695528) (lf 12819226783) (lf 12819226783)) (node (lf 16175128805) (lf 135805525344364) (lf 16175128805) (lf 16175128805)) (node (lf 3383707) (lf 8707709960891962720276) (lf 3383707) (lf 3383707)))) (node (node (node (lf 352267) (lf 3350935) (lf 738678302637850656) (lf 352267)) (node (lf 1062952877965025444) (lf 837765197866680366) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 14430150867) (lf 135799081385996) (lf 14430150867) (lf 14430150867)) (node (lf 132507192107185) (lf 9445471633052583362572) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 5838675991) (lf 3539325) (lf 8117360116132747804708) (lf 5838675991)) (node (lf 93089501971846011145191444) (lf 7822131139562495524888) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1810525) (lf 999897533499818004) (lf 1810525) (lf 1810525)) (node (lf 2056315) (lf 114359544266766) (lf 2056315) (lf 2056315))) (node (node (lf 1302559) (lf 123155772080195) (lf 1153051255569743914) (lf 1302559)) (node (lf 35738222026805) (lf 1008898685977493544) (lf 35738222026805) (lf 35738222026805)) (node (lf 123709890896033) (lf 130853897093162) (lf 123709890896033) (lf 123709890896033)) (node (lf 70927023808625) (lf 1153042459476590606) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 2885984291) (lf 1135043454868357240) (lf 1062970472298020956) (lf 2885984291)) (node (lf 96718788228421268288176160) (lf 9150593959243499175976) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1925227) (lf 999920075568562268) (lf 1925227) (lf 1925227)) (node (lf 3293455) (lf 8781641052375011262484) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 286739) (lf 3244321) (lf 8707601877799440515098) (lf 286739)) (node (lf 8412526037914533249156) (lf 86871888756766) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1867908) (lf 1080987067414872160) (lf 1867908) (lf 1867908)) (node (lf 139104396091627) (lf 76968632631308) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 9961593105863866925062) (lf 3342685) (lf 891809493980413984) (lf 9961593105863866925062)) (node (lf 91277957943850287122137102) (lf 954868683783176256) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1761367) (lf 81367283171342) (lf 1761367) (lf 1761367)) (node (lf 2023669) (lf 8191201122429109239820) (lf 2023669) (lf 2023669))) (node (node (lf 828750302635278484) (lf 95667176431662) (lf 8191345250811324891172) (lf 828750302635278484)) (node (lf 1564851) (lf 1080958478770372632) (lf 1564851) (lf 1564851)) (node (lf 69825498701915) (lf 108863664947232) (lf 69825498701915) (lf 69825498701915)) (node (lf 68727329235005) (lf 114360215437326) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 122606218076311) (lf 810740296400142376) (lf 8707854091473201627184) (lf 122606218076311)) (node (lf 106115557073053) (lf 1008923974744932438) (lf 106115557073053) (lf 106115557073053)) (node (lf 1603340847750594596) (lf 1153057306105086000) (lf 1603340847750594596) (lf 1603340847750594596)) (node (lf 141304358969585) (lf 8707583860102396117012) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 106501) (lf 3309867) (lf 9445525683944693301274) (lf 106501)) (node (lf 3288670247) (lf 783713206245113886) (lf 3288670247) (lf 3288670247)) (node (lf 12175328519692063621130) (lf 9150422829054728552500) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 69826438291535) (lf 8781316788803793485836) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 5570207763) (lf 3260781) (lf 999907979665588256) (lf 5570207763)) (node (lf 1369155863667154990) (lf 1117018061578109028) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 991319) (lf 13959061518) (lf 991319) (lf 991319)) (node (lf 8121131061) (lf 8707854071681992327180) (lf 8121131061) (lf 8121131061))) (node (node (lf 8043618172539944263818) (lf 139647641542782) (lf 1071953475719790634) (lf 8043618172539944263818)) (node (lf 4362543129) (lf 9371810764144247308312) (lf 4362543129) (lf 4362543129)) (node (lf 123710025097375) (lf 108863664980004) (lf 123710025097375) (lf 123710025097375)) (node (lf 9445872513900345131196) (lf 108863462703118) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1297089473536073752) (lf 1008905281906409524) (lf 1062963873886076988) (lf 1297089473536073752)) (node (lf 4228341791) (lf 1144008874627416104) (lf 4228341791) (lf 4228341791)) (node (lf 1892455) (lf 1153024867290284083) (lf 1892455) (lf 1892455)) (node (lf 9482770506747171700928) (lf 1071938082556952596) (lf 9482770506747171700928) (lf 9482770506747171700928)))) (node (node (node (lf 1543626759) (lf 3473719) (lf 1062963871604375578) (lf 1543626759)) (node (lf 90068884532267569981440010) (lf 1134999474738790440) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14966972615) (lf 9372081013107238862932) (lf 14966972615) (lf 14966972615)) (node (lf 9372026984762365821102) (lf 8707583855704349605900) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 99516339658901) (lf 3539315) (lf 9445804910420125663264) (lf 99516339658901)) (node (lf 1466419) (lf 864776900563173400) (lf 1466419) (lf 1466419)) (node (lf 6241869851) (lf 140749501890574) (lf 6241869851) (lf 6241869851)) (node (lf 991351) (lf 114359141564430) (lf 991351) (lf 991351))) (node (node (lf 103914654638221) (lf 86871888125982) (lf 122059750096938) (lf 103914654638221)) (node (lf 34638576050203) (lf 783713207050420254) (lf 34638576050203) (lf 34638576050203)) (node (lf 70925010329633) (lf 135801497583658) (lf 70925010329633) (lf 70925010329633)) (node (lf 140204578824415) (lf 122059079008270) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 106113677861009) (lf 1008923973604081750) (lf 140751448621184) (lf 106113677861009)) (node (lf 35738356162593) (lf 7822284270745919422504) (lf 35738356162593) (lf 35738356162593)) (node (lf 16175128745) (lf 140754065866880) (lf 16175128745) (lf 16175128745)) (node (lf 3260681) (lf 990900779605524500) (lf 3260681) (lf 3260681)))) (node (node (node (lf 147335430619140) (lf 3506497) (lf 936838893184253984) (lf 147335430619140)) (node (lf 8707709976289488437388) (lf 1116988374764159022) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14430134419) (lf 806232303625043980) (lf 14430134419) (lf 14430134419)) (node (lf 141303419363537) (lf 114358604873740) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 14429659287) (lf 3441023) (lf 9445525689442251440164) (lf 14429659287)) (node (lf 103916265447573) (lf 9150296712871999160344) (lf 103916265447573) (lf 103916265447573)) (node (lf 1567305453124927572) (lf 1112519959777230868) (lf 1567305453124927572) (lf 1567305453124927572)) (node (lf 17114833147) (lf 1153006175592333326) (lf 17114833147) (lf 17114833147))) (node (node (lf 52229017165847) (lf 139648446849150) (lf 8117414165925346115632) (lf 52229017165847)) (node (lf 1423172670715281460) (lf 1144006674798854184) (lf 1423172670715281460) (lf 1423172670715281460)) (node (lf 1013431976714698912) (lf 846775148047990832) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 70927023743041) (lf 1071986461069115406) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 15235063971) (lf 711652313672171544) (lf 1071978771064406110) (lf 15235063971)) (node (lf 106115557105825) (lf 9372080988917983051816) (lf 106115557105825) (lf 106115557105825)) (node (lf 7449960491) (lf 1112519964609069148) (lf 7449960491) (lf 7449960491)) (node (lf 3195157) (lf 8781713109969049321492) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1106053) (lf 3195173) (lf 108861986258970) (lf 1106053)) (node (lf 2751782947) (lf 98966516662324) (lf 2751782947) (lf 2751782947)) (node (lf 126458200178887) (lf 1117024660526923888) (lf 126458200178887) (lf 126458200178887)) (node (lf 139104127639725) (lf 990868890009583628) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 114909770817677) (lf 3318163) (lf 8707655924293503942688) (lf 114909770817677)) (node (lf 1071961176731410598) (lf 1080969473349779520) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 122609976533143) (lf 98417028366350) (lf 122609976533143) (lf 122609976533143)) (node (lf 2007219) (lf 114362497990668) (lf 2007219) (lf 2007219))) (node (node (lf 101165808427158) (lf 105562781081664) (lf 8707863092075386617892) (lf 101165808427158)) (node (lf 1564823) (lf 7084333434206809341976) (lf 1564823) (lf 1564823)) (node (lf 69825364451415) (lf 114359947681824) (lf 69825364451415) (lf 69825364451415)) (node (lf 141304224768221) (lf 1071946878649925646) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 999903581619609754) (lf 1116985074618228776) (lf 9445732861622180626480) (lf 999903581619609754)) (node (lf 139100905971885) (lf 8264898036627138740254) (lf 139100905971885) (lf 139100905971885)) (node (lf 1876195) (lf 135802975125564) (lf 1876195) (lf 1876195)) (node (lf 141304358904001) (lf 6936714443421567451156) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 2483134469) (lf 3211569) (lf 8191201130125690634266) (lf 2483134469)) (node (lf 10920724719606218145828) (lf 954849992085504030) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1925339) (lf 9298113881832055013440) (lf 1925339) (lf 1925339)) (node (lf 110621361578709332567638062) (lf 891797398010150924) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 14161191059) (lf 3211631) (lf 990906277968969760) (lf 14161191059)) (node (lf 97318524526737) (lf 1117024658647875696) (lf 97318524526737) (lf 97318524526737)) (node (lf 8120967253) (lf 120952453488654) (lf 8120967253) (lf 8120967253)) (node (lf 7852564533) (lf 8781650055176219508748) (lf 7852564533) (lf 7852564533))) (node (node (lf 88521223397517) (lf 94568201674776) (lf 990895278289027114) (lf 88521223397517)) (node (lf 8120639513) (lf 8855401009271242670104) (lf 8120639513) (lf 8120639513)) (node (lf 9371954918371161194702) (lf 135803646017572) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 9445872510601273245884) (lf 1062946276330831886) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 123705863954589) (lf 1135009370007896122) (lf 8781641074365243818044) (lf 123705863954589)) (node (lf 8523341855) (lf 9371729708147047514152) (lf 8523341855) (lf 8523341855)) (node (lf 1612353545167495206) (lf 13960265907) (lf 1612353545167495206) (lf 1612353545167495206)) (node (lf 9482761497348356702400) (lf 8117360107336654782484) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 108862792450183) (lf 3391803) (lf 8781641055673546145818) (lf 108862792450183)) (node (lf 103915728511117) (lf 102266125287482) (lf 103915728511117) (lf 103915728511117)) (node (lf 123709085573265) (lf 9372026976508780085344) (lf 123709085573265) (lf 123709085573265)) (node (lf 70926084202605) (lf 6493992581253686394892) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 6641530511650192507012) (lf 3424633) (lf 990882084149346340) (lf 6641530511650192507012)) (node (lf 417811) (lf 1026906487148806168) (lf 417811) (lf 417811)) (node (lf 16846135515) (lf 806234503185203220) (lf 16846135515) (lf 16846135515)) (node (lf 2040055) (lf 1071938082556772366) (lf 2040055) (lf 2040055))) (node (node (lf 121506572181645) (lf 95667981738030) (lf 999920069864292394) (lf 121506572181645)) (node (lf 105016045559963) (lf 1080950782457413662) (lf 105016045559963) (lf 105016045559963)) (node (lf 8657838113) (lf 13959618602) (lf 8657838113) (lf 8657838113)) (node (lf 9445881521099733975230) (lf 120960238452750) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 7084274890716363292816) (lf 1117015862219309152) (lf 1153042464174506076) (lf 7084274890716363292816)) (node (lf 70922862567473) (lf 9371810772940340330536) (lf 70922862567473) (lf 70922862567473)) (node (lf 16711983273) (lf 135804585902174) (lf 16711983273) (lf 16711983273)) (node (lf 3244301) (lf 1153030366191157268) (lf 3244301) (lf 3244301)))) (node (node (node (lf 86321394720901) (lf 3195211) (lf 8781388857392947822624) (lf 86321394720901)) (node (lf 61026184060967) (lf 864790094165835828) (lf 61026184060967) (lf 61026184060967)) (node (lf 5704933397) (lf 108863664783372) (lf 5704933397) (lf 5704933397)) (node (lf 16175177937) (lf 1071933684510441484) (lf 16175177937) (lf 16175177937))) (node (node (lf 14429708439) (lf 9664815171) (lf 8707709969688055742500) (lf 14429708439)) (node (lf 9002857885867424759972) (lf 6641584554839210524696) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123709890978005) (lf 806234503587856410) (lf 123709890978005) (lf 123709890978005)) (node (lf 17114816747) (lf 846764694902669326) (lf 17114816747) (lf 17114816747))) (node (node (lf 17044242358287) (lf 837756401438113822) (lf 9445579739234849751088) (lf 17044242358287)) (node (lf 106115557187765) (lf 837765198671986734) (lf 106115557187765) (lf 106115557187765)) (node (lf 1153045214430625952) (lf 114361223217200) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 70926889590849) (lf 891797398547021844) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 55528088969251) (lf 810731505474502680) (lf 1153052360450244718) (lf 55528088969251)) (node (lf 141300197630113) (lf 1116988376643207214) (lf 141300197630113) (lf 141300197630113)) (node (lf 15906726115) (lf 1071978764487606323) (lf 15906726115) (lf 15906726115)) (node (lf 3326229) (lf 6493974574551758274586) (lf 3326229) (lf 3326229)))))) (node (node (node (node (node (lf 286725) (lf 3293467) (lf 8707583863400931000346) (lf 286725)) (node (lf 10773348927598900822020) (lf 1008889889079164952) (lf 9445795936206219739228) (lf 10773348927598900822020)) (node (lf 9445602264933327044768) (lf 1008908582655885370) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1941613) (lf 1112519965682810988) (lf 1941613) (lf 1941613))) (node (node (lf 774698310208405636) (lf 3457359) (lf 114359947051040) (lf 774698310208405636)) (node (lf 61026049810471) (lf 1144013271063314484) (lf 61026049810471) (lf 61026049810471)) (node (lf 121510330785941) (lf 999897532962947084) (lf 121510330785941) (lf 121510330785941)) (node (lf 17248952497) (lf 8117360102938608271372) (lf 17248952497) (lf 17248952497))) (node (node (lf 204823) (lf 83572547936280) (lf 1062958374717325348) (lf 204823)) (node (lf 516135) (lf 8412471985918548705304) (lf 516135) (lf 516135)) (node (lf 1135030266232520916) (lf 999897533902471194) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 2072701) (lf 1062937480237678606) (lf 2072701) (lf 2072701))) (node (node (lf 86441664369572614550798358) (lf 1008893184392585246) (lf 1071965574777389104) (lf 86441664369572614550798358)) (node (lf 103916399665309) (lf 864793393506025530) (lf 103916399665309) (lf 103916399665309)) (node (lf 15772475619) (lf 1062947930162167856) (lf 15772475619) (lf 15772475619)) (node (lf 70926620958785) (lf 6051252713483388846100) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 1204359) (lf 3162407) (lf 1071941381091835930) (lf 1204359)) (node (lf 11745435815) (lf 123155772473440) (lf 11745435815) (lf 11745435815)) (node (lf 647235) (lf 1144052855360962684) (lf 647235) (lf 647235)) (node (lf 1080994218402152620) (lf 5903624713299868942348) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 114361021636748) (lf 3408231) (lf 8117414157129253093408) (lf 114361021636748)) (node (lf 1450033) (lf 1080980468466057300) (lf 1450033) (lf 1450033)) (node (lf 6510272597) (lf 16576233486) (lf 6510272597) (lf 6510272597)) (node (lf 1859795) (lf 1153030365654286348) (lf 1859795) (lf 1859795))) (node (node (lf 10404368998033136959498) (lf 125353990381668) (lf 9445804912619148918820) (lf 10404368998033136959498)) (node (lf 9076653869361316282518) (lf 7084360455804573614104) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 105784551419033653416149022) (lf 1112518861070893088) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 141304224653533) (lf 13958987790) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 53328528793625) (lf 131952938975299) (lf 990900782289879100) (lf 53328528793625)) (node (lf 9298023808193998979228) (lf 783720904437121064) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1941733) (lf 990895284127760444) (lf 1941733) (lf 1941733)) (node (lf 141304224686273) (lf 8781388850795878055956) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 11074183301) (lf 3391797) (lf 990900780008177690) (lf 11074183301)) (node (lf 12416589993) (lf 1144001176435408926) (lf 12416589993) (lf 12416589993)) (node (lf 7449862223) (lf 9298239982621621616704) (lf 7449862223) (lf 7449862223)) (node (lf 140203907735759) (lf 6051252709085342334988) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 46732801155093) (lf 3375473) (lf 8707854082677108604960) (lf 46732801155093)) (node (lf 106114751766673) (lf 1144052853481914492) (lf 106114751766673) (lf 106114751766673)) (node (lf 8120967193) (lf 122057803939854) (lf 8120967193) (lf 8120967193)) (node (lf 16712114357) (lf 693635708220506126) (lf 16712114357) (lf 16712114357))) (node (node (lf 121506572230805) (lf 963853892469833752) (lf 13960265770) (lf 121506572230805)) (node (lf 12953526441) (lf 9371954879332323426328) (lf 12953526441) (lf 12953526441)) (node (lf 9371950412022486253726) (lf 999897534573559844) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 115457138711704186634616894) (lf 990895278289027086) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 123705863954577) (lf 1080969471201927232) (lf 8781713131959281877052) (lf 123705863954577)) (node (lf 12819325103) (lf 9297969753449839362088) (lf 12819325103) (lf 12819325103)) (node (lf 131407143526599) (lf 122059079213150) (lf 131407143526599) (lf 131407143526599)) (node (lf 3318163) (lf 891816090244972564) (lf 3318163) (lf 3318163)))) (node (node (node (lf 106507) (lf 3277117) (lf 8781713113267584204826) (lf 106507)) (node (lf 130303739076749) (lf 138550009004156) (lf 130303739076749) (lf 130303739076749)) (node (lf 131955422773392) (lf 9372081032898448162936) (lf 131955422773392) (lf 131955422773392)) (node (lf 1657395039200722992) (lf 8191093036038052151308) (lf 1657395039200722992) (lf 1657395039200722992))) (node (node (lf 7822230220957885309060) (lf 3375485) (lf 6936768495413189017636) (lf 7822230220957885309060)) (node (lf 1482805) (lf 6198817661073102192664) (lf 1482805) (lf 1482805)) (node (lf 14698569883) (lf 114361222987796) (lf 14698569883) (lf 14698569883)) (node (lf 13872528070710259515448) (lf 792718200033984526) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 8117414157133615939732) (lf 116558702665812) (lf 1071978764487606314) (lf 8117414157133615939732)) (node (lf 1126003273486450842) (lf 810740302372831272) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 123710025113761) (lf 129749620252714) (lf 123710025113761) (lf 123710025113761)) (node (lf 70927023841393) (lf 999920069864292366) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 8265006124671490523280) (lf 1135039055815114819) (lf 1153051260267528300) (lf 8265006124671490523280)) (node (lf 96716463925156082222497824) (lf 9371900844932887904296) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 136354878750888) (lf 130855843324014) (lf 136354878750888) (lf 136354878750888)) (node (lf 3211535) (lf 1153035863749296148) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 548871) (lf 3490079) (lf 6936714446720102334490) (lf 548871)) (node (lf 6641602578041397330052) (lf 1116976280136253464) (lf 9445804952201567518828) (lf 6641602578041397330052)) (node (lf 15369674885) (lf 1116998272247857216) (lf 15369674885) (lf 15369674885)) (node (lf 1639378441600868458) (lf 693631310173945868) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 43433863667727) (lf 3244381) (lf 1071944679626719264) (lf 43433863667727)) (node (lf 61026049777679) (lf 1116994971833925690) (lf 61026049777679) (lf 61026049777679)) (node (lf 134705007206549) (lf 1071955127001006092) (lf 134705007206549) (lf 134705007206549)) (node (lf 1007733) (lf 9445525676248111906828) (lf 1007733) (lf 1007733))) (node (node (lf 270361) (lf 92368641548328) (lf 1062963872275464228) (lf 270361)) (node (lf 1515687) (lf 810742501127651352) (lf 1515687) (lf 1515687)) (node (lf 1135030266232471708) (lf 806234503990509600) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 70926889492541) (lf 792723697592205326) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 122606352326811) (lf 1134993976845107230) (lf 1062963873080770608) (lf 122606352326811)) (node (lf 106115557138605) (lf 1008911880117026880) (lf 106115557138605) (lf 106115557138605)) (node (lf 1876069) (lf 1153018270220443696) (lf 1876069) (lf 1876069)) (node (lf 141304359002353) (lf 891800697081954324) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 1335443) (lf 3195179) (lf 936845489851465754) (lf 1335443)) (node (lf 1384489) (lf 138548935262332) (lf 1384489) (lf 1384489)) (node (lf 745539) (lf 8855446057362144362542) (lf 745539) (lf 745539)) (node (lf 69826572574823) (lf 936830095748923404) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1204243) (lf 3178861) (lf 9445579730438756728864) (lf 1204243)) (node (lf 62126769446953) (lf 1117015862554853472) (lf 62126769446953) (lf 62126769446953)) (node (lf 794711) (lf 13289021454) (lf 794711) (lf 794711)) (node (lf 2007157) (lf 1071971069919608844) (lf 2007157) (lf 2007157))) (node (node (lf 102815008792731) (lf 136349106659448) (lf 990888681219162154) (lf 102815008792731)) (node (lf 3825639449) (lf 9297996766251510611992) (lf 3825639449) (lf 3825639449)) (node (lf 140202833862875) (lf 1153019921635999776) (lf 140202833862875) (lf 140202833862875)) (node (lf 139104664395965) (lf 130849266024462) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1297089471455674392) (lf 1008901983371526190) (lf 1153030368875511868) (lf 1297089471455674392)) (node (lf 4362592287) (lf 1008900885806055464) (lf 4362592287) (lf 4362592287)) (node (lf 16443613413) (lf 1062952878165819452) (lf 16443613413) (lf 16443613413)) (node (lf 141303956119745) (lf 990873288056324116) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 122887) (lf 3359031) (lf 1153030366593810458) (lf 122887)) (node (lf 10994736874783047434250) (lf 864783497096069160) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 14027448519) (lf 9372081002112122585152) (lf 14027448519) (lf 14027448519)) (node (lf 9372026984762366017742) (lf 936836692818788364) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10182981059645083369476) (lf 3359091) (lf 8781650066171335786528) (lf 10182981059645083369476)) (node (lf 132503030800529) (lf 783712107270357016) (lf 132503030800529) (lf 132503030800529)) (node (lf 6376104027) (lf 130853897093134) (lf 6376104027) (lf 6376104027)) (node (lf 16443547861) (lf 792714901499052046) (lf 16443547861) (lf 16443547861))) (node (node (lf 88521223348365) (lf 1134990678310223896) (lf 130855172161578) (lf 88521223348365)) (node (lf 16711622809) (lf 9298275989428408090648) (lf 16711622809) (lf 16711622809)) (node (lf 53332690051105) (lf 1071955128611618852) (lf 53332690051105) (lf 53332690051105)) (node (lf 141304358887647) (lf 1153024867290284046) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 106113677893777) (lf 1008922874092453972) (lf 122059750948958) (lf 106113677893777)) (node (lf 17114325167) (lf 9150422822457658785832) (lf 17114325167) (lf 17114325167)) (node (lf 16711999717) (lf 135805659562094) (lf 16711999717) (lf 16711999717)) (node (lf 3178761) (lf 8781496937186935144468) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1155211) (lf 3375425) (lf 6493992592248802672672) (lf 1155211)) (node (lf 1062946280693858444) (lf 864786795630952494) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14698586323) (lf 806225706555179020) (lf 14698586323) (lf 14698586323)) (node (lf 17248952559) (lf 792710503452721164) (lf 17248952559) (lf 17248952559))) (node (node (lf 2080563219) (lf 3359103) (lf 8191147092427720228900) (lf 2080563219)) (node (lf 93091568025198314593337380) (lf 7895918115857467949080) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 68725987057755) (lf 1062947928283119636) (lf 68725987057755) (lf 68725987057755)) (node (lf 8523849851) (lf 990876586591076366) (lf 8523849851) (lf 8523849851))) (node (node (lf 18144022454287) (lf 131951865454704) (lf 1153052355081388074) (lf 18144022454287)) (node (lf 68723839311931) (lf 1080956280015552552) (lf 68723839311931) (lf 68723839311931)) (node (lf 141302345474209) (lf 135805658841130) (lf 141302345474209) (lf 141302345474209)) (node (lf 70927023808609) (lf 1062971565098647566) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 6644080675) (lf 1144050654123114616) (lf 1071977671552778332) (lf 6644080675)) (node (lf 96718788228421268019740704) (lf 9298167911833444024360) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 7449976939) (lf 1062970470351863900) (lf 7449976939) (lf 7449976939)) (node (lf 3326223) (lf 9445723839029763080212) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 548883) (lf 3277089) (lf 8781388854094412939290) (lf 548883)) (node (lf 8412526040113556504708) (lf 92369446895656) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15302557828) (lf 1117015864433901664) (lf 15302557828) (lf 15302557828)) (node (lf 132507057873069) (lf 792710503452491788) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 9961593105864873598986) (lf 3162463) (lf 936845490254118944) (lf 9961593105864873598986)) (node (lf 131403519221927) (lf 963875883037933632) (lf 131403519221927) (lf 131403519221927)) (node (lf 6376054867) (lf 98416222961678) (lf 6376054867) (lf 6376054867)) (node (lf 2056437) (lf 8707709956493916209164) (lf 2056437) (lf 2056437))) (node (node (lf 87971199107220) (lf 98965711314996) (lf 8707854084876131860516) (lf 87971199107220)) (node (lf 1466535) (lf 1116987275789402136) (lf 1466535) (lf 1466535)) (node (lf 69825498701911) (lf 135802974896160) (lf 69825498701911) (lf 69825498701911)) (node (lf 68726792364093) (lf 990882084149297166) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 122608365592731) (lf 864783491928686632) (lf 8781641067768174051376) (lf 122608365592731)) (node (lf 139101174472877) (lf 1144031963566293078) (lf 139101174472877) (lf 139101174472877)) (node (lf 1603345245797105700) (lf 108864268107827) (lf 1603345245797105700) (lf 1603345245797105700)) (node (lf 141304358969569) (lf 8781370836397368541204) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 172037) (lf 3326251) (lf 891816090647625754) (lf 172037)) (node (lf 3288670245) (lf 810734804009386014) (lf 3288670245) (lf 3288670245)) (node (lf 1794255) (lf 8265006135112823734324) (lf 1794255) (lf 1794255)) (node (lf 69826438291503) (lf 5903651734897633214476) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1812127763) (lf 3309933) (lf 1062958374448889888) (lf 1812127763)) (node (lf 1369155863667154984) (lf 1135032460087623780) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 712729) (lf 13960110094) (lf 712729) (lf 712729)) (node (lf 8389566565) (lf 8781641047976964751372) (lf 8389566565) (lf 8389566565))) (node (node (lf 8043618171440365453450) (lf 85772108652568) (lf 1153018270220419114) (lf 8043618171440365453450)) (node (lf 8120705081) (lf 8855392002071987912728) (lf 8120705081) (lf 8120705081)) (node (lf 140202833862815) (lf 114360215560228) (lf 140202833862815) (lf 140202833862815)) (node (lf 9445872513900345000124) (lf 114361020841998) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 88521357631641) (lf 864793392365174842) (lf 1071971073140834364) (lf 88521357631641)) (node (lf 8523341883) (lf 7084333443002902364200) (lf 8523341883) (lf 8523341883)) (node (lf 61029808365607) (lf 1153024870713393212) (lf 61029808365607) (lf 61029808365607)) (node (lf 9482770506747171569856) (lf 6936768486617095995412) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 2617368583) (lf 3506487) (lf 1071971070859132954) (lf 2617368583)) (node (lf 103915728511141) (lf 1144006673993547816) (lf 103915728511141) (lf 103915728511141)) (node (lf 16040714439) (lf 9150593984532266614870) (lf 16040714439) (lf 16040714439)) (node (lf 9372026984762097385646) (lf 8781370831999322030092) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 117108525703317) (lf 3252619) (lf 792723697592254500) (lf 117108525703317)) (node (lf 434227) (lf 954848893110747160) (lf 434227) (lf 434227)) (node (lf 6376087579) (lf 140746079264782) (lf 6376087579) (lf 6376087579)) (node (lf 1040503) (lf 990873288056143886) (lf 1040503) (lf 1040503))) (node (node (lf 121506840682637) (lf 92369446264872) (lf 129756331606058) (lf 121506840682637)) (node (lf 67623924883483) (lf 864778000343236638) (lf 67623924883483) (lf 67623924883483)) (node (lf 8657838173) (lf 13289021482) (lf 8657838173) (lf 8657838173)) (node (lf 140203773386943) (lf 129755660517390) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 123705863905425) (lf 1080981567642140758) (lf 999920076843630684) (lf 123705863905425)) (node (lf 70922862583841) (lf 8265006128515753967656) (lf 70922862583841) (lf 70922862583841)) (node (lf 16711999657) (lf 120960239165532) (lf 16711999657) (lf 16711999657)) (node (lf 3293449) (lf 999907978860281876) (lf 3293449) (lf 3293449)))) (node (node (node (lf 147335430619140) (lf 3522881) (lf 8117306070738196004896) (lf 147335430619140)) (node (lf 1433647) (lf 1135002773273673774) (lf 1433647) (lf 1433647)) (node (lf 981902380739747986) (lf 806234502648332300) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 141303419363505) (lf 990868890009813004) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10671546515) (lf 3473791) (lf 936852087592419364) (lf 10671546515)) (node (lf 101716973625493) (lf 9297870665461944008728) (lf 101716973625493) (lf 101716973625493)) (node (lf 1567320846489067610) (lf 1153019920830693396) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 16980599019) (lf 738678302235164686) (lf 16980599019) (lf 16980599019))) (node (node (lf 34636831121423) (lf 94568604327966) (lf 8191201142220318539824) (lf 34636831121423)) (node (lf 1423205656265465914) (lf 102266125385786) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 1153045214564941984) (lf 1112492473865175088) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 70927023611969) (lf 1153051255569743886) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 1017911383462019235) (lf 756688309945958424) (lf 1153043564357222494) (lf 1017911383462019235)) (node (lf 141300197728417) (lf 864786797510000686) (lf 141300197728417) (lf 141300197728417)) (node (lf 7181459499) (lf 1153042462899437660) (lf 7181459499) (lf 7181459499)) (node (lf 3227925) (lf 9445804903823055896596) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 1138821) (lf 3227941) (lf 114359544397850) (lf 1138821)) (node (lf 3154452519) (lf 102265051545658) (lf 3154452519) (lf 3154452519)) (node (lf 117661570228358) (lf 1135039059036438640) (lf 117661570228358) (lf 117661570228358)) (node (lf 132507057823917) (lf 999876089398542348) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 114910844559501) (lf 3342687) (lf 8781442900588476366880) (lf 114910844559501)) (node (lf 130853696299174) (lf 1116998270368809024) (lf 130853696299174) (lf 130853696299174)) (node (lf 1108007568553951430) (lf 87968916439054) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2023635) (lf 990900779068653580) (lf 2023635) (lf 2023635))) (node (node (lf 101165808427156) (lf 105562780491840) (lf 8781650068370359042084) (lf 101165808427156)) (node (lf 2023615) (lf 8264925054926368129048) (lf 2023615) (lf 2023615)) (node (lf 52232909938719) (lf 135803645984800) (lf 52232909938719) (lf 52232909938719)) (node (lf 141304224768189) (lf 1153011673150554126) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 999903581619609750) (lf 95669055479854) (lf 8781713125362212110384) (lf 999903581619609750)) (node (lf 139100905906333) (lf 9297915704756752678942) (lf 139100905906333) (lf 139100905906333)) (node (lf 15369789605) (lf 114361826246707) (lf 15369789605) (lf 15369789605)) (node (lf 141304224751857) (lf 891802896105242644) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 2483200005) (lf 3244337) (lf 8707709964190497603610) (lf 2483200005)) (node (lf 97318121824421) (lf 1008893187614048286) (lf 97318121824421) (lf 97318121824421)) (node (lf 1794187) (lf 9371900858127027437632) (lf 1794187) (lf 1794187)) (node (lf 140203907735787) (lf 936833394283855884) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10403111059) (lf 3260783) (lf 1062963872007028768) (lf 10403111059)) (node (lf 132503030849709) (lf 1135039057157390448) (lf 132503030849709) (lf 132503030849709)) (node (lf 991317) (lf 120958292295694) (lf 991317) (lf 991317)) (node (lf 7852433461) (lf 9445732841830971326476) (lf 7852433461) (lf 7852433461))) (node (node (lf 103914654638235) (lf 783709907374686232) (lf 999902477677985834) (lf 103914654638235)) (node (lf 12953526453) (lf 9150548914451132366872) (lf 12953526453) (lf 12953526453)) (node (lf 8265145767599913156766) (lf 990882084149420068) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 2089087) (lf 1071953475719790606) (lf 2089087) (lf 2089087))) (node (node (lf 88521357598865) (lf 954868683447631936) (lf 9445723861019995635772) (lf 88521357598865)) (node (lf 12953575611) (lf 6862999535715749363752) (lf 12953575611) (lf 12953575611)) (node (lf 16040911075) (lf 16577593542) (lf 16040911075) (lf 16040911075)) (node (lf 3162371) (lf 8191147083631627206676) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2751668231) (lf 3506491) (lf 9445723842328297963546) (lf 2751668231)) (node (lf 130304812916909) (lf 105564660170816) (lf 130304812916909) (lf 130304812916909)) (node (lf 132505178595473) (lf 9372063005305799114848) (lf 132505178595473) (lf 132505178595473)) (node (lf 62129856946225) (lf 6936714439023520940044) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 7822122132367603810436) (lf 3449251) (lf 999889283538305060) (lf 7822122132367603810436)) (node (lf 1482931) (lf 1080949682677350424) (lf 1482931) (lf 1482931)) (node (lf 14832853147) (lf 738671710735466516) (lf 14832853147) (lf 14832853147)) (node (lf 2089207) (lf 1153002877057400846) (lf 2089207) (lf 2089207))) (node (node (lf 121508719730837) (lf 98966516621364) (lf 1062970465587003434) (lf 121508719730837)) (node (lf 138001394393243) (lf 1134993977985957918) (lf 138001394393243) (lf 138001394393243)) (node (lf 123710025212113) (lf 16577593386) (lf 123710025212113) (lf 123710025212113)) (node (lf 9445881518900173848766) (lf 122059750096910) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 8264866511433774596240) (lf 1135030260728823904) (lf 1062971571138560094) (lf 8264866511433774596240)) (node (lf 70922862567457) (lf 7896161319033439420456) (lf 70922862567457) (lf 70922862567457)) (node (lf 16712081577) (lf 129756332187756) (lf 16712081577) (lf 16712081577)) (node (lf 3260685) (lf 990906277163663380) (lf 3260685) (lf 3260685)))) (node (node (node (lf 95117487743109) (lf 3260747) (lf 9445471644047699640352) (lf 95117487743109)) (node (lf 34637904994319) (lf 1035926880006225972) (lf 34637904994319) (lf 34637904994319)) (node (lf 51132995624981) (lf 135802974732300) (lf 51132995624981) (lf 51132995624981)) (node (lf 16175177905) (lf 1152998479011069964) (lf 16175177905) (lf 16175177905))) (node (node (lf 14429642887) (lf 83572212391960) (lf 9445579732637779984420) (lf 14429642887)) (node (lf 9002857885867424759956) (lf 6862945483724127797272) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 139103322218709) (lf 135800021139482) (lf 139103322218709) (lf 139103322218709)) (node (lf 17114816731) (lf 108862388830222) (lf 17114816731) (lf 17114816731))) (node (node (lf 34636696870927) (lf 864777999202385950) (lf 114362498285616) (lf 34636696870927)) (node (lf 106115557187757) (lf 864786796436258862) (lf 106115557187757) (lf 106115557187757)) (node (lf 6913040483) (lf 114361021423664) (lf 6913040483) (lf 6913040483)) (node (lf 70926889525313) (lf 936833394820726804) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 55528894308389) (lf 837753103238774808) (lf 8707863122861712195676) (lf 55528894308389)) (node (lf 7121298999747529801888) (lf 837768498280611892) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 16846266603) (lf 1071978769118249054) (lf 16846266603) (lf 16846266603)) (node (lf 3162395) (lf 891800697484607514) (lf 3162395) (lf 3162395)))))) (node (node (node (node (node (lf 548869) (lf 3326235) (lf 8781370839695903424538) (lf 548869)) (node (lf 10773348927599102173188) (lf 1026904287588679704) (lf 9445804943405474496604) (lf 10773348927599102173188)) (node (lf 9445602263833815416992) (lf 1080966176693944378) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 68727060930661) (lf 1153051258992459884) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 774704907479523466) (lf 3227993) (lf 990879885126090784) (lf 774704907479523466)) (node (lf 34637770743823) (lf 864793392700719162) (lf 34637770743823) (lf 34637770743823)) (node (lf 14295916693) (lf 1062947927746248716) (lf 14295916693) (lf 14295916693)) (node (lf 16174948529) (lf 8191147079233580695564) (lf 16174948529) (lf 16174948529))) (node (node (lf 2214797333) (lf 10470162571) (lf 1071965573972082724) (lf 2214797333)) (node (lf 93696104730989123072213014) (lf 8855193843688383250456) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1008927827197329564) (lf 1062947928685772826) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 68727732019293) (lf 1071944679626637326) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 86441664369572064459407374) (lf 1080950781316562974) (lf 1153030368070205488) (lf 86441664369572064459407374)) (node (lf 139100906021045) (lf 1008908581582143546) (lf 139100906021045) (lf 139100906021045)) (node (lf 15504007331) (lf 1071953475719815216) (lf 15504007331) (lf 15504007331)) (node (lf 70926084087873) (lf 720657307058569236) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 1335431) (lf 3375401) (lf 1153006175592464410) (lf 1335431)) (node (lf 15503532199) (lf 126454307356774) (lf 15503532199) (lf 15503532199)) (node (lf 745551) (lf 7084387489496965791790) (lf 745551) (lf 745551)) (node (lf 1135039063399415980) (lf 6051198665889813790732) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 936845490254913676) (lf 3424615) (lf 8191201133424225517600) (lf 936845490254913676)) (node (lf 35737416622121) (lf 1117009265485086804) (lf 35737416622121) (lf 35737416622121)) (node (lf 712789) (lf 98418102239246) (lf 712789) (lf 712789)) (node (lf 1859763) (lf 990906276626792460) (lf 1859763) (lf 1859763))) (node (node (lf 10404369013426501148682) (lf 125353990062147) (lf 846773490995822634) (lf 10404369013426501148682)) (node (lf 1515577) (lf 8855247886883911794712) (lf 1515577) (lf 1515577)) (node (lf 105785658228184424664121374) (lf 1071944679626792992) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 141304224653501) (lf 120952453414926) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 53330676293663) (lf 810743599766863918) (lf 999907981544636476) (lf 53330676293663)) (node (lf 1564735) (lf 810742502201393192) (lf 1564735) (lf 1564735)) (node (lf 15906676901) (lf 1112510066856788028) (lf 15906676901) (lf 15906676901)) (node (lf 141304224555201) (lf 792714901499232276) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 1220741) (lf 3424565) (lf 999907979262935066) (lf 1220741)) (node (lf 828759099802173604) (lf 94569275457576) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 6375989263) (lf 9372026958916594040896) (lf 6375989263) (lf 6375989263)) (node (lf 140203907735727) (lf 720652909012058124) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10182836929063844724740) (lf 3441009) (lf 8781641058972081029152) (lf 10182836929063844724740)) (node (lf 132504104607917) (lf 711654513232298008) (lf 132504104607917) (lf 132504104607917)) (node (lf 991257) (lf 122053777408014) (lf 991257) (lf 991257)) (node (lf 16980549861) (lf 720657306387382286) (lf 16980549861) (lf 16980549861))) (node (node (lf 103914386186381) (lf 1008889888743620632) (lf 120959567364138) (lf 103914386186381)) (node (lf 12953526425) (lf 9150666008041444212760) (lf 12953526425) (lf 12953526425)) (node (lf 1843297) (lf 1062947929356861476) (lf 1843297) (lf 1843297)) (node (lf 115457138711701987074490430) (lf 999902477677985806) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 88521223381137) (lf 1116998270033264704) (lf 9445795918614033694780) (lf 88521223381137)) (node (lf 12819325087) (lf 9371756729744811786280) (lf 12819325087) (lf 12819325087)) (node (lf 131407143297191) (lf 129755660517427) (lf 131407143297191) (lf 131407143297191)) (node (lf 3326211) (lf 936852086518677524) (lf 3326211) (lf 3326211)))) (node (node (node (lf 122891) (lf 3309885) (lf 9445795899922336022554) (lf 122891)) (node (lf 130304812884109) (lf 139649520631934) (lf 130304812884109) (lf 130304812884109)) (node (lf 1080987069898670224) (lf 135805658841139) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16175194349) (lf 8707601870102859120652) (lf 16175194349) (lf 16175194349))) (node (node (lf 1237015) (lf 3391869) (lf 891809494248849444) (lf 1237015)) (node (lf 31339638464533) (lf 774706007527112728) (lf 31339638464533) (lf 31339638464533)) (node (lf 16846119067) (lf 135803645886484) (lf 16846119067) (lf 16846119067)) (node (lf 17249018041) (lf 846761396367736846) (lf 17249018041) (lf 17249018041))) (node (node (lf 8117414157133615939724) (lf 117658214293590) (lf 1153043558988234794) (lf 8117414157133615939724)) (node (lf 1126004372998078618) (lf 837761900137103400) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 141302345490593) (lf 129750358917162) (lf 141302345490593) (lf 141302345490593)) (node (lf 70927023841377) (lf 1062970465587003406) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 1335331) (lf 1144046256076603504) (lf 1153052359779156078) (lf 1335331)) (node (lf 96718788228421268288241712) (lf 8265105207707556298792) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 136355549855912) (lf 135805659644014) (lf 136355549855912) (lf 136355549855912)) (node (lf 3244303) (lf 8191345242015231868948) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 155659) (lf 3178785) (lf 936838892781600794) (lf 155659)) (node (lf 8412526040113757855906) (lf 1134990678645768216) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1867988) (lf 1135012670757371968) (lf 1867988) (lf 1867988)) (node (lf 1639378441399517284) (lf 720652908340822028) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 9961448981879698046982) (lf 3277149) (lf 1153009474127347744) (lf 9961448981879698046982)) (node (lf 61027123585039) (lf 1135009370343440442) (lf 61027123585039) (lf 61027123585039)) (node (lf 16443416725) (lf 1112519959240359948) (lf 16443416725) (lf 16443416725)) (node (lf 958563) (lf 891816089708101644) (lf 958563) (lf 958563))) (node (node (lf 88520954929301) (lf 11543904395) (lf 1071971071530221604) (lf 88520954929301)) (node (lf 1515671) (lf 837764098891923480) (lf 1515671) (lf 1515671)) (node (lf 1826911) (lf 1112479278651703328) (lf 1826911) (lf 1826911)) (node (lf 70926889361469) (lf 846766893925957646) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 122606352326807) (lf 1144001176099864606) (lf 1071971072335527984) (lf 122606352326807)) (node (lf 106115557138589) (lf 1080969474155085888) (lf 106115557138589) (lf 106115557138589)) (node (lf 59930162520101) (lf 1153019922709741616) (lf 59930162520101) (lf 59930162520101)) (node (lf 141304359002337) (lf 936836693355659284) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 729663413244969092) (lf 3244331) (lf 8191147086930162090010) (lf 729663413244969092)) (node (lf 26940786663461) (lf 139648446890110) (lf 26940786663461) (lf 26940786663461)) (node (lf 876611) (lf 8264979113515059462196) (lf 876611) (lf 876611)) (node (lf 62129856897071) (lf 8117234002149041668108) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1543675923) (lf 3195245) (lf 114362498154528) (lf 1543675923)) (node (lf 11216124835161333678120) (lf 1135030261064368224) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 8120967255) (lf 13288529934) (lf 8120967255) (lf 8120967255)) (node (lf 8389599349) (lf 1153035863212425228) (lf 8389599349) (lf 8389599349))) (node (node (lf 6862900449933387776138) (lf 138548129915004) (lf 999895880608120874) (lf 6862900449933387776138)) (node (lf 8120639541) (lf 8265006119719660945432) (lf 8120639541) (lf 8120639541)) (node (lf 140202833862871) (lf 806241101328810020) (lf 140202833862871) (lf 140202833862871)) (node (lf 139104127525053) (lf 140746078633998) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1297089473536073758) (lf 1080959577409585198) (lf 990906279848017980) (lf 1297089473536073758)) (node (lf 8523358271) (lf 1116987276863143976) (lf 8523358271) (lf 8523358271)) (node (lf 15906676901) (lf 1112518862949941308) (lf 15906676901) (lf 15906676901)) (node (lf 141303419248833) (lf 999880487445282836) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 188423) (lf 3408183) (lf 990906277566316570) (lf 188423)) (node (lf 10994736881380318601226) (lf 1008898685172187176) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 14966989007) (lf 9298239993616737894484) (lf 14966989007) (lf 14966989007)) (node (lf 9372026984762366017710) (lf 8117288045344570212364) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 10182981059645284720644) (lf 3391859) (lf 8781713116566119088160) (lf 10182981059645284720644)) (node (lf 8855301943827497320616) (lf 810733705034629144) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 6241869907) (lf 135805658841102) (lf 6241869907) (lf 6241869907)) (node (lf 16443547829) (lf 846758097832804366) (lf 16443547829) (lf 16443547829))) (node (node (lf 103914654638229) (lf 1143997877564981272) (lf 140750776959018) (lf 103914654638229)) (node (lf 1531963) (lf 756691609286148126) (lf 1531963) (lf 1531963)) (node (lf 8657838175) (lf 1153019921904435236) (lf 8657838175) (lf 8657838175)) (node (lf 141304358887615) (lf 13960265742) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 123705863938193) (lf 1117009265149542484) (lf 129756332343404) (lf 123705863938193)) (node (lf 17114325151) (lf 9297996775047603634216) (lf 17114325151) (lf 17114325151)) (node (lf 15504023721) (lf 140750777376896) (lf 15504023721) (lf 15504023721)) (node (lf 3211529) (lf 9445579723841686962196) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1269899) (lf 3408193) (lf 6936714450018637217824) (lf 1269899)) (node (lf 1062952877965025420) (lf 1008901983707070510) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 14295916691) (lf 806229005090111500) (lf 14295916691) (lf 14295916691)) (node (lf 16175194321) (lf 846753699786473484) (lf 16175194321) (lf 16175194321))) (node (node (lf 10268893331) (lf 3383707) (lf 8707655926492527198244) (lf 10268893331)) (node (lf 93091568025198314593337364) (lf 8264852997332330070040) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 68725987057749) (lf 1071938082557026324) (lf 68725987057749) (lf 68725987057749)) (node (lf 8389615675) (lf 1062934181702746126) (lf 8389615675) (lf 8389615675))) (node (node (lf 52229017165851) (lf 136349911965816) (lf 891816092124020784) (lf 52229017165851)) (node (lf 68723570860085) (lf 1116985077034582056) (lf 68723570860085) (lf 68723570860085)) (node (lf 141302345375905) (lf 140746078707754) (lf 141302345375905) (lf 141302345375905)) (node (lf 70927023808577) (lf 1071978764487606286) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 2886000675) (lf 1144052853146370172) (lf 1153042464845594716) (lf 2886000675)) (node (lf 106115691421857) (lf 9298275998224501112872) (lf 106115691421857) (lf 106115691421857)) (node (lf 8255283307) (lf 1071977664975962163) (lf 8255283307) (lf 8255283307)) (node (lf 3490067) (lf 8707863083279293595668) (lf 3490067) (lf 3490067))))) (node (node (node (node (lf 548899) (lf 3326241) (lf 792718200034115610) (lf 548899)) (node (lf 8412526040113757855876) (lf 11544002704) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 15302557828) (lf 1135030262943416416) (lf 15302557828) (lf 15302557828)) (node (lf 139104127639781) (lf 108861046505484) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 81605370723245044522893318) (lf 3211615) (lf 8117360113933724549152) (lf 81605370723245044522893318)) (node (lf 131404458762415) (lf 1008911879311720512) (lf 131404458762415) (lf 131404458762415)) (node (lf 6376054807) (lf 81371846574094) (lf 6376054807) (lf 6376054807)) (node (lf 2007267) (lf 8781496932788888633356) (lf 2007267) (lf 2007267))) (node (node (lf 828750302635278484) (lf 102264246198330) (lf 8781641061171104284708) (lf 828750302635278484)) (node (lf 1466519) (lf 1135001674298916888) (lf 1466519) (lf 1466519)) (node (lf 53332690001951) (lf 114359947124768) (lf 53332690001951) (lf 53332690001951)) (node (lf 114852675792889672658419772) (lf 999889283538255886) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 855771900802187414) (lf 954855485616971816) (lf 9445723854422925869104) (lf 855771900802187414)) (node (lf 139101174472861) (lf 1135030261869674592) (lf 139101174472861) (lf 139101174472861)) (node (lf 1603345246266892324) (lf 108864269082684) (lf 1603345246266892324) (lf 1603345246266892324)) (node (lf 141304358969537) (lf 738671705568083988) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 303109) (lf 3522863) (lf 936852086921330714) (lf 303109)) (node (lf 3825541157) (lf 837756401773658142) (lf 3825541157) (lf 3825541157)) (node (lf 1925327) (lf 8265006138411358617658) (lf 1925327) (lf 1925327)) (node (lf 110621361578709332567834702) (lf 6051225687487578062860) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 82814444134824463330082835) (lf 3342701) (lf 1071965573703647264) (lf 82814444134824463330082835)) (node (lf 97318524526761) (lf 1135033559599251558) (lf 97318524526761) (lf 97318524526761)) (node (lf 8120885273) (lf 13959618574) (lf 8120885273) (lf 8120885273)) (node (lf 8389566549) (lf 9445723834631716569100) (lf 8389566549) (lf 8389566549))) (node (node (lf 8043618172539877081226) (lf 85772108062744) (lf 108864268107818) (lf 8043618172539877081226)) (node (lf 3825541145) (lf 9371900836136794882072) (lf 3825541145) (lf 3825541145)) (node (lf 140202699612375) (lf 114361223118884) (lf 140202699612375) (lf 140202699612375)) (node (lf 9445872513899808129212) (lf 990888681219162126) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 88521357631633) (lf 1008908580441292858) (lf 1153035866433650748) (lf 88521357631633)) (node (lf 4228243487) (lf 8264925063722461151272) (lf 4228243487) (lf 4228243487)) (node (lf 13208400242012121219110) (lf 1153024867290767420) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 9482770506746634698944) (lf 891809493175107604) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 13355901063) (lf 3522871) (lf 1153035864151949338) (lf 13355901063)) (node (lf 97318390243469) (lf 95669055520814) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040845519) (lf 9371954913417183887446) (lf 16040845519) (lf 16040845519)) (node (lf 9372022478413690945710) (lf 9445453618654073847820) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 117110136316053) (lf 3375481) (lf 108862657347620) (lf 117110136316053)) (node (lf 483379) (lf 963856092365504536) (lf 483379) (lf 483379)) (node (lf 14967087323) (lf 806232304161914900) (lf 14967087323) (lf 14967087323)) (node (lf 974951) (lf 999880487445102606) (lf 974951) (lf 974951))) (node (node (lf 121508719763613) (lf 11544002699) (lf 130855843250218) (lf 121508719763613)) (node (lf 94905178124558541550665770) (lf 963857192145567774) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6510321697) (lf 13959061546) (lf 6510321697) (lf 6510321697)) (node (lf 9445881521099734106334) (lf 130855172161550) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 123708011454617) (lf 1117010364661170262) (lf 1062970471626932316) (lf 123708011454617)) (node (lf 35738222010401) (lf 9150449844055423057960) (lf 35738222010401) (lf 35738222010401)) (node (lf 16712081637) (lf 135804451684444) (lf 16712081637) (lf 16712081637)) (node (lf 3178765) (lf 1062958373643583508) (lf 3178765) (lf 3178765)))) (node (node (node (lf 17985282058) (lf 3547567) (lf 8191093047033168429088) (lf 17985282058)) (node (lf 26941189349391) (lf 1144009972528431150) (lf 26941189349391) (lf 26941189349391)) (node (lf 1744981) (lf 1112479277309526028) (lf 1744981) (lf 1744981)) (node (lf 132507191877809) (lf 999876089398771724) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14429642899) (lf 3539327) (lf 8117414159328276348964) (lf 14429642899)) (node (lf 103915996881045) (lf 774711505085333528) (lf 103915996881045) (lf 103915996881045)) (node (lf 1567320846287716436) (lf 806232304564568090) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 16980599003) (lf 87963749056526) (lf 16980599003) (lf 16980599003))) (node (node (lf 52229017165839) (lf 783713205909569566) (lf 8707709976285125509168) (lf 52229017165839)) (node (lf 1423205656064114740) (lf 131952939335792) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 9445746397716005126304) (lf 108863665078320) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 70926889590897) (lf 1153052355081388046) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 1351717) (lf 94568201715736) (lf 1071986467645800556) (lf 1351717)) (node (lf 141300197695665) (lf 1008901985586118702) (lf 141300197695665) (lf 141300197695665)) (node (lf 8255266859) (lf 1153057309057876060) (lf 8255266859) (lf 8255266859)) (node (lf 3277077) (lf 6051252716781923729434) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1204357) (lf 3260709) (lf 990876586591207450) (lf 1204357)) (node (lf 6912548903) (lf 105563586428992) (lf 6912548903) (lf 6912548903)) (node (lf 126457663250566) (lf 1144046258291196016) (lf 126457663250566) (lf 126457663250566)) (node (lf 139104396091565) (lf 1062926485121253388) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 114910844690577) (lf 3514795) (lf 9445525687243228184608) (lf 114910844690577)) (node (lf 130854635831471) (lf 1135012668878323776) (lf 130854635831471) (lf 130854635831471)) (node (lf 1108007568553951382) (lf 98417296834574) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2056419) (lf 999907978323410956) (lf 2056419) (lf 2056419))) (node (node (lf 1269787) (lf 116557897359444) (lf 9445732855025110859812) (lf 1269787)) (node (lf 1368215) (lf 8855220865286147522584) (lf 1368215) (lf 1368215)) (node (lf 69825364451359) (lf 990890335050367008) (lf 69825364451359) (lf 69825364451359)) (node (lf 139105067180253) (lf 96760244813838) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 999903581552459926) (lf 102266125246522) (lf 9445795912016963928112) (lf 999903581552459926)) (node (lf 7084401006900703232156) (lf 783720903766032414) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 15906676963) (lf 114361827221564) (lf 15906676963) (lf 15906676963)) (node (lf 141304224751841) (lf 936838892378947604) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 10000375941) (lf 3309873) (lf 8781496940485470027802) (lf 10000375941)) (node (lf 11879653543) (lf 1080950781652107294) (lf 11879653543) (lf 11879653543)) (node (lf 1925259) (lf 9371909865326282195008) (lf 1925259) (lf 1925259)) (node (lf 132507192090799) (lf 8191048000041778364428) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 14161240211) (lf 3285391) (lf 1071971071261786144) (lf 14161240211)) (node (lf 97318524493969) (lf 1144046256412147824) (lf 97318524493969) (lf 97318524493969)) (node (lf 696345) (lf 120954265763854) (lf 696345) (lf 696345)) (node (lf 16980582645) (lf 8781713105571002810380) (lf 16980582645) (lf 16980582645))) (node (node (lf 121506840682651) (lf 783709902542848024) (lf 1062952873400696874) (lf 121506840682651)) (node (lf 12416622761) (lf 9298122867041077215256) (lf 12416622761) (lf 12416622761)) (node (lf 9371954918371161194654) (lf 990890335318802468) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 70927023726687) (lf 1153018270220419086) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 106113677910169) (lf 963875882702389312) (lf 8707863105269526151228) (lf 106113677910169)) (node (lf 12953575599) (lf 7084360464600666636328) (lf 12953575599) (lf 12953575599)) (node (lf 15504007367) (lf 120959568076892) (lf 15504007367) (lf 15504007367)) (node (lf 3227907) (lf 8707655917696434176020) (lf 3227907) (lf 3227907)))) (node (node (node (lf 335897) (lf 3522875) (lf 8707863086577828479002) (lf 335897)) (node (lf 130304007577741) (lf 117659288076374) (lf 130304007577741) (lf 130304007577741)) (node (lf 132506252353681) (lf 9298276037806919712880) (lf 132506252353681) (lf 132506252353681)) (node (lf 70926084202545) (lf 891802895568371724) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 7822230220957885309074) (lf 3473785) (lf 1062939679261016100) (lf 7822230220957885309074)) (node (lf 1532083) (lf 1116978479696379928) (lf 1532083) (lf 1532083)) (node (lf 14967070931) (lf 108861583679508) (lf 14967070931) (lf 14967070931)) (node (lf 2023655) (lf 720660604922314766) (lf 2023655) (lf 2023655))) (node (node (lf 121508719730829) (lf 102265051504698) (lf 1071977664975962154) (lf 121508719730829)) (node (lf 855787295844221082) (lf 1144001177240715294) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 141302345490653) (lf 122052099334186) (lf 141302345490653) (lf 141302345490653)) (node (lf 9408965512754617893054) (lf 129756331606030) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 8265006124671624773784) (lf 1144037459983581280) (lf 1071978770393317470) (lf 8265006124671624773784)) (node (lf 35737953509409) (lf 8265096200508301541416) (lf 35737953509409) (lf 35737953509409)) (node (lf 136355549855972) (lf 135805525426284) (lf 136355549855972) (lf 136355549855972)) (node (lf 3293453) (lf 999913476418420756) (lf 3293453) (lf 3293453)))) (node (node (node (lf 95118293082253) (lf 3293515) (lf 792721498568998944) (lf 95118293082253)) (node (lf 61027123601455) (lf 1080962876280012852) (lf 61027123601455) (lf 61027123601455)) (node (lf 7852499029) (lf 114361222922252) (lf 7852499029) (lf 7852499029)) (node (lf 141303419347153) (lf 6936768482219049484300) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1253401) (lf 10470121539) (lf 114362498187300) (lf 1253401)) (node (lf 9002839869819446395028) (lf 7084306412609045069848) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123709890928797) (lf 114361223036954) (lf 123709890928797) (lf 123709890928797)) (node (lf 17114816699) (lf 114359946969102) (lf 17114816699) (lf 17114816699))) (node (node (lf 52228882915343) (lf 954849991749959710) (lf 990900781484572720) (lf 52228882915343)) (node (lf 106115557187741) (lf 1008901984512376878) (lf 106115557187741) (lf 106115557187741)) (node (lf 6778806307) (lf 135803646115888) (lf 6778806307) (lf 6778806307)) (node (lf 70926889394241) (lf 8707556838504631844884) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 10773132748219717271556) (lf 864774701003046936) (lf 8781650099156684619868) (lf 10773132748219717271556)) (node (lf 9445602264933595545776) (lf 864790096044884020) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 16040943843) (lf 1112519964743286878) (lf 16040943843) (lf 16040943843)) (node (lf 3195163) (lf 936836693758312474) (lf 3195163) (lf 3195163)))))))
set_option maxRecDepth 524288 in
private def p38244 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x44d40368e8d087a018c21c89070a820d9c48b835122f6053c7e1803900e61f8443588810c82244c32384672321190604688fe849310e41248463232109260da8f3f00de40cc21e806d08724b6c32081b51e7e44d4037903300da3a3421e84390c8605fc8cd854106ce23f40e3824891fb06d421c843d00de40cc79f864302fe466c2a0836702f619046c8913500da3a346c689ad0492073447e84c3127923f679f806f206605ec0d08d91226a01b47468d8d00c60a0c046894106a245ec0a78fc3007223f40398c5f11fd23f6480897511f925064a08975136923fe09092de8493018c47f895b12be023412481210866317c03b52db8c8605fc8cd85410c8e118405249ad834225a44a389ad039a0a0c4e0897586664a1a321c1b51306007420884130d9a364c26084c3131624e41a686e88c8306d479f913500de40cc0368439213e05b448580a708c2190c320897705164682321c29d0c864b6a3a0c39312e906d603792dd036a1d0448d92fb8782101418781968e834b7479f81b5213e241c03781990a1e364489a9033087a10e496c89330a760ebc07d8197078e0f2c48b891306aa0d44145874122f6243c476839911de2454979c86d241d06d696e8907036a4bca97cc07325ef049497ad2290fad4bce96e89230986240a978c4c512054bbe07d92e588d6128296ec16b1e7e364489a8d8d00c64b740d081c3036e06f449a896106664bbc47187e525e611248d0919125e24b944ad819f0506259c0759286a5e7024404a805500a64a1a977c06f206601b4746843d00c61f643ff8073000600e40928fc309a64bba978c16b04ea3cfc0368e8d00c600cc026808f0fca238c3ec8072a5df4a148cb52dd82d601bc03680a725ba468432092ed87960a64975c31f032d190697292e90c824b6a974c43908c14b7679f913500c6112414592dca5cb44d40368e8d087e018c00e84390ca61964334919f0be24b92973cf3f00da3a3421f8063003a10e421484492342194c32c8669233e4b9603b87df113622d4971c60b25c3163420952dda5ba48b404a52df849210ca96ec06d1d1a018c03b52db804610e420f918690eb21d443b88eaa5b30684037802b003a008c21c92d7033214e41e7819717ce248c0d48902a5af242c0d38922a5ab242c0d18902908f2374423485991de2162969c1a712714b460d181a9130525364ee81a912994b3e1e58298a59b140448352cb923624b43b78932a5930c6c08945998b321aaa954d2a905dd4b1e330865f23ed4ae61e08404a5630f3432852ab80da4aaa938d2b124e148f62d28412904f08ec183923d104d4ac695892b8909725a43bc897086cf0f241b347c98f92212a177c2d505dd4b1636e86f30ead4b0e22f80a6a53714040e8806f00da4a6a960c97d0f06261a95fc8ef11ad4af695e877b0eee270a95ec9e30f062722414c8cb105114d6037853503310d9e03782df0dfe0d9a95dc06d058e09bc036802b003a0b1c30e821304d14ae64e5878513bd4ade43892b591ba236a959c1a512f90c0616e8300a5631db43b789c08c8f191c14e48cd80de0b7c46652af8de61cca956c2dd067a0bf2955c61f04dd4aa642288d8a54f03c41e78196833703c41e081968333066418d819aa54b1f64951c8e31021067e1e7819ea5431f2443a48cd877a0d7a0cfc06f01f6067a454c8cb11511f2e3e588cd0d21101e39981570a0d0f96183840707c94a7e437884591d2211294ec6ff0eb521363e5884d060d232646588c8a5370e5c0b35299a5321df43b289caa53327243b989ee833f14e40cf529785ba0bea17fc2dd05fd4a5617b8212a5271bbc1abc2d706ad4a462f8860c853f1bcc3ac429d853a0c6414f40ef81de04623fbc8bf0fed1cee26e813085f30b7417c47378e761a5439b528f85be1be41b2528d8dc203cc235849ea5170b7c1af52898d921ce2943c3ab07da31861838407a47a21b208ec6950d42124208ac11d061e0452201c4070616100a62fd23310f1310e6218c5f0ed23182942c1510916141a941c1550086020a940c14d24f949fe06a927d80da00fc041527b823606441925279868e06fc08d408580da09940208084a4ef00fc0ad8082a4eb010c209527380da010c042527193da276c3ba89c697d32fa418d875ca4df095c0424be98dba127c350875697cf03c4077853d087a00ba5eecbdd17d22fac2528be297bb2f745f384a917bd2f7625784bb17b949b601d807524d70ac4934c7d911c620ea933c06d01094996035824ca4c7238441552618fba497e45f888e90671b1c35547c58f8a20ca92ec68108cd208644d8820a4b7137c355525988a20a8a92bc8e3105949561408092a4a7024c912d225105949462718440a44300ec9108074a49f11443378464a49b1c54307407580ca01d2925c5f304f20932924c6bf0dd1024e0338092a48f23a446752458cba182a921c5f10c154906176923f860e210c91ec8ef109948ee01392398b82107a91bc107035948d6415923391c21f5a918c45108c948be035809308520932916c7d7245723843f1522991c21ff2913c7ff244b238c3f25223916a226c3ef52218406487e3ed881d91aa207290ec43708c51ade27786b70e31486e22b8654a4330f2437f8362a42f0d1c0e9811aa42b08ac2e4521381e6127a908c245047e0c92907c32906d60f9a2dbc57d0b6d) (ReplayFast.packedGroup 6 0x1774141819b1382067c258c0a125b1067e14185dd033627043a092e913be1da43418062833706842ee8741033e4ba403784b10f36066c14185dd087a10e44c1854111fd12c60cf8347034210141e1890c85074b4c0cf87410bba1c140d0806f0506066407881970ea20f04959428385061d042ee843d087212c42a084610ce60a744bb8551233244bc1458f3889630a0c3a085dd087211843c984c113150a0e3a085dd087a10e40d388ff0a82260426089c70f2611820cfc7410bba10e414184b1033e250c4a289d325a7156c03149d385061774258819f12861d040d089691302100c1c989a2930310e44a2c79b08c112c62ee84b113a612d44a344b1896212b44a244b1850606a42ad84c50962018c4eb8797137d0a0e2ee81a1087a01bc21c82830a76066447f8981130612c449c4283850624343a085dd034210f421c92d10a8223fc4c1893908c21eac262898aa5a301bc1e080fb032d0a0e3a085dd0e0a068421e806f0872250c0cc89250a7603ec14192b38d061eda141c6e1004610e4031927105061a64250841f0ba21182909c9690ece25ca4a1c94313824b444a34943a4264b4c4a1521383524aca4d6d2d9123524362ee81a1087a10e403186410a8223fc4c18767131d1d062ee81a100da029c4918741121a4b5c481490da5b626b43a085dd0342484c48652db834201bc0cc88ff0c8d4b5e03681a1014e01bc0d286470782065c07d84b11241484e1a3894117cf035408b49ad80da068496d494180560074011843901e62f9a486c5dd00da068405389230e0a10f4282891f09de46223a0c5dd00da0684053892312361dfc96c92d703522494481890701e2243408b45dd834201b42ee9213135a484c4a088ff0e82018c2ee8705034201bc036855d12c2058c48d845f13864a6429789bf096a129c4a180d513794b6e0538906a467035420852138e8206849098402896f12dc49052138342272c6c8c06d014125063a08063128217740d0897d0c8e242c22f89870eca1ddc4c7898b07860d242024741928217740d0806d0e82363648d897d18bf029c2b188fe8e8325040d0806f00da317c2b1856911fe25443a0816698bf25040d0806f00da029c32388ff0abe272c0b389069397243c1c9890686b30b5c1ac49418bba0684037806d033214c44a08563014e248448d83c10f5a065c49680f1096e240a4a0c1a10a6a177438280630c82272c94c8763138625044e349ad814e246a4a0c01d0bae104a492c06f11b70c3c18581968c8301bc97d45dd834201b42ee80630efa1da4320853513ce236c053893291b7068429a845f126519062ee80630efa1904323898708be242a2eec6410bba0684037806d0ec224942b18199127a236c4c7894112f60f9c1b4816712a125ee0378563033201b421c833513161ea44bac0a108c9250637686d500de06842b18199127a1d84036886d11de23b43a1862b053a25dc31889870f52117c4c592d5120e058c25e80d512fd236e49e876106ce1e544bd898b06da1b4c19a86af07ce21c446e88db0dc924f61d483af12f60d9c4c749258ec219042ee81a100de01b405386470a6a066428789330daa1bb449283af0e8a240c476833311de241c436816706d20f9a492c06f034203c40cb830b022e241c486c06f01e2065c1d381990a1e24cc47d86d50dda1d14480c86d11fb23bc47646418bba0684037806d02d60eb447f86410ec2158c05392d5120e059c0b183690182034c06a8915123e0ca435e82ef0c874a7c1f346418bba068403680630ed2028447f816b034201bc03692d5120e24cc0b1852f01aa190c49045dd834201b4015801d004610e432088fd0aba157c053806325aa1df43b4877b125224cc49686dd069a1ba42ee85d70ba21b144868213124a107c48a81fd21cd23f632088ff0c8e15a447e4647834201b432348ff80de23fc817816d1e7123fe037816f02ee3b9247ec1a100c61df43b4877b130e263c4c586dd0af2117c96a834d0dd219bc34a87568c8f029c4854641834201bc0368535033215742af80a700c61da449943ed89aa05fc092433786361012141c6e924e109260e6840280c7018c12440eb81620492031c06f20663cfc0319197050603ac6c9806d066e029c2ae819912a213fc4bf84bf094e12f449c89811316484c1a686990dd10cde0e281cf12a10a0e0b6817f213e15848cd406381d63cfc037903300da018c0e281cf12a205fc8cd8565014906d600c807324661ef2031c06f2066134c0368e8d01d63cfc031909f014e05b40da88e30fca0a0c000800925f10a0e79f8063004610e4048808f088e09d48c3919b25ce14bc20e41b589a61f643ff807300060492075cf3f1b2244d46c6843f00de01b421c83ed121606d43208913050e0a0c14591a1120e06ec29a81991266194c28785310e8e248447688f311de237443688510c8e058c47d890301d60c1c19d8337125a177448648fb80de03c40698197122a0f1c1e08917241e246a323c3ed121606d4037890703760664298892109fe190e253891e8c830fb448581b500de0f2c14c831f032e06ec48343ed80de40cc79f817f02da427c0bd817d1b2244d46c68641120e072c0e8890312360ccc1f6887110da2374477885111da0c1c10c828312260a7414c862b079a1d1c499464191f601bc8198f3f02fe466c0b6909f02d6)) (q (ReplayFast.packedGroup 6 0x262e36385e0930f16ac209498380de02e439d4981806625ca4bfcc0f00fe2a7a4bec4290c1a47724bdc4290c1a42d24bcc7d9115e10a43068ea112ef00cc03a4973885224ca4b8c6e10dba15124b4c6e10dba14ea4b2c15703c925863b380b125ed200e45f880292bf19d4329495d8e9a1502391c71d0e461aaa499c93300e9254627b894f8b1a253623b841492971c544a3c60d128b488c03b493d923e224249cc2e305c200ba499d2230c1924b611a81fe9253226c41f4925884e13ca491c92323de15248fa49238a9e15548f44921808e122c2084079807201e4911860a923f226c45a491b809210522a1c34b023514fe2a184350a7d245e21b843b0a791916322863d08811d6e07b849e86bf1b741e4929c85f71b743ad420985be0e0c17e82fb06be01141048915817200ba141c06f05be0a0a489c67308cd242e0ab814f092123fe24386aa91f7169431148ef83d64882476c68308c122063f188e10f99212e2b08508896f22042194397803a48f2141c3c706bd00a601488cd05060e5c0e181d3039a07644b4893512be12dc031884b0f2e13144b7484b92a225a421e806f087215044b9851922ea40bc1a8912e896f25c43b084b724260d24062c3c307fd00a6141839703b210f40e6850903a6007401483f507e2018c4b48971109624d44b783a70d861b1406e896512ba13bc0628fba874f1b6c374439785060e5c1d34767807201d21d3c92f074e018c49186410ece0d2449983c313960ffa3bcc35112bd1d0646a87d08c8324b43bc8922896f212c4b743a785060fd4466843f00da24bc48b8907037212dc1b78915121e09a4137820b0c461eac1d3892c896f242c1fa8397087a01bc21c90291e620e9c0bf892d22ea1e5c2a043a7872e248c48381c925e10e5e0e88906850710fc21c83971b2212dc1d387af05060a741df85dd853208ac326428383363be483f843f0872194c14143a79b22272c20143979b22066c77c806f1ff60e5c0bf9099074e12de1b3819b20fe01bc7fd891706a2272c848439783363be483f806f1216066432085dd074e1d34141c913051642720cdc19b124224bc25b828303420e5c201874112420a0c0d084390f221e941d3846725b51d06490819b125e1d04490828303421e9c320890a8e8312dc47f89210506066c3a081a1074e24bc1cb879108051d06490828303364a6c49744b79242241a1d3c43d08721504968853a8507066c0d0806d050612dc1d389c913ba27bc3ba892f00c64acc0534647a57e23b2258c8e3115d0e9e14181a10962249425b864700de10f40cc84390a7603ec0cb83c7074e143c3a088ef11f613044e348fb896210f403781a103320a0c21c84b70a7603ec49281a911f613044a548fb822e13044b780d50972273a477c9c1136e276c4ef86f10da6131c25e8745128e2734476811701ae23bc97989b28e830a0c0d084b1124a12dc32380630872177421f879d0ca623ec3a084671266244c318918e8e8301b43a048fb834201b44948741a5d2029a323c761121a49c225bc1a10962249403781990506066c0368647096e029c3a0856300c623ec486891b13ce1dbc4f0491b8ee6247a47dd29913c512de0cd892f11f612c403781a1033214c449282831236018c3cf892d096e240a48dc7612596243636d924891f70a0c49984b1034201bc0788197078e245c37886d5033624bc1d3831d0332143c4928117121a1d1447688ef120e21b447d490d8ec2067c9654647834224322eec06f25d912c614181a109621774323890d9b22246a323c0630336068421e84390c8e068c47f85450dc224344f7894f12661d040cf89e7123f1e0c4f6490d8dc206843b78773121a1d044a489e3033e2782486c6e125aa24b40cf892e8c8f06844c7898d0ede1dcc4c589870db6067c3a092d48bbb12c40318283087a10e42a088ff130625f43ba898e89630a0c21e84390962150496d868325d112c60d0806d1b1a066c2ee84b1034626343cf84c7131517763b0819b034201bc03685dd014e4b6c3238907125e157c1d6816302ce0e2c3cf80c101aa034c1b48917125a247c48a83350d6214d490745dd8ec2066c0d0806f00da158c2b488ff12f6263449e89510f3e058c0b3898b01820354069836912fe25e41f386b10a6b4a7c17744b1834201b496a8c5f12710a0e4868283034210e4258853508c112c62ee84b1124306846c8490d8bba068403680a7135a246c29a92d48bbb066c0d0806d121a2484053892f0f1e1772490c1a1121a14d40cd89210f1e158c47f898c92430684486853505061b740cd80631242263495e88ff13d614bc1a686e913b21b0c25389d09243018c0d0890d0a6a0a0c36e819f12424b044c549219242243414188ff0a5e15744a289d70f0627524a2c1a100de01b4259896f02c6035425389ce9243068448685350dba066c037806d139225f43c788ff0a5e17740cf89bf0aba271c25489bd12c203540b1490d8506068403692e9014e26b2141c19b034201bc141878d0f3227244ee81a7129a4a9c4c64283834201b4141890d014226b2486c1a10a6a1d04258d2d512350a0e0d082830e8214d436e819b121624bc47f852f09611d0603692c28963067c2ee845f096224b22eec1a100da029c966857a8963117c25989208507018c2ad81a100da12c44e0419f869a49220cdc1a100da) (q (ReplayFast.packedGroup 6 0x162401746e98e0a157426b85050a12110c24592130912120c959855d0e0a135c284813f0e1a0a9422189710a7a1504250830f062e0c6c07982fd24322cac7ed86e907fe2c8c5924b2b8886157426b854116560db41b88b230f2630c2959c1b712f130ce1b6837118660334957c8d50fe94a6e7748449209530ce21584270fb6200403b8e3b016204a2595c4430aba135c29e89710e0a141423584a101e6150428488b51866073494c8b2582162c941b78b2aa5333b442248fd89867119c3cd81e296470db41b88c2f1646131461952138916110c77e8d131a2a05842248489090601bc5bb90b6983b0b7c1b049d7849a1c148e789d70e1a3074447514f820e3eee0758d91835632be3fe88e1101d30768e984d70abe14142af84d71b7a110c7a7844923a221864de874d10c1212e8ea871523b9205e26b884a891b21ac40b4485891a12145bbc9e7088127b637092e493cf18042ff86aa93c71c3438791d693af473c38a91ca93973d5438a8f5093033a8438a8e9c915f0f640d7488fa39a111c7a74861a5de14ea416c26f14b909361528429084e09348d491a313023a3c41690a101364a047e2886113ae4692416c24d235222bc8d28429084e183445988bf111e20b2457c24d23463d048d489811d1e10a445788e1115a18324e4c0b1018d22be22391a709ae157422491ab088610ac3f187fd115e142428386c912ba05ac4be804d011d25f613b913692bb135c4de92af0a8122be0ad81491f8a40d40b680ea90cb01bc220486180da2722415c55509e10936126842710ca20ac04d928112ba111c4e5886112fa47547dd8fd490c3093441588650136110c2b28467049a2194415809b12ba272c940844913ce19cc39b8a6500da0a94214826b0082020c09d88af0c1a452c82491e5254e0f6c43048af889222b445788e111c61ff441d89e3011a09dc7d480eb2035278e15983db2426278a4f3c429084e478c8ec8fd913af3eec30649cb813601b415289c982aa279a4aec09b250210a42138f551da2183445988bf111e25746c88f5092bb026c2218978928f01b4941482b8852473c30688ad11c220ac3f18f4f10ca09340268f4f088e4734036842b0852451495e89c7049e023c821834f02d604ec2718132921f023415948b58ace2572432c24d0886251c43288b50892111c48749b38eaa1502487c2a504de243c532876112f21cda4bdc42b08523a948f2894b23b525e62b58462921f0a94137890f14c629944bc8673229e478439b827709ae4a6c52b4979854a0a748a6894584ee295a45ac42b08523d5470b8973129600e44d98f5090cb25e4471883b116a219495949138ce61d343294865928e219422489c9054a0f6c4e5867304de2dda45ac24d039a06dc126894710ca111c4f68565089227244bc88e310760a94221826f116a0acc1ed89cb0ce61d344de8c1d0a821ee437b88838d7e1ce2432cf551302385a3e8c6f906c109364a287d1049a25ea431c235220d09361ec84430852093495392bd0c1a22bc45988e3117e204441d8865056a0dd41bc832b10c6112413b808d229a06bc2a384670ce6156c8a7486387b2220a416c55709e909361ec806d088610ac214842705664a6441d883911c62384457882d10c6222c3f1860d06ea3d548e7914b20920d3c2248447049a478c4be800b09c6023c0b581330292475c27a85590a8e244a3e8c94512f60f6421489d70fa24a9c30688af1166238c45f88111076219415a837506f20cac172888304ee023480d81ab046a03fc08390d71f5201040a080b901b5220e95e83b105ae08746578f2304f23d5c33788831ea64b0e2a892c1821a06ca441c4430a1e112c44188dd10a20c1c08181b3257f151c23052bd9e9e09dc8a247d193ae0f64036842b08520acc41d8839107a238c47088d5115e20b443187e30fa218341ba83791eaa41248a5834f05ca111c12691dd000a002c0f381eb09c6023c882816b008204cc03f8141041a3f5c116810700c1275e1ec842925324a9c30688af1166238c45f881110ca0dd41a88f2302da275a94cc4290566218494c883a92f742bc77e897b115a22bc47088e30fc620ac41d92bd056609dc84152bd809a111c8598449216e0f6c85c874d0ac6420c22390b3088610ac13b89c7011e3ff40b584e30a8125164a283d912f2238c41d92b3856622d62158429254e183445a889b0fbe01dc70b82771ce14a9e7aa82772295484e214914f23ca271c909860ca53b2f3c1b58bc4a53718fc220529991c6452c457860ca4e30d1c1fe486186a2271c1ba882b11c22182924c54b09e9271e2158429138d484e93188ac9f7722cc45f888f1b2103ae215842701d5364624084f69b1b15ac337846698bf09d41e882b293df10ac21491e31d46252c8ec49eda3ba260474f49eb8aca118a4f3c083010e010413549e3a09619cc8264913922647924a3c42b0852473c4a38e9a93c311dc27b49df917e21924a2c42b12f6251472547e190d61f824eec56109ae4a124edc42b00ed2766380844093af04340d549d5917e20524e9c82b11c220e24e8c8e31115273e37084a0939b1a6c39c49cba3ca260475249c9a3c6260475149c786a2093a4e0c4d70a8126f626b874d137926fe26b89bd8abe15024d6c561135926ce4908ed0935b055426b85410a0e14243a9898f8d921cca4c6c043130d) (ReplayFast.packedGroup 6 0x1f1e3e380188f871f0c00c47bf8f7e00623dec7bd0031067e36d819e8eb711cc3ad429f8dba0a7a39dc06f0e7504ce0378132825f01bc097413580de04d209bc06f026d1d5e36e875686cb0b7c1b2475f8dba1d7a3acc6dd0eb104c60378130810f01b4043408980da0222040c06d01011d7636e875c85fb0b7417e52158dbe48522e4c6df0b9107d617081f4a477115491d408380da020a24ec6e10939127e370849e89471b84251527780da49da039d17100e64a0c7484899917e226297cc06525f12586032815112c23f1a97cc0b125f101ce8d180731e850bd6192811105ea036a97fc5bf0d554bf60248986a5e7012424492d18b62105a3fac4db25a11f8e3ec87e480e71ff4032804d006601cc3eb87db11c223543f187f5012205ac979903700de1cec00f80ad01723f1c08592fb81924bde23b8410a5e70194026803300e61f5c47087e301221f6c46a87f502fe46c426b856125e624847e352f38162042c06484770a0d1ff60a88fc7007204fc81b80b100ca368c6cf8073009a1f5c3ed88e111aa1f8c3fe87f501220fb40b591b109ae1584229853d0a82126408580c908ee141420786f30d8e4bc62cd86aaa5df23543fa80c89183226c46052ed8b3616a435552e980ca17c403c52e78e7e18ea972c1f9018d4b7e2f891388fb3238c3ec8074a50701b404c9282a5bb1b1c39952db8ad2119a96cc71509e94b5e08685570365491e1838691248e213a10bc5ab0421083e10b8021041d4b561fe833d068e036a969c10715cd4b4626c86aaa59b138440a52cb927a183a441c7c51009215e183887710ad20563db88830f711ffe47187fe8e131c2440a52bd868a0ff2959c4f5254706cc445d2a3111525464a8860ea54f006c20b529b91c61f6294cc3e30e162a7a93cc55d08c549a62b188eca4330b7c90c524189ae141a864c6fd05f540d638a860c9f8b49a415a4e8f8aca11a26e7c3472172046a62fc3c118be06721b1c2df078e0d8a6cdcaa1152e1db454e4d998ab213d26cbc2df06c536561a8908a98bf0c3c1fe49ad8e1a1c54864497f93aa06aa4bec7fd019223843f8497b87b60dd2489c9bd1359229e46e88a6908321ac42048cf88d61aaa41fc10d00c1203646786908f6316ac109475192fe2e42126c03f028202e407141c3913e2032079c58d0c1501de221824d01e646a44bd87b100ee469438591ad0ade070c747809b08c51c2645f87d283871c2c8d6856f0e0a110c7a08449088e46ac8d386730e9a1edc23381c3116a00cc03a843b0fbe24a43a840778f6225ec07991a9049a1c1448991ad0e1201dc7478155102e469c2238f4080ef15ac6ca8d99085610a42128f41088e469c26b88170a0a054409f847700ee3f1481a87df0fae1f6c01c80790162226c47088d5107e1ef43fe87f501d60324066808d011605f40bd832d056200640fe821b2481244e2b584431e82112422391ab234e19cc3a689bd102e06e43db47b192f603cc8d4824d0e0a0a94221897d234a1c2c8d68f410892111c8d591a70ce61d342b187b70f620d2448949ef88ee155c279497d81e625ec6cb8d9b049a1c142218f410892111c8d591a70aba135c4be806d0dd125f67a090a108563a3c03b87df113620fc4f791ad07c625f415949ef9e82111c8d3855d0892373c8d549e382de275e2a889cb821a06b24c0c109006a03224bdc0f32345212e33687518f6e317c32940f3849a1c14152844313ae03cc4f189cb0892111c425875113021c548f2897b23c526068ed91d912f7158c3a686730f6e1ec423383490136244e1fe83c1077e150421d89128ea3272c223884b0892278c382842b130225ec4f785630e9a19cc3db83d124f21c5403b87df113620fc3a85279885649e4159883b11c61f6403b527984ee451a90bc7cf0fe7238c3f95213a42e0d1c85cc31b07f903ce07989d7049a484c38690b90ad23d6422391e0a4273d5422391dca1731c3485c9213088e11147ab52139ea611248ef50b9888642e422389431eb142e6221894323c11ba637485049f77122424189e69b9f110c4a14c3381e249e2618c48b121d2c8e024841293b71f744ea81b2928719cc230490f808e105a374c48906c3120c5bb40f393ae0934382855d09ae14241b0815502b605240798f55216a3f5c824816d07b2453a079c55d0e0a135c284814902b60554282870d0dd20f640798f591fb641340b6914e81e71c142ae84d70a0a110c07989bd0e9a14ec250c6e125dd03ce382855d09ae141428481550e1a1ba41ec814902b60a9422192992536010c2448483021203cc0b58fba81e725c429e84a101e603dc4a1486182120322374c4d70aba110c85c8efd1a2a112443090b686c3093438289d70aba135c28284770a1210ac1b08f551d4201dc3ef889b107e1ba485a83d90ea34a9c15946e99d4210ac03b87d711c21ff43ef889b107e054409f8fd7209200e405880eb1866243a1b0c7050aba135c28284770a12110c38686e90342122c0b0806f0912120c220846106c23d646e78dd30892279c8f343618ce601bc1ec844325322c8c4ed803902121f7c3ec87db1136238c46a883f10221fd415981ab019205ac04680ad0a8232b409b874b0ea20d82595c66f08c12c9629d86e101f61282591ce1708923a8a4a1c1a112e214f42a084a10e961d44187831701fa1aac1fe89430882)))) (q (q (ReplayFast.packedGroup 6 0x21c44358594830704848d791b30306109c2148449088e46d48d8930922e2212c0b5818d206e25dc3eb922b2452049400488d3011d212e4bb8429089246d422391b1261245c422187df123e24a430687050e1646dc2b388b50e9a10ec4255309a4de4c1e30688b70fc225da937c70b24f6159c8db4183a4de060a0f8c1f1005d4c1626981268307060c4bb48f790be23da4dec43109e9258609c89bc830746cc3ef891f03064b7c3064183a3664b7c0c145b18b4216c435548d589c622d20c1c121235e060c8d9870b236e254c4b091710fae48ac3f08065096e003446a4961830604848d791b300ca4b7c4b05303a5421a42980c013040549ee382870b236e0fec33a89c58e9a1eda4c4c547090213ca4b0c2a50fbe247c3f081a11b3a3684305860d0d6a1c2c38391b707f619d44a984b7081610244c489c50d220eb495083ea92a7132c26688b52361060e937818285eb011417a48f9a452134c93d8124830746cc8da8121235e36746d0818322e225dc14085ed0fbe1f5c47c891f12522304915860d05620acc23d8639012602543858707043e0eb4198874500a6086e3f788f2830746cc8da8121235e086c4b08977054a17b403281a11b3a36843ef87d7123e182c30686b50e161c1c8db83fb0ace46c4266884f0816102434892a112a6258c0c183eaa5f348a4269812924f70054427523f890213e24d9c4d3131702c4094496192ee151c8d991b50bda04848d780650fbe1f5c3ee891f2452497c306870b236e159c8d884cd109e13cc00a848107da3f1c09c9036843704848d791b3043625dc8da85ed0fbe1f6c48f88c10e82182c306858d0e0a1c2c8db83fb03be03fc019804d00c208b434285e30f6e16cc39e8636843725dc8da91b30bda04848d787df0fae1f6c48f8741255e182c30686b50e0e48ac8d780651b3a36849078033009a024c145828d051e258481b81390435258691484d3109e102c00a840902521a4442f8356843746bc6ce8da11f8e120408580cf00c203240fe832b05da03b491f41f9817204c2090cf4312c226cc09091b303f245c4330865d236e086c8da41f993661964090844303f2367c6d18f430892111c8da91a32362158426b88b90a7a126c90885c1102e234435f898a92c305ac0908427088e46c40c6856109ae40dc45f896093673d0c090842903f246cc22391b10ac2135c4d987df123e18343828816a4df05ac90787e524974a6c4bb524788aa48e62e08650a4333d0c3eb922b02d6483e0268090821f043c08883248b3b16742dec5bd0b1523863eb922b236a3d0c02688e101252fa60268092824304847a14b51826640da43ac8c112520acc158863b075e0cc43b486ed07d221d438c49bd817203724d9c075007225869428fc6824301cc4bb87d7245604840b588d30129048603991b312ee1f7c3e281f9024240dc26e8133069e44e44aec5f104ee093a47cc7d724561f7c46080650bda0a0423d8093012a147c006884e91d31bfc1e48c1c824325dc3eb9229245604848d888e782fe0fb43fec0090121048603981f90ac2135c08f89770fae0a948d184530a8248648d9807100ca44e413785f112b22dd45a88121109d11ee2f682810c7507e68d9813f206e11ec3fe842703f2198432e91b712c246d40b5821b90ee46c42238f4283f304fc81b81511f8e3d0c21280b1007201946ce8da1009a01d43eb87db24521ef43a092af01d605f40bd810b018e018419581f90436209a471c5b3083d1ff63fe8f4291c30a2c89c47fd8ffa468a2bfc04d0fae48ac049447ba36605447e3803900ea1f7c48f857f0852183403c86b50fae48a409f90370162109c09486ef08f515fe7a1857f22e246cc0a88fc7007201d43eb922b0fbe1f1489c85f104ee2376049800b24c9235604988d384ee44e22bfd1b302a23f1c01c80750fae48a43ef891f027e40dc05882a500e6109c21481290c1a01e437786b508f73d0c3eb922902a23f1c09f903701d602c42138129076610943ed92af0e8200e40328d9d1b4205ec02687bd0afe042c06480c700c211ec195821b248d234622b895c919703c493d407980ca01e245fc03925f122d622b88b49173115c4d943ed80d20fb2451c6dd17d12286036926e849701ac125425180d609422dbc6d70b6d16e636b85b88b771b5c2dd425380d6094a127c06b049d227e035924a8dcb1b4c37247458daa1d123a3c6d50e8d1d0e36a8742825701a4095412380d2048a094c0690251049e0348126824b01a4092409580ce0252175c2d505d50bb616a82ec85e30b54178408f80ce023a04bc067012d0246033809091370ea490747d185be1f4244ac455247121de22b89bc90bf21dc42f483790ee20da42ac8dd10a91fbe46e87ee90d7237445147c790d61f1a434c86b10d120d64358834904721ac411480790d6201a3fdc86b0ff51fb643587ec90a7238c429481b91c6206a05bc89f016d112e465844a901b23a4406488791d2239a442c8e91141216e474885a90cf226c433487f917e23e23dfc8d50f7d21f646a8886909f2384427422391c2088a3dec8e10f7921ee47088b890f3238444a469191a61a4242ac8d10d21112e442844a886721f4219485390f610ca428c87f0865213e43c8432860f2154183482590a60c1a3f7c851060d1f0642783068447209411140b78fde02da00cc7c10031) (ReplayFast.packedGroup 6 0x9d498bcbe90852499298ac44905162fa293dc4370c4922a6454882480f744e40398e91006649ec87a81eb262a3a4493d90f503d600cc039807b0bf24c5c8da407b80e64c648da866b00f54c66748927b21ea07ac01993179e8617cc1458075246a499298ad17100ea1f7c3e285a5113e4b348da523f809248fa989c46b093d060e2248182a59b17e43338624a4f70124039923f8b5e104a90cc4d3025146de26684f2930b13344c2491d8fc201d245ac7d700e910ae3648734842f155427c412188ee0322045c67d00f71694312407382423a440458099243246cc03981211d22022c7a184472362468c04c9171089246d422181b7123a10a4213807b21ea08e411a860b115a22dc9148841259a0234158407b82423a44045814d1f8e00d409d9037016246cc0398f43088e46c48d1809922e211248da8443036e24740e781cd00f601fc026923f235e10ac2148425227209dc10b87c70c1618348db858d0e0a22d43a687b5082e137c3618490842f22b445b87bd1082079c158822d042d022e0908e9101160d4a4c4c00b011d244602082570101022e0908e91027640dc0a68fc7016201cc2139139011605ac966880110061fa47a1842b084a010c01a804d0f7e07ac87a88a122e209dc047408b81163d0a1aac66d116a1d34488408b80e6111c8d88449236a0484748814d1f8e48fc8d78429084e46cc939808b259a2014914891f11120d544c4826b24f605f611c860e811704847489139027640dc0a68fc7016201cc2158429084a0234045817d21ea00f40f587c30f8a49920bec073011602340908e91027640dc0be817b24e6111c8d891a3089246d489c8443085246cc0fb825722e224741aa88ad2626498c002926486ab46cc03984472362468c22491b508860484748825722e224742148354a6270484748813b206e05347e380b1247e46bc039842b084e10946ce8da1115a22c445988b70f7a4abc92f884103de262415882b307a20cc40f187c101fe211406480c70d7a0bb2988c74d0a7501ce0398f42a5f703d407c802e80e701cc89c52df90061fa404852cd8276053481b8fc7254302c4092407380e64a8496f91b302423a44966809922e201344a952df89a6133481b818d23614b360908e91008646cc2f892a100ce01cc0b5928106a63f1c09d81b9206e134c05888f9024a22b440c88030866005c003800d012e09d413b9171114243d411c860b04061964953c22d05a14a8691f91aea4df1c143074097812e4894932523f82423a440aa92832433010c0448b51931a09aa4d0c70b0cc21842493c1eb24c921d62e0841a80e73d0c0908e9110ea46cc0398353013245c40268927227126162a484f29263115c928410182020182493c95311c2132c269834f16a1244e01e8207129e03323e3c70b0cc21832039c1211d2204ec81b887509a646cc0268073134245c2039c1211d2205347e38035009a04ec81b80b110ea134c0338043236601cc04c88a121ea44e42f887c7122646c40bf88f9111226242a48984922746cc0908e91013213ac93789130e6e24c2489c675116a0fec2b3874d259921d603981211d2246cc8d7815510ea46c47a1804d124e02648b88913134344e44a9c27710a61f940494853a4ae019c2f8827710a6005c93249278242251c74847c78be207ac3e384b692270134489420b81ba1b3c1058341252d244e26584d5206e04cc1a7913911c309dc929895c90eb115c489407380e63d0a1aac60b0473163493a4073a36a01cc11c429186aa4992039c1211d2246cc32e917101320d4c8d9865d22e2196c8db83fb02423a4409d9037029a3f1c058807309a646cc2f680990086228487a9139007a0a2c0f59265105e20c4957925f1312078c07f92fa847346d4039829122e20a048d985ed0342060c3f287eb096224a4460860d0c160acc15886390c761c2c388823887d71fec45b4355906a12da148c1211d22026414883538086020a148c04d236601cc0908e91013204ec0a690371f8e00d405880670bda36746d08043114243d489c828b03d64994417883124c6495c3df8803115a22ec205840913660fb4306863b06a60d5438587110e8a21544794073a36606848d780730502060c3f287eb096219742f6860d0c161ad443a4183809a4952090d1b3024246bc0c18291124e3d0c47091b502d610a42138659088e468c8d8818d206e25dc3eb83eb245648a48b881250cc200248db808f0e9a170413a921a924f25dc8d98183052204848d78f4311c246d42218429084e111c8d191b1123a0fac8b8491d8cb219848db874d116a1704488c43b0c990fae3ee925f0fbe247c93783ea91c311247a1429192ee486414889768b3b07cc2ce4291a3664b7c3ee925f0fbe247c47091b3024246bc8d1895305220fae30789e10b1a0ede9538894852346cc0c1860700ca1f5c09091af11c21f7492f8f4312a6213c915807117d2483c1db8291014a244449385ab04e50a466d08d9d0812102c38387110d224a8442f88370e1646dc00a80170fae48a43ef87c50c560684152926f07f60fac8d8891d13420fb41618359132a094410e829092a7132c2698953206e46dc987870b1f8e155491f530f827207e2470c8e112ed4c369768412a61716fc20f5309851649920c1c1831e85234e44a91b490971f5c4bb42398afa08e411a83af07d2)) (q (ReplayFast.packedGroup 6 0x4ec40fc540ba6ca04c2a04c13f280f137428354058876141aa01c55f2621500601f815b011123fe24788fea7f719f4021825f0b4a4fea9ffc4e327fb05040fc53fb8112105c2818628a7f3137409a531188ae4c429fbc4d309e54fd621993f3a4be13c29a4c139031a07e22f0c6db0bc1189631486250dea4d229f8c5a518614d0e2719342a7df01940f581b4a7db169496653a9930a13349d453eb8e4a15b4284843b0c454fa62fe85fb0912120c35553e7821603229f2c09925014f8e0b680909047208c45b53e183d6080a9efc4b10c154f76019860b244601d29edd22b10714f5e2af8508a367114c20f51b189c606728d7c5f90ca544e6208841d21eb120c24f420b8086082a4ecc9d91839428e0048060a06f40dc40881aca06f1ffc92b93c302493d0e48f88509b4313842204d9f8be2213a2c3c449012101ce7a18587236201cc46990a2841702e4126820b0111234e08688d28b0f01cc7a190f51b3e161c054927d24ee05048d7903700e6428c0b684d30b0e367c01f810d0aae06b440889d11b4143d62c38d9f007e01b49eb81410172138c04481f9026a095c12f816b032a0d3c89c90f5236630742f881eb0e02094422087c508861fac90753d9a4fe10429ebd03700e6428c0b685871b3e00fc4908411021a46bc23b84d30aae06b444584f2a7ab1494249841ca7a711545bb53d1850202529e7c27704954f3613b93cb8be249929e4c7c5278f04dc1a78250a78b04d43e88130a787004c9325255889249529e0c14901054efe385855909f14ef619786e4a7771cfc57153b98a12141c36486f50d551bfe05892e487931bfc1e48758a76f0f4416853b1878e04d28dac28b2347494c9844fc784be499a630cc6107cd368e23584909b3f468c03990a31f8e041c8da91af0b0e010c0368d9f1b463d0c02693ad2362114c9d8903709c6110493a84110d9a4edc4f3846b10e94ede2c39275276e16948d953b79e8646d48d786051f8e468c03990a3020e01349d691b1276240dc271858724ea010c208845300da11042c193b5823a180a9d9c3290fdd4ec603990a3275f041c058855722e14eb60bb854d26e14eae27384e50b314ea692f8432a74f46dc9b687ed11254e8631c88c10fd546d67e380732146161c8d18109274201b408a93a7029213742208587008602241a980732146367c6d18f430152234c15d91b122722b3411c828b15b646d42c185c10c0216a420d84990d554e9e7e3803500e6428c2c38043021240dc058841108ee03243f8922b24523d0c9d2c04d26ed4e8e0b6920ea7433f1c03990a32346114c7a191b10212234e026937e8033200c00c458791a63d0a114c2290b0e07d29cfc65d00f14e7607d84a2a48b17b4922539b888a213a9ccc7fb11254e5e25581aca72b16ac48d447388e6273a8dbc54d236d4e4e00480c8a72305149c7c0b902694e3622081350e023072997c4d70a0902ee05d849908e9217e056801301c60b94102469190be1a42972c16f09aa0492748d2e50f7936760f5820491a7367474888d3234545c6269816d024a32bc0d64d9da65e46bc03990a30aae3a4405189770066013408687d70fb61f749bf922b0e824abc4ea925f2362018496b81ad075a05ac0b68171206e138c9c680471b3a024c2138da1a5ee13ca6cec3d1066208b48d780732146155c8d98d9d1b4209d410e82a7109a45c443682d107ce1a1438587370af62aba9c6c073214646bc0b493831f8d4e2e05680c8a713279c49853878ca6172c32b53858be2094491a8976a70704c40568861890221829c0d22501294dfe0bb855126e34db49b0c1ad267727543f4532f9d22468c9b89361247e43d4997933aa6fb0164192536d888e4db29bdc0a326f304544f8537782da03ac048537588ee4dce05880c8a6e324847e3807321460424051811525fa09c44fb536f83fa033a9b6c17701211f8e3f18090a6d702b409b53698bf224c60378930a6cf114c22053658a1604d43e8c3c70fa14d8e08a810713e14d8601c803b1f8e43d42d78c30a6bf152c278522f84ee07ac91740c383d607fc06187bea6bb09940208088a6b703249acc07526af1fdc3ee5355a55e200299cc6c526714d4e0bf88bea6a3111c0bf8094a69f036c36880dc8df31be41b1534d8ada14229a5c5fd269317ec355534781b603743689296a68b1b3c1805343831a04c29a0c0b107d94c262f981eb26114cfe3f084b6a67b139c0fc5331808e104a469c5a50826006c99888d2a67745c411a933aa47317e422a866724714cee02689210b4a3f1c209801b112a46d4085888183062204030532f8cfa01340198d9f1b4624842d28fc70826103c00d8483091222548da810b265e1f9c3a08061045a178c2df86ab0bfa1c7c311533986860e9a072c02d0421037e072801f01bd4cde0c582f4a66b11dc4c2533389ca1aaa998c9770fae48ac997d31522714cb63e287f88b3f104c20884410b3e16b423684e10d554cae392862291bb1f7c3eb87c52456237203dc00b012501ce03d80732653169493a5327867e1b4417e532581324c6612f927280f7468c89c807b1d2200cc0398f43263e01d48da87df0fae1f149159139264217e412c866b21ea07ac98c9246a64701242d78416a64348fc134531f80661f8c98a531d8f761ee498dc6f30ebd168e1e486ff0ebd16662d18598a633) (q (ReplayFast.packedGroup 6 0xf343ae47458ed21bb63768744878b0f1432954f78b9a104aa5dd2632452093c1258431002604a29c0c44927024c2298bd31710e14bd622494baa43f487c102412589a6049497a8976a9eb1ca428454f38de21d12a78c6f10a321d12a76d4ed02494c5e02980550fdd1b163eb922b0fbe1f1498b434386861b1494b439b8736142aa77c35100ea0ddc4ef87dca9db109c04852ad8da2036495654eb8cee194a21ec43d0ad6141a9acc74100c1227639786268f2f4d6406340c586921e5c06247ed8fda2272a74c4d306a252ac441942ea9cf0e4c20154e585620cc415954e382be531aa70c1490111227e0f5889ea9bf1cb435554db89ae113ca6d547d846a0ad235ec2ef0d7a1ae427b404f809e51f2a6ec04f00c1536e2ae8540a9b3050493e54d783060a049ed49eb889e27aa8a7c16d07b2041c8a7546b888e51aaa6ac27729464f6e9ed82b0a9a708d40858060a98f0104a63514fa29e06ac99d920ea9a309dc15854cf8136020aa66c09b2501532e020826124cd53261ec92d6a98f0984044542f8be650baa62c34b048d530e18f8246818701ac06142f986820be2a60c1f5005d52eea5d8092a97f01a41a885f325f152f60298171012152ee3f588c10c75230e41a88c292f311344bc54b9a61248d43b354b785d22a0aa5ac4d302da049a935c28124d625daa59c7e525361d9a4b2c3f312c952c62168015085e52ac1a894af900a52b63e28250a9570d4409454a982da06bc408880f0ffe48ac04a808f084e002409254a7817a062409854a5a4c225daa51c2770125528619782f0a93b1c542f6893281af0d0406b8118a92f087c2dc548b87761d1a2dcc57d0b714f561ca8736839f02140e7935ca59b118429788749f4b19ec2324cf38b4e0994966443380d217c41a8843310a2200c3e28129002650da678c09d11412fae26981249737153426692d8967f133443c922b0a9a4db40bb804b27a9023659f949d1fc6110c4bc94970fb61d0476d84471fe2135c7ec809b1c6600cc026809f1f8215ac230865919e233cc5f5801b003a012420f841d08823e9424c8585277208d493681b700c2023426185d317352fae59f949d1fc6110c4bc94970fb61d0476d809b1c6600cc026809f1f8215ac23084132916018426384c30bae17645f55497a92e52767f18b3f29421574a4e54a19fc6110c2308659294238cc021806d1f2a3f8c59f844319e233cc23192750822027436684831db63f042238ff109ae11049a585831fe64ee40af81491f9a3e047d983d902da2622a50cfe3088611840198f9500ea1f744ea8fe3021a1a1c3418fc11fea51ee1f1947aa93f19642304b3f9fb22cfca4ecff1088e3b6aa47c5a70c512d362d2840e967f3faca478b3f08223fcc7f18b4d0a8e158c7fa870b293a010c719549d8062109ca4dc4f5293324744494b4d9fe6010c5a65493813e11a25a6ce3300623f8c2219492967f523c7f98feb1fc6110c23b8b3f083a126424886cd082649d40188e33169a524e230865912e61c2c4768ff4969b151ca494b3f9fc60474a478ff31fd6110c00d84130d9a124424c841b0b96173423085650ac63e5408a8ff528ce04343858b3f09662d32a4bcfe3013625dc7195495817e11d2a49c427288919fe2b1867f08c1523e7f18feb0886523c23085470b4a109c93a8413081e38cc018949188ee5116a228074a91f19ec7f1548d8d921242a45c235130e3e92a44c5af041d521e3938628a90b51144bb537d80ae4df2a03c149280d520e1a58112a9031a1c2f4547f8086105aa3ec051109951ee2ad81b2a8f30ba4567487588aa21d2a3bc347080151d618d830b023551ce20e845b08a615e2510ca2b144212a45115471889e118a964c34725921002a37c02d042551b60b6920f084e0492a35c17f241d51a6363840ea8cf13f43648730a8cb0f3c3ae546382be02228d9c9cf2366127a19dc6d3067603a43f754618b62246aa2dcc6f190a05fc6344bff85be0b74a2d4bfd97fa303c600836b18112ff65fe8c0306de2ffa5fec36d06e22ff262ac0d718a9517e0a8848b008e038aa2ec04d193d14360ab87290a19516e0ab83f50e520e82473d2292456111c4735427893e106a9dec8030fba01d262ac6d105fd2cf6026808e96731bb4a138719110e23c2256c4ad18aa2ce42608b3c98ab131c2618c54895b12b425984b516854a1e153821d250d23ae35993bc8f931f244755459a56a231a472c85911c9515e21d843528ab1b7c36e864ca8a7015c20f5451808a036aa27c05b127151369a8922707d9250e2288942a8971204a23495f8e9a257aa24c65d0c191ff63fe8124a88f1d9ca22d26109e5262613b82b3107620e492b922b13124f2aa21c73f0a4d510609f873aa87f138c0c6853ca87b134c950543b89022612a1cc2f301b550de2f88250a74b041c05880c90fe248ac91493a48d2b1d743ab830b0d2a0e9aa1ac4e302651bde37a86f7088150ce1dc8742a863006c0138214a85f09e4127542d82aa141aa15c56b08cd50a63788358a84f1bb43a154258ed2508e1d783e8a84319143ac541f813a021aa0ec44d081e10442e5941b8036107aa0cc67b08c149262669248a82f135c22b8440a82b00ec03a5413800201d290dc74d2435504612b8088a81f0f3c3af48a18082228248bc437122e14ec1e78758a81b07bc1109264a763) (ReplayFast.packedGroup 6 0x16246334745875e1d12a14c3b529e54f3e35994a08cff113c33f450d8ada1432956c3b5285123560c688d4871f0e3c95643918722541a0cfc79f033d4d96021841098ab0d0462a459d8bfe16723adc6e10eb5189e21b8626a67b17cc12852f195862a843bd8ac4a56311347d2525d81e206726fdc09f24b937be26e813f0a1136c61f182b29b0f0efc1504d278cba18e2684c8ad0c1d33be2668524991705ac09b4c678e02180a4f7d2b10c991e5e16d82d5007203321b9c4410e0204da0dac37319160b6c16a8033036a33bc3b387db084b4abc169c10b018d06d61b98c8b0f2e37bc019804d00ce0b6c16c8047036a349c4bb87d70fba1ef492f842d13dd06d61b98c8b0066013403382db05b20b4c21281b485a7011c3cb8def06e6322c019804d00ce0b6c16b82d91b0e1f5c3de9365085e05ac2088487091e104c16992f91a1204e499e42d398ce0b4c9784d8786e625dc6454d4b821e50e23cbd44d06e6322c085879693bf135c2b0850686e7277c6b48d4b19de37ec6c382d705aa05340ac814102b6349c6d88d091bde0f64a5a880510ce0dca6f0d2af1025352e6f089df1ad2277c01a804d1bf6361c03382db05ae0b546a58425008649cc208809b08ee349c06693a5020e1fe43f887f71a12219c91587d3028e024c0308db1054e0dca6fdc9df1bc202749394d4b85b60b643de87bf0fe220046a54d69808602226a5c2d71a96349c0aa813b1bf5352e16d82d5020e031a4efc06705ae0b6416a89df1b0e0134a8d8c8b04ae097c6a58e011ad200dca1b882f103a4f3aa8dc2db05ae0b6401980750fbe1f5c3e287bd085e09446b44983828a260aa34c56908c151364908cee925b0b6416a892ca893136c2cc49df809a277a9e7c2390409277e6b493cf0f8a1fac417806705b60b64a5189df084a1efa6fdcd09136637ba4efcd69279e1f143f58277011e528c21384471bc237ec4ef8c8b00764bf46a549df82d600c46b493cf1062277c4018277054a0a74a2494cf1a4e00d40b68cef27fe3422a24c2db05ae0b5403f812914d634241c4813b1b62349c1ec8372a79f0b5c16c93cea6cb019c16d82d924561ef421280908f2f0b6c16a80390f2d4d2626e814b0a154c8609e835b031604ba98cc18d09c604f409852df8a9a1334a2351c9801220443f980c8a38f1a0423251c3869a0e9a8d6c281289945ee40e882ea28701342c350fd809a4db2856c4cd09e92cae2288b2aa083056c05c84dd26ca4ff2134c26900e523de083937284d323dc134917b013a46b47a6c6871b671134232426984d223dc97e927521fa163401b82351b66472441e91429d3301840058202907b09e49f082b1103a20f26d9c8f725fa43f43378db3246109a647b8269238e196432e91c908a24bf423290fd1b67026c8568f4d009a08d401b91430f9e20fa5bbc48309f62dda47bc07311ee36cc7a648f7a08201cc47b80a1013e42b4a8d8f4c91ef470c7a68447009a01cc8208e99006601d43eb922b01264db4856809f11ee45ea8dec58d2489410603991ad1d3209a422684650d0e50748bd90410ba6172c59190fd04e608d45235041889a106ca29846b1e9a127c4f594489b7316342074db589c64d2230cc09d263109a613491ac8b3f133427b426980e609a48de844d0b3e19ec23085471032186400e806d00de104474c904108ee134ca4248198b4a18a230cc44d0dee1cd421594688b3f48fc22692df2a4248fc87e8269089a4b7c8bd8235006e46f46dc8db508ca4c84036804324ea026c2c6861922863d3485693e10b3e20648e18b3f888e2cfa990c44d26424b7e340825f08ca3a6404f92df1e9909a6039844d04d21a04230856b0aba42b48e188d31e9909a65a68db91b6a5474244934b00e6113491f951f2a46118427d844100da09a2a91c073247e2d346dc8db52a3a12249a5844d2a3e548630e927504d1547e33d846109fa189aa8ec4831699546e74c81a10146512622792dfa15a01344bb87d70fb648ac3a0936d2386512496f91c8aa331a1c0505449a15a19bc019804d1b7236d408691ad00c208b496685c110ea19342f385e309321b044f35427888e024296fd315228548be01f80888f9f1f3491587cf24ae48ba7e7c44f08cd36ce6d991bd289227ac8e18447284e3a641a994cd02763f3c026904102fe4b7ca1e5427a892509ca8c8462a84f546c6d991bd289227ac8e184cd0a8e11648d6941d08ee511c7e78047090e104c2e59453284d546ea24951908c9512604d809f1d3245ec019804d00ea1f5c91592552392114433784610aca470c22394a3228536ce6d98e99262f026c4a34db78aba11826d9c9211f9e00e46d98db70342546c32c86870cf619bc8bd91c723920a0403a85ed08921f7c3eb891f12522304915944929ca0acc23d9255012a50941d69316aa3715ac2309519889a46b2a8bc46b09395456266939aaa2719dc91849ef93de10429b8c17726e123de13b91428cab23dc3a1464f8caa10dc3275511817204ba0f8c05903e153c604c808487471d741af83c30745192e324864b08811c66377871885df1aec17745b7844218bc2db45dd876a53c221fc43f0872177414e550fa46a4f2aa86c8591085542e2b18460aa131ae41775507867a54163659296aa071e841a4890caa0303c40cb54ff82ae53d2a7ec84705dd53ee3778358a9f3))))) (q (q (q (ReplayFast.packedGroup 6 0x222b1dc4dd2a3d58e603f8b0cac6f01fc588434181ba0d0407155f9abf23992b1ac331046231824a6c94d2c2549be2c6926f0a091ece2e687b2ac67203c0d6494f915a2224305894f09e54b969149577002a4b92a5fd2292bd652faaa7c0b906ba553ab18c705126558be0c383e7038621cab16d26109f158ae023923cac53011c2d2867d082e121c39554a1848616aca504081807e0202b13c47726c958961ae958ea8931364a2454878d0a1694a4355ff82de1bfc26a95fe87370ba4386839aac4711dc2075621869e04daa92c25d0b4a54929b5c34f02d64daa1bbd435069e0dda090c121081d487e3b387db255e00ec1749609019e004c23b8db9243d0be652c82f913ed587e05c954eac3b07ac2f6891f10421f14307961b840a0dbcb02561986a25812b0bc4d31b3118263858608ac2b096c0a3941e87370de41cd8610ac271c5427c43d78d960c0210dc3d704355846411860aac031d9cb0087dcac1f220c4c5560d915a182ab05c6a10e65582601e960785d2031ab02c1eb267952be26a835103d617cca57898aac070ba4102521f85d2487c03a408184b60202091c8830245580692f943a98e331c46378324abff1ffc44b8526abfb10c429355fb82d204c2afcc73f1cd54d1e07893469a4b380c70283249a47348c6928324abef14c424f55f58e52562aa6fc72129bd57ce0a59544abe30d1c08b423d8246049c009843104a1039611e80e4848346c409a423d848208f4192437f86fe04daaf7c31f061a045aaf6d2150bcd01760ff800900ba031aaf4c30d2bd157ae1a895e6abd30c2c15155e7884e10a4af2c12900260942af1c56b29251cae12e86290e561892af0c70f2491577e0b78eea98af153c39f8c56abbb32b465886aaa90f0974a4352418aba4902aedc0b90272036a1c3c38701c5576633e927aabaf09d411682cea887112426a817f2885549633e9524abab1cfc29155d38786194aae8c3c70339573e0a181f8ab9b158c23455cb8dbe1b6c2f355c985ba0b84106490d921a0e9c361850aab8f260c9c887d1272d570e1a795c2ab8b151c2344db7889e36daae1c1eb286d4a969528074ab830d44a1b801302454ce63cf9338ab7f03fca2843798e1a0f741bc55bd81e2044aaddc73d1b361dbc3ba8aacab7345ec9f055b78c061102adac4cb026d0bd609c82f4ab67055cad255b18e1a557aad7c5c110ea514c32689ef093e1a8417d55ad8e16557aad5d25f09ed56a639f92f4ab4f2abc0e88a9e8c1317b432d8608ab4b15ac28446dd8dba193aad1c43109e1568621a846485eb02e417a559f8cb617b4acd559d8a9e1cfc32d8c5aab371c34499555f8cb6557aa50c2552941566623b8960ab2f079407881e08dcf1a24acb42978d0a11542e086e728a60a5c9085597813e486aacac4492b270a2c46ec8dd00e91b9e34286e6ab231634307558fa66604da90dc56f08d101ee03a87df0fae1f14915807b27951d3e2e0921a8dcf11542e088950bce514c02c86e7064a0a5e14b874f0c9d52ee1a894bb116956362b489429b331c2c6cc52db8d064b6a36ac6d50dae18daac5c4dd02961422a28c2f728a154fe2b488eca72f0514a9f532f8aba4cba252c4a5272d42b62a690acab130d44a5d55878ac22702ac2c26d14c1560e13a954aab0304fca9b557f8e1624ca9ded3bd25c955f61f181b283e707cc0174db18cc236c2abdc4dd026d515ea2b8970aaf345ecaa55577888a548a45cc56109ae22e2a17c351285d55d649e86109b3f01ac6cf55738f220a7a4e4c10705d22722ab8c5ed2a2955be38a8868a54715349518b9a9b2305bc6c886feaadb04240d9556b95362afcab4c3c30eb9559e22095658e020d92211c5c7084554861a89520aac708d4882556183e6162a9cdc06b2735556e1ec955a970b0d445c253d789ae4f5aaafc5ed0c1955760ad850aaab709e4159538f82824e3aaacc73d0cad555e16e82e1042555562f885ed22652fae0018beaaaa717ac306555182be09aa040c1590101094e1a78252aa9f050c09a554d82ba141aaa5c5f1124d10ce2698432aa6317cca985547923e17c4aa39242aa93098403955478f8a20849f082a9124d54f6411860ea08319841f1953d134121ee43d863690d306cc44584f8873721a445b424d849a050426e940107364102aa2c0f1017a1ceaaa1c0bd026d55060a4953f89ba142a4bec1070dfe02c44be452582de13542924011903a0044101553d856a54ee258883aa8a302e40a19450aa730524a9bc4dd0265548e0349522a9e7138ca795535a7721102a99c14b026554c613c8638aa5f0f041fe552d82825442a95c54d1736222c457539189ba4e42a94c55907ba06ba072c01f01c9549e0b494f302cd13d626984f4aa4b1cbc314489d84ba2272a91c4d5109d4e6e26685f32735523e33e948eaa4313540b78126aa3f0b8c16f8134aa3b11dca42551b8172050c02282f701c54cce2739332aa0f027c23254f3817204da94bc6cf252d52d653e862d1509178636f85e0a9631cbc0ab8816a5cf111497354ab8e0a18a2a50c2f7041d4b3622692cca50f0cc494353ef80764fba97cc06925f123e603488f887474b141d1538185164e029a9c4d526a5082e105947e86ab115c1aa447b8cba11ea4a5c065129524b601b892ca89b134ca555439802e52c29d2c035274902de16d80b68b13) (ReplayFast.packedGroup 6 0x1d04957939300c146a66d69177164643ec11a80730826006c02391a9089a225420e91c508d61244a9f82690cbe44fcb40889ea07b155ca424dafa99a3f2a6d6d1a900e63d34b6d80732db242a46d78dad013a3a547a48033021a5b748dc855712ee1f6c3ee92af13aa06b40b5816d207a138c9b39383008e53cc20884130e025b7e24392eca70746e48548fcb02d24e0ab6ec0732db611342ae868708c15b6eb6c90a90fa2234c7a456d9a35201ccb6bc09f1e9953062c094c0a50b23a429f496189ba011c2458983250a07044b0542d89ae50b2b67c16b288147060f5913ea37f113c23251a7888e019c915884f001a4db28bac5630fa1257e22b895ea27b05b45ac50f984724f82853c14d12213d1e44a801b24791f463e880729e8717b47a192448fa31f44b674e9393de0a623e8d1752382493c87c8e93006e1f4411a8f47009a026c853810d00c21f3c89e5175a1f23a4c3e891a722ea22b28d3c7d1008649d491e858d248a46fa87cd1a7089a43e48e088950b825b5600d96c5082143e63e892fd21f250543eb9175a456060c7a349438ade250a6d5c3e304d136a653292fd04e5363621b86228fa345d4b6a91c10fa236345958dab1b5215d414b91a6adab45d43ec809d1d2625dc3eb922b1e8e4c5489e56d3889a36cc23186890ae95b3e97e90f8a8db1a9434b8490a7a3196c7e4c5ed2afd363604f87d99e9a469a3e8c9211f921f4485380351b1a027c04d8f4722ea3a4c3ec87e5030647043e890a70ad62caa6c6cf470fa2429c2b58d8d23824bf44a3846921f23a4c32c868722ea08d49354d8d88a2363290ec44927a11f4649087d0a077011c20847d18fa240ec7a3816d1f920424a3681ad0a8e4872a36cfc90162204440787ff245651b290ecfc902121f4481d8f4702da06840cc8115274a12e4577497f92fe1fa287ac54708c5313e1a9846309fe4d923e8d1a7189e1f440a4806f09ba113422090f5083a006c20884ff243a546423050f5ad9e015e00d805721ea1042b67c75b00de137422684410fa205240a28fc91d265b4c09b87012d9e127c18d8c1cad9f17ac23596cf081e15a42c68269169a46fc44a80790cb64702b69cc4f214e1f440a48e93028a3f24084816b01f6127cb6785472da306b49258810ad9f11ac226941d08c11f4662784dd2d9a1f4409a56cd889a5b2401280bf093e10723e8c44d2d921f44b64841d2d970094ae8873a8fa31374989875b0a161f4439d56c980ae02f420e80fb0e755b1e26e8133026a007c01280f522715b1620d96c3a8a64c4a629c44d08821424283921d08c21b2437b848327d21aac39985830d12314693a80a0989f13740378dab1b5215ac09f8507294e120c24f91a7089a110420d858527710d1e0ee81e1068e046261ec531262530ee341921a987347747eb960123ad1d9661c8765187a1df462947658eca1dcc61d4c39989e30e43b48c50987f31146328c4b096630fa632cc63188631266318c64988b31246218c63188931263b587730eca3122b60c3cb054131963be8c6498c71e0c3b78c62988b1dac3b18c4498c71dec63156bf862e1aa424f53dba7b6024ab5ec551246d5aee245824c923b46dc9d3889300022472aa7c4e72a9d32be65786fe870f0e1c9a4534d8e4a4d32b5cc58d28fd1886a3f8d690c42142ab5bc0930fda148a03dc27700f55ad63348460ad6711ac20e5527aa4e50d29b3c4e300de4d9ab58d3e9088155362ae954cad5f056493e56ad8bda197481a5279889e49e2b55c18d28815aa633b8db2ad4f006c20856238b1a588a4e2c56713895a9603693651f773eeca0b56a392ee1f7c3ee891f24be1f1c2188d98ad43026c4f5569f8ac6250ab4ec09d2a255a6e13b87c72a7636c2ab3c3650e06559a529cb7100fe294ab4cc147298d5a5e4bb87df0fba247c92f89bd937a183a1c3c15d01720e1c9c856958d86368a360c3490d821eb41d356938ec62a7ab48d5bb15614c462fd858a8943135c98884a110ed5a3e3788356abcb0534054557d8ab255f2a08c0412821509e0269426906b1b0c1d34807900e20d4af249b38092090c3d8401983d60d4401e80b1287200644d9568589c60b7c1719684a91309641219488ac7704fcb1d568d8bf2505ab45c04f10d95a2616f82dd04b65a22b41c2df05c65a0ab44c3f3073d5a1e3f2929b28295a160c6813680bb002c02e5683827a04bab40c2792cff274c158567d85be0b74b26551f98d205b4a8f567b92ee3242b3cc84711e559ceb3982790502328ab3bc4d7088159d623c8854ace7333413b8d6aace30134a51566f96a601fc519566d81520d4a0d2cad3034a2e32b35ca7b150e0dbc54f4d4d846a3532b2bc04304ca595ab34c36f286d599e03680431271599616f82e32af5341e16f82e31a0e591c6fc566383d6580e01e9602acc3096c0b2565fac4e4e92b28c309062e0b74171803f2ca159760af965b84b635a2a8fc16b05be0b8c6348c6f02ee04dc2718c84a3630c4c18b82df05c604bc8d8951eacb30a2c2f988dcacaf0b8416e85af042959560b594f2aca70b7c1718d032c8e37aab28c15b2c7d52de38a94b68f630b8416e87b0ac9f14e4327564d85d20d4453c564b829258ea29ac36b0a6a226ab24c16b2c8f138c09b564585163542b21c14b2c755906184831702351c6635c8718ac7f046c06d563d84ce)) (q (ReplayFast.packedGroup 6 0x49fc55240e787620b5c10e80e705ab1bc4149c63104431d0c074c665119223d2073c6d3148a2a1447588d7109a039c074811b1421060601f809d030211cc5604181813a33c40408343150600fca6c926724ee0a94a6680c10d0e2af42328469089e060455a85db0b9a294c55b821f0aea1d843ca8ac50c5a16ea0c0c09d089e06645218687157a0b5415282f114a60adc16085d514ea2a7c55b83ab06521b5c110862f0b6e22ac41b8857052605ec0b8818120050bc635d832b03fa0bc442488290476017c10c821d141e29d4a3a925888e7131c9ec8a0e88b30274232440782b2132218cc3190616091a173d3e11046490a031c4071f8640cc8c894cd213e40cc22c919b080e3f0c031918726ca49d417385a9090e11ca031c9d9206611648cd844f080e3f0c6c780631b263cfc30b936524ea121c247918708e64bf49768b2b092643cc27091a1114e44d40b5938093b311648cd84071f86018c30b8557232d201e4038892832b138c9fe938f032a5a644ec46138c2611028cfc0a124f140ce8c38f3f1d1a101c7e184592336114c0238d8f00c6364c97e8411082643cc243848f00764bb4270844127a644d42f595952341185e26b8c310916113caa6932f08821b1c37b86170e65116622c9190974301fc5d044598a1e11649c98575213e461c22684610cb2101c7e18047230e104c2c69033233e113422c91971e7e44d459f85f12c194e4e22c9197080e3f0ca668e8d00664dbe0238411268311dc96fd4991309489e87d8f488b33011c2cc8412a067101cb158fc288bb260c9c881452d92574222cc40712423f0a203c45908ba465c8c88407262e3a32203c45d232e101c2418459232215ac79f8d8f00c6364c913919b0c3a461c819844d09ba04fca5384411d2a127c2c2841aa44f464422e91971e7e101c0858477009a00d46c780631b26113c26b8db7088219642f593e9233e4bf487987670fbe1f6c48f8741255e182c9b78060880f11648c8845d232e15ac79f8063081e5024819861d2336113c26b932f0882185c36386f7080d18769a0922728d511768c89187021613ac22c80c1089a1174746804326ca49d404d9267299e36bc08e86cd08c611944f5861d02a6072c0dd90330e6a3cfc8cd919f04d205fc38a8af488bb1204085803508b211743b387db255e033c06480ad016240cc97e931921e60ba4134445dac02466a0efc11903bd11668c880c108ba116484f92df020e4e4c8cd88d31e7d4e4e93c816926f14b7e8c892df232e117493c919b25be465c84f84591d1a117406081070ece1f5c91486ff2066052c9bc5311829627c296fd2df233e464422e93112336113c7d2531188b2580474652df8902464496f919b08ba113c231854708b23a3401c909f020e25dc3ed92af0192004c05687dd13aa511c26584d3206648dc0b59311026d4b7e22c8e8d25be427a22cd19108ba11646d9918688b3010c208909f2322010c22e847708b24f04819897d24f2466a22cc0c1022a464422e927300c604749c992750d9a175c30e84910d4a11b423584ad08b256da9c9c66f23214c0698080c888bb02a484f845d232e030479f80a126ca49d408e86cd09221a9423588d32336113c0318481274a40cc2718441230e106c99485c10c0544e61d6962e88bb028422e909f00863cfc2088477274a40cc0a48db7230e1134b6496c72d9644e29bac44f08c14c461a793852269117622f845d0cb2427c6c780631b26042433791a125fa19ec879919f0bda4c44746936524ea11dc24184891e7e166c97687f5274a1bdc284814920654c4601c921f0ece24cc13480790fb61c142c692af2b16103c9ba9032a45f16fc9884c63881607b43de487d89ce1394976458188de11b409a44c984ce48ba239c44f1b1e018c6c9841b1e7e160435584e108824f4c89a86fb2342151497e816b270243ca173d2fd05ce11cc22680632d8a1d6c9898419063e132420694c08993466c93a84131d1a011c7e184c90ad658048cb44c9a33611dc84f857512fa13fc39d903285cf4bf4879803708e611ac24984770a8e11342b2852b0aba427c08688a724ea104c746804712ee3f0c3ed87dd255e21f44ea80cf099206cc0d682e705d20eb463148a7821a465c031844121e600dc23b8d8f1b261634366858326961aac9e98491233e1c048d080c1226a53cc0f5903309a613cc448888d1042587443e93e1040a132411b92a88b7719942dd88a7118d4e36a2c8664867f0cfca82531b879a4c6a9c1c0a1014a4d662b58460a5531acc95488ea98c70f9c623d2b711d5310e6228c4318c6311a910c30d063e046a8e2c08526ba05540544c458e7a311238cc36f0e3125f601a897c84170504105447b889211ea8e0c561285945de04d8e8ea27f054cb4450fb81724ec23d8c0490f6142a61da968e8177137c05d48b9832222e27e5c45728ad30f612c948e88e703ec61e40f781ee11ca748c03d1d213d26037938c852301ac148485f8006217a74ac43b2771316e37d8440985b30b4a7c8c5a9b5f04eca674dad9b5a45dc6d792fd21f608d401b8f49009a01843e7913e9b5f3a54039810d021636bc8544e95a5fa3f2c2c68e951b5a45dc87d8235238248828dcc2350066505491087db00164d628d4c56501413f2e74a840f1b5a45dc59190fb046a00cc23b91a9091e3f2c3b3810b0fb6) (q (ReplayFast.packedGroup 6 0x4d9cad2848927d2536c37a878d0e650cfeb18932e867748b49b64339a2de1574021819b0342135c6ba8d730822248462984771f6a052479893a520510bc604d808485ab137407342c793b625da15ec28b25e90ae63439492840f4e743ad849d08e204da100c6fb0ead049e1a4890c81fb00dc0304081840e0014100402fa99a00fc04e8fc7010249dca6c802f05aa03f4093870d0e2a0ae419c82bd22c20bc48a342bd813a33c415e8687237d0af615e91d505e20b1a19cccf1013a446488082f18d1236ca163d1612402446415ec3512a4207ac441943685730b5401781270e2a1c3404e927729b241743448465089a4112093d4cd007e02747e3808124ee536401782d501fa33c4178812720b21c3c15c9066824f00fc04e8fc724ee536401782d5299a020493380fd19e20bc419d8339013a01b415e812702da3d9c387809d1eda08a47ba42bd86a2132c26991d701ce559423286890cee0af4163920524060f747b3828b184d049e19f81eb06a202740368127100a1f14b02824b04a209d42f5834323ae47f490180e70cee194c29684668687027438784650d1219dc906433f99e2027488a911b0e1e08a4891433b85aa00fc04e8fc724ee536401794cd010203f467882f10672143c19d96d322090cee2a895210ffe225c40287c509aa05bc1a881eb2c0a092c1288275085217ac2fa85f70a4a149c36c84950e7a0ceca75920286771c3c389943311e2203470096a91b8d0ce604e915d0e1e0ae48b542f1889a452c22682f103d64412178c44f06720cec178816d1ed90cee82f81771ddd0ce62269049089e11441a882f123fa446c9048f6d260a220c98442f186a211342289521100a1f1499e91e281fb33c404e82f120f2401484580fd218a1c3c86886892b9a0ce4865409782fe025a19cc339260a20143e29605219e5aa485a433982fe3c12178ccf1013a1c544d6908720ea400434495cd0be207ac1a890c304a213544188803024e05fc78042d5805e00fc04e927701023f1ca668dad05aa429438582690d12119422690a085ab027493b808105aa1a1c6d991a485af49fc9b242d5813a020401f802f1f8e36b438582690d1236cc04e8081007e3f1c6d6802f0e1609a434495cd0fb2234c7a042b98d12119215bc53127390a4e96584f8847f274425889bc84531a24ae64181ab5622ca07ecdad1b2a4012074c4510bd2177c11f85c881cf1134220402f813a536401f926724ee02047e38cf1054a5334060806d03021cdc94787610d1200bc07480fd0e721bcc0738abb157e1bdc3cf844f15562a2c0cc8a3f0a320d0c3e8836b14fd039e15287370ec203f439c868904520adc07340fd8d8e1afc16a8a8d15660ca415c40e78e6e1bcc37580e707520eac53540e78ec20a4c07e80e715850a4e16b829314e6175453842d79586175455c422987a21cdc34482a505a208a416a873901ce2a0437b9505061a0c2c92c42d58d7e1b2c54042298e6e1d8419482290e721b1c35f8a8d15660ae644d836b253e0bba114c32904ea1cdc3b086eb04520ea444d836b10e221b46d6884710b20bbc175835703d64f2c2f892631a1108a60738a8c81fb18b411040e9805e0f4404e9277010200fc7e387370d121d84a6c928f19e20a94060806d0dc603a41688229057203f452588eb11be236446488450cca4f3c31581fd15121b1c6d987390d3e57b215cc0c1251e08a419a82b907520ebc53c8a910d961bcc39c42b98e6e1d8415c82d50e721a6435686970dca237c46486650c56180c16b84670882158c27442d78c56113c226931b242a52d216ac69f0dd61bcc37b8a8508a2113411092150c5a29f215cd505061a0c2c92c846484531cdc3b08a8b01fa29fc36595050e720c3418592590ded03f619a80fc81d300bc19a809d24ee020401f8fc70e6e1a243b094d9251e33c415280c1067e03a45458a7f01fb1acc29a40e999e20274040833f007e499c15b802f24ee3f1c39b86890ec2536494782a5018203f419a80e904524aa41b58a910c6229aa114ca690c622a12074c665118e231495a88fd0dca23ac3468a6928662a12017c09d24ee020401f8fc70e6e1a243b0926719e20a9401782b705820cfc5368a9b14f603a454e88eb11be23243328631154203f63c7846881d31cdc073c79f08d100be04e9277010200fc7e387370d125364947926719e2039c017832706720caca828a810f4229ea073c7370ec20a945268a5114961e4415c8a5514920ed416a402f813a49dc040803f1f8e1cdc344876129b24a3c0418cf1054a533403680e715362a1c16880e9153a0b5c46b88df11fa232401786650f1e0f343158fcf263900be54d876115421ee41da86f10ac608843168a99045250a40178a950a42066451c402f8eb600bc20c80fd09450b5e47586e514f61ac406c8a9281d32a6c39b87610f161e7c5508fcf08ce2a5c40a8451089a1a7c0cc921514722a642ee862d01d1039e04e9277010200fc7e387370d121d84a6c928f24ce33c4a66879105721e9c1c887a107ee3f3c23384510332039c55d8a41158629cc55686310a323dbc830816d2199039e04e8fcf29b253340cc80e714d628cc5378a6914ee177432388ea81cf027415280e715222a2c53c8631271a23aa073c21d013a3f3ca6c94cd03320a9416b83b101ce2aac51f8abf0bba23cc19d84bb1416) (ReplayFast.packedGroup 6 0xf4416f82dd0e0a0e8425d8ce50a8e1ed41718bdd0a6e14e409b8cff01620ed45ff81531baa31fc27780390ece2f8c3ed84c525dd0ed618483171a32045c0d481a715c90abe1e882df05ba1c1414d8073074208346f182630f26174415783b50977053c0ae8d190aae37521dac3d105be0b74382829b00e60e842f68ce5076a2ffc0a98dd518fe13b427780650ece265c5f08be50fae18cc42743b586120c5c68c8117035212e458042af87a20b7c16e8705053601cc1d0869b06121aa418b890b1a3206a42ab8dd502be057408b80ab13e90726131869b06121aa418b82df05ba072403984bb0e0a0abc3d587a907422f5425c84c317a6191457f42af897601cc1068de30ec2196434d86a905be0b741da8bbf179226545eb86ef065e23ac95488d711b20304443871909d60abc5ed879917aa1adc2488bd2855f23f442c84c9215250a4157939b10710ed63b082dd07ea1e6c3d78d19076a2e9c1c98b64876b0b7c1da8baf07262dba1dac8eb11ae236447e8887076a2ea41c98b66876b1c642ee839317660ed45d645dd96d62dcc1dac54d076a1bb225dc07309761e945d8839316e112ee0398bab17b20e745b441c984c6072425d87ab0f3a2f6225dc2630f4207241b486a30d3617745b48bd917ae1e8c39c8bd50a0612ec5e945dd86d21d84189830905be0b743cd87a50f5e0ff45f98bcf178a2fbc5f688eb16e2235c0dc88fd0bba2e720e4c36906260c243d387ab0f5e0ff416f82dd0fb22f045e18b65098a072457d47d986de2f2c5e68b670392131457e47a785be0b745df836f17911e8633c82628f2b0b7c16e929d05370b7c16e836d06e22ef2131c20d0d460c5418983090eb21a2c6f18d7b1bd20a6c6ac82790f422e9469b826307fe1e5403947a1841a196418a831304f2227c14d8ba51776498c30f883917721da4157479587b62ed23c7c8a104ae0b3616695c88f1720ec92b89268c8b242c5f342e18082555a106c66f0cda37a43388d7b0cb2199c3c582e105ba32d4389804d0c8a024c9ed87eb045a08d44948d37056601041ed95490419191633786711af61c4c65a866d1bd21964333878b1bba109c3c788910f2a1fac6ea864516791e5638585552c4e13c2322c16b088e3764221806d05be54e426b864519fe27040b685611a311e3e21482df05ba247c494860d0f8e0acc382870d1baa0f44039815f07411e2e6ee80a51af631fc6f48cb5006625dc3ef87d7123e24a4915878b085225cc22387c70e1a37646ea80730e2636c41598b3d1a320f440b5856102ae07823c5c07b1ab11d0e3d88c9e8e2732d413b8d588bef17dc55346eb95060dac54746e384d61b660a983528daf225400d88750c021044209846b25d91b4e29b90c88d77138cb0f46b381120282358ce8d0e163a2234ec69d09211ab62f8969a8d2f05b45ae462d807218b2346c7631671191e2aa85491d7918be2e1841e8c5b1d9c9ab80ce8c431e9c2014617945a28bc3b18a2a8847016422a84228bef12f42598aa28beb11242eac5ed2b2516ee36d86df0bc916de93b82c5280103a622680e88a6b169c2f4452d8482065a292c1692af60582290cb8717121db45c54241848204ba28cc7152d2d145e1de8c1c8a2b145428b8b930a422e6228bc5190a2e2e5228acb5916ae14545af4225844a5b02274c34b2986520a264c6f110b223f485482792865128e01a82d789024f9a090c12105ae424425187d10992251c1a9928122e604ec7da9029006a02c4085848101921fc491483ed1e61132603982d721220484264917312f245ba264ce7f09461f4426496011f69132603984c9089a45ba264c04709460484208841308ca172cb62916e894701cc16b9091024227aa24ec16d11ce58ca16bc2d722e6048479888d30fa249e403942d780e613ac0d08121093a1f44227916f094636b40868db308c619642b182690e6e1c2c5078115249e4bf416b917921ca39fc2f6803b1265128e09092b0893b3cc40bb854d024243f43f287e9253627544bb92371cfe3ed4a6c89e3205110663008440879b224c24681ac824301cc1e6812103420282090c4191f6a011c91e81211b59125622684738ade23b2090c4191f6a011c1e68e7f006604848b980750fba497c23987d125ee2612239c12122e60f3473f803300ea1f7492f84191f6a42442278db50aca40a4233847191da09a2233c5550e1613d220cd091079a39fc019812122e6042cb00876709021f443ed916f089e15949578461019219640589029283223b49b38dad04d217acabf43f78e1649221e6c07322de026c848810d1e62013493a93650d9a11dc09091731aea35cc97e9329079a121c97683f7274e1f421fbc4871e6201b46ba8d7309c24f4c893829d04d645e41458d6901aa2c2a1e6cdad21220434226804d0d9a04848b98115092204749d6846b0e721f4420d88750b9645e4230856304d20ec6385865b169104860908072872309ac6b4433989ae01b40ad8c3109161884283955d0abe1bdc96e4121824239fc04d8f3121220ce41a4c8d30fa10d0e0bb937f23925af2090d16f00e601c40508f3112423ed409087d10c3a40a426e813f2b4a5b349e2412180e601c422693830cb224847da80a10ad600cc6ba8d73068640a408580b1224e0484a0c8dac824301d497487db0b1a4abc090434389ae15ac09f9409031a)))) (q (q (ReplayFast.packedGroup 6 0x44c02084ed18fd13160898c7f00820b7c17184c502d6547c639809f13d6568409b945a898b044c63f8041098a13b66d98c7a898b044c63f84c5082231a4026804718da006c641804105be0b8c04f8c7318f6041c276844d275a2044230841d190a1ffc2958531287a04dc63744c58226320c63f804108ee131404f8c6918e6547c63d844d08c2151c0268c73021a06b4408880f13a248ac492809089db01340208107246e4eb42a39375190913160898c7f0082119418b86a9087236cc18a869b0922011ca27440585d22ca2089c1132cce0c5418b805a8227101402084c509da095c12d81131b6635646ea8d3700e65944b258ce52cfa33fa089c40506260c2418b809d00fe32d468c8dd52362594467f8197022604340b68ac689db1014021831306120c5c933809d196a34646ea96512c9613ba262c40500861a8c34d82df05ba13ac26292671ad202746ac853900e613b4b2b95c90e720b2c5fe45399a3232d41898309062e051c0ac84ef99fe065c672811302da4b4a276cd371ad2010c276923d1bb913b603984eb0d461a6c16f82dd0c0a1c5439c8c0918020d441748cff02823392262c4eb080a1a8c34d8313062e095c12d825f0e72131404e807f00e632d468c8ddd23621c5467f81970d2d131635184eb0d361ce402082df05ba36cc6ac80731a6e377438a8a83151e0ba41a88ce529b233fa202c0410d461a6c16e8099264a44fc94183b127ca36cc6ee87391baa339403994b71a6d0ec604c88a084c7098c97e8d2e84c7098c6bd42e1988a319462642639aee0b84b5f887504c50b866bb831503ee0c24123844d00821a8c34d8309062e11846db85630aca360403183a71a22046c2f485e7021a16942e08d850e620ec46c442cd8b4a178a131cd891aa2329c277804d0892468a020c2e104c632d40208d371ab20a8e9849225262908362bf8976808301041708263196a101463f8033098a083418a83131ab20a8c1458a5700920b32262c44904b237742ea8d58880b0104343804100861e3c69b8cb505c21124b33804b236a3562170c20d1bc6098e343804083931534677405f89961102020c20d00823624653805f047231e44bb87d724564c546a8405f8082329c026820d1b12017c6c285ed08921964277809327be1f9202fc67b03910106020805e81e725dc911924480831314189820d0392196435185d10b961a0c33d87590082334c6649275199a17b4634803312ee24cc3ef89290e8608d4a3e87690ef62fc2020c3130d4608340e486830eb219ec26283150542196418483170082349470480f3191a25dc3eb922b0fbe247c277826317d22cf43e3844702d61012079c5cb24e9017e0e4868300bd01060268281099215f415982350081017e26281c9041a196434d830900be03cc666867b199217b41708c69006601d43ef891f0c1616341d385e485c30c5418982a109de0b846648cd30d461a6c189830907fe1ccc2768caa81e70834b3980f285c35904157c1530537026c1a940f3898a0c54189820d0542072432c867b0afa0acc15882350b2a01060c187e50fd64a6c25888c112ee01046a78d4718ea0f8cad6847b1a1a34fc3ba856b013629ba020c0410bda11ec14d8c9101e60b8214dc7692abd01067038c8707b601046d682612b91017e14d81c9062608342628315054213bc33d83130d4608343ac86590afa0acc15883d1046a17740c187e5253612c429c845f00be381c6a79245055e59ea2eec659056208342cad2fd1a9915f602683130d461d6418a8309062e20ec41c84b12456060c59e80931a4a38240b58429088e1f1c202cdfd29b637c214dc1c906261a8c1068759062a0a8432c8309199a0a6c1e8840509de15f404d82b318d2492c41d457d99a629dc39f89eb19890a6e669820d039219ec18986a30eb2131418a82a10d4e0a6c226841b083e008c277860300be039c29596be80bf15f402f8b2116361dd458e457d97762ed43ba8bb6853708340e4867b0626131418a82a1062e016c27787430f62599c11a829a8a73017c4fc453784da295a277d6731b12591465344ed87b61c3461544c5a5fa1312264c28108924f6a262c3150612091a25dc4391271072618a81c906124bf412343b58afa22944428594839335ec0e482350f6234da0e4c1c91af50abe2c682e0853709b45d242638be217b46b541c984c61d84106865905be0b746f187a11bba17b40e483d105360abc0d083b5097601cc5ff83a11baa1e343ce860d115a131419484c917a22f34623942289930ca41d483e910e221b495a88fd11d626644cd8bf12a2a50a2262c2df05ba26444c98bbd17862f1ca8a833528462404a1444bb85be0b745b2836b16cd0ed66ee86a30d3612ec03987950e7205440aa83b48977054c0a783b598fe339401c8932855f072468c83d900e60f441068de304c6196416f82dd09760e8439487a31baa155c5b5429b83920f441068de304c6196416f82dd0e0a0a6c03983a1055e0ed425dc4c502be12ea262cd190d360c2435483171baa12ec0ac8ce5022e12440848481160112ee63f926b19690ed634d86a917fe054c485814f1baa31fc67284812c022f7c2b38dd8855f07243d08ddd055e1a8c189820d04c6151c1e887050f6a1d7c16f82dd053601cc1d0869b06121aa418b84bb098a242c08b83b50a7212b2262c29b00e6) (q (ReplayFast.packedGroup 6 0x4952013c4d909b64bb42078489086a10ec3fa85bf0b16009c20f45c58b8a55822cec04925e616ac2ce841706c31fd41b047278e4e19e43144837861e0c2c0ce48239046303c3b18c0c90471dbc3b48c20902b3094608877b18450e1e023848b070d200e0ac94c6865f0cbc95447d9899a1c2c9af478b8f160ac23dac31925791ec60a3965a8f571bdc4c7418587660d640c281c310b908ee1e0819c843b0874153823a8f4f133422293f48f43135ca7f4229845209a23ced2790fa11e560a48793813a0d4a3c7c14906a51e3604e92788eeb0264853475f89c604c23a7c4e32bf51d0e92288ad116e48ac3f0941324a91cd6266949a8ddb051426e898321f60672369c0b927891b0e11a866a8d6f1b5c92346a790fa104a351c1471ad118ce90b80fc8bef052c9fc44df889e137c22045c78fae505202cc0590b8e107a2c3c58725fa3fda2c3c5870c6640142fb90070cce17e47ff84511ffa48e42e0841f13de016414c464bacfe227a2fbc633200a161c7fd93290bee38d2319c5871ff618cc71a82351ffe4d942c38ffb0c963ff42268edf0cd6401c2e096c48d3713344d0870b0a961a5e9f988b28c973ff42c38ffb19f233dc76f864b200e19ae32e94d68c97113c33786d70b824b3432646338c66401c2c380711ffe1916050924e8c67161c7fd85f792ee1f7c3e2889f1ff117962f890348b0f161c7ff45dd8bf219ac44e45d5a4e659841a945878b0e3ff22cac48916ed161e3438edf0b2a401c97e85868b2b113467c8cf7052e170436b889510ea19344f7865100461b4c32545879fee0a8c7fc44ef80361072072c715293502f605e80e48977285451482ad143d0bb635c837105d912de36191c2887311dcb5c40e1a4e655441a940dd81ba038417b8166881b113423043a787f62712189c0b122e10b7e32d8b4a841f17b422484b683bf090c10741bb851604be01d88dc81d3098c089812f01d206ec4d9803319b6517469981130082327c16f82e3089a36cc230809f0a8e343403a81070fae1f749b8922b245227546a29377035a592467d41bb84c604bc0748047022601044d9923d124210440dd8d47193e34fc23b809f1a1a25dc48e87dd1a8a497c22793bf08c2158c6a741bb80820c5418b8db309761192074c12f04c6010435386a30d360c54184831705be0b8c0ef809f0dce524c6d98e8f08ca56841d3856b00b610e407489390b4a10340238731062604d40dd813686271a6c18483a70d460c4c17d96bf09de01042fb8a210902074461f8cf483bf04bc13181df022513be6f58cbd19d2187468144c58e165a5a0efc3170626077c0ce8309023613bc08684c512ee155c3ee89d524be06b42c384770822011c2408c9502ee33aa2c3c2df05c646dc27984cb09a604dc68244c58b0e165449084c48b2b32544698cea8b0f0434b5f83170612046c189819d098a59942c38d05198a05b49d284a715d9161e4698c990aff32bc4f144ef862e0c4c0ce8c9b1a4213bc68f89212cca335c30e8cf689df0b7417184cd2c02152466b80472a3a03820efc0410d360c2418b844f1b6e11842a3856302360e9c2778d13195a04340ef8dbe89df1a6c18483a70a8e00ec18a831306120c5c2778c9b1a3e34b4026857f19ee134ca4d944b0e16335cb158d228aff326c16f82e309c604dc03a816b0a621f5c43a922b0b0e34a2277c5470076010416f82e3021a13bc65e8cd312ee0b1c3ee89d524be06b40b5857d09ea526cada8c988afb1df43bd8b4689df04342a3807103be04342a3850f09de05ac29881ad10ea203c6f8922b228513be6fa80410d46594c08f816d15e62b1c57884bd02c61ddc575962b28ce2bd20efc04d0a1e010416f82e312ee1f6c3ee874113aa03f40d6822d02d605b42f4858d0b4a341cb4b870b2c8e342a097c26309de044c0ef8cb5136634dc0978ddd1ab20a8c6f18f471b7504be69b96851bb200ccb1d8dd500e21a8c34d82df05ba0b8c30280750fae48aca13816b025e5a0c09c80730e72339438a82e904e230020efc1df04c514ae3a6881483bf13bc08980410d461a6c65a8cff006626cc69b81df00ea1f5c91588e71bb214ac6ac931503d61b146f1827527da17e412e895f0e6a23ea295c1130066375403a87df10ce26cc351869b1bba14ac03987390e2a15f41e8837506a235622bec07300e20b7c16e827117f914ae089803300ea1f7492f84d305be0b7417183f30a563394023814f0742038c29cc70513c114ae08984a3806601d43ed92af05a702c425141df936634dc026811300660c2418b82dd05c6517c672861d016237642b080750fae1f6c9159229255e53b40b582d307e6055c0ef42d385ba0b8ca2f8ce500e60ba416944ef822601c40518d19196a13bc026852b19fe14e4425922b24524ddc4908ce48a73346467f816d009a01c40208dd502c625dc26987d70fba36ec91588e724be58ac04793a31bb2377413a84491b32378c3a78de88a5732d40268d1900820c4c18b852b02d606744bb87d72456023c04882751b7611246f188750b82593a295c04d05be0b8c09b84e312ee0cec6ec44ef996a34641898317236233fc0cb84ed82da284a262ccbd1a3e234c6f544bb80b612ea089c11318fe010418a831306120c5c63484c51b6e24846428c6d09da027c639819d21fa547cb3287e518e21ffc26a92a089db) (ReplayFast.packedGroup 6 0x3b322eed2731ad204ec05440c3809a030a29cc5391e8e43fa29cc5f91e8e3a6c3338539177a1774397917d0c4608d45dd4bbd9e8e3a6c03985390cce00dc2fc88fb0b4a4fc43828fd1228a0ba4a778ba720851cd60f582770d8914e67a38e9b239650543ee925f0cce00dc2fc85a50e6a410c26985388e6b17e433388fb0e0a472c74d8931239a292439a4bbb8b1a23bc8a24bb980b219421b5ca5914b60dac52e4bb7829e352a5ccc70f173114e63118539081d2ed6387952907ba05acb108374976710c42914bb18926148a4cac04d13292ebe01c8f9c974305b45d0913c83931f7492f89d50fae21e40bb8447039246da3fec811101e1ffc91587fc975b00243f144a582120c4a1fec30d07f9072625281c8803301ac00c4bab88fe59d25d4c4d328891f0e035803d03d60d4403480b10f8528a62458a28974f1374209840f003e140c9e242e3807600e47cf42dd85c60b7418b83092c7d2e964ea96bc919300dc061437b82ee0dea424c8c91091030e11a94a30f9e030c3f34a7d883229f2061c0c300c12e761f18559035d02169ae95e501092e1e0238b869733155427a4b95ac5a1d9a3a4c7530e9215d248ac06f12292e2e3f9881b122519467498650950f01bc9d584408b430f6454341f380de02e415280e90092095417b8b8b03e61684a184b938ae628924bdc70d12f52e2eaa788ff2a352e2624583872b8d2e1e47f841096ef134c96c4b73827a0d740994b7189064c8a5b7c01f28dd17f62fe8da096cf0d3ca9b40f7a96204fc07b4a558ada04fc26e94090a12221c52a4b6589c6573a5afc4dd027e4f142844b5d8da212425abc34f286d2ca627e88fa81ef5aac2b0818d286a03dc9424b1d82762c0604c835295ff09dc8704afd9f76470257dc277204914ae20c852a8f871f0c21894ac931f054ca634913807a0ba44c782e912251efe0a9963c8d9f1b3ca3f46e38dc649ca034c0b100d207ac1a887bf1002262a11ec16d06a208f257ac13b26852bce12d81591ad10bd6a5382f48833115c20c4aed891a532221cc4392c252bae76d81411de1065e191831d032e25c2572c7ff24ae08f2562c45709ae25a4036941702b61214a024ab985d22b3cb1c89fa956f0f64ab64ab594fe018c1ee81209567230c9734aad81ee04da551c5f115252a86243954f25d92a660788d68952b004cb014a938e2a010c9b2841308ee1634965961295231ec40a3966c951f11dcb094a8d828202e49134a8b84f24f2a544c389059d2a0e174848115052a1617480ca950704240654a81807a23da53dca7b23fd29fe1ec8daa94fb115ca2a925b088129ee0b5816d27fe416a53bc0ad27f10dfe271837f0ebd29be2f88a6e825709dc0954a75829202fca05424b891216a4a3f412b86a213540bf93510fca1ffc92b824b025510be00b842f2c22080a125c013049529ce1e592eb054129c638a890a886750e421946798cf24caa537d53d2cc529ae4468a69a55e032a52ac71b278a120c01689e70d564bb42de46dd8dbe1b72529c25b28c5294626c84832929293626b94029497183cb348204919f0a8c841464b8146285a16dc279046a192a16cc1392a21069e16c82db0f7906960bf84470fc5068e0d281a703462b62104c6cd119d03e60ad940100da1374078c0b9007e4e3c09890fb033a20dc07880f9269e082406d4a49a39615248e645978ed21dbc56040cf8bda19742cb40cb819e000c06541c5828a137405c93c521f6260c93b803f1e92142429981c5147f20dc9a3819c9453571c397939694430f24b46835e93c31c6c28448df81d24bb43fa84830a0d0eae1d5878b86621e2a38bc3710e2d1f2618790b88e2f1ae417687c90e2d1b960a3963c866b1abc19a88df0dc9276e37783a906b114b61e080f10a5927664ec828104f23c924eccf35051644aa4ccc9cf01f6150248bc43b122d221e0ab8886843b0cc410e43a78cea0e9a3d0c55f0f410b3633d82cc8ee71dcc4cc49c98072567a4e0c44f24d10afe22896b4844b0afc112405988aa01624dec3c32ae5030e40e80c280bb000402e49b388aa56ba4d6d263297d266e01c957e9333196462444a18abe1282200c03713910dee0bf8586867b0cf41de837b0801265e1df95d2853f0f3c14f42ed86520bb24cac1770fc5264e3ff92572b81089e11385c893231b44180498f802607fa4b9c075245a060a4a9c153299d1dc6009800b245248ac3b8441989c21062196d2932a1a0cb219bc30f066d24e618b830902311a6634c960a8f0304f40c694348ee305b4a76476d89a6526a3b5c76d0ee230643b58c148ee31dc43c08c228edb306c60f876d1825249622384cd12a5242e9b2927508ee1634aba84f691fb1974935433b86761d9a475d5a30f8d237e95b88d88f171df415683e687ff03ecafb43458be21e2a160c34505820ffa46cc3ab07cd235e19e838d07f9231626b85089157316ca1048a78a120472196c32d2a11229622f84ac913b0cf41c683fe8d1f236ca97422b8c9a08ac329459783060a0422493a080f709dc03d85f1000a000493292252945164e2c9868f0b2d2166adc889e904721648b448159046205244dc6812925225e2f88932910f15b4a7a4885a69a19e4a2493ea910748ac2f6884f001a495242ec4352b49216613b926c90af1fd4a9a48398dc21b7c20d458b8cf6103226dc075245a))) (q (ReplayFast.packedGroup 6 0x293a3a1c14126662a62040c35b002247e453a92fd239e37746ef808102aa15b401392750e864d92040d1eb221a00dc11a804324ea4d942c686510a923d7c8fb8447009a060c3f287e70fd2206c3a088990102018417280ff096a042c6778fe102fe576c829435b80224bf4755910d12ee3d7c39a9154868b09dc1a242f9a94a4b620c5c18b06b604f2055c4b3168d025e0bb952a802329d4055809724ea4d9417c8651002205542418883111e19ac6f38de30f0647ea447d2fd045a08d4ae591111a6e1e0a441ccb91ec632d43c1c56d004e27849764011a4ea163497e888f099a0044223804d124a455c44188ad2489004678980111ec10be69b2804305f2248408a80a906a64f0427f81990f06131c26189f285f34d9432885731492152417c80a929b2131a17cd36508ee49d42c692fd167601349d382f894934bf4447d10923da08d43358f5a812f02ac4c680968f770f649514291899a152438a84f0812f02ac53a82910f7643fc125823523a636ec6de8f4f111e013433591d114aa451482185f103d609dc04b47bba39645147a7804d12490a460558a7505222484857804326ca11dc7e8897d097a410a148d1cb05223d3a25ec0a927810be617c90be8023111400843bb806e041c8db8891111a2084957930085f3133422292451166497c00891b720e5004632e8235006e10bc00840aba5fa02aa06fc4cd207902ae05580df14ea0eec63f8e611d5e320411a84bd1d4e24840138e2d110e042c039827305d2029417c44bd990231fc2668549097a3ab443a8455112a170436b84931c32012c923864d088e09d439e96b6897b1974a6b8e18877702ac06f8a7512ee1f5c91583bb124212f455389770fb61d047b0910f1fc6013411a810b01f912f6052865d0306298c7b184bd04e50eee4bb87d700ca02943dd83bb15851eee9158a4903063d6a055c0df14ea1eec0558e611c9a08d42a8810d149e15cc552c921022a2a7e13689f6949f2814527922129891eee0558aa512422a7c3dd8aa7912a1944b5347bb85c601d43ef891f022a1eec85f858d0aa204342078a0509fe27c254fc65d153d2a960558573077625dc3eb8aa50fba497c88790bf23da154408690ad1556181c8dc4aa580ca19745248aab0aa242ea524c65d0bda24aca8a47bba48a2da485f40dfa5fa037a25ec56d02ae0fd4394959703ca1eec1a6c34d0231037e25e8a75154a24840238e9b21fe472c5248977099a1f7c3ee882124be4b64039814f25c208d404091b905ca03fc99a80de954b3a6c01989770fb61d0487f8fd1046a042c030804d1e9d089e2ef82270bd100469228f43002222c237ec2470bcd12f653a80ab215e12f42d586fd124215cc2a88aab1552181c8e584cd1d36281e019949a8dfb045437e85730aa2043450246fd8b56012420b8551021a282c5028a0709fa181c50744bd94ea42bc05584bd0a9a13ac2b99584898f06643c18a3c897b12f449091ca897b02ac08a91cb215e3f440848a0b097a131c3038a0f0a0627c2263c6fd215d12f60558a75215e3f4408a8aa5081e16345ae84bd0bb615440848a0513ea1eb415689fe897b131c7e88109097a2832263caa7098e2802552c115154a12fc50546fd9d3643fc37e91b896bb3abc860911116ba3f925b4cead221e3f8c5aec10723710a4622384cd21fe451449285f103d609dc006829096773c4c7698b3b007a2244aa38f24967746dc77f4ac39ec2111c03d91569567176c25648fd9676131c62c45c593ce1712454c16d115d1d0e28484830e364bb2328c5c108aa5b0c43a46398b36047410443bb8b82115443a805910725afc36b8650843f4bf488d4057912a015c43a40538cba17b414084490e8623f492a847b243a539431c821f292e014c1dd88a894eb47c48c592fd22162acc53a91f295672acc8e64ac196ee2af625c84f6819b033455dd39909ed29d632e8a749567376c6ec85c108aa1b5c5dc4a9f84da298a54ec73925124b42312c2a501d2096497985af16e2189253cd62b291a2d324c5c5ad0c4520162d7929680bb00dc02e475788924e8a37ec1071fa1108624985b30841080610087570dfa110231dc277185101a613c863a80bb0ba426a806906a2262c402805d100129d616d91528c7717cc31d889e918708d4a6b48658be60a2c55993088fdb09dc8b24789a6ae2a1231dc8c30c751deea0a92612bc11c0ea3587ed288512a63c484a90a4504f609e813283a314140e8850a8a5b1c0c432928a878b55941e244d989b229d20dfc1bf0a590cd63bd833484131b8410447138e2603a2510c3671441220e033888281bb011406e432d86de0cb2107c067041d06560378194932f0c8418e82990db9067e0ed819f03c103465b780d116b924be0e681d90a1108ae4cb822a8f070decaef8efe8eef29e43bb877d0f062b023bbca9d0eee2a7a320c641125d1e166cd95bb2d221e145614a79957a2aec3bd8a9a942b28545c78b6d054e2e0250aca1505560aa45b44a1596c60ab45be43c591d20f149454773854e28522cbd2f10b2e5a4c54e465381724ccc09a4539a47e14e21b6c36d06e20dbc61b436d985e0db461a422b84560a6432946ebacd61bac1b6837114f10f2e1e783cb0ca50b8662282e118861dcc3bb8c4a8a734ca429c47038e0630725ddc8e9078a307202ec821255e0172333c12105d2) (q (ReplayFast.packedGroup 6 0x277c34c932e982342bc4a38e9a973f59bc5cf4bff82da4082210d5fd084114a626e8bfe884318dc2108528981b1204b094c0185d2134c066c0b101992ffe0a4850897e705b40d64a6b89020ba40848a6a975f00ec5d74bf1a61245ecb31406ba0924414035914a97df0ba4269803d016212040664a75a22606ec8ad4287a0ee06ec844412fa82a1f7c3e2891f0fae17c40f5812f286e367c307828714e92fb6706828b1c71253e931894e97d7011c919452388aa21d42e0852311292f9e2c1927497cb17c43e34be3931e02a4a654be18e0a554a5efc23529aa39d25eec23527b5108e152860504da0a7452b88df08462f5471046b5823a1244301846d088107be92192910d6a2a2ca9881ef076916f633680548b73166c2de43b5876a16e2029c05312ed2f6e2e086d70cda205c02a4afd80da2bf25ebc10d17ad205e22b881691c7012c4714bd982d604ca5ebc10b1f292f5616d8e1295cb186c605412386a205b457287e527c6002c004812304a129363878ae08a47012c29148178e9a19b432644a182aa205c8e0856109ae01b422b89690f5629342504bd3a3fa457482c91151b5a52bc7f448078be2201a526c06d282e17fc22a81552382158440b8e950f56126452646f5815204544fe40e1808648f4036845309ae110497e892124ea4d94070859b0152180c0aa85610dea229a2d8c4e70b61008e44a88750036008c37084111f7619424efc15713bd2f0e5e1941497a303a414b4801969a19f427e8bb8884b02c401e82e907da1094400491992321f0a5e7c0bb0b612f360b693e313261f92200c401265a5862367c30109121b3a1f5c3eb01952f2eb2f905a979305b49b093a2978f00dc01a8fa2978b00dc01a8fa0961b0ba4586491986a224625e1d2352c311edeabb88ac8f1325dc08387888e971d2c3db4bc1a47a2d3400e96b0977f0634ac045e38546451a2f0c5e125fe178a5ded69508392ee62d28b4d11f6363441c93e886f70deca13480789a6201a2e2d2732d5e09aa2d8d4610b62123c2e288fe8d8f1b1c4874bad8b96104a5c0c10d02163e224f4c75b093e139409849e593d24b144f24b7d854644ba291c493245621e4049852304ea556259dc2a31f4d29d63888a74900b4a6c3ff8beb00e910d60b68434837717cc0dd434190722cea071c047121e0d0440280e28d3b043434e4b3b8b5a2cea2f4cb4d0b4a5a542f4452d983a1c0429648cba442232a5b8c4e3244d02ee24380ba96df4ccc9874b6da1ba48fc8b14b698e0e4c0a5aec0990db12cee9a58a8695870b0c3144ac188ee40ea534ca69105d0176a1c805c85eb007c209429785ea115441c829685eb19c422b88750b8220e424d84990dae19344f7875324224bb42f140bd96e602fc2d8825509c6062c05e9318852f19c414b82f4900f201c96c4aaba7ee4e649b94aa9a4ea166c9b2806d10ea194420c820894d729acb09485189c62a32035c4d30be601acb0c87c52872214254cc8f9101d1a4694987110e0e1a42403c351100d29d638394fb0816102434849b39366573a536cbf516fa01fc53643bd877a0f04a794a6389c6549a52ac15709ae205c2b0845712d2537a524c5b1164527864a5843105f11a5e38a86972069266e029807491fb025446fc277050239ea211ce69050238420f8c4230eb607c2034c73f00d11d0e24c849b2365014e3ef80530fad17be1408277229902ae47e84b50155149e385876713361f7421895aa8a1b09dcaa544c79b3e22b494843f184ee0a048af43ef851639b2192c3f107de0c9221ac12500062eb21dcd26f082d09862698ac0843702c4a7441dd816246b2077c06d0e85015602a80112319015607781dd002229d402a90951e6a1544054810d06a6052424e902c80ab0774077801114ea35f46bc909523123cd42a6805500e615cc548902d03322e842634055888e15342668b9b00aa22242f691a680ab05dc2668b9b1112224c9158879234e12349b694bd012a149c2f781af00aa50cc1dc821a83bb03bc008806314ea10d40ee8f3504c2111c02690e9225614348c7917d0c5f19449b2450d93b2468a0eec1dd024110d679a8d690bba05341fcd02d0c3a3ee20eecd7f01d249d49b2917d0b1a11dc366859b0ca2463c2f681dd231215b40aa802713c2237a0eec71525960a42088c47701bd03be0778a750022425474183f912ed03be00880ef00c629d4741803302224624394856d0a1a11dc245958b1f7240b40edc10b01624d6a088ce8300660fd46bf80e92c023ee40a78f35014a01340d2902d01724c848be89770fae48aca13816b03b604c4088810f086a4df431740ef8022018c53a8a5501de07721fcc7d7245643f479a41dd9d0642544bb87dd13aa3cd40bb96bd12423ee2077ce8312ee1f5c915856d1d063cd40528a49284e40b40b58961027e51040ee81e107f203ba52ace8302424624527c4cd0a920be2029c929118248ac02947b594ba1ed45234a4991ce212a4cac551132926ce87d925d28a1265622384d50ffa22ba18bc317062a513a447c27722d1220e22386928f072a8482440f582920d74a9c93f9074203d411d469d82163e4a349c033132912f6349869c86b7248408a42f58dae26ca040d0fb05e900460088a7506b6020497e910d217a010c11a85510f0624849b28fe108ee25f425e90528f0742f408685730152) (ReplayFast.packedGroup 6 0x48e315829d08ee0da4180826b1886048c14083d90d862e7c5868f7e8247048c80b8bf11ef1048e09193a51f7d048e22485ed02462c347d34c43984a04341408b0a987f3e6c9d2900c986b01fc586453da6ca010c2098c1324f214f2615c043034230ac054927727822fec61786c32652306a617d02d2cbe3ee2615c24b008606845298073185e5aec0a494e12782045418082bb186a30dc6158faa986f0424a3c4c358342045486c8c2b821a30aa617d3fb124211245fd8c1b18420a2caa587c50fd62fa2536c149034204245668a6d2a8a57c25cfc369034205b45cf868f14d930b60bb905098570a2c5664c27853a276408a89f8984b3e64b2f900a98433eacb2f901c961b04245864c1b9fc2597c8294bfb9f3e597c807435ba5fa0d6a5eac0a11f490d6e1ad8e6317aa386a5eec44d2daa107a5eac449009a46d473a48658e8208b407e435ba5fa0d6a400c5692be90d6e43281dd100206841ad80a1178f19ec7d284690b4a2d3427e8d8c900306841ad80a1021a2a921adc35b178e200470b4bc786b62f1c400c44d2832044c4004bc78d022bc66db8a6991a63a7a1adc1a10c5629a470f810d12f2387470b844d0d0e54fc711865b0e7e0d6c5dc4a6992f229a42268687107206844908113004e0454469810d089a11842a3953f08923ae475e865b178e2bc40b68e3f17a61d6c098850102962d2438687d097a7113420e841b0156006ca7b4bc782d62f169b0920e977325241008b4a955b1a24a344a6992f2397c74f90fd0fca495c9848e7092f31a1c6db494787922ab2442c55d1189189e31391c690cb4bf470c87ab9cc21c7e1518e728cd711248da42dfaa4a01ca15ec2e914d24c220eec021057a0b7c0ee8f010cd6425c99492fd218a1b0c83a466b805e3e446789075013a010c20992730b1a421c12d8bf12149077601082bd05be19ac0ee94cd197a026c02184130822166c08e82090b963d420eed2fd299a010cb508daf03ba026c0218413082253342d4849108d6172c994871e8b9711346d985cb08351c7e8bf86c323ad07768758fa122260774808466b80420af416f84591ea24ca4343917719e21164a66804316ba104458e86e708ee2f4c335871f1fda3f9c7d6865b10c91c7e8ea91a5208a52bc8a3466b978a3e8488990110216306a16fcf5b21760b7c8c4866b131a4422335c1830fca495c44f915085bf02649408fdd076244245ae927500e645442c68bf0857b008470d8e4f057a1c7c16f8e850cd658ac759471f9d4e11343158e2f05be3a14140866b1d6619ec95884610aca15bc0ea8eb11d6e042c39f865f163e53e45a5466b8d864bf473142dfadae3a9a15ece9d0043008416f866b12420af2381c55d24821eac46242bd8e3e1c0c15e8ef9089a54fc784865f25fa3bd416d8ef6857b1c7c3818449089a54fc99492fd110a0af4140894721a241e4026865f17b9251e14085ed0cba1b0c83b907d009a56a215ec06321364264026873f0cb617b415e907e910b49d42cd93650906092c97e8c132652113441c953f00da15746db8c1500824bb442b86f70e02057c03f82490d9e2ff46d681210d8641ba38fc7031dfe4254054804d030649dc3f38f8f0e8200d4085898d00c208d4839470388b21c0c77f4459889a1a1c22c4703808624844c6927514a63e3c839858d00e62fc4842466b85be19ac77e932925fa424c85a86c320e11bee6db8041089e01b426b84410aba25a49b292750906175c97684ad0df627b407d94da8a7b14f4a8b84690bae12b2335c2df215e1846343809d08d214f69b284ff06a50b7e7268e0f1c960b7c29e8e5301424ac229ece4d1c961134a9f8e571c1e0b7c724865f050217b4050804d0a790b7e726844d2a7e395c639862b0d0e36dc2308e510a8e1c0c39f8587124220040378e25022a394c100810b05bd14f693c92f50e7e3942010c021262e4ca429e9283124226349b29275184205542c6898d009a1c7c14081830fca1fac3f384b1125223043a088a70cba19ac308847b110a0acc11a856d0ed24442453cfe1221a2f1ca69488583061f94258865d0cd6184411a87051a7634dc01385088e3f120c94189470c5603a47dc8d7f231a038408592ed23161c7c2b684fd03b2075434580630cb61cfc5a48b3116961a542be471fa506462c6bf8027231a05543158885114e1a2c03192c52b3914f67a79283131a45f48e786c321fd0086010856b12f21c7c33d94191b6e524c21b844d0b4a23ec20785031d020a0429e4979804215ac70b844d12f24bf4230809f1c2219645ea8e148e3f00842b592fd0e3e11344bc88ed08c2027c1f7d41d0c560a7413688c305020fba461cbf70986130458584b717f51c7e97e88c3013e1c7a461c56b08d21a1c38fcea11cbe1b0c74040219902386463f8e9b25fa3984612923d169a16940108483091248bc355871f1772196433e88c31d05309675585ed25fa398402684491ce60a2c92989269847414ca17915498433cd47af865d183f3c4c16d8f24910b05544c680271ad2221c135453d8c563a7c63e8c7b110a3a9432f873f0a9e30b214fc29f0a79306e058937326aa0fb21a3c56109ae04fca53818d068d306604f8978982b114cb3b4c13889a313a1b1c3c906c6561a14fc29f0a75033e73380cf1c211a6639f8062831f157422784d729b614ec0c789ed139e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10be1ad8e870a9213342248e890bda3a04226847300c61ac432d873f17ba16cc31b88bb117a274444c887f09521f621f7c007085d033e1ad84491cb63994266854903061fa444c8e5f089a033c91e9419003615bc20e95f91761033e72d80cf0b662f72029c17b041e10842248565089e2704a0c805307de1e9c01d81bb0bc6018c9e8913091f34f4403147a788921e9c140820c8f4f159422794190066118432c89c121de3f2403143ef80a6113c2b284610cb250643d383ef0d860b6c73c43ef8aca113c4e0941908c20fbc74047a7889e159423086592832270472d8e671cd6060c38587e509624a4472c40538aca113ca0c835b00a61e0c2f1c2350bc51e0e151912c8bc701342248281293e4f6a029d11521d6350469e8052841f083c15280e902f6027c21085e3008e1e9c3438db3247a104c74786e70822524c23b8547009a00cc47c890f27a247746e5877b034a1e0c6d6490f8892019c88291030bda1c2c32d84cd12564fd247ccdd323ca478426681a505f241345508268904f24f430445ad8b5a123c48747a7808e027c3438db3247a104c373858d23ae476c2f6865b27b9178e04f85e30d0e36cc74786e708ca10dc35387a70076209c7eb93d11fb5209e240960123ba47843fdc65b0a4d1e9e7ce96012205178e04f86871b66178c88046a78d0e2d3404587a711f5083e0bd86a72c560d6c04f8f4d008e1fc420986e70822163423b8e9f1d423a9410786088fe3027c3438e8e8d4f10840bd86a70d02027c2d28b4d0fc31b9c7d28d8d2bb21e9e08e825d08551a9e0bd835b013e019c3438db329263a3c3738ea10d4e120471546a78bda151c752870b0cb618ac74f873f13ca1e9a195d43f128e1502171d2b11cbd083e49e87d882f705ec7268b0d20e505ee224832b0e3e05ec0dd87f1225505ee38f87fb06560b8cb158047054a03a4224882707e6053c02682a31ab635748aa8d5712ee1f7c3eb87e1123e48acad68be9012205ac0bd901d0d4e573a0bdc4d302f6083c4ac890912c60b0c9438954904f00ec2248073282a1f7c3eb87db0fba247c3e2922b0e82497c9848be904ea455438a949d0d2219641168c428ff70cac21089728e3f1c7c195c2e31cc20cacb15910c865700cc5f842e385c641cc7c78e4d29724212171c7ab05c60cac7cf8fb90fe35a1c0c1432b8ece1f5c915832b2972060c895432b830643a2171c7ab05c60cac7cf4691809a018425f84c309f1098638a8260865750544cd87de85c71eac171842106561a44a5c87fb0fe2097433e84810b4a521c31491590e0a15545ca47fb8fe20da4a5c84811ab645546ab810b12ee0eccb0087db203a454c957938b26311fc624094150fb64abc08588a48d2310843d582e312e60cae1528449221234e469a8481009a042c03a862d0fae1f6c9158741255e2fa403080c9051a0a3c19580af104d0ece2f6848108920b4c26987f1255e1fec10792f911f22234205840907661a4427b499b8f8a4c247d5497385464542452ca8500e51086490842115020084452899b006625cc59d499b80663e145cf856b283211347ce48a588422a04010810b133622940508bc71549229633c810b0bce0484151856b02ae31144529130988b15ac02680390bda25dc3ef87db123e1d049578061188a4f7430786590e0a2174230499b80422a044cd4c25a836104a4cdc03912e625dc3eb922b262a4352452c67b0b4a50643978d8c88432a0401082e3114a108483990950216179a210c10b08420a8c2f3912a8cf3042c90f4421889243a469d8d391a6a34dc0c1899b0fd61fa488688c1113243fc2d28027247a2d345e0801f00364fa422986792216444430e873f0a9e197c80796cf08412a060108c250d0e578c6238a811f09311e34395e3022a0a94074810b188e0a8c90f8c49189654948404c4b8d0e578c8454c498546042c34395e31b6e18ac841844d2a7e422461f908e952b2a14b118a94988f042c6db862b1a1e41dc838844d004e54fc5e0907d20f230fe32d873f1771309661288a5914a3e7a612c02105c63094615952500e6013408594150fbe1f6c4108741255e01846228a9498574c7c86c4c2580420b8c15280e9184a226c61582e30bda30fc026810b054625dc3ef87db10421d049578061045a31149ee86590cb6572c0138a9500e6221c8ac4a95952a2202622c58d03fa103c23b80ca988701cc13895b1059e0fec8ac4c3f889206ec8a24c2b85464552612d10d17e317b4224959321b12e7e7cc8fa319ba33644cd4b0d889206ec8424a8185463e1a452c2a31f55226e1519084910300ecb0348378ad6226a365c4510a710bfe0a4807305fe51e2061c1dd01860d6a1fecd87077e0ff22f3c037009a08d44404123821a048c9d242ff86021b2c3689540824712e45e440c38342010c615932912420454308853d0186538413580f50dc21b7c18883210db6091c45285e681eb0524b2593650906010c209859b1242092c97694df06ba14a4a9b855d106e0bfc07a40c38342248408a861126ca11dc994862b053a048c5868a8101861b0c7bf40c385021124084803d127e1b0c0619022950305b490e93810fca1fcc54086c31f612c362248b0d202e01348da4b0d82da4e049d28fa68247092c9948921034204549b280430826163430881230c560a7423b8c25021a30fc140815f1599) (ReplayFast.packedGroup 6 0x101206cc10b006a12042f6844900ce134c16981bb0ff20ecc3e2930880a74bf41ad844900a604342ab83ed17921eac06c8c89190e3904023806f0172104c208859b10fa23fc4698bc51d7205ac227837281b31eac224835b00a604342ab8bc907da01340238113082610443f4844d107203643358653154238e2329c10d008e104c208844d1072166c47f85a91c7201bc43e86f701ce1c041388e6f0ca61c545f58b1681b3166c47f844d08ee16a471b871f00de21f472e86f701ce1c54380886904e2194c1e880d917f91fa672f866b1ce11c7e63b8aa11c6d0fb60268053021a1eac38f8019022a0d6c2ab84eb0892044c1f68e3109024eb475c89c11d82240473c828b01261f943f489d113aa13e43be92d692032704226868708c236cc5e98b350a5e51b408e820928ce5a5417082cb2901226627581690e6e29346d643ed8f560134029810d0e3e11343438461022620e400c811506b613ac44c857507da196c385894917a62d2424c86f728ce4bb420743ed809a0fb244cc35b00a6043402689c1275a39943358e768e3f014c1ad8ea11c5612040be93ad1d4a270474f43ed9cd619ac73e42f1a2ea09a2132d1cf228a201c82141cf821212042ab8a6b057a45520bed3bf1122247cad6401980320684035401982fa00640d081cf05e20a1a0e7c01903424ca4107417d9202006438f889926ba073c132813b010a01341f6817d089218ac14e89d901261f943f9890f0a922fda487cfdf05a6414238fc1a10e3e4ca400c49018342240400c81a1121e53c4143490f80320684992871e920324046788286920300640d09325041d0fb60d081dd00d701c4143401987da068444c807103ba13ac00c94cd0136010c36c8dad00d6263420993650b52124423585cb2306060c3f291051fae08d45c5406b87da226400c809b0db236b40218daf034201c40ee844919e2116403544c982a6096ca0f43ed8342226403881dd0032533404d817d00861b646d7841326ca163423b8c3b0bda112403384c92752261400a88911112223448f9229255e56b41f686b71f0513263e887150c1e22cc92f84f909ee155426990628033006497e862b02fa23e40d0889900e2077402684c9046a442c886892521b123e632c92c70021006697e8019114f013447c4019913202644508b5d003111ee2d4859b0d690dde24082d3273213e20bec899265205f2159c0ad15e905f644c96a102f90606b568715030105f60be81a11132143c1bb807302a6531c0c187e50fd612c492b892911820acc886889f22a90ace14085ed0cba11ec30694e505665094480874486ef22640d0807103ba060c3f284b124ae5ab41bb8db518450dde0c187e70e8201344c688a682fb2264b508899009a05f41bb898f11f343a4335912a86ef2d7444c417d889222640d0807103ba019c0be918d0bda4bf48c6807321d20ddc7dc88cf829a0e421bbc0370e2a120408582e90376032c26987f9205a219c0c6813b06ed05f644c83b100330264039804d034201c40ee8b1d250205f488691551fc20064829417d919e17b438a817c919f22b44589263255e233c984901d05a63eaa467cf9f05a6403a45ec5ed1a4d22ee34180629133068414341ef8cba07ba381c44f0e0517a6b1585e88f4f050c4d9478380922a72078c14101e11ade01a93e68cd300ec9e845e38dba1ada008c2a50021108636591ae857f0afc29c43618cd214e210ac48906c103c603780f0810304e404040d188de03420c7d32f031e277c37992dc84230844993821486570634271832a850f4bf4029417ba8762224446817b273507662738b72817b138c05e931883771c5427b8889111a213c0bdd2af002a0322029c20f0bc6014c210878303b205ec91e8047050e0a8cb008f8682f710840bd80530bc6083c3c181d90f4e11340dd80a110ff36cc23186830ae906ee3d38783089206ec143960121161334224844d0d0e06ec2308547054a03a441c941505f21f5c47385871f0e011c2098411154242023d3c8cf0f050a1e22482868f0741d483b878320f248f402396011f091e0e83b8549099a3434687804d00660be4b0081a520de3e142c38647808e104c55084108bc705ec22780530842112410785e317aa169491e8b4d0cf60a9400d804701d212f432381bb1f0e19e44679081083a12643954647a0d63e14a5993148bc710840bd8053041e191c2f146b180761b0c47c4647938211240ec81bb211611240dd803b27a2423a2f1c9c120ea41f483c85ed0cb61c2c983420f80a61124722804d236a391a0ecc2a3210d033e341846880a7083c0bd842100a6033c0ec84a98502112410641d982f610841078053019e112407481d916fa1e0c254844d08e6178cb15960103763e9a2f1c0630e7e0a8c217913089530a8c894442f889a11242f689770cb61f7c9ee88c10b1a18dc20985b32835076687590ed1a6213342a4804d00660694b00900b1f32011c2098411247a2a8487782f90241033e1ad80cf03b210bc91e8b4d0cf6006c02384a9089a107c20e85c3262617a42b7c30f048d12a61ad842f247a011c2f3810b1c5510be224842f089a11cc32384a9099a060c2f386c30fd212d476088992ba912a63618eb8885f1b0c75041d98c5610bc91e8b4d0cf6006c00e80471d021134958858b083a11cc10081d908d65a540318a7905c1)) (q (ReplayFast.packedGroup 6 0x169491e8b4d0e56006cb5943b380a60a8c17e82cf0d0e0a3c035810d0892234c30c89c126ea151c5e4901f204e40641ee837285fb0b3c343828f00d604340298449041e0ecc441836909de27049ba854705fa2f2480442fd841e25dc3eb922b0eae407c3349026859f0bf42e8428f80d6014c14782cf07561a1c6db82932a4a0fb415188d322350fb6469916285271a1c6db8921054a03a414985a5178e2d345d38489090618a4311934b058616ea1d5c3ab2a4a4554151910c8757014c0398c2b054619e48aa93f11f550b3e14782a501d2014c2e886870a8a0eac31383ed089e0b3c88a8d430b4a48f45a6872b003611ac20e9100859f01ac086805300660134224897706e61f5c3ed83d124561d045f4931500c209d486f822d04ba0b3a313c8d300d50fb698f8b6c8757151414785d10d0e01ac08684490546234c0dd84e326ea151c1d5915d0b4a48f412e801f0c522f140b5875f071604da1d5c28f0ba21a1c224806b0a8a014c15188d303764dd42a384e313820da415280e9021a00cc026801912ee0dcc5e287d70fb61f741e8816b02ea05c4915874124be573c5f48061022a09d4146822d046e0b3c1f6825d1aca359c8a58fb10fde120443884f9075624020ddc2a501d2358c8b1915b2c52169412e8faf295606ea2a2c28f0ba21a1c035810d00a600cc31388d30c6227049ba85452232151c86d90f707ba4c5499d81b28c631124b2c8b6c8c4f0a3c035810d00a60a8c46986190a8a457489d923d243e011c7d64545851e174434393750a8e113c271806b021a014c019804d00e20064224897706e62f143eb87db07a205ac915874114c62fa403088e904ea08b42a282cf0bd209c230cc7d122c6487c91e80471f5d174600c805300e2028c035810d0066013422489770fae1f6c615922b0e820a8c5f4806122aa454413a822d0cfa4edc1b9428f80d604340298019041e0a3c2e88687124236dc08a86190296220c6db9149089a2b74556865b22cd186601980750fae48ac87e8faf21ba17d690f87d08ba3181403880a3124204544fb931104e10a3e029806b041e00cc026844905fa0ecc1b4888309de2704271828f21b6438c4bb87e30fba05ac92f95cf277e12047cb428f85fa1a1c1d983690892014c035888309de4dd42a389c1021a00cc02682a512ee1f5c3ed87dd24561d044ea94bd00c208dc0d98449041a0a3c14689770fbe247c10783ed0cd2557c8a38769085d0fb66b78d7107d913be029806b041e0434019804d054a112453a90dd1ac2357c4bb83730cd21f8c3ed820d02ea05c43a0828d00c208dc1f6c7ef10e223621d9c2fd0d0e014c035820f0c0a0434019804d00e211241388075041a1f7c3eb87db04ea247c915874121fa018411682cf07a20dcc8ad913b138256c48b04373821a155c16342fd80a601ac107810d0066013403880190892028c106915117e209d42ab8977058e19a43ed83d122b21d0434292a700c10af69168756852736b44698fef0cf2446a145c4130822166c2d484bd092211bcac742538aae2f22114c6892a15083e14585f5000a543c4bb41dfa666039a0e7c44d1072103c20993e909f6007407340d9882218e420940d18ba2283422f8b4281271c54b16807480d701ac029c0932652014a049c053247e014cb15805301b21a041ad84eb01a204340268449039e077c714828b01261f9c3a080fd045a38ac2f4844d09de48f20efc019022a014c06c868108920d6c068810d0aae2f24275804d275a2f140b581df041e06ec3828818841f097415d8169159a2b741458bed0c6239dca1a88e915c5077e08a868109d604344f8816904ba06ec3828626839f11241ad810d0aae2f240268e371c4e396401a93ad0be60a2c7328bc50126138c0b587e50fe6495c43080ad0026094c09b41bb8aae0434026848110d213e41e88889111a48ac3a080932bae03f206cc053247e1eaa068c0530032034430c80d9247e41ca06cc05301a218640dd40d180a648fc107405380a600640688cf1005e0274939825b01b21a746d681cf11a61a1c22c8465089e47720e7c01903ba3e4c83c908b09020af206cc09d24e6096c2f680d911a6073c2ab868708ca2a4c22787d0839f027406c88d319e2030c343845908ca113c8ea40d9813a49cc12d802f19e200640ee80d920de3e2c840803702161204984817b24c61f4445695ad045103662f6809d00861c54343841326ca11a42c684770a8e0a4a068c0530032112406c90bd021a03440e7855717922f14469905302d64ffc8f841cf924247aa068c01901b242f40868ddf00a6010c08984491fc2306c548807306e613ac2ab8bc502d6073c8868257048616aca3f81df01a251b408e86d105fa563c1858c1c839f00640e790bc86e7014c8f580c304ae538206cc0530bda03641d98af300e6194c5798073009a11241b98257282250040a0904f179a45421d9c0d900a60ecc4c683ec8ca7155c549440580e61c5412b84eb0b5651fc08e9289162d0fb62ab80190bda0fb45488a9300e50fb6224810d0aae2f240268bfb0cd640721d9d2fd06e7013406191090cd64542180d34506021b44a3f40d980a6006422481dd01b22bcc03981bb20e650440a08587086642120ddc019113503664c680191f1e042c08a84eb1a2e346c839936524ea047406c8587152201cc94493450e2a) (q (ReplayFast.packedGroup 6 0x17e00c84eb12ee1f7492f81c900de01ac02f83ed089e138c061897108bb0f842078449a8da4ed21f6c01923bd017e275806f089a20e41f0840f08ee51b408e903d0c06017a1f0c06f0b3616a443e86b508821044301801f2c4901ae2ab83e108ee1204207806b1f990fae1f583ed085f01c4050924f059d0fae00c83ed04c60b3c5c48977232a46141fe83ea884717fc47f43ed859e0fb45e88423008e248407484130822121c2d48977009a1f5c915936d23aa37049c444238aae011c20984111656163423b8519123a155c08689770fba275492f81ad09e64efc0b584cb2b9e0bc21f6c01907da24844bb87dd24be476416780190aae01bc02380e9082610442cd8477123a0f84aa78aa10c06030c6ff43ed859e25dc34383ed089a00643ef87d70fba247c91589d50846457c0238413021a43f42f884610b1a47fc2a3856327ba183c0d9877d240d108e1f5814323620ff622688390c8d0fb62268db708b90fae3ee925f0fae11342ab8b3f15820f869df961304d20f564e087d0876744347f080390212155c3b3944b0fbe1f6c3ee91550862132c3e292af13aa07ac43081ad26d609421d5c55702121d9c240862d0fba275492f81b3035a30349df84f906520bb40ba864286ff155c7e884a520850d0e7cf81eb1f550cee098813706fe2a22191c16d100a20445f942d1ab86455a167d2fd05a2043408a8071014603a41678a9e863b218405682fc859f013408680710146045418e82cf239625dc4fb87d704e248ac9148fd126ee4c4482142cf80320b3c33891d0863b013448280710032019c14b8fe3221e1d9c19d89f10fae1f6c3ee91f313ee48ac9148741255e27549bb80fd20aa3a4427180ad05fa47b40a5827085fb13ac2ab8169035a0e2464542d185a201144c342d180e2028c074801905a2463c6bf810d12ee45f43eb87dd0046170436b922b13aa462487e855706e6462c5f981ad102e40b40b58b6515690b46490801905a247b4171c29723950b461688671052e0b3e8a290ff03d60134086837312ee1b141e887db04ea0b3a168c557003247dc887915712ee043446981eb0fba47cc9c289d5069e2fcc0d6965520a90b3e43282d0857b49c446b80da851f158c201428794ba0ff452b4281815204540868a00832b056ca7184d727fe02e40ca93c50a6614a2121c48102124eb4000824284a72adc6f08a82848704241a142278cf62f545a685a5014211346c68bc708d251b42ba879f044d0906af782a106360c2c08b421d81722dc20d3c323063a09020c1c16d1859034614e85368187113c9284053815249dc8c4401981a2010c91e92fd00a6060c3f284b101a2010c0618019082616340d3924520f1069e02981830fca495c0618019113e1b0c84540538186014c00c81a725fa41b20f7c1210e2a0ba41f5860e834f006402980c3009a19ac83f40d1850e030e061923f265204340d380d100a6006405081ef0bce0b8a0f7d2b11d01030e97e810d034e03440298019018607bc2f3824326ca49d43668253021a179c2cd806d03061f94258862b043a441422686b484a74d940c187eb118224a408685e7050211242438253222a440445e844d0b66106ca29849f138236c488c4253821a179c93a936503061f942588053003211242ab8bc90b8a46f46a38d49051a404a121c62b0142399c32e842281b3006c06c40c389d6030a0f7c0530336069c068804d03de4d9493a86cd048651b431586b5089a439c33591288487090c029804d04a643ac335912c84a749d49b2805304c6043400c84490aae2f241298d31051a402a129c263009a094c146866b202d0a360218141154209ac35942538cd6354a121d36524ea11dc029826311a6171408e946d0412172c8bf9183230205f44e0806283df013472d866b1cd9069e06880530032069c7269095131a4ca483986c32179069e08680d1034e014c91f81ef0bce4ca473041efa6523a0a0d3c05301a2069c12181830fd623043f29257096207dc224898d1d5607bc7394243931a3a0a0d3c10d034e060c2f387e51cc24434258821da37a49d2068c071050e03441218053003201c40508bc700a6006408692fd00e2028455241a780a6229a068c071050e090c14780d100e2014c00c8bd5089e094a068c053003201c40508033009a094c227846508c6151c26d86591382113c00c8115021a014c03880a10066112403181a722fe464c21785ed041a24cc31a876301a228220d3c05300c6043400c807101420454481890500660134224806712ee0dcc3f189f10fbe1f5c3ed83e107aa05c40b188c12456069c3a084e317d24c540308441051a17ac36a882510520874358913084a7014c00c807101421124129844d10fd0a8e34195cc851f011c91e810d00a6006403880a125fa09b44fb8beb142d094e25486932301090e029844912ee1f5c91589d917d1083e3b38177174a1f720ddc687048609642d39489187a14d4aec933908c101ae2c6851880a74bf40dd828f00a601ac12986871b6e083c98f86871b6e04341f688d32a4a18645b6420f80a600cc026806b0892083c4698bff0fc5094e0dd828f00a600cc03583ab041e407415e807483770a3c0358053089206ec98f810d21b6094c80441bb85fa0b3c343828f00d6112415183b311a606ec22793750a8e1a1c15280e9021a2f248118cfd2036) (ReplayFast.packedGroup 6 0x46741318aa9230507be00c81ef0962234c8cc44b183de098c5549365009a11dc9d39180851b4d942438b2b0086104c2cd85a90cde11444cb82cf13ce1c8c3a4822b84561ecc32641ef83de00642588d8b0086098c97e89c108264d94031858d0e1655542e2828d0c1e40c4459925f2c2d12c613181ef033611e620c83318cde265c16741ef803207bc1988fc104864662211c6f70f050cc61318aa92302090c7db41ef970204540cd801903de3f04b2f84812062030c2f586530242051c2248ad483df066c20c81150086098c97e866f1552270420985a90b364d9403187310b1a29f423b870b0bd6439c7db810d274a07bc815814715c1096e077805f0032191474541138c0217fc47f841681df03bc00c811323ee2f448e7411381de044c00c88d32d3a020c904411381de017c00c8ebf17a23a82077c0ef00be096cb4e805f0226096c5e88e9c8227017c12d969d02250b3e023842282274bf402f811304b60b3c5e889c1021a013472f8e2b1d4a12049d2870b277e38ec448888d00de030c48f8741255e17ac23c80fc82270b3c02f825b02262f4402389c1082610442c686cd08ee121c2ab8c7d1d4a39c49c4870b0be238ec307893d27ed0b3e02f825b17a229a212dc019059e020c1988eb4810701b4017809d0086020c933825b02ca1276061844926c90cc61678019009a04341988e3309024e94721806f018617ac01a92fd138239a4761870b277e2244446891f0e824abc0308479819607f43074331803204342ab811308f2011c6478413082211dc55083311c8511e60238019021a155c1678e970e2a27042088ec308ee0f7443442cf80320b3c1bfc8d323fd0b3e00c826519e200bc04e804324ce096c4698557223a3fc453587d084cb00644698eba81df017c07480ef17a2472c5e882cf00be3a6c132837f0f6205c60b8893084cb155c5798073085e09921e6c16d079a2dda217c45710a10b3e5e888d3239903be00c8ead23da47442ab810d00324d9493a84770d9a166c07782cf20aa0cc60b683cd27ed0b3e3d8936702e301cc2f5865281df155c08680191bce47cc223824317923f8c077905480bf017c00c8171085e46720b8c17100be0b3c34383311b6e234c8ee4331859e017c0b8868717a200646db88d3241105c6198805f08f22f440b891d688f300640b8920286774abc4ea831c86634bf4167805f06622f4419d445d808e1064211c4132dbe104219dc33108ba4124211869d022a138c343807123ae44147eb8baf0aae25dc4e0804d28961f6c8f288992296109c218842d0e825b4446e93ef00c205ac13a80ad045a0cea211c06f1b92372c02380c30832108c208445d91064772198c0191c0a41947019203021a155c1b989770392478c3ee9209089a4d9c4ea89c1035a48340b583dd1b5a0ff422e4307932e165202fc2cf060e114402f8071066211e424e80a1095343d41f5449d859e017c183833108f2114433b849c88f301c432284790cee234c6db8bd1208d11e6074837b0066234c03a87dd24be0a5c7bd9045208e1204b4f93bf20990cc6490830708f20cc224ed2bf07d511e61678b2b0a8e0fae0868033254a2fca1f0c0470aae134ca8e841086630c1c02f82cf06620dee038864486630cc45e890448663011c209841108ee24745e890472d3e16342ab84c520990c1e02f82cf00320c1c1988bd706f600648188fc1024705b409183ab884e22fc046437b875625e41bd43ab80321544107849d1f010dee00c8ff120c205b49d284b92da10cc61678921060f01c400c837b066204545eb8163060e416c7f5816d0246109c45f43078032155c1918ad912ee234c7c087dd0516120492f8563060d0dee00c903102e2465206ec0ff015a11dc06e433192ee1f5c915833106f60a2a198c01912ee1f7492f89d5089e0cc482d810d0d0e4afc5f94331808e00642ab89c1082211dc9fb8307a77e41a2145c01923fe41840b8c10d016f155c191405fa5fa017a033c70b0c1d017e1f5805f1106019c07482cf00e219140868b2b052e19dc05b8033009a151c4bb87df0fb61f143a08061045a01bcb68816b02e2138c0618db70bd6451c88081eb124e4e1413a834f0676007c1454171a20647548a4814b03d62d9c9c240b7822a01c41388b1300e225dc3ee89d50a8e2b2c0d981690a0256342ae8b170efa4782033c11500e2019c0508b81153d019e46982cf01d20a5c1f08369021a2cac2ab811f12ee5b443eb87db0fba05d40b88741255e275492f81b309525a7c033804d0066018419880b7075612043cb8231277e374463040b79f3a338466f8fdb1f5208c49df8d9903d60c1c23c842d016e1ef2254c55712ee1f744ea81b30fb61d04b68817102ea13ac2ba8761009a00cc0308dc322063714b1a43e189d60454038816904e20434565405f81d20fac08a82cf00e200645eb805f1f82028401c876711a627c43ed87dd233227dc95789d509c62a9418e919480bf017c00c8bd707c215440bb96d087c300645eb8687095204541f08db70296459488e81eb009a4e1449b834f14ee4fba1f0c687095201bc00c897723b237cc8ff87dd089a030c9ba89d50a8e06b4224816b07c2103a254c01912ee1f5c915835d1b6e43f4252cff10bea44721aecfeb222e487c8dd405f80322f5c2ab89770fba27540d6816b00bd01ae2c2835d0c05)))) (q (q (ReplayFast.packedGroup 6 0x25dc01987db0e82472c030923b045a08d488485ab25290ade2ab82a504da410c530816d14620adc52f8e9b09a6155c19184ab20790cbe2ab8e9b208605b4269832301bb049406e903c85d7143c50d8a250af61d843a68a2f065e287c1ef83d305d659e43a3432f8ec21eb41978a2a837f050405c838d06fa036c0df952c895b2974530862114c91216152826d142d0ece11a87cf01f90b565bb888b1151096e49080aa849b3aac1f5905283eb01b407c824d09c612120c1c7610306066451e87a90f461ebc3cc8a41148628e452286af07b20f4c59c40ab80a607d412d82d507660efc08a846f1fae01b42378419021a49d49b2969f0d9a1cc433780ab1fb619843858b48877f114429a43b385aa07d41d98ced15523f5a1d9c3b300a607d41df804d1faa3f4c4928fa8877f18bc16a43b384b60b5402981f5022a0a942568199008601b42288057062e4d940868ce31faa16542584313809a3f54086937e85ab0bfc12d428180de0b5202fcfd5088e017a12dc1f519ca096c5548fd084b707d46728fe119ce014c1528e2d04b63f74b518fe517b63f4212dc4c51fa108260e4897683eb014c084825b03ea0824140831307664d94b4f83bf23ca55f4409874125fa013401a956300c10efe1df927487670c4c104825b23ae37b4554431385fe0a06104825b0212014c8f58ddd0aae0c4c82982811d560cee55491ce850312042ab8109289618b43b383b309a21f740fb89d524be55f40d9871709f108260fa825b0212014c140833b00da010c20c811508de0c5c25e855709020c4c0b8969f26ca51b407782690cde104c9ba8209209a051c56e8ad709662b7c36085db15a60ab456444bd88de0424b4f80ab80da010c18b84190cde104c595859b26ca08248ed83e30cc22cc436080aa88df010c93a8411077f1b3424886a915510cee17f8280863f1f6c3ee833b13ed0a060fa825b0212014c1528281063e155c240817100e62a445f18bfb1842013401a82350f9e018218fc2a5015249cc08a890308320d4cb2f904f152201cc135915107b21e0c13b89ff141e13bc28b83bf11ae1bd41b789fa8503014c0fa825b08de0a0418f91448503014c0848115054a02a40fa825b08de155c502857b09020a0425e85370ec235645ed45378ec20a9410f8c7f17b511be0848ea71baa375c8e587670fba275436b85c128f6205c8f7431f8aae3a6c10fd44b084e01ea0fac25b0212014c18f846f022a0bfc29b8df923fa597c240905f03ea36b4a6488110fe62a0c10f4537848618bc8eb446fa3d6090c8f8431f84b6042402981150a6e01b402188d30c5e0c5c8ea855709020c4c0b887d1208e07d6021806d2d32051c56a84bd28da49d4366849108de4ccc2c08131078e067418f81f525f514de08482a50142493c2b98a050aa2155c8f44307a5fa09b217fc053054a191212dc25b08a20bfc183853589ae15744b496a50a0301046db44ef93f201fc585430780da114402982a50086015c337924f062e0c1c23044ad808601b422884dd2c964f0422083070bfe501c10a86e10db612b226cc07f15cd0bfe02982a50142493c12dc25b022a042402982a50152240c17f8457282e010c1a992732782057c610807304ee0f644fc89ff0c921a3c4df94e685ff096c08a810900a60a94054878f05fd096e08a825b08ae135c0848053054a02a44819417098a451426c89f7032e09b42ce8049062d136648182a504ee27dc4fc826f04da18fcb2189970b39131601192fd1a6e356463f873512ed096e02982a501520424262825b0cda15e42808a04898b234c8f842ff830606644f9425b80221984505419b8aba135c59294da82e30f64ab740ef87c61c2c434405f9f523f5c03d8e2a80a70064077817100be014c0cd89211f81066e00c8d8b231e066c131965f2062052446991990aba030c920848317ce3a52029c0ef00be05c4131825b09ae115c2628053022a098c0a4802306a61bec054405384c613ac029855d1589096e077892102e2017c12d80ef1702045417f819909de1362299c307165513660cc81151702096c26c8177096215a455a840315d113be0cd826302be0d4c18384b109b340bcb2f8fbc896315440bb8aee860f114422f830726c90bfe0b8805f04b6114407782ff29c619bc4cb80f485ff05240cd82631ad209ac97982ff11a6360a17fc4dd088217fc10a84d913cd017e0b8805f01420064745924f1d0505c60778171096213bc3c6801923ee01340218a5300e60bfcb5d833920aa110c5e6915685ff010c5298019021a04547f1965f20aa0524a0882ff221d13be258817101de136c017809d022a1e540cc801911a60f340b6906089b7006446991f2896305c4077805f04ca00644bc8eac82e303bc49084b102e2045407480ef09b613bc4698fdf2cbe4142280c5510ab647d2277c04314a60434a70825700463f4417f90fe89b703bc07484d708ae0aec262c1972d490aee03684190086294ca7093c105760b2436e8fbb28fe501caa0855f25b912c6b4e8170879b04344f9417181de017c0b880e903df008c74d417181de19dc6db805f00ae19dc57840ef82e203bc02f8e85003246541318aa922fd05c607781ef02e2096e469918a82e3017c741918d0aae02a41a9810d02e205640a08073079a40b20b8c019231e30bc548817083df096c07781ef0032) (q (ReplayFast.packedGroup 6 0x1f6c3e2922b255e0a1c0b683ab117e4dcc04a843108ee0aac19f4287807200648348729265e11dc0648013279a409213ec011089e02ac00c953f1d85090600c80ab0212014c1e983e3054a066408b80a106d20a944f98a13048228cc13b8a3107320e241ce8a35146e290c377835711ca1c6210fc0ab00a600640ca80dd002202ac02980190212071422780eb0ece1f744ea947b035605b4a9f906881d700640848e4302da06ac408880f0ffe48ac07588fc838b045c0d58811101e4a6c3b38e4311ce3aea08bc16d02ee418206ec0ab00a600640ca810901ba0a94050814b054a27c4af98241022e28641a58772832b0234719818380f63eca06ec05301a7052c15280a1143d00460558053054a00648fb801107a2034c8f680dd0aae01cc04b825b23e63f8c0c1836d007e02e41de814125a9060e1b98eac81a700440558053054a0064069807308061f240c18195007e056ca0081c520aa1a3c19791f309ae157c9eb85070f2226fc29f845313d9071626e80b921f60af20cac183003202ac8fb805301a601cc00883d11fc6071482a80191fc60a9414e821e83070064055805301a600441e882a5014e455c1378277050d034e00883d1003202ac8fb80530306057c069905502da0654a00839522ae262447c92c727ae47ea0cac01920aa05b4a71910f23ee3f8c08481ab1022495c286915681a7006405591f700a6060ca71910f01a647ec8ab85f104ee249c4e98db0830700441e88019015647dc02982a51d5a029c0c18fe302ba065482a816d12ee13b450b87df0fae1f7453983c111ae0e541be87c50ee2275450c8a1b145a28749e681ab04fa0cb20cac01107a2006405591f700a6034c4c191fb22ae05ac963898883070064055801107a2014c08487670fba2754a3d81ab23f605b406990548023006405591f700a6004403983d9032a47b42ab80970e2a47cc0c1875104b63f8c146836d85aa4152146c4e302821b4a12dc557021212040b84195803202ac029801100e60f641528183032a1a2c8fd92c71536302c03f8b8e832b060c029801100e60f6400c80ab23ee065482a816d065e47cc2af81c51fc6056c5aa88c50df22e148ab41c5803205b41ec8109035620444c99156832b060c008825b01f206540e2425b8306052400c80ab00a6004403983d9054a3f8c0848ad30482087e536827722ad060e029801100e60f6415280a7097900460558053054a006406e80110d1647ec1f192c7053a18ec8ab40dd803202ac02982a523da037482a8183275e3f8c107c1592cd9060e00c80ab0aae0fac75640dd803202ac02991ed01ba455c13b82a5053a051c0548a1881bb006405591f70aae014c1528ead014e08248f9824d1fc6087c8ab40118e52004406e815f27ad0376055801901a641548fb80531d5a25dc3ef87d70f8a1dc49e691568023034c2758761003202ac02982a523e600442a880a90305034e394814b27ae137400c80ab00a60a9406987a701f20a748ab826d014e2512069c019015647cc7f1820f15223ab2055c053054a0374146825b0962043412d828d01ba02ac02982a508d229fc277806d085e145c20c87370a6e0db42ad8c41165e034c6d6870b2072369c6d2816d1746236c465436d94fe043413480d30aae37d46fb82ce81a7310459794751b2e0db40698b8c8a6f014c05580dd051a0a9412d846909de10bc28b806d083214dc22f93650a6a0cc60368419007e4bf41988309062e01642e086fc8a6f1cdc53f810d24fa27fc06994751b2e1bac6d682690cc219bc54d44ef80a60a3415280ab01ba096c2348a7f014212f2234c6730ac613bc05084688a6b20d418483308a2f01b40ad870289df00fc03686730ac614ac0ad82dd158912f6152882c89635a7c20144aba59e193a23cc4030d1e21da21cc167143d096e469843923ba10e402980ab01ba0a3412d892111a61f4408684510cde11849b2854708ee05c48ea4439871a02aa1e6cb5524262b1a1d9c2a51472373c1e6438d8ca240ea197c16d132907264bb81c90fa10c8e13b8177088e133404a88530fc90a3606e80ab00a60a9412d806d007e056416e847904b602ac0ac803f01ba0b74401805315520a34086910505fe452a146c803009a04344908323051a435c11a80fd0f9a48ac87e9148851b01340ac803f05ba200c15286ad124a0bfc146911e86472484086832305fe451a191c8031242440217fc04d0765096e17f80dc849b02e40a1875f142e05ac13695bf2da108f6b0b888b173903760558053054a096c05480dd00e60934a6c82b70aae532440887ff24ae0bac829823d22a90bae4e88715087208fa15bcdd51552472a126c05301ba01cc1ec825b049a0adc1b98eaa856f037402982a5015201cc1ec825b049a155c38a826f095909361528ea71baa375c4bb810d0fba27548e5947b17b647ba06ec053054a02a405596af04b602ac02983230aae0bac12680530156096c19182a501520bac06e82b70aae0e340b683eb1cc201340868235035a1c2407e40dd85d6014c055825b06460cbc2ab825b0156014c1c6816d09a612ac06e96d0895705b4739810d0be209dc81b438d854a33fc6808e3d2d462f6c82b42eb80a602ac12d83230aae0064175805301560a940a1826d0c950bae0a18369054a02a406081f705ee289417585728647011c753804d021a) (ReplayFast.packedGroup 6 0x35406740f98f4a36da06ac06d13821c0a067c08f000200440558053054a006407c8bd7022a02541ec814915a6100c3e48c5f0ad227a42948ad915ae540c2578ade812b006405580010022014c3e880eb235629fc226953e811f000400880ab00a60a9405080cf01aa03fc0b38095011e155c10483d9144a0a2c147843881ff0354029801100020a94050811b24f2014c1ec80cf054a028400080ab0032066408b83b281ab033c00080ab00a603fc06a40cf80a602ac0088001054a02840678135011e0f6400c89770fba27540ba81770ab6155c151920682ef25dc3ee89d5258105d600c821f2581023e00c91bb1b5a023c10496a3089e0bc4231413580a60a9405080010156006475f8eb51d2e155c38a810d29920f642568869102209cc23b823f0b1a246a067c053054a0284008927901fe014c055801100020a94050811b07b200644bb87dd13aa04d42a385510ab6033c9054135835e06cc0b5898317ad046e4bb87d7245643f43ce40ff80a60a940508001002202ac00c8e97021a0f640758ebb089e157407f855b25b63b0a07fca971b9e2812075c10d0aa205dc87e933b0361035600c8ebf1d6a390c74b855705a9034e00c8dad20ca0cbc90440d1811a060a047c019039246ea000c0110156014c069813501a20004401815924fa03fc047855701aa05b408d819911b604341528ad901d6158c95c411b821a2b1a06ac019021a0352047c019021a023a07fc0ab00a60a94000813502b2004414e927d10060344069801901fe51d49109501298a023c2ab80d502da2e845a9845f169e0aa45ad40d5a02a0bfc812408fa22e0bfc8af400180a60a9405080010156034c06881350022014c04a808f07c2155c00c90652d4604344699069140a158c830408f8aae006475f8e4302da0434469823d011e281204ac0191d6a416c8ec844d0951023e75d85631d85000602982a501420004068813501a600440558053003251d4a80808f0aae416c0b684ed0972035451d408f80322fac276906520b6390cb518a250ac641a2000c0190156034c10f80d1022e03fc0088053035a203c0008277229a0fc48b2844d167d0006407922b10224a6c04a808f088e000403a8eba81a304d405c954f028646c4068803f0112046c06d8383034e0b3a08dc13501a20044aa7806f0156046c0618be70c05046e02982a50022034409a814324fa200c91094c5007e02240df80ab053a034c00c821f142a117c5c68b7f054e2daa068c1350286014c15280d128a2028424240d1826a050caa780b900de00440558053054a02840ba86bb0ebe064c619811b0a860bcc06880450186180c2c4858304250346152826d01a229741538a4682eb02ac02982a528ea488415080a1026a050c069801924ba05d4a8d8477143209dc46f83f1123a45920bac2a504da03440cb8a30826b034c0558019026a05d47f5808d1f02155c0b684d30ffa2f5c0d6417581a604d40ba80110156014c00c8109038a2f2c2ab8481275e419407789c120d1071600c80ab021205d40cc8117035304544f984d9158d05d6055801902ea3fac0468e33086a3e020bac1630352014a09ac0d3002202ac0378135093a02ac029801902ea045402982a5021207140508195072627da0e2c0190156034c0848115026a138c0088053054a02840ca89ff07c607142ab8a050ac63b0c01a831f12ed07164e09206826b034c0558053003204d40a3969917ae04540e28feb1fe63fc41918fb2838b0a9414e8019038a090c3f68acc838b0a9414e91ff07e2457c88b8447009a24fc46440eb95b22b4c22f80ea826b02ac0698053054a04d408481c5044a0e4c08a80a113ed089602982a50142014c055801101a604540e281350212006410f836913fe28141f183d30aea089408e823b13e605dc1f682418d0636ca11dc11f025a503c4fe8a110de21954956422582120064500848106fd087e2a8855723fd071605580d300a604d40d4c109054a06520cbc27702ee45920cac0a126f104d600c8feb1c6608247f840eb95ba03ac1568225159103ae56682ab15b9034e490801101a6057c05580eb026a113c26b855d110a49040cb87290e420a7c23592750a024bb209ac0eb01a6057c08a801901562f5c07ac199022e2b1a075c01101a6045400c80ab17ae538c029880101ea0f8c2ad80eb0aba04d459740eb80222004069815f00a60a940758337047654e439d837d003e518a075c053003202ac06994e300222f5c40080f507c6045407540f5a24a0bfc8b640eb854a0a74a718019163609dc6b680f481a7248406940dd83522d62069c0ab00a600640ba80dd01a60f4400880ab00a60a9400c810901d641946c8919f241103ae00c80ab01ba042406983d10022014c0e280eb0ece1f7c3ed87dd0f8a4abc4ea81ab28f605b414340dd81a600440558053054a006426e814b10020cdc09395f1026a037408481759f660234719807b1fe504d6400814b09ba590c037844f0aba030c442924112d20a7c396838108d6215c09a858305e9037619b814b09ba13ac1b49569047604cc1be8381162a2b9c58b8b190d5e05d434640d3802202ac02982a5003203747f9810901a641940b68115014227cc93c819881a7200406983e32419037605580530032037410f819500a60f8c275801101560064084824104fa1d9c01c87df0fae))) (q (ReplayFast.packedGroup 6 0xe34b4f84190a6a19bc19840b7815619141528bd0815702ac0008d19155242ba055c001006242ec72680ab12ee1f7c48f9085212a14e485e8d1d1a3217c485787c717b64302055c0011a320a5c8574031924202ac000801917ae00c484e92fd20f60bfc8464031800202ac00c90bf0c2200c2055c031015600041df8d191a3a5a92055c9210062010c0368115015602dc02b853d062e14ca05bc0ab2d3a00c60008019006242fc05b92792a3236da05bc019000200c485f80b70142248497e822717ae2a9205bc031000200648668e55006642fc6948d2b12424bf47ca907b0c3a19e485b85872156009c140814b2a4a2f7403a85bf0fae180c915870117b2509a018c0310142493c055c0011a320372018c2a5006202ac00080e9019d00c60188001054a03a405b858700462484859861d1f1902de00082a501d202dc01980dd08a201bc00886010bfe008c85a8d1521064bf410a807520e2103c3ef81eb25da1f14a1b8a51069e081a06ec001019f008c85740b7800231cc0118e4a815749e46db80978cee0282008c06f09ba1102000c0012c560042029c43f084100460089329000100460558053002200040b180b7012e004402980ab00322f5c08a800102c605840cc811713e6549405040b780323ab47f1812320a902ae000932900a6004400c80ab17ae03740678feb016e3e02067c01900a62f5c0088115000202ac07880eb0d022b7415280dd0c0a16943318adb118e21ac2c9921f019e097456540f180323f8c8f693af20a902ae00c805317ae04540788001002202ac07a40f180a600647f1810926f503ae029801917ae065206ec0191c8638cc9d78eb480a700049948052811f11b404740538002014c06940d592ce12cc4b740d38a7211441b085f927da493c2d28bd5283223ec16194810f3e1a9a04ac1a3158e03745aa4053800200c629c845106c217e45a68b29283100460009329000258ac04a805309c60064008800117ae034c22780d501d619ec91e8b4d0b4a506400f803108ee151c8ec80750fba275492f81ad09f205ac382875f05fa18a2075c053012a034c2278001107219ec91e858b0b4a2f5400f801b054a1074074849907fe1cac3a740d5800200645eb8e7b1d46113c00c92fd1cd219fc17f8ec31d161a048e39375247a2d3400d841d093214bc2f4969514f20b2c17040d3803200445eb8115012a014c27180011d5a028c7f191ed13e200cc4bb855702d21f6c3ee8a05255e27542d2857b063a1c9a04ac0011452014c0008097012902ae227855d2831025e93c8db70d02028204ac01900222f5c08a80011d5a028c7f189f1029601cc33c923f221d014e000962b0022025413280190002025c5a6847700a5025e00c801117ae025413284db25fa000400c858b169a089c2ba8477290e0d7448e84a4812b2e2400884dd012a136c000860525fa089ca928292812b136c0008019191e3234751844d178102364908fe280a7477c48e91d8802301bc00085f90a720d84228844109ca1374008836900a6010c679808d0822023ea46898b092102362fc853900de114422084e726d20d8405c814117760232029c0010bf214e403784510882139427384cb26d2023c2ab88d3012e512c04a8053062502562fc853900de114422084dd09ca139c9b4809500a633ac1a0409780024da42fc853900de114422084e709ca1374469836128aa3214543809586c217e4311840f00a65232047c0010bf214e40378451088213749b488d31e8e4752046d52d079628fa029c5f90a7211441b094552462166405082a501d10046000932900220a94000853908a20d844ba40118002004429c80532d3a0482029c2670d4500460009369069200042fc853900de114422084e506c251540748a870e562f52000c01900a602ac0088001011e023404a809701e20f6406980d50aae03ac832888f295103ae2ab80fe81ab143c1ec801920b6480c53d810d035620444c9915e81a70f6400c80d3043e035416a80eb20c103c600c91bb207e36b40b6823d04d2234c1ea4097812a023400080110156014c152801902ca2f5c08a80cf07b2025c56984030d1e158c5638ad902da155c82d40cf803246ec81f93af1f990256008808f0002033c0a08095089e087204ac08f019e00fc0a0808900a602541ec808d0156006410f80d501e2132c08d80eb2411046e96c8aed112503fea6480f985d62042067c09500a602ac04680970022045400c8bd707b2023c00082a501f203fc03f80cf162103fe08a82a5019e27fa07cc11515a6033e4e08402812f0f6400c809701aa096c06740d5803203ac8ff40979fd6025c7f940cf8486482204bc0971fe102560468011011e00040558053003246ec6d680950fa2113c2718a8d0fa2113c08685571f9a120407782f108e1025600c832322810236047800100220254227833900a602ac008808f019e000404a80d507b200645eb80f91f0202340b6897f274503e602982a500220004047806d012a02ac06780d507b200645eb811501f2453c07f816b29b614f403f8b1108061e6c6db40ff803206ac407922b15f62cf207cc8850e0603e456940d5889e006481f965f06723f3204ac0cf011e00040558053054a00640cc8117012a0f6406a927702b604341e640d58156033c00c81170332023c5eb81a8819f004404780010292) (q (ReplayFast.packedGroup 6 0x12043b38555239e1f7444a925f004a13e498c870f00e5033e0158ddd052e473a033c02b1bba008c8e7402b80be034c05280cf0056019c0788117239645f44bb87dd24be048c821846723a5048e4bb87dd24be1f6c3a08033000219b4821826100e60fd40a789c509761c141168690822f03c40b291ca81e300046da88d5239645f44bb87df123e474c330870b0aaa4a4407a8faa80cf033c02f80d3000202940158033009a115c44a85c12476016441c80f10246019c08b816d12ee1f7c3ee891f0f8a497c09a846704c237a403986d7029e04c451389ef22b219642f887352522490ca068711076905b681680eb00c5045e00d9189209e47bc330915112ee1f7c494891f0fae09dc39a924329a25624884858d045a4a540394067822e25dc3ed87dd255e497c0b68f7d20ae1204033416d85a6119c7f24135a0ae2f9480e41238cda1d342558354822f00cc8c4904f1fba25dc08580b10fb61d049578061019208d423b9395221103c644a8025031a138c46a9319026e01cc4bb8737069e1f7c43380f10e2a36a2078d18912f647ba015c001014a27741a380f122fa25dc3eb8dbb2086451401582772b1201ca078c023098a03a2067ce9b00be000406980a501e23a9c7418c7f19021b5c43a88950b82016401288171d5e1c2c2aa8117019e048c039873707b6569c5164123893631fc6408325024504c600d8025176e4df2091c14f143e2894516852f0a6228bc0cf876f1455045e7538eaf0aaa36d40c684e3263204c4716873702162abc0e58a0e81e331fc00081a100463042069c05f00020a945e880f1022e048c09a89770fba497c82184d308ce474c1d3870501a505967e884a3208504d608b82a517a2472a091c457000236d40c684e311aa25c4091807323961c547e880f50aaa474a091c0011b6a00cc05e93190f0225dc056834f0fbe1f6c3e292af23960b5c7d58343286d045e1528bd1000203a44ee802b00e63f4433c92fd21fd00ae22b856109ae25a44ef84891f76120c4f3802b0b72295207ac481172903ae38585550ed902f60c682a501d202f2069cabd09e9033e71e8ea706ee38b202fc05f019e034c07f91dc81a7033c228804d00be000407f866f25fa11cc9ac8ea10066372c6e491d7220a47943bd8c391b5a0b3caa781a52091033e02f91cf00be3aac8f884471bba377c36b80570ca247ac9ca84cd0a92443429185c680bf000406780eb01ea017c0268033239a114433792fd08e64d648c089770fbe1f6c3ee891f0e82497c8ea910323c208d43e38061086212fc048405f81ea03ac0678001088e034c03d8977041a1f5c13a922b28d6509c0b5812308a219bc23093590a8e451c266960105f2406c33786dd1aaa017c08b9136824703ac06780f501a6111c03d914481a700048be84510cde11cc9278b2b26b2018c0ea89770fae1f74915925f28d645fc81596010fb2034c7db411ba4be0fda08bc1d9059d03d607580cf08aa03fc02b88750ca220e4b5f83b70b1a03d48c591e912ee1f7c48f89a117b647d207ac651076e163443a96bf08aa20e436b84930b82015c07f844712ee08343eb827510f2178c32b86590cda1cf49ee8923176503ae07580ff1d3e03ac07f804d01ea033c74089251ce103fe2e08bdc81eb03ac22880cf000219bc97e847326b2398c75b8e851d621984223804d17bd03ae0678ea91d0601340758ea7124a39ca075cc7f03dd033e00080eb01ea033c15280e9052e473415280e9052e13342a480ff009a00cc0d282f900e65284821800112ee1f7c3eb87c52456509c0b590ff228a570c16c40ffac023f4207ac00101d603c615280e9052e3a6a040c06f008e07c404084e50b61033e00080eb054a03a417182a501d2008c06789211fa1033e15280e9019e008c07a80f1239903d615280e900464734000813f09ba0a94074802325fa43fc4bb87df0fae1f149159427228a05ac0f58b57026503c69a99042819f000406780eb88a219dca8340d3808e5662067c2a501d207bc753409380de5024008c0110bfe0852048c70b1055019e385821680631c2c2aa88ea80030064000809100ce00c49948e548063019cb1580010122006403390bf0cf600040488019009a019c01890bf1f2a2f5c3b390b70fb648f497e844d0e82006c83d80fd083a08b42f440678032000404890cf25fa41ec01b80671caa49d42c68093213a08d484680b783d64f848bd93cc812742fc22c90b680cf0004048801925fa41ec8678031218e25dc03390b70126423439a909c812742fc34382a5008e104423b84130b1a030497e907b12ee1f7c410891f006e11342308547211a17c40f588ef2486024c3078205046e1c2ca8488490cc9019e0008091003242fc97e907b219e25dc3ed92af0e821f7c48f804d0062431c7ca8bd70902580431682d301fa42dc86681fd0b0e27049b390d30bd6019a048c0912652024401880abac56034a048c0b7000242d400080ab016e024402192fd2d3a420c8499071082608d413b80370b1a55e49f04091816e000485a92fd016e033c4bb87db255e1f5c91587df0f8a01340558031000242c48418d131a2a41c459581eb2a96151ca1b827501ba3e3424086792c02512c16986b7084e13440578185012103765958451008e0b3c20986010e924e1a067c0011c9602de05580b72d3a4d94036803108de) (ReplayFast.packedGroup 6 0x6943bd8ff320ca0ff46d6408980560064012808f25fa44842268ebf000230649ac919d0cb201ee11a88228057023c0128001003202dc97e807b089e15944e09375057219640198089065600ac04889770fb61d040678fd9008e104c2c693dd085217bc10640cf8066013401280190216218c0304091a32a018c075903080570224047807b13820004015818f081d022605b8033009a023c000807b0aca4dd432c82b913824bf40128019283a11dc015808912ee1f7c3ee891f24be033c0688047082616349ee92430862457c048916c81a33fac0188ff4819f25dc3ed87410066042c0308235222e149c8924089a32a018c3858897226500ae047800100f615949ba86590572270497e80b7004a006449084d7053a09b44bb87df123e00ac06889770fb61d04019804d004a00640858061118608d457f402ba1e23f04aaa86790056183203dc08f016e033c03d80250032477c2238088825f19e48d5407b804a000400c844d08e620e403d8047124240ec2098477091e16342cd812f12ee1f7c3eb891f245604c490589a123fd04c60128001003251aca13816b02621a6c7048b6f20d104c66f88b6f20b504be01280192332018c8ca897724c21f6203dc04d25fa009400c807b025e00cc085813112ee1f6c3a08061046a4474b00911682634664b00919480f7009400c807b025f03447e0407b800211349ac86590066013497e80250032042c09789770fb61d040308235223a111c03d90e0825f00042b580250032466430e897720621f7c1408def123e2f82067c03325fa00940008019054a027c34386e701d2578c6d98123025e011c2098411026237348ef91e7220e033c3bd8aa1235504c6012801923b104be01280191fb1048e012801923b258048ef40cfa09603ac8f340b7804a00640918e33008e033c74592fd082639a42c68037046a02dc73d4123804a00640678e8b0216009400c92fd1cd203c617f8e7a819f023c000809f004a00643438db31d45023e01280191d5a023c00c8025231e25dc97e910f0e6a455a047c019004a3ab401991f70002023c7f1892123da033c03980750fba497c13090551b6a293c8f940cf8032009475680331bc6379c00083f3019e47cc6da905500ea1f7492f846723f6159c34280d323a202ee02380bb2619034e38e874a819f0da40238033009a009400c8de51bce06d422381a5099a41540f9910f22ae4b84097408f80320094756803323ee0004085808f23da5804240876723e61f7c3ed87c5255e0b4c0649055015a004c271818d026e0d3ca1b9156811f009400c808f00e619e497e910e811f042c0268019004a378c6f3800102ae474497e8027221e25dc3ef87db123e1d0407e822d011e47cc2b089df118a1b2424187050e42455c97692910cb21782047c9770fae48ac3ef87c5004a0064000861d284e41540b582d1027902260128019230a01ec8a64025804a0afc0128001072e14e42b5845106c217e422085a5081e104c023808e80b315949ba4025800200940448059004a377419d405980b2009400080898136493a02cc0250002022406780d3054a233c0128089019e0c04000805901e2034c152807300da10641b2826b0dc635a40aa81cd056e2ff44e6812281a7033c04480250002034c0a693e50721034e012800100b2033c07484a1011201b420c804d01a6048e06780730e2a0224012800101e2048c7d590d917de4072091c0cf0002009404480f100e601345549043287243fc3e18fd081e32c7413585dc81a701cc8c491091fba026458e8365209e24648a840cf8112009402c800101a603c40678db5056e048c26981351ab22aa48a240cf81e20004069804d019e04c409184d3026a3eac86c810b05a608d43194135810234dc55490fe82630004036841908ae0634b4284e3263225c405f92ed24e9033e8849151019e3f72078c00116ba03c2069cb5d08ae01b44ee84d7117215848e089691f760c2418a8ce50e2603a469b8939048e0a64085823515f103362408abb05a5020611a803704ee0bfc05b83452a96130c25f860727e620c2033c48105d2033202fc4811801016602c80d32316015402f910b046a0d148a9405f80b2034c8c5805500ce47a46ed8dd9004a000402f8be300e6454c13b85e5115a48ac9319671138e01dc040905081a7034c0128067009a18bc8e589252289034e012805901e1017e02c808900be034a095c4810521017e02c8025011203c402a8447009a18bc87f823529aa017c7d540f181d22aa48be40558cb2198402a4089931a0092033c9210002009402c808901e201cc4c7804300da015c18b806681e30134078915320a2462c7ef835111c22574213960e81e30fe4078812399fe2aa482140f1825618747d5408980b20094021800102aa02240788b50822f1d842de40f1800258ec012898f00cd034e8a9910b23163f7c067c10b05fd019e0128059155245f487f8fd100bf042c17f914480b3009400082a5163a2d749f2807317a24734821817f28d618743f289931f550096000805f004a1594595402b82421c14ad9402580be00040158eab00ce47ac06780a50066009482980750fb64abc1698fe1239e01d43ee925f09a637746ef8457112a170436b8059102e47e42aa8b99293613cc039870508ee053c09883b70eaa27bc2eb8616804b36d446a8fe123f2))))) (q (q (q (ReplayFast.packedGroup 6 0x18b450287db0fba0ca42bd92af13aa1d844309237015e44e205ec02d1eb6386405d8ed3090201940428cb91ec203847af85ed019e3bac0718f13017a3d74222943b2752223400a92af0d6d038eb0087671eba1f7c3c087c5069e581479240e181763b4c0168e191eb6021412e867d0b4a521c3148f6301a71c14068c55501e9033e2518ed2805b021405d8ed31ec200b477f810902d24dea016c02d1eb6386476980731ebe58047ae871509021d9c3ee925f09ee134c775818d09961f6c95787df0f8a1adc0568013026e2d5c792402d9da6042c7ad8e191da6128c77580390902033c789825900924c8c2d78f25042217cc0bd802d03ce1d9c7ae87df09c606349e440cfa82a4d5c45240bb9eb63864032808519723d8405d8eff0aae033c068807303e6050c7898f25007617cc03a87df0fae1f14b02834f0d763d742b9896b2a2903467ad8e190176011cb158f5f01a23bfa067ceeb01763d6c70c83e11dfd02ee05d8db51eba3d6c26685491c3232d465c8033019e3d7c072864700e5033e7ad80bb1b6a3d7409c80b91c32021465a8cb92c5213342a4949101c502ee70c80851ec23d6c7758047196a32e401980cf1ebe038403983f3029e04bc23b8ba90a8e15242aa8f5d1ec61a147a780d3017504be02380e100e617b4a508f1300ea1f7c3eb891f104248a420a858d0c1e217c3829219069e0e841728d9d1e4903862f684d30e2a01d43ef87dd123e497c4a840cf996a32e4b148eeb02ea01cc5e18f24810b3d6c7b08f35025e0214769848101c23bfc2ab810902da04d47af813100e65a6479280cf1e2504d676980e11dfe010c79a86e500e604d40bad23f1e2505b609780851da63d6c07081659dfe04242ab84811dd600d455540e19da63cd47b080e11dd604ec0b28f5f0cba05fc24096ad030222c426692af1eba0acc35b41659da6010c7b087bf26ba01cc789830113b20a741748b7881c33b4c2408f3509a603847af865d030205fa070ced30162010c3df807329d23c92042cf5b02ca021477580a929b102167ad81651dfe155c0218f351ec2134c0428f5f0cba17b40b6807302b2531c79280e11e2505b6b56893d25b102167ad81651ec2101c0398eff1e6a0214a648f1310223c9492b961882cb3cd47b081651b6a3d742a484cd2c563d7c47c85ed02ea01cc10584770d2d059679a8f611dd605947af865d02da05fe039817597c6307a0b6d6ad115a26b479241659dd6053479a8f61080e02140398f1313b20a74792823516c60d4418c928b16f504d62ab82528263584c49e96ac825f04bc7ad8e191e6a32dc6598f611da6120401c81311dfe155c08487672c02512c555862d0fae1f6c3ee84cf09a24abc4ea925f10c206b40d984f90026002405783ad030e0f7c35c880b108e1fbc42a89d905da08bc2da822282633d6c70c8ed309023cd408587672c021f7c3ed8f5d123e4abc16986b71dd602b498c8073114a5ab4789923f1ebd04be70c8f351ec200cc02380750fbe247cb158f5f25c24912091c36906a2559c56840f180ea49845bb40ef8aae2aaa075c5571395033e13c865d0bda00f444f80cf105e498c41d92af115a0ac406581fd0c1503864a7889e81bb197416d40d18aae25dc28c87dd0b1a497c4a640cf8fe6495c9e180c8816f1974b56953b2ab5024613a80dc811f135c29c804925e60ee446884310be205ac80e88bf1f550236ac88112811321f4220407b95e6083a033cd9f10950136af5843280571564077402588061cdc5c8401987b21c541ba4001805658ac033802b009a0094000801900f619ec040808900b2048c7ec4089a5fa19ec2d293591b1a1cbc7ec812f220d020691e801b25fa19ec5a6844d0b16107c20e93590aca4c4c2e1856f0bd101ee026802b00021a0404f85a5169a2f1c3f04067805658ac01593290056009400c8067247e39a2033c019004a01340008067013e3a2c719810b01e1019e00c8025009a00ac9588ea2809b00ac0128019009a58ac7f1404d803200940158001021601349928066809b009400c804d23da1204015810b00023ab4b00876723e61f6c91e92fd255e007c88782d3114a4c6482a404d804a0064085804d00cf463c044923f005501360158025003200049418ead247e443c33c82de8057009400080190056010c02691f7299a36bc7f990650c3a5a84904404d80ce000402696a10055019e012801923a2009400c806723da0134015800100f63f8c9f28db5231e4154269898d221e02048ab407b809a114c0128067005601b4060936508f649d2033c019004a47440158001009a009494180e0809b00ac012800100320234026809b299a023c7ec80250056023402680010136533404780431b5e254c00c803525fa01ec82584d30c3a44743e8871500cd023e0219275082216a46d185ca809b0234012801923da47cc026802b000202447f193e5011d02460468025003247b48f9804d0056000430e9055163a023e8c7892522ad023600c80250056010c0008155299e023400c80250056010c0008155299e4a0c8c7810b131a022688782ff22ad01ee012801923fe416c8dd8425222d00ae047800101121594012801900563afc4f59375013e19648ce92fd00f64482044c025003200ac8f18019004a00ac9048ebf00660134701808f0002113497e84732242483404492032c02) (ReplayFast.packedGroup 6 0xd0215ec24b04c60e8402184130b361fd49b284830b1a248431582bd02be537c1a98509110a117c22d856904ee1a645dc42bd86da07dc20f812113220e6c45d8b26845f197416d8235034208bc4908115021a0af42ad823c857b0a2c0218413057a304c1228b070b9e2f72122c45f04890af66db855d048b1764581422f821a19740d086830ad2010c2098921138223b49b28115089a2c1ca8b8ab283b307541d580370086104c32e82350b1a20f419641d58c2202747a68322819317b414c8daf2d4249141a487b70fa102f69fb888b13c502ee2289359014248c2011d2fd0045016634385a5169a0b342ef82451069008e195805903aa02ec01182f881770164275835a80b30764226822f03aa0e6402c86871e9a0a5c04f82f907da02ec165923d0b4a2d3400d841d08d602f205dc1d9006e0bcc17a89c1057a2f742df85ed088a112c1a282d7021a07640ea82e5130a22244468893255e12344eb816b001e03241f8903b170e123c05c80bb0e02563a007c015001e55c2225c9e302de2a62223d2cb09e10bce0be82d788ee120481d83f080b30bcc02c81d9249e36cc95882f90d060b2c2f682f50f8e22b4931889f05ad016617981d9089a0284040847305960bd433080590cde0be416d82d680b30764226847305ea016415e8bdd01fe16cc17c85ed088a04bc39f887a831302e40c49336887f0bf48db827688730b44148823b022a30d461b4435a93246da217c5ed273d10a60f5803d06d2068403a87df0fb61f743e292af13aa0944b0496bd069e02b40b585250265109e1a881a8884b13ac000400985d200f411a81070012032c0ff87f700161f4c0304009820e207c41087f70faa582400480fc88431c1444b40558c0a015202fc06500ea242499f40018002017a016c0010059107e0008666882b0004575440780025772202c00108950ffe0008cc887f3000465243f78002332a1f8c0011c150fb60008e0e87d7000466143e180023bca1eac0011ecd0f4e0008eec879b000466343cb800232da1e0c0011971061e0008186877f00047aa43b580023cea1d9c0011e090eae0008f368743000465443998002386a1cbc001197d0e560008edc8723000476c4383800232521c0c0011da90dfe0008ed686fb0004762437580023b1a1b6c0011d990d960008ece86bb000464943578002325a1aac0011ead0d2e0008f4a86930004773434780023b8a1a2c0011c190d0e0008ef086830004772433f80023ba219dc0011dd50cde0008ee0866300047a2432f80023c82196c0011e4d0cae0008e16864b0004768432380023d4218fc00119610c760008f0c8633000478543178002327a18ac0011e1d0c4e0008ec88613000465042ff80023c2217ec0011df10be60008e2085eb000471142f380023852172c00118d50b8e0008eee85bf00047b542d78002384a16ac0011db50b460008ed28597000470f42bd8002387215cc0011edd0ade0008f3c856700047bb42ad80023cb2155c0011e0d0aa60008f68854f00047b042a180023d0214cc0011df50a4e0008f008523000477f428f80023c7a146c0011ded0a2e0008f22850f0004765427d80023d4a13bc0011e7109ce0008f0284cf0004794426580023d72130c0011ec9097e0008f6c84b300047b8425380023cca126c0011df9090e0008f58847f00047b9423d80023cba11dc0011e2508be0008e10845b000478d422580023c62111c0011de9087e0008f1c843b0004788421780023c5210ac0011ee9084e0008f2a8423000478b420f80023d6a106c0011981082e0008c9c8413000466a42078002333a102c001197507f60008cbc83e7000465a41ef800232ca0efc0011e9d07660008e1883ab000463441cb80023d7a0e4c0011ec507160008cd0837f000466641b58002328a0d8c001193504260008f3480d3111432f8068814f00047758eff1eb6155c7ae8573033205bc51e401980023bfc7ad855700be14e400c8e19014e04247ae85732c0228940a18ed28213000470c89770fb64abc3ef87c50aae138c1268ed300720424a2588612da23c9421880ad002605ac9e3401980023d6c70c8eff1e6a3d7c4bb87dd24be27543ef886700e62784457801916ee01540b5834f14c63baa0d7c557021200f42408aaa8353000479241a78e7e11142a995fe833f00040cf41a58002257cac18f2483470004275819f8c56017a0cbc0010be23c920cac5f103d6292a075c9770fba275407540d18e1603420c7c0010a72017a0c2cb490ec62d1a0c1c44f2a7d05d60ba8440830306840ee417fa8ca56020bdc827277d05d648b81650a7505b635084e102ca266429d416589c2316a09bc6a50c06137a09ac443086504c632f83db185104be44488ad0c12588c3ec40858e7e0212071c67b089e01645ea40e1a49e46a459540cf82ae1cbc42e9418817b17a453c8ac2817701bc0ef408b8bda4932042d56b157e0f4496286950eed017e7ad8085005a017c57987b116ba0594769405f805a02147ad808b017601cc7af87151da6042c01a805f1dfe04542ab8a6b080a3c4a02fcb1d07623bac02f8f1281774ca4016408b805a3d840428f5b01163d7c03985ed27ca194c77f408b8b5a097c65a8cb926ca121c9a5808a805b00b41b48e1901763b4c01c8f5b09020214152810b017a3bfc05181150aae25dc1b98aab2c02)) (q (ReplayFast.packedGroup 6 0x4fa499740398c262b92014c08f296200e45df844f0052014c049968d0bfa0acc1a583430eb20d441e180f6812700a4a588093018e0d2a049c08f0ac2113c6fd94b100722efc01480530126031e2b082be81270acc15b834307b61de41a889b5133e09241e182c1113a4aeca1540538052023ca588039177e113c2b08dfb29b606440498053018e0d2a029c36100a5031e15982b706860f6c3bc8351037226d2049c029011e52c401c8bbf0ac2135cb4682b306960d0c1a880f70262049c2904039889e288429683c729b500a6a58808f089e15846fd862b053a00a42fe8093007228841b1818d29b5024e22784d700521104a5885611bf60484134865f04f2024c33d8bf8812718546db4039977e023c22785611bf618ac14e80c707c2018c1a882790072024c5bd40c7977e023c22784d70ac237ec315829d00521104063835101ee04c4ad2861b16e904c622784d7039a06e4a1594db078622aa07bc4d70ac2023c22780f7180a300c3c3877f180e184c60440f7811e113c2b084d7088218549ba40c7889e135c220862b0ac237ec1a0827907b6031c098861517e9031e22784d7088215840638613137a186ca81876a818f135c4979278805352c422785611bf6135c03780c701ee05ec01483410cbe09e41ed8151135e26744d592ab03a222144d8838f06de269a014cdfb06a205443bc899f136e0a0c4da8029039a187ca1542838f0e1dfc4dc92ab137505ee141836729b5054613c83db135223344d540f78242197c13c867b135d031e03783e104d2018c13c803912b6024e0a88394811f023c04981cb035207cc1e080f7018e0cea07bc56100de03dca0493e91829031e4ee94b100e60d4416880b1247e042c11d9605265a2202049c1a9011e00cc0e4856109ae196c4ee82d1139201cc0ab84210a11023e0bd82a70396115c01981f30782158426b89dd05a2042c049833b0ece02c43ef87db123e4abc06386b708ee14144ef808f00e60ba411d419b939e066c18d8758855f536c0db927885331c2c2aa8376851b4a243638738848b1afc3984203960a175c58484c1048a27d201ec235020e00d4a0a87df0fb620843a092af00c200f400584771b72080a133c44109be138497641cf8b4a073a11cd32901c500e601c8279297508be4bb92612159076608382c6805b1524016822f089a09f2016c22f005a09942a68290805b08e41178555005a072c0d48023002e0a9c0ec80990495076622183530db204ec0398433067500b6038822f09d600b42a481d88497045c0e4423989d61b2c000422f89d6113c22b800083bb4ca400b825e83b3114413241a3a5fa009c5e0826c830b0adc60c8354830306145a5417dac560b520bdc539054d05560368022829318ac21280c9802e072c10793fb041e01c406481812cd9032600b81cb238a08ec0a4815502be056c19d829100e60b4420081a8802f003c00b8083a5fa08ea00bc00f002e0424041820f124202de941829105a2041c0218a5300e60ba40fb86cf022a10e44fd4083801e068a00bc65d001e0b6c0d4400f8192005c0078037046a08e492288b10e822074101800b107d00f601e8235020e428c4c0400f8106032405b80e703424d9423b817d00c6270413b843f1112223400792af130102de041836d016e09dc01f80c901ce104c4e093650b1a018c23b817a816f111404182630192039c2f680b708960d041fe8252816f039c064854d010617b45498120810703240d080e709d617b4302862b005e02dc04180dd06fe0d942a68a92816f03240d080e709d6037405b862b0bda039c064809d034213ac30280830fa2133415e40b7819218ac0738017020e068427586050e2a02dc041804303b2099a05bcb9b1112223400792af2c11005e06480e7016e077432e92fd24ea163418c8279248622b445b926310822a2c6d88017043e4e6c4e0821083bb13ac0d080dd25fa0c7206ec09d005e1ec42ea40b78192068407384eb0bda181431580b725fa0c5418e8715013a020c10884cd045d02de06480e7016e4bf418c40b7816e4bf418a40c98192010c6d780dd25fa088a06ec0c9008636bc0ee961505fa037414641dd8192010c6d780e705321c540ee82fd005e0dd40ec828c83bb03240218daf0532039cb5688ad24c6227c14640c981ce03240ee84eb0bda0abc04d824b0db2026c2698121057b08bc38582690d1236cc15042af85fa027401785d48497039c38a84d30bda026c117c0430826242c9b2858d0cb211dcae2844683bb0d042c3824b19e2132419b83490e2a010c1a381d9a5c229ba064c65d01ce4bf40ec81dd01921c54117824b09a6242a125c587299a0df2117c0e725fa076432e81dd01925ab4458881d255e010c11a89128193197411a8043082616341f780c883bb0cdc18a84d314e1076697e865d055e0756111828d0086104c11a80370b1a0b9a073c22f124201c40ee81d5045e4bf40ec831d021a19740d0811506260af41848317063a18ac036821d0086104c6098411004e039c2cd84831d2a0a741258318857b0c740d0814902be0cdc18a83d91b220844227855d2a7e118c2019636845f076497e821683b3075403881dd045e0762125c45f04f22c7a117c1a1045e098c1d080430826092c490810d26ca166c08a836d08ee120c35582bd0cb2196c6db806304ee15a438d897d0a52) (q (ReplayFast.packedGroup 6 0xab401b903b082611dc2c68aa12a8e0d0c44893f6804b0aac08682b7055208fc153834b0e2a0f643dd802513820ae2098c2a705aa5334155802f056e4ca411f841502b2134c1a5871507b24aca092c793054d021e0438acb16c2026c27440d380d6008c15380d30c220ada069c06b00460a9c06993170555034e97e89210342045416a810b00d6008c11680d306960c0455c40d380d6008c994823f045a08d449082d5006a0a9c15680d30686200415983e30cc20ad441d881b21f1034e035802302be010c49081a1022a0b5408582a70afe2b2415c855d082617649ba406b81a60aa4035892105a901ae09882b7026e0494155810d01a60aa415387670fae1f7491489d506aa113455682b30ab606cc0d683dd02d60d2c34382a7055636dc15c8bdd0dfe0d0c26e828100d654ca09bc2a701a60aa409882b7040e1a04312822d026e0b5433c9525069504de069892105510496153813101a6061415440d382620adc069823f024a0aac1aa96d7054d0496153803306aa113409b84770902049209bc0750fba497c15393bf25be0acc11482b881a704c415b80d3069604dc155810d2c564bf40b282d4826f0a9c340813681a704c415b825d054e1a0410381bf2c521694a4382d50c52034c1594137813e36cc1aa4131826208fc0b682ab02a20ae409b82a92c0205f209bc2a70ad619ec09b413182da0aac0a882b9029e0d2c09882b3054e25dc1aa87dd24be1f6c3a081bf027a15ac154960108ce0b541fe8342827b0a9c97e822d046a113410381bf027a118416a941d2c02042c15480fd02ae009c241804b0a124c2ca6f413182da0aac09882a682db0a9403882a703420434050835512ee1f744ea947b04820aca0a8c2a500e200a4050802905560a9c1aa92b1047e49e415182a92d460aca0a7c151029e0aac1ec8176829f05b40a782d482db042c97e8165a43e08b20a8c2a500e205440508547054e0594a3882b882cb15441554151854e00a415c81310a9e0aca0a7c2a7026204f615980472c5608fc4bb87df0fba247c92f892108220aa4018c477006104de2068354826312541aa40bfa692052ca6f8a51017e4e7439d412786220c8412395ca8223044481d410f8a920392061c7c5104207acb0d408f80de030a046c6f7106500a60468029011d0346994800f07220b8c6d6821b042500a6046802901a201c40714029811a1594595803300ea1f7c3e28029047e03441da92fd044a035e44f82128053023401480d712ee1f7492f810f0686119c4e082b2824b40ec16a410f81ae25dc3ed92af005236d409382d50696042c2408a8525fa08b206bc033011a159422780290bda035c271818d0a82043c32e894b12661c2c4e08124824f023403780c31b6a00a427593190892007c208412584d20f2409e410f811a035c6da802901a20db424089c10ff6018a06bc5ed006600a404680d10aca4dd432c80d7068201d43ef87db123e4abc169836d008e4b8a06bc08d0aca4dd432c85ed006600a4499870b01ae023401489770fbe247c922858d0aca4dd420980470fb64abc2f680330cb224cc38589c105a60e5206bc9c107c103463f8808c819b134c5038022816b134c066408d83e607bc1e083cb005213ac28781a901ae008c019808d0212029403a87df0fae247c3e29229024e072c2f887c70392159c068833b09a6013403983f5033e0a9c3a684a305a2053c0f0805f03ca285c50f8a2f02d60644af3810f04da0ea43a3812504320bdc47980b52766286a093c02909d6063a046c08d067603466da82d101ae008c01484eb000214e446a81cb01a20722046c0d7004600a404684a305a1023602380d7004600a401981a903e60f0427580010a72072c2f880750fbe1f5c3ee891f0f8a48a492f804d08ce01cc0e494a1074e08ec382808d034903de04c806d03520ec458e8b5d250208ec19d956700e60b44180964c81af0524153809383e600e655481de8053024c01c80930052060c049802913ba1e8416880c500e5031e54a8082818b042c97e921f0475024e10789c1005300a4107844f0aca024c03880c51bf6038a062c029065a024c1ea820f0aca113c16f84630066083c2f8809f00ea0eac3ef8661123e182c2c684611646085c16d866f0551024e014820f011f5a840114029805200e60119317078207cc0648afd054d00a60149279011d00a6047809f0052135c2b0844f12d201c42308041007209bc0ab89df2b4a03142358092818b113c26b8b2b053d00e604780390052158426b80c5037a25040e381d329b6569421e83670de61b2406b839f0e6503162b089a3098624ea049c72100e229241364039811e113c2b084d70882024c2ff89eb08c2010431e94db0a7606dc01c4093811e158422784d7088200a423080410126031430185850b063092062c561089e135c0ba80c50881024e2b0808f0052024a062c69f02ca0abc01c4093889e135c0ba816d026e066a029d2fd044900e626b844f12d2014a014c0290072031c1564039807252c4014832f011e113c2b08dfb051e08f41ed84d70c56197c04980c50cf6270a062c56103720734a6d89bd018a1902049d5a512da187c4ab4039a96200a4197808f089e15846fd828f047a0f6c0da84d712d21104b4685fd122e17ec156865f007204c4029d24108d63a5201cc44f09ae11040da89690072) (ReplayFast.packedGroup 6 0x424011802901460a4430289770fbe247c922858d18620454086830713ed00260148001004a002400683ab052608e44e092fd07aa0b7c10b800f0cba0f8c11a80231f8a25da006c009089e00a400080250aba2484a0c92fd022a49e46db80a118a2039c2c685d9076a1a74112823504050026000800912f20a94074844f00520f54343820d05264ca42d2923d2c562d3497e802300360e0423b82170f120cc4395846b083a0c8a004c44f00520004012800f0bda008c01989790526043434389c125fa002416f82170cb6505449987df06461c1448f860b0b1a104c207801b008e107408a852f2d2a0602004c68726e9000601280090046005c0068001005a19a40684001800200b6006809d004a005c32d870b0bda002498380228003009400b8009004619a400680170012008c01984eb004a01d43ef891f00a2013ca4e808b0cb21634000803300ea1f7492f802d0a8e0182016c461005a0186547840e80a307bc1f589c10389013e0048023001a013c0448017004a0dcc01185ed0066022403a87df123e02cc3ed8741104201ac1828303046207a402883e700c207fc438810729f901ae011808900d60eb407540b58d061a1c03140b38e221644307406b806601d43ee89d50fb61d043ef882100d6002c030823707ce21c443787ef0aae06b407680b30e0e1344a4d40b380ca01d43eb8c6301662eaca4240b380ca10b426787bd03da07ec40687112d2d0226040826504b209cc3738276810300a414889c105fd002e0058081046e0ca40ff4081ad160f9a035c33302063182027c00d004a005c2f68009004600cc4bb865d129624cc3ef87db0e221c1c385891f125220843a092af0c16022405a892d28fa08d42c782b104fe034402781ff0016018408689770fbe24a432e947d046a1f6c3a0803300c20ccc158827f0bda2084496808912661c2c4a583e910e204143f7404f80660ca4027806b109a0204421880d05de11f4059898081a30f2c1e689c10411013e19483e910e221b442382ef009e0f34014820a809f1fbc0278100816b005c012865d0012008c2f6803312661c2c006809da5fa023e11d82111382087a044c27b04660ac2043c2110052088a040c3df0f8201ae08194dc801b005c012806b0cba002401185ed12ee1f7c48f860b0b1a01943eb951508120034205844511821b543ed8741104224a401989330e161c1c388894b25fa104c207804708ee037c040960106250206019892d28fa08d43e58061056221b4199827f07d101ae01284cd002e0024011803309d6000403582630a92039412981212c020db481d83fd00fb11dc5d4834080d703a497e84eb000201ac32d80810bda1334019854901ca11147a6809f2c0201f4b0084cd0066152407285ed00ca50543eb87db0fba54543a0925f08160034204936f06ba0dd41ab810d01d60dcc06f8179215a018423f8b690f1501ae03284eb000201ac39f870b0ec2143c2f68687025e2794a8a406ba5fa13ac000806b0103090c3739601049a0444192406b899a00cc2a480e5088a17b47a6809f2c0201ac03ec31504460c4c1fe844b066d01ae7a6844d0d0e17b403284eb282a1f7c3eb891f2a2a182c4d2858d0586103c20994810036011c5de405385420c944e48242802f005c0298009004600cc9a08b4c80a7005c004802309d6014c014806b03be093433d810d06e6155c07189c12c562d3402c8243022a0c94a3685c901ea0c3441a857c80d700242758001005213ac95880a10cfe01ac2c592b10cf658ac2d2923d169a006c08e947308562b0c2f4406b854a19fc22988390b164ac433d802901d2169491e8b4d0e56006c235947280a70024132827d2562014c04f808080a70994958858b004600cc27582730aea028403a81bb0fb60844957962b290e0dfc54187d0802f014c004801704be008c019960126de0e4200bc3bf00520ecc0e58017076a0024011844f045208542ac803300ea1f7492f89d507fe4b5c1ee8dad00d60e4481d83fd08ee4fdc171406b80520ecc0048023006601d43ee89d5002e0ed40e592d7021a1a1c2ac925f09d6030424081af022a13e4171877d011e112459a4017804a4bf41128009004650543ef87c501ad002601280092652005c0a48353013a0ed402192fd082608942c68037046a21641094009a652009400b800902760b8c0a494cd072200a40ee806b1b5a01f406883b480fb052400b932919e20894a57821280134ca4012801700d636b40a483b300120e44017803f076a0434a6488111026206c3a092fd082608942c68037046a3a62004c02500d6009400b9329076636b40a48009076a02747a683be80131204004805280d7005c994815902a6051c1c882e3002e4ca41d98107029213ac24082d312fa4abc0ee80dd10260ed4abe89c104290096035802301a60aa409880350902042c012807d0696054c0a382ab01de0d0a03ed329047e0a9c38a80b5068604ec155855714d608b4678825b056d0096069806b00464ca4153812500fa0a6c012407d80d6008c153807d05360aaa03ec06b00464ca406982a9024a0adc15394c7045a08d4098810b090203040aa8207037e06842ab81af022a0d0c04389f115b22b5403e841308b61124044413180d6008c994823f01a60aa41538207037e0b5401794cd007e0adc1558557021a04c401294c7045a)))) (q (q (ReplayFast.packedGroup 6 0x11140a480230066028c00380458dda260c9c8814501f6168c02f8a230a3628ba01cc003041e0a4400282a70292028c01c86ed028a551408689f08073000c10784dd0522001415381490046028c13282d1020e04542a889f1140a13fc991823b035217cc2144037800a0a9c0a480a30522008c01982650006083c19d8199277a05bc0588a1302ba0b42002c003000a083a00cc003041e057cb2e966c800b015c0ef4003800214e401c81c9000601ac08b4003800200e40e481a90a72072c02c802312ee1f7c001823b0cda1f14aa582750e9a193c2e081de80070004027804d0c0200e40e4874d0a1e00dc02c8023000a0a444bb87dd24be028c00184eb03e60f041b9804503be2f3c12a801902c5013e01b8059000a028c011800309d60994053960102860b42026c001007207240ef85c1102d01160fb804506d213ac5338a5b075e1bc4a1488f1108a216c1ac811f09a6058c06082f714b20ca435e404587120e141c58a6714b229943a2967905d900de0d4800500b20a4405184eb006e09942a68b92806f00dc02c8023000a0a440518909007207240008539039618ac287874d145e03ac0b5948b11ea101403384cb09a607e419d403780b2001414880a3000f4d8c1684005800214e403580290072092a001c0390392000429c81cb09d601cc38a8003000e19d400281a9006e01b41d88257008a099422b8423009a0cec1e2835118110136148814105a2041c08a8b16808b0014003803707620a4412b806d000214e40e580730e2a13ac287854d03be11542118573182d00de00081a90a72072c0398003004600cc03a87df0fae1f14914804d067600dc014813904ca58041684037800e000400281a90a72072c0118033000601d43ef87c500e61f5c914804d0676065c38a891f0c1e16340248039039213ac0f983c1052205a4117811304ca257c13a829524ca093c0f3834f122a298c0c9829700b500160008073000e000c29c81cb0e2a00e40e484eb047600dc0119415000a1f7c14880a302d21f141178265034a09c4300828d14c900de003800300e6000429c81cb006e0a4409d833b035204d407b4037800600040398539039600dc132854d05d620444f18a6b067605041684037806e0f44036800100e6001c01c81c90cea14e40e584eb0a5606a42a38aa2806f000403985390396155c07c92d6800f01cc01c81c9000214e408481170052020405483d9000e08ec11a826b0f69001e01c81c9000214e408b8029000613ac003801902cd001e2d580390392000429c81170102042403981cb28fe11dc2ab810d02e1000e00080510006000429c80a9142e0d4c1374003800214e40398039039200a4001823b022e00145808022800b000401482650a72072c38a94150fbe1f7448f88210f8a497c2cf84770352000429c81cb006e06542c683b703bd000e014826500e6000c16881a9000a042400396010045001e04c8910800b000429c81cb04ca1c541528055252222cc92f812a800701cc001802904ca13340008539039600140848775021e008a002c0010a7200a401c81c9054a045a001c0450052099426680010a72072c039871503e60f040028003000e00cc0aa8023076204240d480552522131c45680772452498ca26943703e20cec1a7818905b100e60d480010a72072c01c81090cc2013c148802904ca1c2c948811b116500e6030804f0522026401c88a1047500e60d48061009e0a4404c835300c200e419d804f052200a41328153029a01cc02e82d080c300e419d804f052200a4132854b000214e40e5870b019900e600081f30072013c14880290ec213ac03082d10ae202e4132854b099a000429c81cb0e16008c01980e500e6553c99082fb00d602945308aaf156209149ea95ba80d70004028c1f300a101860278291005209942a584cd000214e40e5870b006a0164a4d802280b3024c000404f83420164027807b00b2013c0d082d100c22a4419d4061800214e414c81ca80b3000429c81cb03e6008cb51810900a30a5c0ef404f8ab21d84000853909d601cc39b83dd00b2013c02882d103b2008a02cc0010a721d8427587370342072c08480a908064a62028c07307ba000429c876109d61cdc0d081cb0e16013c168810700a20de4174823b04ae2c5c9648c0e80a30b442ac80010a72072c43388911819013e0398559000214e40e5870b009e008c4bb8033293603c43ef87dd09960cec43389d501722ed2027c07307ba15640d080010a72072c385876109d600fc027833b017205045cb8b910aee138c1de938f28ee0cf406d404f800214e40e588070351012e2a7873f18ae12cc62e400d801a1a040048b4d2a4a1694a8b962b178e0454025843708b649ec6c6932b058a4b145d385030332145404a827280972d3424184890b4a0a94074868108c22ab402c84fd0c461b7c9a5400d8d020a9407481cf0819002600080250012083c06483c10046003402581cb0cfa54949f8862500e60b4433c823a80970034012800100120324011820f0052028c016c2a5002f00cc0148291021a248416881150ece24144f887df0fb620843e292af03be4bf40d4823b018e552c4fb80730726052c1ce89ff0676283c19a88f70162283423b84a727de103c501804b0b9a1d0a006c009004a0004064802901460a44107800d03964fc40868c26801b) (q (ReplayFast.packedGroup 6 0xc2b581a1000e1134230941d25fa54fc01b8313010e00e410f4017802e000c2b58019089a1184a0e80030ad6005c00c844d08c21964003802d06da0b6c143402d800615ac2268461005a09dc05a8683006e00e6085854f0e7e228c9468b44805b0684010810b046a120c001856b089a11840208071006e4a3424f802d0ba6514a01bc44d083a106c00d8bac805b113441c81a315ed00660d080210076000c2b58253064a006423b802d077e033c33c82a0805b000c2b585ed0cba01d449987db0e0a4abc6f7833f01621ada00cc40f169a163421783be802f005c94180230006306404f856b000e034c1df802d0032014c121815707e60784a3287848033027c1fd8689003100b6001809f005a1a2490d402da506008c0018c19013e15ac029815707e62594acb834c80334c743dc831b06160f3c08c81e2802f20dc0014015842a01a4109401182962b8a003c0030aba001659580088007001400484570052000c10780070022006419c40118006083c003848b008e001400485390396135c0d485f10052008c0518977002e1f7c0e4891f0abe0ee2003c005001214e40e584570006083c26b81a90be200a414881f307820b4408380070046028c4bb87df0fba247c4ea802d00de004400a816b03565b441e885470dd20ee42838049029604b413883d706d601ca016c003041e001401480070522002401189770fba275422b84d703520b44051810703e60f0419d8037002a05ac46d96d12b7a151c4f8890313ee0e743744015800a00a41488107002a000c10784d70012115c2a088770a8e07240d9802d07c6042201bc07302c20d4448395671439001e002802905220b44083800908ae000c10781a90a7207cc038806d0032010c003841900e6105c01b80a905760cecab383510096236cade80390245012e039800500520a441688107001214e40e58003041e21dc08a81c925ba1c345964037800a00a400c8073008601b400484570006083c0d4829127820cecab38351006e042423c85a0806f000c10788a1016e08ea00ac015000a00243a681c90ea61d5429c80290522000c10784d703e6028c0548071003206a40398c1d07ba00dc1688007020e51fc15d92dd0676142c1a88115007301fc5874037800a00a400c8073000606a40048457041e07cc1e0815b0b6e07d45c2833a802b0014004874d039200541688017800a002429c81cb0006083c93b802312ee30c43ef858d0352247c2f8860b0cc2005a00ac00500121d340e487530a72072c01482910182041c00a803700460064039947f0e1a4b7408a8a0e806f00140148291020e00243a681c90ece1f744ea802d28f60422016c005001214e40e58003005a083a00ac00500520a4408380350012000c10781f3078211dc00387670fb64abc9b9833b00de3eea003c0050012000c10781f3078205547dd40058006083c1328005054e05240038015006e00e4168804d03921cfc02780a50216012c2a78051144205fa028cab1142213f425b81d70b2d013e00a923f035200e4168810b000a0a9c132804d03921cfc01b8015000e000c107804f07e6055c12e872f074a0e8c62a8b18809f08ec132804d0392153c01c82d1021600dc23b8007000a0a9c001820f00e626441748a85295e1fe419d87c5027e58145678b83069e0704ac0404d8006083c00a8725000e15b46f7804b800a0a9c0a4803905a20cec0588023006e11dc35b87f70fba50540414039806e000c245820e806f2d3400ac005054e052401181cb000e00cc1328003041e07cc1e080150212029447c80750fbe247c922858d18620b44062807303be009c44381c90d16021200ac005054e072c2f68149004600cc01b8073007200540e4865b2b350056001820f000e15b4a04833b000a0a9c0a48023006601d43eb922904ca135422285ed2a4600542138128807300141538149004601cc001820f000e00cc23b848b05a227243b3810b03921f6c2b692af0d6e4dcc0568b5f067500de001820f000e07cc1e08037110e009c0ef40378006083c00282a70292008c0e580330392196c01b81a9007210849a44039800e000c107896105a2042c00284dd03161d740d48157294e0a9c13281c90e7e0fcc1b482a5034207bc1e593130072243425b83272bd22c845998b41050a0a2424b83e48073000c10784dd000e055ca539313000a062c3ae826503920a9c01c84fd009500e600383f3102a0b841648596806f00141538003041e05240118033067600dc23b848b03b60b4201bc003041e248400282a70396072432d82d10292008c2f68db900f1001e00282a70292000c1078291014600e403980370676052c1c38006806f00e4039811f006d00e600282a704ca0524011803906760a4401980450be606a2022d2e5116900e61488005054e052401180a3006609942228003041e137401c81cb0bda01d43eb804505a2041c026811500ca2414427804f2a8627cc2d1851f1421013e0b580fb2da21444501404d8522000c1078265000a0a9c2228149004600cc0518039039617b402282d1020e01d43eb8065022a2414427804d02d60674b6883cf0a262842026c291000a0a9c0a480230072072c2f6803300ea0134001820f04ca1114051804505a2041c3ee89d506d20454b5e851d0a3e280c508875b0b461492026c2910006083c1328005054e) (ReplayFast.packedGroup 5 0xdc41948013015e061c40481c310b621cc4ed83e704a24efc1094017801600a40088009000603841528bd1049a03a400380ab000a158c01181150cde18ac2278411081e007c00e85a904ce1064398843b13ce005c2978474802f1d9c3ee89d50a8e041c0ec923707a20eb424094470eca2cdc59a84d104410016005800500050046192800b00120e0c003889501b221d2005c007000600441c081fd041a098400b82a9001a042c0118323089a4bf410b921f066200641ea94150fbe1f6c3ee882111821d044ea800b046a006c47180fc8017000c1308323089a00d40858205072e0eac3438f4d013e1184149857513ae4b0c3b083ad02e6002cb1a80fc803717b4001844d088a00f432e82930c6e11cc39f82de8033113433d8b4d0b4a48f400d8bdd083a170c2f4931308d60c3c3958246802f001c0088aa7064500460008011154e0c92008c003249e005c2409601004649d4008858d0006026c00180ff25fa093410e8235077500462408011000603fc129401180065a74a898023013e004200bc00301fe09f200ac00708dd004603884cd002200cc2a38435288e0dd2006d32900060aa407383d4800f001c0068015002e000c595856b0cde4bf407f8019081e4d9405d859b054a03a413e810b26ca008c18f824d043a487c2bf82a1017e0cfa00cc00308a2120c24484fb088218042ff8406802f000c0068b2b08a254fc00380ff003a104c20885a92a2e13fc4b384b501aa470c49a4015801a000c00380ff06490046001845108c6025c230400d800600642268025000e13ac00680232652077407392fd08b254fc1da80150449003603880030032113400b8011001a2f52008c003000e006400b8115004204342268025005a2ab4013821504be0e4439f92fd034e0894171921f00de36b41008010804f001c00b80190042000c0868115005a0a94074844d155a00cc41c80250bda4bf4013868708c2151c5ee85bf006e0dfc12c87670cb61f745dc893313aa1da40d940378006006422684610a8e001c00b8021021a04540168aad004a30fc1ca821f0afe487cb6883e104d205ac140814b18ce04ca016c00300e2113441c80a108ca01040d189f68043000c0038019089a009400b837504e604540108071021600b4a9f83b305fe1cfc32d8bb90d0e00dc05088a31421006600b8019049900b600b8007000600341134019802e04540868025000e0c9400192fd043a09f400c8413081e49d400f8477004625f43c4833f054217dc0a5880106be4eec1214019806a000c97e821d0b1a16941df800f0bda008c022921f00f20cfc150865b1002090a00bc025002e006497e821c8033))) (q (ReplayFast.packedGroup 4 0x4bf4116831715520872003c00b0006001c04f924f0001002e00382a5001600045e883be8017001c15280e900024bf44bb87df0f8a0a5c15280e909d60014001831f043a0a2c048954a800f001c00583b3000200a4002838d077d002e000800b002200cc01482770a92133407281210742098c00280472076104c550807c802300a400189770fbe1f7448f925f128600141c68005048600c481d400b86f6000a003c00712ee1f7492f87df0f8a155c005801104260fdc1ff800525fa40ec2d4822508ee121c44f80df27ee08fc12f938905c500462c689770fba497c3ef8557000a5a8c28c92fd207611dc06f93f7011e00ecaa381b507f20d1c550832e80174cc40024007800a0ed402392e112ee1f7492f85570342001400196970e16018c81d89c108ee10fa002c00b0012001c0028003002203841528bd1064500460038005001600240fe8aa906450016001800b00122cac0058009000a000c99480290022158c009847725fa0054b4e801705fe0ecc17e866103a9005e0018563020e090c1df802b04a5004e9b28005800a151c01180030016002433780110052143c00380ab01c20a945e887670fba2754126923702d6004c7e58477002d004e0ec87670fba275491b83ad020e497c3ed92af0fbe1f1401a944711ee032c27c89810862) (q (ReplayFast.packedGroup 3 0x183c1e992fd07fa085c19880c306590036b6b8002801700041918aa70013001c019800100520a4c086800900065a7c16f80750fba2754a3d832317a20eaa003c005000205540118007041a07f4006845d0002008c003800d0c5e0c8a003c9210009000600583ff000e008c0008aa9077d002e00580070046055400080050006533400781b115520932007c003000a00bc00782631552094a007c003021a2cac2a38005005e19bc0fb812708a200fc209859b0b1a40ec247848708ee53342758235208205c400782dd059e02344f382670e9208ac2ba400f8a8e0014001815902820bc405e83488017001c0118003001e) (ReplayFast.packedGroup 1 0x962b000900060028921000200240058323000e0f541548005008e000c209858d01e60eac00682930bda00cc13081fd12ee1f7c3eb891f25ca)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38244 : (runProg 6 (evenMask 217) (s38244,get4 s38244 0) p38244).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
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
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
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
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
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
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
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
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3895 := (m.poolC true [7] [4, 32] 1 0 (by decide))
  have Z3899 := (m.poolC true [11] [4, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [4, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [4, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 49] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4261 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4279 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6103 := (m.poolC false [6, 9] [58] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [58] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [58] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6147 := (m.poolC false [6, 45] [58] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 46] [24] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6151 := (m.poolC false [6, 46] [58] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 63] [24] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6167 := (m.poolC false [6, 63] [58] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [58] 0 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [58] 0 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 20] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 45] [58] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [58] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6419 := (m.poolC false [20, 39] [58] 0 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6429 := (m.poolC false [20, 46] [24] 0 0 (by decide))
  have Z6431 := (m.poolC false [20, 46] [58] 0 0 (by decide))
  have Z6432 := (m.poolC false [20, 46] [58] 0 1 (by decide))
  have Z6437 := (m.poolC false [20, 53] [24] 0 0 (by decide))
  have Z6439 := (m.poolC false [20, 53] [58] 0 0 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 54] [58] 0 1 (by decide))
  have Z6445 := (m.poolC false [20, 63] [24] 0 0 (by decide))
  have Z6447 := (m.poolC false [20, 63] [58] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [58] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6529 := (m.poolC false [29, 63] [24] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 63] [58] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 46] [24] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 46] [58] 0 0 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [58] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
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
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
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
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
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
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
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
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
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
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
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
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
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
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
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
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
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
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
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
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h4 h8 h14 h22 h36 h38 h44 h68 h71 h85 h98 h102 h108 h116
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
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
  have u100 := (R u36 Z1818 36)
  have u35 := (R u44 (R u36 (R u4 Z1827 4) 36) 44)
  have u40 := (R u44 (R u36 (R u4 Z1836 4) 36) 44)
  have u52 := (R u44 (R u36 (R u4 Z1838 4) 36) 44)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s38244 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3445,Z7301,(R u1 Z3 1)⟩,⟨(R Z905 u22 22),(R Z4742 u8 8),Z7836,(R Z905 u22 22)⟩,⟨Z1655,(R Z5441 u22 22),Z1655,Z1655⟩,⟨(R u101 Z2740 101),Z6701,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z294,Z3670,(R Z7412 u85 85),Z294⟩,⟨Z1158,(R Z4835 u8 8),Z1158,Z1158⟩,⟨(R u44 Z2130 44),(R Z6072 u40 40),(R u44 Z2130 44),(R u44 Z2130 44)⟩,⟨Z2901,(R Z6973 u35 35),Z2901,Z2901⟩⟩,⟨⟨(R u4 Z567 4),Z3931,(R Z7533 u35 35),(R u4 Z567 4)⟩,⟨Z1358,Z4943,Z1358,Z1358⟩,⟨Z2371,(R Z6264 u40 40),Z2371,Z2371⟩,⟨(R u121 Z3149 121),(R Z7076 u71 71),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z742,Z4222,(R Z7655 u35 35),Z742⟩,⟨Z1530,(R Z5111 u14 14),Z1530,Z1530⟩,⟨(R u121 Z2516 121),Z6470,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3281,Z7186,Z3281,Z3281⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3495,(R Z7327 u85 85),(R u65 Z22 65)⟩,⟨(R u27 Z954 27),(R (R Z4759 u8 8) u14 14),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R (R Z1815 u97 97) u100 100),(R Z5506 u22 22),(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,⟨Z2797,(R Z6899 u71 71),Z2797,Z2797⟩⟩,⟨⟨(R (R Z400 u68 68) u71 71),Z3776,(R Z7435 u35 35),(R (R Z400 u68 68) u71 71)⟩,⟨(R Z1199 u71 71),(R Z4858 u8 8),(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨(R Z2220 u108 108),(R Z6116 u71 71),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2940 121),(R Z7006 u35 35),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z634,(R Z4018 u8 8),Z7564,Z634⟩,⟨(R u91 Z1391 91),Z4978,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2401,Z6330,Z2401,Z2401⟩,⟨Z3194,(R (R Z7096 u71 71) u85 85),Z3194,Z3194⟩⟩,⟨⟨Z777,(R Z4327 u22 22),Z7687,Z777⟩,⟨Z1549,(R Z5215 u22 22),Z1549,Z1549⟩,⟨(R u98 Z2577 98),(R Z6503 u40 40),(R u98 Z2577 98),(R u98 Z2577 98)⟩,⟨Z3303,Z7209,Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3551,Z7352,(R u65 Z67 65)⟩,⟨Z1026,(R Z4781 u8 8),Z1026,Z1026⟩,⟨(R (R u101 (R Z1904 u97 97) 101) u102 102),Z5736,(R (R u101 (R Z1904 u97 97) 101) u102 102),(R (R u101 (R Z1904 u97 97) 101) u102 102)⟩,⟨Z2837,Z6929,Z2837,Z2837⟩⟩,⟨⟨Z459,Z3824,(R Z7467 u40 40),Z459⟩,⟨Z1238,(R Z4901 u8 8),Z1238,Z1238⟩,⟨(R u44 (R u36 Z2240 36) 44),(R Z6148 u71 71),(R u44 (R u36 Z2240 36) 44),(R u44 (R u36 Z2240 36) 44)⟩,⟨(R u121 Z2974 121),Z7035,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z702,Z4074,(R Z7586 u85 85),Z702⟩,⟨(R u91 Z1423 91),Z5035,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2432,Z6379,Z2432,Z2432⟩,⟨Z3232,(R (R Z7119 u35 35) u71 71),Z3232,Z3232⟩⟩,⟨⟨Z810,Z4526,Z7725,Z810⟩,⟨(R u91 Z1585 91),Z5345,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u116 Z2626 116),(R Z6580 u35 35),(R u116 Z2626 116),(R u116 Z2626 116)⟩,⟨Z3323,Z7236,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R (R u4 Z162 4) u8 8),Z3598,Z7390,(R (R u4 Z162 4) u8 8)⟩,⟨Z1138,(R (R Z4806 u8 8) u22 22),Z1138,Z1138⟩,⟨(R (R Z2058 u100 100) u102 102),Z5870,(R (R Z2058 u100 100) u102 102),(R (R Z2058 u100 100) u102 102)⟩,⟨Z2874,(R Z6951 u40 40),Z2874,Z2874⟩⟩,⟨⟨Z509,Z3866,(R Z7499 u85 85),Z509⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z4919 u14 14),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u101 Z2316 101),(R Z6199 u35 35),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7054 u71 71),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z718,(R Z4146 u14 14),(R Z7622 u85 85),Z718⟩,⟨(R Z1495 u85 85),(R (R Z5073 u14 14) u22 22),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2465,(R Z6431 u85 85),Z2465,Z2465⟩,⟨Z3264,(R (R Z7150 u40 40) u71 71),Z3264,Z3264⟩⟩,⟨⟨Z827,Z4710,(R Z7790 u35 35),Z827⟩,⟨Z1625,Z5385,Z1625,Z1625⟩,⟨(R u116 Z2695 116),(R Z6621 u40 40),(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3380,(R Z7269 u40 40),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3462,(R Z7307 u85 85),(R u1 Z9 1)⟩,⟨Z914,(R Z4746 u8 8),Z7846,Z914⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z5452 u22 22),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R Z2774 u38 38),Z6710,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R Z298 u102 102),Z3742,(R Z7418 u85 85),(R Z298 u102 102)⟩,⟨Z1163,(R Z4843 u8 8),Z1163,Z1163⟩,⟨(R u98 Z2160 98),Z6092,(R u98 Z2160 98),(R u98 Z2160 98)⟩,⟨Z2905,Z6979,Z2905,Z2905⟩⟩,⟨⟨(R u44 Z578 44),(R (R Z3979 u8 8) u14 14),(R Z7540 u40 40),(R u44 Z578 44)⟩,⟨(R u91 Z1378 91),Z4949,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2379 u102 102),Z6285,(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨Z3169,(R Z7081 u71 71),Z3169,Z3169⟩⟩,⟨⟨Z751,Z4239,(R Z7661 u40 40),Z751⟩,⟨Z1534,(R Z5135 u14 14),Z1534,Z1534⟩,⟨(R u121 Z2532 121),Z6486,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3285,Z7190,Z3285,Z3285⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3512,Z7332,(R u65 Z28 65)⟩,⟨(R u91 Z977 91),(R (R Z4764 u8 8) u14 14),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1880 37),Z5538,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R Z2805 u102 102),(R Z6904 u85 85),(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨(R (R Z404 u68 68) u71 71),Z3789,Z7441,(R (R Z404 u68 68) u71 71)⟩,⟨Z1208,(R Z4883 u8 8),Z1208,Z1208⟩,⟨(R u44 Z2226 44),(R Z6124 u71 71),(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u121 Z2944 121),(R Z7011 u40 40),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z643 u14 14),(R Z4034 u8 8),(R (R Z7569 u35 35) u85 85),(R Z643 u14 14)⟩,⟨(R u27 Z1395 27),Z4989,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2407,Z6342,Z2407,Z2407⟩,⟨Z3200,(R (R Z7102 u71 71) u85 85),Z3200,Z3200⟩⟩,⟨⟨Z796,Z4374,(R Z7702 u35 35),Z796⟩,⟨(R u27 Z1554 27),(R Z5315 u22 22),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u116 (R u98 Z2581 98) 116),Z6514,(R u116 (R u98 Z2581 98) 116),(R u116 (R u98 Z2581 98) 116)⟩,⟨Z3307,(R (R Z7218 u35 35) u85 85),Z3307,Z3307⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3568,(R Z7367 u35 35),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1057,(R Z4785 u8 8),Z1057,Z1057⟩,⟨(R u37 Z1974 37),Z5750,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2847,Z6934,Z2847,Z2847⟩⟩,⟨⟨(R Z481 u14 14),Z3829,Z7478,(R Z481 u14 14)⟩,⟨Z1243,(R Z4905 u14 14),Z1243,Z1243⟩,⟨(R u44 Z2246 44),(R Z6158 u71 71),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u121 Z2978 121),(R Z7039 u71 71),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z706,Z4106,(R (R Z7600 u35 35) u85 85),Z706⟩,⟨(R u91 Z1427 91),Z5052,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u44 Z2436 44),Z6392,(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3239,(R Z7125 u71 71),Z3239,Z3239⟩⟩,⟨⟨Z815,Z4546,Z7732,Z815⟩,⟨(R u91 Z1592 91),Z5352,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2646,(R Z6590 u35 35),Z2646,Z2646⟩,⟨Z3339,Z7243,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3604,Z7397,(R u37 (R u1 Z212 1) 37)⟩,⟨(R Z1142 u85 85),(R Z4813 u8 8),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R (R Z2063 u100 100) u102 102),(R Z6030 u71 71),(R (R Z2063 u100 100) u102 102),(R (R Z2063 u100 100) u102 102)⟩,⟨Z2888,Z6957,Z2888,Z2888⟩⟩,⟨⟨(R u27 Z518 27),Z3875,(R Z7504 u40 40),(R u27 Z518 27)⟩,⟨Z1324,Z4926,Z1324,Z1324⟩,⟨Z2325,Z6210,Z2325,Z2325⟩,⟨(R Z3101 u108 108),(R (R Z7059 u35 35) u71 71),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z723,(R Z4162 u14 14),(R Z7630 u85 85),Z723⟩,⟨Z1500,(R Z5077 u14 14),Z1500,Z1500⟩,⟨Z2475,(R Z6441 u85 85),Z2475,Z2475⟩,⟨Z3268,(R Z7161 u71 71),Z3268,Z3268⟩⟩,⟨⟨(R u1 Z833 1),Z4719,(R Z7803 u40 40),(R u1 Z833 1)⟩,⟨Z1629,Z5394,Z1629,Z1629⟩,⟨(R u116 (R Z2699 u100 100) 116),(R Z6626 u40 40),(R u116 (R Z2699 u100 100) 116),(R u116 (R Z2699 u100 100) 116)⟩,⟨Z3386,Z7280,Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3470,Z7314,(R u1 Z13 1)⟩,⟨Z932,(R Z4750 u8 8),Z932,Z932⟩,⟨(R (R (R u98 (R Z1760 u97 97) 98) u100 100) u102 102),(R Z5463 u22 22),(R (R (R u98 (R Z1760 u97 97) 98) u100 100) u102 102),(R (R (R u98 (R Z1760 u97 97) 98) u100 100) u102 102)⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z6887 u71 71),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨(R Z322 u8 8),Z3747,Z7423,(R Z322 u8 8)⟩,⟨Z1170,(R Z4848 u8 8),Z1170,Z1170⟩,⟨(R Z2166 u108 108),Z6098,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u57 Z2929 57),(R Z6984 u40 40),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z603,(R (R Z3991 u8 8) u22 22),(R Z7545 u40 40),Z603⟩,⟨(R u91 Z1382 91),(R Z4955 u22 22),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2383,Z6302,Z2383,Z2383⟩,⟨Z3175,(R (R Z7086 u35 35) u71 71),Z3175,Z3175⟩⟩,⟨⟨Z760,Z4261,(R Z7666 u40 40),Z760⟩,⟨Z1539,(R Z5146 u14 14),Z1539,Z1539⟩,⟨Z2559,Z6491,Z2559,Z2559⟩,⟨Z3294,Z7196,Z3294,Z3294⟩⟩⟩,⟨⟨⟨Z35,Z3522,Z7341,Z35⟩,⟨(R u4 Z992 4),(R (R Z4769 u8 8) u22 22),(R u4 Z992 4),(R u4 Z992 4)⟩,⟨(R u37 Z1885 37),Z5594,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2815,Z6914,Z2815,Z2815⟩⟩,⟨⟨(R u1 Z411 1),Z3813,(R Z7455 u35 35),(R u1 Z411 1)⟩,⟨(R (R Z1224 u8 8) u22 22),(R Z4888 u8 8),(R (R Z1224 u8 8) u22 22),(R (R Z1224 u8 8) u22 22)⟩,⟨(R u44 Z2230 44),(R (R Z6136 u35 35) u71 71),(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u57 Z2949 57),Z7022,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z666,(R Z4043 u8 8),(R Z7575 u85 85),Z666⟩,⟨(R u27 Z1399 27),Z5008,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2415,Z6356,Z2415,Z2415⟩,⟨Z3205,(R Z7107 u71 71),Z3205,Z3205⟩⟩,⟨⟨(R Z802 u8 8),Z4414,(R Z7707 u40 40),(R Z802 u8 8)⟩,⟨(R u27 Z1564 27),(R Z5325 u22 22),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u98 Z2587 98),Z6525,(R u98 Z2587 98),(R u98 Z2587 98)⟩,⟨Z3311,(R Z7224 u85 85),Z3311,Z3311⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3575,(R Z7372 u40 40),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z1067 u22 22),(R Z4795 u8 8),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨(R u101 Z1987 101),Z5813,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨Z2855,Z6941,Z2855,Z2855⟩⟩,⟨⟨Z495,Z3837,Z7487,Z495⟩,⟨Z1252,(R Z4909 u14 14),Z1252,Z1252⟩,⟨(R u37 Z2284 37),(R Z6165 u71 71),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 Z2982 121),(R (R Z7044 u35 35) u71 71),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z710,(R Z4122 u14 14),(R (R Z7606 u40 40) u85 85),Z710⟩,⟨Z1455,(R (R Z5058 u14 14) u22 22),Z1455,Z1455⟩,⟨(R u44 Z2442 44),(R Z6402 u85 85),(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3247,(R (R Z7139 u35 35) u71 71),Z3247,Z3247⟩⟩,⟨⟨Z819,Z4614,(R (R Z7774 u35 35) u40 40),Z819⟩,⟨Z1606,Z5362,Z1606,Z1606⟩,⟨(R u116 Z2678 116),(R Z6599 u35 35),(R u116 Z2678 116),(R u116 Z2678 116)⟩,⟨Z3353,(R (R Z7257 u35 35) u40 40),Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z247,Z3616,(R Z7402 u35 35),Z247⟩,⟨(R Z1146 u85 85),(R Z4821 u8 8),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u121 Z2102 121),Z6040,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u116 Z2892 116),(R (R Z6962 u35 35) u85 85),(R u116 Z2892 116),(R u116 Z2892 116)⟩⟩,⟨⟨(R u91 Z544 91),Z3882,Z7510,(R u91 Z544 91)⟩,⟨Z1331,Z4933,Z1331,Z1331⟩,⟨(R Z2350 u38 38),Z6226,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u57 Z3118 57),(R Z7066 u71 71),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z729,(R Z4182 u14 14),(R Z7635 u40 40),Z729⟩,⟨Z1513,(R Z5086 u14 14),Z1513,Z1513⟩,⟨(R Z2482 u108 108),(R Z6447 u85 85),(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3272,(R Z7166 u71 71),Z3272,Z3272⟩⟩,⟨⟨(R u65 Z859 65),(R (R Z4733 u8 8) u14 14),(R Z7809 u40 40),(R u65 Z859 65)⟩,⟨Z1644,Z5416,Z1644,Z1644⟩,⟨(R u37 Z2710 37),Z6666,(R u37 Z2710 37),(R u37 Z2710 37)⟩,⟨Z3412,Z7285,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3488,(R Z7321 u85 85),(R u1 Z18 1)⟩,⟨Z936,(R (R Z4754 u8 8) u14 14),Z936,Z936⟩,⟨Z1811,(R Z5493 u22 22),Z1811,Z1811⟩,⟨Z2786,(R (R Z6893 u40 40) u71 71),Z2786,Z2786⟩⟩,⟨⟨Z393,Z3754,Z7429,Z393⟩,⟨(R (R Z1195 u71 71) u85 85),(R Z4854 u8 8),(R (R Z1195 u71 71) u85 85),(R (R Z1195 u71 71) u85 85)⟩,⟨Z2207,(R Z6106 u71 71),Z2207,Z2207⟩,⟨(R u121 Z2933 121),Z6991,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R Z615 u68 68) u108 108),(R Z4003 u8 8),Z7556,(R (R Z615 u68 68) u108 108)⟩,⟨(R u91 Z1387 91),(R Z4965 u22 22),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2392,(R Z6318 u40 40),Z2392,Z2392⟩,⟨Z3181,(R Z7092 u71 71),Z3181,Z3181⟩⟩,⟨⟨(R Z772 u71 71),Z4301,Z7680,(R Z772 u71 71)⟩,⟨Z1543,(R Z5177 u14 14),Z1543,Z1543⟩,⟨(R u116 Z2568 116),(R Z6499 u35 35),(R u116 Z2568 116),(R u116 Z2568 116)⟩,⟨Z3298,Z7203,Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3545,Z7347,(R u1 Z40 1)⟩,⟨(R u4 Z1006 4),(R Z4773 u8 8),(R u4 Z1006 4),(R u4 Z1006 4)⟩,⟨(R u101 Z1897 101),Z5721,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2829,(R Z6919 u85 85),Z2829,Z2829⟩⟩,⟨⟨(R u65 Z437 65),Z3818,(R Z7460 u35 35),(R u65 Z437 65)⟩,⟨Z1229,(R Z4897 u8 8),Z1229,Z1229⟩,⟨(R u44 (R u36 Z2234 36) 44),(R (R Z6140 u40 40) u71 71),(R u44 (R u36 Z2234 36) 44),(R u44 (R u36 Z2234 36) 44)⟩,⟨(R u57 Z2953 57),Z7028,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z698,Z4054,(R (R Z7580 u40 40) u85 85),Z698⟩,⟨(R u27 Z1403 27),Z5029,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2427,(R Z6371 u40 40),Z2427,Z2427⟩,⟨Z3209,(R Z7113 u71 71),Z3209,Z3209⟩⟩,⟨⟨Z806,Z4498,Z7720,Z806⟩,⟨(R u27 Z1571 27),Z5338,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R (R Z2618 u35 35) u52 52),Z6532,(R (R Z2618 u35 35) u52 52),(R (R Z2618 u35 35) u52 52)⟩,⟨Z3315,(R Z7230 u40 40),Z3315,Z3315⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3589,Z7385,(R u65 Z130 65)⟩,⟨Z1134,(R (R Z4800 u8 8) u22 22),Z1134,Z1134⟩,⟨Z2045,Z5832,Z2045,Z2045⟩,⟨Z2859,(R Z6946 u85 85),Z2859,Z2859⟩⟩,⟨⟨Z504,Z3859,(R (R Z7493 u40 40) u85 85),Z504⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z4914 u14 14),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u101 Z2307 101),Z6177,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7050 u71 71),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z714,(R (R Z4131 u14 14) u22 22),(R (R Z7611 u40 40) u85 85),Z714⟩,⟨Z1470,(R Z5066 u14 14),Z1470,Z1470⟩,⟨Z2451,(R (R Z6418 u40 40) u85 85),Z2451,Z2451⟩,⟨Z3259,(R (R Z7144 u35 35) u71 71),Z3259,Z3259⟩⟩,⟨⟨Z823,Z4642,(R Z7785 u35 35),Z823⟩,⟨Z1620,Z5371,Z1620,Z1620⟩,⟨(R u116 Z2686 116),(R Z6610 u40 40),(R u116 Z2686 116),(R u116 Z2686 116)⟩,⟨Z3373,(R Z7263 u35 35),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R (R (R Z272 u14 14) u22 22) u38 38),Z3661,Z7408,(R (R (R Z272 u14 14) u22 22) u38 38)⟩,⟨Z1152,(R Z4826 u8 8),Z1152,Z1152⟩,⟨(R u44 Z2118 44),Z6054,(R u44 Z2118 44),(R u44 Z2118 44)⟩,⟨(R u116 Z2896 116),(R Z6968 u85 85),(R u116 Z2896 116),(R u116 Z2896 116)⟩⟩,⟨⟨(R u91 Z555 91),Z3890,Z7517,(R u91 Z555 91)⟩,⟨Z1354,Z4938,Z1354,Z1354⟩,⟨(R (R Z2355 u14 14) u38 38),Z6236,(R (R Z2355 u14 14) u38 38),(R (R Z2355 u14 14) u38 38)⟩,⟨(R u121 Z3138 121),(R Z7070 u71 71),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z734,Z4202,Z7641,Z734⟩,⟨(R (R Z1526 u14 14) u22 22),(R Z5102 u14 14),(R (R Z1526 u14 14) u22 22),(R (R Z1526 u14 14) u22 22)⟩,⟨(R Z2486 u108 108),(R Z6461 u40 40),(R Z2486 u108 108),(R Z2486 u108 108)⟩,⟨Z3276,Z7176,Z3276,Z3276⟩⟩,⟨⟨Z885,(R Z4737 u8 8),(R Z7816 u40 40),Z885⟩,⟨Z1651,(R Z5427 u22 22),Z1651,Z1651⟩,⟨(R u101 Z2729 101),Z6678,(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3418,(R Z7294 u85 85),Z3418,Z3418⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3446,Z7302,(R u1 Z5 1)⟩,⟨(R Z906 u22 22),(R Z4743 u8 8),Z7840,(R Z906 u22 22)⟩,⟨Z1656,(R Z5443 u22 22),Z1656,Z1656⟩,⟨(R Z2748 u85 85),Z6702,(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R Z295 u102 102),Z3683,(R (R Z7414 u35 35) u85 85),(R Z295 u102 102)⟩,⟨Z1160,(R Z4836 u8 8),Z1160,Z1160⟩,⟨(R u98 Z2148 98),Z6078,(R u98 Z2148 98),(R u98 Z2148 98)⟩,⟨(R u116 Z2902 116),(R Z6974 u40 40),(R u116 Z2902 116),(R u116 Z2902 116)⟩⟩,⟨⟨(R u4 Z570 4),(R Z3974 u8 8),(R Z7534 u35 35),(R u4 Z570 4)⟩,⟨(R u27 Z1364 27),Z4945,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2374,Z6270,Z2374,Z2374⟩,⟨(R u121 Z3150 121),(R Z7077 u71 71),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z744,Z4226,(R Z7657 u35 35),Z744⟩,⟨Z1531,(R Z5120 u14 14),Z1531,Z1531⟩,⟨(R u121 Z2519 121),Z6476,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3282,Z7187,Z3282,Z3282⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3496,(R Z7329 u85 85),(R u65 Z24 65)⟩,⟨Z959,(R (R Z4760 u8 8) u14 14),Z959,Z959⟩,⟨(R Z1817 u97 97),(R Z5507 u22 22),(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R Z2800 u102 102),(R Z6900 u71 71),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R (R Z401 u68 68) u71 71),Z3778,(R Z7436 u40 40),(R (R Z401 u68 68) u71 71)⟩,⟨(R (R Z1200 u71 71) u85 85),(R Z4868 u8 8),(R (R Z1200 u71 71) u85 85),(R (R Z1200 u71 71) u85 85)⟩,⟨(R Z2221 u108 108),(R (R Z6118 u71 71) u85 85),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z2941 121),(R Z7007 u35 35),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z639 u14 14),(R Z4022 u8 8),Z7565,(R Z639 u14 14)⟩,⟨(R u91 Z1392 91),Z4979,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2403,Z6338,Z2403,Z2403⟩,⟨Z3197,(R (R (R Z7098 u35 35) u71 71) u85 85),Z3197,Z3197⟩⟩,⟨⟨Z783,(R Z4342 u22 22),(R (R Z7697 u35 35) u40 40),Z783⟩,⟨Z1550,Z5261,Z1550,Z1550⟩,⟨(R u116 Z2578 116),(R Z6504 u40 40),(R u116 Z2578 116),(R u116 Z2578 116)⟩,⟨Z3304,Z7212,Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3563,(R (R Z7362 u35 35) u40 40),(R u98 (R u65 Z68 65) 98)⟩,⟨(R u116 Z1028 116),(R Z4782 u8 8),(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1958,Z5747,Z1958,Z1958⟩,⟨Z2839,Z6930,Z2839,Z2839⟩⟩,⟨⟨Z462,Z3825,Z7474,Z462⟩,⟨Z1239,(R Z4902 u8 8),Z1239,Z1239⟩,⟨(R u44 (R u36 Z2241 36) 44),(R Z6149 u71 71),(R u44 (R u36 Z2241 36) 44),(R u44 (R u36 Z2241 36) 44)⟩,⟨(R u121 Z2975 121),Z7036,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z703,Z4078,(R Z7587 u85 85),Z703⟩,⟨(R u91 Z1424 91),Z5039,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2433,Z6380,Z2433,Z2433⟩,⟨Z3233,(R (R Z7120 u40 40) u71 71),Z3233,Z3233⟩⟩,⟨⟨Z811,Z4538,Z7726,Z811⟩,⟨(R u91 Z1586 91),Z5349,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u116 Z2630 116),(R Z6581 u35 35),(R u116 Z2630 116),(R u116 Z2630 116)⟩,⟨Z3325,Z7237,Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z194,Z3599,Z7391,Z194⟩,⟨Z1139,(R (R Z4809 u8 8) u22 22),Z1139,Z1139⟩,⟨(R (R Z2059 u100 100) u102 102),Z5871,(R (R Z2059 u100 100) u102 102),(R (R Z2059 u100 100) u102 102)⟩,⟨(R (R Z2882 u40 40) u52 52),Z6953,(R (R Z2882 u40 40) u52 52),(R (R Z2882 u40 40) u52 52)⟩⟩,⟨⟨Z510,Z3868,(R Z7500 u85 85),Z510⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z4920 u14 14),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z2317 101),(R Z6200 u35 35),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3052,(R (R Z7055 u71 71) u85 85),Z3052,Z3052⟩⟩,⟨⟨Z719,(R Z4147 u14 14),(R Z7624 u85 85),Z719⟩,⟨Z1496,(R Z5074 u14 14),Z1496,Z1496⟩,⟨Z2469,(R Z6432 u85 85),Z2469,Z2469⟩,⟨Z3265,(R (R Z7151 u40 40) u71 71),Z3265,Z3265⟩⟩,⟨⟨Z828,Z4714,(R Z7794 u35 35),Z828⟩,⟨Z1626,Z5387,Z1626,Z1626⟩,⟨(R u116 (R Z2696 u100 100) 116),(R Z6622 u40 40),(R u116 (R Z2696 u100 100) 116),(R u116 (R Z2696 u100 100) 116)⟩,⟨Z3382,(R Z7270 u40 40),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3463,Z7308,(R u1 Z10 1)⟩,⟨Z927,(R Z4747 u8 8),Z7848,Z927⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z5460 u22 22),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z6884 u71 71),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨Z318,Z3743,(R Z7420 u85 85),Z318⟩,⟨Z1164,(R Z4845 u8 8),Z1164,Z1164⟩,⟨(R u98 Z2161 98),Z6093,(R u98 Z2161 98),(R u98 Z2161 98)⟩,⟨Z2909,Z6980,Z2909,Z2909⟩⟩,⟨⟨(R u44 (R u4 Z580 4) 44),(R Z3982 u8 8),(R Z7541 u40 40),(R u44 (R u4 Z580 4) 44)⟩,⟨(R u91 Z1379 91),(R Z4952 u22 22),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2380 u102 102),Z6290,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3172,(R (R Z7082 u71 71) u85 85),Z3172,Z3172⟩⟩,⟨⟨Z753,Z4242,(R Z7662 u40 40),Z753⟩,⟨Z1536,(R Z5137 u14 14),Z1536,Z1536⟩,⟨(R Z2537 u97 97),Z6488,(R Z2537 u97 97),(R Z2537 u97 97)⟩,⟨Z3291,Z7191,Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3517,(R Z7334 u35 35),(R u65 Z29 65)⟩,⟨(R u91 Z980 91),(R (R Z4765 u8 8) u14 14),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1881 37),Z5540,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2806,(R Z6908 u35 35),Z2806,Z2806⟩⟩,⟨⟨(R Z405 u68 68),Z3792,Z7442,(R Z405 u68 68)⟩,⟨Z1210,(R Z4885 u8 8),Z1210,Z1210⟩,⟨(R u44 Z2227 44),(R Z6126 u71 71),(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u121 Z2945 121),(R Z7013 u40 40),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z644,(R Z4035 u8 8),(R (R Z7570 u40 40) u85 85),Z644⟩,⟨(R u27 Z1396 27),Z4991,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2409,Z6344,Z2409,Z2409⟩,⟨Z3202,(R (R Z7104 u71 71) u85 85),Z3202,Z3202⟩⟩,⟨⟨(R (R Z798 u8 8) u14 14),Z4378,(R Z7703 u35 35),(R (R Z798 u8 8) u14 14)⟩,⟨(R u27 Z1558 27),(R Z5316 u22 22),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u116 (R u98 Z2583 98) 116),Z6516,(R u116 (R u98 Z2583 98) 116),(R u116 (R u98 Z2583 98) 116)⟩,⟨Z3308,(R (R Z7219 u40 40) u85 85),Z3308,Z3308⟩⟩⟩,⟨⟨⟨Z88,Z3570,(R Z7368 u35 35),Z88⟩,⟨(R Z1063 u22 22),(R Z4787 u8 8),(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨(R (R Z1983 u35 35) u40 40),Z5751,(R (R Z1983 u35 35) u40 40),(R (R Z1983 u35 35) u40 40)⟩,⟨Z2852,(R Z6937 u35 35),Z2852,Z2852⟩⟩,⟨⟨(R Z482 u14 14),Z3830,Z7480,(R Z482 u14 14)⟩,⟨Z1244,(R (R Z4906 u14 14) u22 22),Z1244,Z1244⟩,⟨Z2276,(R Z6160 u71 71),Z2276,Z2276⟩,⟨(R u121 Z2979 121),(R (R Z7040 u71 71) u85 85),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z707,Z4110,(R (R Z7602 u35 35) u85 85),Z707⟩,⟨(R u91 Z1428 91),Z5053,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2438,Z6393,Z2438,Z2438⟩,⟨Z3240,(R Z7126 u71 71),Z3240,Z3240⟩⟩,⟨⟨Z816,Z4550,(R (R Z7770 u35 35) u40 40),Z816⟩,⟨(R u91 Z1596 91),Z5356,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u116 Z2674 116),(R Z6592 u35 35),(R u116 Z2674 116),(R u116 Z2674 116)⟩,⟨Z3341,Z7245,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z213 1) 37),Z3613,(R Z7398 u85 85),(R u37 (R u1 Z213 1) 37)⟩,⟨(R Z1143 u85 85),(R Z4814 u8 8),(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u121 Z2093 121),(R Z6032 u71 71),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2889,Z6958,Z2889,Z2889⟩⟩,⟨⟨(R u27 Z522 27),Z3879,Z7506,(R u27 Z522 27)⟩,⟨Z1328,Z4928,Z1328,Z1328⟩,⟨Z2329,Z6214,Z2329,Z2329⟩,⟨Z3105,(R (R Z7060 u40 40) u71 71),Z3105,Z3105⟩⟩,⟨⟨Z724,(R Z4163 u14 14),(R Z7631 u85 85),Z724⟩,⟨Z1501,(R Z5081 u14 14),Z1501,Z1501⟩,⟨Z2476,(R Z6442 u85 85),Z2476,Z2476⟩,⟨Z3269,(R Z7162 u71 71),Z3269,Z3269⟩⟩,⟨⟨(R u1 Z836 1),Z4722,(R Z7805 u40 40),(R u1 Z836 1)⟩,⟨Z1630,Z5400,Z1630,Z1630⟩,⟨Z2700,Z6654,Z2700,Z2700⟩,⟨Z3388,Z7281,Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3471,Z7317,(R u1 Z15 1)⟩,⟨Z933,(R (R Z4751 u8 8) u14 14),Z933,Z933⟩,⟨(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u102 102),(R Z5490 u22 22),(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u102 102),(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u102 102)⟩,⟨Z2781,(R (R Z6888 u71 71) u85 85),Z2781,Z2781⟩⟩,⟨⟨(R Z323 u8 8),Z3749,(R Z7425 u35 35),(R Z323 u8 8)⟩,⟨Z1173,(R Z4850 u8 8),Z1173,Z1173⟩,⟨Z2170,(R Z6101 u71 71),Z2170,Z2170⟩,⟨(R u121 Z2930 121),Z6987,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z612 u68 68),(R Z3994 u8 8),Z7552,(R Z612 u68 68)⟩,⟨(R u91 Z1383 91),(R Z4962 u22 22),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2385,(R Z6314 u35 35),Z2385,Z2385⟩,⟨Z3177,(R (R Z7087 u40 40) u71 71),Z3177,Z3177⟩⟩,⟨⟨Z763,Z4263,Z7675,Z763⟩,⟨Z1540,(R Z5165 u14 14),Z1540,Z1540⟩,⟨(R (R Z2564 u34 34) u52 52),Z6492,(R (R Z2564 u34 34) u52 52),(R (R Z2564 u34 34) u52 52)⟩,⟨Z3295,Z7199,Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3524,Z7342,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z995 4),(R Z4770 u8 8),(R u4 Z995 4),(R u4 Z995 4)⟩,⟨(R (R u37 Z1888 37) u38 38),Z5595,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2823,Z6915,Z2823,Z2823⟩⟩,⟨⟨(R u1 Z415 1),Z3814,(R Z7456 u35 35),(R u1 Z415 1)⟩,⟨(R (R Z1225 u8 8) u22 22),(R Z4891 u8 8),(R (R Z1225 u8 8) u22 22),(R (R Z1225 u8 8) u22 22)⟩,⟨(R u44 (R u36 Z2231 36) 44),(R (R Z6137 u40 40) u71 71),(R u44 (R u36 Z2231 36) 44),(R u44 (R u36 Z2231 36) 44)⟩,⟨(R u57 Z2950 57),Z7024,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z668,(R Z4046 u8 8),(R Z7576 u85 85),Z668⟩,⟨(R u27 Z1400 27),Z5011,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2417,(R Z6366 u35 35),Z2417,Z2417⟩,⟨Z3206,(R (R Z7109 u35 35) u71 71),Z3206,Z3206⟩⟩,⟨⟨(R (R Z803 u8 8) u14 14),Z4442,(R Z7709 u40 40),(R (R Z803 u8 8) u14 14)⟩,⟨(R u27 Z1565 27),(R Z5326 u22 22),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2594,Z6529,Z2594,Z2594⟩,⟨Z3312,(R Z7225 u85 85),Z3312,Z3312⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3577,(R Z7374 u40 40),(R u1 Z99 1)⟩,⟨Z1068,(R Z4797 u8 8),Z1068,Z1068⟩,⟨(R u101 Z1995 101),Z5816,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2856,Z6943,Z2856,Z2856⟩⟩,⟨⟨Z497,Z3841,Z7488,Z497⟩,⟨Z1254,(R Z4910 u14 14),Z1254,Z1254⟩,⟨(R u37 Z2285 37),(R Z6166 u71 71),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7045 u40 40) u71 71),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z711,(R Z4123 u14 14),(R (R Z7607 u40 40) u85 85),Z711⟩,⟨Z1461,(R Z5059 u14 14),Z1461,Z1461⟩,⟨Z2445,(R Z6404 u85 85),Z2445,Z2445⟩,⟨Z3251,(R (R Z7140 u35 35) u71 71),Z3251,Z3251⟩⟩,⟨⟨Z820,Z4622,(R (R Z7775 u35 35) u40 40),Z820⟩,⟨Z1614,Z5364,Z1614,Z1614⟩,⟨(R u116 Z2680 116),(R Z6600 u35 35),(R u116 Z2680 116),(R u116 Z2680 116)⟩,⟨Z3355,(R Z7259 u35 35),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R (R (R Z269 u8 8) u14 14) u38 38),Z3618,(R Z7403 u40 40),(R (R (R Z269 u8 8) u14 14) u38 38)⟩,⟨Z1147,(R Z4823 u8 8),Z1147,Z1147⟩,⟨(R u121 Z2106 121),Z6042,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2893,(R (R Z6963 u40 40) u85 85),Z2893,Z2893⟩⟩,⟨⟨(R u91 Z548 91),Z3883,Z7511,(R u91 Z548 91)⟩,⟨Z1345,Z4934,Z1345,Z1345⟩,⟨(R (R Z2351 u14 14) u38 38),Z6228,(R (R Z2351 u14 14) u38 38),(R (R Z2351 u14 14) u38 38)⟩,⟨(R u121 Z3132 121),(R Z7067 u71 71),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z731,(R Z4186 u14 14),Z7637,Z731⟩,⟨(R (R Z1521 u14 14) u22 22),(R Z5087 u14 14),(R (R Z1521 u14 14) u22 22),(R (R Z1521 u14 14) u22 22)⟩,⟨(R Z2483 u108 108),Z6450,(R Z2483 u108 108),(R Z2483 u108 108)⟩,⟨Z3273,(R Z7170 u71 71),Z3273,Z3273⟩⟩,⟨⟨(R u65 Z866 65),(R Z4734 u8 8),(R Z7810 u40 40),(R u65 Z866 65)⟩,⟨Z1646,Z5417,Z1646,Z1646⟩,⟨(R u37 Z2716 37),Z6668,(R u37 Z2716 37),(R u37 Z2716 37)⟩,⟨Z3413,Z7290,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3489,(R (R Z7323 u35 35) u85 85),(R u65 Z19 65)⟩,⟨(R u27 Z938 27),(R (R Z4755 u8 8) u14 14),(R u27 Z938 27),(R u27 Z938 27)⟩,⟨(R (R Z1812 u97 97) u100 100),(R Z5503 u22 22),(R (R Z1812 u97 97) u100 100),(R (R Z1812 u97 97) u100 100)⟩,⟨Z2788,(R Z6895 u71 71),Z2788,Z2788⟩⟩,⟨⟨Z394,Z3756,Z7431,Z394⟩,⟨(R Z1196 u85 85),(R Z4855 u8 8),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2214,(R Z6110 u71 71),Z2214,Z2214⟩,⟨(R u121 Z2934 121),(R (R Z7001 u35 35) u40 40),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R Z616 u68 68) u108 108),(R Z4006 u8 8),Z7558,(R (R Z616 u68 68) u108 108)⟩,⟨(R u91 Z1388 91),Z4968,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2394,(R Z6319 u40 40),Z2394,Z2394⟩,⟨Z3187,(R Z7093 u71 71),Z3187,Z3187⟩⟩,⟨⟨(R Z774 u71 71),Z4303,Z7681,(R Z774 u71 71)⟩,⟨Z1544,Z5201,Z1544,Z1544⟩,⟨(R u116 (R u98 Z2570 98) 116),(R Z6500 u35 35),(R u116 (R u98 Z2570 98) 116),(R u116 (R u98 Z2570 98) 116)⟩,⟨Z3299,Z7204,Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3546,Z7348,(R u1 Z41 1)⟩,⟨(R Z1011 u52 52),(R Z4775 u8 8),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u101 Z1901 101),Z5723,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2830,(R Z6923 u35 35),Z2830,Z2830⟩⟩,⟨⟨(R u65 Z441 65),Z3820,(R Z7462 u40 40),(R u65 Z441 65)⟩,⟨Z1230,(R Z4898 u8 8),Z1230,Z1230⟩,⟨(R u44 Z2235 44),(R Z6145 u71 71),(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u57 Z2955 57),Z7029,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z699,(R Z4062 u22 22),(R Z7582 u85 85),Z699⟩,⟨(R u27 Z1404 27),Z5032,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2429,(R Z6372 u40 40),Z2429,Z2429⟩,⟨Z3210,(R Z7115 u71 71),Z3210,Z3210⟩⟩,⟨⟨Z807,Z4506,Z7721,Z807⟩,⟨(R u27 Z1572 27),Z5339,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R (R Z2619 u35 35) u52 52),(R (R Z6570 u35 35) u40 40),(R (R Z2619 u35 35) u52 52),(R (R Z2619 u35 35) u52 52)⟩,⟨Z3316,Z7232,Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u71 71),Z3591,Z7386,(R (R Z139 u68 68) u71 71)⟩,⟨Z1135,(R (R Z4801 u8 8) u22 22),Z1135,Z1135⟩,⟨Z2046,Z5849,Z2046,Z2046⟩,⟨Z2861,Z6947,Z2861,Z2861⟩⟩,⟨⟨Z506,Z3860,(R Z7495 u85 85),Z506⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z4915 u14 14),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u101 Z2310 101),Z6178,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7051 u71 71),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z715,(R Z4134 u14 14),(R Z7618 u85 85),Z715⟩,⟨Z1476,(R Z5069 u14 14),Z1476,Z1476⟩,⟨(R u44 Z2454 44),(R (R Z6419 u40 40) u85 85),(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨Z3260,(R (R Z7146 u40 40) u71 71),Z3260,Z3260⟩⟩,⟨⟨Z824,Z4662,(R Z7786 u35 35),Z824⟩,⟨Z1621,Z5372,Z1621,Z1621⟩,⟨(R u116 Z2688 116),(R Z6612 u40 40),(R u116 Z2688 116),(R u116 Z2688 116)⟩,⟨Z3375,(R Z7264 u35 35),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z284,Z3663,Z7409,Z284⟩,⟨Z1155,(R Z4827 u8 8),Z1155,Z1155⟩,⟨(R u44 Z2121 44),(R Z6066 u35 35),(R u44 Z2121 44),(R u44 Z2121 44)⟩,⟨(R u116 Z2897 116),(R Z6969 u85 85),(R u116 Z2897 116),(R u116 Z2897 116)⟩⟩,⟨⟨(R u91 Z557 91),(R Z3895 u8 8),Z7519,(R u91 Z557 91)⟩,⟨Z1355,Z4939,Z1355,Z1355⟩,⟨Z2356,Z6238,Z2356,Z2356⟩,⟨(R u121 Z3142 121),(R Z7071 u71 71),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z735,Z4206,Z7642,Z735⟩,⟨Z1527,(R Z5103 u14 14),Z1527,Z1527⟩,⟨(R Z2487 u108 108),(R Z6462 u40 40),(R Z2487 u108 108),(R Z2487 u108 108)⟩,⟨Z3277,(R Z7179 u35 35),Z3277,Z3277⟩⟩,⟨⟨Z887,(R Z4738 u8 8),(R Z7817 u40 40),Z887⟩,⟨Z1652,(R Z5428 u22 22),Z1652,Z1652⟩,⟨(R u101 Z2732 101),Z6681,(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3420,Z7295,Z3420,Z3420⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3447,Z7304,(R u1 Z6 1)⟩,⟨(R Z908 u22 22),(R Z4744 u8 8),Z7841,(R Z908 u22 22)⟩,⟨Z1657,(R Z5447 u22 22),Z1657,Z1657⟩,⟨Z2753,Z6704,Z2753,Z2753⟩⟩,⟨⟨(R Z296 u102 102),Z3684,(R (R Z7415 u40 40) u85 85),(R Z296 u102 102)⟩,⟨Z1161,(R Z4837 u8 8),Z1161,Z1161⟩,⟨Z2150,Z6082,Z2150,Z2150⟩,⟨(R u116 Z2903 116),Z6976,(R u116 Z2903 116),(R u116 Z2903 116)⟩⟩,⟨⟨(R u44 (R u4 Z574 4) 44),(R Z3975 u8 8),(R Z7536 u35 35),(R u44 (R u4 Z574 4) 44)⟩,⟨(R u27 Z1371 27),Z4946,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R Z2376 u102 102),Z6274,(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨Z3158,(R Z7079 u71 71),Z3158,Z3158⟩⟩,⟨⟨Z747,Z4227,(R Z7658 u35 35),Z747⟩,⟨Z1532,(R Z5127 u14 14),Z1532,Z1532⟩,⟨(R u121 Z2525 121),Z6482,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3283,Z7188,Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3498,(R Z7330 u85 85),(R u65 Z25 65)⟩,⟨(R u91 Z967 91),(R (R Z4761 u8 8) u14 14),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 Z1878 37),(R Z5508 u22 22),(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R Z2802 u102 102),Z6902,(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨(R (R Z402 u68 68) u71 71),Z3786,Z7438,(R (R Z402 u68 68) u71 71)⟩,⟨Z1201,(R Z4872 u8 8),Z1201,Z1201⟩,⟨(R u44 Z2224 44),(R (R Z6120 u71 71) u85 85),(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u121 Z2942 121),(R Z7008 u35 35),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z640 u14 14),(R Z4026 u8 8),Z7566,(R Z640 u14 14)⟩,⟨(R u91 Z1393 91),Z4980,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2404,Z6340,Z2404,Z2404⟩,⟨Z3198,(R (R (R Z7099 u40 40) u71 71) u85 85),Z3198,Z3198⟩⟩,⟨⟨Z784,(R Z4355 u22 22),(R Z7699 u35 35),Z784⟩,⟨Z1552,(R Z5313 u22 22),Z1552,Z1552⟩,⟨(R u116 (R u98 Z2579 98) 116),Z6510,(R u116 (R u98 Z2579 98) 116),(R u116 (R u98 Z2579 98) 116)⟩,⟨Z3305,Z7213,Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3564,(R Z7364 u35 35),(R u65 Z69 65)⟩,⟨(R u116 Z1033 116),(R Z4783 u8 8),(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R u37 Z1972 37),Z5748,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2840,Z6932,Z2840,Z2840⟩⟩,⟨⟨Z475,Z3826,Z7476,Z475⟩,⟨Z1241,(R Z4903 u8 8),Z1241,Z1241⟩,⟨(R u44 Z2242 44),(R Z6150 u71 71),(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 Z2976 121),(R Z7037 u71 71),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z704,Z4090,(R (R (R Z7597 u35 35) u40 40) u85 85),Z704⟩,⟨(R u91 Z1425 91),Z5041,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2434,Z6382,Z2434,Z2434⟩,⟨Z3234,(R Z7122 u71 71),Z3234,Z3234⟩⟩,⟨⟨Z812,Z4539,Z7730,Z812⟩,⟨(R u91 Z1590 91),Z5350,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2632,(R Z6583 u35 35),Z2632,Z2632⟩,⟨Z3326,(R Z7239 u35 35),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3602,Z7395,(R u37 (R u1 Z201 1) 37)⟩,⟨Z1140,(R (R Z4811 u8 8) u22 22),Z1140,Z1140⟩,⟨(R (R Z2060 u100 100) u102 102),Z5872,(R (R Z2060 u100 100) u102 102),(R (R Z2060 u100 100) u102 102)⟩,⟨(R (R Z2884 u40 40) u52 52),Z6954,(R (R Z2884 u40 40) u52 52),(R (R Z2884 u40 40) u52 52)⟩⟩,⟨⟨Z511,Z3873,Z7501,Z511⟩,⟨Z1307,Z4921,Z1307,Z1307⟩,⟨(R u101 Z2320 101),(R Z6202 u40 40),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R Z3074 u52 52),(R Z7056 u71 71),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z720,(R Z4154 u14 14),(R Z7625 u85 85),Z720⟩,⟨(R Z1498 u85 85),(R Z5075 u14 14),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2470,(R Z6437 u85 85),Z2470,Z2470⟩,⟨Z3266,(R Z7158 u71 71),Z3266,Z3266⟩⟩,⟨⟨Z829,Z4715,(R Z7795 u35 35),Z829⟩,⟨Z1627,Z5389,Z1627,Z1627⟩,⟨(R u116 (R Z2697 u100 100) 116),(R Z6623 u40 40),(R u116 (R Z2697 u100 100) 116),(R u116 (R Z2697 u100 100) 116)⟩,⟨Z3384,(R Z7271 u40 40),Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3465,Z7309,(R u1 Z11 1)⟩,⟨Z930,(R Z4748 u8 8),Z7852,Z930⟩,⟨(R u98 Z1758 98),(R Z5461 u22 22),(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z6885 u71 71),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨Z320,Z3745,(R Z7421 u85 85),Z320⟩,⟨Z1167,(R Z4846 u8 8),Z1167,Z1167⟩,⟨Z2162,Z6094,Z2162,Z2162⟩,⟨(R u57 Z2915 57),Z6981,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u44 (R u4 Z583 4) 44),(R Z3986 u8 8),(R Z7543 u40 40),(R u44 (R u4 Z583 4) 44)⟩,⟨(R u91 Z1380 91),(R Z4953 u22 22),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2381 u102 102),Z6294,(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨Z3173,(R Z7083 u71 71),Z3173,Z3173⟩⟩,⟨⟨Z754,Z4246,(R Z7664 u40 40),Z754⟩,⟨Z1537,(R Z5141 u14 14),Z1537,Z1537⟩,⟨Z2541,Z6489,Z2541,Z2541⟩,⟨Z3292,(R Z7193 u35 35),Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3519,(R Z7335 u40 40),(R u65 Z31 65)⟩,⟨Z989,(R (R Z4766 u8 8) u14 14),Z989,Z989⟩,⟨(R u37 Z1882 37),Z5568,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2811,(R Z6909 u40 40),Z2811,Z2811⟩⟩,⟨⟨Z406,Z3810,Z7443,Z406⟩,⟨Z1219,(R Z4886 u8 8),Z1219,Z1219⟩,⟨(R u44 (R u36 Z2228 36) 44),(R (R Z6134 u35 35) u71 71),(R u44 (R u36 Z2228 36) 44),(R u44 (R u36 Z2228 36) 44)⟩,⟨Z2946,(R Z7014 u40 40),Z2946,Z2946⟩⟩,⟨⟨Z647,(R Z4038 u8 8),(R Z7572 u85 85),Z647⟩,⟨(R u27 Z1397 27),Z5000,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2411,Z6346,Z2411,Z2411⟩,⟨Z3203,(R (R Z7105 u71 71) u85 85),Z3203,Z3203⟩⟩,⟨⟨(R (R Z799 u8 8) u14 14),Z4394,(R Z7704 u35 35),(R (R Z799 u8 8) u14 14)⟩,⟨(R u27 Z1559 27),(R Z5320 u22 22),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u98 Z2584 98),Z6522,(R u98 Z2584 98),(R u98 Z2584 98)⟩,⟨Z3309,(R Z7221 u85 85),Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3572,(R Z7369 u35 35),(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z1065 u22 22),(R Z4788 u8 8),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨(R u101 Z1985 101),Z5752,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨Z2853,(R Z6938 u40 40),Z2853,Z2853⟩⟩,⟨⟨(R Z484 u14 14),Z3833,Z7481,(R Z484 u14 14)⟩,⟨Z1246,(R Z4907 u14 14),Z1246,Z1246⟩,⟨(R u37 Z2278 37),(R Z6162 u71 71),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2980 121),(R Z7041 u71 71),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z708,Z4114,(R (R Z7603 u35 35) u85 85),Z708⟩,⟨(R u91 Z1430 91),Z5054,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2439,Z6394,Z2439,Z2439⟩,⟨Z3245,(R Z7127 u71 71),Z3245,Z3245⟩⟩,⟨⟨Z817,Z4594,(R (R Z7771 u35 35) u40 40),Z817⟩,⟨(R u91 Z1597 91),Z5360,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u116 Z2675 116),(R Z6596 u35 35),(R u116 Z2675 116),(R u116 Z2675 116)⟩,⟨Z3351,Z7246,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z3614,Z7399,(R u101 (R u65 Z227 65) 101)⟩,⟨(R Z1144 u85 85),(R Z4815 u8 8),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u121 Z2096 121),Z6034,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u116 Z2890 116),(R Z6959 u85 85),(R u116 Z2890 116),(R u116 Z2890 116)⟩⟩,⟨⟨(R u27 Z524 27),Z3880,Z7507,(R u27 Z524 27)⟩,⟨Z1329,Z4929,Z1329,Z1329⟩,⟨Z2332,Z6222,Z2332,Z2332⟩,⟨(R u57 Z3106 57),(R Z7062 u71 71),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z726,(R Z4174 u14 14),(R Z7632 u85 85),Z726⟩,⟨Z1504,(R Z5084 u14 14),Z1504,Z1504⟩,⟨Z2477,(R Z6444 u85 85),Z2477,Z2477⟩,⟨Z3270,(R Z7164 u71 71),Z3270,Z3270⟩⟩,⟨⟨(R u1 Z840 1),Z4726,(R Z7806 u40 40),(R u1 Z840 1)⟩,⟨Z1631,Z5401,Z1631,Z1631⟩,⟨(R u37 Z2703 37),Z6662,(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3390,Z7282,Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3472,Z7318,(R u1 Z16 1)⟩,⟨Z934,(R (R Z4752 u8 8) u14 14),Z934,Z934⟩,⟨(R (R u98 (R Z1762 u97 97) 98) u100 100),(R Z5491 u22 22),(R (R u98 (R Z1762 u97 97) 98) u100 100),(R (R u98 (R Z1762 u97 97) 98) u100 100)⟩,⟨Z2783,(R Z6889 u71 71),Z2783,Z2783⟩⟩,⟨⟨(R Z324 u8 8),Z3750,(R Z7426 u40 40),(R Z324 u8 8)⟩,⟨Z1181,(R Z4851 u8 8),Z1181,Z1181⟩,⟨(R u44 Z2171 44),(R Z6102 u71 71),(R u44 Z2171 44),(R u44 Z2171 44)⟩,⟨(R u121 Z2931 121),Z6989,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R (R Z613 u68 68) u108 108),(R Z3998 u8 8),Z7554,(R (R Z613 u68 68) u108 108)⟩,⟨(R u91 Z1384 91),(R Z4963 u22 22),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2388,(R Z6316 u35 35),Z2388,Z2388⟩,⟨Z3178,(R Z7089 u71 71),Z3178,Z3178⟩⟩,⟨⟨Z766,Z4271,Z7676,Z766⟩,⟨Z1541,(R Z5171 u14 14),Z1541,Z1541⟩,⟨(R (R Z2565 u34 34) u52 52),(R Z6497 u35 35),(R (R Z2565 u34 34) u52 52),(R (R Z2565 u34 34) u52 52)⟩,⟨Z3296,Z7200,Z3296,Z3296⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3525,(R Z7344 u35 35),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z1001 4),(R Z4771 u8 8),(R u4 Z1001 4),(R u4 Z1001 4)⟩,⟨(R u101 Z1895 101),Z5601,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2824,Z6917,Z2824,Z2824⟩⟩,⟨⟨(R u1 Z417 1),Z3816,(R Z7458 u35 35),(R u1 Z417 1)⟩,⟨(R (R Z1227 u8 8) u22 22),(R Z4892 u8 8),(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,⟨(R u44 (R u36 Z2232 36) 44),(R (R Z6138 u40 40) u71 71),(R u44 (R u36 Z2232 36) 44),(R u44 (R u36 Z2232 36) 44)⟩,⟨(R u57 Z2951 57),Z7025,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z669,(R Z4050 u14 14),(R Z7577 u85 85),Z669⟩,⟨(R u27 Z1401 27),Z5025,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2418,(R Z6369 u40 40),Z2418,Z2418⟩,⟨Z3207,(R (R Z7110 u40 40) u71 71),Z3207,Z3207⟩⟩,⟨⟨Z804,Z4470,(R Z7710 u40 40),Z804⟩,⟨(R u27 Z1566 27),Z5329,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2607,Z6530,Z2607,Z2607⟩,⟨Z3313,Z7227,Z3313,Z3313⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3578,(R Z7375 u40 40),(R u1 Z100 1)⟩,⟨Z1132,(R Z4798 u8 8),Z1132,Z1132⟩,⟨(R u101 Z1996 101),Z5820,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2857,Z6944,Z2857,Z2857⟩⟩,⟨⟨Z498,Z3854,(R Z7489 u85 85),Z498⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z4912 u14 14),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u37 Z2291 37),(R Z6167 u71 71),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7047 u71 71),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z712,(R Z4127 u14 14),(R (R Z7609 u40 40) u85 85),Z712⟩,⟨Z1467,(R Z5062 u14 14),Z1467,Z1467⟩,⟨(R u44 Z2447 44),(R (R Z6414 u35 35) u85 85),(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3257,(R (R Z7142 u35 35) u71 71),Z3257,Z3257⟩⟩,⟨⟨Z821,Z4634,(R Z7782 u35 35),Z821⟩,⟨Z1616,Z5366,Z1616,Z1616⟩,⟨(R u116 Z2682 116),(R Z6606 u40 40),(R u116 Z2682 116),(R u116 Z2682 116)⟩,⟨Z3357,(R Z7260 u35 35),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R (R (R Z270 u8 8) u22 22) u38 38),Z3619,Z7405,(R (R (R Z270 u8 8) u22 22) u38 38)⟩,⟨Z1148,(R Z4824 u8 8),Z1148,Z1148⟩,⟨(R Z2112 u97 97),Z6046,(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨Z2894,(R Z6965 u85 85),Z2894,Z2894⟩⟩,⟨⟨(R u91 Z550 91),Z3884,(R Z7514 u40 40),(R u91 Z550 91)⟩,⟨Z1347,Z4935,Z1347,Z1347⟩,⟨(R (R Z2353 u14 14) u38 38),Z6230,(R (R Z2353 u14 14) u38 38),(R (R Z2353 u14 14) u38 38)⟩,⟨(R u121 Z3136 121),(R Z7068 u71 71),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z732,(R Z4194 u22 22),Z7638,Z732⟩,⟨(R (R Z1524 u14 14) u22 22),(R (R Z5090 u14 14) u22 22),(R (R Z1524 u14 14) u22 22),(R (R Z1524 u14 14) u22 22)⟩,⟨(R Z2484 u108 108),Z6452,(R Z2484 u108 108),(R Z2484 u108 108)⟩,⟨Z3274,(R Z7171 u71 71),Z3274,Z3274⟩⟩,⟨⟨(R Z878 u85 85),(R Z4735 u8 8),(R Z7811 u40 40),(R Z878 u85 85)⟩,⟨Z1648,(R Z5420 u22 22),Z1648,Z1648⟩,⟨(R u37 Z2719 37),Z6670,(R u37 Z2719 37),(R u37 Z2719 37)⟩,⟨Z3415,Z7292,Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3491,(R (R Z7324 u40 40) u85 85),(R u65 Z20 65)⟩,⟨(R u27 Z941 27),(R (R Z4756 u8 8) u14 14),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R (R Z1813 u97 97) u100 100),(R Z5504 u22 22),(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,⟨Z2792,(R Z6896 u71 71),Z2792,Z2792⟩⟩,⟨⟨Z395,Z3757,Z7432,Z395⟩,⟨(R (R Z1197 u71 71) u85 85),(R Z4856 u8 8),(R (R Z1197 u71 71) u85 85),(R (R Z1197 u71 71) u85 85)⟩,⟨(R Z2217 u108 108),(R Z6111 u71 71),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2937 121),(R Z7003 u35 35),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R (R Z617 u68 68) u108 108),(R Z4007 u8 8),Z7559,(R (R Z617 u68 68) u108 108)⟩,⟨(R u91 Z1389 91),Z4972,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2395,(R Z6320 u40 40),Z2395,Z2395⟩,⟨Z3188,(R Z7094 u71 71),Z3188,Z3188⟩⟩,⟨⟨(R Z775 u71 71),(R Z4314 u22 22),Z7685,(R Z775 u71 71)⟩,⟨Z1546,Z5206,Z1546,Z1546⟩,⟨(R u116 Z2571 116),(R Z6501 u40 40),(R u116 Z2571 116),(R u116 Z2571 116)⟩,⟨Z3301,(R Z7206 u35 35),Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3547,Z7350,(R u1 Z43 1)⟩,⟨Z1016,(R Z4777 u8 8),Z1016,Z1016⟩,⟨(R u101 Z1902 101),Z5724,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2834,(R Z6924 u40 40),Z2834,Z2834⟩⟩,⟨⟨(R u65 Z443 65),Z3822,(R Z7465 u40 40),(R u65 Z443 65)⟩,⟨Z1231,(R Z4899 u8 8),Z1231,Z1231⟩,⟨(R u44 (R u36 Z2237 36) 44),(R Z6146 u71 71),(R u44 (R u36 Z2237 36) 44),(R u44 (R u36 Z2237 36) 44)⟩,⟨(R u57 Z2956 57),Z7030,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z700,Z4066,(R Z7583 u85 85),Z700⟩,⟨(R u91 Z1421 91),Z5033,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2430,Z6377,Z2430,Z2430⟩,⟨Z3211,(R Z7116 u71 71),Z3211,Z3211⟩⟩,⟨⟨Z808,Z4518,Z7722,Z808⟩,⟨(R u91 Z1580 91),Z5340,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u116 Z2621 116),(R (R Z6572 u35 35) u40 40),(R u116 Z2621 116),(R u116 Z2621 116)⟩,⟨Z3317,Z7233,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3595,Z7387,(R u4 Z149 4)⟩,⟨Z1136,(R (R Z4802 u8 8) u22 22),Z1136,Z1136⟩,⟨Z2047,Z5851,Z2047,Z2047⟩,⟨Z2863,Z6948,Z2863,Z2863⟩⟩,⟨⟨Z507,Z3861,(R Z7496 u85 85),Z507⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z4917 u14 14),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u101 Z2311 101),Z6179,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7052 u71 71),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z716,(R Z4138 u14 14),(R Z7620 u85 85),Z716⟩,⟨Z1483,(R Z5071 u14 14),Z1483,Z1483⟩,⟨Z2463,(R (R Z6420 u40 40) u85 85),Z2463,Z2463⟩,⟨Z3262,(R (R Z7147 u40 40) u71 71),Z3262,Z3262⟩⟩,⟨⟨Z825,Z4666,(R Z7788 u35 35),Z825⟩,⟨Z1622,Z5382,Z1622,Z1622⟩,⟨(R u116 Z2691 116),(R Z6618 u40 40),(R u116 Z2691 116),(R u116 Z2691 116)⟩,⟨Z3376,(R Z7266 u40 40),Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z285,Z3666,Z7410,Z285⟩,⟨Z1156,(R Z4833 u8 8),Z1156,Z1156⟩,⟨Z2124,(R Z6068 u35 35),Z2124,Z2124⟩,⟨(R u116 Z2898 116),(R Z6970 u85 85),(R u116 Z2898 116),(R u116 Z2898 116)⟩⟩,⟨⟨(R u91 Z558 91),Z3899,Z7521,(R u91 Z558 91)⟩,⟨Z1356,Z4940,Z1356,Z1356⟩,⟨Z2367,(R Z6244 u85 85),Z2367,Z2367⟩,⟨(R u121 Z3143 121),(R (R Z7073 u35 35) u71 71),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z738,Z4210,(R (R Z7652 u35 35) u40 40),Z738⟩,⟨Z1528,(R Z5104 u14 14),Z1528,Z1528⟩,⟨(R u57 Z2490 57),(R Z6463 u40 40),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3279,(R Z7180 u40 40),Z3279,Z3279⟩⟩,⟨⟨Z898,(R Z4739 u8 8),Z7834,Z898⟩,⟨Z1653,(R Z5431 u22 22),Z1653,Z1653⟩,⟨(R u101 Z2734 101),Z6682,(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3441,(R Z7298 u35 35),Z3441,Z3441⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3449,Z7305,(R u1 Z7 1)⟩,⟨(R Z909 u22 22),(R Z4745 u8 8),Z7842,(R Z909 u22 22)⟩,⟨Z1658,(R Z5450 u22 22),Z1658,Z1658⟩,⟨Z2764,Z6706,Z2764,Z2764⟩⟩,⟨⟨(R Z297 u102 102),Z3727,(R Z7417 u85 85),(R Z297 u102 102)⟩,⟨Z1162,(R Z4838 u8 8),Z1162,Z1162⟩,⟨(R u98 Z2152 98),Z6090,(R u98 Z2152 98),(R u98 Z2152 98)⟩,⟨(R u116 Z2904 116),Z6977,(R u116 Z2904 116),(R u116 Z2904 116)⟩⟩,⟨⟨(R u4 Z576 4),(R (R Z3978 u8 8) u14 14),(R Z7537 u35 35),(R u4 Z576 4)⟩,⟨(R u27 Z1377 27),Z4948,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2377 u102 102),Z6282,(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨Z3166,(R Z7080 u71 71),Z3166,Z3166⟩⟩,⟨⟨Z750,Z4238,(R Z7659 u35 35),Z750⟩,⟨Z1533,(R Z5131 u14 14),Z1533,Z1533⟩,⟨(R u121 Z2529 121),Z6485,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3284,(R Z7189 u85 85),Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3508,(R Z7331 u85 85),(R u65 Z26 65)⟩,⟨(R u91 Z971 91),(R (R Z4763 u8 8) u14 14),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1879 37),Z5521,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R Z2803 u102 102),Z6903,(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨(R Z403 u71 71),Z3787,Z7439,(R Z403 u71 71)⟩,⟨Z1206,(R Z4873 u8 8),Z1206,Z1206⟩,⟨(R u44 (R u36 Z2225 36) 44),(R Z6122 u71 71),(R u44 (R u36 Z2225 36) 44),(R u44 (R u36 Z2225 36) 44)⟩,⟨(R u121 Z2943 121),(R Z7010 u40 40),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z642 u14 14),(R Z4027 u8 8),(R Z7567 u85 85),(R Z642 u14 14)⟩,⟨Z1394,Z4987,Z1394,Z1394⟩,⟨Z2406,Z6341,Z2406,Z2406⟩,⟨Z3199,(R (R Z7101 u71 71) u85 85),Z3199,Z3199⟩⟩,⟨⟨Z787,Z4370,(R Z7700 u35 35),Z787⟩,⟨Z1553,(R Z5314 u22 22),Z1553,Z1553⟩,⟨(R u116 Z2580 116),Z6512,(R u116 Z2580 116),(R u116 Z2580 116)⟩,⟨Z3306,(R Z7215 u85 85),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3566,(R Z7365 u35 35),(R u98 (R u65 Z70 65) 98)⟩,⟨(R Z1036 u68 68),(R (R Z4784 u8 8) u22 22),(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R u37 Z1973 37),Z5749,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2841,(R Z6933 u85 85),Z2841,Z2841⟩⟩,⟨⟨(R Z480 u14 14),Z3828,Z7477,(R Z480 u14 14)⟩,⟨Z1242,(R Z4904 u14 14),Z1242,Z1242⟩,⟨(R u44 (R u36 Z2243 36) 44),(R Z6151 u71 71),(R u44 (R u36 Z2243 36) 44),(R u44 (R u36 Z2243 36) 44)⟩,⟨(R u121 Z2977 121),(R Z7038 u71 71),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z705,Z4094,(R (R Z7599 u35 35) u85 85),Z705⟩,⟨(R u91 Z1426 91),Z5051,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2435,Z6390,Z2435,Z2435⟩,⟨Z3236,(R Z7123 u71 71),Z3236,Z3236⟩⟩,⟨⟨Z814,Z4542,Z7731,Z814⟩,⟨(R u91 Z1591 91),Z5351,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2639,(R Z6589 u35 35),Z2639,Z2639⟩,⟨Z3327,(R Z7240 u40 40),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3603,Z7396,(R u37 (R u1 Z207 1) 37)⟩,⟨Z1141,(R (R Z4812 u8 8) u22 22),Z1141,Z1141⟩,⟨(R Z2061 u102 102),Z5946,(R Z2061 u102 102),(R Z2061 u102 102)⟩,⟨(R u116 Z2886 116),Z6956,(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨Z512,Z3874,(R Z7503 u35 35),Z512⟩,⟨Z1321,(R Z4922 u22 22),Z1321,Z1321⟩,⟨(R u101 Z2322 101),(R Z6204 u40 40),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u116 Z3096 116),(R Z7057 u71 71),(R u116 Z3096 116),(R u116 Z3096 116)⟩⟩,⟨⟨Z721,(R Z4158 u14 14),(R Z7626 u85 85),Z721⟩,⟨(R Z1499 u85 85),(R Z5076 u14 14),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2471,(R Z6439 u85 85),Z2471,Z2471⟩,⟨Z3267,(R Z7160 u71 71),Z3267,Z3267⟩⟩,⟨⟨Z830,Z4718,(R Z7796 u35 35),Z830⟩,⟨Z1628,Z5390,Z1628,Z1628⟩,⟨(R u116 (R Z2698 u100 100) 116),(R Z6624 u40 40),(R u116 (R Z2698 u100 100) 116),(R u116 (R Z2698 u100 100) 116)⟩,⟨Z3385,Z7278,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3469,(R Z7312 u40 40),(R u1 Z12 1)⟩,⟨Z931,(R Z4749 u8 8),Z931,Z931⟩,⟨(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u102 102),(R Z5462 u22 22),(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u102 102),(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u102 102)⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6886 u71 71),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R Z321 u8 8),Z3746,(R Z7422 u85 85),(R Z321 u8 8)⟩,⟨Z1168,(R Z4847 u8 8),Z1168,Z1168⟩,⟨(R u98 Z2163 98),Z6096,(R u98 Z2163 98),(R u98 Z2163 98)⟩,⟨(R u57 Z2916 57),(R Z6983 u35 35),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z592,(R (R Z3990 u8 8) u22 22),(R Z7544 u40 40),Z592⟩,⟨(R u91 Z1381 91),(R Z4954 u22 22),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2382,Z6296,Z2382,Z2382⟩,⟨Z3174,(R Z7084 u71 71),Z3174,Z3174⟩⟩,⟨⟨Z757,Z4250,(R Z7665 u40 40),Z757⟩,⟨Z1538,(R Z5144 u14 14),Z1538,Z1538⟩,⟨Z2548,Z6490,Z2548,Z2548⟩,⟨Z3293,(R Z7194 u40 40),Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3521,Z7338,(R (R u65 Z34 65) u97 97)⟩,⟨Z990,(R (R Z4767 u8 8) u14 14),Z990,Z990⟩,⟨(R u37 Z1883 37),Z5591,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2813,Z6911,Z2813,Z2813⟩⟩,⟨⟨(R u1 Z408 1),Z3811,(R (R Z7453 u35 35) u40 40),(R u1 Z408 1)⟩,⟨(R Z1223 u22 22),(R Z4887 u8 8),(R Z1223 u22 22),(R Z1223 u22 22)⟩,⟨(R u44 Z2229 44),(R (R Z6135 u35 35) u71 71),(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u57 Z2947 57),(R Z7015 u40 40),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z665,(R Z4042 u8 8),(R Z7573 u85 85),Z665⟩,⟨(R u27 Z1398 27),Z5005,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2414,Z6354,Z2414,Z2414⟩,⟨Z3204,(R (R Z7106 u71 71) u85 85),Z3204,Z3204⟩⟩,⟨⟨(R (R Z801 u8 8) u14 14),Z4406,(R Z7706 u40 40),(R (R Z801 u8 8) u14 14)⟩,⟨(R u27 Z1560 27),(R Z5324 u22 22),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u98 Z2586 98),Z6524,(R u98 Z2586 98),(R u98 Z2586 98)⟩,⟨Z3310,(R Z7222 u85 85),Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3574,(R Z7371 u40 40),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z1066 u22 22),(R Z4792 u8 8),(R Z1066 u22 22),(R Z1066 u22 22)⟩,⟨(R u101 Z1986 101),Z5812,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨Z2854,Z6940,Z2854,Z2854⟩⟩,⟨⟨(R Z485 u14 14),Z3835,Z7486,(R Z485 u14 14)⟩,⟨Z1249,(R Z4908 u14 14),Z1249,Z1249⟩,⟨(R u37 Z2281 37),(R Z6164 u71 71),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 Z2981 121),(R Z7042 u71 71),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z709,Z4118,(R (R Z7604 u35 35) u85 85),Z709⟩,⟨Z1447,(R Z5057 u14 14),Z1447,Z1447⟩,⟨(R u44 Z2441 44),Z6398,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3246,(R (R (R Z7137 u35 35) u40 40) u71 71),Z3246,Z3246⟩⟩,⟨⟨Z818,Z4610,(R (R Z7773 u35 35) u40 40),Z818⟩,⟨(R u91 Z1598 91),Z5361,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u116 Z2677 116),(R Z6598 u35 35),(R u116 Z2677 116),(R u116 Z2677 116)⟩,⟨Z3352,Z7247,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3615,Z7400,(R u101 (R u65 Z238 65) 101)⟩,⟨(R Z1145 u85 85),(R Z4819 u8 8),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u121 Z2100 121),Z6038,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u116 Z2891 116),(R Z6960 u85 85),(R u116 Z2891 116),(R u116 Z2891 116)⟩⟩,⟨⟨(R u91 Z541 91),Z3881,Z7509,(R u91 Z541 91)⟩,⟨Z1330,Z4930,Z1330,Z1330⟩,⟨Z2341,Z6225,Z2341,Z2341⟩,⟨(R u57 Z3112 57),(R Z7065 u71 71),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z728,(R Z4178 u14 14),(R Z7634 u35 35),Z728⟩,⟨Z1507,(R Z5085 u14 14),Z1507,Z1507⟩,⟨Z2481,(R Z6445 u85 85),Z2481,Z2481⟩,⟨Z3271,(R Z7165 u71 71),Z3271,Z3271⟩⟩,⟨⟨(R u1 Z842 1),Z4730,(R Z7807 u40 40),(R u1 Z842 1)⟩,⟨Z1635,Z5415,Z1635,Z1635⟩,⟨(R u37 Z2708 37),Z6665,(R u37 Z2708 37),(R u37 Z2708 37)⟩,⟨Z3408,Z7284,Z3408,Z3408⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3475,(R Z7320 u85 85),(R u1 Z17 1)⟩,⟨Z935,(R (R (R Z4753 u8 8) u14 14) u22 22),Z935,Z935⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),(R Z5492 u22 22),(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,⟨Z2784,(R (R Z6892 u35 35) u71 71),Z2784,Z2784⟩⟩,⟨⟨Z326,Z3752,Z7428,Z326⟩,⟨Z1183,(R Z4852 u8 8),Z1183,Z1183⟩,⟨(R u44 Z2177 44),(R Z6103 u71 71),(R u44 Z2177 44),(R u44 Z2177 44)⟩,⟨(R u121 Z2932 121),Z6990,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z614 u108 108),(R Z4002 u8 8),Z7555,(R Z614 u108 108)⟩,⟨(R u91 Z1385 91),(R Z4964 u22 22),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2389,(R Z6317 u40 40),Z2389,Z2389⟩,⟨Z3180,(R Z7090 u71 71),Z3180,Z3180⟩⟩,⟨⟨(R Z771 u71 71),Z4279,Z7677,(R Z771 u71 71)⟩,⟨Z1542,(R Z5176 u14 14),Z1542,Z1542⟩,⟨(R (R Z2567 u34 34) u52 52),(R Z6498 u35 35),(R (R Z2567 u34 34) u52 52),(R (R Z2567 u34 34) u52 52)⟩,⟨Z3297,(R Z7202 u85 85),Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3543,(R Z7345 u40 40),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z1003 4),(R Z4772 u8 8),(R u4 Z1003 4),(R u4 Z1003 4)⟩,⟨(R u101 Z1896 101),Z5656,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2827,Z6918,Z2827,Z2827⟩⟩,⟨⟨Z429,Z3817,(R Z7459 u35 35),Z429⟩,⟨Z1228,(R Z4896 u8 8),Z1228,Z1228⟩,⟨(R u44 Z2233 44),(R (R Z6139 u40 40) u71 71),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u57 Z2952 57),Z7026,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z670,(R Z4051 u14 14),(R (R Z7579 u35 35) u85 85),Z670⟩,⟨(R u27 Z1402 27),Z5028,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2420,(R Z6370 u40 40),Z2420,Z2420⟩,⟨Z3208,(R Z7112 u71 71),Z3208,Z3208⟩⟩,⟨⟨Z805,Z4486,(R Z7711 u40 40),Z805⟩,⟨(R u27 Z1570 27),Z5333,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R Z2616 u52 52),Z6531,(R Z2616 u52 52),(R Z2616 u52 52)⟩,⟨Z3314,(R Z7229 u35 35),Z3314,Z3314⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3579,(R Z7376 u40 40),(R u65 Z129 65)⟩,⟨Z1133,(R (R Z4799 u8 8) u22 22),Z1133,Z1133⟩,⟨(R u101 Z1998 101),Z5822,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2858,Z6945,Z2858,Z2858⟩⟩,⟨⟨Z501,Z3858,(R (R Z7492 u35 35) u85 85),Z501⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z4913 u14 14),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u101 Z2304 101),Z6174,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7048 u71 71),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z713,(R (R Z4130 u14 14) u22 22),(R (R Z7610 u40 40) u85 85),Z713⟩,⟨Z1469,(R Z5065 u14 14),Z1469,Z1469⟩,⟨(R u44 Z2448 44),(R (R Z6417 u40 40) u85 85),(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3258,(R (R Z7143 u35 35) u71 71),Z3258,Z3258⟩⟩,⟨⟨Z822,Z4638,(R Z7784 u35 35),Z822⟩,⟨Z1618,Z5370,Z1618,Z1618⟩,⟨(R u116 Z2684 116),(R Z6608 u40 40),(R u116 Z2684 116),(R u116 Z2684 116)⟩,⟨Z3372,(R Z7262 u35 35),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R (R (R (R Z271 u8 8) u14 14) u22 22) u38 38),Z3620,Z7406,(R (R (R (R Z271 u8 8) u14 14) u22 22) u38 38)⟩,⟨Z1151,(R Z4825 u8 8),Z1151,Z1151⟩,⟨Z2117,Z6048,Z2117,Z2117⟩,⟨Z2895,(R Z6966 u85 85),Z2895,Z2895⟩⟩,⟨⟨(R u91 Z554 91),Z3886,Z7516,(R u91 Z554 91)⟩,⟨Z1350,(R Z4937 u22 22),Z1350,Z1350⟩,⟨(R (R Z2354 u14 14) u38 38),Z6234,(R (R Z2354 u14 14) u38 38),(R (R Z2354 u14 14) u38 38)⟩,⟨(R u121 Z3137 121),(R (R Z7069 u71 71) u85 85),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z733,Z4198,Z7640,Z733⟩,⟨(R (R Z1525 u14 14) u22 22),(R (R Z5098 u14 14) u22 22),(R (R Z1525 u14 14) u22 22),(R (R Z1525 u14 14) u22 22)⟩,⟨Z2485,(R Z6458 u35 35),Z2485,Z2485⟩,⟨Z3275,(R Z7172 u71 71),Z3275,Z3275⟩⟩,⟨⟨Z883,(R (R Z4736 u8 8) u22 22),(R Z7815 u40 40),Z883⟩,⟨Z1650,(R Z5424 u22 22),Z1650,Z1650⟩,⟨(R u37 Z2720 37),Z6672,(R u37 Z2720 37),(R u37 Z2720 37)⟩,⟨Z3417,Z7293,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3493,(R Z7326 u85 85),(R u65 Z21 65)⟩,⟨(R u27 Z945 27),(R (R Z4757 u8 8) u14 14),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R (R Z1814 u97 97) u100 100),(R Z5505 u22 22),(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,⟨Z2794,(R Z6898 u71 71),Z2794,Z2794⟩⟩,⟨⟨Z399,Z3763,Z7433,Z399⟩,⟨(R (R Z1198 u71 71) u85 85),(R Z4857 u8 8),(R (R Z1198 u71 71) u85 85),(R (R Z1198 u71 71) u85 85)⟩,⟨(R Z2219 u108 108),(R Z6114 u71 71),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2939 121),(R Z7004 u35 35),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z618,(R Z4014 u8 8),Z7560,Z618⟩,⟨(R u91 Z1390 91),Z4975,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2398,Z6326,Z2398,Z2398⟩,⟨Z3192,(R (R Z7095 u71 71) u85 85),Z3192,Z3192⟩⟩,⟨⟨(R Z776 u71 71),(R Z4322 u22 22),Z7686,(R Z776 u71 71)⟩,⟨Z1547,(R Z5208 u22 22),Z1547,Z1547⟩,⟨(R u98 Z2573 98),(R Z6502 u40 40),(R u98 Z2573 98),(R u98 Z2573 98)⟩,⟨Z3302,(R Z7207 u40 40),Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3550,Z7351,(R u65 Z66 65)⟩,⟨(R u116 Z1022 116),(R Z4780 u8 8),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u101 Z1903 101),Z5731,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2836,Z6927,Z2836,Z2836⟩⟩,⟨⟨(R u65 Z450 65),Z3823,(R Z7466 u40 40),(R u65 Z450 65)⟩,⟨Z1233,(R Z4900 u8 8),Z1233,Z1233⟩,⟨(R u44 (R u36 Z2238 36) 44),(R Z6147 u71 71),(R u44 (R u36 Z2238 36) 44),(R u44 (R u36 Z2238 36) 44)⟩,⟨(R u121 Z2973 121),Z7034,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z701,Z4067,(R Z7585 u85 85),Z701⟩,⟨(R u91 Z1422 91),Z5034,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2431,Z6378,Z2431,Z2431⟩,⟨Z3219,(R Z7117 u71 71),Z3219,Z3219⟩⟩,⟨⟨Z809,Z4522,Z7724,Z809⟩,⟨(R u91 Z1584 91),Z5341,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u116 Z2623 116),(R Z6578 u35 35),(R u116 Z2623 116),(R u116 Z2623 116)⟩,⟨Z3321,Z7235,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u36 (R u4 Z161 4) 36),Z3596,Z7389,(R u36 (R u4 Z161 4) 36)⟩,⟨Z1137,(R (R Z4805 u8 8) u22 22),Z1137,Z1137⟩,⟨Z2057,Z5869,Z2057,Z2057⟩,⟨Z2868,(R Z6950 u35 35),Z2868,Z2868⟩⟩,⟨⟨Z508,Z3862,(R Z7498 u85 85),Z508⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z4918 u14 14),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z2313 101),(R Z6197 u35 35),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7053 u71 71),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z717,(R Z4142 u14 14),(R Z7621 u85 85),Z717⟩,⟨(R Z1494 u85 85),(R Z5072 u14 14),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2464,(R Z6429 u85 85),Z2464,Z2464⟩,⟨Z3263,(R (R Z7149 u40 40) u71 71),Z3263,Z3263⟩⟩,⟨⟨Z826,Z4670,(R Z7789 u35 35),Z826⟩,⟨Z1623,Z5383,Z1623,Z1623⟩,⟨(R u116 (R Z2694 u100 100) 116),(R Z6620 u40 40),(R u116 (R Z2694 u100 100) 116),(R u116 (R Z2694 u100 100) 116)⟩,⟨Z3378,(R Z7267 u40 40),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z287,Z3668,(R Z7411 u85 85),Z287⟩,⟨Z1157,(R Z4834 u8 8),Z1157,Z1157⟩,⟨(R u44 Z2129 44),(R Z6070 u40 40),(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨Z2899,Z6971,Z2899,Z2899⟩⟩,⟨⟨Z565,(R Z3903 u14 14),(R (R Z7531 u35 35) u40 40),Z565⟩,⟨Z1357,Z4941,Z1357,Z1357⟩,⟨Z2368,(R Z6262 u40 40),Z2368,Z2368⟩,⟨(R u121 Z3144 121),(R (R Z7074 u40 40) u71 71),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z739,Z4218,(R Z7654 u35 35),Z739⟩,⟨Z1529,(R Z5108 u14 14),Z1529,Z1529⟩,⟨(R u57 Z2497 57),(R Z6464 u40 40),(R u57 Z2497 57),(R u57 Z2497 57)⟩,⟨Z3280,Z7185,Z3280,Z3280⟩⟩,⟨⟨(R Z904 u22 22),(R Z4740 u8 8),Z7835,(R Z904 u22 22)⟩,⟨Z1654,(R Z5432 u22 22),Z1654,Z1654⟩,⟨(R u101 Z2738 101),Z6684,(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3443,(R Z7299 u40 40),Z3443,Z3443⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38244 ok38244)
