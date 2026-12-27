import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1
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
private def s28340 : Store4 := (node (node (node (node (node (node (lf 1204359) (lf 963877533110681628) (lf 1204359) (lf 1204359)) (node (lf 11879653513) (lf 138546787582064) (lf 11879653513) (lf 11879653513)) (node (lf 14027399305) (lf 8707655913298387664908) (lf 14027399305) (lf 14027399305)) (lf 2056439)) (node (node (lf 10403111059) (lf 13423370360) (lf 10403111059) (lf 10403111059)) (node (lf 11216124826914795126824) (lf 135805524606990) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 121510330785989) (lf 122052099489806) (lf 121510330785989) (lf 121510330785989)) (lf 16980353213)) (node (node (lf 51129505521677) (lf 123158725263456) (lf 51129505521677) (lf 51129505521677)) (node (lf 8120639513) (lf 1112510068198965328) (lf 8120639513) (lf 8120639513)) (node (lf 9298154428528259072156) (lf 8191201133424225517600) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 3424565)) (node (node (lf 123708011454621) (lf 9298167905236374257692) (lf 123708011454621) (lf 123708011454621)) (node (lf 1564735) (lf 7231970428395444469768) (lf 1564735) (lf 1564735)) (node (lf 16443547845) (lf 7674728343549600366652) (lf 16443547845) (lf 16443547845)) (lf 3309933))) (node (node (node (lf 1122313) (lf 1035935127954047016) (lf 1122313) (lf 1122313)) (node (lf 59927477755949) (lf 1112518859460280328) (lf 59927477755949) (lf 59927477755949)) (node (lf 15906513101) (lf 8117504218126684389388) (lf 15906513101) (lf 15906513101)) (lf 7852564565)) (node (node (lf 10671562903) (lf 126456924405862) (lf 10671562903) (lf 10671562903)) (node (lf 864788446912544912) (lf 936847139521822752) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14967038103) (lf 7231862351899992031258) (lf 14967038103) (lf 14967038103)) (lf 17114603713)) (node (node (lf 103914654638221) (lf 6346391615862070296604) (lf 103914654638221) (lf 103914654638221)) (node (lf 138001394393243) (lf 8117197971152999383048) (lf 138001394393243) (lf 138001394393243)) (node (lf 8265145767599913156766) (lf 6936768495413189017636) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3522881)) (node (node (lf 55528357437477) (lf 9297933719155262193694) (lf 55528357437477) (lf 55528357437477)) (node (lf 17114325179) (lf 8191291192222633558024) (lf 17114325179) (lf 17114325179)) (node (lf 126459139653800) (lf 999906875724578884) (lf 126459139653800) (lf 126459139653800)) (lf 3506553))) (node (node (node (lf 112710479126669) (lf 109964250431534) (lf 112710479126669) (lf 112710479126669)) (node (lf 103915728511141) (lf 1112496869495832588) (lf 103915728511141) (lf 103915728511141)) (node (lf 14966989007) (lf 882793492458504206) (lf 14966989007) (lf 14966989007)) (lf 2023639)) (node (node (lf 10805780631) (lf 85771571626012) (lf 10805780631) (lf 10805780631)) (node (lf 12685058213) (lf 846775148047990832) (lf 12685058213) (lf 12685058213)) (node (lf 123159531028632) (lf 882790194058133530) (lf 123159531028632) (lf 123159531028632)) (lf 3326221)) (node (node (lf 52231030431759) (lf 756690507358601244) (lf 52231030431759) (lf 52231030431759)) (node (lf 35738221977629) (lf 6493947543058389352456) (lf 35738221977629) (lf 35738221977629)) (node (lf 1843423) (lf 8191237164420267802660) (lf 1843423) (lf 1843423)) (lf 3375445)) (node (node (lf 1026919682631073957) (lf 7084360466799689891884) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 106115557171361) (lf 5903651734897633214476) (lf 106115557171361) (lf 106115557171361)) (node (lf 13429734148749317144620) (lf 8707863116264642429008) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 107212853870620))) (node (node (node (lf 97317584773261) (lf 1008913531397734458) (lf 97317584773261) (lf 97317584773261)) (node (lf 1450159) (lf 135801497583630) (lf 1450159) (lf 1450159)) (node (lf 941365585509941392) (lf 936845484885409806) (lf 941365585509941392) (lf 941365585509941392)) (lf 68727329366109)) (node (node (lf 1270064576834273307) (lf 109962706681900) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 1466519) (lf 107764152582212) (lf 1466519) (lf 1466519)) (node (lf 68725987057693) (lf 738678304516898848) (lf 68725987057693) (lf 68725987057693)) (lf 3440927)) (node (node (lf 35736342732825) (lf 8412553052910864777244) (lf 35736342732825) (lf 35736342732825)) (node (lf 103916399665325) (lf 8707583853505326350344) (lf 103916399665325) (lf 103916399665325)) (node (lf 7181492323) (lf 8191201142220318539824) (lf 7181492323) (lf 7181492323)) (lf 3318163)) (node (node (lf 31339370061833) (lf 8265006135112823734324) (lf 31339370061833) (lf 31339370061833)) (node (lf 8412670172896167502018) (lf 8191075021639542636556) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 139653413453998) (lf 138551552508028)))) (node (node (node (node (lf 1597587) (lf 107212853674012) (lf 1597587) (lf 1597587)) (node (lf 12550791341) (lf 135798812950536) (lf 12550791341) (lf 12550791341)) (node (lf 876623) (lf 8117414146134136815628) (lf 876623) (lf 876623)) (lf 2056371)) (node (node (lf 14295474329) (lf 116561319690324) (lf 14295474329) (lf 14295474329)) (node (lf 97318524526761) (lf 846775146571595802) (lf 97318524526761) (lf 97318524526761)) (node (lf 16443482325) (lf 1062963868517138446) (lf 16443482325) (lf 16443482325)) (lf 1720444884832141374)) (node (node (lf 10805813403) (lf 1026943870007279712) (lf 10805813403) (lf 10805813403)) (node (lf 12953526441) (lf 1112511168515915868) (lf 12953526441) (lf 12953526441)) (node (lf 69825498701911) (lf 8117450185926272122912) (lf 69825498701911) (lf 69825498701911)) (lf 3473719)) (node (node (lf 7084274890716363292816) (lf 9371972895929856196636) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 8523358271) (lf 8191201120230085984264) (lf 8523358271) (lf 8523358271)) (node (lf 134705543946405) (lf 936852081955356732) (lf 134705543946405) (lf 134705543946405)) (lf 3441009))) (node (node (node (lf 110510650499207) (lf 878297596391964716) (lf 110510650499207) (lf 110510650499207)) (node (lf 59926403915789) (lf 1112473779751305228) (lf 59926403915789) (lf 59926403915789)) (node (lf 13758931085) (lf 8707854071681992327180) (lf 13758931085) (lf 13758931085)) (lf 16980549845)) (node (node (lf 14429642899) (lf 139651063988336) (lf 14429642899) (lf 14429642899)) (node (lf 483379) (lf 1062947929088426016) (lf 483379) (lf 483379)) (node (lf 15101255881) (lf 8707601877799440515098) (lf 15101255881) (lf 15101255881)) (lf 139654889996480)) (node (node (lf 14832607389) (lf 7822131141761518780444) (lf 14832607389) (lf 14832607389)) (node (lf 9224227824150620029082) (lf 720650709317566472) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1843297) (lf 8117360116132747804708) (lf 1843297) (lf 1843297)) (lf 3211591)) (node (node (lf 95119098552483) (lf 1134993975838441502) (lf 95119098552483) (lf 95119098552483)) (node (lf 1581121) (lf 8707863076682223829000) (lf 1581121) (lf 1581121)) (node (lf 7315742819) (lf 8707800059272789360708) (lf 7315742819) (lf 7315742819)) (lf 3375485))) (node (node (node (lf 112160656195725) (lf 878304193998700596) (lf 112160656195725) (lf 112160656195725)) (node (lf 130304007577741) (lf 1112503466565697548) (lf 130304007577741) (lf 130304007577741)) (node (lf 62128917192783) (lf 1062937480237678606) (lf 62128917192783) (lf 62128917192783)) (lf 2056315)) (node (node (lf 1319065) (lf 837756401773658142) (lf 1319065) (lf 1319065)) (node (lf 9002857885867424759972) (lf 936847140595564592) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14967087323) (lf 8707745992987516633114) (lf 14967087323) (lf 14967087323)) (lf 3260687)) (node (node (lf 122606352326811) (lf 774704905331245084) (lf 122606352326811) (lf 122606352326811)) (node (lf 68723570810925) (lf 7674539163777948139528) (lf 68723570810925) (lf 68723570810925)) (node (lf 15101321377) (lf 999889283538534436) (lf 15101321377) (lf 15101321377)) (lf 3424599)) (node (node (lf 11342766243) (lf 8264979109117012951084) (lf 11342766243) (lf 11342766243)) (node (lf 12953526449) (lf 693631313126834188) (lf 12953526449) (lf 12953526449)) (lf 139104127590605) (lf 107214061830190))) (node (node (node (lf 114909770817673) (lf 1144021520219095098) (lf 114909770817673) (lf 114909770817673)) (node (lf 1564847) (lf 107764152565774) (lf 1564847) (lf 1564847)) (node (lf 5839167571) (lf 103358791122958) (lf 5839167571) (lf 5839167571)) (lf 14020088513050675216444)) (node (node (lf 981871590655615122) (lf 864786795630952494) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1368215) (lf 1112510067393658948) (lf 1368215) (lf 1368215)) (node (lf 12839492374438441861148) (lf 8707601881097975398432) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 3277089)) (node (node (lf 10625612834976808796184) (lf 9371783744745506291740) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 106115557138589) (lf 738665110377365512) (lf 106115557138589) (lf 106115557138589)) (node (lf 64328745918533) (lf 8117450194722365145136) (lf 64328745918533) (lf 64328745918533)) (lf 3391845)) (node (node (lf 10920724719606218145800) (lf 1035926878395613236) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1026937276964839618) (lf 7231862344203410636812) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 202317723467824) (lf 878300893584719896)))) (node (node (node (node (lf 303113) (lf 109964250300446) (lf 303113) (lf 303113)) (node (lf 12483674284) (lf 806241099449761800) (lf 12483674284) (lf 12483674284)) (node (lf 1679555) (lf 7674728317161321299980) (lf 1679555) (lf 1679555)) (lf 2007157)) (node (node (lf 116558702772370) (lf 1026943873429831776) (lf 116558702772370) (lf 116558702772370)) (node (lf 97318524493969) (lf 738678303241830432) (lf 97318524493969) (lf 97318524493969)) (node (lf 2007253) (lf 6936696432321592819738) (lf 2007253) (lf 2007253)) (lf 17114816735)) (node (node (lf 12684861595) (lf 1144037460319125600) (lf 12684861595) (lf 12684861595)) (node (lf 1531963) (lf 5682227753418909384712) (lf 1531963) (lf 1531963)) (node (lf 105785658228184424664186958) (lf 990879885126320160) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 3522875)) (node (node (lf 8265006124671490523280) (lf 1134992876326813724) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 8523341871) (lf 8117450172732132589576) (lf 8523341871) (lf 8523341871)) (node (lf 1892579) (lf 8117504244514963456060) (lf 1892579) (lf 1892579)) (lf 3359091))) (node (node (node (lf 756688309946753158) (lf 109964250415148) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 11879686285) (lf 1112479277309526028) (lf 11879686285) (lf 11879686285)) (node (lf 8707854109071898083468) (lf 846761396367736846) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 16443416757)) (node (node (lf 7895918115861830975622) (lf 774704907478728732) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1466515) (lf 882803944261713956) (lf 1466515) (lf 1466515)) (node (lf 15101239449) (lf 7674638252865355120666) (lf 15101239449) (lf 15101239449)) (lf 3514795)) (node (node (lf 18144022454295) (lf 711654511084814364) (lf 18144022454295) (lf 18144022454295)) (node (lf 35738222026781) (lf 882780298318823432) (lf 35738222026781) (lf 35738222026781)) (node (lf 53332555735073) (lf 846766894597242916) (lf 53332555735073) (lf 53332555735073)) (lf 3195211)) (node (node (lf 99517413531813) (lf 810740299956912168) (lf 99517413531813) (lf 99517413531813)) (node (lf 11806208975238779502624) (lf 792710503452491788) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 68727060930667) (lf 990906273405468742) (lf 68727060930667) (lf 68727060930667)) (lf 3539325))) (node (node (node (lf 43433863667727) (lf 1026927929504596020) (lf 43433863667727) (lf 43433863667727)) (node (lf 130304812884109) (lf 1112511163147206668) (lf 130304812884109) (lf 130304812884109)) (node (lf 1513271053890756686) (lf 90164651393038) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 8523833403)) (node (node (lf 101715631349897) (lf 86871083253790) (lf 101715631349897) (lf 101715631349897)) (node (lf 516119) (lf 882808893070671932) (lf 516119) (lf 516119)) (node (lf 14967070931) (lf 1062934181703106586) (lf 14967070931) (lf 14967070931)) (lf 3408153)) (node (node (lf 122608365592731) (lf 8412499009715336232988) (lf 122608365592731) (lf 122608365592731)) (node (lf 95509714830349899919687708) (lf 6051252706886319079432) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 15101305041) (lf 8707800041680603316260) (lf 15101305041) (lf 15101305041)) (lf 3195229)) (node (node (lf 15503515811) (lf 9371909854331165917228) (lf 15503515811) (lf 15503515811)) (node (lf 1614019) (lf 8707556834106585333772) (lf 1614019) (lf 1614019)) (lf 130307430383788) (lf 13423370384))) (node (node (node (lf 936836693155217544) (lf 107215269527616) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 35737416622121) (lf 114361222430734) (lf 35737416622121) (lf 35737416622121)) (node (lf 51132995625029) (lf 1062952873400696846) (lf 51132995625029) (lf 51132995625029)) (lf 16980599021)) (node (node (lf 1286173) (lf 864793392700719162) (lf 1286173) (lf 1286173)) (node (lf 4362543157) (lf 114361222430790) (lf 4362543157) (lf 4362543157)) (node (lf 139103053766813) (lf 7674638256163890004000) (lf 139103053766813) (lf 139103053766813)) (lf 3424553)) (node (node (lf 88521357631633) (lf 8412670146501176623132) (lf 88521357631633) (lf 88521357631633)) (node (lf 139101174472861) (lf 8707601867903835865096) (lf 139101174472861) (lf 139101174472861)) (node (lf 13134604253569890156580) (lf 990888681219342384) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3424615)) (node (node (lf 11879653543) (lf 9298023806540972556346) (lf 11879653543) (lf 11879653543)) (node (lf 1468229559387799623) (lf 8191093036038052151308) (lf 1468229559387799623) (lf 1468229559387799623)) (lf 1007699) (lf 1135014318682636312)))) (node (node (node (node (lf 565285) (lf 109964250382376) (lf 565285) (lf 565285)) (node (lf 33538393350181) (lf 936847137911209992) (lf 33538393350181) (lf 33538393350181)) (node (lf 1794243) (lf 936825693676290060) (lf 1794243) (lf 1794243)) (lf 8121131061)) (node (node (lf 2080579607) (lf 125357412712548) (lf 2080579607) (lf 2080579607)) (node (lf 106114751766673) (lf 882803943993278496) (lf 106114751766673) (lf 106114751766673)) (node (lf 1761367) (lf 8117288053041151606810) (lf 1761367) (lf 1761367)) (lf 17114816735)) (node (node (lf 121508719730843) (lf 810731503863889944) (lf 121508719730843) (lf 121508719730843)) (node (lf 11585104751532957909018) (lf 6936606350433440595976) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 140202833862815) (lf 8191291205416773091360) (lf 140202833862815) (lf 140202833862815)) (lf 3350935)) (node (node (lf 1368227) (lf 7895981169550786134046) (lf 1368227) (lf 1368227)) (node (lf 12953575583) (lf 990866690986786824) (lf 12953575583) (lf 12953575583)) (node (lf 15503794345) (lf 8707854098070271393852) (lf 15503794345) (lf 15503794345)) (lf 3408249))) (node (node (node (lf 900812294652559497) (lf 107213927350316) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 15906218149) (lf 1112492471449255948) (lf 15906218149) (lf 15906218149)) (node (lf 5436465167) (lf 1062934181702746126) (lf 5436465167) (lf 5436465167)) (lf 974951)) (node (node (lf 10805780631) (lf 864776900026302492) (lf 10805780631) (lf 10805780631)) (node (lf 11363716797751741530148) (lf 990890335318802468) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1008923978503880856) (lf 7674692296060883664922) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 3178765)) (node (node (lf 52229017165839) (lf 6862945485923151052828) (lf 52229017165839) (lf 52229017165839)) (node (lf 68723570860085) (lf 999873890375286792) (lf 68723570860085) (lf 68723570860085)) (node (lf 123710025212113) (lf 8707709969688055742500) (lf 123710025212113) (lf 123710025212113)) (lf 3244369)) (node (node (lf 810742502202319010) (lf 864783494948585512) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 12953575613) (lf 936825693675831308) (lf 12953575613) (lf 12953575613)) (node (lf 62129722662957) (lf 1062970465587003462) (lf 62129722662957) (lf 62129722662957)) (lf 3473791))) (node (node (node (lf 1216014783430770703) (lf 1135014320561684532) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 34637904994319) (lf 135800423710734) (lf 34637904994319) (lf 34637904994319)) (node (lf 123709085556881) (lf 1062939679260966926) (lf 123709085556881) (lf 123709085556881)) (lf 16846119099)) (node (node (lf 1269787) (lf 109962438246440) (lf 1269787) (lf 1269787)) (node (lf 1515671) (lf 936852088599216188) (lf 1515671) (lf 1515671)) (node (lf 16846119067) (lf 8707854079378573721626) (lf 16846119067) (lf 16846119067)) (lf 3195163)) (node (node (lf 999903581619609750) (lf 810733702350274588) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 106115557187765) (lf 720650711867850760) (lf 106115557187765) (lf 106115557187765)) (node (lf 1843361) (lf 7231970450385677025328) (lf 1843361) (lf 1843361)) (lf 3342685)) (node (node (lf 1384489) (lf 7084387492795500675124) (lf 1384489) (lf 1384489)) (node (lf 6778691653) (lf 7231844329804901122060) (lf 6778691653) (lf 6778691653)) (lf 17047535822) (lf 125357412974692))) (node (node (node (lf 7674638256168252833928) (lf 123158725681248) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 62125695672361) (lf 122057803939854) (lf 62125695672361) (lf 62125695672361)) (node (lf 1531287651155091524) (lf 999906875724562446) (lf 1531287651155091524) (lf 1531287651155091524)) (lf 16980549853)) (node (node (lf 33537051025421) (lf 105562780860480) (lf 33537051025421) (lf 33537051025421)) (node (lf 4362543129) (lf 135804584968262) (lf 4362543129) (lf 4362543129)) (node (lf 9298167940976811344076) (lf 7231970441589584003104) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 3211569)) (node (node (lf 88521223381137) (lf 8265105201110486532124) (lf 88521223381137) (lf 88521223381137)) (node (lf 139100905906333) (lf 7674638242969750470664) (lf 139100905906333) (lf 139100905906333)) (node (lf 125909316706469) (lf 8191291214212866113584) (lf 125909316706469) (lf 125909316706469)) (lf 3441003)) (node (node (lf 101716168319113) (lf 9298167925027583557696) (lf 101716168319113) (lf 101716168319113)) (node (lf 1646789) (lf 792710504929165324) (lf 1646789) (lf 1646789)) (lf 2056437) (lf 878300893853155356))))) (node (node (node (node (node (lf 1335431) (lf 1008913529384468508) (lf 1335431) (lf 1335431)) (node (lf 12416524425) (lf 630578718045208584) (lf 12416524425) (lf 12416524425)) (node (lf 14027399305) (lf 7231970430594467725324) (lf 14027399305) (lf 14027399305)) (lf 2023651)) (node (node (lf 14161240211) (lf 138551888470140) (lf 14161240211) (lf 14161240211)) (node (lf 11216124835161333678124) (lf 720660606197432346) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 14832804051) (lf 129749620408334) (lf 14832804051) (lf 14832804051)) (lf 139104127525053)) (node (node (lf 51131384602653) (lf 13422952560) (lf 51131384602653) (lf 51131384602653)) (node (lf 12953526453) (lf 999913478498795600) (lf 12953526453) (lf 12953526453)) (node (lf 9298167940976408625308) (lf 8707709967489032486944) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 3506485)) (node (node (lf 106113677861009) (lf 9371954881531346681884) (lf 106113677861009) (lf 106113677861009)) (node (lf 4362592315) (lf 846751501434454024) (lf 4362592315) (lf 4362592315)) (node (lf 16443547813) (lf 8117450201319434911804) (lf 16443547813) (lf 16443547813)) (lf 3342701))) (node (node (node (lf 145138219417609) (lf 107213658914856) (lf 145138219417609) (lf 145138219417609)) (node (lf 59926672416781) (lf 98415686041612) (lf 59926672416781) (lf 59926672416781)) (node (lf 14027432077) (lf 8191291194421656813580) (lf 14027432077) (lf 14027432077)) (lf 7852564533)) (node (node (lf 10268893319) (lf 1135033563021803622) (lf 10268893319) (lf 10268893319)) (node (lf 864788446912512144) (lf 1112503467907874848) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 1108007568553951382) (lf 738675005982015514) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 16980385985)) (node (node (lf 121506840682637) (lf 6420178592157042720796) (lf 121506840682637) (lf 121506840682637)) (node (lf 12819325083) (lf 8190984947447971807240) (lf 12819325083) (lf 12819325083)) (node (lf 9371954918371161194654) (lf 7231916400593078714404) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3547567)) (node (node (lf 55528894308389) (lf 9371720695450234617886) (lf 55528894308389) (lf 55528894308389)) (node (lf 12819226783) (lf 8707800026287440527368) (lf 12819226783) (lf 12819226783)) (node (lf 126459139653800) (lf 1062957271447289924) (lf 126459139653800) (lf 126459139653800)) (lf 3539321))) (node (node (node (lf 112711552868493) (lf 1026927929101942830) (lf 112711552868493) (lf 112711552868493)) (node (lf 97318390243469) (lf 98415686500364) (lf 97318390243469) (lf 97318390243469)) (node (lf 1712335) (lf 87965628104718) (lf 1712335) (lf 1712335)) (lf 206716307161204)) (node (node (lf 10268893321) (lf 1144000076923781148) (lf 10268893321) (lf 10268893321)) (node (lf 134702859460773) (lf 882803945067020336) (lf 134702859460773) (lf 134702859460773)) (node (lf 6376104027) (lf 7674728324857902694426) (lf 6376104027) (lf 6376104027)) (lf 3162383)) (node (node (lf 86441664369572614550798358) (lf 9371702679952213475356) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 68723839311925) (lf 6936669400828223897608) (lf 68723839311925) (lf 68723839311925)) (node (lf 15101321377) (lf 8707745998485074772004) (lf 15101321377) (lf 15101321377)) (lf 3391829)) (node (node (lf 3154452519) (lf 8264952087519248678956) (lf 3154452519) (lf 3154452519)) (node (lf 12953559225) (lf 6051225687487578062860) (lf 12953559225) (lf 12953559225)) (node (lf 13429788193594314407980) (lf 8707863122861712195676) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 107212988088350))) (node (node (node (lf 114909770817677) (lf 1026927929907249210) (lf 114909770817677) (lf 114909770817677)) (node (lf 11879702695) (lf 103366105989134) (lf 11879702695) (lf 11879702695)) (node (lf 1008921229322190992) (lf 990888681219162126) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 68726792364093)) (node (node (lf 102815008792731) (lf 1008900884195442732) (lf 102815008792731) (lf 102815008792731)) (node (lf 1564839) (lf 936856486645727300) (lf 1564839) (lf 1564839)) (node (lf 68725718556701) (lf 7674584212968361459744) (lf 68725718556701) (lf 68725718556701)) (lf 3490079)) (node (node (lf 53328528777241) (lf 837755300114546716) (lf 53328528777241) (lf 53328528777241)) (node (lf 139100906021045) (lf 6493992579054663139336) (lf 139100906021045) (lf 139100906021045)) (node (lf 15504023779) (lf 8707709976285125509168) (lf 15504023779) (lf 15504023779)) (lf 3342687)) (node (node (lf 10920724719606218145828) (lf 9298023803242437673012) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 954875284611965122) (lf 8707583855704349605900) (lf 954875284611965122) (lf 954875284611965122)) (lf 62129722499121) (lf 139651064135806)))) (node (node (node (node (lf 1597603) (lf 1135014318951071772) (lf 1597603) (lf 1597603)) (node (lf 12550774947) (lf 1112477078017802248) (lf 12550774947) (lf 12550774947)) (node (lf 876635) (lf 8191201122429109239820) (lf 876635) (lf 876635)) (lf 1859763)) (node (node (lf 14295670937) (lf 1035945575126450262) (lf 14295670937) (lf 14295670937)) (node (lf 106114751783085) (lf 882803943590625306) (lf 106114751783085) (lf 106114751783085)) (node (lf 1810645) (lf 1062970465587003406) (lf 1810645) (lf 1810645)) (lf 1720444884563509310)) (node (node (lf 88521223397517) (lf 123154966904928) (lf 88521223397517) (lf 88521223397517)) (node (lf 12953526425) (lf 1062970466325332060) (lf 12953526425) (lf 12953526425)) (node (lf 53332690001951) (lf 8191237162221244547104) (lf 53332690001951) (lf 53332690001951)) (lf 3522871)) (node (node (lf 8264866511433774596240) (lf 1035913683719208988) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 4228341791) (lf 8707709954294892953608) (lf 4228341791) (lf 4228341791)) (node (lf 9003074083391570215076) (lf 990895278289109052) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3457393))) (node (node (node (lf 92919001391241) (lf 878300894926897196) (lf 92919001391241) (lf 92919001391241)) (node (lf 59927477723149) (lf 806232303625043980) (lf 59927477723149) (lf 59927477723149)) (node (lf 15906611405) (lf 8707863078881247084556) (lf 15906611405) (lf 15906611405)) (lf 16980549813)) (node (node (lf 10671546503) (lf 138551552344184) (lf 10671546503) (lf 10671546503)) (node (lf 1482931) (lf 1112518861070893088) (lf 1482931) (lf 1482931)) (node (lf 15101255833) (lf 6936768489915630878746) (lf 15101255833) (lf 15101255833)) (lf 139654889996480)) (node (node (lf 121508719730829) (lf 7895918118056491204636) (lf 121508719730829) (lf 121508719730829)) (node (lf 1548349) (lf 738665108095483912) (lf 1548349) (lf 1548349)) (node (lf 53332690051153) (lf 8191147092427720228900) (lf 53332690051153) (lf 53332690051153)) (lf 3227975)) (node (node (lf 99517145063587) (lf 774711502401011752) (lf 99517145063587) (lf 99517145063587)) (node (lf 35738221944865) (lf 693631310173945868) (lf 35738221944865) (lf 35738221944865)) (node (lf 8255283307) (lf 8191345268403510935620) (lf 8255283307) (lf 8255283307)) (lf 3391869))) (node (node (node (lf 112161729937549) (lf 878307492533633076) (lf 112161729937549) (lf 112161729937549)) (node (lf 103915460010125) (lf 990890333708189708) (lf 103915460010125) (lf 103915460010125)) (node (lf 1513271053890756686) (lf 792723697592205326) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 8523849851)) (node (node (lf 12416393353) (lf 954849992085504030) (lf 12416393353) (lf 12416393353)) (node (lf 516153) (lf 990890336124108848) (lf 516153) (lf 516153)) (node (lf 14832853203) (lf 936833390257684506) (lf 14832853203) (lf 14832853203)) (lf 3293455)) (node (node (lf 122606352326807) (lf 9297933718055750565916) (lf 122606352326807) (lf 122606352326807)) (node (lf 68723570810909) (lf 8117261021547782684680) (lf 68723570810909) (lf 68723570810909)) (node (lf 15101305041) (lf 1062939679261245476) (lf 15101305041) (lf 15101305041)) (lf 3473751)) (node (node (lf 11745435815) (lf 9297996777246626889772) (lf 11745435815) (lf 11745435815)) (node (lf 12953526433) (lf 7674539165976971395084) (lf 12953526433) (lf 12953526433)) (lf 139104127590573) (lf 107214464483380))) (node (node (node (lf 114910844559497) (lf 109964250579008) (lf 114910844559497) (lf 114910844559497)) (node (lf 1450033) (lf 135802839924750) (lf 1450033) (lf 1450033)) (node (lf 14430150867) (lf 936852081955274766) (lf 14430150867) (lf 14430150867)) (lf 14020088513050138345532)) (node (node (lf 981886983952629915) (lf 95667176210478) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 2023591) (lf 999906881429028932) (lf 2023591) (lf 2023591)) (node (lf 12839492372788973043740) (lf 6936768493214165762080) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 3293473)) (node (node (lf 10625756950164884652056) (lf 900825489059872796) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 139101174472885) (lf 7674584199774221926408) (lf 139101174472885) (lf 139101174472885)) (node (lf 59930162274341) (lf 8191237171017337569328) (lf 59930162274341) (lf 59930162274341)) (lf 3457381)) (node (node (lf 10920724719606218129416) (lf 98964100481076) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 1468229559387799623) (lf 738667309400621068) (lf 1468229559387799623) (lf 1468229559387799623)) (lf 1007733) (lf 109964250251288)))) (node (node (node (node (lf 565257) (lf 107212987826206) (lf 565257) (lf 565257)) (node (lf 12483657890) (lf 1112496869227397128) (lf 12483657890) (lf 12483657890)) (node (lf 1794253) (lf 8117450174931155845132) (lf 1794253) (lf 1794253)) (lf 8389599349)) (node (node (lf 116560313385106) (lf 123158389456992) (lf 116560313385106) (lf 116560313385106)) (node (lf 106114751783057) (lf 806241101060374560) (lf 106114751783057) (lf 106114751783057)) (node (lf 134705007206597) (lf 7231844337501482516506) (lf 134705007206597) (lf 134705007206597)) (lf 2089183)) (node (node (lf 14832345243) (lf 138548129792112) (lf 14832345243) (lf 14832345243)) (node (lf 11585104751533025091634) (lf 5903588682303826657288) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 105784551419033653416149022) (lf 999887084515278880) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3195197)) (node (node (lf 11208532131) (lf 1144000075715772444) (lf 11208532131) (lf 11208532131)) (node (lf 8523341855) (lf 8191237149027105013768) (lf 8523341855) (lf 8523341855)) (node (lf 1892519) (lf 8191291220809935880252) (lf 1892519) (lf 1892519)) (lf 3391859))) (node (node (node (lf 900803498022609030) (lf 954870334929666092) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 15906250925) (lf 806241099718197260) (lf 15906250925) (lf 15906250925)) (node (lf 1695823) (lf 882790193923571726) (lf 1695823) (lf 1695823)) (lf 1135041811574325428)) (node (node (lf 1253401) (lf 783712106733486108) (lf 1253401) (lf 1253401)) (node (lf 1482805) (lf 1112496871106445348) (lf 1482805) (lf 1482805)) (node (lf 14295834777) (lf 8707655920994969059354) (lf 14295834777) (lf 14295834777)) (lf 3547567)) (node (node (lf 18144022454287) (lf 9297870667660967264284) (lf 18144022454287) (lf 18144022454287)) (node (lf 68723839311931) (lf 74771488423944) (lf 68723839311931) (lf 68723839311931)) (node (lf 1585320401457348688) (lf 7674692301558441803812) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3342667)) (node (node (lf 125905692598437) (lf 9297969753449839362088) (lf 125905692598437) (lf 125905692598437)) (node (lf 11806208975238511067168) (lf 846753699786244108) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 62129722712109) (lf 999913472794427462) (lf 62129722712109) (lf 62129722712109)) (lf 3359103))) (node (node (node (lf 148437157003279) (lf 1035935128759353396) (lf 148437157003279) (lf 148437157003279)) (node (lf 8707709976289488437388) (lf 1062947927746248716) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 184725470445649) (lf 936838887815544846) (lf 184725470445649) (lf 184725470445649)) (lf 17114833147)) (node (node (lf 10805780617) (lf 1134993977180651550) (lf 10805780617) (lf 10805780617)) (node (lf 93696104730989123072213014) (lf 1112496872717058108) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 16846151899) (lf 8117504225823265783834) (lf 16846151899) (lf 16846151899)) (lf 3490073)) (node (node (lf 855771900802187414) (lf 783712105122873372) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 95509714830349899919622172) (lf 6493974564656153624584) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 15101304993) (lf 8191345250811324891172) (lf 15101304993) (lf 15101304993)) (lf 3244381)) (node (node (lf 11745419399) (lf 1008900882047959084) (lf 11745419399) (lf 11745419399)) (node (lf 1728707) (lf 6051252709085342334988) (lf 1728707) (lf 1728707)) (lf 138554371571884) (lf 116561319952468))) (node (node (node (lf 936845489248239752) (lf 1135014321366990912) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 62125695688745) (lf 135803645329422) (lf 62125695688745) (lf 62125695688745)) (node (lf 64327672045637) (lf 107756837699598) (lf 64327672045637) (lf 64327672045637)) (lf 16980599005)) (node (node (lf 18143888236557) (lf 1008908580776837178) (lf 18143888236557) (lf 18143888236557)) (node (lf 3825639449) (lf 135803645329478) (lf 3825639449) (lf 3825639449)) (node (lf 139103322218653) (lf 8117360113933724549152) (lf 139103322218653) (lf 139103322218653)) (lf 3457321)) (node (node (lf 106113677910173) (lf 954848890426392604) (lf 106113677910173) (lf 106113677910173)) (node (lf 103915996946589) (lf 6936768480020026228744) (lf 103915996946589) (lf 103915996946589)) (node (lf 15906676963) (lf 999895880608301104) (lf 15906676963) (lf 15906676963)) (lf 3457383)) (node (node (lf 11342766217) (lf 1008908578629353530) (lf 11342766217) (lf 11342766217)) (node (lf 14027399365) (lf 8707601870102859120652) (lf 14027399365) (lf 14027399365)) (lf 811091) (lf 878294296783290396)))) (node (node (node (node (lf 10134560903) (lf 954870334661230632) (lf 10134560903) (lf 10134560903)) (node (lf 26941055082509) (lf 1112503466297262088) (lf 26941055082509) (lf 26941055082509)) (node (lf 119860593524930) (lf 990868890010042380) (lf 119860593524930) (lf 119860593524930)) (lf 8389566565)) (node (node (lf 5838675991) (lf 125357412778084) (lf 5838675991) (lf 5838675991)) (node (lf 106114751733905) (lf 1112496870838009888) (lf 106114751733905) (lf 106114751733905)) (node (lf 52232641470535) (lf 8707583863400931000346) (lf 52232641470535) (lf 52232641470535)) (lf 17114587327)) (node (node (lf 10805813389) (lf 837753101628162072) (lf 10805813389) (lf 10805813389)) (node (lf 12819341499) (lf 7231754255613330292744) (lf 12819341499) (lf 12819341499)) (node (lf 140202699612319) (lf 8707800039481580060704) (lf 140202699612319) (lf 140202699612319)) (lf 3375425)) (node (node (lf 1859747) (lf 8264916051025648255006) (lf 1859747) (lf 1859747)) (node (lf 17114341567) (lf 999873890375745544) (lf 17114341567) (lf 17114341567)) (node (lf 15369576617) (lf 8707863105269526151228) (lf 15369576617) (lf 15369576617)) (lf 3424633))) (node (node (node (lf 1155085) (lf 107213927415852) (lf 1155085) (lf 1155085)) (node (lf 12684992653) (lf 882782497342382092) (lf 12684992653) (lf 12684992653)) (node (lf 6375989319) (lf 738678302235164686) (lf 6375989319) (lf 6375989319)) (lf 974935)) (node (node (lf 10268893321) (lf 954848892573876252) (lf 10268893321) (lf 10268893321)) (node (lf 103916265447589) (lf 1112510065246175268) (lf 103916265447589) (lf 103916265447589)) (node (lf 123159665344664) (lf 8117414153830718210074) (lf 123159665344664) (lf 123159665344664)) (lf 3195149)) (node (node (lf 52228882915351) (lf 7822176177757792567324) (lf 52228882915351) (lf 52228882915351)) (node (lf 68723570860077) (lf 1062924286097997832) (lf 68723570860077) (lf 68723570860077)) (node (lf 15101321437) (lf 882795691616272420) (lf 15101321437) (lf 15101321437)) (lf 3260753)) (node (node (lf 1026915284316102818) (lf 1134999473396514856) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 106115691323553) (lf 990868890009583628) (lf 106115691323553) (lf 106115691323553)) (node (lf 68727060930605) (lf 1062971565098647622) (lf 68727060930605) (lf 68727060930605)) (lf 3506559))) (node (node (node (lf 88520417976457) (lf 878307492936286266) (lf 88520417976457) (lf 88520417976457)) (node (lf 1360121175547961382) (lf 98417296834574) (lf 1360121175547961382) (lf 1360121175547961382)) (node (lf 123709085524113) (lf 846773490995822606) (lf 123709085524113) (lf 123709085524113)) (lf 1144052860663316666)) (node (node (lf 32437673631771) (lf 92368641327144) (lf 32437673631771) (lf 32437673631771)) (node (lf 2023609) (lf 1112503469786923068) (lf 2023609) (lf 2023609)) (node (lf 1810525) (lf 6493992592248802672672) (lf 1810525) (lf 1810525)) (lf 3277083)) (node (node (lf 999903581552459926) (lf 810733702887145500) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 106115557187757) (lf 7674566185375712411656) (lf 106115557187757) (lf 106115557187757)) (node (lf 15101206689) (lf 846773491667009584) (lf 15101206689) (lf 15101206689)) (lf 3162463)) (node (node (lf 26940786663433) (lf 8264979113515059462196) (lf 26940786663433) (lf 26940786663433)) (node (lf 178127595274309) (lf 720652910891106316) (lf 178127595274309) (lf 178127595274309)) (lf 17047535790) (lf 126456924602470))) (node (node (node (lf 1237139) (lf 125357748936804) (lf 1237139) (lf 1237139)) (node (lf 62126769446957) (lf 129749620252686) (lf 62126769446957) (lf 62126769446957)) (node (lf 14832804051) (lf 1062957271447273486) (lf 14832804051) (lf 14832804051)) (lf 16980549821)) (node (node (lf 51129237069837) (lf 105562780926016) (lf 51129237069837) (lf 51129237069837)) (node (lf 8120705081) (lf 129754385449030) (lf 8120705081) (lf 8120705081)) (node (lf 8265136760400524181660) (lf 846764695573987360) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3309873)) (node (node (lf 106113677893785) (lf 9371909845535072895004) (lf 106113677893785) (lf 106113677893785)) (node (lf 9298023808194401697948) (lf 8117360100739585015816) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 16443613413) (lf 8707800048277673082928) (lf 16443613413) (lf 16443613413)) (lf 3178861)) (node (node (lf 12416524453) (lf 123153356292192) (lf 12416524453) (lf 12416524453)) (node (lf 13490495625) (lf 7674638245168773726220) (lf 13490495625) (lf 13490495625)) (lf 2007267) (lf 878304192388087836))))) (node (node (node (node (node (lf 1597575) (lf 1026927927893983260) (lf 1597575) (lf 1597575)) (node (lf 6789194545579406164104) (lf 630578722608611336) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1646729) (lf 846753700457709580) (lf 1646729) (lf 1646729)) (lf 2056419)) (node (node (lf 12147957907) (lf 139651400097918) (lf 12147957907) (lf 12147957907)) (node (lf 11216124835161333678120) (lf 720660610760835098) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 14295916741) (lf 990906273405468686) (lf 14295916741) (lf 14295916741)) (lf 9335178535360133824700)) (node (node (lf 51131384569869) (lf 13422952568) (lf 51131384569869) (lf 51131384569869)) (node (lf 12416622761) (lf 1112511167710609488) (lf 12416622761) (lf 12416622761)) (node (lf 1826911) (lf 882793492593016864) (lf 1826911) (lf 1826911)) (lf 3522869)) (node (node (lf 123708011454617) (lf 1026906485001322524) (lf 123708011454617) (lf 123708011454617)) (node (lf 4362592303) (lf 7674692286165279014920) (lf 4362592303) (lf 4362592303)) (node (lf 15369543845) (lf 8191237177614407335996) (lf 15369543845) (lf 15369543845)) (lf 3285391))) (node (node (node (lf 84122371432583) (lf 107213658980392) (lf 84122371432583) (lf 84122371432583)) (node (lf 33538124849165) (lf 135799081385996) (lf 33538124849165) (lf 33538124849165)) (node (lf 14832738501) (lf 8707800028486463782924) (lf 14832738501) (lf 14832738501)) (lf 7852433461)) (node (node (lf 14429659287) (lf 13087211632) (lf 14429659287) (lf 14429659287)) (node (lf 864788446778294416) (lf 1112510064977739808) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 14430150857) (lf 7674584209669826576410) (lf 14430150857) (lf 14430150857)) (lf 17047716064)) (node (node (lf 12684861581) (lf 6862900449926877265948) (lf 12684861581) (lf 12684861581)) (node (lf 16845889723) (lf 8707493781512778776584) (lf 16845889723) (lf 16845889723)) (node (lf 9371954918371161129118) (lf 792723699068698660) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3195205)) (node (node (lf 55528894341157) (lf 810734802398773278) (lf 55528894341157) (lf 55528894341157)) (node (lf 17114325167) (lf 8191345235418162102280) (lf 17114325167) (lf 17114325167)) (node (lf 15436677288) (lf 8117504248913009967172) (lf 15436677288) (lf 15436677288)) (lf 3187075))) (node (node (node (lf 112711552966797) (lf 107214061568046) (lf 112711552966797) (lf 112711552966797)) (node (lf 130304007577765) (lf 135799081844748) (lf 130304007577765) (lf 130304007577765)) (node (lf 1827023) (lf 936836688792256526) (lf 1827023) (lf 1827023)) (lf 1693419988264583224)) (node (node (lf 10805780617) (lf 774706006990356510) (lf 10805780617) (lf 10805780617)) (node (lf 16443220149) (lf 1112496871911751728) (lf 16443220149) (lf 16443220149)) (node (lf 6241869851) (lf 8117450182627737239578) (lf 6241869851) (lf 6241869851)) (lf 3211535)) (node (node (lf 88521357615255) (lf 7084324429206577840156) (lf 88521357615255) (lf 88521357615255)) (node (lf 68723839311917) (lf 7231817306008113594376) (lf 68723839311917) (lf 68723839311917)) (node (lf 15101321425) (lf 936838887815823396) (lf 15101321425) (lf 15101321425)) (lf 3359063)) (node (node (lf 6912548903) (lf 9297969755648862617644) (lf 6912548903) (lf 6912548903)) (node (lf 12953559217) (lf 6936669403027247153164) (lf 12953559217) (lf 12953559217)) (lf 13429788191944845590572) (lf 107213659177000))) (node (node (node (lf 114910844559501) (lf 1035935129162006586) (lf 114910844559501) (lf 114910844559501)) (node (lf 12819243183) (lf 135802302988302) (lf 12819243183) (lf 12819243183)) (node (lf 1008921229322158224) (lf 1062946276330831886) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 14020088513050675347548)) (node (node (lf 120409073901723) (lf 94567664582700) (lf 120409073901723) (lf 120409073901723)) (node (lf 1564823) (lf 936856482619195460) (lf 1564823) (lf 1564823)) (node (lf 12839492374438441861204) (lf 8117306070738196004896) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 3178785)) (node (node (lf 53330676293661) (lf 837755300651417628) (lf 53330676293661) (lf 53330676293661)) (node (lf 139100906021021) (lf 6936714436824497684488) (lf 139100906021021) (lf 139100906021021)) (node (lf 1035953273856082082) (lf 882802288686039088) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3490145)) (node (node (lf 10920688686960707141640) (lf 1008905280094470196) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 1026932878649893058) (lf 6493992581253686394892) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 202317723697232) (lf 878287699444989976)))) (node (node (node (node (lf 106663500726406) (lf 878296495940796446) (lf 106663500726406) (lf 106663500726406)) (node (lf 102266259734690) (lf 738665109102297096) (lf 102266259734690) (lf 102266259734690)) (node (lf 181426532859982) (lf 8707709956493916209164) (lf 181426532859982) (lf 181426532859982)) (lf 1728691)) (node (node (lf 14295670941) (lf 117660831318102) (lf 14295670941) (lf 14295670941)) (node (lf 97318524526737) (lf 1112496870435356698) (lf 97318524526737) (lf 97318524526737)) (node (lf 16443416773) (lf 6051252716781923729434) (lf 16443416773) (lf 16443416773)) (lf 14093884496544902398014)) (node (node (lf 121506840682651) (lf 123154966970464) (lf 121506840682651) (lf 121506840682651)) (node (lf 12416524441) (lf 1112518865231642718) (lf 12416524441) (lf 12416524441)) (node (lf 69825498701855) (lf 8707745996286051516448) (lf 69825498701855) (lf 69825498701855)) (lf 3359035)) (node (node (lf 8265006124671624773784) (lf 85769960947740) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 8523341883) (lf 882780298453483528) (lf 8523341883) (lf 8523341883)) (node (lf 1892455) (lf 999902477678067772) (lf 1892455) (lf 1892455)) (lf 3482023))) (node (node (node (lf 110511187435657) (lf 878304193461829676) (lf 110511187435657) (lf 110511187435657)) (node (lf 11879686309) (lf 1112477078286237708) (lf 11879686309) (lf 11879686309)) (node (lf 14832738445) (lf 720660604922314766) (lf 14832738445) (lf 14832738445)) (lf 16443547861)) (node (node (lf 14429708439) (lf 711654512695427100) (lf 14429708439) (lf 14429708439)) (node (lf 1532083) (lf 806241101328810020) (lf 1532083) (lf 1532083)) (node (lf 14430052505) (lf 7231916395095520575514) (lf 14430052505) (lf 14430052505)) (lf 17047486656)) (node (node (lf 8117414157133615939724) (lf 8264852999531353325596) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 35738222026805) (lf 792708304429236232) (lf 35738222026805) (lf 35738222026805)) (node (lf 53332690051105) (lf 8707655926492527198244) (lf 53332690051105) (lf 53332690051105)) (lf 3293511)) (node (node (lf 125905424130211) (lf 6862999535715749363752) (lf 125905424130211) (lf 125905424130211)) (node (lf 11806208975238779568176) (lf 720652908340822028) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1630370142566047842) (lf 8707854102468317904964) (lf 1630370142566047842) (lf 1630370142566047842)) (lf 3416479))) (node (node (node (lf 918828892453732493) (lf 109964250480692) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 130304812884133) (lf 1112510063635562508) (lf 130304812884133) (lf 130304812884133)) (node (lf 184724396580942) (lf 846766893925957646) (lf 184724396580942) (lf 184724396580942)) (lf 8389615723)) (node (node (lf 1253513) (lf 1008893187614048286) (lf 1253513) (lf 1253513)) (node (lf 466983) (lf 999897535378866224) (lf 466983) (lf 466983)) (node (lf 16846135515) (lf 990876586591436826) (lf 16846135515) (lf 16846135515)) (lf 3326223)) (node (node (lf 122608365609119) (lf 7822203199355556839452) (lf 122608365609119) (lf 122608365609119)) (node (lf 68723570745373) (lf 8191047997842755108872) (lf 68723570745373) (lf 68723570745373)) (node (lf 1843421) (lf 8117504231320823922724) (lf 1843421) (lf 1843421)) (lf 3490135)) (node (node (lf 15503532199) (lf 8265006130714777223212) (lf 15503532199) (lf 15503532199)) (node (lf 12953460897) (lf 8117261023746805940236) (lf 12953460897) (lf 12953460897)) (lf 138554371768524) (lf 107214867136570))) (node (node (node (lf 114910844690577) (lf 1026927930309902400) (lf 114910844690577) (lf 114910844690577)) (node (lf 26941189365801) (lf 12013060110) (lf 26941189365801) (lf 26941189365801)) (node (lf 8043744303020015894674) (lf 990895278289027086) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 114852565098911132447113276)) (node (node (lf 981886983818403986) (lf 864790094165835828) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 2023575) (lf 1062957276212330564) (lf 2023575) (lf 2023575)) (node (lf 12839492374438441811996) (lf 7231916398394055458848) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 3326241)) (node (node (lf 10625756967207516225564) (lf 8265006121918684200988) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 106115557073053) (lf 8117306057544056471560) (lf 106115557073053) (lf 106115557073053)) (node (lf 13134604257418382426180) (lf 8707746005082144538672) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3359079)) (node (node (lf 92919941079177) (lf 1135006070466281524) (lf 92919941079177) (lf 92919941079177)) (node (lf 179226167328839) (lf 7674584201973245181964) (lf 179226167328839) (lf 179226167328839)) (lf 958547) (lf 1026927927625547800)))) (node (node (node (node (lf 303117) (lf 878296496611885096) (lf 303117) (lf 303117)) (node (lf 12483674274) (lf 98415418064904) (lf 12483674274) (lf 12483674274)) (node (lf 1695939) (lf 8191237151226128269324) (lf 1695939) (lf 1695939)) (lf 8121131109)) (node (node (lf 116560313417874) (lf 1135030264486920288) (lf 116560313417874) (lf 116560313417874)) (node (lf 106114751766697) (lf 1112485875721568288) (lf 106114751766697) (lf 106114751766697)) (node (lf 14832804037) (lf 720660607472500762) (lf 14832804037) (lf 14832804037)) (lf 2089151)) (node (node (lf 103914386186381) (lf 702645112269930520) (lf 103914386186381) (lf 103914386186381)) (node (lf 94905178124558541550665754) (lf 6051162634893771505672) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 105785658228184424664121374) (lf 1062937480237989920) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3277117)) (node (node (lf 1351843) (lf 9372080982320913285148) (lf 1351843) (lf 1351843)) (node (lf 12953575611) (lf 8707745983091911983112) (lf 12953575611) (lf 12953575611)) (node (lf 15504023753) (lf 8707800054874742849596) (lf 15504023753) (lf 15504023753)) (lf 3252619))) (node (node (node (lf 900812294115631238) (lf 1026927928967725100) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 12684992677) (lf 1112485874379390988) (lf 12684992677) (lf 12684992677)) (node (lf 5436465223) (lf 84667093172238) (lf 5436465223) (lf 5436465223)) (lf 991351)) (node (node (lf 1261038684137005078) (lf 810733704497758236) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 93091568025198314593337380) (lf 98417297113124) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 15101141145) (lf 7231970438291049119770) (lf 15101141145) (lf 15101141145)) (lf 3383707)) (node (node (lf 52229017165851) (lf 9371657643955939688476) (lf 52229017165851) (lf 52229017165851)) (node (lf 33539064504365) (lf 936823494652575752) (lf 33539064504365) (lf 33539064504365)) (node (lf 1585320401323032608) (lf 8117414159328276348964) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3178833)) (node (node (lf 125906229469349) (lf 837761897184313384) (lf 125906229469349) (lf 125906229469349)) (node (lf 11806208974138999439392) (lf 882782497342078988) (lf 11806208974138999439392) (lf 11806208974138999439392)) (node (lf 68726792478765) (lf 1062963868517138502) (lf 68726792478765) (lf 68726792478765)) (lf 3383707))) (node (node (node (lf 148439304486927) (lf 107214464221236) (lf 148439304486927) (lf 148439304486927)) (node (lf 1433647) (lf 1112518859728715788) (lf 1433647) (lf 1433647)) (node (lf 123709085573265) (lf 990882084149297166) (lf 123709085573265) (lf 123709085573265)) (lf 16980598971)) (node (node (lf 12416458905) (lf 783718703803252776) (lf 12416458905) (lf 12416458905)) (node (lf 1515699) (lf 103366106071100) (lf 1515699) (lf 1515699)) (node (lf 14967070875) (lf 8191291202118238208026) (lf 14967070875) (lf 14967070875)) (lf 3522841)) (node (node (lf 999887088878043286) (lf 9371729701549977747484) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 95509714816837451367415836) (lf 6936696422425988169736) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1843409) (lf 8707854084876131860516) (lf 1843409) (lf 1843409)) (lf 3277149)) (node (node (lf 15503581351) (lf 9298167914032467279916) (lf 15503581351) (lf 15503581351)) (node (lf 1859779) (lf 6493974566855176880140) (lf 1859779) (lf 1859779)) (lf 1135037413527748780) (lf 117660831580246))) (node (node (node (lf 936845490254913676) (lf 116561655914580) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 62126769446959) (lf 120958292295694) (lf 62126769446959) (lf 62126769446959)) (node (lf 1531287651155091538) (lf 936856480001851406) (lf 1531287651155091538) (lf 1531287651155091538)) (lf 16980598973)) (node (node (lf 33537319477275) (lf 1008911879311720512) (lf 33537319477275) (lf 33537319477275)) (node (lf 8120639541) (lf 135804450734150) (lf 8120639541) (lf 8120639541)) (node (lf 139103053717661) (lf 8191147090228696973344) (lf 139103053717661) (lf 139103053717661)) (lf 3522863)) (node (node (lf 106113677910161) (lf 954848890963263516) (lf 106113677910161) (lf 106113677910161)) (node (lf 139100905971885) (lf 7231916385199915925512) (lf 139100905971885) (lf 139100905971885)) (node (lf 15369789637) (lf 1062946276331012144) (lf 15369789637) (lf 15369789637)) (lf 3506535)) (node (node (lf 97318121808009) (lf 9298167921729048674362) (lf 97318121808009) (lf 97318121808009)) (node (lf 14027399365) (lf 6936768482219049484300) (lf 14027399365) (lf 14027399365)) (lf 111830139851395718072385586) (lf 878296495806578716)))) (node (node (node (node (lf 11208302727) (lf 1008913530189774888) (lf 11208302727) (lf 11208302727)) (node (lf 59926672416805) (lf 1112510063367127048) (lf 59926672416805) (lf 59926672416805)) (node (lf 14027432133) (lf 999876089399001100) (lf 14027432133) (lf 14027432133)) (lf 8389566549)) (node (node (lf 5838725143) (lf 1135032463510175844) (lf 5838725143) (lf 5838725143)) (node (lf 864788446912544936) (lf 98417028677664) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 12618104422856248672278) (lf 6493992588950267789338) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 17114833121)) (node (node (lf 12684894365) (lf 1134990677303558168) (lf 12684894365) (lf 12684894365)) (node (lf 12685107355) (lf 630578719320277000) (lf 12685107355) (lf 12685107355)) (node (lf 140202699579551) (lf 8707854082677108604960) (lf 140202699579551) (lf 140202699579551)) (lf 3408193)) (node (node (lf 1351717) (lf 8412490003615593103390) (lf 1351717) (lf 1351717)) (node (lf 12819325103) (lf 1062924286098456584) (lf 12819325103) (lf 12819325103)) (node (lf 15436906696) (lf 936856480001867844) (lf 15436906696) (lf 15436906696)) (lf 3449251))) (node (node (node (lf 147337511141389) (lf 1135014320024813612) (lf 147337511141389) (lf 147337511141389)) (node (lf 15906349229) (lf 882803942651101196) (lf 15906349229) (lf 15906349229)) (node (lf 5302181903) (lf 792721498568917006) (lf 5302181903) (lf 5302181903)) (lf 2089207)) (node (node (lf 1253527) (lf 1008892088102420508) (lf 1253527) (lf 1253527)) (node (lf 12685090997) (lf 1062947929356861476) (lf 12685090997) (lf 12685090997)) (node (lf 117661972889752) (lf 8191201130125690634266) (lf 117661972889752) (lf 117661972889752)) (lf 3260685)) (node (node (lf 52228882915343) (lf 8264898035527627112476) (lf 52228882915343) (lf 52228882915343)) (node (lf 68723570860061) (lf 5903651732698609958920) (lf 68723570860061) (lf 68723570860061)) (node (lf 123710025212065) (lf 7674728330355460833316) (lf 123710025212065) (lf 123710025212065)) (lf 3293521)) (node (node (lf 1026919682362613922) (lf 1134999473396580392) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 12953575601) (lf 999876089398542348) (lf 12953575601) (lf 12953575601)) (node (lf 68726792429613) (lf 8191345275000580702288) (lf 68726792429613) (lf 68726792429613)) (lf 3539327))) (node (node (node (lf 97316510998665) (lf 109964250529850) (lf 97316510998665) (lf 97316510998665)) (node (lf 11879702695) (lf 135800692178958) (lf 11879702695) (lf 11879702695)) (node (lf 1008921229322191048) (lf 882802288551657486) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 2072701)) (node (node (lf 1270064574955225115) (lf 837764098355052588) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 1564851) (lf 990895284127760444) (lf 1564851) (lf 1564851)) (node (lf 68725987057749) (lf 6936714450018637217824) (lf 68725987057749) (lf 68725987057749)) (lf 3326235)) (node (node (lf 1318945) (lf 9297969746852769595420) (lf 1318945) (lf 1318945)) (node (lf 106115557187741) (lf 8117288043145546956808) (lf 106115557187741) (lf 106115557187741)) (node (lf 6913040483) (lf 7674692308155511570480) (lf 6913040483) (lf 6913040483)) (lf 3211615)) (node (node (lf 31339370061861) (lf 837768494790950964) (lf 31339370061861) (lf 31339370061861)) (node (lf 125908377215173) (lf 7674566187574735667212) (lf 125908377215173) (lf 125908377215173)) (lf 15436726446) (lf 13087408240))) (node (node (node (lf 1269907) (lf 126457260564582) (lf 1269907) (lf 1269907)) (node (lf 62126769446953) (lf 129754385448974) (lf 62126769446953) (lf 62126769446953)) (node (lf 14295916741) (lf 114354578571278) (lf 14295916741) (lf 14295916741)) (lf 16980484317)) (node (node (lf 51131384569883) (lf 1135012668878323776) (lf 51131384569883) (lf 51131384569883)) (node (lf 3825541145) (lf 135805524607046) (lf 3825541145) (lf 3825541145)) (node (lf 9298167940976811344028) (lf 7674692299359418548256) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 3326257)) (node (node (lf 106113677893777) (lf 1008892085954936860) (lf 106113677893777) (lf 106113677893777)) (node (lf 9298023808194401632412) (lf 8191147077034557440008) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 15906676933) (lf 8191345257408394657840) (lf 15906676933) (lf 15906676933)) (lf 3195245)) (node (node (lf 11342749833) (lf 1135030259722092640) (lf 11342749833) (lf 11342749833)) (node (lf 13490495625) (lf 8117360102938608271372) (lf 13490495625) (lf 13490495625)) (lf 2007251) (lf 878307490923020316))))) (node (node (node (node (node (lf 1335443) (lf 107212853608476) (lf 1335443) (lf 1335443)) (node (lf 11745468579) (lf 1112466082901360648) (lf 11745468579) (lf 11745468579)) (node (lf 745551) (lf 7674692288364302270476) (lf 745551) (lf 745551)) (lf 2056403)) (node (node (lf 12147990681) (lf 1035944475614822484) (lf 12147990681) (lf 12147990681)) (node (lf 11216124835161333661736) (lf 806241100657721370) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 14832804037) (lf 999913472794427406) (lf 14832804037) (lf 14832804037)) (lf 2089087)) (node (node (lf 10478164998020239958042) (lf 117657408766038) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 12416622745) (lf 1062963873282097232) (lf 12416622745) (lf 12416622745)) (node (lf 53332690034719) (lf 7674728328156437577760) (lf 53332690034719) (lf 53332690034719)) (lf 3359031)) (node (node (lf 123708011454609) (lf 9298185919634883772444) (lf 123708011454609) (lf 123708011454609)) (node (lf 4362592287) (lf 8117414143935113560072) (lf 4362592287) (lf 4362592287)) (node (lf 130307497435301) (lf 8707746011679214305340) (lf 130307497435301) (lf 130307497435301)) (lf 3408241))) (node (node (node (lf 92918464454791) (lf 1135014319756378152) (lf 92918464454791) (lf 92918464454791)) (node (lf 59927477723173) (lf 806229005090111500) (lf 59927477723173) (lf 59927477723173)) (node (lf 15906480325) (lf 8191345237617185357836) (lf 15906480325) (lf 15906480325)) (lf 16980549861)) (node (node (lf 10671546515) (lf 138551552344176) (lf 10671546515) (lf 10671546515)) (node (lf 434227) (lf 1112511164489383968) (lf 434227) (lf 434227)) (node (lf 14430150809) (lf 8191093043734633545754) (lf 14430150809) (lf 14430150809)) (lf 17047716032)) (node (node (lf 14832345229) (lf 7084261378811794538524) (lf 14832345229) (lf 14832345229)) (node (lf 16845856923) (lf 693629111150690312) (lf 16845856923) (lf 16845856923)) (node (lf 9371954918370892693662) (lf 7674638258362913259556) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3162439)) (node (node (lf 10773348927599370633253) (lf 1008893185466564638) (lf 10773348927599370633253) (lf 10773348927599370633253)) (node (lf 17114325151) (lf 8707854069482969071624) (lf 17114325151) (lf 17114325151)) (node (lf 15302459560) (lf 8191291225207982391364) (lf 15302459560) (lf 15302459560)) (lf 3219847))) (node (node (node (lf 94568470151309) (lf 1135014320159031342) (lf 94568470151309) (lf 94568470151309)) (node (lf 103915728511117) (lf 936847138179645452) (lf 103915728511117) (lf 103915728511117)) (node (lf 1712209) (lf 990879885126008846) (lf 1712209) (lf 1712209)) (lf 206716307161144)) (node (node (lf 12416458905) (lf 810734804009386014) (lf 12416458905) (lf 12416458905)) (node (lf 16443154597) (lf 135801497763888) (lf 16443154597) (lf 16443154597)) (node (lf 6376087579) (lf 8191237158922709663770) (lf 6376087579) (lf 6376087579)) (lf 3244303)) (node (node (lf 105014166282395) (lf 8264916049926136627228) (lf 105014166282395) (lf 105014166282395)) (node (lf 68723839311901) (lf 693629114103578632) (lf 68723839311901) (lf 68723839311901)) (node (lf 123710025113761) (lf 990882084149575716) (lf 123710025113761) (lf 123710025113761)) (lf 3408215)) (node (node (lf 6912598055) (lf 7084387488397454164012) (lf 6912598055) (lf 6912598055)) (node (lf 12953559201) (lf 7231817308207136849932) (lf 12953559201) (lf 12953559201)) (lf 13429788193594314358828) (lf 107213927612460))) (node (node (node (lf 97317584773257) (lf 107214866874426) (lf 97317584773257) (lf 97317584773257)) (node (lf 1433767) (lf 107756703342606) (lf 1433767) (lf 1433767)) (node (lf 1008921229187940496) (lf 882808885621522446) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 14020088513050675347516)) (node (node (lf 837756402579759250) (lf 1135001673762045996) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 2023615) (lf 1112503470323793988) (lf 2023615) (lf 2023615)) (node (lf 12839366271999406669852) (lf 8191093047033168429088) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 3211553)) (node (node (lf 53330676293657) (lf 9297996768450533867548) (lf 53330676293657) (lf 53330676293657)) (node (lf 106115557138605) (lf 7231862342004387381256) (lf 106115557138605) (lf 106115557138605)) (node (lf 1876069) (lf 7674728336952530599984) (lf 1876069) (lf 1876069)) (lf 3514795)) (node (node (lf 10920724715757726105608) (lf 9298167918430513791028) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1026937276696404162) (lf 6936714439023520940044) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 202317723697200) (lf 878296495538143256)))) (node (node (node (node (lf 106505) (lf 878304192522305566) (lf 106505) (lf 106505)) (node (lf 11678351522) (lf 1112479277041090568) (lf 11678351522) (lf 11678351522)) (node (lf 1695949) (lf 882782497476739084) (lf 1695949) (lf 1695949)) (lf 9224480056518695862450)) (node (node (lf 98966516727954) (lf 1135024766928781398) (lf 98966516727954) (lf 98966516727954)) (node (lf 106114751783081) (lf 1112503467505221658) (lf 106114751783081) (lf 106114751783081)) (node (lf 1745093) (lf 6493974574551758274586) (lf 1745093) (lf 1745093)) (lf 2089211)) (node (node (lf 10537361549) (lf 1135030261064368224) (lf 10537361549) (lf 10537361549)) (node (lf 864792845361676440) (lf 630578715562180616) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 69825364418591) (lf 936836688792567840) (lf 69825364418591) (lf 69825364418591)) (lf 3506491)) (node (node (lf 8265006124671624741008) (lf 1144000075715706908) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 4228243487) (lf 7674728314962298044424) (lf 4228243487) (lf 4228243487)) (node (lf 1612353544697692198) (lf 1062952873400778812) (lf 1612353544697692198) (lf 1612353544697692198)) (lf 3506545))) (node (node (node (lf 110512261177481) (lf 878307491996762156) (lf 110512261177481) (lf 110512261177481)) (node (lf 12685025453) (lf 806234502648332300) (lf 12685025453) (lf 12685025453)) (node (lf 15906480269) (lf 738675003700232206) (lf 15906480269) (lf 15906480269)) (lf 16443547829)) (node (node (lf 14429642887) (lf 756690508969213980) (lf 14429642887) (lf 14429642887)) (node (lf 1466531) (lf 846775147242684452) (lf 1466531) (lf 1466531)) (node (lf 15101239497) (lf 792718201510559770) (lf 15101239497) (lf 15101239497)) (lf 16913268928)) (node (node (lf 1302559) (lf 711654510547943452) (lf 1302559) (lf 1302559)) (node (lf 35738222026797) (lf 846751500762988552) (lf 35738222026797) (lf 35738222026797)) (node (lf 53332689952801) (lf 7231970443788607258660) (lf 53332689952801) (lf 53332689952801)) (lf 3162443)) (node (node (lf 99517413499043) (lf 810740299420041256) (lf 99517413499043) (lf 99517413499043)) (node (lf 11806208975238779568160) (lf 738667307118739468) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1941613) (lf 8707863109667572662340) (lf 1941613) (lf 1941613)) (lf 3441021))) (node (node (node (lf 112161730035853) (lf 1008913530995081268) (lf 112161730035853) (lf 112161730035853)) (node (lf 130303739076749) (lf 999897532962947084) (lf 130303739076749) (lf 130303739076749)) (node (lf 184725470322766) (lf 882795691481792526) (lf 184725470322766) (lf 184725470322766)) (lf 8389615675)) (node (node (lf 1515673) (lf 86871083188254) (lf 1515673) (lf 1515673)) (node (lf 516135) (lf 1062947930162167856) (lf 516135) (lf 516135)) (node (lf 14832853147) (lf 999883785980395546) (lf 14832853147) (lf 14832853147)) (lf 3375385)) (node (node (lf 122606218076311) (lf 7895990175650529263644) (lf 122606218076311) (lf 122606218076311)) (node (lf 95509714830349899919687724) (lf 8707556831907562078216) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 15101304993) (lf 8191291207615796346916) (lf 15101304993) (lf 15101304993)) (lf 3178845)) (node (node (lf 11745419427) (lf 9298023798844391161900) (lf 11745419427) (lf 11745419427)) (node (lf 7121298999747529801888) (lf 8191048000041778364428) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 138554371768492) (lf 107215269789760))) (node (node (node (lf 792721505079361672) (lf 1035935129564659776) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 62125695688749) (lf 16576462862) (lf 62125695688749) (lf 62125695688749)) (node (lf 1744981) (lf 999902477677985806) (lf 1744981) (lf 1744981)) (lf 14020088509751603462204)) (node (node (lf 981886983952621714) (lf 1008905282241953844) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 9076653869361316282518) (lf 1112518863486812228) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 139103053766869) (lf 792721500045443104) (lf 139103053766869) (lf 139103053766869)) (lf 3195173)) (node (node (lf 10625756967207516209176) (lf 8265096193911231774748) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 139101174472877) (lf 8191093033839028895752) (lf 139101174472877) (lf 139101174472877)) (node (lf 13134604257418382426148) (lf 936845484885590064) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3408231)) (node (node (lf 11342766245) (lf 8265006138411358617658) (lf 11342766245) (lf 11342766245)) (node (lf 179227241070663) (lf 8117306059743079727116) (lf 179227241070663) (lf 179227241070663)) (lf 1007715) (lf 107212585173016)))) (node (node (node (node (lf 565261) (lf 878300894658461736) (lf 565261) (lf 565261)) (node (lf 1417261) (lf 135798813409288) (lf 1417261) (lf 1417261)) (node (lf 1794255) (lf 8707745985290935238668) (lf 1794255) (lf 1794255)) (lf 8121131093)) (node (node (lf 116560313417880) (lf 1035953271707844708) (lf 116560313417880) (lf 116560313417880)) (node (lf 97318390276241) (lf 1112492472791433248) (lf 97318390276241) (lf 97318390276241)) (node (lf 16443416773) (lf 7674566195271317061658) (lf 16443416773) (lf 16443416773)) (lf 17114587327)) (node (node (lf 121506572230797) (lf 711652312061558808) (lf 121506572230797) (lf 121506572230797)) (node (lf 11585104750433446281242) (lf 6493884492663606050824) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 123710025162911) (lf 8117504229121800667168) (lf 123710025162911) (lf 123710025162911)) (lf 3309885)) (node (node (lf 15235063971) (lf 756691606333358110) (lf 15235063971) (lf 15235063971)) (node (lf 12953575599) (lf 936823494653034504) (lf 12953575599) (lf 12953575599)) (node (lf 15504023721) (lf 8191345264005464424508) (lf 15504023721) (lf 15504023721)) (lf 3375481))) (node (node (node (lf 900812294652502150) (lf 1035935128222482476) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 11611185293) (lf 846775145632071692) (lf 11611185293) (lf 11611185293)) (node (lf 6376005711) (lf 936833390257324046) (lf 6376005711) (lf 6376005711)) (lf 1040503)) (node (node (lf 1261038683667218440) (lf 837755302262030364) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 11363716799950966136882) (lf 1112503468176310308) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 123159665344712) (lf 846761397039104026) (lf 123159665344712) (lf 123159665344712)) (lf 3227913)) (node (node (lf 18144022421519) (lf 6420223628153316507676) (lf 18144022421519) (lf 18144022421519)) (node (lf 33539064504349) (lf 990866690986328072) (lf 33539064504349) (lf 33539064504349)) (node (lf 15101321437) (lf 8191201135623248773156) (lf 15101321437) (lf 15101321437)) (lf 3211601)) (node (node (lf 125906229502117) (lf 837761897721184296) (lf 125906229502117) (lf 125906229502117)) (node (lf 106115691421873) (lf 76970511679500) (lf 106115691421873) (lf 106115691421873)) (node (lf 68727060930661) (lf 999920069864292422) (lf 68727060930661) (lf 68727060930661)) (lf 3441023))) (node (node (node (lf 148439304617999) (lf 107214464286772) (lf 148439304617999) (lf 148439304617999)) (node (lf 26941189316623) (lf 98417028366350) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912724066449) (lf 999889283538255886) (lf 114912724066449) (lf 114912724066449)) (lf 17114816699)) (node (node (lf 12416393353) (lf 864783497096069160) (lf 12416393353) (lf 12416393353)) (node (lf 1564857) (lf 135802303070268) (lf 1564857) (lf 1564857)) (node (lf 14698569883) (lf 8707800036183045177370) (lf 14698569883) (lf 14698569883)) (lf 3162395)) (node (node (lf 999903581619609754) (lf 8264952078723155656732) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 95509714830349899516968988) (lf 7231844327605877866504) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 15101206689) (lf 8707863092075386617892) (lf 15101206689) (lf 15101206689)) (lf 3293533)) (node (node (lf 8486285992611741450374) (lf 1135001672419770412) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1613893) (lf 6936696424625011425292) (lf 1613893) (lf 1613893)) (lf 17114652847) (lf 123158389719136))) (node (node (node (lf 936845490254913672) (lf 117661167542358) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 35737416605737) (lf 135804450734094) (lf 35737416605737) (lf 35737416605737)) (node (lf 1531287650685304900) (lf 990899676335603726) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 16980549869)) (node (node (lf 51129505521691) (lf 1026926277821235264) (lf 51129505521691) (lf 51129505521691)) (node (lf 4362543145) (lf 122057803939910) (lf 4362543145) (lf 4362543145)) (node (lf 139103053652125) (lf 8707655924293503942688) (lf 139103053652125) (lf 139103053652125)) (lf 3178801)) (node (node (lf 123705863954577) (lf 9371900838335818137628) (lf 123705863954577) (lf 123705863954577)) (node (lf 139100905971869) (lf 792708305905909768) (lf 139100905971869) (lf 139100905971869)) (node (lf 15369789605) (lf 8117504237917893689392) (lf 15369789605) (lf 15369789605)) (lf 3539303)) (node (node (lf 11879653541) (lf 1135009369001230394) (lf 11879653541) (lf 11879653541)) (node (lf 114912455598217) (lf 7231916387398939181068) (lf 114912455598217) (lf 114912455598217)) (lf 2023669) (lf 878297595318222876)))) (node (node (node (node (lf 91269532549255) (lf 1026927928699289640) (lf 91269532549255) (lf 91269532549255)) (node (lf 33538393350157) (lf 1062947927477813256) (lf 33538393350157) (lf 33538393350157)) (node (lf 14832771277) (lf 1062926485121712140) (lf 14832771277) (lf 14832771277)) (lf 8389566517)) (node (node (lf 10268893331) (lf 126456924340326) (lf 10268893331) (lf 10268893331)) (node (lf 797232803100295312) (lf 135800424022048) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14967038163) (lf 6936714446720102334490) (lf 14967038163) (lf 14967038163)) (lf 17114833089)) (node (node (lf 14832378013) (lf 6198817663272125448220) (lf 14832378013) (lf 14832378013)) (node (lf 16845873339) (lf 7674476113383164837896) (lf 16845873339) (lf 16845873339)) (node (lf 9371954918371161194702) (lf 8707863089876363362336) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3440961)) (node (node (lf 29140078370853) (lf 774706004842872862) (lf 29140078370853) (lf 29140078370853)) (node (lf 12819325087) (lf 8117504215927661133832) (lf 12819325087) (lf 12819325087)) (node (lf 15436906664) (lf 990899676335620164) (lf 15436906664) (lf 15436906664)) (lf 3473785))) (node (node (node (lf 95118293082253) (lf 878307492130979886) (lf 95118293082253) (lf 95118293082253)) (node (lf 15906218125) (lf 882782500765073420) (lf 15906218125) (lf 15906218125)) (node (lf 6375989263) (lf 846764694902669326) (lf 6375989263) (lf 6375989263)) (lf 2023655)) (node (node (lf 88520954929289) (lf 85771571560476) (lf 88520954929289) (lf 88520954929289)) (node (lf 12416622757) (lf 1112518861339328548) (lf 12416622757) (lf 12416622757)) (node (lf 123159665246360) (lf 8707709964190497603610) (lf 123159665246360) (lf 123159665246360)) (lf 3293453)) (node (node (lf 52228882882575) (lf 756690506821730332) (lf 52228882882575) (lf 52228882882575)) (node (lf 35738221977645) (lf 6051225685288554807304) (lf 35738221977645) (lf 35738221977645)) (node (lf 15101321425) (lf 8117450188125295378468) (lf 15101321425) (lf 15101321425)) (lf 3342673)) (node (node (lf 1026919682631049378) (lf 6862999537914772619308) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 12953575585) (lf 1062926485121253388) (lf 12953575585) (lf 12953575585)) (node (lf 13429788193594314408036) (lf 8707854109065387671632) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 107212585435160))) (node (node (node (lf 114908697043081) (lf 963877535123947578) (lf 114908697043081) (lf 114908697043081)) (node (lf 12819243183) (lf 98418102239246) (lf 12819243183) (lf 12819243183)) (node (lf 8265082710607389065360) (lf 96761721257998) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 68727731888189)) (node (node (lf 10404369013426501156891) (lf 864785696119324716) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 1466535) (lf 1112510066856788028) (lf 1466535) (lf 1466535)) (node (lf 53332555767837) (lf 7231862355198526914592) (lf 53332555767837) (lf 53332555767837)) (lf 3490077)) (node (node (lf 53330676293663) (lf 8264979100320919928860) (lf 53330676293663) (lf 53330676293663)) (node (lf 139101174472891) (lf 8191075019440519381000) (lf 139101174472891) (lf 139101174472891)) (node (lf 7181475939) (lf 8117414165925346115632) (lf 7181475939) (lf 7181475939)) (lf 3277151)) (node (node (lf 26940786647049) (lf 9297996781644673400884) (lf 26940786647049) (lf 26940786647049)) (node (lf 125908377247941) (lf 8117288045344570212364) (lf 125908377247941) (lf 125908377247941)) (lf 17047339182) (lf 13087408248))) (node (node (node (lf 1728659) (lf 13423370352) (lf 1728659) (lf 1728659)) (node (lf 11215908654132681343016) (lf 129750358917134) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1745107) (lf 120952453644302) (lf 1745107) (lf 1745107)) (lf 16980484285)) (node (node (lf 33537319477261) (lf 116561655496788) (lf 33537319477261) (lf 33537319477261)) (node (lf 8120639529) (lf 990906279244038224) (lf 8120639529) (lf 8120639529)) (node (lf 9298167940976811278492) (lf 8117414157129253093408) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 3391797)) (node (node (lf 123705863938193) (lf 1008892086491807772) (lf 123705863938193) (lf 123705863938193)) (node (lf 9298023808193998979228) (lf 8707655911099364409352) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 15906676901) (lf 882808885755805756) (lf 15906676901) (lf 15906676901)) (lf 3260781)) (node (node (lf 12416589993) (lf 1135033558257041510) (lf 12416589993) (lf 12416589993)) (node (lf 1712329) (lf 8191147079233580695564) (lf 1712329) (lf 1712329)) (lf 2007219) (lf 109964250284060))))))
set_option maxRecDepth 524288 in
private def p28340 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3ae46704e9f887e344c1d486930a8a1ab26ecceb508663b2c6ec8e9f020603fc60d8c19176e107c21f8c1d0a72118a765ceb504d601d46ec80f11d3e040c76680ff18362edc20f84cf087e307429c8ec69bb33afc13584091bb20eac77f87a70df20a0c12a8f010b861dfc3c287151d953c0660f8ead0d7e1d8438b8ecb9d960d4a77fc4090efa1aec2e1803d183d3bc668781031de13bf63d387129df70c2c1e74ef9880e3bde3bd87a50dae037277ac2bf01253bce73c818e9de338046d84eef8ab6118a776c25507520a0a772cc1d001e2e6a1a7c10301e210246da8ee51b62055e2e1807d099e1dfc076878506221c541a782b302ad3b6e2198eda9dd710b408b84cf1d8d3ba63c287550866101c23185290aa213a46884e9f8812343c5ed8e9f001e34445ac80171a0a0f441fb8e5a9cfb10246da8e7d18313b9e21180489dcb343c07a8cca9db71b9c76d816c9dc711bc2754ee19a8a3ae60ca8eb89dbf13a476dc52908c53b0626a80ee9d7f088410f8c1e9bb33a9c6ec8bda9d6b102421c8eb51d82320c63485c30f021d8435f877b0f4a1b5c21c843719023afc6218149186a3b645db8edb01fa31fc29e84c9085a3804709805b18e63b760098b329db710e421b8c81029230d4097840701b93b6607c803c9daf02cc0474ebf88721dfc3c287551d7e31fc3c087610d7e3ab45db843719023b56264842d1da7049c29d8ec69da308dc0274ecf8d1e177a374c7850dd13b3607f80f517913b2e1888e97842a3a5c1084ec98f4e1d42763c48b09f53b1610a800b08353b0621c8eb5086e10cc2048c83190231a474d86930b8631fc3be877f0f4e1e1437c87551d7e310c2a484331d820a0c1d486ac9d7f101c75f4ec385063b0612a85de9d7f14c47594ebd8efe37cc2744ebb88663a6a75cc23703713ade2a085249d3713243498e9a9d6b320c1108c689d67040c2744eb187a210a42c283e49d5f01f470b4ead81fe00f2755c07d1d5313540744ea5881236ec7528d8c9d4f102468a8cfb1d4b08842e14ea38efa10242e18ea1973a003c60f4e9b8a6e149273ac413081e39ce320863d0a3d383e18e80ea889339d421a8449087210247448e73085210947078e9b190631fc73f8bb69d3f345473f8bda9d3710d421c8c689c1f10a421a84490872102474d8531176e3a7c2098c431906383c750803c9d3f320c74f8ea1842e088c1148c5f1d16314274fc5290d261afc3b087810b86197462183c70d513a76048836901253a6e2128435087231fa36dc7850db53a66245812909f93a5e0ca82529d2b065410a4e938d261492748c6750cf6183a747c31f0cb53a360ca81ba9d17098470d4e89886a3a1e21b843919013a1624780909cff198c73f4e838192123c740c07d012139fe11581051cfb170c6eccdd9007939ee73487569cf30efc1e582ee9cef0ac4157800c9ceb109c739c435087231ca738c7610df539be349851e9cdb10bc0274e6b8406032c01b4e5b884a396a6e2c1c51b8939a63b087808a4f10a402745238a4e105c2914e6787f60f9a732c64b0d1318dc3444e3b85b20b5c0ad47338e661032360c6c10e321cfa35bc7950d6d1ece71d87b29cc71e9c3be471d8e3a0ada18ac2a901b60c52730c2a90629397e16c82d702a51ed63da87b29cbb131c09e80dc8e4b1e9c3924e5b890e0f8a72ccddf0d71395e39587950d8d395631c8dc48e431c8439187b09ca7033401947018f3a1c02386c7b50e1939462ae856c9c9f03ec59e4e4d8ae6183a718ce31056d392e1ff845c9c93034c0194e4781a60632722c47b0c1d0ad631a82f50569390e064808e9c830e942ee4745811613ea382c6350c2e375c3228e3b0e891ace3598704856f0a9c15b4e3f8f5a1d0a71ece37016d38ee3da879683d338d40f446f38f1a1bca71cc71f0f371e743cd4e378d621e8271ac6f30f1a1e7a719c2ff0c6a0a9c30c819f056b191415a8e318dfe1e620abc48b012905560aa82e502ad38be0b586bb1c5b1e9c3734e2b8d661c823c8c74b0ee71e343b946d18f5a1b4235ac6b50f2217d238ec71d0dff1eb437f47078d6a1c1c16946f18f3a1bc23b6c7b50ed91e2e3c6878a9c5318241774e278ca6183a369c59305dd1ac635886d29c4b0ab431e86570c1d0b2615582c89c47033401b4e218c9e0c4e15483129c3f1ed43a24e1d8a9e032408f81909c3706541074e198326075a70bc4cf01d1385631486849c27047c708c49509f5383e07880fb186a38360a48e0b80fa03a2704c1230091381e08d80489c0b1a543564e0387920ef41774e01885a049c0244dff8852012a6fec243009537ee35d87a70df137e618681cc9bef09842ee4df58d7a37ce3c287549be308fc2e84def818a023a6f6c4d10c1d37ae26a841a80cb019411884669bd3000c10080348e8f12742fa87470f5a1e4a393c7a50e4d379e0fe80349bcb110c2304de38d7237863d286c2817f02fc1774ddf8f4a1b5a6eec0531bb71b643d386c49bb31e043b086be88cf108c025446588ca103c23347658ece1d926ebc4690939073631f81cd05dd0e861d08657065106b60d6800c9bab10a41f24dd3870e057c1d9425b838e096a6e8c4a3014a13026e7c55d0add373614b8dcb807e094a6e4c2f1054e069419f82b483ff07fc0f882ee9b8f0bc419683ac9b8b15742c741a983520032321c6350c85) (q (ReplayFast.packedGroup 6 0x3b7e2a28ea2831f02cc0c74edb80a219747514ed787fe1192762c41d1d893b3617283ce9d970f4420d4e09890a152c70484849d8b0fcc22e4e87892a0fa61e883e89c13107c2198e4a8e931e743a44743832a06f2368c19b00191216028865d090a1d0c7048e870da13afe6db86631b753ade32e8eb58d261504352474380a210e43a18dd89d4f1a4c75b4743890a0144216865d024e15343a146ed8e321bb2751c6930d493a1e264842d0a76049c27f448580a2121470484391bb138266da86631b613766641866318fd1aa61d5816c890b014424286a90cba154c08f87438916140a354c7430826121402884331bb230643548e930292382466546a98a7a104c3544dd99bb210e42098433176e3a4c0a48c351c1303e408f88be9bbb03240c54dd98a7a104c02886a98cba10cc749869302ea1aa23a1ce870da336cc21f8c7c8d870c0c1e7454787a20fec1f244859d7e10cc2a38439087e30646878db31d5a0eac24245478a8e31f421b8c808a8f151c62180ff176d151e75f843318862edc1d5803d090b1a4c35f87610df63b0a142c6d10e8501462198eb500a231a46c4843f1b1a0a146028423090a33ec2a3806308c5121675a80511b1231a46c784851b160a146028423080e1b0c10b821d1a623b440ca8e1b01e2084c12a8311021e32dc0998ddd01bd1b0e1428c05084610fc6c684330812101c2e1877b0efe1e943c286c30eaa382427480f101ee32dc26a807d1bb203a2704c4330a52392a242ceb500a236246348d8f050a30142118409090a1e943bd85c3043a34c456ac1271da1121621f8d8d08661b0c6ec8e9a850b10fc6c68ad515ae10cc0078017002a2e0c6bf8d3107a20fdc20e83e307ca121424b85790c1e055e269841a80a33ad40ab8051042e088475f8db500c6119a028c157050a014438ac42300c6381a028c28502ae3ad463e843f1b6601441aa8e071b6210cc2098715199603f408d88be8e2b05247494355885a3822028c4091d6a36d42e1877f0f0a1c543be87a70df21dec3d286d718fa10fc6d9828502ae10cc02d8b971d463a9c6d880511996052408584d501d2002420d4051880e03f41aa828100a203721aac1d903be3b846a282b3046e06541aa831104253a9e7518eb518fa055c14284091b6a170c3bd87a50d8610fc6d981230a7a132427f84fb0c5231f421f8db3099214f45788af3086619cc3498e9b0a3e04bc0a6814908d6014c194860f04aa3a960cd82149d473ad463e8157050a10246da85c30ef61e9436b86c3087e36cc2198413085a010c6d88ea31d2715247494ea398fa10fc6d98407025e05240298ccb04aa03f406f85fb8622084229cc69b0a490d3e2fd86050d090a160ab8eb5050a14e41a78e9f8ab639f620184649bb304bc6ec80528a73055c75a828500d20d3e1a7843f1dca3a8c3d386f9086614e4709c2831bb30954668c6930bbd14e675a8157050a0d3c21f8ee50a8e0ea41a8c6930d590d3e5db800f16650a162048db5183239f463e8e7f01f210fc00b8db1199636cc6ce84cf0a7a109470941579d6a376414280f102ae08641108db51a96108c7684157850a03c46ec8eb502ae3b9c7784157850a0d4408180f5075603c46ec8eb5086610240ab843f069e108c02f8ed11d3e1be43d3877d0b863a9457e8afb19a214e46dc4e9f85060a1c12a8e9f142a285c5cd8b47173214e626a853900fa03b420d84ff09f60c9c1e983d50c52183a74fc1df1a8e328c6a484cf00fa14e4076841b09fe13ec2ef83d307aa18a4712434f87560d3a389c3d50c1d055e2048c83186a055c63f4351850a03c46ec8eb51a1e310c75384230efa1e9c37c835116b2017c02443519d3e0a0c143825503be3c0c67042859bb23ad47628217043208846418db51a2a352c21183ab032a013c70d821304aa0c4476687a70e260d4415981b903b20a1437b87a50d863b2a766ce1b04aa108c02786c51d97014c099810f19a13b166ec8eb5086610242038ec51d960eac76b82551dbe014477484231db61e9c3be87510b8638047664edb9d6a37647628ecb1dae09541d58edf00a23ba42118eda9dd30eac2048db50b861df43bf87a70f0a1b9c37c871502d20a1c1a983570166076418882b31dc208540ef800300622e5a76fc4330812101c63e8c831e02108c2e1877f0f0a1d542018e0108be31fc29484e89daf0eac20482830df21e9c3be85c31b6a108c76b4ecd9dbe36e2765cec51bb23ad46878ea708463ba43bf4ec59bb23ad421984091d960eac766842300be3b5c12a8f01087e01447838f050f4e1df438985c31d4a0d4c668831109aa3b12782c3ab08121b9c37c8169050e02cc78285c30efe1e1438a835306ae0c441598211042a00fc785c007011d3c1e2038f071e131e9c36c80dc9e0f0eac20484070df20a1c7828ef79dee170a782cb9d03be352c781c2371c353c062048c831666170c3be877f0f4e1e1437c8715050e0d4c0ef831118a208dc77fc19504193b5e1d5843308120a0c37c86f70f4e1e943be87130d86170c1a98c83062210fc6dd8053025e04cc66884d5083600240774ecd875610246da8c7d0b861df43bf87a70f0a1b9c37c871505060d4c1ab825500a20c441598211042a05a401f80071dad3b2e6ec8eb51a1e310c753805f0efa1dfc5ac87a70f0a1be438a8e9f050e0d5c0ec81df0566) (ReplayFast.packedGroup 6 0x11c11b8f5e8db71b6c36480549ec3004c5c24f5f803234ca7aec55903153d6e0308f598462011a7abc00100653d5602d8e069ea7004c0a38c071b0210a40c48d5d00b62e1476880111a653cde1f283e308fa18b42ba860e9bd711146f54e93891e0f8a6edc3fb07c5375e75e8e1b04aa0c4402b8ddb01c1063e1d4818e9b8f004c6c04dc59e3200c26cac237008d357621480488f4f08c46ff4189828e046c60341479d2636546e38d910f4e35740c48ad915b6051a6aecdd7031336546e38d911aba2b6456d8f370311065e0cb8dc49e6f31ac35c8de10e4e3cda7a8c4991e9f156425f4f4d84c2177a7a4c40509813cde02b805504aa3d2479b4f4b893212da7a4c417088a364c09e8f4519713d1e2fa876e9e8b04247054d5d842e08a41118d331aba0f340fb82a500ce3a6a7a1c5e10a463d062c6849907e1051e0078b85007a005c00a80f101f636046998cb907a2051c0a2807d1e5a007479fc193001915e66f08054892f131406f4189801e2e14062803d002e005407880fb1b0234cc65c83d100fa382c0738091011e104c32c84d7092e0afc30781970af200341f28f1900520e540c44f3d8e221ef22e1c5c31e77102c2744f3982123a022c4c5790b12183a79bc5dd0b1a0fbc6c44f35898a0382777c3fd00713a6e0078b849d2731ac745c43d1b11392e34985d89baf1ae46f08c6b1ba304bc02a4dc7801e2e1400b87811b01031e05c80c705dd37162bb85910ac9334612a8e968f5b1e2c16947218e4219a20ebc59303ad1eae0fe80368f4f085c11482231a663a2c6ae47a58c8237423cac435089d0ad630c82b48f1b110c77747798aaa392a3b5c44519a11da62228e928a73111429c463b8c7237122c7c6390b1d0c661548318893b18ec24e47678c76375a323c6350c8d191631a86448d1718dc345468d8c6e1a3218bc2a9062d0ae615382b88e470e0c6e34719888a3a6a388c7230e211bd639186f48dab1c8c36a46dd8e321b72366c7190d9910363d3840c8ddf1e9c377474d8ece1d3236fc7670dbd1d863c6876a8beb1eb42fa475b8f5a1eaa398c7ad0ed11c5e3b087168e571e5439547098f4a1c22397c7a50eb516b63bc85ac881b1cc420647098e5e1032169c70905a53cce21e80569ccf0f447334dc987223992236c3d308d90f8e1e883e28c47188c6e4456587aa15921f0c3d107c10f9e1e883e6894719042514dd58472386a3c2c3d11ba91d7e3c2875e9e63001c10580ec9e5f08b470d4f2d85de031c795c2bf011d3ca611681ba9e4f07dc0dd4e118a9e3842774c4cd1dd13c9610b8f069c2310947084f23881e105c27d4f218aea16043074f1f884a3a1a72dc3d107f2396a787c067080a3c3a78ec65504253c6600d8f189e370eec13282a28b4316342d0404d80c210b4091823100990d5602d83549e3300741774f178cba159c2e34f1587fa2dca789c445099214f42904f11821a385a787c0d3040200e2786c3d11cb53c1e130820e9e0b198c2744f0187fe12fa77cc1fb05dd3bde31386849de30f3c185c3030616023a776c305011d3ba6265860e9dc3101401948b1825a22c276fc20305dd1c2e16987230e151b663d386d89d8f3b1c07e8103192d3b1e68b80f519a53b0e23f84910c1d38b60b787519c5a1d426fcc4c10b4e37e42ce4cff87a210741f14cbb99762f5c5e280f7181132ee67f80f3020232ea67fccff01f6324235dc7a70d753aae2a8845c9c1314fc22e4c9988de13021f2c3d107c90e8615683a0979b3a4c3cec1750d591dfe33185c28efb156c76b46d787321b5c0ac4329855a0e7c19447558eaa03fc07a810317991d563aa810501fa2f023aacbdf01f2326237dc409080e198c70446f9855a0ca236bc2d9079d1216037846288670eac141405180a210f421a8c6b090a014421e843b086a321c64486f9029230dc21980f101f203f45dc8c85085a14f42648ec6886710d421e843b190e052461b812f044210242038433190a198c77b4433886a10f421d8c871daa052461b812f044210245dc8ef90b861a4c2198407007a1afc35c87610f4a1bec36b80df06663b0a37cc051087a10d421d8c8708661be40788e9b190a03f47558c368df3014421e84351912088421d8c87090a10cc20484070f3a2ee474d8c850cc6170c3be877f0f4e1e1437c875509d23b8476f85291bbb046c6ee4ee7846e37fa770c4d51d253b7e21a843d00b62cd421d8c8708661a4c74984d30bbe29c412a828103be09a462983291d7b08dc75dc19504251e762048ebb1cfe32123b8c79d0ee11bf638c86fc9c2715241a8479388d6183a242c051090a1e4a704cebd0b851e4e21a843d18d517d63c985f4890b014421e843b086a321c0288485086a10f46444485890a01447098e089d5b043c03e80949c270eac110843d086a10cc2048c850cc6170c3be87a70df2384a751c00303753826028843d086a3112371c7670dc512162a684848f030f441fe8e5a890b014421e84351912014421e843b086a121476a8c86890b102411084850b861e043b086bf00a210f421a8bb91d5a3112242c65d00a210f421d84351d46321a028ce09090a014432e8c69087e3b7c6c64e09890a362421b8d8d0a82382276dcec90e6d3b2e3be87a70e6d3afe77685de9c1312146c484371db636326ecc4251d951216028865d090a38246ec843f1d7e))) (q (q (ReplayFast.packedGroup 6 0x13242b98ee905c2128c82bc405097d414620b904f8c7e18f42ec4029831a414427784cf099a0f1c37c83bf0796105c35285dd0c7a099c82b904f04261a9431e9059031600a40cb8ee8a0b701ec0474029897e106473b802920b54166352863d031a0f1c1e683bf0796094c1aa905920b71064170801f1ced4166177807b1f4d415e352863d0996132420c84a305c202bc05486d18da23ba282ac6c720a71cac1f850518c7e06341e384cf099a1be42778afb2097085475282af1dd12bee2eb86a489df063420b84ef0cf21a7c2ec904b097529f653e8f3315f5413e20c8007000602c40e74f5f812e02441558f5ea09b3c6401b504b8c7e132c26484a305c21644774478d80d21e32824c44308b9411e2f18450a08b016c01945039bea139a27ec4fd0826140a821c0ab014200ca820c23f04251b7636e8758a07f10bc024503d819640ee15e808ea073104c18e80ed000e084a81bc07d206b0c740764fef885e3fba819c6150c85073e0068e77039e0bba818c3910d1140be30c86448df30e5437c502d8c3a138c334502b8c3a0be4814c343056d409e30b80b51c6e1912194c0e306510ebe17d86451c720eba812c5590975408e2f18794a04310e42278ff900ad407e210845c8e6704f4263873300a94076264901a9e4f06542c28f26a037111420d50199b021e5280bc243009d36462a68d90a02b19742e947498ee21d242c785f309393fce7f98e0aa027133c27d50118c8a38e41d6500f8a7639ba806c127009d402e26a9009821e382a803c6c11b2539be2228e6e9c1b04247064f1f8b0a3c7a802c531200704cc7fdc4390af211327fcc6cd0e7d3e2622285410d2604bc2924dc78e121cd22bcc5790e69364e298844c9b2319f427c4d818e561ce2699c4c5081933f67d6860e9973378437b4c079bc23ffa5c2c001006d2b6626a8158828f051c6998d9315b12b6e2148dda95b300646c04147980e371c5c28adb01e2051c67e8ed1046e36540ca8411085a10a470d82131b2236041ce80f7197201f4006801b004a2b627bfc47f0c1d371e6038f7f0852371a7bfc0211ff51cce36687329ec318bc7fc41a983f207b40d48f5f80f60bba770c0cd1dc13cfe32a86f89da715f41fc87849d1710bc7c44d93980e36262148e9298d71c2c3d14adb980e051c67e8c6b1b1210b46c88f611d161b1436c8ec91da62b6c6c980d108de0334048807d1efd2b6e7698f61180e36242148d81082610447af8cb900fa382c076839f029e033456ccad915b6023c00c8d33057e3c6479f82ee9da73a2c36286d918d63b4c6038d89085a36440878cb9098a0372800c1951f4d3ffe21e80549ec3301c6c484291ec13d7e74586c50db231ac7698c071b1210b46c884c501be0c4460384291b023af47af4e8b98d63b4c74580549da7051c67e81331da632e26c4cc6b1d2636046c48cb9180e043c6038ed11ebd3b4e603810f028e33f409781391c1613546c94d899b12364c7fe814719fa36247dd8d929b13362421e8ed31b22051c7b88cfc9ffb1b1436c8e5c9ff73a4c7b0cf611b013b4e60384c91da53fe60db82c89d270fe47494ff7885a045c0244ff585ea19127f9c39f01d93f8e7f1804e9fe31d6c3334fef80ba3fb6124804a9fd704e42968fc29fd303447f3cfbb1fcb1b343ac4fe3846201da7f0c13300a93f7e2c281bc9fbb08c40274fdb885201747ecc23100953f5e214848707f20f8a7dec4951e3e024404a862f01960b2276fc1f31dbd035e06b8fbc9f2f06547cb4fd588de034629680d09fa7044c03e80ec9fa316342d24fcf8b0a0f9a7e6c135098e037277ac0cf1de93f2e2138dda9f7f080c2d34f71898a04cc36d80dc9d37032c78c4c079d36301c0a38f7115b22b6c0078017002a2e146c08d33019a123c1f38fbf0002000c0488093025a0afc0db8f190646084a7e4c00303793f1e0678fc5817a0bba7e1cfbb02d63f0637486c887c315f41f04e8182263a027dfc033006e07d403a4fbd81760bba7ddc43f027201527dcc07d1f6b122c06680909f67127c2364f719d36301c7868f708b4316841f84f29832a3ca27bbc42f1f69051e0a38f771f6610bc0278147047e3eca7dbc42f049e013a7dac23f009d3ece60381471d363e1c7b84fb184aa08522b2c19b0ac93ebe23784bc9d37101474d425d84ba083a7d6c08f0c6202427d5c65506513ea624580969f4f023c0488fa58c620b227d1c67d0ba53e861f782550b1a17723a9c72b0ea53e7e206875c9f3b136419380ec9f3708cc2e84f8d887e3e327ccc3ef1cae3cca7cbc23903753e5612a8f938466083a7c8c0d503213e3e26b860e8adf1dbc398856e9f1b04f402a4f85847217427bbc1471eee3e147c5c42f00b63e2611f804a9edf08e40ca81fd1edd3e167c28d81002e301a7c3c4271f0d3e160a384271f0a3e1e2be83e49f0b0fec7bb4f8384663da27c0c6770c1d3dfe72e8cb89efb10ac33e85cc9ef71b147bcc6bb00793dde08d8e9a9eeb156435745878b0e0fa274dce9b180d39362bd8e4c8ee7103c2e842d38ee60b4a7b9c47d091a183a7b8c0171b01034626184e6817f034405f4f6f8afe06ea7b6c57f0ba13dae1ce86f89bb7123c6ed4f69884e3d9e2be85d09ea7156426041898cb20ca20a3c147180e062402d8f5317093d961778f63814e02ac0064189828e301c0c48d5d1b02) (ReplayFast.packedGroup 6 0x8ac76c420b8446082a014c55300510ad615382b4a1d710f41f750a5871a42924f9c44113e531ae11a8c6a9e4f08b47934fb389a23eca806c42d201942ae1b590aaa1d310a41f44fa388563e8a873c4050b4d3ee60898fb8a1cb02840ac509988564262871c1fd007143862618512a077033c81d50df84c23e8279ac2a91e69390672085d8a1bb14f427d4587891e161a757c1131d5d436e275840b0b89436621a83ee8a03133c08c8500a1af035c01b50d58446434e83d86c121254346005820ea19f3cf428a4085810a0032866c4370a561132861c43721853db626184e8848b09147b6471387a61c4a865c42d201a049c03e84cf1d5a0244280862b060e08dc16450c987f23ac2863d07f1e653aae1fa85851d554316261843b0e11383626a8e0c939f08fc6ff49a989ce10dc6f989a88b0f109c2c34579887215e46c94189885a273a072c0e50311430e297844c890f121c4ee46cd827210fc29684c30d99430603e80eea17f10e46c94fc382723f0a22fc05f0806117a79ec38d0ca20c4c79e8688a17b01f40734f2f8942148265dc2611e5d1d563aa8cbaa177142c3b350b985fe191285bc301123d42d617f8646a1470e3485150b3815a056a808c09b016938863868e208e3f1e2c2f3471b85ee186480847018e361c3438f8701056e17ac18950b18c261912857c1c303c542b630f82b6a1570c0c854c62b0591429e325868ca0bb1914334875b0f310ebe30983ae9cb3131482e8e5900794296328868ca1471944286868ca14307f4037509f887a384284ec67f0ba5426e37881e2a1331a0c2e950978fae0032233c05f08cd37ee1438dfb00791b363668512a12b016465c8282a127040401e5091857607e40dc508f9b0e087c60b508d847604aa845c117009d4226082803ca10f10145ca5035899e40d2842c48b0981383e26781191c1d40de0889036a1070aec0fd81b8a103043c024507f84aa3c0a3c6cde10f1941f665c8280a0f714c422850798496013a83bc6730c1d41d6174820488bf108c22f4edb86223af26e3cedb09d1112e6e3844a826f04dc02a5073819a00e23b1c12f075205b2366c7630d9a0152838c4c50266037a837c11d032141b6040814501d1375e11b8dd6a0d708ec834c121008d419e08186a8a0cb0b040dc5063846a386a830c4d51d4f1114753505f83da064c0dc505d81f603726facdf500794166295904b886e1142224c44f0892114a817c4130ba1404e154838b0e153fd61c9868a9f430c741084f4784723aea755c41d07c939762bf842f049e1742708cde10e4e3e8402b42c38586183a22fc53f08bd382626280f701b93646081852d09863c126b1c55d0b563d1c72a4d21883e3aaa635c195063a084a57dc53f1dad28062aa846493ff15fc2e749f78aaa13024f9c4211c11140e281803c93db13244f5c42b1b211d9e04e876688f3137430e847893d319b40ac49dd88520f8a4e7c1172025272e2648e10938f03e43c449c58802270606684c0937f1e9425b49bd800e024a4dbc1e31c6a19124d9c195037d1d0e3a1825293630ae437f8799205d26b60cf8d4293531cec22649a58526083a4cbc1a103460d5a22fc44108bd262e21e83ec92bb10e4226495b846e012a4acc129012d247e30b8644825710b4095804e923b16241f4491b840e300248cc919139e271419689ca923324644e38339138124661998343137d1bd61d085de81471bd43bb409f8146027c00649179e320032014c0c900511eb621c80568f53099c13482ee8f1f1a0427e45658aea16442b2478d8e6a113a3c4cddf1cb91e1e35d8737089d1b461798099204d14d62b98ee886ff190425d40a981520032014c11f00510df624584fc844b16442ee420b845608a46904207840e358c1128d2c840f087c10d8d38815708645f940298052133c264841906fa02ac1cf820b1ec6056a055c37d00521e1c26784c9083214d40ad82ed0156029c825820700190df601484cf09920df40c4821304220abc0cd826902b60bb43c4437d899e132420c83c70d020dfc1be84fd055618c41cf815b05da02ac05386d08f133ba43c3c679091213f2336c3a3073e085229ac2e70746412a277c43900b100a627784fd091200a218bc223043a08845f3402989de063426784cd078e1be41e683cb0316104c0ae80290ba608fc11c90512096099c82c878d040a104c2e684fd20920f7422382c90b5e133c26d8afb0f1e14d418b85e50f121e1c3cd875b0cda1acc4d689b30c9e0cf430986668d6718647fa466d937a26c44db861f0696193c33345358a6a1acc48e8917123624641a580db0cd91ace35982fd13d627a44d289dd0bca18e40e2838b01320aa43d646b385fa0a9c3598a0113fe26a44fb85e50c7207141c580990f591ace30f834b056e19bc35987b08a6b0bfc323879f0f421e2c3b285e5123e1ea429a89f2923f14d44d3478f8b5e256c3c7892f123e2564498495b92c624e44b289598bca256448ac79b0f111e3e2d789150bca1e243c3878f0f361d6c3b2895b12b214d449e495b92b6264419c864f0c3e199a4acc2ff0c8a184c30c895c922b0e2c15485af062e263448a8959131618d417f8099205e071463547a981b619b419e833713d919b665a801717890c5e4dd8997127e26bc4da864f0c3e0cf406d866d062e1c343d4505980e6414420985cd0996)) (q (ReplayFast.packedGroup 6 0x23a4e6c4cf22052726223807492db2a4c4b68531159614bc56684471daa01d24e1c2ad0556270c4e489f5065a279a4e4c2ad05560ccc1a189da93870ab415589e113de0ce44fc496d95820b7416a83cf088e0ab415589c313c227bc19b833512da450c4e649c3855a0aac4e189db06820cfc4af91431391270e155832d06620cbc4e18957228700fc03a432180fa0c848a147418206485a35ac6b50e8211da919c3c50d4d48c6317860ea45f109c7495177881a45da916cf83164914d62bd8534a45701f40965229891e489e1fc83e6a44b03cc6624fc5845e38a4108800703320c6c04a8091057a3f12911c7990c85488632e84eca43f0fe42d3521d8f3640ca1f0c42707f20f827f6c42f1fd9486e03e9142a4330bfc0f152178cc613b290ac10f1ab9394e1fd8e52a427035c01952119056068c41a520f845608a4697520d9452289c177520b8a6214ac5f0520995522aac1774fa18422038c7d08fa6a38318fc2fb8603238138a6117820e8c0318047145207890601fc0484e4f9c9e04040798b4a8d070474341837ca40b481407c810519b1481665f80fb1b31480e56c80eca4030dcc04951ff8266382273ec06b1cf9074e21a844c839f073c0e982eea3fb03ec3c451fb9e3a3daa8fcc0cd227e0004049837701214376264811f21b927ce1ff89f29673433459c51f7826a30da3c8cde10e4e1e428fac3cd229d47ce12a8e1aa3d3413c8f451f180fa04240474cfd8336028467e436386c602528f7c4d5206d47b6338860e9c9f393c5ae51eba2c2183a85dc1391ffd3a6e01a8e9b00711e46875898b1ffe3ccc0e38e550f2242ea8f4c2ef04c60a8c8f3c39b0bbd41ce2029072a3b7296c7998ab49c2310f42228e1084c7098c8ed51e58222382a8f1c3c50d5d478615582af0371477e31f85a4a3bb01ac201820120e5476e13282eea38b08041e291c4a06b046481a51d981fe04045c351d7845e3e828eac3ff1401462e155918aa3a7098410a51d187fe169a8e7c5411cdd47363498f4ca39308bc8e451cb99762d428e4c3c5053946d608491b4936f0bfc4db4709887e1c228e3c24105394716130822f0539470e1178f06a383162c2d151bf800600ca8dec363042546ee31e85da9e170b0478551b9800e02528dbc40b09c945ae064811f091645ac1be51b580fa3cb2785cf0b20c946ce1168212a36312840a58522a35f01f48b951ad88de3ce28d5c63d0d5946a6130829ca34f43f407751a58ac6189c2d341c18b0618ac0e045638b4e16942b1858a9daf0a442ee406d8ab601b476b51a384aa04bc0294463882a104423140cf819e468624884c09c8b12247224551883e15448245121858244828cfc6970d593db62968f6c8f1f04a43c7519d8ab21ab21bec54f06f9466e064854f023e13f40c690ab012d45ce064848b22e5466625184bca32f15042509056a32b03cc7e651938c4e162a8c8c7b30d11463e23584a292b303344ac5085819a42128c6c0c70319462e18182eea31316342ec518789923a628c2c1fd0b4d45ee15682af04293be677c917a8a7b14f42648538a307046c047518189220b1c049517f9cf6171a779c5591de545f615f8096a2f70afc1875069849641a28bcc2210cc6171a8bbc737219945d676f80bf007145ce08f8090a2e304741608096a2df128473c516d83e6101487a84bea2d742a404b5169825e3aba716c52d1b22040c71647478b221762239c12505823c2c894447188e611c43a351678582049404b80950166001c01181d9225145960ec913aa2c311fc8b04959891625628b1cef90b3d458603f8fb2a2bf3adc274515d8a562d7a746c2371d19170e11086630206170a2b7c55d0ade163a8adc5f50ede18ea795c0cb1e55144e2638f9f0a251eae20287aaa2b30e641b683ce8103020400651578496454a8aac2b10556024a8a7c693229d454e0928046a2a338d4323514f8a821ab28a6c0bb00f602428a5c499080a452606684bca28f0b0482d514583f207b41775143822203b2219c2210865435e20290d6a277065489d514183fa44fe2028e22a27b02ec03d80b0a27708d48325139826a44ca89bc46f07b544760fc911ca26b001c0dc49b3846a26ca4acc2c112b144ce07a86a88eff08843bf512d898a44b2898c07b225f01fc2514ad5885a2b52896c0f709cd432e24590caa11710b484541d78332075a895c1f30b261692894c24b20c93be60f78ef8a24f0204077512588de02cc25e4e198b263862289c135098e144a81cc23b022a40e4027512380fa043c048512180fa044404740eb822e133c075511f89aa43020c4c54d0311447615f81b8a2370e641e75119821e42f23a8c1030a5a36443a886a89fa7133c7e9511785560abc0df511581fe041468b5113a18204b2888c4c501f613a2887c4130ba52d3626284c31699443621a84371735442e34185ce8a33146428e84baa213103c2e95107898a130c66a5105898e04d406f510385620ab407651018aaa117287fc07d02220b0404a50fd89b23e3a7b5c2131ed6083a825c52f209543ee00380e693670b044d950f9801606e287bc62f059143d632080ad05dd43ce31f859ea1e3165c14e4701866a1c02399c43f0e653cde1fc8f369ee303dc7b8471b84fa1c6a72cc0fb1cb143be21a8d92a04f0c048134e4b888a392a838c0f720e143b630a86449db3) (ReplayFast.packedGroup 6 0x3c0c12a8f331b193f7e65d8f3b9a6e006479d4fd3880a16927dec42d02463b4279dcd891b093b9e1fc85a497132e2477380131b0a10a479d4fb1879a3dd27d4d07f20413cee0078c0a9dcf2e2474980131b09118602f840308c137961ff8de488cf08dc2334ec188861de42118c0b083a005c6c24e9f88861de21fac3f5140132e620f854b07fe41221f9c3f3090d23b62a5841f091623b2603c22f21bd2bae11a8eba95bb395c4c5435d86ba084a105c0010069081e105820695b3000c01a4acf8436088c6aa4acd874643d2565c2290446348a560c0691d3d2af683e8056956b0fcc2478cfe91db133c08984fa8a0304047f444958476149a190c4d906410d8e03e8113092a3ef41b1850086fb387408f88ed21560df2557c56721d10946128812a9553046c7bb4a9d8db247fa54cc12500912a4e22291cc8b8714c42f1907b0e6e3b2473185c29517094484e4a898a8a4122543c1331ffd29f601e86bf0d7a39a46f987039e7617121b1c12900fa0d8c7e946df8236016c6ae4107856e041c36f870285730bcc15c4a798c7215748ad4a75a212177a536c2c1037d298e1e884252039297e7e4803694b7194418948d783760c148a28f190101235646d88d704ea235252bd01921b123b608f80c91f511c7608d8a1e89ef13dc38e88ed055a3d1c4b68ab1002a28f250fc2ab0562390a4fcc2ab0562460a4f7c0d31e9d265e30682e111e3128c7a748ed8e3a25b41568f47002e006451748c988de22d606984051ea512e6069840509711c7608c82ab05621c7450f88b514a6046c6f748b589ee005c576471d89ee004c57644f78232032427b44f187f23d4a08cc9f511da1c744e182170232294c5548a7d0d8a1aec00a803d157a03fc11a88f08233046452b8a9d0d96408c27846cb8e6a37843d64119916a13c42f189c3042e1b2c46489970231232646484f11386085c2f188b50d9611444cbc43514d9232627889c3042e178c45a86cb0e6e1cf435d8e71002a00f4219828114b64594478411989e2270c10b85e3116a1b2c298852f14ea29e408c82831ce21cf4227411985ba0b841d58a630232054c38c46cb88721eb436286cb1bc21aec7388735007a0a0c0b28450916b13c42f189c3042e1c7416e82e11456288c21c88b5212a01641d58de1146e1cd483d84511496265c46448b5944604cc45a49978232054a476c9f911d9243e013800c91ef109c2be85cc91db1c741568f4711da28dc00a8aae91e30ab408080f315ba3f4c54448ed93de1c7416f82dd05aa0b8415688ed01fe03d4081920d1fa6292a476c4f113de0eac13582dd05aa0f3c38e844711da01d447848ed921e13c44f783ab055e0ab410a825513863d1c13582dd05aa0f3c513865d0b961c74278826b088e0aac03a88ed11ee265c01e8a2f1446068c7998cb904fd265e35f86b91ce21c5c6f0827f132e476a487c4f113de0eac15782ad042a09544e18f4704d60b7416a83cf144e1c7422382ab14862ad407f803d0d7e39c413f81d900ea23c448785cb11ed289e10b89c293f308f44e149ef93de48bc54c49ef8e3a005c515471d92da362427889ef15322bb457085e3086a29a44e1871d0476015456886cb1ce210cc4fac2af055a3ec24f7c9ef139a006452d49ef89e200644e682af055a2af42f18fb12041279e15782ab049607f40dc49e18b96162a4edc44700ed27361568ebc93870abc47ec2ad042523c615682ab11da23c419c88fc92db0abc1569040921f235c0d188ec921b01dc77344f191de13c2484c3d11ced23ee24789dc91eb08c480648ef855e0ab48e948c98a5e1c6452748b5825e0ab41588a23144e04e407784d5149d1ebe16e82e1055a0ac40738ad922051c8660386b88e3b0ab4158812f026604e45458ec115d51c0615782ab1fbd19a62c2922889ef123c8aa44f189ee2b3454982ab056213c4508860b1596433433480cd0e6e11bc0478ec901e20342305c48b0cd113c6278860b1526297c156800f0af228cc097813322322a1a08cc119139919a606691548c17153456544f78a8213c654982dd05aa25b430584f1079e13dc298852f0cd22b2a27bc2dd05aa0f3c1958a3315260ab415588f311de13dc487864f0c3e1c741b687010b5e199c3d7879b055623bc359890c8e3b22f408080f3159627345434701959e0aac47788e304520ad448644f78d020dc45658101117913c6549860b146625b415682ab09e22b0427b8721159614c408088f311de22f41c182f10e3a243c1bc88e30e021c8a38ec2ab11de0bc415688f30e46187c38e4721952625b427884f715820ab415584db116a23cc47788c90c9e187c390872291931a0448748b5958214bc334cacd0d02461a27bcac1055a0aac47888ed11ea14c4565868111fa193c30f86690f5e1e6c35988fa89e32a4c3058a3312da0ab415580ff116a232447888ed11ea1f3c19c85310a5e23f45658acd09ee13c480d48c9952625b448485311596057c16e82e1055a044c4e181531191270e549896d1212057c16e82e105560cb40a988c692130ab415588f3065a23ba305c96d152618242ff82dd05aa182c1e78ac11c022b2c29889c31d161a1245ac2ad055622dc45a832d1171182e4b68e0112da2a4c30585ff159614c4092903f22ae35745678aad0b162b0c2b5890892db111c4b689c900ee0aac1588125019a)))) (q (q (q (ReplayFast.packedGroup 6 0x3d8421585d29b1b03c46af839903fe03940458307019242f477687551b1a13f266cccd91716040c07e8c9a99b32e2c68e80f519b137467778dd11a1203d46624eef9b0632d407b8cf89ddb3bb453b86a49ddb0c1c85480e51d79374608180fd1925363e20784130a49363674a90a89abf074418386f883ff074418383970df107466af8307059217dc1558e03077a43dc07281ff0b3e25e40e882149abf039479d4d5b81fe03e46494d5995a604145744d378822106427d4d01838626da586c50f0ecd2b7e31e86a48e0b02742878704954b0e644994a778c7a0e6c8c54979872e18fc0ea918a9267054c073d20301cd03961ca830701ca1be606483ce81cb0e5418380e5059217dc8c590f703e2164c2cf425da3b22d5a122d2190c2638d4321422d85fe0e42072c395019209140ac822d0a820392116c307072a03241e7822d231503961ca80c9048a0394175819502b239cc20a8085019a007a122c245060e0e5406483cf045b0654116825c848b0c1c1ca80c9079e02cc8c586010df2021c7578e0b045a104c26a8e1b202e0a3c794856712f2091429486a3221e2b7c53b8a2d149a28e45128a550272198c4994a77961a2a947e18a76961b34047e18aab161a2a5a680ca8114ca2c36115866312952b7e4bc878d14a22c245868a7d8456198c53e42458c7a17dc35282450d0925e64bc8a2d149a040c51c497992f22b7c07f8aa492f304040828a96925724ac68089790a1e260a680c50d0a1625ea495c92d1256142449a4ceb8caa1be25fac2ff0e090fde84782210446300a1f9d13d1a020fdc67583f317ea34dc1fd81fd1f96094c80c88e097eb34048b78bf49a6f034c7774d0187ee33ac1f980d30236011c655c40500723d5c7768d3698b7101467f4b739fe636321fbcb731ab20fdc00b8bf487ef0fdc6af83f31c012dce1fc83f71e1a357a1fbc3f7028e0fcc8ea43f798b60fcc1fb8d5916e64014655921517ea003c78a4b7387ee35646808b7307e6003c5fa9215200a32aa680c3f71ab20fcc06680391eae080c0fe848f245243dc0494cff9dbe3a6a1fbc4391ab643bc1f987370e6a1b646f0801723fe2fd465590810826374480443f39ab644f41fb8bf500be051c62d805b19d60fcc6af90ef200a1cd47f98cab1bc21e34087807d1b1e3ffa1fbd16f07ee33ac89e8a8981a60fec68043f7a2862fd40ae807507e6357c62d913d07ee33fc23785010f1a1074544514395b644f2762c5451d8944f65b9914322b2456c47d43f387e635648c18fd717e93a1e2168e8687e7460c5fa8ed523062fd489e8c5b00b633ac1f981471fe61e32884c15d00ed0fce8c18bf500be2dcc1f99108a307396c8b7c0171ab1456e1fc9159a27a35628aac4230ef1450e0078bf4a27b004c5b94d61887a3582884c0131ab1437e12a876aa1bb453c7a7912b22dd1a2e13082108cdf06c43374391872219143d9868aa17f07f483949c1891e2702858c0f11eed16462c8859c9ecf08fc7b350ab8d2e0e8c2924ff18c321acc7f887989ed717442e9857b0ae647b232cc6591ed51c0e7648e630e0518162fc86050b15245648a86448bd31a242f4878b0f71427617182d7040941f611f900ca0f7049424a4ff99ffe3fe40e95041891643720c4c48b031140fe2148445159932fe220845c959b0f4465f4915922a17a2337c305215119ae0e58acc876b19ac2f5866e87630aac18282ee85970ed416583b093b30d2419d89d8a037061c1e74e31864e08524e8c95504e6263a4d1c6191c621aca4ccc9d1133214244d149d18a1614344e849df865e0d1419f89dea0332e2c18b820717e93fce8618ff91f753f7e7dd8ff92095302e2ac8c0a88c3108c2304363884a0d8a4fbc3ff13ed3e66245919a83af099c0eb4e1983de38627c8c17322b13d0e03e8ff28573189415c4a8b885e2a2a79dc195236514f60a6853c9b0f006c89e4d6385fe42c2550c11915412c1e27b8b06981b11147a145698ad2358a5c5cb8b028e0ffc79d8b8b028e108c606841d002e361a79dcb8b028e36662aa9048919b15544664d3988821de2681c065028d32fe0ab8f3698e31a3c2ec4b8b98e2361c5c58d8918192e2e65f800f171532fe65f80151a7132fe6388d87091e16147334c7198e2004c5c54c719f2231c4681878d08723cec6cc8017217e303439b87350db237848ff8cbe9e773b5479d4cbf997e0154760c07d021e363e26a812f01d1340e6388f990e6a37846c78d0302723b027ccd0c31f23340c6c7cf911b1e30327c8c03b1e753d668f98f329e77005c6064d8f9eaa0d542098d991b1e1cd47ac8de1197e3cec09790089b1f31c421c90cd0f1a36146c74f5980b6046c0628c710e6a378479d812f027a062c2a1878c9e7731c4760cfff1b1d366e0308d9782363d626c6ced50f19361634984451ac3177c2ec82550b1a3e6269bc0391eae3e9c0d8808e98170f2c7c84b8982a20c8c88f44538d761cdc229478d8f1a302c5c48d852452161400a8d369a03123c7a94b898f1a005c605478d97123cec3c68d01197b016c0698c6f880a438a3c6d01b1d82051c63784392032365c2168fdf1ac23cec0278117197a04cc72e8d8d1b363ffc2f1878ca03708dc79d4eb187fa3ac280ccec1028e31bc21c8f3b203239746cd4a9d953a1cda80ccec1028e14c47ef8d611e76411c39a8c6f1bc2) (ReplayFast.packedGroup 6 0x178c8108c2c8b830fd43a68c8f00be085c2338c9b044232440928ed088cf3d1c6ea842f1f6e15fc1ce865b0ba90fd602f82170e9a323c5e0821b0446087c6468c9b192207760ca857f14d9017e02f8c8d07ea324c0ee90c9178107760ee876487eb07740098b3c83bb017c64681dd192a119c3a68c8f192e10d461690c71bc21cd422785e31cba326a0eec05f191a2f040fe80171926069e2c283fd0b4d017e02f80151781017e02f8c9b085e00647b38c9280bf1c1c02f80111679017e00a8bc1034e325c02f83f4834f00545e084290a8e159c64a874d191e2a0c54285e3086a113c61687370e7a1cd473186ef1ce2378439390210b823ffc4c590eb04b2095c2d4809d0b1e1ddc38581dd034e0bc414347b9888a1a4c75f914e8f6712840a9474d8e9a2f046c48c9319760064646474d8e9a1d960078b3c8e9b1c745e0820104c2005c6498ddb227e103c0018f4d042a38a41d0471d8402017483947078032324a37cc1fd22751a3605a8e370d650ebe180861320b905860b083ae85a305841d782d1204d17c61d18f648a1f11a423b44758bd617c423a43938a1e0e4c58690a70e9a1eea174c2ab004a0d9c17482ed018e3bea057c0e302a902a605780a8816f026c05b465b86ca3cfa0f9c46f155d02fe0488093058204b201ac035003a006c8ba4035806600d40f980be8c6f11bc4fb463591de1182303c4af0d5d11862308a110c0e004c561460785be0b84230801f121111862308aad03fa1c04561860715920464158811b002e28ca303c6070c6a28cc00b8ac28c6b11844e68aac8c0f11847558aac88c3118400a8a3288c3181c38e81191592110c2304607802228422f4c4211b3117960308dfe86d714b487042b185560ac46f742a985ea268a0e8c38f01321c1a012c02506d6074456f82a88b4733d479d8cf28a670f5418a43818cb61c4a18cc4d524350c561e884110ba6162a0f4cd6305fe07a20e8c02507720f1418381d123160b0477784b523bd0746012836706b207420c2c185182508b603b822d00dd0b8e31f85a285530d9c1ac83b903a2462a116c423009d08365678c29043a2fba0ffd21b06423e3a0e8c199042506ae2d381cd0b3906169128d0882771f743e482730f8903961c58314804b0744183802505c61be2042c805001900b63ff800c804b021c0168d5f07320e0417381ff14ee0744072808b060e0aac04290a9033a1a8c01285eb035639e40c2822d027608344c281b50bd1083604581850bd608b40d58617125225dc4b890a3036a1edc49d879b216906164b7861712fd04ee45d8617118100960e880850d460094043802d1abe0e641738a7701ca0aac0c28e790276033403741af9b1e32fa09dc8bd027622da0c2c02d010e25fc0168d5f0732021c53b80e503fe02141c081d112ca0c1c8548eff1262264c2868651060e42a40ce866f030a060c2f441ab8c2a18844ba408594ee02143524185918204ee77688c2810b0c1c1068f61004a021c0168d5f07320e040ff8a7703a203940458185035e02144a6892312aa254c4a88621027624dc85c87970f6a429c28784ab129d04ee0d8909d005622ca042c30701160e047b081af027626244b889851b9206ac042413b860e0e047b081af0c360c644c68963125e263c09d893f0362427401588be8277193c154813a86330c1c1c08f61035e14cc18c89688a67186c1c082a90632264c49a86350a66250c0e182ff21721e5c383809d095625ea299c1b1213a00ac46143198b6e37243db87b90f361e2c2f285e7088e09cc81988c1128200ac03c41af92ce26544c389910ca206bc344420d81ca07fc10841afa43a1eda0d5c6170c3a2642042c7b30c85009604381ab005a4034012808b1abe0e0453b80e50a9a13f44af89830cde19443034025835610b426d802d1abe0e641c081ff14ee0744072808b060e14a427e84fb1a6e380480690a90996060c7b0866f035e0674042868d004a083449c893b0c6e2502106c20d063214cc4b289930ca217a2299c2ff123d0c663d0876513b614ca106c94d12ee25d44b882ff0c2a0e420d5c02d1abe0e641c081ff14ee03940458307035618ac04390a9033a3edc34286a30c920c64303822d041a24a44a6897712ea25cc49d90a303860bfc139909b0f6d181e4c1896f12fe24f430b9191217108360d5862b010e0c1c8548fb70d0a192430386a30556357c1738e79033a00b41cc838103fe29dc0e880e5041a08b418c868d0c6e17a6498899312a626344a090a3038609cc3db85e90de2111c0f2802100ed18de30b86368d1b1414251892a8c6f190c3cb879f0f6a1bcc8528955128627440e19218863318ac043830721523edc342866f009e103c767422d924a25a44b2850d0d1a1edc3cd9033216a25840da8938841b021c023866f1182185c45988c3117a08b445741ab819a06aa09dc1c30c6e0bfc85c87970e1a1ed438383190276429a0d5c30703fe07440728f15040a06ac0d8820c9e2b021c0ff8a77202e3c543525017860e3d84027840f0bbd3f0e00382149e7714b42958cf0917b22f4456850d11853bb63218d8d8f664292016cd5f0732039407890bd0059115621785cc805b03940ff8211060e03940e88a7703fe36340c286a31dda3d842ef80f1081e012422a8077005600b42d34f15896a169a777c0cd04093bb63aa8e971efa)) (q (ReplayFast.packedGroup 6 0x1e7c3c585e70fb931c63ee87d90b6e179a167c2cf1dfe39943f144758fc21f1413587dd0fbe358c3cb879f0f6a1e2c23a8c710d4e1f8c6e487c905161f1c2dd85e698e31f143ee87df1ac61e8c71587990dfe0f541e986a10f9e0a8c4c685d70f9a16942cf8e25096a12bc31787bf0fa640ac3e544758fc21f143ee87df1ac6184c135800b000a002484b86af0d4a0f141e487d11dfe26dc0ce8c710b2a1f640d187cb059218c43e984dd08e931c63f086af0d4a1f7c309826b0f8a3bfc4db8c711e2b10542ee4c71833a1f1420883d507a20a2c2eb87c70ba6167c0cf8c710b153bfe0e181c50f92175c3ed4efb87aa0f44308861b0c26162c44d4ef791022174426833905513bbe1a183331091263617b838306662632762c38306660eb2760c55508c53afe601866318253aee5ef866317ad06860ce81a087030e6c1c046258c4a0ada057c171015d119e11b84668e9b0a4c3a642d1868e0b424e0c3fb13813a7e180901093b30d144ec4e6188823b12072c33d01c9397e221901e9c7b386c7d04e39a2f63f1271bc20322d9361621e8d849c53116c03c4e218016387e14c820e997f32fc40f8817034a20521a6c13d00bd0cee19d87f5067a20b219dc34d06761fea401c8030302061c3e0480380160014004880302fa425a1c0c41905ce0e541c04dfb84760e82680c2711a0106861ea83d1033e068442c889d1bdf18bc2c546d190261fbc45288890da2215254bc00b0c4e2a5a6cbc39723cd357e2db883483d710440f545bd913216f44534d0386b2084a0f5c04f02fa012a0f2c1eb059a079265fd211033e06844284c9b8b9615ec1ea800b07a63894109435f86be0dbc1094c9789ee2b8a64ac823061221c2649c3950429324631e86530e25323e41181a310a9323607d8cb485a70b4c2c74a978c5606f23fec40500f109de13d827710fe166c411466f90b61ff454b83370cde212a638c62f0f9530b6425833910b52f065b9882f066a212a5b9c32f065a20aa59ec41100960db40244b0d821e47ea4afc53112bd2b3e78e8712959309e44174ac38f960cb43e64aafa13e1cd2556c7cf0fc20d0c3e5430f818e0c3a54ec0d3080a411254bc7fd10b60cf44394a8581360c0471e8644950710ec09c805514ef3f043544a6d8ab2060c25d4a3384ca1daa508cfc301d9276e1348215041e0c6c12949d187f63a6a23ac7990eb638fc2db84750cc926a617d90ed1c720e124cac397052626421d9c27d03c60b3c1d949938602268a4c8c1831df5263e1d4827d11a91d960ca823521210a1632a868483db07b467b40818036020205bc469016e0a1423b428f851e1d924c6c27d075926267cf8514930f38843cb49858b963bda4c1c2fb0c8d25ee27a8e14873f038c1cf865a92ef0dd4337497582f63bea4b9c309052a0f3a4b8c1a505690e161c283ac92df0c0c1b383ce8f0f0e5c1b7828b079d1b3e17d83b31c7243b2136c26d215d17b63c3803c893b0c0404d90110d9e1b5470f87a3093a17b432243af847601ca1c5c64f075d036e06d838a92d30bcc85648058fe61fe40d1880483a318e40e381d0875f13841d749678132404a0eac63f03aa0bba4b2cbd50bc62f8a4b1ce5f223525862ec81d50bbd257e21c8a9d08a1255633885cc83af075c86b4953875603fc6fd49518c8212fa4a7c4c501fa089c8bf84e8929b15fc4d949419282017c72780ff16861e3e245854d0f1d250e1e38f749283005c5a284f18192123c27846c18d82411a49ec3c70cfe3dd249dc5e309ed24e616c82d702b1041e26f81068b93172420d4937a402024249ac23d0ba524c6005892b872a0e5c10a424d849a29b2494c5830906183a492c411082a1de2491c3d507a610542c1859518e2183a484c6710cee1c4a2dfc40b0b7d22fe217810f210222fc03b41ad822a091c2934027804e01ec0d6470f838609cc90c438b871639840a186e30e1d235e1cc81589187080483948c19d92405427448bf849239b2026c04d1a6a01940a388c100c2313466e853120063fec7f988be889714ac261844a918301940a38fd90826013469a8d9719ba31342bc9005025e402464f404d9182013466e48c19a062dcc62648bf993e3b043c648bd8a56130c4d448bb888a1e32033c20100ce3c6c01a48b78226133c7578f4302b122ce10e83f2915f47ec2e947bb821e3dda3bbc42f0835039632780e48ecb0c240e582048e9b05d4037470b8b0a489a383c5851365086e10d821717c607b45c5821919d21bbc68d8c49201a347438390cd1a3e11143498d611a291c1e62487351bc23d6468a46ef88463a7a2e7cf090d8907b60f68ce904362f8c83d80191a190fd6107821103360c7c7b941ed84362f8c10b819503da420c1fa41ed84d6049489d915703da08b21facebb0b9e10441fa45cf863648240ca809f024a451a1fac125009d086e1fa8223043e2e2c10d8ce90b9e26ca2eac0a91b0d173e10d822307ea33a42c280171a1901ee89d807b2289120e18f8aea87eb086c1fa857d002e120a094c07f0251120e2bf8cde825304a4160848301290fd610b85cf042e086c10f867f07e917063a78ee287eb33742e78e1b1e8e0e740ca8a97138647ec2e88411037e235c0078b5480bf1d34647805f0b82323410e8c9b07ea08645458c908b830fd402f82170e9a323c2338c9b0b82108c7818c9704aa) (ReplayFast.packedGroup 6 0xc420c83d507a610547488c911ce61f8c05d80c9154d074633d8030820f02d401884190016001400481d101b2440c7ce87cf0f82425c0b2828b0f960bc41a082950c2218a408387d2852b002c0048005212e00c420c83d507a61054648860f0fc639cc05d878c8517002c0048005212e00c420c83d507a61054045862b0fa6324430784df0fc639cc05d8b0883a303243aa87c08303002418540b583a200c4005800500121f4c0c0815d016a022c34f87bf0fc61f7c3519097017612743ea84a50fa102d605a81810012390a0c0c03103a21f4c31480b50f820a2c208804900160d7c1ea83d302f60a5430782d503010a5616d82e7079d0a2e20880b50092074401883d507a6105413583cd078a18d43e987c10c5205ec827860e82f7106400486550ce603b43aa40b5816a00c435187d6816b0a2c05a817b011a0a543ef87bf0f961f343e38301066a268a14ac03102f618a41e983d5055a1954103860e8517074414540b583a202d4145c0890fa502d616781d1016a0a2c3e987bf01761f7c3e4808d06020e4430c87ca816b00c41b880b5054e0ba416783d507a624c41e7896f05b60b544848253152e183c32a829485d30dc418489730f0e324a167c0310d3e1f8a153c03106e21044840817b011a1a7c67587e3052b1f2c05d87cd1b1a0a520bdc1d10fa505ce3148c90816b05cc0bd815d03a21f4c3df87c3011a02643e582f3016a1b543d182958d661f7a0e8c1d103b200c420883d507a2002c1e9800500121a7c35187dd0fc6425c3ef82ff0c2e02ec1c88eed0f921f3415686550412012c3e382071212183c313862b152e1f6438885b91a86005c5f94207882a413a05dc0bb040d07463e2841503a23c6c2ec41d18d3e00c20c0c2dd079d02ee28285091cca1f52018c0bb07aa0f4c0e8803103021f143f087dd0f9e0bdc35387df0c8e1e7c3d1878b1c5626343e68e250c5e0ba42f341db836e0b320c0c41103a206041b385d306b2002420c836901da2cf40188295078e1f8430f87c119ee30040798cb2830306040e88303052a24c41e741818302434405d81d103020c0c0d98031052a076c12987c50fc21f240ce81c3048a1f7a0edc4111c0d06060e88303052a0e5c0c083ce836710442e68f610ba5060601881d101761f143f085590d4a1f7c77f85d7048a167c0ce90f6827716dc042833d10c500c605d87c50fc2074405d81b306060a5420c8411000a1f7409d8279072e1f1c4b783671ec2173479f87d904122e2c30d87cd067a193c3e08803011a3e444ba81810fa61f0c01887bf09f2137417e8ba70cca2c2c0ed89670f6107463ef87cb0552074405d87c50fba09e43e3813b0f961f8419c82090f99074605d829512360b3c0ce87c50fc21f743ef87cb033e07443df82a7065634b4556833912ea0e543e642a78fbe0aa43e541d181761f143f08d630f2e1e7c3c587c705fe1f2c3e8859505521f6c3e582a70fc20cac69683390f9a07442d785e683a30f44302832904121f0c0e887c8859f02ec3e287e10fbe1f2c35987970f6a0b3c1224def838a48626e7c619136134b63f087cb06961f024c3c8a710aa0d0c438491b8176002c0de84110b9a0a5448d82e91a5924d641385b71045246e05d87118f8a1f2c0d187d885d33cfc3f042078a1a1f0a0d9c7c50fba09f43e740bb8fc2081c05d81b305d117de2fb85b711360ad442845f790aa0ad445242e9840e187c3f041b383663cfa05dc2070b5e1f841ea83d1017617fc2c58f3e81770ba479d828f072e081c2d783d507a20014388858b0b3617dc01980bb1dbd1c463f08f3f040d0ba638887e1040e16bc77d82e88e233cec3f082070412187e3ee85bb0f8d02160058005001202142db8806859b0f541e88dee840f104416685cd0ba61c4410383051ec1081e79d8411059a174c10487e10c3e081c1744711882224d4166431387aa0f4c1559230859b081c14a841107a20b3402587dd0f9e1f1c13d8d6d002e3002166c91b0656081c16687e11e7608243e787cd0c9e0c4c38887b11df6199a48dc91b1716081c16687e11e760a542088305130e082402580ab185b20bc1a1882a92373b04583891a930f3bbc616491b800a3cec0e58295059a0814103856f0d4e0e94202921285d3261c3e742079e760a541668309051e0e5c3f08411000a081c2e685d30b361f7c01982e90f96246c195835b1fe2193c3e6491b872e001472483ce840f0c241478397000a081c59e8a9d079d081e103825306560d9c1ad87cb0f9a193c7f887de840f002c3e3821301560d643e58dcf0fbd02ae5c582070156246a6e7c34905510b363f0819d059a06cc0da87df0f8e1f2c1a482b48adf18f435342cd833a1f843ec8f1b0c361f6c6e787df0ade1cc416687990c8d3cfe3ec85b70fb90b0e1ea800b07a606fc88b82c28ca319448c886b29e7710542ee8f1b8b321f42649c00b192526c617a89b09ccb0f4c05684a29abf0f541e986410c1e12943194c718602191230fc61f0c26215a0b3c00b000a00243e7909702ce1efa189c64f07060ccc18949878fbe1f3417d864507060ccc4c345bd88ea20f46af883888eb16f42dd85b911390a5623a826b07aa0f443f087dd03ee1f7c30986430f3e1e8c3c58e2b18e239942d785bb0b161f1c317829505121f2c3e787c905e20d0c1c24e6584d61f843ef86130c86))) (q (q (ReplayFast.packedGroup 6 0xb407480e507422172043c3d305b21a4c251402b91060124440861310fe1054012841108ba0e6c43c832b078e00ac3f58c71010e1e642e988310eb616ec0f6826f1af614c41da402b9106220443f8415004a104422e802b103209cc0d2c1c3002607a2052c8830092220443f8415004a104422e8031014a21f42eb8841097e060c015881904e6070c0f4802100ee059e7108030814b009420a841108ba3f4401584be810f0cac4b78993109900ae018829b0056060c03b40498d4a00960248881010e221408382fb06020bd443587eb109a1a8c2588025110621d405280a110ee0e4c4084107910221fc4428031020e21ac14d81870d460c2444186130c9619143cb87990f6a1d6c6e48841072e0f3c19586670b7620c44b7835b1ded041e440887f110a0ea435386470f2e1e8c3868e2b020e0cac0b3885d055a19540d581a5109906ae0b3885d082a0cfc41882090bbd06961ea83d30c560c14854860f036a0bb417381aa82cf0cb4197884d12ee20c2083c389075a09d413d88411062082452d885c810f0124440869d0d42220c435861305f619143cc87a30dfe38ac0838087060a0c3442687eb068625a2083c03104d60a5c148883110820d141c24087809200c4043802b110221fc350886b05f61a74441861307aa0f4c32287a31c56041c0b3857f0af6081471281cb10ba210413a8ec482cf21fc02488810d3a220c350886b0c260bec32287990dfe041c0d280310056059c418827b00262dfa0d2c5af0b7620c40b3c1db20522132083c8810c260bec322879f0f16041c43f4087910221fc02486a110d60bec34e88830c26021c43a86450f3e1e2c08388810d3a220c30986a110d60bec32287a31c561e643ad83d507a618b4712885d0c9e0ccc762866704ee16bc41881db1ded021e3f5886b1106220443f846f216e1e7c3cc878b0dfe40ac4268087020f21ec2db887f0b3a175c42082750bcd021e004862f036a43dc49b8532809322042d38819009221ac35186a1110622143098d630c961e5c3cc87b50eb637244208555072e00c41498883030e21fc00580050012021c33385af0b7601d4418803f020e00b4316902d10e9041e1e882370ac5021e0188187000a0cac4c8803700ed012640c82ff10fe0f541e9827d0c6a012444186270d3a22141c486470f4638ac1d691df1212183c339832b0c4e021c42681db050a20c4197885c810f0cac313832d067e217441885cb050901261d482ff10fe0f541e9865d1ac615bc35387990f461bfc715898d10ba195c71283130c5a213443a83430c4900c60248031082a1a748c480870fbd02d6155862b0c1d021e3ee87db0c7e021c05a81d1009200c434e83d507a61f8c3e587c507121acc38d879f067e2b0c37987c7055a1954104860f0f92189c388870e816b021c05a863f03a20124018869d07aa0f4c20a85970bbe18d474881070f961f643e3833f12e1041e0e8820905122b0c1f940b583a20124018869d051606943f187cb07061942043c04900621a740e8863f0c560f541e982ab0c1e19541538649010e1e5c3da86890fc5021e4c181d0809302d43e78049006219f4024803102ce13d43e983d507a619e433980870f960bc4083832d0f9a0ab41cf8e250c1e1f0c3f186410faa1c143ef41078062012433986790d02041a0b3c0490062106420887c109f618a434086730cfa021c3e58341020f0a545c5863508c61f7405dc5e3028d022619f882c810f00c402486730cf20f541e982ab0c1e021c245837e810f106420880870e890126044800b0012001484b80b50062118c8d58167016a1f3c3ee810700621044025804906f2069419680bb028d0226044800b0012001484b80b504d600c408381678f960aac0b2c62b02cd041e05a87cf0fbe0bec01886b30f4638ac6e987230f861f341cf87c102ca0d041654089816a02243e740ab850a084a044c0b52356118c083803101560de404483f3028e1f7405dc5e3171613dc4844089820e02ac044815d0176069401883790f9a19541cf89850f861f641c386cf0fbd06963e687dd041209d43e4417b8412219a05dc0b5235600c419681a50176242415587ca817700c408380ab06f21a1432987dd0062041c055837904a60674196808902ba002c0028009212e1f8c05d87cb214a021c4bb87b70f7a1efc3e286f11c560be41d940ab816a46ac01883d507a60a2c31a8e91121202ac315828502f502ae044815d020e0a2c1e980b5235600c41ea86351d220fcc5b9890900161ab46488627037e0adc0558835059e0e1c36740ab867e02ac42a82e98b722142167c82d073e203215bc857067e20ea153c389070621a2044c0890fbd0a2e3e3827b0fb905ee1f987c7065e1f32044c17b016a00c4044828b02cf3244356415f8442086a044c107016a059c04480870fae1f3c01882fb02be1f4c3e5891f0f86185c3cc839f0dfe1f3419682b682f705ec0d2c0310c561f2a0bdc7df006219dc33d86270c2202d435989b105ea1e640ce86ff04a60adc0bd8835067e21b20bdc1a50f8d041e00481071f5a02d4083816703220a2c0188419082a32443eb87c10fc605ec05d8e73154d05ee1ea83d31d2205ec307428b88c62a820e8c0b50f9d041e08380b50016001400487cf0f82425c0b281d108c6287c55041d180160024002909703a202d43e787c102ca) (ReplayFast.packedGroup 6 0x9425984a503421a942e6808501120f1c1e2830c81130e6c0188b8b0136200440487e50c2631c43d086b101120e8419d87fb05320ce43fc896f02ba3a7a044c39b006210641ea83d3001203b40748e2502ea18c43fc83490fea08244b9808881372e2c018841907aa0f4c004834b013603b40748e2502ea18c442784e10fd2058c68e409b97160cf40188419082a0e8466c885f10c205d42708521101e142c6e140858092061c01284b3094a01c40d086a5006210640048385010a0a6c0ae8175078e03a41d0813b0b6e224c44688671026026c327833d0a16036a09dc0851122226444d886302760e2a14dc03100e216f414c830d0049068e018817d05320db401f89730e85068603888ab004a012403884b30fe20c04323848b00e2012401284b30fe212944478187112a1e7c3d086b103422164046880b02c63a7a0d0c6f300e2009402484a5111e12cc3f8809b0602061c352839b0c7a229c44a80310c32068c405801702fa0a6c41381a105320db401f849105fa373c542871303be1a445fe920b122906860388827006210442e9883d034209b41868293108d0a6e0188071030e2254024802509661fc4252888f0136068c405817d05360c320d1c30102c61a320c1c1a31b9d05c63488e4c809301241ac839b030600c4004817106e1060e0248359073600c40058009030626441c3835d1a0602521aec031030601241ac839b13220e1c005835c870f00244b7836d01290e163f785b70fd90c360188411082a1de41864381801626921bbc03108220a642e9435986ee061e018802508b6061c1ac43718012024c1b886c286ff0b64766437780e21a921b8c0091d3905c60be809080e301c405dc3ff004901c60b880710d5a02ec018817d004a0d66024830c867f2d3c5d38b61200a2cea174c85505d220aa05dc17100e200c400586ad010e02ec0128031061b101403b42fd85aa18d413583ce8177002401280bb095a129404840bb82e201c417e830d059202ec208804f02e201c420a8031000a0024356818314da0f2c1df836f016238544b08600861b3ddc05d42fd8f3a00c2164c00922e502ee0b8807102f202ea127d04f121105e61e686ac82e300240b8824f004905c60b88179006205fc01f82c905b60bf405a42c9806205c40bc803f06ea05fc4bb862b05923d84794807482f305e40128009049f12d4257809082f305c431584f306ee002c05582ab082224242e882db0afe43da0b8c025096a002425780928177009419f803081131fe440388090fe620143fb86b31c6a1c3a038c071049e18f432980b5004a00c4208800b061a00bc2cd81bf06b20dc4135807300ee4274027815d021605e40b881eb0cb625ec368808901762e2a1b8c35900e218f432980b500160094186859b037e00c4017841106e20fcc0398077213a013c08581eb0cb602221b8c031001606aa044cbc110b602244244359804a0c34018802f00e218f41ea83d306b209ac31a8e9086b300c4208807300ee0484027433f880a01ca186c0710c7a194c05a824f21f20a2400581d10b3d0a261ea83d1232501c6018800b067e0a2401f830d00e60a3410a83a1021201c2144c33f0c7a194c05a83590c520a22197c031065e01da1a0c3410ff20cc4424434186820cb43fd435f87a612ec0c680ad0a32128a1acc69d049e18f432980b5004a106420880090d0a13ec1a1c4b3011d0cfe31e802507aa0f4c748863504d600c420283ae865f08c4038424f8822093c1358635005a3e6a127c63d004a00c4208832f005e166c2e889090b5e0b5416f84f714320814127800f148d0cbe31e8c9b0b3e175c8bd89088653323c44c430d880a0092185c419082a1a4428f427d914e21cc13e882685fb00c4005865500ea0a3410a42f78afe25520f4c2f710e607a442542f785ee216419f883c85ef0d1461642f39d8e051a178c995041d0b3e13e8ac885971a9c352830920350ade16e8380854f09cc13e883e852b156403b41ed83da22aa145c5970bb10a26004809484f72094154881684eb3b7c2d340b587aa0f4c05a41ed914a16ec41d41e985660d2461641d18bae083a0d5c291041d03963478312814b18bc1ea8315036a1692016c627192100ae4088e6510ed009601580250d5a00b401580250d5d00b6052802b10d6009443c887f11020bec005800500123244313862b10f6213435987990f461bfc71586231062039442e8209108209d44d48dd3068220441cf802c81cb0cb400c82b4814b00ac435887f11020f541e882ab055a17fc31a884d10ba09d413d832d108220c42eb82b5033a27842ce402b80561a7c024802b004a00c4208841508ba220407280a505560b5416e884d13220f3c17a87eb02ba05d440880990d19059e2c785ef20610396018841106e20dbc1e3804f00e902960158885004a21e420a841108ba012401883d507a60014052816723be3a444ca80e5006e0f2c03b416786120f541e9841501ca413c74840e5872e22040188995079e1fac0ba83010c8e20443cb850d0f6a3fd2052c4150bbd01260248030810f0a4c70f402b806200ac024c29302cd00ae0528049004a18f41ea83d3005621042eb86930d1e1e9425182e10c1e18b42ce402b814a220c02488810c260e6c018802b13221fac63887970e1a039404383ce81cb00c420c800b000a00240ba817d1022)) (q (ReplayFast.packedGroup 6 0x7a40df41ab842e009401883d1001608640d58d6c8157085c00580ab03d623f40188217001606ac0e141eb8156085c01283d1001606fc0fb8ac503d33c7405a40ab842e00941e8800b044208740f181bf0c5607ac1fb900d0155078e01283d507a20f4c5588d2f15663a420e1c02507aa0f441e98ac51a463a4411383f2834b10442e841838306069433883d3082a289c8278e4c834b085c20885d2830706940ec821703d243e40e181e303d6060c10b800b1a0615ba0f5c217001646f20e1c1c3042e06940ec81e904f6163420a81a103b2002c0f690651715070e0f48217034a076413d802b004a0f4419581e3038607b4577892283c7085c0d281d903d243e40ce81c505fe454410b802507a2078c136826b04ee09e41fb884510e207ac1cb86c283d3085c0d281c5004a00c41ea83d100160a242c582cd0c220c0485c879f0de60a9c0f4820f05260bdc10c82211a850bde01283d12432089c6b642a786020bdc1534301842e00941e881ed135a215a17bc2791c6642e442c879f0b761c7a153c8a51c66215213dc3d507a217fc8f0858a834b085c01583d5034a070c13d85ff062a166c8f0427b8056166c0d282a705ee0b3413d42f79046070c41385bb054e2e2c01283d115de085c0c190f8854f00941e888230386209c2dd8aef00560d2440b828b92460b320e1c2170b1a00ac20a82890b3647840d041a58822085c2e98a270b1a10540d0c02d0bb1067e07f822b0079061e2a690848307120c1894161a072017a083c02508220f441e98d0719da178c68689090b9a068472640a5854e067c438402b805610441e9841510ea21fc10381071102185c052845d00921c4c25b81610f4a324432a8505110a3bb442e40a5805621d4440861710fe041c10381c30c8601243cb87130f6a19240528c910caa221442e838d0d11029601588751102185c43f80250c861e7c3b0854d0a82070c20883d1110602942e6887b0b6e15b46d18da91b5e36b42af8179886a130c8bb40a59106041c103887f038601243898649005621d44408617004a190c3cc875b0a9a15642a0852907aa0f440bc858b030620c42dd8da31b5236bc6d68d0d0cce10d486684e306920d1439a873f109a21ac39386ed014a1a840b7816d0b1a2214180870507d5060e0ce802b10ea220430b81b7136221320bcc107040e21fc0e180490e26192401588751102185c01286430f321d6c71f854108220f4c00485af05ee199c195847708d221dc25584a301260b6487b4161820e081c43f81c30092061c38941079102184432187991c7e1e7c3b0887f0c22081c0158875004a002423b85f308d221dc083888308f221e425580930c5e21ec2db856c820f22042fc86110bfe009401883d507a6002431389091d2202d443d8095109a15b42b881830b72067440c8dcd106100ae248887f038601241038713005612c444087eb020e0c041ea83d30ca61a84712888310d621743098383066619140b087990ffe1bfc04690ad1099041e01584b10fd622041808559040e21fc0e180490e2619240188005110a041c01b8819216a1e5c3da903110821a2403b8389052621aa015c20710fe070c0248713004a0f4443c828b02e61954442885d02f206946d385090a1a00aa0d2c5050616429425387b711021fac3cd830c82f3081c43f81c300921c4c145865510ba05cc442890910f20694298852b214a1edc3cd81790616129c44087eb061b0c043234179804a0f446858daf0bc605e46b5428b90f2081c43f81c300921c4c0d2802500620f4444184e10ffe0a2c18685310a56342c0be8f74861b081c43f81c300921c4c14583d1034a21e444184e10ffe023401280311b4e14b4683817d0212047443586ab07423bbc0a3428b8d221a920e1c411082a44020d2c02507a206942a085590a9a15546d58d091b4a3fcc63b41a58c12069401283d1082a122c0c381731ac231da0d2c207004a0f445708713034a367c2a68673030d0696103802507a22b84389846f006210642088415034a117443c8d9d0a6214ac6828da10d222f320d2c02507a215042ac85551b4234146ce88bd004a0f440818d7f01ee0c8466041a1882a1a3c14541878d1e1a9205dc1bd065234ea038c3850fe1012601283d115c624ec31a4025804a01c402486af0176166401884151dae061a072c52b1ff102ee072807100921a9c2cf85d7017621b444e889b103e210c13881a4817701c402486a701ca167c2eb81a10c3602ec49a856b0b6e21c44228d01114902ee072859f0b1a01c402486af0a52004c0e1829b004a01c405d841101ca17342028ba2853710d413ec1d31b020fba0e1c02500e2104407285cd080a2e720d0c07100921a9c072859f0bae209c455827d108e18540e18019136d067e1388844830f156418641639fbe3f8465340e581ca01c402486070049039603880490ade1a9c07281628303208c6f7889e82c701c401280490d5e12d409dc009012502160cf88528093061c02480710062104400580250d4a0e6c042817d011a04ec2e681a3134a0c3209dc049004a00c4042808d02fa01c404d8299007e036e0188411082a1de43fe409b8c5a0f5400583150b3606e2042c049030e009425980710d4a0f5400583d3001202143168e25011e06040448f61042502261ea836705820c52042c419030e01c420884ff0092) (ReplayFast.packedGroup 6 0x10d41e88183004a00c420a844d089e178c0248089007e036c0b281071ac23172083c529004a106420883d10d3e1a4c27f81071ad50596294802507a21abc356914f02e635ac69b81078a5635a206dc0310157018419740898a52081c012803107a210545fb828d05321dac76786af182a1c4c2958679182500be01283d1011230440c1802e811300240188071807e01c2017c02507a200b60078b8e8013002401283d103062e3c0078c11004a0f4400882371a7900260048217000a009401883d1005e022414c80ab0a52150414d8c0f1b4210dc0164089805610140178073006100be0048005005600941e8802f011235942f1889f0b32208c2028b8d03be08dc69d4089804a00c41e8829900c202ac6828c730a823fcc6d0402f800a00c421a8183005e022414c80ab0a5209f205ac7350e4e4362055c2ab02ca1aba044c3d1004a00c486c872b0e7201dc62e8277010f36148668d6a805f00142f18a56805b14a401283d1089a005439b8d3b0d760b0401e8d7f033e041468285531b3d00261e88025005610145ca83d1004a003c60b8011005900160158031082a16340438009000a076c2cf802f052e0c140d8820503961772002c0ab016a20f441d8613001200940028087011220d42ae81070ad9022601283d115de0aac145802a801302d420885d3016a021c00481b3060610442e6808906261a3c3534009810e02d4015800906ce0dcc35784b501b60242044c4110b9a18bc16d856f011206ca05ac087055618ac648858d082a1762043c005004a00c41ea83d100160f4c038808702ce2bb457780b51d2200fc5864167810e001404dc415049e009420883d1082a1de464b4087806201c404d803f016a10442e6802b001215ec0438093096a1abc1bb836d056e25d2043c08701b712bc01540b5800a00ac01283d1182e003c84340a5801e2e5204dc0050156009441d882b107a186435982a90f3e0cac61687610136394441a409b805600c4005800901360bc40494087806200fc01586af06ee05f406d407180560024031c343012900b611b8d42800b00142d780ab005a229441c81db10aa018c14482a9114e2154018832b130e0d2c14c8dcb100d018e2c685af000a00b445280ab1072076c0318823038a2154359879f0de61e5c3da876d05ea159c0ce8583056a06040f3826b004201c432e85c70f061bf40438871014a0cb40bd408787521a7c1418167115101c642a802b00620f541e988a7130e0ce41a58867100e38940be803f1c521a92031c59b005500b6002802b0b3600142c6841500c61764208841504da00b2031c0630062002c03880870d5d01c6031826b000a16bc055858d005600c425a84af1e2a0a4c146882f107620f440a87e71066358c0e28799048a1bfc0ce902b059a20aa031c0050b5e00ac1ea83d100c6162c316892500e2101414a803080e32494015802507a210140388d2300222dd2038c419082213e401283d10bc62e3c69e8da503be209c40e84dd1035018e002802b082a2494024904f124500162c6817f016a01c42cf85bd0b5e00ac018802f052e001484e82530346116c03189730d5d068e2de8031052e00ac01784150bba0a3c0d240058b7a00c40158005082a00240d881a30092413c2ec8e410d1e458c3898d5f0c66181c259897302ea02c20d1c5bd00620a5c2d7802b0012116c35286af0736068c4c8808e80e3009445288990c2a15740388571020f1cc491140718b1a167c01880b50b7a05fc2d7819d020e09ac129803f100e229c0158025083210441e8802f213a0b2c038889309fe138413cc011172101c645388a5005612d4350807110e2181c1688888820f02d445385bd02fe16bc2c6802b004a00c420c841107a2041c2cf83f303b2373433188071ad20d1c27f8871192a00bc84e901a84ef00941e882c91ad1060e202802a820f02ac2c68031020e20e205ac0b502fe163401283d1082a060c56885d90d261a74648878d124a224c33c81470a56360a0c1c0b502fe16bc055802b004a00c445288991072157430a86430f2e1e7c3b687610c7639542b88823038e06740178977108a373414782090305041e14b859e816b00ac2c682770b3e2494018802f040e002c1e984150bb21a3c2ee8e410d261a740b9869f016a072c1488279020e031c25d835f09460b6410281bf007e01ca13cd109006109de208841504d9060e1a0866e82ff10441ea83d3082a05fc0c182071d2209b63bc804883070cac05588a510720dd4154885482ff16340c1819d0b7a00ac1ea83d304da05fc1ad86af0d4e3894257863282ff16f413680310b3e0a5c015802f001605fc147821482ff00ac01886af06f6116c01f817f00f109b6018859f052e00ac01783670d5e116c0d2cf7500ed060e195858d005600c400585bd034a167c14b802f03060c141b08205039608520d2c5bd065616342cf81b1030717dc45582b510b102ae2c68217030606940558475035507b601283d103d6348c1108d2e83d7089c45941ab842e00941e88aed15de167c0f58d4303562e2c0158031005e002c1078213051e072c148831f040a1c4c18286070c6507ae1e8802500622bbc10b83d500160f4c0df81f7041e084c1ce81eb05960b1c71241eb89060b0a055c183042e06942c6802507aa0f4400583d30b3e02ac5768aef03873a445c581ab1a86))))) (q (q (q (ReplayFast.packedGroup 6 0x2040758e170646000476f81d682c3342c21a805f1f1a378439a840508a214a484240af800a009c06d907d048a057c21681611e063af411b8ed1203a0954057908b1e660e843638de10e561cd44c5879503a612642f189991a3d05860028027088e01dc06d907d085a407400c8ce919ce178c3ca87351bc23e347dc805e81b7009c620801915aa30ea013c44700ee036c0138cef187a058483d8cec82c3058467981838032093c66d402781b6111c03b8a8b20f6060c6828a9f023200640138ce0830740e40e281a100be0a242f181e903050a260d0823b02320494027840f050710e422790210e6a09546f087270422083c7ff90eb13160c6c0038199025e163424c903d1b0e178431e82ee8343046452c8c41003230ec013c0051e0644ec4d98269004d036e223807715b6036c2238cef086a30f4676821b0342113210dc7351bc20064799907f19b5036e06d844700ee086c56d81c505060a24682828d800a2a7c08c801919c208dc0ca8f03010244743d4428982320a242f18d0d1556043c03e801919d207f4795828b219a347c20280cd09aa3d0c826428b8e6a3784863428981b2091213ec6630e6e1cd47648e631bc21dfc7ff840b025e09f429590611a1509f613e84e481b310e422787351bc23ccc12a8f030872113c39a8de11ffe1c9c4c5809d21d618e47998257071e1cdc7318ec902be036414486630efe171c20585a90b5639543b787751c7e1b8c0a1852b0936139431085f508ee006454842899a1a0064674424599f22e2c2f1801904890a0e0028c43187e3104624843502be178c3318019089e30ec39b8e630b8e159c0ca8e8d00fa243a13ec46f04f70334891421b8f76036e223807715b6017c06d8cef187a33cc0f48d8519e9036e06d81c50436341468a803180be33ec11086630bc609ec670856b0062171c29587831a261bf43dc427b99f6198c11085e3046e06548fd89d68437017c223807701c2017c10d8dd119f234342f1822104ef33e46868663098a078a136c12f04aa1a4c606421b80be081e12780190436081a127c435098a07f47818e8d04aa159c79986c51bc21c9439a83db03a6137c6eb4207898a33a41038cdc8437086c2f18221048b408483f8cdc840f03f42f1866303c71e5439b87351d92398c27584e90f22171a070c4c5187e310462480fd0bc600643ca8c3b0e6e3af436c831101c107166848c471a3a178c00c902120fe339206dc1c51a0a397406d41c5888e01dc0e281e31eee03c40f3c005047e10bc02f811903ce174400c8a9b03da342c222877702ae134472641ed898a14ac7c688c10d8907a609e80e483cf017c23381e70e6a43346c28ce683cf1e2484f844519cd078e6208a59023208fc0e881db803230ea0e8c0051baa065488e82670f5217c42ea41c59a123dbc00c8ce48387196410941bd8db6125a0ddc10f1f6e00645a841b3898614ac27441b180322f620d5c229044e2f5a02ac4c90e3214ec02a8e6e834b091c092852680ab04bc24c80551cae0fb20b9c63f237504ae123812a82cf00440b381731e4e06940078bd2834b36240b3c1731976059a0d1c4c9201d060603b8e0082ff15fc7be417b99be005c5e9417382e600440078bd30cd205ea0b9c1731b1200440c0817e834336142d141818026343466f85e30301060e6c28d1e83033c0c6208255204105ce917817282ff004c676417382e605ee007801317b105ce76980111cba059e0098cde82cb0414782413b97b6041e00a8ce081b7006467040bb80ee357205ac0050852159420d84cd09963ba4790849321d1022626886930e8e022204dc01717b5022675a86711f0102162608049097d01c61ba90a8809318b43c940318cc6253a017c00500fa03a47a181591e623d8a015c43d1ee1009618281b521ed002e0798f7b150d002687d8214800b00ac2088009005e00142ca85cc800b00bc00586af000a2284005886f05f6009401788a30c2600ac254888b0c8a1e6471f850f095e221a005c00b005f00242d7809a80170024208800b0b9a00bc00485af000a00ac1ea83d30af6165471288a11146214c432864f06723fc2005c02b001612d4352400b8012002c017c3030822174c1b381b2801700ac09d84af0d490026002802b004a0f541e8800b07a60024017859b0b32227c41b88970b722bb457781c3035500be004800500561054017859504f6227c4108837006216ec0d088a2806300ac2ca8837004a0f445778923004a0f4416680851a8500be004802507a210542cf802f0b7a368c0188d6118f500c600581d0805f002400581bb21e600941e8802f1a8607a465f402f801243cc00581e9001243cc00581bb004a0f4465f8ab1159e002400581bb197e078c19582e90c5200bc8d48009070200c2017c02500620f4469181ed107620e440a88330d6609cc16787991052265437f82b90fcd0026492802500620f440048183005e2e540078071182d00be1e8802b030600bc0048005004a002c02480b50bc6227c2cc8595001e022205ac635000a00941e880b50536003c5ba8529004a00c41e8828d05321ab43578c910cf22e44295876b172502d601283d10157003c5c6404987a2060c0178009000a00940188049181e02d42f180ab1ac902d6015802507a2002c44f85990b2a02ea024c02f000a02d40244089837a0ca45b34049805e) (q (ReplayFast.packedGroup 6 0xb2401382a321de1cd40b381ed00262c3c7f9909f088a2c8a0f6c42f0492009c08c8ed3059a0ba45098f6b166210bc2238a8b117e45845a28dd103da2e4a174c011088e313c80288bf19410b360098019088e2cac80288bf167d0a8e0b3802705463fbc16642a3804e0b3401382a31da609e469f42a382320b3c7f9801305450b3e0098b3685731b243749066853308f47b44167857210d40138119088e059c7e58405053229046098531059e01d45da867f1d6a44ac60a8fbb0272130c364875f0a2a1a1c35383c30772035c78c8032859f009c0b38fcb0532304c2988bf70232111c601810300ea2ed45418c151f9629042028ee120e6006c10187a904350a662028fcb059e0ba462e829915160fca14cc11902060a646b582f58d9a3fac17a8fe885332b1414c42f7888a413c6f681b085eb126489242e9859e14c47e582e902060bd454182d10f7604646638a8d05310bd608c8fcb0a6229ac14c8c7905ea1eec61942f5820610bc262913905e31b9c11f88c0853310bc14c42e99516033463390b1151610bc1688cb5038a448c3c6846f1fd10b4621a8f70859f04647e582d118ee35a42178a8b21620b3c6c142d195d210bc29782991b550b3e5418dab038a3314543813314ed059e0b382c9a45e2c6c161c01117d10ae601382b90586006416442cd97760b2e7f98d85184d0b265f790ef0e6a2ebc7f9909f088a2fc2161c01905850b1e6c28d7c85870b0c87787350e4e10d41f684990e6e1c947648531080a033454582c7189a3fcc45d909e858f040c1638faf07b50b1e2b383d924421152161cc551fe636146a942b982ce006415342b780262c5a153c01316290a8e2178a1d174a0a66222808903610a5e08180f71685059e223813b80ee3a2a083d1231d5a0c1c85440db885e37c204dc01917dd009e06d816716b2041c10080270136341490f85850275086e22291610bbe1a6434d81ab9c9a09d20d3c195208619b48a28e9a82af11140ab410781b6111c013807517b6059c5ac809b1a0a022c083409b81b6009c04d417b880a44ac06b8eb50112465c10d827481b705ec06d81ab034e10d414ac3fd0402033471180e10002085c742828f01e23de4394428f87fa376c24780cd081e37dc122cf41097906ae0bd8cbb034e059c12241a782f6036c0138167162608040d381aa8513099449582a28357009c06d8167162605ec21a878117be2f4c7e58be307fa08049148ddb091e033489f91c50ace103c00081ab1d7637dc74289c1097a1634078852909321c0c39483f0849f01d413e417b82f6009c06d81670512111c03a808b049d0a36097825518190a260bd8447004e01d406d8167048a09f61fc8e93091e48a40668e5320e6103c7ab801b003a165c049904f1c820ec213bc51b0d59093e3348245802a2d42040c0cd224100160028080843700142e44207800a3d8a0f3c0050be1073e00281ce81530014054409f800a027a0edc0051ced055e0028156835300140d441c5800a37aa0d8c00508350036002800c830714a44e0417b81b6009c0b38447162605ec03a81b101170ff42c281fd0306438c1f3808b1f9106c61fe85af145a046472980030036276c67f418387fa379a0bdc02717c6009c0b38b131f96036e0b380db036205ec00b8b57002a1be466f417b830605ea0ddc1fd00ea41ca0c1c1bb1976060a0ddc005086a04640c18017153633e4676822b0bc617b40788d5b020a01f46848f2b099e3d0c0ca89168307005c0c141b1804e036c0b38b13037632ec0d88bd28377111c2d7807512ca101448141a1819a3c2a0c1c01519bd05ee00b8b5681b7059c06d817b16ae3dbc686417b802e036c0138be302ce009c7b78b1282c3000c88e40eb9e660954100913f00063e4a070c201080a388c0018f0681b7009c0bd8019002a2f6206cc755116100c62c685e0804f009c7008030815f3ff47c6403181c200c401388c3015d00c601880270476454a018c0eb015e03646778d051a223454146803081b3036c05780270232111c06c8a9519e633b400c8cdb03fa060c02f821b03a6168c26a8ea7080a054474d40d981d6036c0578027038a09140b0805f02be10e406c8d0d0bc609f482c8d0b088a1354349914f1d4e177c1d4812f04aa425206cc0d90032043c6ca8ce881b3178c06c4161848a03f40af82071a1a178c13b40db81b6038656d80ae81b7038465d80da81c3009c070915701b5038661e8c43188e009c07580e101b6017c0878d9481d7009c74540af804e059c5948b5916ba02bc3d38d5d01e237fc10b89cf16c203ac11d8b5481d72d4c33185e301d6078c39b840b1cc61dfa057cb2916ae05840578b5282c32d5c5ae81a116c22a2c0b041a18bc60064810907f16a105865aa8b570376017c07e81e6822f124c2c090e8804f009c02e8167015e36245ab40eb94160464866903f16bd02be00c91ca804f02bc013844700ee03ac3c08cec81d702bc013801915aa336a057c027211a02ba06dc1db188102be013844700ee1e040028027085a111c03b8119015e2a7c80e80eb000a02bc013907d1a2a178c67d815f085a40746898c4300be055408b8ce101b63b4208bc0af0032341206dc13d007e267a057c005004e10b422380770232036c83e80af153634342f1901d02c203ae08b84cf21163cc404089e9000a045c84584cf1e62) (ReplayFast.packedGroup 6 0x10d402a8bb482e310940b84187880a061a152c119054a14bc00c82b885a30f242508262857328c45f886931d6a068c22286790ce6127c3a3860e854b074c39a872700322ebc7f98ff913162fc409784990992111429b8520851f396c5f4424f847a442a105c0451daa049c700842d088e3f8c0b1c48b02c505c626481b082cf19f42a68adf1efa1a942b985350d1e39144f54163880a03348a692072331013629b867d13da2b7c352847b02e23df2022c027009a0a940b3804502c60b44008801902320c2c1058a93004e0064603832904c2004421a82b9049e009c00c8c070652004413082b9040214c421a878d044e198c08190e70ace1c0c394828e85734014591833905710ca660183391829082e1309005178e2c44514820104162f3c19c91c917890c2e0138167008a01340b182a505a2004400c830b004e0064194844700ea004419d827d06832c5c59185e31fbd0cee01380190652111c03a801109aa09f42988435162e170c8238b190e6a0c746f081508653111c2188bf7038a178c7ef8c148617111c03a8027200a2f1c13e8b1085a340145e182d117ca09846038be706721dac5f842d1a00a2f0c29884350bc6170c8238fdf17ce1cd45f8831d1bc213540a842b99622475c58c42a5804e059c02282cb0099093e12790ba82c701340b3804517e6006460b81631802009c5f98c2900222c941fe8a55086a04641528bd1180e2e2c081820b05ea30aa152ca87049f1b1c395828e8437033403e81111d0907969149161223e0c9c790416397e6004410d8b2482a33ffc799812f04aa3f0c07741158422084c1348267068101360b38045009a04540a8816303ca10d4013824f177a086c5d88c07176636443a78727051d093e10d8a931761086e223826b049d07960138bab03ca2ec421a811904362ef415287371b250a9607b86d91f99086e512820b84020ff42228f4d0aca1a6434d8f7303ae0f9c0008fb31e41079621a84c501ee14c4823832f0e6e2ef4764915e835b15044e0416382ce01145d78019176905460b38045161e00445d7411582ce01145dd404d82ce2efc022c2b90436009c0a881ad05a20114026801902c640e40f28339044e040c33185310416080408a420b9ad613543b582551e661b24753914f0dd21d8a0f2c71d07e5058e01382d1200a1c74656411580ba0a92026d0050a6200848778ff91fe61cdc39a812f1d921c9c4c58163041601741008115009a1d043b3874b080a1bcc0f288d88417402c69541638e3a3272022c0270a6210d408c85e30b86411c7ef87351bc23ffc799812f04aa058c00c8329061640e426a811915a60714202833b068601147988a111d5200141918edf04150d0e08c8211041e0c8c0cc834181ae46fa19dc0430082083c0038ea88653009c2988435208e1cd46f08f3304aa178c7ef90050ed6331a141c4a11b0d058e2988435208e1cd46f08fff025e178c7ef85c3200a058c81c900b0f19058e21a8163193e049411d844505050b46168833b0651045602e8114854b08c447388e30d460a9219dc0190e3a3172194c71d18950b4621a85c305a20064194903918cd0ca61688019043a10d42e185e3186603dc633812504762522168c531086a411c16884350b860ca4197c4350a62411c39b84c30e6a1cbc36c85c301ee04d4867910485a310d42e182d1065330bc81c8c4c85a31cdc764853101ee1314274865d1d6a315a10dc21b05732b6c0d6421b804e054410d832f035a0ae400c871d1ad904561238115008d0ae6013832f003214c41688cc90676040c5418329025e0ae47ff432f8a623fe47f99005025e0cba10dcd8904350cee81c8b8a86670c84790421b8436316218ac71d18c9086e00c8c7a82a306b4013821b15b60542185d0390f19054616681510616006438e8d6886171c746944151886a178c7ef830b043a00646d5815120723314099914f07520c520a8c30b0032178c7ef8dab15d20874135811906661354202914f1d6a3a9c1bf91a502a23b7a199cd83075610d46628133062b437c84a430b8bc63f7c6a98795088a2aba183c3bd233d0b367f98d851b85086e62a8d89003231da0d6c02704360b3418383330616362418a40bb835a045405d4315804e0c545ba9005168a098481c8b810ed62e4c19cd0bb1fca364218ad005168a10d418a430b804e2e5419f84290a620464223833b16fe06b45c58103067242ec3628ec906150cee214826b00ee3574078811517162a0c19cc1c517510cce2bc90051fe604bc0088d891942402c6a0432f9952402c6ab43299992402c6d7430784360c1c6c48b30863f198c75943158b860c4e81c8b80861b36245ca430b94420fe481f89dd1faa2ea2183c0111b12313a180c46f22590b3610d8027059a3fcc6c48300860b11148288e72860336146d542ff8a4a43d428f42fb9b1236b2166c21b1b1231da164c01316750a8e09a899a8437009c10d801905463fcc8028579025e004c5b7900b167d0a8e0098b2a843700640f6c01316d9059e0b382a303da009c7e58fef05922ed429884350232101410d8c15098604e485d86cd0d8a1b2424c8ec90ebe145416682e988de4522166c68709863fa427281030cba48cc601421b880a3f2c7f78a41040244fc00d826104350b2687787351bc200641008fef175e44fc79980031f2907b60b382a303da))) (q (q (ReplayFast.packedGroup 6 0xd0a1a3c00f058601740088be909ee01745f98a31084e15f41a1c8f712aa19dc2b2860f08fa0f8219dcf7309810b0e02e833b05862d9c00a8b1a82df05bc5c942c3801e0174161433b867613c4013804b06860d1600a8b62868710d411185e321a6062600a8b6c827f1c9c283850b027e1c240c483f086770cbc0ae800f00950cbe278802686530f1c8a74315885a3f72189c4ff090241da186c685079a194c8ce430b806a3d4c7798f4f029a463a0b7c4350d8a1ca40b74301898614ac6e3905885f7042c0308d5c82a30c9c0a842d380ee256a166c445038606c2165c3110d150b2629880268537048424a425b9ea2262a0c4c5a905a5050e6f087271e6643ac12b85610b1e1dc42d6409d9ffe3ccc875898b071e071c04e81430e921b82051c25b0146163a02ec05d03120174216812705360174093842d1da20b2402e429b9da20a6a164c42d211a09b214dc03b00890a06865826da08207b67cc81e99c7645aa0e9c2610d160e842ed41319eee046c09d40e59e06065411b826904ce447417781e71b0d021e8be8f5e80bb00ec025805d1eaa10bc207805b018a021c08d813103a62a0427b85290322062c1cc80e483a72a0427b805b080a00d414d858d1c8104c606284f7213e1cd40e98529209e35840c8839b01cb101401a405d8076012c08d8f7700ba04c4043803b0096046c0f680131b0a2ea486681e901ca1cd45a7812f1c16105c84f41ed80ba021c0098ba680bb00ec025811b1eee01740988087061a021c6c481ed0022350a0f6c087218e378439a90cd1b0a36ba02ec05d010e0bea098c03b009604c4043811b1eee0b22098c0871b122cc463d80111cba313a043c03b009604c401d804b02363d6c04341a19e9e453c1e5876b09421ea20b7cfff04da3cca043c1ed02de00ec025811b1b1206840438b751b0a2df40f480e5168204bc00c8e0b16c6104c76840878026021c39a80111bc2431c69141a1886a178c22790210e6e1cd412a82570e4a378439390eb1316163431c81a1050200647818a0d1c962dbc0f4844b09362cfc2b480c9226e3ce2140ce631d92178c7258b930a563e341898b45019246b409b41a1886a178c22787350e4e43ac2c68de10e6e398c764902104aa00440098f031c9635042958f8d1942032481c8f39034234ba0f6cd89068a05bc01d804b0236362450f81ed166200645048b2b032e08dc7688f03032a104c133826901920b2c14082c11366120c04b85831efd0b2e83691b4858f24a44d94281964e2cbc8fd8663044203f44a541ed9b1200440098c4f0076012c0b785e3002610d422787350e4e0fb424c8a570e721adc08d8d89143e065c11b8ed11e063af45338a6b081e104c12a826703da31e4295849b0502319c8b384831d850a0639e8e710e6e398c764866304421dfc09b85c7050216ac3108a7883db29ac0ca8a1f1c1a150c28f85210742420c0f341a188de04da0b7cd8902de06845bd80131ad106860f681a104f3178c7d441ed803209e20d0c1ed1a7d04de33191b70efd04c608d805b008e03148358caa80bb00ec554804b808a012c02e813119762724045413180ba009c0d08045009643bc65d8131088e01d439a8de1086a04dc85d872703fa14c44c584050072240446c84b1120a2fd447f4131a1de1cdc1528cbb0e4a10d41638567176a2ec41ed85c3026211bc5d990ff17550b1e21a82c717610a967b78bbe80bb011402582a5004e068433482cb200a3fcc5888b2300ba0712165d0ef1fe61cd47088328858f170c4d98bb2854b0114025830b161e004c5da4243886207120d0c04500962eec16580268133453c149876a80bb103c55790ee8097012c01382431976017475882cc80bb012c013809900ba04640d085e314c20a7e11b81951e06447413387a903ce02a46c341a183fa04640d08c5d03fa10d42e1913b18cd068621a8d930e6e398c764853103423a3489d82a4834310d42e18347026310d46c987350e4e1cdc36c8ec90a6203dc79a8d33225a0cbc2d485ab07de0fb47048639026211c202ec04b004e0d0c04c404b804e026414f8119009607f4163805d034237f4132840f209e0b3e2028e9a858f3fcc7d485e3058d012e65d844700ee455c11b8ebd1b2a012c087840f0742358214fd0c9053d0b36223890c853f0264013816f197607f463185e30f2a1cf47388f0304aa10cc19d416f859e31da04cc0270132090c0b7428b89aa473a121c4350516364a0d0c1fd0486017414f416f9cba0b3204cd0c9004e04641a485311cba31ec87787371d92004c59d81fd02de2e2c04c831482df049416081a1225246e41808c38813307f4877873f0dda1cd439387371d922a0453f8a7b0a6210d408186a9075604bc0b780b3013210148a08b850036007414d83ed069630e469984c5225a04d42b084e90cbe11c21a5c10f22323cac4b5839505dd0d2672e8c8a854b159c15283f28343043c12581a0868f44ec6188a65021e01f479581951da200342098f431e310d0e21a844700ee0d0c2e1834598ba004c59643438686455c6334343a2ae004c597433ba27631b219ccc2b1f962c8a194c01318290c4e1898b44861719a402242a58cc616fc18f420b88d213a430e86b480ab1a1c2ed4045804e011410582a500aa396c60a8ff317690ae62a685630bfa12244df4055804e011410582a514c6) (ReplayFast.packedGroup 6 0x174070804d17e200241358435175e03ac5f790cd02f21cd46f087271e663ffc1f78141038e158405140eb80ba0384026828e81c30044060c04d008a002402e80c11e1e2c52060c0190012013402280c100ba3c3c9168b1a81830134022800900ba03041fc8f0f163503060708009009a011402e8f0f16362c3c0608b19001208bc02e804d008a3c3c503826b0c6a09841fa811d1c71030602e8f0f16420cac0bd80c101d62c8a060cf0f140e16bc2a180c082f703c407e8e83162103ae02e8f0f1642130c29582610cc60cac2d7843503661d3c7648de10f120d6c58884991f6215640a88e15096d0386004804d008a01747878f0d1635013600b800f00120054186804d1cb60384075833b07f2057408c8fcb1aaa2afc015835d19520d1424780cd138212f428b81e481d70054004830d009a03841618fcb18b1038672d80eb048a057408c817b020214c401580e1141e2cfc91491610ace16042ba860f064229f45b240e1840203840ae8119086a1ae46f087271ffe04bc183417b96da05ec0cf91c51a6905ee10083f9086a1ae4393817a848b03ac595815d02320fe452e832481d7396c0758ff316de354c08085310056329c914821b0ace29f43c6417b9fa6123c066824481d710d414a8b2a809b003c6278b67009a34fc0bd8d4301d61b1435d80e1a126085c070417b989e013469f802b19422d9c202810105ea350426a817b212640dc907417b8a8205ea026cb67189e057408c82a71a860cbc0268d40865f42ec36286d91f72465465042a796ce08041538d41099214dc0bd819f1a5e3a6424591f882f716bc5b38405086a1ae4393817a854f16bc5b38405189e10d485d86c70e560a9a186c32f06190d165b78fcb1aad0cee7c18b70861b009c00a8009001e3c3c5b343079dce3d041fc91df21ce15042ba8523096e1a447b940c187f209ac31a83cd1f624674183830d069e1a443148627067603046fc407f80fe3a4c209846c864b0804519876b229e0a4c74d429d840e05620ebc201046609847c9868b053a000c1ca81d6854f15340bdc20121ce3f4c2b1858d0c5a3d2c1f8406784d618d410091df00cd0156192821480130174004805502f600645f242998a9e12e202ac00900ba05ec1a28299054e01741b08bef175e01746c28bf1219a14ac26180550e690d8602e8a2f02cd0a661a2817b001201745d782a700ba0a645f9435f80262c921a2c019001109b67f9802682f7005c00441639f7210ac341826c801300240b1817b06890d1e2b38274868b005462742e58986101406985591e9e3d4c24c846f0a221394343865d0d4909f60078b3082f7396c13e800902c605ec00783f91f0e2cea161c00f245e2dc20bdc17b04fa003c1a2417b84fa005400785e3044610d41af8b6c82c7002402e8bb509e20112004c17b00120b0c0b184f70f02059c00a8d4282c70b0c0bd80090f020d1c0b182c3001205ec3c08acb0b5e017422385e305ca01d400a8d4111ca094c3408eb485cb0b0c0b1800902f600541724359825e3e62172c7811562350429e82e482c70b0c004817b0f020d1c2f18fdf004e14140b142c3801205ec161804485cb153c069840522e63e6471b8b848587153c2029084841b1a044a14163823e058a0bdc00902f6396c0c4c00f002a2d9a0bdc009008a111c02e807306f9002600482c3031205ec00a8d3e82f705ec00a8d2882f700540bd805d086a111c55d8d5315720d620bdc05d086a00542828fcb041a355455d8ab90bc63f7c172802681131114044817a80130024161818904fa0d1e00a8d2280ab101421a805484fb017413e40559bc2015c12a805484fb111c13e84f100e9015621a8de10e4e1cbc85d8055068e009a004c2c3002a0624161800906c20d9c27b8d411a862acc1b880270056328426a817b888a15043b590ab02f50dc6559840509ee0ce21b3c4350446178c8698027002a10145588d4115660ce21b0c36109ee3f2c02e8435088e005455f8d5706b348a413e857506b201d21b0c4350446178c1afd0d3065d054626c815080130b0c0c4835f028614ac26184350446411c00a87370e6a1b2c35d8ec91bc2095401e81651ffe3e340788d2f025e328418e800886bf0ff4278802706bb040417a42c380ba011416184f117ed0ce606990dc858701140c4805d086a0b0c6098a4b149a3f2c10685650672309c1acc44507fa034c2a18acd0676104c34c8d8f0a3e04bc0a68e3709323ffc36384c10e560f7c2d0433980ba3f2c61485e3149a292c21a850505cb034c2b283fd1f9615647a78f5308d6128c2468f7305b20b94347904d0d4a0764748828519a22af2161c189058601140a184f700ba0ce460a835901a61114349835c8673008419c8445229e1a4c069835d87960efc2ef85d9232e07521adc7290eba01520a1c52b098610d422681790e6e1cd47648de10e4e015c875898b04ae050c2b0849b0bd619342c784e50ede38fc23b428d9bc21c9c02b828d1ffd0d668a78c148697099c73c4347893227ba02ac3f10a22163402a43438826134479085468587062414cc0450bc610d422787350e4e262c24c80d3080a3d3a0c4c343068e06241a1834705860a621a4c25311c10a6614c90cd002a36145b742998e6e1aec00a8b7116ce0a647b48b65042e42221a1c347058613dc02e8b2500ba2c6c2be8427140e)) (q (ReplayFast.packedGroup 6 0x5c6d241498afe15f469e4141838a150c0a484450826363c29c85211e5e1a6424f81aa822b08f418e811482530224611410d80463eec5438cd481d701847f640e1826606f206fc24d028d003603e800c813f024c915808680bb0b2c06f40238282008a025c0c902fd00c6115822307e5008e011800f0062012c04f8b75088e05e402e807301d6008c21a8129170203845ca85e302de11440c286b91bc23ccc7ff8255025e063c01380290ed62e4c7c6850b168a241c086906d225e3c420c7cfdf0e322e4a0c2ced9033e2d148d7802682df05e404f80eb0096008c39b87350d76378476c8fff22d22d12094c04b013e2dd40b7817901d6002421a8129172a178c11a8e1b04aa459455e416f813e03ac02580230012087c1118b81172a04a62bf824e81c30384075c185009603ac04f8b9081d704a4025809f001203ac65d8b7481d70024011804b013e03ac21a818f172a178c111803d0d761cdc82390590a5205ba075c10501f604045c08b4501d6009a0c7c09f0096008c0048dd50472095479986c50d7600f410f81dd17010616007802282f3027c0258b308253012c011809f04f903ae06491208097002465d804a80ab401c0cf404b801219a40258023002e2b14075800908c20792025c00903fa03ac062812900960ff42c28701006e0f9c1718a5f0006006c15f8f19032e1ea402a8f728097008c062800903fa005c2029141170a007400d917301fe012c6ac80f105623cac79681791b0603e43d48e95064633120bcc10501f632d43d483231d29012e0258023044600f435c8de11e66095400480c5080a450400d88b51e9e11fc3b584a2825300240758669001207f4011804b0bc6005c02e913b18ce07f45358a69018a16bc2238405170a46048b98c7708620414331830118f2065c0ab91ea81ff0b0408e808e81d7002402e84470375013607880cd009a03ac6c18fb9196903ae066895922420612026c3fb091e3a140268e67036a2e12025c031001219a4025404d891e033404b404b8096027c0758c7b001201340138aef09ee0792026cff3009a36ba058c1fd080a034c3d5904d003a0f0415d830e809713dc011800900ba027c0758d6d1b5a2bbc63d804b00f60fdc01e86b91bc23ccc12a876b03ca36bc85d80268097041408080fb1716009c0258cc88147087c07f85ec813f005c011404b818a4482011c04b02f204a404f80230012017405880a31fe6305465d805d00463fcc528809f02ba04640048435088e01d45ff85e30026113c81083410e6a09548318e9703fa37845438bcf06460b3a058c009197602c4094805d1762178c025802302ba01742238075177a14bc2a6890a825304a4026804a8253002465d812882871dac168914e825302c4222809f0046017421a8bb10bc6113c39e8e7102522ed45d9843304aa04fc02e8a250012012c264802302ba0464757807d02263d0c0a7814300262c3a0a1cf2b1e323864177413f8dea3a5a094c05d0096008c0ae8119001204a45128197058d02c604f805d177d028e7f98c2a813f0384025c02302ba012a03dc2c1032a08d4575876520c6417c18d87a903ce3c6403d809f015202c204ec6d91d9234cc2d580f7225a131479a820a8047008c018ccbb0011008e02e8023004e02745fb8a3508c200240f282b68047008c00980270062153c0d180a30bc61e5439a8de11ffe04bc393898b09323c4c02e8447027e122c14c413f80e62c8c285890a8047028c2f181a3013a00c4013800900ba10d42238a3b147e153c0a18021204601cc810873d0e6a1ce412a825704b239c46f087270d6e386c7ff898b042e04bc24c80231e26078460a813f1215050e013809d00ba28f4520800903ca2c6a051c09d00ba028c60b835f00ba028c52a84f7004e079400440a381c200c204ec1790063017404e80310146004c60940a38062017404e80a300262fda051c05d0062111c0d1809d004201cc0138009014616bc2f190230026408439b873504aa398c6f090631ffe300c1fb8ebf025e1dfc20581e3019203c47ae40a380ba028c0098c168147002402e857f04721dcc84f8735219a004c051403180ba068c00483d7032e161c2c283f90e160f9423e848d031e050c0188c28831f01742308a350c1e103c3478d608287103c0048197028600c62f180308287017427b814314aa183c61586991ac1008e011818f050d0276013800900ba02745268a4b03ca2c8204ec1410012068c013805d036602742308a3503ca2c5a0e8c01b038f101406981d0813b0274202802701a6178c0e3409d8bc6002402e8435140a280c58d9021089e095412b87370e6a418c70d8e631bc21c9c58c8217131643ac331877f22f2102c2b481e3093603f404e41b3834613dc02e8027001206cc52a8b2503cb07f40698405006e006c0e8c8b51e9e0ce48c741c7886a113c39a872704b506ce004805d0afe08e47b78773213e1cd48668d85164500c620780090892408439a82550e4e3a548758e250061068e004805d0346004c3348bb48347009c02e843517622c3c06984050346178c3ca87350e4e3d441f641a3801201741528b0e82ff123c8b8417b847207420bccf1f00110506334800881d73dbc00440e182fe0022060c559004d028e6c28c14809b1c640d1812f09322b747ff40458b9e3ffa004c04d008a00248fa80c10026) (ReplayFast.packedGroup 6 0x1c5c331835306220d5c5828b0304a60364473816f00fa0d3c36b91a701de1604314841307d1079e61180150e0e353a0f1cb05160601ea0f0d0390375077603a890a837b008c5bb41a3804635920a2c8d5028a263c0f1414591f209c447540e9828a3d1206fc0f701bd036e26983428187071416640a98c7a036a03fc48f00fd019e1fe8066811b030c8cb40498c820122004c19d0011020e03e8e3c806b087c4a9402f837a19c433b81e1006a00bc0cb857f0b5e07740fc81fb03de065411c8dd523f640bc3b9904f0c1e1ea40d1808303ce02a4074808d08d9068e01a857f034507e601a857f1f2d078e13988e882b7081c0ad41e1929a00d20eec4f715e106a60fc8f190351075e0138d0e83a70efc1e580d3209906fe05484a2837b00d411c89fe837705fc8fb8c44836b06d463c8d0b0266331a0dac17f188204d461940978922025a076c07d21fa03b20d1c195047206fa098c3a70746177a06dc6291c4d0346068891913b2278c19a89f081a30ea44ef8918806b034454580db01a200d409840db81b6034412481a2807f236c4d589b5007e24fc19b8331067a26bc4dc89bb060601c20d1c10f1cd9063e298915c82df237419688de81a300d401780d116d20344017800f17d5058e07e878881a300d401780d1002e058a0b3c00f16ed058e01a802f01a200bc007922f171904a67068b9a8213301c5c140d180222c72044cf090dcd00d601a802f011231f4094907d085e04240178fef1ade0344545814681a336c46878db30a5a04e408190670dce1b94764872f01a104a60178fcb02de3672068cdb11a1e36cc09c843f01a20dac237914a811300d40178027011210bc7f7816318a2317c0948c810a5e08fc7bb85d301e2059c63f8251211613cc6348c3502aa08641514167885e08fc2e9865d1eda1d643768a8b0f7631a489c8c34825316bc27b812882c702247f7842f006a009c2d784f7005e10e409481631a4a352409c852f02ce13bc12a823f1eee08442e980f106220d9432e8d3107561aa437386e91dfa1cec1a9826f08a1059e2d784f70d921ba454581671a62419c6a341638b5e13dc0b38089085e00d42d784f7025208fc2e98f7701e23fbc0178a8b004e19740c7823f034636dc3c6853102c604cc3dd8cce834708fc09c852f02c6362c7b6874f0f121eec65b418f9ae635c47b6874f0f121eec657416384320eac35486e70dca3bf46f0835302c613ba044c02f01122edc0bdc01518a10226017803501122fac7e580171a75022600a8088822b005c6b24089880a00bc01385af09ee29140eb8075031e08f484c811518362f2407b808902f5063e0178a450b5e13dc60281670112009c60d810302f7306c202802705ea30720bbd005195d00d67c5803482c709542fd403582c600bc7e580351b3a00bc0b7c017183100d60178fcb006a005c0a0c0151a7500d65db893d183629142d784f7180a00d45e480fd0282131429587890e9e232427341418112307205cc2c1023a02e482d410d84ca0eec15040eb82960a0a048cb0f002e2cc2017c091151602440178fef01d622fc06d40eb812203ac0174091805e32ec04840e19ffe05fc011810d1a310246017802301c22fb47c18023012104ee68b8fbb1b7903860178f83004600540c740df887a038206dc2610466074c34583a11e9a29d43b98ceb21e100be0178e5d005e037c01180db163e161c0098c1081b7037c0118a47149205ec017c0db155200bc09d80db81be008c5f6922f01230064608402f834600bc01180df17f62a2c0a3816f085e3d54678810308c2101463082f5025235e2017c091085e2a2c7aa80db021e07143d78e6d005e136426b90511c9a115408386290c1e10142c84109888a06c4268810881b7024406d9161021104a6222904f01110426222904f085e25b411f81ba81b702440d18023085e3d5454582f3028e05bc88380db186e311464381350a5a0bc483340db8122068c2178f55004605bc88380cd080a2a2c179814701b62c0c5828cd51a322a1c09986c90dd244cc11f85291ed611fc26040db885e3d540bf8fff0d8a3b24066842f151608fc06d88af0ba6000c32e913f004a3b8c4de409181be068c0b781b50046291c5248035012204240944091819a101403e832102223eb4048847f1c9a1644307410997ba14b40a3810315062ee201ac405028224f403e80cd02123ce423f84051f4e0b6416b8275094600d472684bf09b205dc7a241b5804606d45ee8bcb1772101407b8023148e292417a8128836b24f40da41bb82ae39342e841b58046291c524808900462f2c0a380fd177202bc61141a381be008c0d141b385ba0bf20d1cfa302ce08fc523417f82720d3206fc1a301be005c0d9819d00461e0457385af192e05fa0d9c0170346037c01187810357005469e41a3a45e005c011802c81bf037c0118fcb0293005c6b340ffa126005c68340df802a3f2c0b78023019a068c0008003003606ac06f8217043e051c08e80ff143e40ec55b87a9041d037e7e580230366037c35c8de11e6609544fa8173038d037e00b803d029234f408280de8367008c5388a73038d06ae01d80230376063a0d1c0151f96008c8a0818f802e34f20c2cd071f76369a0bfc17b1a7905be011816f184204c40118e5d1a9a3f2c00c8da482df008c0b78179801e2e7a0b7c0231f96)))) (q (q (q (ReplayFast.packedGroup 6 0x4ec0098b5b03a2455c0a3413b80ee004c5b58b5b043a074409c8147047640e40aa88c4809b013404e8037139a004c50d81950ab207840a38121078e40e4781919d074a04ea0f0ca1b06563c0c13482671d7a031c0adc1970ab2046c043849108fe389414286a48277099c0ad918c81c3004c59a404d813a0064026409d806e00cc01f80e101fe36746d28c750876341c29684c315ca1b340e88fbb028e1b1481c840d198616a404e40e1806e00fc0708c851b6203fc09d86c70e5600646a68c85087e2bfc58081fd1fa616341f8849901c9038601b803f01c231f407f81d7027207440a381e11a8a2bcc578807a83c3075c10e823b2072332c0aa823281c300fc01b8033030a03840f081fb028e29cc538807a8473033423941fb988a14b426182210cc60c7c08183ab0ea21d5c09781bb0e2e0d4c188911883c310ec26181e1028e279c0fd852d02721b347dd84990d921d7c28a8f3d01be40e43b28f0302aa2a3c6c387a883f72a8c03d41e183a22a8c550829e81c303846228c53043a10140fd81e1047640e40aa8c37046703dc092892083f731140a383ab0ea238b40dd80b303dd0386070843b098610140fd852d0d9a3eec24c86c51d9210342d882e909c905e634a86a481c303842618c4518a614b410e856b0466051c11d903903c205e2119c31f1cf645e2070c2330876130c11d903902aa06ec070899f0d8a0874764840d19c632942da80f71ed908ce0a38221080a08e4671856b046508e608182f4846710140a386630b8e1dec6f080e1019a07ba0c2c03701ff016c2ac80d3080a22d482b91bf018311ac0df4037806600dc07f80c10356008c05540c181fe00dc2f1803f00e6008c00b8c1b176e14ac7f980c1121503fe01b8033007e03fc0c281ab8046303a0c2c5e3086e088c0118d9f0a56130c82c90d3002a059439b80271a7635fc35d80c5058247c401e80fb198103fe01b803f002e178c21b802318362edc29590590e6e1cd4764872f05ca3f7c0134037807e00b401b80ff18422ee45248a4703562f7409c8751028e01ec0c241ab830a292452381e4830b00645f640ff802e00de01680331b4a30441118c75006e06146f180fe806f30440d58ae315ce0792016c02d006e08660098b1e83f70064671404d80262daa01bc017005b00cc0168c10806707ec3c081fb15b607ec01f8033009a00dc108c023183e078e00a8d4a806f0ff47e7846f006e009c0118db9183e1404641403787fa3f3c23781fd0b0a008c6dc8c1f0a56130c062803714be3a8c160821703c62e2a0fdcd8903f5083e0118db883f7013401980231d4107e60918527042e0f742278ecb03f101366c4804c82ff05fc0aa88ce83f343a478b84fc83e745e40f98136809b00cc01f84f103f613c40fc80330bc600fc21b822300460134013904b21a6005439b8d470db246541b18ca2809b00cc11184f103f2178c01f8437004e412c86987370d761b648ca803d033e0f5c026420b80461e0460d41f9806600fc27881f903f7008c2f1802720961cd46f08fbb176d07e601984f100f200fc11180230bc610dc013852f21a6242c007854d173100ce6c4803303f2309400a8d5083f33c7c0198c2509e2346c01f8dbf1b6a32242968101005614045418cd708de43fc5c54165820a05920f1c1050a0505966fa816483a304e43a8417982aa267a076c4c3020214b428140d5864e03b2019cd8909e200ca038c2d901aa23c2019c669091e00cc72d8179016a01e41fc8e93007e104c4708253065640dc0dd81551196234415488c7057a01c41b988d309c622b20bcc179184100ce56d803282df177409886d280670334544922907fa01d401c8597091e0ff4019801b237e0f8c25e840f0c8206fc3068e4118b502d610e822317d900fe01f81d10169045e1e381f8807f02d40b7803f022e078c1aa820a82df396c01fc0b502de00fc0f18117016a07ec105c0231736004c6d041fb8046016c54e80d3080a007400d8af715f20c2a01fc1e3022e02d401186df0852178c7448af715f22e6c64090c907f2156479b8d490f0a17e410e81df157a0954347829b0d4a176c3c682850b2e00fa0fcce911ee9078e05a8023183a078c00b8da083c713c408bc0b503a2078c08b81e7830e06020f1c117016a009c74480231b6e36ec64085c30bc61e344af9039199d045e05a811703a3008c6b94117816a045c0b7c0231b75045e05a81170046368400b8c1c822f02d408b878100463b9208bc0b50046178c0138db7183a3a2486a40b5816a369c0b781d1022e0d540f341d182de369c08b8181030e05be6d3816f03c6079c5828b0303a22a720f1cd791b4e05bc0f181e780262e820f1cc871b7a37046d981e71a9e431c36286c70e5607e411081e3028d07e60fe8db3087a34646de90e71fa603342b3858d08e60fc43c684990cc6040c82b85290e05079e6438db31a3237040ce821d080a03340f3878d0cc60eac08181ef19aa441c07081330d8a02240b68ec90a52326427541ef821e01f47d38fad0406158a0f3cd19190e08ec81c812519aa055407b8133124105be6d38117802e308a06ccee120e6000c00d89db1dbd02d672d80d88053048c2a98117084a159405a802906263c8a06ccd8901b103be21480771531036627881e70cd201d46bc8d190f1a0eac6de8c230202370411190930d7e) (ReplayFast.packedGroup 6 0xd441e591b105dd03e626d80f881ff05f41a840f980b2150c4e080590a860c1421880f901fe0474158807a81ff016421880f9032a11140d88e0d0a86070c07f835102fa42fa07fc059088a383409f826904ce03ac2a1830501a60ac40d48f2d080a2e1204bc2c5012d03e607c811d056211140d880eb0a860c143b587a9078209dc72340f982ae150c06982531386030c0cd82f709223d22053c0a71b0603e466240a7820a323202cc02f00650136390803c806700b40198d7b007f008c6ba4033807e00b4019804d00b203fc013852f014d03fe0f38d76814f008c0838c5e80b3013402c803f006600b4013802318be022c1f9903902ed022e7f38d9080b30134019802d007e33c46b78c61027210ec29684c31ffe1b143648ec90ebe364428a81471e7a40e406f8cb0809b00cc016803f0116016402680231fae35c2026c059009a06f4214802318be433439a8de11f1a32bc0858ed10046029a045c08b005a00cc02c81a300b2008c0098b76814f0044692408b81fe00ca02ccd8901fe2de40098d66809b016c2ac80d307f646fc0604033805a0134070804d005a044c019804d005a008c03a80790116016203cc023022900ce2ac80a700660f1c0398078814f00b402680a701c1047e2dd9110814f008c2ac818500b30054692404d809a00b401980590f1e2fec00b8d671aee33c46b78c610056086c6584079819241ba026c02d00662fec0a480150096349a019c02d007e00cc0268079014e008c5fc81138046059a053c781034501e60268d670f0201665bc800f17f5013603c805901c20fcc011804d1ae101e603c80a701c3008c5fc40a780f20fcc02684f11ad101e62788d6680b30fcc6bb8bfb19e2130c018852d02c901360188037898614ac0b24033805a00cc011801717f100ce00b8bfa805b00cc0268163006e01640168181006e00b40dd820d024610b476881ec805b00fc0198037009a0164016811f0bc6056c2f180790226038411188e5046a029a070c5e303b606542f180e10225056e5ec8fdf1769047e02c811e805b016401640b598e635fc05a8cc0822705540da88ce81c3044c75740b5938e1ae476c404d809a02d40ad80e1009a09b401f40e1806e0384091842d1da20772070c04d01c202d601b80b5085a01640bf8fbd05a505fe0bf804d00460064628417f80b200dc05a842d009a178c01f817f02463b4401b80b5007e01342f1805903c205fe03b81e502fd078601b80b503bb08342168280816b013405a85e3006e00fc2a681dd0a5e009a0c5c023176d02d605a811f80e600dc8d78553023e122c0648e1d0976062c1df90b2816b02d40f0803683d300043d540b5809a178c01b80b500e608340edc253062e239205acfb9041a094c2f1831706b207a44cf404d806e02d40ed81e70099079603b8ff68377154c77540b5806e076c02c8077016a38040f740b583b6016403b8037007e02d40f2842d12b505167a190e52241044e26781131e860a7205ac0771c0201dc05a814502aa06ec46288cf04a61a0446985b10e662f2c0078b48828b02d403b820f02720844053ce0f028a029c81a414582b2235c84e81448423051c12983ab11be1b5c462420f96b6003c5ee4145874605120fdce0b1e8645340ac41ef802e2ee20edc03703ca048c2168ed103dd007e17082df003e076a0f7c01300b200645b541e580b2005c10c41e18aa6061606987ab080a000c0604059830e00de019803700b2058e6d4813b8046368a02cc03700b202761078dbe80b300dc01f8059013a04ec0adc023190504ee2958027020f04e47fd40e18046005c60f409d80b200dc04e802300262e7204ec0ff00b200dc583809d00462bf40f2409d806e084402cc037007e322421f809d1a3614b409c80e1009a41fc02c86c90dd2419c5c5824b22ae049411680cd2242335c07b80ae81c300dc070409d806e02740708cbd00262e8a070c0191aa1027601b804d802e309201bc033009a027401b80578046367a01bc0e1007e013404e8033006e10dc2f190590e6a378409b907f00ad038601f804d013a00cc01b8107004610dc01380e10b8635fa083c04d013a00cc0838137804631ca083c04d007e008c04e8033006e041c5c680111a75041e02d906b00b6178c82c87371cc63b2439a80230a5635fc3318163026e244c660846f020d0276026803f006e027409d815b004631fc2f18023086e344482581390e6a378483f805882b704ec04e804d006e056c01180131731056e011805b20d2178c11b88e50442362a09dc04d007e04ec01b809d00463b742f190590e6a378478182550f5904ee026803f006e027465e84370bc6009c2e181fd004644ec7ef8c68813b013404e80190046351a04ec09d009a045e011801900262da204ec04d007e00cc01b81850bc610dc01385c300460274070c0270046178c11d903902aa03846288c35043a04d44cf40e18046178c4af8139194608744cf409d98d210144af80cd03de32da026c09d006601346d28037007e038408b8d0700ee04ea08bc03f006600dc04e804d01c231d421f8ae315ce3674781825504d2099c75e80570d8e1cac06383ed09324094063819702b611fc08b40c18982030425f40e1971e004469e404d809a02740098b9e809b027402680e082773654092810f028e06ec3a8404d813a013403b803f006e)) (q (ReplayFast.packedGroup 6 0x2ec0118cbb003e1e0400a8d46817702ec083d1c5003d03be4af80231791031e117831b0d1502ee65d80bb0162007c223802f1fb6009c0628009021a008c5db808b15263072004cbe70012301205dc067003d02c63c0801e806f178c111803680c3111c00f8047004e2fe460285c3183d014600f8447004e3c3c023404b980a005469840378a62114c849401f806e031c08380c70046007c21c8b32803f00dc03080230176031c13585af088e007c5cc8a630065007e01b8061003e008c06380bb0446178c8698027009614ac5cd8051022e00f2025c0bb006e01842f1801f0446434c0138023018e0054058804b16d10146078805113962e62028c0fb1c1a2502014c5250a461344084401f818e02ec01b80610bc6008c58e80511732007c2948029004e298c886848703f23a1a014c0c70a5e298c5cd401f818e008c0288b99142e285405d803700c2111c00f8b9b221a411c39f86ed01de2e0c014826b16b201dc89c8ff7168d01460638023142e2854028852b207e2e6a028c05101df00dc030826b088e03ba028c023018e02ec01b80610bc616bc2238b8300a2047a077c29b01dd042626981088217088408540c7888e02ec2d7803700c209ac06380328227048483c410b8b86040c37d40c7818e132422281131bb2042a063c00f0046044c0858a451486306c1fc80c7006e01840118bb7087202ec5ed90050b862f248f78c04822700dc011801f18e6048c12a8f030022044a091c037017601842f19020803f00dc030826b07f2432400f903f05b60bac10291de823f02ec01b80610bc6411c39b8ec91cc607ca08bc6bf1ce202ec01b80610bc61ee2085c0370046003c60740bb825200dc03080230296368c091802309ee111c0858505005900de01b826b0296111c05d8032806f00dc0a681170256055a05dc1170026008c2648445002e02ec58e41178026047c0ab8117027a056413c814882b300dc0a68159027a004c60380271976401400c8b3e818f1114349914f0342177c1cb8961018d056609e815b004605242f18157002600647d48b6882af008c0098017163905260098129829604a209ec0231db903d67818d46817710b40d8402d84d6111c0164037829a00dc47a8148806f00dc05d815b029a0594050c07d021e3f7420990091e8624e40ac80a12002081a01bc13d023e02ec0ad813d00c2008c5c183d7088e00bc21881c5004e00dc5918b2501162c3a01bc447005e008c0948037173502ee09e815b02ca052c05d833f01ea063c5a681570cc613a46f9873b12ba2ce20abcb551686401459740f596ba2d2c5d281570e6a430a05dc0bb170e2d7407a8b4a817702ec14b8b5482cb2a4c0a6415b829a366c0a4c13d00c2005c0a44157974a1e2459b414d827a06f20a5c447005d05160118c1c827b004c03040fda00a07145e4406181fa068c07e8061088e00bc531807e80c303f403080231ae103f607e810700c203f472d811e8253008c5ce411f80462e6207ec06101fa362447a8056816b02d46d040fd801e01840d58e5b0189018607e80610379042648e8589094a0f9207ec061034636240308023001e2fe205dc10301fa017a03fc44700650186030807f0212008c59980bb168e047c0d28b82823f1314223802f173a08c434585e50622009c16490710dba0c7a05dcb33088e00bc5ce842905f602ec0138b83011607145cd41098212008c58e8b33023e14ac0a6411f968e1314223802f173a04dc5c1814d027a47f408f81448213008c08482c90a5604a2084c447005e2ccc0a4814b004e04240a6ca93173504265ce808b0211052e223802f173a38345cd84c3026e0422025c04b170505260118b1c823f39643a7811e828b416439a91fd002a301c65d8b3e806f08ac01b41438d0e3d3203fc06109e201fa09bc22b02c901fe6c4807f0247003c223802f021b008c60f407f821a362431a8027001e40140118a45179201fc60e8143051501fe9148a450d9a022c24c8c0500fe0cca086cd890046003c5db410b805e2bf481f8dba81ff00bc6414061888e00bc09d80ff026e01840a280230216048c6bf8663044e08c43458f5b021a196c47341378292009c07f8137004640145498cc10046368404590391afd05260118447005e368a0a2ccbb0225048e0908f5a8217042c7ad40ff81fe06aa089c0231a75041e0118b8c81ff008c65d814081f305148f240eb928a010446f40d3872a0e6488f40c58046306a058ce7f0816059202dc7a920c5011e02d804700b1016e06980590a9203e402d85af09ee03ac8b0840512a2041c3388e4d04ea1a5c1df919c80b7016c02c80f9004611840758ac7038d016e02c805b0a86270202dc05b00b203142a4811d078e06340a6814b23560ac404b80b11dbe10142b1405b80b6031407c811301fe2e2a089c05b018a03e40898023183e087c2028c6f0691044e07c80c500b603fe2f18c6f03b5016e02c80eb0a923834222830501fe04fc1a882b10695011e2a4805b018a046c0c883c7008d03e607c805b20d603e402c804781a6152402d8ddd13f2381c70680eb0236053473a81911816011c73c8dc50396072410a8dfb1f561a92083c4051eea05e476f81d281f300bc07c8059088a1a4c3b5896104d2041c38c860b0225041e57f8106822b10f414641138296150c1828e791c25041e2a183050d26) (ReplayFast.packedGroup 6 0x3dc7b6865d0aaa0f144d386ab0b621a1c4c44129887e049e3978142803709ac31a801a80bb001c09380590e3a01e40a2811900fe04e429684c30142055406380f700ba051c092824712421e243a784e90b7624ba02ec0f7098636443a78ddf04620172050c17d0141049e00381218252055c02c8121029606047648d91028e10fc261840d0272049c0aa81491eda08bc2d885b5133d060609c86c51ffe02c2093c14b1d9236440c040079972001a03bc54b083e071c2424007830e3804093831500ee10140938fb5000e0334903848b037e12f20c3c187029907264f9802e82270ffc08941c788023482089c5e9005d019e0898066838732ec90741bd829e3cba0ddcafb1a72108c037403f803200fa0a1c1430a2906d6867907083571a4c22289611c06453a0d4c58d0d8e126482941a795822f520d2c3ab0cc60d4a0c7cf1921ad02e6114818e80b702e40ca82352106016a073cfad001b01f4088903d0f5e0c7407390bd0c06066c75283a30019034e03e80d3021e3bc20d1c69b088611640988d8e83432c8c0e88b1880f72bac156807a833f25144b18920833b03cc06a419981ca002c08641919ffe03120c2c5450d261dac8d181ae8037006c0c2418f9976012201fccbb007d06362019048831738bc01e401b83ea01ac22184031bce438c00e801b019647a20c2c06b080608046f491c105123a6a0c0c17d028d003678c800c81cf01f4088831d0f5e07fc17682e701cd05fe03b8e0100fd052607b8101029105f608887af045e01f481b91d70642044418e84d704be039c85e821305da33f20bdc047022d05de20190e282e715fc7c2416f82e605ba07cc11101f1059e72f802e810b25440424165882611720adc13902662f3a004c0092229051e004814682b300245234157801230920a6c009163d052e0048bdc829300245e5414580122e8a0a0c0091b6904f60048dc08277002468d412b8012359a094c0091841048e0048dbc82430024611411f8012346208cc0091741045e0048b8e821b00246ce410b80123692084c0091b4d041e0048d0681ff002463a40fd80122b8a07ac00915cd03be0048d1681cb002466140e18012335a06dc00919a903560048cd2818f00245a440c58012332a061c0091b6502ee0048b968163002460c40a3801236c2045c0091add01fe0048b9e80f300245ad406180122de202bc0091a7901560048d26809300245b540418012353201fc00917d900de0048c10806b0024524402d8012314a014c00914e1009e0048b34804700245dc401f8942053c6c340098296111c00f802704d6011c01a803b00ea002401184f7005a00a40fe8afd229e02c41674035803e00a40fe80350472007c0fe802715aa00b42028eb50b4e189c1428ebc8053009c0168009003e008c066840515fa13dc014808d0a82130424885631dbe11146cb914e804f00dc00b8026806f002401f801f0e3a00d6004810c804f00a409d80098012005c0138023005231ca013c009002e0024020803704d6178c1118439088e007c023802721a6015c4ac80a3006901060048041005201e2020ccbb006f002400b802300520502004c03700fe002438e801e801300dc03f8cbb020e062c024804100aa002404580c480ab007c1008029006e101415c405181ae0212024c037028901060288026806f007c223803700aa011c08c802700c202ec01180c3018e0104537804900f631a2024c5310bc6042a020c01f088e011c01380230bc6046421c895f0b8607f489d81fd1d1a15dc2c18ad700ce32dc06d90bf01ca010406a8048818f111c00f80470232031a06dc27b196d030e223801f008e0464063801f03fa0674011808d229e3f4c06180f4818f111400f84050052023475a914f0ed6392c8d283091b2e075205dc01f017607f4222808d229e1a4c7e985df018725e475c40bb803e111c0118ac7080a011c08c8029011a3ad48a791a51dbe02c61cb876a80c3111c00f8055008e009c01b80290862031407080230bc62edc0e280ee80ab007c38e805480af00a402b4055806e00a422384310046014401380c501fa2eda028cf0f003d012e5d88221176500de0c3801e806b00a40118d7e8053008c01a8029088e03fa01ac035088e007c0258047004e014401b80230052045a028c04b004600a462f4035803e2b6c0118bb7005300a4223801f0096011c08c802f004635d457e80c300ea00b406d914f011a3a9c1cc8c5a8053111c00f804b008e018401d807500a2008c08c8029016200d4111803715ea0fec02a8d47046a31ac0d388c50266333202ac01500c100d6011804b158e111c00f8047023200bc03f914f011a11146cb8c5a8053111c00f804b008e018401d807500a2008c21c8119005e015405d85e301622bd46c580c707f600d4294852f03b236dc56c89d10d26111433689db1b1e00a202ac04b006e01541f940c78046362c6b886c1033d01860618061065601440118447003e012c023802f00ea2fe410585e30a6203bc18e80330d2615044888f3d11e50186011806101872b6c00f40bb8f0235c2030c4390096111c017801f00c2082a033c195046e030a025ccbb088e00bc05d802303c6012c8e181990006031c00f88ef07fa08048ef90d68097008c05d8cbb02f602ec0118cbb021200ec02580bb0872007c02a8067004d045e3c08c7e8213))) (q (q (ReplayFast.packedGroup 6 0xfe00a81431596337c0058ca0803b01bc500400d802232e4002826b00da00348ee80ab0c6a007405280450d72070c007825d00790076008806d088600fc00e8042807f0044006806d000a32e48ee803b0312013c237806d07fe32e40fb91df007d013e0078b5717262e447278fe8808b1c9c6f08443209e155421e8f3304aa17742ef858d0b261a541f88fc709323c02021c3ff088615541e286ad0d5e46ac34a91a503e23f1c4fb847f015247541488224807f090416081b9032644d477a80bf017a3f1c13183b7238d00460028011007e0034007817a807f0044002803b007e003408381630256088c0cc81c508623ee40078116807f00cc008ccbb000a003400a8056801b005c002c005001a1c5400880359a72104c3be8ac10ed6453c3a68768802300d40088005001a155c38a83ff02ce305c00c8bf2803f032400f40118022001400680350b5e2b0406483ff13ee3d3c23f84910ac600de251807120e900d6002800d0aae0ffc0ca80c90181007e4a8805a80230014036800d800a00bc008800d003e00d46c28140806b0ca401a80550a8600dc0bd812b00ae04340ef8693229e1dac08a83a904aa1bdc13f4037808e004c0674035865203244fc811b0a86383422280671b2a3c0c75e84131cea09a413383a10a3e149425090f502ea3be200fc01100373614058401180b20036002800d1b3600da006c0051b3600fa002c007003600d4006809f001a00d400d8083000a006c01a800d037628f4520801f181d003601a86ef006a110c00d8005182e2f645fb8c1502720034601875100ee304a006c00517b2305409c8035001a2f1c2638cb9182614b4044400d800a00d46358be902220c7485e84430262439404b800d00222c6a01ac01b000a058c0838037025600cc76a810b006a051c11083ab0206010c0858147020e040c0728133098a01140864043838a034c05d804301d500d601981252072013a00dca93000a006c0328bd9182a00d465c8065182e300c09c843f0886304c29684c31b22049c3a74035800a006c0328bd9182a04e421f832b02fa2f1c2638fbb0d8a1b2436c875f1972304c29681b4803b01f408882c1224243fc07c80630962059200dc005020e00dc00e8ed5021600d4072801b01be043201ac0fd01ea402c0a781aa803b041c084843f0142039447a8f710215001600281c9000a01ec00e8013006902ee08780d3117100d601a809f88be06ea01ac0350176027c067c0190091027e20280cd1daa033c2a091a1013d01560a381eb04420152067c125009f3ad48a7836f0772013c209809a817702ec068807881773b54067817f0176031c76d80de81a33b54067c0cd080a07f45c284732302027e75a914f0d0a258c2698ea6806b40e401a4081810200d6069914e803b004c03d8005003a020c01a409ba39e1ecc75340838376033457d8d390346104c29f830507fe32e404f809b03fa020c5c2904d025a3caa04fc2e102a63a9a04dc0cd15f634e40d1853f060a0ffc04d84a11e01020e0dd8445028500d603a814d02b200d485f80d8803b001400e8157164a29545298c1f003f007c0668d3915f6068c76f80e680bb03348a28e2302c2413200ec05d000a135403d8445010614fc0dd8d3915f60ffc18281bd03460074043825301360aac15685ff0c1228dc0d9868501a1026e0668edf209a033c2b1408789aa01f422283190222479481e82ad039e05ba00ecd3915f6068c0dd80cd0a7e0c141ff807d22c202040cb81fd22824604001801d010e026c10b91850ace06dc04f808f08de03c40898a43180a183c09486631c6204bc12a80530d8a3b2473190da822706ec073c43d07fe14fc7e990570352061204dd141003a000c0fe89c3223a063a043c07d019a46040fe819707fe292c60d860f087a3c042d284990b1a41540a8408380ba090a03dca93000901767dc88ed0299006e18882310d1500160098005000f044c017400580ba110c8aa805d000e006c0028b2500de2c8c5898b17164204e40d0852d00f60554466407b80de40dc2098de4800b110c066809b17c628b45f08bdf0986001402f80e700f61d540968ebb027e09a413387890b82021a002c09b000a020c073c01917a5020e097807d145a28ac06691810251001604d81a717c6039c5eb815f1d7628b45158401088600141298bd30ad61554041899d1342189c1a7858a8107033449c8131010641343359056800b01f45168a2b0009026e04d815b029630a45e88c2b0a5a130c044c0f70f1202243a7816d1eda0ea432e85550d5d052e066840102ee15540a58195018105de04d815b02aa033420081770eaa04b40c0852d0aaa24b20c0c12d0eaa110c5268a4b17fa30241d58221124e067c1bf8253027e365c3d49145170a3caa0bbc0cd0802110c82785551b3227dc209847f09220304157819b0c1e3a443478e8e8287413c03d409b813630a46008c2b0a5a039c5c581031506307a04dc09b0286052e00c8bf08287293c52881428137039c04d814b03a205dc00c8be682ef28e451b8142829704e41f98d910e9e37847ff8bf88137026c5258a4d028701f4002c0cd032a460400289e9025310042218177032e469c87e83270362461422c808481cf01f4066811101cd006e02e8443000e006c5928b2316262c8421f81390a5a130c094874f1b222c640be81551622) (ReplayFast.packedGroup 6 0x13ac20383f08033038c0114001884600d40208663000a006c037801108ae1164210841d083e104c20780010dd6006473786930ed6068c4b08d8f041243d44a58203050a07048d2401980820064011c693035d006602983ab025e05a40599057011a147400c86ad004607a45524001884601040298035000a006c019806f08b2104c2078717034a0c4473786930346363c4b082ff015a24cc101800121ad00362118053006a104c0068041000a36443a88757025e04d438b8043034a0c44860400d88461164029852d065600344be803f12fe00a47b689810e9e43142d9894705520dd44ab402992fe25f432e85bb0d5e05e44a3896f0552255a006c42308b2014c2968035002200a432e800d06561abc4fd836d06d2274c4f2821d05690036029852d0b62044401f80430876003428940298a5a3db43a78029007e00f486285b30d5e0db44ea403d86ca2bac015c019004500a64fe836506f2274c575821d0045004620e841f0846104c00f80310022041407d802b206e0112008c41d002200e403480290846003c0184011883a108c20f801f02ba00442968025007a0264037403d883a108c0188421009e01ac0138223007a1af46f986bf1cd2107c00f80110a5a00940258055008e115c4fb808d08de3adc275840b03460d1c2e24011809610742118031083e007c210804f08b2016432e86630056016c035802713ee11bc008405b82ba478c0374059809610742118031083e007c210804f00b2003c014405980d6009c111803d0d7a37cc31b84ec809710742118031001e033401440118cc600ac32e82231d6a1abc01283c701da00e2003c00700210016002804a80af00140484055800a29aa029c0051759013e0028c7a809b00145dd4049800a03fa023c00514d101160028c32808700145d54041800a2eca01fc005176d00ee0028b2a807300146204037800a2c3a01ac005176100ce0028a24806300145da402f800a2efa016c005177900ae0028c66805300145984027800a3172012c00518f1008e0028bae803f001463b401d800a008a00dc0051445001e0028405000e008c47d80ff0036011c0178019005a00cc04080d0800f006c01d800720e60014101802f003600a40198e4b0ed6023413481cc8037001400d8cbb0059006e002871d002a008a008c005004d001e03a800700e5003624c8042801710840b94009a3aa42848e84005801213c40024009806a006c004803700610026017800b0282002c008801b00120034111801d21261ae46f080c5026600e200ec00b00390036005800d0115002e0088037003600bc0048445000a002c070802b02e20092005c011006e003400d803f0446002c00780c6802300440eb8011005e0504008800909aa003400d801f0116088c84986b91bc23a9c0978039a1be014a00fc011003b002400f8004802300dc00d8031006e006c017801d003600e4080800909aa010411180108083006c01b800d007f003c0304039801200dc00d800514c6009201bc009035a001200dc01b006b001473080088037001400d83f90069006e00d8008806b23ec002401f888a05c4051401d801e0512008cf89009900365498009800a2ad400680350012047c00e801100bd00760048035000a03bc3c0801e801b00d40048005005e04ec247800d01de0074018c00f00f1007603e80cd1d0a03c400e4009806a0024018800f023100c6004802f027a00d400287810246040400e80db0056030a00ec48f1cce159c10d8147030629f2004c035005e001400e80090062007e00f8024806304e4017800f028a031c72c822301720182004c48f00fa003401880f10012040404a814705820054020403180fa04e42478025001e130c2968145026e051c08890ff1d0a0124059822903150096007807e803b00d401d80050f020094018801d02920672018c0050f0200bc070809d0056050200ec0050f02008409c83d7003a14b428080370dca1d3c0b5816d1eda0be43308030806f37848fe8190803b04e406a84c7003a028a012c0051bb6104c2478e6707f6033401a803b00fa086c0fd809301e200947118039000601d47dd86c50d763c9401e4035800a362400f802f024100c605b86cc803f396c002401d9ffe1b1436c80f301b9004607d80ae801b3a0405e88b6800f2b040234005800e001401d8011001a00d4008800d15f634e40d184130a7e0c141ff80050076453c753876b1c96026c0a782930e9a25e403e8087132227141e7808f09220b5418480f10ac6017410b8f7b0309003600883ff19720014006801f003a03242ab904908263d4c7a7847f09460b840748037197200140188017014e00f435c8045016900de90280171b5e02bc664401d801a00441ff800500760074002803b002232e400f8037025a003406683ff0aaa010c4fb80c12262000c04791411cd63e9201bc00d00220ffc002803b003a0014008800d003e32e4221803b019a15543bc804313ee104c23f849109460dfc0569127050a1aba00fc01107fe00fc064899700220ffc01f80c9023a025c560800d003e3d4c7a7856308fe00da00fc3ff0aae007a021c55523aa01bc0668f00807f003400883ff1972110c002803b002e15543bc91d5082601bc4e280cd20ae11bc23f80c10946000c056914123ca00fc6868daf0a0236b201fc03f159634146d080ed1b3d)) (q (ReplayFast.packedGroup 4 0x5c00f4005800e11042a280048017005c00040078016000400780068017002c6c480488017004c0034009844603b2002c46500221172001c0030002001400a803a800b000c0038eab00ad000e3778006800300742aa8019006e00740c6840308ca39f40068197000a110c00d8033001244ac01080011b2e3812000c01d001a002420181fd00a6002c0178023009a006c01990d701ae000c04280c10cea0002010d12b0d4a05e43478050803300740108005001a0ffc00c8464800b00742ad83ff0009002e00e800b0019008e65c801c803332ec037400d803a00ac55a8030800b00742329049002200140348018800b00742328551009a4124221901f005e0014008800d00d600660098036801b00b40298413003a003408180f7008240dc021400580a60074824841308ca110c80f802f0aa2013400d86930346258417f8005006e01ac35683c3000301040818000800b007482484131cde1a4c6c780ad08ca006c0198021035601ba000c4230036014c019803500de115c22c841f08260104002866307560004096807d17120064889812f029e3b7c01f80231cd21c5c1ab82b308ae11642098e6f0ed6392c24c81cf0b1a3efc065856701261714237840908160fc43a984ea80470eac375872d0eae05a405989f720ae169423784990b1a) (ReplayFast.packedGroup 2 0x1800707fe15540b38007001e000455a8017009d000e00180070aaa27142378005001e002a002c00700064774560800f00020ffc0068ab5000a009c01c80090049000e00780030001003e3778006801b003465c80068007003c001400d800e0ffc006800108463662006c007156a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28340 : (runProg 6 (evenMask 217) (s28340,get4 s28340 0) p28340).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1.H3 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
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
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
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
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6235 := (m.poolC false [12, 15] [58] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6663 := (m.poolC false [45, 53] [58] 0 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  intro h2 h8 h36 h38 h55 h71 h74 h85 h99 h108 h116 h119 h128
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u3 := (R u2 (R u1 Z3 1) 2)
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u9 := (R u2 (R u1 Z5 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u52 := (R u116 Z2647 116)
  have u117 := (R u119 (R u101 (R u85 Z2742 85) 101) 119)
  have u120 := (R u128 (R u119 (R u116 Z2890 116) 119) 128)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u128 (R u116 (R u108 Z3095 108) 116) 128)
  have u64 := (R u128 Z3264 128)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s28340 := ⟨⟨⟨⟨⟨⟨(R u65 Z25 65),Z4160,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u116 Z1034 116),(R (R Z5869 u120 120) u124 124),(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u108 Z1862 108),Z6979,(R u108 Z1862 108),(R u108 Z1862 108)⟩,(R u121 Z2935 121)⟩,⟨⟨(R u65 Z443 65),(R (R Z4580 u36 36) u124 124),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1224 u8 8),(R Z6160 u71 71),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2148,(R (R Z7140 u71 71) u99 99),Z2148,Z2148⟩,(R u128 Z3200 128)⟩,⟨⟨Z686,(R (R Z4861 u8 8) u36 36),Z686,Z686⟩,⟨(R u27 Z1404 27),Z6608,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2380,Z7439,Z2380,Z2380⟩,Z3566⟩,⟨⟨Z819,Z5176,Z819,Z819⟩,⟨Z1553,Z6829,Z1553,Z1553⟩,⟨(R u116 Z2581 116),Z7689,(R u116 Z2581 116),(R u116 Z2581 116)⟩,Z3816⟩⟩,⟨⟨⟨Z141,Z4296,Z141,Z141⟩,⟨Z1110,Z6020,Z1110,Z1110⟩,⟨(R u101 Z1934 101),Z7010,(R u101 Z1934 101),(R u101 Z1934 101)⟩,(R u57 Z2954 57)⟩,⟨⟨(R u91 Z544 91),(R Z4700 u124 124),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1251 u120 120),Z6318,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u108 Z2203 108),Z7310,(R u108 Z2203 108),(R u108 Z2203 108)⟩,(R u128 Z3300 128)⟩,⟨⟨Z711,Z5058,Z711,Z711⟩,⟨Z1483,Z6725,Z1483,Z1483⟩,⟨Z2430,Z7501,Z2430,Z2430⟩,Z3619⟩,⟨⟨Z896,Z5220,Z896,Z896⟩,⟨(R u91 Z1592 91),Z6858,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R (R u116 Z2696 116) u120 120),(R Z7736 u99 99),(R (R u116 Z2696 116) u120 120),(R (R u116 Z2696 116) u120 120)⟩,Z3863⟩⟩,⟨⟨⟨Z288,(R Z4384 u36 36),Z288,Z288⟩,⟨Z1132,Z6064,Z1132,Z1132⟩,⟨(R u101 Z1986 101),(R Z7072 u71 71),(R u101 Z1986 101),(R u101 Z1986 101)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u108 Z598 108),(R (R Z4765 u8 8) u124 124),(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u74 Z1350 74),Z6450,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R (R u108 Z2275 108) u124 124),(R Z7353 u99 99),(R (R u108 Z2275 108) u124 124),(R (R u108 Z2275 108) u124 124)⟩,Z3380⟩,⟨⟨Z744,(R Z5085 u124 124),Z744,Z744⟩,⟨Z1512,Z6767,Z1512,Z1512⟩,⟨(R u128 (R u108 Z2467 108) 128),Z7526,(R u128 (R u108 Z2467 108) 128),(R u128 (R u108 Z2467 108) 128)⟩,Z3707⟩,⟨⟨(R Z935 u66 66),Z5432,(R Z935 u66 66),(R Z935 u66 66)⟩,⟨Z1644,Z6917,Z1644,Z1644⟩,⟨(R Z2776 u38 38),Z7809,(R Z2776 u38 38),(R Z2776 u38 38)⟩,(R Z3980 u8 8)⟩⟩,⟨⟨⟨Z393,Z4488,Z393,Z393⟩,⟨(R u119 (R u85 Z1178 85) 119),(R Z6124 u71 71),(R u119 (R u85 Z1178 85) 119),(R u119 (R u85 Z1178 85) 119)⟩,⟨(R Z2060 u120 120),(R Z7110 u71 71),(R Z2060 u120 120),(R Z2060 u120 120)⟩,Z3175⟩,⟨⟨(R (R Z643 u5 5) u9 9),(R (R Z4803 u8 8) u36 36),(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u91 Z1385 91),(R Z6534 u99 99),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2345,(R Z7402 u99 99),Z2345,Z2345⟩,Z3463⟩,⟨⟨Z789,Z5132,Z789,Z789⟩,⟨Z1531,Z6790,Z1531,Z1531⟩,⟨(R u57 Z2499 57),Z7638,(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3756⟩,⟨⟨Z1006,Z5601,Z1006,Z1006⟩,⟨Z1759,Z6941,Z1759,Z1759⟩,(R u119 (R Z2858 u117 117) 119),(R Z4044 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4180 u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u85 Z1070 85),(R Z5960 u71 71),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u37 Z1880 37),Z6986,(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u121 Z2941 121)⟩,⟨⟨(R u74 Z498 74),(R Z4608 u120 120),(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1228,Z6250,Z1228,Z1228⟩,⟨(R u108 Z2155 108),(R Z7149 u71 71),(R u108 Z2155 108),(R u108 Z2155 108)⟩,(R (R Z3233 u55 55) u64 64)⟩,⟨⟨(R u74 Z698 74),(R Z4883 u8 8),(R u74 Z698 74),(R u74 Z698 74)⟩,⟨(R u91 Z1425 91),Z6656,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2388,Z7447,Z2388,Z2388⟩,Z3577⟩,⟨⟨Z824,Z5182,Z824,Z824⟩,⟨(R u27 Z1560 27),Z6834,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2587,(R Z7697 u99 99),Z2587,Z2587⟩,Z3828⟩⟩,⟨⟨⟨Z174,Z4316,Z174,Z174⟩,⟨Z1114,Z6040,Z1114,Z1114⟩,⟨(R u101 Z1938 101),Z7024,(R u101 Z1938 101),(R u101 Z1938 101)⟩,(R u121 Z2978 121)⟩,⟨⟨(R u91 Z554 91),(R Z4720 u120 120),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6338,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2254 108),Z7317,(R u108 Z2254 108),(R u108 Z2254 108)⟩,(R u128 (R Z3313 u124 124) 128)⟩,⟨⟨(R u74 Z716 74),Z5064,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨Z1496,(R Z6733 u71 71),Z1496,Z1496⟩,⟨Z2435,Z7506,Z2435,Z2435⟩,Z3644⟩,⟨⟨Z910,(R Z5310 u124 124),Z910,Z910⟩,⟨Z1606,Z6875,Z1606,Z1606⟩,⟨(R u37 Z2706 37),Z7745,(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3873⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4424,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨Z1137,Z6072,Z1137,Z1137⟩,⟨Z2019,(R Z7079 u71 71),Z2019,Z2019⟩,Z3105⟩,⟨⟨(R u108 (R u74 Z604 74) 108),(R Z4772 u8 8),(R u108 (R u74 Z604 74) 108),(R u108 (R u74 Z604 74) 108)⟩,⟨Z1355,Z6462,Z1355,Z1355⟩,⟨(R u101 Z2304 101),Z7359,(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3386⟩,⟨⟨Z754,(R Z5098 u120 120),Z754,Z754⟩,⟨Z1518,Z6771,Z1518,Z1518⟩,⟨(R u128 Z2471 128),(R Z7534 u99 99),(R u128 Z2471 128),(R u128 Z2471 128)⟩,Z3719⟩,⟨⟨(R u91 Z964 91),Z5447,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u128 Z1650 128),(R Z6923 u99 99),(R u128 Z1650 128),(R u128 Z1650 128)⟩,Z2796,(R Z3996 u8 8)⟩⟩,⟨⟨⟨Z397,Z4512,Z397,Z397⟩,⟨(R u119 (R u85 Z1189 85) 119),(R Z6130 u71 71),(R u119 (R u85 Z1189 85) 119),(R u119 (R u85 Z1189 85) 119)⟩,⟨(R u57 Z2067 57),(R (R Z7119 u71 71) u99 99),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R Z3181 u64 64)⟩,⟨⟨(R Z666 u69 69),(R Z4815 u8 8),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1390 91),Z6548,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2353 u38 38),Z7408,(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3472⟩,⟨⟨(R Z798 u8 8),Z5137,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1538,(R Z6797 u99 99),Z1538,Z1538⟩,⟨Z2558,Z7646,Z2558,Z2558⟩,Z3776⟩,⟨⟨(R Z1014 u52 52),(R Z5644 u124 124),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R Z1763 u66 66),Z6949,(R Z1763 u66 66),(R Z1763 u66 66)⟩,(R (R (R Z2884 u52 52) u55 55) u64 64),Z4072⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z38 1) 2),(R Z4216 u36 36),(R u2 (R u1 Z38 1) 2),(R u2 (R u1 Z38 1) 2)⟩,⟨(R (R u85 (R Z1092 u69 69) 85) u117 117),Z5982,(R (R u85 (R Z1092 u69 69) 85) u117 117),(R (R u85 (R Z1092 u69 69) 85) u117 117)⟩,⟨(R u101 Z1890 101),Z6993,(R u101 Z1890 101),(R u101 Z1890 101)⟩,Z2946⟩,⟨⟨(R u74 (R Z507 u66 66) 74),Z4652,(R u74 (R Z507 u66 66) 74),(R u74 (R Z507 u66 66) 74)⟩,⟨Z1233,Z6293,Z1233,Z1233⟩,⟨(R u108 (R u74 Z2159 74) 108),Z7296,(R u108 (R u74 Z2159 74) 108),(R u108 (R u74 Z2159 74) 108)⟩,(R u128 Z3240 128)⟩,⟨⟨(R u74 Z703 74),(R Z4888 u8 8),(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1447,Z6715,Z1447,Z1447⟩,⟨Z2403,(R Z7455 u99 99),Z2403,Z2403⟩,Z3596⟩,⟨⟨Z829,(R Z5190 u124 124),Z829,Z829⟩,⟨(R u27 Z1571 27),Z6842,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u119 (R u116 Z2621 116) 119),Z7706,(R u119 (R u116 Z2621 116) 119),(R u119 (R u116 Z2621 116) 119)⟩,Z3833⟩⟩,⟨⟨⟨(R Z188 u66 66),(R Z4332 u36 36),(R Z188 u66 66),(R Z188 u66 66)⟩,⟨(R u85 Z1124 85),Z6048,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z1957,(R Z7057 u71 71),Z1957,Z1957⟩,(R u121 Z2982 121)⟩,⟨⟨Z560,(R Z4753 u8 8),Z560,Z560⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6362,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2262 108),Z7335,(R u108 Z2262 108),(R u108 Z2262 108)⟩,Z3337⟩,⟨⟨Z725,(R Z5070 u124 124),Z725,Z725⟩,⟨Z1503,(R Z6738 u71 71),Z1503,Z1503⟩,⟨Z2450,(R Z7513 u99 99),Z2450,Z2450⟩,Z3663⟩,⟨⟨Z920,(R Z5349 u124 124),Z920,Z920⟩,⟨(R Z1630 u64 64),(R Z6889 u71 71),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨Z2755,(R Z7770 u99 99),Z2755,Z2755⟩,Z3879⟩⟩,⟨⟨⟨Z320,Z4448,Z320,Z320⟩,⟨Z1141,Z6084,Z1141,Z1141⟩,⟨(R (R Z2035 u8 8) u38 38),(R (R Z7086 u71 71) u99 99),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,(R u57 Z3118 57)⟩,⟨⟨Z608,(R (R Z4781 u8 8) u124 124),Z608,Z608⟩,⟨(R u27 Z1372 27),Z6494,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u101 Z2313 101),(R Z7367 u99 99),(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3433⟩,⟨⟨Z766,Z5109,Z766,Z766⟩,⟨Z1523,Z6779,Z1523,Z1523⟩,⟨(R u128 Z2475 128),Z7543,(R u128 Z2475 128),(R u128 Z2475 128)⟩,Z3743⟩,⟨⟨(R u91 Z977 91),Z5487,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6929,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,(R (R Z2802 u117 117) u120 120),(R (R Z4012 u8 8) u36 36)⟩⟩,⟨⟨⟨(R Z401 u71 71),(R Z4540 u120 120),(R Z401 u71 71),(R Z401 u71 71)⟩,⟨Z1206,(R Z6138 u71 71),Z1206,Z1206⟩,⟨Z2122,(R Z7125 u71 71),Z2122,Z2122⟩,(R u128 Z3186 128)⟩,⟨⟨Z671,(R Z4838 u8 8),Z671,Z671⟩,⟨(R u27 Z1395 27),(R Z6570 u99 99),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2365,Z7426,Z2365,Z2365⟩,Z3510⟩,⟨⟨Z805,Z5159,Z805,Z805⟩,⟨Z1542,Z6803,Z1542,Z1542⟩,⟨(R Z2565 u52 52),(R Z7654 u99 99),(R Z2565 u52 52),(R Z2565 u52 52)⟩,Z3787⟩,⟨⟨(R u116 Z1022 116),Z5661,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R (R Z1791 u3 3) u33 33),Z6954,(R (R Z1791 u3 3) u33 33),(R (R Z1791 u3 3) u33 33)⟩,(R u57 Z2924 57),Z4116⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z45 1) 2),(R Z4276 u36 36),(R u2 (R u1 Z45 1) 2),(R u2 (R u1 Z45 1) 2)⟩,⟨Z1106,Z5998,Z1106,Z1106⟩,⟨(R u101 Z1898 101),(R Z7001 u99 99),(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u57 Z2950 57)⟩,⟨⟨(R u27 Z518 27),(R Z4680 u120 120),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1241,Z6310,Z1241,Z1241⟩,⟨Z2170,Z7301,Z2170,Z2170⟩,(R u119 Z3251 119)⟩,⟨⟨Z707,(R Z4988 u124 124),Z707,Z707⟩,⟨(R Z1473 u21 21),Z6720,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨Z2418,Z7463,Z2418,Z2418⟩,Z3613⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z5214,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u91 Z1585 91),(R Z6850 u99 99),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u116 Z2683 116),Z7720,(R u116 Z2683 116),(R u116 Z2683 116)⟩,Z3859⟩⟩,⟨⟨⟨(R Z193 u66 66),(R Z4356 u120 120),(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u85 Z1128 85),Z6060,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u37 Z1962 37),(R Z7065 u71 71),(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R u74 Z592 74),(R Z4757 u8 8),(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R Z1331 u10 10),Z6378,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R u108 Z2271 108),Z7345,(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3372⟩,⟨⟨Z733,Z5076,Z733,Z733⟩,⟨Z1507,(R Z6743 u71 71),Z1507,Z1507⟩,⟨Z2463,Z7519,Z2463,Z2463⟩,Z3691⟩,⟨⟨(R Z930 u66 66),(R Z5369 u120 120),(R Z930 u66 66),(R Z930 u66 66)⟩,⟨(R u128 Z1636 128),(R Z6893 u71 71),(R u128 Z1636 128),(R u128 Z1636 128)⟩,⟨Z2766,(R Z7784 u99 99),Z2766,Z2766⟩,Z3884⟩⟩,⟨⟨⟨(R (R Z324 u5 5) u8 8),Z4464,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨Z1156,(R Z6112 u71 71),Z1156,Z1156⟩,⟨Z2052,(R Z7092 u71 71),Z2052,Z2052⟩,(R u121 Z3150 121)⟩,⟨⟨Z618,(R (R Z4789 u8 8) u36 36),Z618,Z618⟩,⟨(R u91 Z1381 91),Z6502,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u101 Z2322 101),Z7385,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3443⟩,⟨⟨(R Z775 u71 71),(R Z5123 u120 120),(R Z775 u71 71),(R Z775 u71 71)⟩,⟨Z1527,(R Z6784 u99 99),Z1527,Z1527⟩,⟨(R u128 (R u108 Z2480 108) 128),Z7633,(R u128 (R u108 Z2480 108) 128),(R u128 (R u108 Z2480 108) 128)⟩,Z3749⟩,⟨⟨Z989,Z5587,Z989,Z989⟩,⟨(R u2 Z1732 2),Z6936,(R u2 Z1732 2),(R u2 Z1732 2)⟩,(R (R u119 (R Z2853 u117 117) 119) u120 120),(R Z4028 u8 8)⟩⟩,⟨⟨⟨Z405,(R Z4564 u36 36),Z405,Z405⟩,⟨Z1214,(R Z6150 u71 71),Z1214,Z1214⟩,⟨(R (R Z2143 u10 10) u44 44),(R Z7132 u71 71),(R (R Z2143 u10 10) u44 44),(R (R Z2143 u10 10) u44 44)⟩,(R u128 Z3196 128)⟩,⟨⟨Z679,(R (R Z4855 u8 8) u120 120),Z679,Z679⟩,⟨(R u27 Z1400 27),(R Z6584 u99 99),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2376,Z7434,Z2376,Z2376⟩,Z3546⟩,⟨⟨Z814,Z5165,Z814,Z814⟩,⟨Z1546,Z6821,Z1546,Z1546⟩,⟨Z2577,Z7662,Z2577,Z2577⟩,Z3805⟩,⟨⟨Z1029,Z5736,Z1029,Z1029⟩,⟨(R u116 (R u108 Z1858 108) 116),(R Z6973 u99 99),(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,(R u121 Z2931 121),Z4140⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4164,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u116 Z1035 116),Z5953,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u116 Z1863 116),Z6982,(R u116 Z1863 116),(R u116 Z1863 116)⟩,(R u121 Z2936 121)⟩,⟨⟨(R u65 Z450 65),(R Z4584 u36 36),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1225 u8 8),Z6233,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u74 Z2150 74),(R (R Z7142 u71 71) u99 99),(R u74 Z2150 74),(R u74 Z2150 74)⟩,Z3204⟩,⟨⟨Z687,(R (R (R Z4864 u8 8) u36 36) u120 120),Z687,Z687⟩,⟨(R u91 Z1421 91),Z6610,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2381,Z7441,Z2381,Z2381⟩,Z3569⟩,⟨⟨Z820,Z5177,Z820,Z820⟩,⟨(R u27 Z1554 27),(R Z6830 u99 99),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u116 Z2582 116),Z7691,(R u116 Z2582 116),(R u116 Z2582 116)⟩,Z3817⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u8 8) u36 36),(R Z4300 u120 120),(R (R (R Z166 u3 3) u8 8) u36 36),(R (R (R Z166 u3 3) u8 8) u36 36)⟩,⟨Z1111,(R Z6030 u71 71),Z1111,Z1111⟩,⟨(R u101 Z1935 101),Z7011,(R u101 Z1935 101),(R u101 Z1935 101)⟩,(R u57 Z2955 57)⟩,⟨⟨(R u91 Z546 91),Z4704,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R Z1252 u120 120),Z6320,(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R Z2222 u99 99),(R Z7311 u99 99),(R Z2222 u99 99),(R Z2222 u99 99)⟩,(R u128 Z3306 128)⟩,⟨⟨Z712,Z5059,Z712,Z712⟩,⟨(R u85 Z1487 85),Z6726,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2431,Z7502,Z2431,Z2431⟩,Z3620⟩,⟨⟨Z898,Z5221,Z898,Z898⟩,⟨(R u91 Z1596 91),Z6860,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R (R u116 Z2697 116) u124 124),(R Z7738 u99 99),(R (R u116 Z2697 116) u124 124),(R (R u116 Z2697 116) u124 124)⟩,Z3864⟩⟩,⟨⟨⟨Z289,Z4400,Z289,Z289⟩,⟨Z1133,(R Z6066 u99 99),Z1133,Z1133⟩,⟨(R u119 (R u101 Z1987 101) 119),(R (R Z7073 u71 71) u99 99),(R u119 (R u101 Z1987 101) 119),(R u119 (R u101 Z1987 101) 119)⟩,(R (R (R Z3073 u44 44) u52 52) u64 64)⟩,⟨⟨(R u108 Z600 108),(R Z4767 u8 8),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1351,Z6454,Z1351,Z1351⟩,⟨(R u37 Z2278 37),Z7354,(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3382⟩,⟨⟨Z747,Z5087,Z747,Z747⟩,⟨Z1513,Z6768,Z1513,Z1513⟩,⟨(R u108 Z2468 108),Z7528,(R u108 Z2468 108),(R u108 Z2468 108)⟩,Z3708⟩,⟨⟨(R u27 Z941 27),Z5436,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u128 Z1645 128),Z6918,(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨(R Z2777 u38 38),Z7834,(R Z2777 u38 38),(R Z2777 u38 38)⟩,(R Z3984 u8 8)⟩⟩,⟨⟨⟨Z394,Z4492,Z394,Z394⟩,⟨(R u119 Z1181 119),(R Z6126 u71 71),(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R Z2061 u120 120),(R Z7112 u71 71),(R Z2061 u120 120),(R Z2061 u120 120)⟩,Z3178⟩,⟨⟨Z647,(R Z4806 u8 8),Z647,Z647⟩,⟨(R u91 Z1387 91),Z6538,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2348,Z7403,Z2348,Z2348⟩,Z3465⟩,⟨⟨Z790,(R Z5134 u120 120),Z790,Z790⟩,⟨Z1533,Z6794,Z1533,Z1533⟩,⟨(R u121 Z2516 121),Z7640,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3757⟩,⟨⟨(R Z1011 u52 52),Z5606,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R Z1760 u66 66),Z6943,(R Z1760 u66 66),(R Z1760 u66 66)⟩,Z2875,(R Z4048 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4184,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u85 Z1073 85),Z5972,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u37 Z1885 37),Z6987,(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u121 Z2943 121)⟩,⟨⟨(R u74 Z501 74),Z4632,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1229,Z6254,Z1229,Z1229⟩,⟨(R u108 (R u74 Z2156 74) 108),(R Z7160 u71 71),(R u108 (R u74 Z2156 74) 108),(R u108 (R u74 Z2156 74) 108)⟩,(R (R Z3236 u55 55) u64 64)⟩,⟨⟨Z699,(R (R Z4885 u8 8) u120 120),Z699,Z699⟩,⟨(R u91 Z1426 91),Z6663,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2389,Z7448,Z2389,Z2389⟩,Z3579⟩,⟨⟨Z825,(R Z5183 u120 120),Z825,Z825⟩,⟨(R u27 Z1565 27),Z6836,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2592,(R Z7699 u99 99),Z2592,Z2592⟩,Z3829⟩⟩,⟨⟨⟨Z184,Z4320,Z184,Z184⟩,⟨Z1115,Z6042,Z1115,Z1115⟩,⟨(R u101 Z1939 101),Z7028,(R u101 Z1939 101),(R u101 Z1939 101)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u91 Z555 91),(R Z4724 u124 124),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6340,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2256 108),Z7332,(R u108 Z2256 108),(R u108 Z2256 108)⟩,(R u128 (R Z3314 u120 120) 128)⟩,⟨⟨Z717,Z5065,Z717,Z717⟩,⟨Z1500,(R Z6734 u71 71),Z1500,Z1500⟩,⟨Z2437,Z7507,Z2437,Z2437⟩,Z3645⟩,⟨⟨Z911,(R Z5323 u120 120),Z911,Z911⟩,⟨Z1620,(R Z6885 u71 71),Z1620,Z1620⟩,⟨(R u37 Z2708 37),Z7754,(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3874⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4428,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨Z1138,Z6078,Z1138,Z1138⟩,⟨(R (R Z2032 u36 36) u38 38),(R Z7083 u71 71),(R (R Z2032 u36 36) u38 38),(R (R Z2032 u36 36) u38 38)⟩,(R u57 Z3106 57)⟩,⟨⟨(R u74 Z605 74),(R Z4775 u8 8),(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u27 Z1363 27),Z6470,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u101 Z2307 101),(R Z7362 u99 99),(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3388⟩,⟨⟨Z757,Z5100,Z757,Z757⟩,⟨Z1519,Z6773,Z1519,Z1519⟩,⟨(R u108 Z2472 108),(R Z7536 u99 99),(R u108 Z2472 108),(R u108 Z2472 108)⟩,Z3721⟩,⟨⟨(R u91 Z967 91),Z5452,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u128 Z1651 128),Z6924,(R u128 Z1651 128),(R u128 Z1651 128)⟩,Z2797,(R Z4000 u8 8)⟩⟩,⟨⟨⟨Z398,(R Z4516 u36 36),Z398,Z398⟩,⟨Z1201,(R Z6132 u71 71),Z1201,Z1201⟩,⟨(R u121 Z2093 121),(R Z7120 u71 71),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R Z3182 u64 64)⟩,⟨⟨(R Z668 u69 69),(R (R Z4822 u8 8) u120 120),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1391 91),Z6550,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2354 u38 38),Z7423,(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3473⟩,⟨⟨(R Z799 u8 8),(R Z5138 u36 36),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1539,Z6798,Z1539,Z1539⟩,⟨Z2560,Z7647,Z2560,Z2560⟩,Z3780⟩,⟨⟨(R Z1015 u52 52),(R (R Z5647 u120 120) u124 124),(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R (R Z1786 u33 33) u36 36),(R Z6950 u99 99),(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,(R u57 Z2915 57),(R Z4084 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z39 1) 2),(R Z4240 u120 120),(R u2 (R u1 Z39 1) 2),(R u2 (R u1 Z39 1) 2)⟩,⟨(R (R u85 (R Z1093 u69 69) 85) u117 117),Z5992,(R (R u85 (R Z1093 u69 69) 85) u117 117),(R (R u85 (R Z1093 u69 69) 85) u117 117)⟩,⟨(R u101 Z1891 101),Z6995,(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u74 (R Z509 u66 66) 74),(R Z4660 u120 120),(R u74 (R Z509 u66 66) 74),(R u74 (R Z509 u66 66) 74)⟩,⟨Z1235,Z6302,Z1235,Z1235⟩,⟨Z2160,Z7297,Z2160,Z2160⟩,(R u128 (R u119 Z3245 119) 128)⟩,⟨⟨(R u74 Z704 74),(R (R Z4899 u8 8) u120 120),(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R Z1469 u21 21),Z6716,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2404,(R Z7456 u99 99),Z2404,Z2404⟩,Z3599⟩,⟨⟨(R u65 Z859 65),(R Z5191 u124 124),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u27 Z1572 27),Z6843,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u119 (R u116 Z2627 116) 119),Z7707,(R u119 (R u116 Z2627 116) 119),(R u119 (R u116 Z2627 116) 119)⟩,Z3835⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4336,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨(R u85 Z1125 85),Z6054,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨Z1958,(R Z7058 u71 71),Z1958,Z1958⟩,(R Z2998 u124 124)⟩,⟨⟨Z565,(R Z4754 u8 8),Z565,Z565⟩,⟨Z1307,Z6364,Z1307,Z1307⟩,⟨(R u108 Z2264 108),Z7340,(R u108 Z2264 108),(R u108 Z2264 108)⟩,Z3339⟩,⟨⟨Z726,Z5071,Z726,Z726⟩,⟨Z1504,(R (R Z6739 u71 71) u99 99),Z1504,Z1504⟩,⟨(R (R Z2456 u44 44) u64 64),Z7514,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,Z3670⟩,⟨⟨Z922,Z5350,Z922,Z922⟩,⟨(R Z1631 u64 64),(R Z6890 u71 71),(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨Z2757,(R Z7771 u99 99),Z2757,Z2757⟩,Z3880⟩⟩,⟨⟨⟨(R (R (R Z321 u3 3) u5 5) u8 8),Z4452,(R (R (R Z321 u3 3) u5 5) u8 8),(R (R (R Z321 u3 3) u5 5) u8 8)⟩,⟨Z1147,Z6090,Z1147,Z1147⟩,⟨(R (R (R Z2037 u8 8) u36 36) u38 38),(R Z7087 u71 71),(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R (R Z2037 u8 8) u36 36) u38 38)⟩,(R u121 Z3132 121)⟩,⟨⟨(R u108 Z609 108),(R Z4782 u8 8),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u27 Z1377 27),Z6496,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u101 Z2316 101),Z7371,(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3437⟩,⟨⟨(R Z771 u71 71),(R Z5112 u124 124),(R Z771 u71 71),(R Z771 u71 71)⟩,⟨Z1524,Z6781,Z1524,Z1524⟩,⟨(R u128 Z2477 128),Z7552,(R u128 Z2477 128),(R u128 Z2477 128)⟩,Z3745⟩,⟨⟨(R u91 Z979 91),(R Z5490 u120 120),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6932,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R (R Z2803 u117 117) u120 120),(R Z4016 u8 8)⟩⟩,⟨⟨⟨(R Z402 u71 71),Z4548,(R Z402 u71 71),(R Z402 u71 71)⟩,⟨Z1208,(R Z6140 u71 71),Z1208,Z1208⟩,⟨Z2134,(R (R Z7128 u71 71) u99 99),Z2134,Z2134⟩,(R u128 Z3187 128)⟩,⟨⟨Z673,(R Z4842 u8 8),Z673,Z673⟩,⟨(R u27 Z1397 27),(R Z6572 u99 99),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2371,Z7428,Z2371,Z2371⟩,Z3512⟩,⟨⟨Z806,(R Z5161 u120 120),Z806,Z806⟩,⟨Z1543,Z6818,Z1543,Z1543⟩,⟨(R u116 Z2568 116),(R Z7655 u99 99),(R u116 Z2568 116),(R u116 Z2568 116)⟩,Z3789⟩,⟨⟨(R u116 Z1025 116),(R Z5689 u120 120),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u108 Z1855 108),Z6956,(R u108 Z1855 108),(R u108 Z1855 108)⟩,(R u57 Z2926 57),Z4128⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4280,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1107,Z6000,Z1107,Z1107⟩,⟨(R (R u101 (R Z1904 u69 69) 101) u117 117),(R Z7003 u99 99),(R (R u101 (R Z1904 u69 69) 101) u117 117),(R (R u101 (R Z1904 u69 69) 101) u117 117)⟩,(R u57 Z2951 57)⟩,⟨⟨(R u27 Z522 27),(R Z4684 u124 124),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1244,Z6312,Z1244,Z1244⟩,⟨Z2181,Z7304,Z2181,Z2181⟩,(R u119 Z3257 119)⟩,⟨⟨(R u74 Z708 74),(R Z4999 u124 124),(R u74 Z708 74),(R u74 Z708 74)⟩,⟨(R u85 Z1475 85),Z6721,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2424,Z7465,Z2424,Z2424⟩,Z3614⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z5215,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u91 Z1586 91),(R Z6851 u99 99),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u116 Z2689 116),Z7724,(R u116 Z2689 116),(R u116 Z2689 116)⟩,Z3860⟩⟩,⟨⟨⟨Z247,(R Z4360 u124 124),Z247,Z247⟩,⟨(R u85 Z1129 85),Z6061,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u37 Z1969 37),(R Z7068 u71 71),(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R u74 Z593 74),(R Z4759 u8 8),(R u74 Z593 74),(R u74 Z593 74)⟩,⟨Z1344,Z6380,Z1344,Z1344⟩,⟨(R (R u108 Z2272 108) u124 124),Z7347,(R (R u108 Z2272 108) u124 124),(R (R u108 Z2272 108) u124 124)⟩,Z3373⟩,⟨⟨Z737,Z5079,Z737,Z737⟩,⟨Z1509,(R Z6745 u71 71),Z1509,Z1509⟩,⟨(R u128 Z2464 128),(R Z7522 u99 99),(R u128 Z2464 128),(R u128 Z2464 128)⟩,Z3692⟩,⟨⟨(R Z932 u66 66),(R Z5413 u120 120),(R Z932 u66 66),(R Z932 u66 66)⟩,⟨Z1640,(R Z6895 u71 71),Z1640,Z1640⟩,⟨Z2768,(R Z7788 u99 99),Z2768,Z2768⟩,Z3885⟩⟩,⟨⟨⟨Z390,Z4472,Z390,Z390⟩,⟨(R (R Z1170 u21 21) u55 55),(R Z6114 u71 71),(R (R Z1170 u21 21) u55 55),(R (R Z1170 u21 21) u55 55)⟩,⟨Z2055,(R Z7107 u71 71),Z2055,Z2055⟩,(R Z3155 u117 117)⟩,⟨⟨Z621,(R (R Z4795 u8 8) u120 120),Z621,Z621⟩,⟨(R u91 Z1382 91),Z6504,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2329,Z7399,Z2329,Z2329⟩,Z3446⟩,⟨⟨(R Z776 u71 71),(R Z5124 u124 124),(R Z776 u71 71),(R Z776 u71 71)⟩,⟨Z1528,Z6785,Z1528,Z1528⟩,⟨(R u128 Z2481 128),(R Z7634 u99 99),(R u128 Z2481 128),(R u128 Z2481 128)⟩,Z3750⟩,⟨⟨Z995,Z5591,Z995,Z995⟩,⟨(R (R (R Z1733 u33 33) u36 36) u38 38),(R Z6937 u99 99),(R (R (R Z1733 u33 33) u36 36) u38 38),(R (R (R Z1733 u33 33) u36 36) u38 38)⟩,(R (R u119 (R Z2854 u117 117) 119) u120 120),(R Z4032 u8 8)⟩⟩,⟨⟨⟨(R u74 (R u65 Z434 65) 74),(R Z4568 u36 36),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1216,(R Z6157 u71 71),Z1216,Z1216⟩,⟨(R u108 Z2144 108),(R Z7134 u71 71),(R u108 Z2144 108),(R u108 Z2144 108)⟩,(R u128 Z3197 128)⟩,⟨⟨Z680,(R (R Z4856 u8 8) u124 124),Z680,Z680⟩,⟨(R u27 Z1401 27),(R Z6590 u99 99),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2377,(R Z7435 u99 99),Z2377,Z2377⟩,Z3550⟩,⟨⟨Z815,Z5171,Z815,Z815⟩,⟨Z1549,Z6823,Z1549,Z1549⟩,⟨(R u116 Z2578 116),Z7664,(R u116 Z2578 116),(R u116 Z2578 116)⟩,Z3810⟩,⟨⟨(R u116 Z1030 116),(R (R Z5847 u120 120) u124 124),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u108 Z1859 108),Z6974,(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R u121 Z2932 121),Z4144⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z4168,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1036,Z5955,Z1036,Z1036⟩,⟨(R u116 (R u108 Z1864 108) 116),(R Z6983 u99 99),(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,(R u121 Z2939 121)⟩,⟨⟨(R u74 Z488 74),(R Z4588 u36 36),(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R Z1226 u8 8),Z6235,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R u74 Z2152 74),(R Z7146 u71 71),(R u74 Z2152 74),(R u74 Z2152 74)⟩,Z3209⟩,⟨⟨Z691,(R (R (R Z4865 u8 8) u36 36) u124 124),Z691,Z691⟩,⟨(R u91 Z1422 91),Z6612,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2382,(R Z7444 u99 99),Z2382,Z2382⟩,Z3570⟩,⟨⟨Z822,(R Z5180 u124 124),Z822,Z822⟩,⟨(R u27 Z1558 27),Z6831,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u116 Z2583 116),Z7692,(R u116 Z2583 116),(R u116 Z2583 116)⟩,Z3823⟩⟩,⟨⟨⟨Z172,(R Z4304 u124 124),Z172,Z172⟩,⟨Z1112,(R Z6032 u71 71),Z1112,Z1112⟩,⟨(R u101 Z1936 101),Z7013,(R u101 Z1936 101),(R u101 Z1936 101)⟩,(R u57 Z2956 57)⟩,⟨⟨(R u91 Z548 91),(R (R Z4712 u120 120) u124 124),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R Z1253 u120 120),Z6328,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R u108 Z2251 108),Z7312,(R u108 Z2251 108),(R u108 Z2251 108)⟩,(R u128 (R (R Z3311 u120 120) u124 124) 128)⟩,⟨⟨(R u74 Z714 74),Z5061,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u85 Z1488 85),Z6728,(R u85 Z1488 85),(R u85 Z1488 85)⟩,⟨Z2432,(R Z7503 u99 99),Z2432,Z2432⟩,Z3633⟩,⟨⟨Z901,(R Z5244 u124 124),Z901,Z901⟩,⟨(R u91 Z1597 91),Z6869,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R (R (R u116 Z2698 116) u120 120) u124 124),Z7742,(R (R (R u116 Z2698 116) u120 120) u124 124),(R (R (R u116 Z2698 116) u120 120) u124 124)⟩,Z3866⟩⟩,⟨⟨⟨Z293,(R Z4408 u120 120),Z293,Z293⟩,⟨Z1134,(R Z6068 u99 99),Z1134,Z1134⟩,⟨(R u119 (R u101 Z1998 101) 119),(R Z7074 u71 71),(R u119 (R u101 Z1998 101) 119),(R u119 (R u101 Z1998 101) 119)⟩,(R (R Z3076 u44 44) u52 52)⟩,⟨⟨(R u74 Z602 74),(R Z4769 u8 8),(R u74 Z602 74),(R u74 Z602 74)⟩,⟨(R u74 Z1352 74),Z6456,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u37 Z2285 37),Z7356,(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3384⟩,⟨⟨Z751,Z5091,Z751,Z751⟩,⟨Z1515,Z6769,Z1515,Z1515⟩,⟨(R u128 Z2469 128),(R Z7531 u99 99),(R u128 Z2469 128),(R u128 Z2469 128)⟩,Z3716⟩,⟨⟨(R u27 Z945 27),Z5441,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u128 Z1647 128),Z6921,(R u128 Z1647 128),(R u128 Z1647 128)⟩,(R Z2778 u38 38),(R Z3988 u8 8)⟩⟩,⟨⟨⟨Z395,Z4496,Z395,Z395⟩,⟨(R u119 Z1183 119),(R Z6128 u71 71),(R u119 Z1183 119),(R u119 Z1183 119)⟩,⟨(R Z2062 u120 120),(R Z7115 u71 71),(R Z2062 u120 120),(R Z2062 u120 120)⟩,(R Z3179 u64 64)⟩,⟨⟨Z660,(R (R Z4809 u8 8) u120 120),Z660,Z660⟩,⟨(R u91 Z1388 91),Z6539,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2350 u38 38),Z7405,(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3469⟩,⟨⟨Z793,(R Z5135 u124 124),Z793,Z793⟩,⟨Z1536,Z6795,Z1536,Z1536⟩,⟨(R Z2537 u117 117),(R Z7643 u99 99),(R Z2537 u117 117),(R Z2537 u117 117)⟩,Z3762⟩,⟨⟨(R Z1012 u52 52),(R Z5634 u120 120),(R Z1012 u52 52),(R Z1012 u52 52)⟩,⟨(R Z1761 u66 66),Z6947,(R Z1761 u66 66),(R Z1761 u66 66)⟩,(R (R (R Z2880 u52 52) u55 55) u64 64),Z4052⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z4196,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z5973,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),Z6989,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38)⟩,(R u121 Z2944 121)⟩,⟨⟨(R u74 Z504 74),(R Z4636 u120 120),(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1230,Z6256,Z1230,Z1230⟩,⟨(R u108 Z2157 108),Z7293,(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R Z3237 u55 55)⟩,⟨⟨Z701,(R (R Z4886 u8 8) u124 124),Z701,Z701⟩,⟨(R u91 Z1428 91),Z6680,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2392,Z7450,Z2392,Z2392⟩,Z3589⟩,⟨⟨Z826,(R (R Z5187 u120 120) u124 124),Z826,Z826⟩,⟨(R u27 Z1566 27),(R Z6839 u99 99),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2594,(R Z7700 u99 99),Z2594,Z2594⟩,Z3830⟩⟩,⟨⟨⟨Z185,Z4324,Z185,Z185⟩,⟨(R u85 Z1122 85),Z6044,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u101 Z1940 101),(R Z7053 u71 71),(R u101 Z1940 101),(R u101 Z1940 101)⟩,(R u121 Z2980 121)⟩,⟨⟨(R u91 Z557 91),(R Z4751 u8 8),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6354,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2258 108),Z7333,(R u108 Z2258 108),(R u108 Z2258 108)⟩,(R u128 (R (R Z3315 u120 120) u124 124) 128)⟩,⟨⟨Z721,Z5066,Z721,Z721⟩,⟨Z1501,(R Z6736 u71 71),Z1501,Z1501⟩,⟨Z2439,Z7509,Z2439,Z2439⟩,Z3649⟩,⟨⟨Z913,Z5340,Z913,Z913⟩,⟨(R Z1628 u64 64),(R Z6886 u71 71),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R (R Z2722 u21 21) u55 55),Z7756,(R (R Z2722 u21 21) u55 55),(R (R Z2722 u21 21) u55 55)⟩,Z3875⟩⟩,⟨⟨⟨(R Z297 u69 69),(R Z4432 u36 36),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1139,Z6080,Z1139,Z1139⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R Z7084 u71 71),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,(R u57 Z3110 57)⟩,⟨⟨(R u108 (R u74 Z606 74) 108),(R Z4777 u8 8),(R u108 (R u74 Z606 74) 108),(R u108 (R u74 Z606 74) 108)⟩,⟨(R u27 Z1364 27),Z6474,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u101 Z2310 101),(R Z7364 u99 99),(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3390⟩,⟨⟨Z760,Z5106,Z760,Z760⟩,⟨Z1520,Z6774,Z1520,Z1520⟩,⟨(R u128 (R u108 Z2473 108) 128),Z7540,(R u128 (R u108 Z2473 108) 128),(R u128 (R u108 Z2473 108) 128)⟩,Z3722⟩,⟨⟨(R u91 Z971 91),Z5457,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u128 Z1652 128),Z6926,(R u128 Z1652 128),(R u128 Z1652 128)⟩,(R (R Z2800 u117 117) u120 120),(R Z4004 u8 8)⟩⟩,⟨⟨⟨Z399,Z4532,Z399,Z399⟩,⟨Z1202,(R (R Z6134 u71 71) u99 99),Z1202,Z1202⟩,⟨Z2112,(R Z7122 u71 71),Z2112,Z2112⟩,Z3183⟩,⟨⟨(R Z669 u69 69),(R Z4827 u8 8),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1392 91),Z6558,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2355 u38 38),Z7424,(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3475⟩,⟨⟨(R Z801 u8 8),Z5141,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1540,Z6800,Z1540,Z1540⟩,⟨(R Z2562 u52 52),Z7649,(R Z2562 u52 52),(R Z2562 u52 52)⟩,Z3784⟩,⟨⟨Z1018,(R Z5648 u120 120),Z1018,Z1018⟩,⟨(R (R (R Z1787 u3 3) u33 33) u36 36),Z6951,(R (R (R Z1787 u3 3) u33 33) u36 36),(R (R (R Z1787 u3 3) u33 33) u36 36)⟩,(R u57 Z2917 57),Z4100⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z41 1) 2),Z4256,(R u2 (R u1 Z41 1) 2),(R u2 (R u1 Z41 1) 2)⟩,⟨(R (R u85 (R Z1094 u69 69) 85) u117 117),(R Z5994 u99 99),(R (R u85 (R Z1094 u69 69) 85) u117 117),(R (R u85 (R Z1094 u69 69) 85) u117 117)⟩,⟨(R u101 Z1894 101),Z6996,(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u57 Z2948 57)⟩,⟨⟨(R u74 (R Z510 u66 66) 74),Z4668,(R u74 (R Z510 u66 66) 74),(R u74 (R Z510 u66 66) 74)⟩,⟨Z1238,Z6304,Z1238,Z1238⟩,⟨(R u74 Z2161 74),(R Z7298 u99 99),(R u74 Z2161 74),(R u74 Z2161 74)⟩,(R u128 (R u119 Z3246 119) 128)⟩,⟨⟨Z705,(R Z4917 u120 120),Z705,Z705⟩,⟨Z1470,Z6717,Z1470,Z1470⟩,⟨Z2406,(R Z7458 u99 99),Z2406,Z2406⟩,Z3602⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z5192,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u91 Z1580 91),Z6845,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u116 Z2676 116),Z7709,(R u116 Z2676 116),(R u116 Z2676 116)⟩,Z3854⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4348,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨(R u85 Z1126 85),Z6056,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u37 Z1959 37),(R (R Z7059 u71 71) u99 99),(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R (R Z588 u10 10) u44 44),(R Z4755 u8 8),(R (R Z588 u10 10) u44 44),(R (R Z588 u10 10) u44 44)⟩,⟨Z1329,(R Z6366 u99 99),Z1329,Z1329⟩,⟨(R u108 Z2267 108),Z7343,(R u108 Z2267 108),(R u108 Z2267 108)⟩,Z3341⟩,⟨⟨Z728,Z5072,Z728,Z728⟩,⟨Z1505,(R Z6740 u71 71),Z1505,Z1505⟩,⟨(R (R Z2461 u44 44) u64 64),Z7516,(R (R Z2461 u44 44) u64 64),(R (R Z2461 u44 44) u64 64)⟩,Z3689⟩,⟨⟨Z924,(R Z5359 u120 120),Z924,Z924⟩,⟨(R Z1632 u64 64),(R Z6891 u71 71),(R Z1632 u64 64),(R Z1632 u64 64)⟩,⟨Z2762,(R Z7773 u99 99),Z2762,Z2762⟩,Z3881⟩⟩,⟨⟨⟨(R (R (R Z322 u3 3) u5 5) u8 8),(R Z4456 u120 120),(R (R (R Z322 u3 3) u5 5) u8 8),(R (R (R Z322 u3 3) u5 5) u8 8)⟩,⟨Z1148,Z6092,Z1148,Z1148⟩,⟨Z2046,(R Z7089 u71 71),Z2046,Z2046⟩,(R u121 Z3138 121)⟩,⟨⟨(R u108 Z610 108),(R Z4785 u8 8),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u91 Z1378 91),(R Z6498 u99 99),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u101 Z2317 101),Z7372,(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3439⟩,⟨⟨(R Z772 u71 71),Z5114,(R Z772 u71 71),(R Z772 u71 71)⟩,⟨Z1525,Z6782,Z1525,Z1525⟩,⟨(R u128 (R u108 Z2478 108) 128),Z7554,(R u128 (R u108 Z2478 108) 128),(R u128 (R u108 Z2478 108) 128)⟩,Z3746⟩,⟨⟨(R u91 Z980 91),Z5492,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6934,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R Z2804 u117 117),(R Z4020 u8 8)⟩⟩,⟨⟨⟨(R Z403 u71 71),(R Z4556 u36 36),(R Z403 u71 71),(R Z403 u71 71)⟩,⟨Z1210,(R Z6146 u71 71),Z1210,Z1210⟩,⟨(R (R Z2140 u10 10) u44 44),(R Z7129 u71 71),(R (R Z2140 u10 10) u44 44),(R (R Z2140 u10 10) u44 44)⟩,(R u128 Z3188 128)⟩,⟨⟨Z674,(R Z4852 u8 8),Z674,Z674⟩,⟨(R u27 Z1398 27),(R Z6580 u99 99),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2374,Z7429,Z2374,Z2374⟩,Z3543⟩,⟨⟨Z811,(R Z5162 u124 124),Z811,Z811⟩,⟨Z1544,Z6819,Z1544,Z1544⟩,⟨(R u116 Z2570 116),(R Z7657 u99 99),(R u116 Z2570 116),(R u116 Z2570 116)⟩,Z3791⟩,⟨⟨Z1027,Z5691,Z1027,Z1027⟩,⟨(R u116 Z1856 116),Z6971,(R u116 Z1856 116),(R u116 Z1856 116)⟩,(R u57 Z2929 57),Z4132⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4288,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1108,Z6008,Z1108,Z1108⟩,⟨(R u101 Z1932 101),(R Z7004 u99 99),(R u101 Z1932 101),(R u101 Z1932 101)⟩,(R u57 Z2952 57)⟩,⟨⟨(R u27 Z531 27),Z4688,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R Z1249 u120 120),(R Z6314 u99 99),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R Z2193 u44 44),Z7308,(R Z2193 u44 44),(R Z2193 u44 44)⟩,(R u128 Z3293 128)⟩,⟨⟨(R u74 Z709 74),(R Z5054 u124 124),(R u74 Z709 74),(R u74 Z709 74)⟩,⟨(R u85 Z1481 85),(R Z6722 u99 99),(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2427,Z7476,Z2427,Z2427⟩,Z3615⟩,⟨⟨Z883,Z5216,Z883,Z883⟩,⟨(R u91 Z1590 91),(R Z6853 u99 99),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R (R (R u116 Z2694 116) u120 120) u124 124),(R Z7733 u99 99),(R (R (R u116 Z2694 116) u120 120) u124 124),(R (R (R u116 Z2694 116) u120 120) u124 124)⟩,Z3861⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z4364,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u85 Z1130 85),Z6062,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u37 Z1971 37),(R Z7070 u71 71),(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u108 (R u74 Z595 74) 108),(R Z4761 u8 8),(R u108 (R u74 Z595 74) 108),(R u108 (R u74 Z595 74) 108)⟩,⟨(R u74 Z1345 74),Z6390,(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R (R u108 Z2273 108) u124 124),Z7348,(R (R u108 Z2273 108) u124 124),(R (R u108 Z2273 108) u124 124)⟩,Z3376⟩,⟨⟨Z739,Z5081,Z739,Z739⟩,⟨Z1510,Z6764,Z1510,Z1510⟩,⟨Z2465,Z7523,Z2465,Z2465⟩,Z3694⟩,⟨⟨(R Z933 u66 66),(R Z5415 u124 124),(R Z933 u66 66),(R Z933 u66 66)⟩,⟨(R u128 Z1641 128),(R Z6896 u71 71),(R u128 Z1641 128),(R u128 Z1641 128)⟩,⟨Z2771,Z7803,Z2771,Z2771⟩,Z3886⟩⟩,⟨⟨⟨Z391,(R Z4476 u36 36),Z391,Z391⟩,⟨(R u85 Z1175 85),(R Z6116 u71 71),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R Z2058 u120 120),(R Z7108 u71 71),(R Z2058 u120 120),(R Z2058 u120 120)⟩,Z3158⟩,⟨⟨(R (R Z640 u5 5) u9 9),(R Z4801 u8 8),(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u91 Z1383 91),Z6510,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2341,Z7400,Z2341,Z2341⟩,Z3449⟩,⟨⟨Z777,Z5125,Z777,Z777⟩,⟨Z1529,Z6787,Z1529,Z1529⟩,⟨(R u57 Z2490 57),Z7635,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3752⟩,⟨⟨Z1000,(R Z5595 u124 124),Z1000,Z1000⟩,⟨Z1752,Z6938,Z1752,Z1752⟩,(R (R u119 (R Z2855 u117 117) 119) u120 120),(R (R Z4036 u8 8) u120 120)⟩⟩,⟨⟨⟨(R u74 (R u65 Z437 65) 74),(R Z4572 u36 36),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1219,(R Z6158 u71 71),Z1219,Z1219⟩,⟨(R u108 Z2145 108),(R (R Z7137 u71 71) u99 99),(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R u128 Z3198 128)⟩,⟨⟨Z681,(R Z4857 u8 8),Z681,Z681⟩,⟨(R u27 Z1402 27),(R Z6592 u99 99),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2378,Z7436,Z2378,Z2378⟩,Z3551⟩,⟨⟨Z817,(R Z5174 u120 120),Z817,Z817⟩,⟨Z1550,Z6824,Z1550,Z1550⟩,⟨(R u116 Z2579 116),Z7673,(R u116 Z2579 116),(R u116 Z2579 116)⟩,Z3811⟩,⟨⟨(R u116 Z1031 116),(R Z5848 u120 120),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u116 Z1860 116),Z6976,(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R u121 Z2933 121),Z4148⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),(R Z4176 u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u85 Z1069 85),Z5956,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R u37 Z1879 37),Z6984,(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u121 Z2940 121)⟩,⟨⟨(R u74 Z497 74),Z4604,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R Z1227 u8 8),Z6246,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u108 Z2154 108),(R Z7147 u71 71),(R u108 Z2154 108),(R u108 Z2154 108)⟩,Z3211⟩,⟨⟨(R Z694 u10 10),(R (R Z4879 u8 8) u120 120),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u91 Z1423 91),Z6618,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2386,Z7445,Z2386,Z2386⟩,Z3572⟩,⟨⟨Z823,Z5181,Z823,Z823⟩,⟨(R u27 Z1559 27),Z6833,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2586,Z7694,Z2586,Z2586⟩,Z3827⟩⟩,⟨⟨⟨Z173,Z4308,Z173,Z173⟩,⟨Z1113,Z6038,Z1113,Z1113⟩,⟨(R u101 Z1937 101),Z7022,(R u101 Z1937 101),(R u101 Z1937 101)⟩,(R u121 Z2977 121)⟩,⟨⟨(R u91 Z550 91),(R Z4716 u120 120),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6332,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2253 108),Z7315,(R u108 Z2253 108),(R u108 Z2253 108)⟩,(R u128 (R (R Z3312 u120 120) u124 124) 128)⟩,⟨⟨(R u74 Z715 74),Z5062,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u85 Z1493 85),(R Z6732 u71 71),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2433,Z7504,Z2433,Z2433⟩,Z3642⟩,⟨⟨(R Z905 u17 17),(R Z5294 u120 120),(R Z905 u17 17),(R Z905 u17 17)⟩,⟨(R u91 Z1598 91),Z6871,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R (R (R u116 Z2699 116) u120 120) u124 124),Z7743,(R (R (R u116 Z2699 116) u120 120) u124 124),(R (R (R u116 Z2699 116) u120 120) u124 124)⟩,Z3868⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4416,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨Z1135,Z6070,Z1135,Z1135⟩,⟨Z2011,(R Z7076 u71 71),Z2011,Z2011⟩,(R (R (R Z3077 u44 44) u52 52) u64 64)⟩,⟨⟨(R u74 Z603 74),(R Z4771 u8 8),(R u74 Z603 74),(R u74 Z603 74)⟩,⟨(R u74 Z1353 74),(R Z6460 u99 99),(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u37 Z2291 37),Z7357,(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3385⟩,⟨⟨Z753,Z5095,Z753,Z753⟩,⟨Z1516,(R Z6770 u99 99),Z1516,Z1516⟩,⟨Z2470,(R Z7533 u99 99),Z2470,Z2470⟩,Z3718⟩,⟨⟨(R u27 Z954 27),Z5443,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u128 Z1648 128),Z6922,(R u128 Z1648 128),(R u128 Z1648 128)⟩,(R Z2779 u38 38),(R Z3992 u8 8)⟩⟩,⟨⟨⟨Z396,(R Z4500 u120 120),Z396,Z396⟩,⟨(R u119 (R u85 Z1187 85) 119),(R Z6129 u71 71),(R u119 (R u85 Z1187 85) 119),(R u119 (R u85 Z1187 85) 119)⟩,⟨(R Z2063 u120 120),(R Z7118 u71 71),(R Z2063 u120 120),(R Z2063 u120 120)⟩,(R Z3180 u64 64)⟩,⟨⟨(R Z665 u69 69),(R Z4811 u8 8),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1389 91),Z6540,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2351 u38 38),Z7406,(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3470⟩,⟨⟨Z796,Z5136,Z796,Z796⟩,⟨Z1537,Z6796,Z1537,Z1537⟩,⟨Z2541,Z7644,Z2541,Z2541⟩,Z3763⟩,⟨⟨(R Z1013 u52 52),Z5636,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R Z1762 u66 66),Z6948,(R Z1762 u66 66),(R Z1762 u66 66)⟩,(R (R (R Z2881 u52 52) u55 55) u64 64),Z4064⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z36 1) 2),Z4208,(R u2 (R u1 Z36 1) 2),(R u2 (R u1 Z36 1) 2)⟩,⟨(R (R u85 (R Z1091 u69 69) 85) u117 117),Z5976,(R (R u85 (R Z1091 u69 69) 85) u117 117),(R (R u85 (R Z1091 u69 69) 85) u117 117)⟩,⟨(R u101 Z1889 101),(R Z6992 u99 99),(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R u121 Z2945 121)⟩,⟨⟨(R u74 (R Z506 u66 66) 74),Z4644,(R u74 (R Z506 u66 66) 74),(R u74 (R Z506 u66 66) 74)⟩,⟨Z1232,Z6264,Z1232,Z1232⟩,⟨(R u108 (R u74 Z2158 74) 108),Z7295,(R u108 (R u74 Z2158 74) 108),(R u108 (R u74 Z2158 74) 108)⟩,(R u128 (R u119 Z3239 119) 128)⟩,⟨⟨(R u74 Z702 74),(R Z4887 u8 8),(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R Z1446 u124 124),(R Z6713 u71 71),(R Z1446 u124 124),(R Z1446 u124 124)⟩,⟨Z2401,(R Z7453 u99 99),Z2401,Z2401⟩,Z3595⟩,⟨⟨Z828,(R Z5189 u120 120),Z828,Z828⟩,⟨(R u27 Z1570 27),Z6840,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R (R Z2616 u52 52) u55 55),(R Z7702 u99 99),(R (R Z2616 u52 52) u55 55),(R (R Z2616 u52 52) u55 55)⟩,Z3831⟩⟩,⟨⟨⟨Z186,Z4328,Z186,Z186⟩,⟨(R u85 Z1123 85),Z6046,(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R u101 Z1941 101),(R Z7054 u71 71),(R u101 Z1941 101),(R u101 Z1941 101)⟩,(R u121 Z2981 121)⟩,⟨⟨(R u91 Z558 91),(R Z4752 u8 8),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6358,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2260 108),(R Z7334 u99 99),(R u108 Z2260 108),(R u108 Z2260 108)⟩,(R u128 (R (R Z3316 u120 120) u124 124) 128)⟩,⟨⟨Z724,(R Z5069 u120 120),Z724,Z724⟩,⟨Z1502,(R Z6737 u71 71),Z1502,Z1502⟩,⟨Z2444,Z7512,Z2444,Z2444⟩,Z3661⟩,⟨⟨Z914,(R Z5348 u120 120),Z914,Z914⟩,⟨(R Z1629 u64 64),(R Z6887 u71 71),(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨Z2753,Z7760,Z2753,Z2753⟩,Z3876⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4444,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨Z1140,Z6082,Z1140,Z1140⟩,⟨(R (R (R Z2034 u8 8) u36 36) u38 38),(R Z7085 u71 71),(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R (R Z2034 u8 8) u36 36) u38 38)⟩,(R u57 Z3112 57)⟩,⟨⟨(R u108 (R u74 Z607 74) 108),(R (R Z4780 u8 8) u120 120),(R u108 (R u74 Z607 74) 108),(R u108 (R u74 Z607 74) 108)⟩,⟨(R u27 Z1371 27),Z6482,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u101 Z2311 101),(R Z7365 u99 99),(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3432⟩,⟨⟨Z763,Z5107,Z763,Z763⟩,⟨Z1522,Z6776,Z1522,Z1522⟩,⟨(R u108 Z2474 108),Z7541,(R u108 Z2474 108),(R u108 Z2474 108)⟩,Z3742⟩,⟨⟨(R u91 Z973 91),Z5462,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1653,Z6927,Z1653,Z1653⟩,(R (R Z2801 u117 117) u120 120),(R Z4008 u8 8)⟩⟩,⟨⟨⟨(R Z400 u71 71),Z4536,(R Z400 u71 71),(R Z400 u71 71)⟩,⟨Z1205,(R (R Z6136 u71 71) u99 99),Z1205,Z1205⟩,⟨Z2117,(R Z7123 u71 71),Z2117,Z2117⟩,(R Z3184 u64 64)⟩,⟨⟨(R Z670 u69 69),(R Z4831 u8 8),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1393 91),Z6560,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2361,(R Z7425 u99 99),Z2361,Z2361⟩,Z3489⟩,⟨⟨(R Z803 u8 8),Z5158,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1541,Z6801,Z1541,Z1541⟩,⟨(R Z2563 u52 52),(R Z7652 u99 99),(R Z2563 u52 52),(R Z2563 u52 52)⟩,Z3786⟩,⟨⟨(R u116 Z1019 116),Z5656,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u36 36),Z6953,(R (R (R Z1788 u3 3) u33 33) u36 36),(R (R (R Z1788 u3 3) u33 33) u36 36)⟩,(R u57 Z2923 57),(R Z4108 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z42 1) 2),Z4264,(R u2 (R u1 Z42 1) 2),(R u2 (R u1 Z42 1) 2)⟩,⟨Z1095,(R Z5996 u99 99),Z1095,Z1095⟩,⟨(R u101 Z1895 101),Z6998,(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u57 Z2949 57)⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z4676,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨Z1239,Z6308,Z1239,Z1239⟩,⟨(R u74 Z2163 74),Z7299,(R u74 Z2163 74),(R u74 Z2163 74)⟩,(R u128 Z3247 128)⟩,⟨⟨Z706,(R Z4934 u124 124),Z706,Z706⟩,⟨(R Z1472 u21 21),Z6719,(R Z1472 u21 21),(R Z1472 u21 21)⟩,⟨Z2415,Z7462,Z2415,Z2415⟩,Z3603⟩,⟨⟨(R u65 Z866 65),(R Z5204 u120 120),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u91 Z1584 91),(R Z6848 u99 99),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u116 Z2677 116),Z7718,(R u116 Z2677 116),(R u116 Z2677 116)⟩,Z3858⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4352,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R u85 Z1127 85),Z6058,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u37 Z1960 37),(R Z7060 u71 71),(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R (R Z589 u10 10) u44 44),(R Z4756 u8 8),(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨(R Z1330 u10 10),Z6372,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R (R u108 Z2270 108) u124 124),(R Z7344 u99 99),(R (R u108 Z2270 108) u124 124),(R (R u108 Z2270 108) u124 124)⟩,Z3353⟩,⟨⟨Z729,Z5074,Z729,Z729⟩,⟨Z1506,(R Z6742 u71 71),Z1506,Z1506⟩,⟨(R u108 Z2462 108),Z7517,(R u108 Z2462 108),(R u108 Z2462 108)⟩,Z3690⟩,⟨⟨Z927,(R Z5360 u124 124),Z927,Z927⟩,⟨Z1634,(R (R Z6892 u71 71) u99 99),Z1634,Z1634⟩,⟨Z2764,(R Z7782 u99 99),Z2764,Z2764⟩,Z3883⟩⟩,⟨⟨⟨(R (R (R Z323 u3 3) u5 5) u8 8),(R Z4460 u124 124),(R (R (R Z323 u3 3) u5 5) u8 8),(R (R (R Z323 u3 3) u5 5) u8 8)⟩,⟨Z1154,(R Z6110 u71 71),Z1154,Z1154⟩,⟨Z2050,(R Z7090 u71 71),Z2050,Z2050⟩,(R u121 Z3144 121)⟩,⟨⟨(R u108 Z611 108),(R Z4788 u8 8),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u91 Z1379 91),(R Z6500 u99 99),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u101 Z2320 101),Z7374,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3441⟩,⟨⟨(R Z774 u71 71),Z5120,(R Z774 u71 71),(R Z774 u71 71)⟩,⟨Z1526,Z6783,Z1526,Z1526⟩,⟨(R u108 Z2479 108),Z7558,(R u108 Z2479 108),(R u108 Z2479 108)⟩,Z3747⟩,⟨⟨Z985,(R Z5504 u120 120),Z985,Z985⟩,⟨Z1712,Z6935,Z1712,Z1712⟩,(R u119 Z2850 119),(R Z4024 u8 8)⟩⟩,⟨⟨⟨(R Z404 u71 71),(R Z4560 u36 36),(R Z404 u71 71),(R Z404 u71 71)⟩,⟨Z1212,(R Z6148 u71 71),Z1212,Z1212⟩,⟨(R (R Z2141 u10 10) u44 44),(R Z7131 u71 71),(R (R Z2141 u10 10) u44 44),(R (R Z2141 u10 10) u44 44)⟩,(R u128 Z3195 128)⟩,⟨⟨Z675,(R Z4853 u8 8),Z675,Z675⟩,⟨(R u27 Z1399 27),(R Z6582 u99 99),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2375,Z7431,Z2375,Z2375⟩,Z3545⟩,⟨⟨Z812,Z5164,Z812,Z812⟩,⟨Z1545,(R Z6820 u99 99),Z1545,Z1545⟩,⟨(R u116 Z2571 116),Z7661,(R u116 Z2571 116),(R u116 Z2571 116)⟩,Z3792⟩,⟨⟨(R u116 Z1028 116),(R Z5705 u124 124),(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1857,Z6972,Z1857,Z1857⟩,(R u121 Z2930 121),Z4136⟩⟩⟩,⟨⟨⟨⟨(R (R Z139 u71 71) u99 99),Z4292,(R (R Z139 u71 71) u99 99),(R (R Z139 u71 71) u99 99)⟩,⟨Z1109,Z6018,Z1109,Z1109⟩,⟨(R u101 Z1933 101),(R Z7006 u99 99),(R u101 Z1933 101),(R u101 Z1933 101)⟩,(R u57 Z2953 57)⟩,⟨⟨(R u91 Z541 91),(R Z4696 u120 120),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R Z1250 u120 120),(R Z6316 u99 99),(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨(R u108 Z2197 108),Z7309,(R u108 Z2197 108),(R u108 Z2197 108)⟩,(R u128 Z3294 128)⟩,⟨⟨(R u74 Z710 74),Z5057,(R u74 Z710 74),(R u74 Z710 74)⟩,⟨(R u85 Z1482 85),Z6723,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2429,Z7480,Z2429,Z2429⟩,Z3616⟩,⟨⟨Z894,(R Z5218 u120 120),Z894,Z894⟩,⟨(R u91 Z1591 91),Z6857,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R (R (R u116 Z2695 116) u120 120) u124 124),(R Z7735 u99 99),(R (R (R u116 Z2695 116) u120 120) u124 124),(R (R (R u116 Z2695 116) u120 120) u124 124)⟩,Z3862⟩⟩,⟨⟨⟨Z287,Z4380,Z287,Z287⟩,⟨(R u85 Z1131 85),Z6063,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u37 Z1973 37),(R Z7071 u71 71),(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z596,(R (R Z4764 u8 8) u120 120),Z596,Z596⟩,⟨(R u74 Z1347 74),Z6392,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R (R u108 Z2274 108) u124 124),Z7350,(R (R u108 Z2274 108) u124 124),(R (R u108 Z2274 108) u124 124)⟩,Z3378⟩,⟨⟨Z742,(R Z5084 u120 120),Z742,Z742⟩,⟨Z1511,Z6765,Z1511,Z1511⟩,⟨(R u108 Z2466 108),Z7525,(R u108 Z2466 108),(R u108 Z2466 108)⟩,Z3696⟩,⟨⟨(R Z934 u66 66),Z5431,(R Z934 u66 66),(R Z934 u66 66)⟩,⟨(R u128 Z1642 128),(R Z6898 u71 71),(R u128 Z1642 128),(R u128 Z1642 128)⟩,⟨(R Z2774 u38 38),Z7805,(R Z2774 u38 38),(R Z2774 u38 38)⟩,(R Z3976 u8 8)⟩⟩,⟨⟨⟨Z392,Z4484,Z392,Z392⟩,⟨(R u85 Z1176 85),(R Z6122 u71 71),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨Z2059,(R (R Z7109 u71 71) u99 99),Z2059,Z2059⟩,Z3168⟩,⟨⟨(R Z642 u5 5),(R Z4802 u8 8),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u91 Z1384 91),Z6512,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2342,Z7401,Z2342,Z2342⟩,Z3456⟩,⟨⟨Z787,Z5131,Z787,Z787⟩,⟨Z1530,Z6788,Z1530,Z1530⟩,⟨(R u57 Z2493 57),Z7637,(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3754⟩,⟨⟨Z1001,Z5596,Z1001,Z1001⟩,⟨Z1755,Z6940,Z1755,Z1755⟩,(R (R u119 (R Z2856 u117 117) 119) u120 120),(R (R Z4040 u8 8) u124 124)⟩⟩,⟨⟨⟨(R u74 (R u65 Z441 65) 74),(R (R Z4576 u36 36) u120 120),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R Z1222 u8 8),(R Z6159 u71 71),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u108 (R u74 Z2147 74) 108),(R (R Z7139 u71 71) u99 99),(R u108 (R u74 Z2147 74) 108),(R u108 (R u74 Z2147 74) 108)⟩,(R u128 Z3199 128)⟩,⟨⟨Z685,(R (R Z4859 u8 8) u36 36),Z685,Z685⟩,⟨(R u27 Z1403 27),Z6606,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2379,Z7438,Z2379,Z2379⟩,Z3564⟩,⟨⟨Z818,(R Z5175 u124 124),Z818,Z818⟩,⟨Z1552,Z6826,Z1552,Z1552⟩,⟨(R u116 Z2580 116),(R Z7688 u99 99),(R u116 Z2580 116),(R u116 Z2580 116)⟩,Z3814⟩,⟨⟨(R u116 Z1033 116),(R Z5866 u124 124),(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R u116 (R u108 Z1861 108) 116),Z6977,(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,(R u121 Z2934 121),(R Z4152 u36 36)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28340 ok28340)
