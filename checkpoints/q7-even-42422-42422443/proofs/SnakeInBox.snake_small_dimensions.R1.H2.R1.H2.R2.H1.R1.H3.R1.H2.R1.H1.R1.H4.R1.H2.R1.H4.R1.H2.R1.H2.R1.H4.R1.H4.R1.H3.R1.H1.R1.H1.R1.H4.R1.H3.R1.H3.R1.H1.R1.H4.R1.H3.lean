import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1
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
private def s32796 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 878288799225069596) (lf 155655) (lf 155655)) (node (lf 11745419407) (lf 9150395795362336374814) (lf 11745419407) (lf 11745419407)) (node (lf 14832738501) (lf 130853897093200) (lf 14832738501) (lf 14832738501)) (node (lf 140203907735759) (lf 999907977518104646) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 11879456911) (lf 954870335466537012) (lf 11879456911) (lf 11879456911)) (node (lf 1564857) (lf 9298185936127558189114) (lf 1564857) (lf 1564857)) (node (lf 16711950551) (lf 7305793433487435923464) (lf 16711950551) (lf 16711950551)) (lf 1693423836756623416)) (node (node (lf 14832345243) (lf 131956831969382) (lf 14832345243) (lf 14832345243)) (node (lf 4575080794195117834268) (lf 1112519958971924488) (lf 4575080794195117834268) (lf 4575080794195117834268)) (node (lf 140202833862815) (lf 8707863079980758712334) (lf 140202833862815) (lf 140202833862815)) (lf 70926889590881)) (node (node (lf 11745435815) (lf 1035930175722176536) (lf 11745435815) (lf 11745435815)) (node (lf 1597507) (lf 103359462211635) (lf 1597507) (lf 1597507)) (node (lf 16711999689) (lf 990888683635441712) (lf 16711999689) (lf 16711999689)) (lf 3514795))) (node (node (node (lf 873787397950718084) (lf 1144021518205829148) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 106114751783085) (lf 7084360464600666636328) (lf 106114751783085) (lf 106114751783085)) (node (lf 5839167571) (lf 135804451029084) (lf 5839167571) (lf 5839167571)) (node (lf 958563) (lf 999920072146010204) (lf 958563) (lf 958563))) (node (node (lf 954862087519223940) (lf 131954483085370) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 8120639541) (lf 9150621006130030886998) (lf 8120639541) (lf 8120639541)) (node (lf 8255168603) (lf 1071931485487497224) (lf 8255168603) (lf 8255168603)) (lf 16846119099)) (node (node (lf 10551960982613777367054) (lf 1026915282704957484) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 106115557073053) (lf 990869989521514510) (lf 106115557073053) (lf 106115557073053)) (node (lf 1585320401457348688) (lf 7305793443383040573466) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3490073)) (node (node (lf 11879653543) (lf 6420223628153316507676) (lf 11879653543) (lf 11879653543)) (node (lf 7822338331541218279556) (lf 891820490371940420) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1925227) (lf 8707755018878469062716) (lf 1925227) (lf 1925227)) (lf 3424633))) (node (node (node (lf 10134610055) (lf 900827139132686376) (lf 10134610055) (lf 10134610055)) (node (lf 132504104607913) (lf 1080966176693501996) (lf 132504104607913) (lf 132504104607913)) (node (lf 1745107) (lf 639585919246123016) (lf 1745107) (lf 1745107)) (lf 8389599349)) (node (node (lf 1261038683667218440) (lf 1008916280780783688) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 11584834534455804051482) (lf 135802302988339) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 68725987057749) (lf 792711605111881742) (lf 68725987057749) (lf 68725987057749)) (lf 139105067180253)) (node (node (lf 12953313437) (lf 138554572406908) (lf 12953313437) (lf 12953313437)) (node (lf 8523358271) (lf 135800021450778) (lf 8523358271) (lf 8523358271)) (node (lf 6778806341) (lf 8707854079378573721626) (lf 6778806341) (lf 6778806341)) (lf 3359031)) (node (node (lf 1417261) (lf 8412526031313100505116) (lf 1417261) (lf 1417261)) (node (lf 8486466157489704943750) (lf 107764153057348) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 68726792478821) (lf 1071960073998024764) (lf 68726792478821) (lf 68726792478821)) (lf 107212853870620))) (node (node (node (lf 900812294115631238) (lf 1008913530458210348) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 1466531) (lf 8486340042399976734772) (lf 1466531) (lf 1466531)) (node (lf 12618104422856248672326) (lf 6936768480020026228744) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 16443547861)) (node (node (lf 102815008792731) (lf 1026938375871692886) (lf 102815008792731) (lf 102815008792731)) (node (lf 68723839311931) (lf 891811141637423112) (lf 68723839311931) (lf 68723839311931)) (node (lf 9298167940976811344028) (lf 882783600880680974) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 115457101795695841518534718)) (node (node (lf 1368227) (lf 1008893184392282136) (lf 1368227) (lf 1368227)) (node (lf 17114325151) (lf 990888681219186736) (lf 17114325151) (lf 17114325151)) (node (lf 13208400242012121219110) (lf 8781532981377116962864) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3547567)) (node (node (lf 26941189316623) (lf 9298185919634883772444) (lf 26941189316623) (lf 26941189316623)) (node (lf 13490495625) (lf 108860241657907) (lf 13490495625) (lf 13490495625)) (node (lf 8855504637150434525356) (lf 8707863109667572662340) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 16107307075)))) (node (node (node (node (lf 548883) (lf 878304192388087836) (lf 548883) (lf 548883)) (node (lf 16040452239) (lf 8486340030305348829214) (lf 16040452239) (lf 16040452239)) (node (lf 14966972615) (lf 12013535312) (lf 14966972615) (lf 14966972615)) (node (lf 9372026984762366017742) (lf 999920069864292432) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1812127763) (lf 1035935128759353396) (lf 1812127763) (lf 1812127763)) (node (lf 1564851) (lf 9298276008120105762874) (lf 1564851) (lf 1564851)) (node (lf 16711852233) (lf 8707745983091911983112) (lf 16711852233) (lf 16711852233)) (lf 2056315)) (node (node (lf 1548445) (lf 136355549569144) (lf 1548445) (lf 1548445)) (node (lf 106115557187757) (lf 693632411363393550) (lf 106115557187757) (lf 106115557187757)) (node (lf 140202699579551) (lf 1071934785230585870) (lf 140202699579551) (lf 140202699579551)) (lf 581033629485826112)) (node (node (lf 11745419399) (lf 1117015860944044056) (lf 11745419399) (lf 11745419399)) (node (lf 811075) (lf 990895278289027123) (lf 811075) (lf 811075)) (node (lf 16175112361) (lf 1062946277673500720) (lf 16175112361) (lf 16175112361)) (lf 3457381))) (node (node (node (lf 1105927) (lf 963877533244899358) (lf 1105927) (lf 1105927)) (node (lf 97318524493969) (lf 8412553059507934543912) (lf 97318524493969) (lf 97318524493969)) (node (lf 14698586323) (lf 122054381387827) (lf 14698586323) (lf 14698586323)) (node (lf 1007667) (lf 8781713150650979549278) (lf 1007667) (lf 1007667))) (node (node (lf 2080579607) (lf 900827140743299136) (lf 2080579607) (lf 2080579607)) (node (lf 3825541145) (lf 9298276029010826690656) (lf 3825541145) (lf 3825541145)) (node (lf 14967087323) (lf 8781641045777941495816) (lf 14967087323) (lf 14967087323)) (lf 68727732019293)) (node (node (lf 14966579355) (lf 1144008873016803372) (lf 14966579355) (lf 14966579355)) (node (lf 139100905971885) (lf 1062947927880466446) (lf 139100905971885) (lf 139100905971885)) (node (lf 15101321437) (lf 8781532969282489057306) (lf 15101321437) (lf 15101321437)) (lf 3440927)) (node (node (lf 11879653513) (lf 9150341751067296202780) (lf 11879653513) (lf 11879653513)) (node (lf 1630279) (lf 107760126132292) (lf 1630279) (lf 1630279)) (node (lf 7449960547) (lf 999902477678149692) (lf 7449960547) (lf 7449960547)) (lf 3539321))) (node (node (node (lf 13356032135) (lf 1026927928699289640) (lf 13356032135) (lf 13356032135)) (node (lf 8855301943827497320616) (lf 1080973873275011116) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 14832804037) (lf 8781289765007005958152) (lf 14832804037) (lf 14832804037)) (lf 8389566565)) (node (node (lf 1261038683667218440) (lf 1117002671837872200) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 105016045559963) (lf 693629112828510216) (lf 105016045559963) (lf 105016045559963)) (node (lf 558499136593936468) (lf 7305757407988951777294) (lf 558499136593936468) (lf 558499136593936468)) (lf 139104664527037)) (node (node (lf 15101075615) (lf 774704900767711256) (lf 15101075615) (lf 15101075615)) (node (lf 4228243487) (lf 846773490995847216) (lf 4228243487) (lf 4228243487)) (node (lf 7852564549) (lf 7231970450385677025328) (lf 7852564549) (lf 7852564549)) (lf 3506487)) (node (node (lf 4094042157) (lf 9297969746852769595420) (lf 4094042157) (lf 4094042157)) (node (lf 44535120453641) (lf 108859637760070) (lf 44535120453641) (lf 44535120453641)) (node (lf 68177036656684) (lf 8707755023276515573828) (lf 68177036656684) (lf 68177036656684)) (lf 107213927612460))) (node (node (node (lf 3087130630) (lf 1135014320024813612) (lf 3087130630) (lf 3087130630)) (node (lf 11363716799950966136882) (lf 1080969475765305396) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 14967038163) (lf 8117360100739585015816) (lf 14967038163) (lf 14967038163)) (lf 991351)) (node (node (lf 981871590655615122) (lf 1144031966183538774) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 33539064438813) (lf 98415418146824) (lf 33539064438813) (lf 33539064438813)) (node (lf 1826911) (lf 8707754993589701623822) (lf 1826911) (lf 1826911)) (lf 140203773386943)) (node (node (lf 3557138473) (lf 1008898681950502936) (lf 3557138473) (lf 3557138473)) (node (lf 70922862567473) (lf 1062947930162167856) (lf 70922862567473) (lf 70922862567473)) (node (lf 16040911047) (lf 8191246178216592326704) (lf 16040911047) (lf 16040911047)) (lf 3457353)) (node (node (lf 61026049777679) (lf 1135039057962696732) (lf 61026049777679) (lf 61026049777679)) (node (lf 7114276930) (lf 120958292295760) (lf 7114276930) (lf 7114276930)) (node (lf 1957999) (lf 1062957272789778500) (lf 1957999) (lf 1957999)) (lf 139651064135806)))) (node (node (node (node (lf 1335429) (lf 963877533110681628) (lf 1335429) (lf 1335429)) (node (lf 1450033) (lf 9150593953745941037086) (lf 1450033) (lf 1450033)) (node (lf 14966972559) (lf 999920075568562268) (lf 14966972559) (lf 14966972559)) (node (lf 9372026984762097385646) (lf 1062971565098647632) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1728659) (lf 1144021519816441908) (lf 1728659) (lf 1728659)) (node (lf 1564823) (lf 9371954901322555981888) (lf 1564823) (lf 1564823)) (node (lf 136354475983060) (lf 8117459179931387346952) (lf 136354475983060) (lf 136354475983060)) (lf 8523833403)) (node (node (lf 1302559) (lf 1144050657881211000) (lf 1302559) (lf 1302559)) (node (lf 103916399665309) (lf 882803942785318926) (lf 103916399665309) (lf 103916399665309)) (node (lf 9371954918371161129118) (lf 8117360110635189665818) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3383707)) (node (node (lf 1384489) (lf 139654083887128) (lf 1384489) (lf 1384489)) (node (lf 1859779) (lf 999902483382517820) (lf 1859779) (lf 1859779)) (node (lf 16712081577) (lf 8117450201319434911804) (lf 16712081577) (lf 16712081577)) (lf 3539303))) (node (node (node (lf 2617368583) (lf 131954482855966) (lf 2617368583) (lf 2617368583)) (node (lf 132503030849681) (lf 1080969474959999016) (lf 132503030849681) (lf 132503030849681)) (node (lf 1744981) (lf 129750962987116) (lf 1744981) (lf 1744981)) (lf 2007251)) (node (node (lf 2080563207) (lf 1026927930309902400) (lf 2080563207) (lf 2080563207)) (node (lf 12416622761) (lf 1144046262183510118) (lf 12416622761) (lf 12416622761)) (node (lf 14967070931) (lf 999873892657643528) (lf 14967070931) (lf 14967070931)) (lf 70926889361469)) (node (node (lf 14966579343) (lf 131954281414720) (lf 14966579343) (lf 14966579343)) (node (lf 9298023808194401697964) (lf 98415821193230) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 7181475939) (lf 8191246166121964421146) (lf 7181475939) (lf 7181475939)) (lf 3522857)) (node (node (lf 12550791341) (lf 9150359765465805717532) (lf 12550791341) (lf 12550791341)) (node (lf 387349155137732614) (lf 999906881429028932) (lf 387349155137732614) (lf 387349155137732614)) (node (lf 16846266603) (lf 8191345264005464424508) (lf 16846266603) (lf 16846266603)) (lf 3441021))) (node (node (node (lf 39584029286406) (lf 1135014319756378152) (lf 39584029286406) (lf 39584029286406)) (node (lf 8855301943827363070096) (lf 1135039059036438572) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 1745093) (lf 7231817306008113594376) (lf 1745093) (lf 1745093)) (lf 7852564533)) (node (node (lf 32437673631771) (lf 1008922877850550356) (lf 32437673631771) (lf 32437673631771)) (node (lf 12819325083) (lf 806241099449761800) (lf 12819325083) (lf 12819325083)) (node (lf 558499136593887260) (lf 8707709957593427836942) (lf 558499136593887260) (lf 558499136593887260)) (lf 1139548161054703804)) (node (node (lf 15101075601) (lf 1008892084880637976) (lf 15101075601) (lf 15101075601)) (node (lf 12953575599) (lf 1112496871911751728) (lf 12953575599) (lf 12953575599)) (node (lf 130307497681093) (lf 8191201142220318539824) (lf 130307497681093) (lf 130307497681093)) (lf 3440955)) (node (node (lf 892973) (lf 8265006121918684200988) (lf 892973) (lf 892973)) (node (lf 1477224663142137864) (lf 990900777659367494) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 139104396091621) (lf 999906875724660804) (lf 139104396091621) (lf 139104396091621)) (lf 107215269789760))) (node (node (node (lf 113811198828687) (lf 954870335063883822) (lf 113811198828687) (lf 113811198828687)) (node (lf 1098981675520925874) (lf 9150620987438333214772) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 14430036119) (lf 792708309798223880) (lf 14430036119) (lf 14430036119)) (lf 2040055)) (node (node (lf 1286173) (lf 1117015865977405536) (lf 1286173) (lf 1286173)) (node (lf 68723839311925) (lf 1112510063367127048) (lf 68723839311925) (lf 68723839311925)) (node (lf 53332690001951) (lf 999877188910710798) (lf 53332690001951) (lf 53332690001951)) (lf 1148553160883421374)) (node (node (lf 28590255439906) (lf 1008905279020367896) (lf 28590255439906) (lf 28590255439906)) (node (lf 11806492703664571351088) (lf 98418102894640) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 131407143297191) (lf 990888681219424304) (lf 131407143297191) (lf 131407143297191)) (lf 3490133)) (node (node (lf 12819243183) (lf 6862945487022662680606) (lf 12819243183) (lf 12819243183)) (node (lf 1925325) (lf 122057803939920) (lf 1925325) (lf 1925325)) (node (lf 69276682502246) (lf 1062958370958999622) (lf 69276682502246) (lf 69276682502246)) (lf 109964249595928)))) (node (node (node (node (lf 1597575) (lf 131951864864796) (lf 1597575) (lf 1597575)) (node (lf 288257317273960488) (lf 9298275992726942973982) (lf 288257317273960488) (lf 288257317273960488)) (node (lf 6443114568) (lf 1071977669606621276) (lf 6443114568) (lf 6443114568)) (node (lf 16175194289) (lf 129750962896976) (lf 16175194289) (lf 16175194289))) (node (node (lf 98966516678788) (lf 963877535123947578) (lf 98966516678788) (lf 98966516678788)) (node (lf 1515577) (lf 9298276011418640646208) (lf 1515577) (lf 1515577)) (node (lf 1794139) (lf 891787501600555016) (lf 1794139) (lf 1794139)) (lf 16980598971)) (node (node (lf 52228882915343) (lf 131951865495580) (lf 52228882915343) (lf 52228882915343)) (node (lf 139100906021021) (lf 78070694699022) (lf 139100906021021) (lf 139100906021021)) (node (lf 53332690051153) (lf 846761397710192666) (lf 53332690051153) (lf 53332690051153)) (lf 3375385)) (node (node (lf 3288670217) (lf 8264852999531353325596) (lf 3288670217) (lf 3288670217)) (node (lf 54980413792322) (lf 103362683437107) (lf 54980413792322) (lf 54980413792322)) (node (lf 1080990369708572840) (lf 882808889648119868) (lf 1080990369708572840) (lf 1080990369708572840)) (lf 3424627))) (node (node (node (lf 9597689991) (lf 878296496611885096) (lf 9597689991) (lf 9597689991)) (node (lf 106114751766673) (lf 1135039058768003112) (lf 106114751766673) (lf 106114751766673)) (node (lf 1531287651155091538) (lf 6493893499862860808200) (lf 1531287651155091538) (lf 1531287651155091538)) (lf 2056403)) (node (node (lf 10671546503) (lf 1135014321366990912) (lf 10671546503) (lf 10671546503)) (node (lf 16711622825) (lf 9372081032898448162936) (lf 16711622825) (lf 16711622825)) (node (lf 16846119067) (lf 6936669404126758780942) (lf 16846119067) (lf 16846119067)) (lf 114852675792889672658419804)) (node (node (lf 122606218043535) (lf 131956428898400) (lf 122606218043535) (lf 122606218043535)) (node (lf 9298023808193998979228) (lf 882803943590625306) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 8634112179769926238370) (lf 999883785980477466) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3424565)) (node (node (lf 128654538801314) (lf 8412499009715336232988) (lf 128654538801314) (lf 128654538801314)) (node (lf 8486466157489772093634) (lf 1071964470836232243) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1958123) (lf 8781650081564498575420) (lf 1958123) (lf 1958123)) (lf 3383707))) (node (node (node (lf 756683911430455428) (lf 878307491996762156) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 417827) (lf 9150422825756193669166) (lf 417827) (lf 417827)) (node (lf 16443482325) (lf 8191047997842755108872) (lf 16443482325) (lf 16443482325)) (lf 16712114357)) (node (node (lf 405340461017030674) (lf 1117009268907638868) (lf 405340461017030674) (lf 405340461017030674)) (node (lf 1548349) (lf 882780298319126536) (lf 1548349) (lf 1548349)) (node (lf 121510330736797) (lf 8117450176030667472910) (lf 121510330736797) (lf 121510330736797)) (lf 2089087)) (node (node (lf 123158188507280) (lf 1116978477548142616) (lf 123158188507280) (lf 123158188507280)) (node (lf 12819325087) (lf 96762392371248) (lf 12819325087) (lf 12819325087)) (node (lf 134706081079493) (lf 882802289357127728) (lf 134706081079493) (lf 134706081079493)) (lf 3408193)) (node (node (lf 15906349229) (lf 9298167905236374257692) (lf 15906349229) (lf 15906349229)) (node (lf 1646791) (lf 1062958375723958342) (lf 1646791) (lf 1646791)) (node (lf 132507057627309) (lf 8191345268403510935620) (lf 132507057627309) (lf 132507057627309)) (lf 117660831580246))) (node (node (node (lf 927837191354318991) (lf 1116999921649516590) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 417815) (lf 8412616119798322495546) (lf 417815) (lf 417815)) (node (lf 15101255893) (lf 8191201120230085984264) (lf 15101255893) (lf 15101255893)) (lf 2039929)) (node (node (lf 6241624093) (lf 131956697751652) (lf 6241624093) (lf 6241624093)) (node (lf 68723570745373) (lf 1062947927477813256) (lf 68723570745373) (lf 68723570745373)) (node (lf 567506335982895190) (lf 8191345238716696985614) (lf 567506335982895190) (lf 567506335982895190)) (lf 70927023841345)) (node (node (lf 1368103) (lf 954865381221548056) (lf 1368103) (lf 1368103)) (node (lf 12953559225) (lf 882808893070671932) (lf 12953559225) (lf 12953559225)) (node (lf 15504023721) (lf 96765613834288) (lf 15504023721) (lf 15504023721)) (lf 3473751)) (node (node (lf 131403519221927) (lf 8264925058224903012382) (lf 131403519221927) (lf 131403519221927)) (node (lf 1794243) (lf 129754385449040) (lf 1794243) (lf 1794243)) (node (lf 567514583058399278) (lf 8707854103567829532742) (lf 567514583058399278) (lf 567514583058399278)) (lf 16107724824))))) (node (node (node (node (node (lf 286727) (lf 878294296783290396) (lf 286727) (lf 286727)) (node (lf 16040452263) (lf 9297969747952281223198) (lf 16040452263) (lf 16040452263)) (node (lf 15906480325) (lf 130849870561360) (lf 15906480325) (lf 15906480325)) (node (lf 140203907735727) (lf 8781713137456840015942) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 11879456905) (lf 963877534721294388) (lf 11879456905) (lf 11879456905)) (node (lf 1515687) (lf 9150620990736868098106) (lf 1515687) (lf 1515687)) (node (lf 16711868617) (lf 882780299124572168) (lf 16711868617) (lf 16711868617)) (lf 2040053)) (node (node (lf 12684861595) (lf 1117019164512288870) (lf 12684861595) (lf 12684861595)) (node (lf 4575067281746565627932) (lf 74775381041160) (lf 4575067281746565627932) (lf 4575067281746565627932)) (node (lf 140202699612375) (lf 8781650056275731136526) (lf 140202699612375) (lf 140202699612375)) (lf 70926889590849)) (node (node (lf 15503532199) (lf 1116994970222805016) (lf 15503532199) (lf 15503532199)) (node (lf 565315) (lf 103366106153020) (lf 565315) (lf 565315)) (node (lf 16711999657) (lf 8707863098672456384560) (lf 16711999657) (lf 16711999657)) (lf 3539297))) (node (node (node (lf 1122437) (lf 878294296917508126) (lf 1122437) (lf 1122437)) (node (lf 97318524526737) (lf 8486313014205142695976) (lf 97318524526737) (lf 97318524526737)) (node (lf 5704933395) (lf 1062971569863491678) (lf 5704933395) (lf 5704933395)) (node (lf 958547) (lf 8781713149551467921500) (lf 958547) (lf 958547))) (node (node (lf 116560313417860) (lf 1116999922454822970) (lf 116560313417860) (lf 116560313417860)) (node (lf 4362543145) (lf 1117024664016584800) (lf 4362543145) (lf 4362543145)) (node (lf 6376087579) (lf 74775381278728) (lf 6376087579) (lf 6376087579)) (lf 9372081034554964132026)) (node (node (lf 10671579287) (lf 131952939237420) (lf 10671579287) (lf 10671579287)) (node (lf 139101174472877) (lf 990890333842407438) (lf 139101174472877) (lf 139101174472877)) (node (lf 1585337444088922204) (lf 882790194729222170) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 3522841)) (node (node (lf 11342766217) (lf 6641584557038233780252) (lf 11342766217) (lf 11342766217)) (node (lf 8412634141899923931268) (lf 1112497972765573188) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449976939) (lf 8781541995173441486908) (lf 7449976939) (lf 7449976939)) (lf 3449251))) (node (node (node (lf 11208351879) (lf 954870334661230632) (lf 11208351879) (lf 11208351879)) (node (lf 132503030800529) (lf 1080969475228434476) (lf 132503030800529) (lf 132503030800529)) (node (lf 121510330785989) (lf 8117206978352254140424) (lf 121510330785989) (lf 121510330785989)) (lf 8121131109)) (node (node (lf 153933305790472) (lf 1026930679290298440) (lf 153933305790472) (lf 153933305790472)) (node (lf 11585104751533025091634) (lf 639585917299965960) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 53332555767837) (lf 8117360104038119899150) (lf 53332555767837) (lf 53332555767837)) (lf 139105067180221)) (node (node (lf 15100797085) (lf 139654084034686) (lf 15100797085) (lf 15100797085)) (node (lf 4228341807) (lf 990876586591281178) (lf 4228341807) (lf 4228341807)) (node (lf 64328745918533) (lf 990876589007536154) (lf 64328745918533) (lf 64328745918533)) (lf 3408183)) (node (node (lf 4094042157) (lf 8486313007608072929308) (lf 4094042157) (lf 4094042157)) (node (lf 1646665) (lf 135802840416324) (lf 1646665) (lf 1646665)) (node (lf 68726792429613) (lf 891820483728162884) (lf 68726792429613) (lf 68726792429613)) (lf 107212988088350))) (node (node (node (lf 900812294115631236) (lf 1026927928967725100) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 1466515) (lf 1080966177230372916) (lf 1466515) (lf 1466515)) (node (lf 12618104422856248672278) (lf 7231916385199915925512) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 16443547829)) (node (node (lf 120409073885339) (lf 131955758227542) (lf 120409073885339) (lf 120409073885339)) (node (lf 33539064504365) (lf 891787500996575240) (lf 33539064504365) (lf 33539064504365)) (node (lf 9298167940976811278492) (lf 891790796914212878) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 140204578824415)) (node (node (lf 1859747) (lf 1116979577059786776) (lf 1859747) (lf 1859747)) (node (lf 9371810785588751483038) (lf 990890336124108848) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 13208400238163494748198) (lf 882802292578353200) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3375433)) (node (node (lf 61026184060967) (lf 1080990364875931676) (lf 61026184060967) (lf 61026184060967)) (node (lf 13490495625) (lf 108863664685126) (lf 13490495625) (lf 13490495625)) (node (lf 9298240007368015970476) (lf 8781650085962545086532) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 16107724944)))) (node (node (node (node (lf 36286165565446) (lf 878307490923020316) (lf 36286165565446) (lf 36286165565446)) (node (lf 131403384938639) (lf 9150422816960100646942) (lf 131403384938639) (lf 131403384938639)) (node (lf 16040714439) (lf 8590909520) (lf 16040714439) (lf 16040714439)) (node (lf 9372026984762366017710) (lf 1062970465587003472) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 10109185075051814371347) (lf 131954483036212) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 1466535) (lf 1080987068756918336) (lf 1466535) (lf 1466535)) (node (lf 16711950537) (lf 8781532959386884407304) (lf 16711950537) (lf 16711950537)) (lf 8523849851)) (node (node (lf 1810589) (lf 138554572824700) (lf 1810589) (lf 1810589)) (node (lf 106115557187741) (lf 792711603165724686) (lf 106115557187741) (lf 106115557187741)) (node (lf 9371954918371161194702) (lf 7231916395095520575514) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 581033629485629504)) (node (node (lf 15503581351) (lf 1135030259721961496) (lf 15503581351) (lf 15503581351)) (node (lf 1614019) (lf 990895284127760444) (lf 1614019) (lf 1614019)) (node (lf 16711983305) (lf 1071953476928258096) (lf 16711983305) (lf 16711983305)) (lf 3359079))) (node (node (node (lf 1006706695) (lf 1008913529518686238) (lf 1006706695) (lf 1006706695)) (node (lf 132503030849705) (lf 8486340035802906968104) (lf 132503030849705) (lf 132503030849705)) (node (lf 14698602707) (lf 1071986461069115443) (lf 14698602707) (lf 14698602707)) (node (lf 111830139851395718072385586) (lf 1062971566440939614) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1677910023) (lf 954870336271843392) (lf 1677910023) (lf 1677910023)) (node (lf 8120639529) (lf 9372063005305799114848) (lf 8120639529) (lf 8120639529)) (node (lf 14832853203) (lf 990866693402886152) (lf 14832853203) (lf 14832853203)) (lf 68727732019261)) (node (node (lf 10671546511) (lf 131953073455150) (lf 10671546511) (lf 10671546511)) (node (lf 139100905971869) (lf 1112518859862933518) (lf 139100905971869) (lf 139100905971869)) (node (lf 1843423) (lf 882790197950447642) (lf 1843423) (lf 1843423)) (lf 3490079)) (node (node (lf 12416524425) (lf 7379472334386467536924) (lf 12416524425) (lf 12416524425)) (node (lf 56630687899719) (lf 135802840023108) (lf 56630687899719) (lf 56630687899719)) (node (lf 8255299691) (lf 1062952873400860732) (lf 8255299691) (lf 8255299691)) (lf 3375485))) (node (node (node (lf 1122313) (lf 1035935127954047016) (lf 1122313) (lf 1122313)) (node (lf 8855234388183685070992) (lf 1080981569856520236) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 16443482325) (lf 639585922467348488) (lf 16443482325) (lf 16443482325)) (lf 8389566549)) (node (node (lf 153935386189832) (lf 1135017070347386952) (lf 153935386189832) (lf 153935386189832)) (node (lf 12685107355) (lf 806229004821676040) (lf 12685107355) (lf 12685107355)) (node (lf 432396697558745116) (lf 846754800640425998) (lf 432396697558745116) (lf 432396697558745116)) (lf 139104664395965)) (node (node (lf 12953297041) (lf 783712100156669976) (lf 12953297041) (lf 12953297041)) (node (lf 8523341871) (lf 846775148047990832) (lf 8523341871) (lf 8523341871)) (node (lf 13134604257418382426180) (lf 7305757426680649449520) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3522871)) (node (node (lf 59927477755949) (lf 1080966175619760156) (lf 59927477755949) (lf 59927477755949)) (node (lf 44535120437257) (lf 135802974240838) (lf 44535120437257) (lf 44535120437257)) (node (lf 558506284292014124) (lf 8781541999571487998020) (lf 558506284292014124) (lf 558506284292014124)) (lf 107214061830190))) (node (node (node (lf 3087253519) (lf 1144021519279570988) (lf 3087253519) (lf 3087253519)) (node (lf 12685090997) (lf 9298167918430513791028) (lf 12685090997) (lf 12685090997)) (node (lf 14430134471) (lf 8191147077034557440008) (lf 14430134471) (lf 14430134471)) (lf 1040503)) (node (node (lf 981886983952629915) (lf 1026943873429831776) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 68723570860061) (lf 74774777298952) (lf 68723570860061) (lf 68723570860061)) (node (lf 69825498701915) (lf 8781541969884674048014) (lf 69825498701915) (lf 69825498701915)) (lf 1148555360443678942)) (node (node (lf 6778363945) (lf 131952938418200) (lf 6778363945) (lf 6778363945)) (node (lf 11806208975238779568176) (lf 1071953475719815216) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16040911015) (lf 8707755012281399296048) (lf 16040911015) (lf 16040911015)) (lf 3490121)) (node (node (lf 61027123585039) (lf 1144046257217454108) (lf 61027123585039) (lf 61027123585039)) (node (lf 1695949) (lf 120954265763920) (lf 1695949) (lf 1695949)) (node (lf 61030076833839) (lf 1071964472044535876) (lf 61030076833839) (lf 61030076833839)) (lf 107212852920344)))) (node (node (node (node (lf 1597573) (lf 1008913529384468508) (lf 1597573) (lf 1597573)) (node (lf 35737416622121) (lf 9298167906335885885470) (lf 35737416622121) (lf 35737416622121)) (node (lf 16040714383) (lf 1112511168515915868) (lf 16040714383) (lf 16040714383)) (node (lf 9372022478413690945710) (lf 1071978764487606352) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 10403111059) (lf 878307492936286266) (lf 10403111059) (lf 10403111059)) (node (lf 2023615) (lf 1117024661869101120) (lf 2023615) (lf 2023615)) (node (lf 136353804878024) (lf 8191246156226359771144) (lf 136353804878024) (lf 136353804878024)) (lf 17114833147)) (node (node (lf 17044242358287) (lf 1144052856904466556) (lf 17044242358287) (lf 17044242358287)) (node (lf 139100906021045) (lf 1112496869630050318) (lf 139100906021045) (lf 139100906021045)) (node (lf 9371954918370892693662) (lf 792718205402873882) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3424519)) (node (node (lf 3288670247) (lf 1135043453861691416) (lf 3288670247) (lf 3288670247)) (node (lf 1613893) (lf 999902479355985980) (lf 1613893) (lf 1613893)) (node (lf 16174882985) (lf 8191237177614407335996) (lf 16174882985) (lf 16174882985)) (lf 3482023))) (node (node (node (lf 4764852231) (lf 1116999920575774750) (lf 4764852231) (lf 4764852231)) (node (lf 106114751766697) (lf 9298023796645367906344) (lf 106114751766697) (lf 106114751766697)) (node (lf 51132995625029) (lf 130850474541107) (lf 51132995625029) (lf 51132995625029)) (lf 2007219)) (node (node (lf 5838725143) (lf 1035935129564659776) (lf 5838725143) (lf 5838725143)) (node (lf 16711622837) (lf 1135043461646352504) (lf 16711622837) (lf 16711622837)) (node (lf 16846151899) (lf 8781713103371979554824) (lf 16846151899) (lf 16846151899)) (lf 68727329366109)) (node (node (lf 14966841503) (lf 1144019868133081152) (lf 14966841503) (lf 14966841503)) (node (lf 9298023808194401697948) (lf 792718200235491354) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 7181492323) (lf 8707755000186771390490) (lf 7181492323) (lf 7181492323)) (lf 3457327)) (node (node (lf 12550774947) (lf 9371720694350722990108) (lf 12550774947) (lf 12550774947)) (node (lf 459406749175660550) (lf 1112511166905303108) (lf 459406749175660550) (lf 459406749175660550)) (node (lf 1941739) (lf 8707854098070271393852) (lf 1941739) (lf 1941739)) (lf 3473789))) (node (node (node (lf 39585103028230) (lf 1144021519011135528) (lf 39585103028230) (lf 39585103028230)) (node (lf 1466419) (lf 1144046258291195948) (lf 1466419) (lf 1466419)) (node (lf 2007253) (lf 7305604282303086018568) (lf 2007253) (lf 2007253)) (lf 16980582645)) (node (node (lf 32437673615379) (lf 1026937276360065108) (lf 32437673615379) (lf 32437673615379)) (node (lf 16845889723) (lf 1112485874110955528) (lf 16845889723) (lf 16845889723)) (node (lf 139103322218709) (lf 846754803861651470) (lf 139103322218709) (lf 139103322218709)) (lf 1139548161054572732)) (node (node (lf 105563720745104) (lf 1026906483658555416) (lf 105563720745104) (lf 105563720745104)) (node (lf 12953575583) (lf 891809487940640816) (lf 12953575583) (lf 12953575583)) (node (lf 16443613413) (lf 8707709976285125509168) (lf 16443613413) (lf 16443613413)) (lf 3506491)) (node (node (lf 7315365933) (lf 1080969474154692636) (lf 7315365933) (lf 7315365933)) (node (lf 13490512069) (lf 1112510067527876678) (lf 13490512069) (lf 13490512069)) (node (lf 132507057823917) (lf 1062957271447371844) (lf 132507057823917) (lf 132507057823917)) (lf 109964250185800))) (node (node (node (lf 783713206245908614) (lf 1008913530592428078) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 516153) (lf 1135039059573309492) (lf 516153) (lf 516153)) (node (lf 122609976631495) (lf 7231970428395444469768) (lf 122609976631495) (lf 122609976631495)) (lf 2089207)) (node (node (lf 4093878299) (lf 1135030264486920288) (lf 4093878299) (lf 4093878299)) (node (lf 68723839311901) (lf 999873890375589896) (lf 68723839311901) (lf 68723839311901)) (node (lf 69825498701855) (lf 1062927584633421838) (lf 69825498701855) (lf 69825498701855)) (lf 9408965512754617893054)) (node (node (lf 54978534506530) (lf 1035926877187244056) (lf 54978534506530) (lf 54978534506530)) (node (lf 12953575613) (lf 96765614153776) (lf 12953575613) (lf 12953575613)) (node (lf 9076870067985174806694) (lf 999895880608383024) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3539285)) (node (node (lf 11879702671) (lf 1080956280149180446) (lf 11879702671) (lf 11879702671)) (node (lf 1695939) (lf 122053777408080) (lf 1695939) (lf 1695939)) (node (lf 61030009716782) (lf 1071965570347958342) (lf 61030009716782) (lf 61030009716782)) (lf 116561319460888)))) (node (node (node (node (lf 1335443) (lf 131954482839580) (lf 1335443) (lf 1335443)) (node (lf 26941122248744) (lf 1080958479843557416) (lf 26941122248744) (lf 26941122248744)) (node (lf 663624) (lf 1112519964609069148) (lf 663624) (lf 663624)) (node (lf 16175177905) (lf 130850474541136) (lf 16175177905) (lf 16175177905))) (node (node (lf 116558702723204) (lf 1008913531397734458) (lf 116558702723204) (lf 116558702723204)) (node (lf 4362543157) (lf 9372062987713613070400) (lf 4362543157) (lf 4362543157)) (node (lf 6376104027) (lf 990866690986868744) (lf 6376104027) (lf 6376104027)) (lf 17114816747)) (node (node (lf 52228882882575) (lf 131951999713310) (lf 52228882882575) (lf 52228882882575)) (node (lf 106115557138605) (lf 98415820800014) (lf 106115557138605) (lf 106115557138605)) (node (lf 70925010329693) (lf 8117414153830718210074) (lf 70925010329693) (lf 70925010329693)) (lf 3408153)) (node (node (lf 3825541129) (lf 8486213928416270598172) (lf 3825541129) (lf 3825541129)) (node (lf 54981219098690) (lf 103366106546236) (lf 54981219098690) (lf 54981219098690)) (node (lf 1117019166727536808) (lf 891816085681651772) (lf 1117019166727536808) (lf 1117019166727536808)) (lf 3506547))) (node (node (node (lf 10134560903) (lf 878300894658461736) (lf 10134560903) (lf 10134560903)) (node (lf 132504104607917) (lf 1144046258022760488) (lf 132504104607917) (lf 132504104607917)) (node (lf 1531287651155091524) (lf 6936615357632695353352) (lf 1531287651155091524) (lf 1531287651155091524)) (lf 2056371)) (node (node (lf 14429708439) (lf 1144021520621748288) (lf 14429708439) (lf 14429708439)) (node (lf 1116998273120764072) (lf 135798813253640) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 9224371956933029675162) (lf 693632413309550606) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 114852675792889672658419772)) (node (node (lf 122608365592719) (lf 131956697333860) (lf 122608365592719) (lf 122608365592719)) (node (lf 4362592315) (lf 891797393312735258) (lf 4362592315) (lf 4362592315)) (node (lf 1876069) (lf 1062934181703188506) (lf 1876069) (lf 1876069)) (lf 3473717)) (node (node (lf 128655344124076) (lf 9150368772665060474908) (lf 128655344124076) (lf 128655344124076)) (node (lf 7896134315035445444742) (lf 1071964475467087940) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1925347) (lf 999902479959965756) (lf 1925347) (lf 1925347)) (lf 3441023))) (node (node (node (lf 900799099506311300) (lf 900827139401121836) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 417811) (lf 7379535397975390371892) (lf 417811) (lf 417811)) (node (lf 16443416773) (lf 8707556831907562078216) (lf 16443416773) (lf 16443416773)) (lf 16980549861)) (node (node (lf 405355854314045467) (lf 1135023667417153620) (lf 405355854314045467) (lf 405355854314045467)) (node (lf 35738222026805) (lf 882803942382665736) (lf 35738222026805) (lf 35738222026805)) (node (lf 139103053717661) (lf 8191237152325639897102) (lf 139103053717661) (lf 139103053717661)) (lf 70927023726687)) (node (node (lf 123158188490896) (lf 1134992876326060056) (lf 123158188490896) (lf 123158188490896)) (node (lf 17114325179) (lf 98418102501424) (lf 17114325179) (lf 17114325179)) (node (lf 1099008066820260036) (lf 8117450194722365145136) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3440961)) (node (node (lf 130304812916909) (lf 9371954881531346681884) (lf 130304812916909) (lf 130304812916909)) (node (lf 13490512009) (lf 1112518863621029958) (lf 13490512009) (lf 13490512009)) (node (lf 139104127590573) (lf 8707854102468317904964) (lf 139104127590573) (lf 139104127590573)) (lf 123158389719136))) (node (node (node (lf 927837191354310790) (lf 1135014320159031342) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 319511) (lf 8486511182484352008250) (lf 319511) (lf 319511)) (node (lf 14430150857) (lf 8707709954294892953608) (lf 14430150857) (lf 14430150857)) (lf 1693423836756623476)) (node (node (lf 1279072875734867994) (lf 1117018065000661092) (lf 1279072875734867994) (lf 1279072875734867994)) (node (lf 2361457992901419434012) (lf 1112518859460280328) (lf 2361457992901419434012) (lf 2361457992901419434012)) (node (lf 567506335982895134) (lf 8707854072781503954958) (lf 567506335982895134) (lf 567506335982895134)) (lf 70927023808609)) (node (node (lf 3154452519) (lf 963872580610506776) (lf 3154452519) (lf 3154452519)) (node (lf 12953559217) (lf 1112496872717058108) (lf 12953559217) (lf 12953559217)) (node (lf 16712081639) (lf 8191345257408394657840) (lf 16712081639) (lf 16712081639)) (lf 3490135)) (node (node (lf 105015240155279) (lf 6862999530218191224862) (lf 105015240155279) (lf 105015240155279)) (node (lf 1925315) (lf 129750358917200) (lf 1925315) (lf 1925315)) (node (lf 140203907735787) (lf 8781641079862801956934) (lf 140203907735787) (lf 140203907735787)) (lf 136352529055768))))) (node (node (node (node (node (lf 548871) (lf 878296495806578716) (lf 548871) (lf 548871)) (node (lf 12819226767) (lf 8264979101420431556638) (lf 12819226767) (lf 12819226767)) (node (lf 15906611405) (lf 135805658841168) (lf 15906611405) (lf 15906611405)) (node (lf 132507191861423) (lf 1062958372301406278) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 96766755192968) (lf 1008913530995081268) (lf 96766755192968) (lf 96766755192968)) (node (lf 1515671) (lf 9298194943326812946490) (lf 1515671) (lf 1515671)) (node (lf 15101239497) (lf 8117450172732132589576) (lf 15101239497) (lf 15101239497)) (lf 16712114361)) (node (node (lf 14832345243) (lf 1135033563021803622) (lf 14832345243) (lf 14832345243)) (node (lf 4575080794194715181084) (lf 98415418540040) (lf 4575080794194715181084) (lf 4575080794194715181084)) (node (lf 140202699612319) (lf 999877191192526862) (lf 140202699612319) (lf 140202699612319)) (lf 70926889394241)) (node (node (lf 11745419427) (lf 1135009369000722456) (lf 11745419427) (lf 11745419427)) (node (lf 581699) (lf 103362079621180) (lf 581699) (lf 581699)) (node (lf 16712081637) (lf 8781650074967428808752) (lf 16712081637) (lf 16712081637)) (lf 3375461))) (node (node (node (lf 13221568645) (lf 878307491057238046) (lf 13221568645) (lf 13221568645)) (node (lf 132503030849709) (lf 1080962877890134056) (lf 132503030849709) (lf 132503030849709)) (node (lf 3320801289020732096530) (lf 1071978764487606323) (lf 3320801289020732096530) (lf 3320801289020732096530)) (node (lf 958515) (lf 1062970466929311836) (lf 958515) (lf 958515))) (node (node (lf 1237015) (lf 1135014320964337722) (lf 1237015) (lf 1237015)) (node (lf 4362543129) (lf 1135039062526099552) (lf 4362543129) (lf 4362543129)) (node (lf 6107586587) (lf 8191345235418162102280) (lf 6107586587) (lf 6107586587)) (lf 2072701)) (node (node (lf 10671579279) (lf 1116987275252531244) (lf 10671579279) (lf 10671579279)) (node (lf 139101174472861) (lf 999877188910473230) (lf 139101174472861) (lf 139101174472861)) (node (lf 1585337444088922192) (lf 8117450182627737239578) (lf 1585337444088922192) (lf 1585337444088922192)) (lf 3440925)) (node (node (lf 101716705222793) (lf 8486258964412544385052) (lf 101716705222793) (lf 101716705222793)) (node (lf 8412670170696942895236) (lf 107757508788275) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315742819) (lf 891816088902877244) (lf 7315742819) (lf 7315742819)) (lf 3473785))) (node (node (node (lf 13355835527) (lf 963877533915988008) (lf 13355835527) (lf 13355835527)) (node (lf 132504104607889) (lf 9371810775139363586092) (lf 132504104607889) (lf 132504104607889)) (node (lf 14832804051) (lf 8190993954647226564616) (lf 14832804051) (lf 14832804051)) (lf 8121131093)) (node (node (lf 153935386189846) (lf 1035937878545055816) (lf 153935386189846) (lf 153935386189846)) (node (lf 94905178124558541550665754) (lf 806222407751811080) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725987057693) (lf 8191147080333092323342) (lf 68725987057693) (lf 68725987057693)) (lf 139105067049149)) (node (node (lf 12953313425) (lf 711654505045000216) (lf 12953313425) (lf 12953313425)) (node (lf 4228341791) (lf 999883785980239898) (lf 4228341791) (lf 4228341791)) (node (lf 7852630117) (lf 1062934183045595162) (lf 7852630117) (lf 7852630117)) (lf 3424567)) (node (node (lf 401453) (lf 1080962877084827676) (lf 401453) (lf 401453)) (node (lf 44535120453701) (lf 108857020432435) (lf 44535120453701) (lf 44535120453701)) (node (lf 68177036656740) (lf 8117459212916736180292) (lf 68177036656740) (lf 68177036656740)) (lf 107213659177000))) (node (node (node (lf 1171471) (lf 131954482970668) (lf 1171471) (lf 1171471)) (node (lf 1482805) (lf 9150422829054728552500) (lf 1482805) (lf 1482805)) (node (lf 12618104419007622332438) (lf 7305703361494888349704) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 16443416757)) (node (node (lf 120409073901723) (lf 1117010368419266646) (lf 120409073901723) (lf 120409073901723)) (node (lf 33539064504349) (lf 1112497968739041288) (lf 33539064504349) (lf 33539064504349)) (node (lf 9298154428528259072156) (lf 8117459183229922230286) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 140204578824383)) (node (node (lf 3557105699) (lf 1134993975837704216) (lf 3557105699) (lf 3557105699)) (node (lf 1581121) (lf 999895880608145456) (lf 1581121) (lf 1581121)) (node (lf 16040911075) (lf 891809488611885104) (lf 16040911075) (lf 16040911075)) (lf 3408201)) (node (node (lf 61027123601455) (lf 9150620974244193681436) (lf 61027123601455) (lf 61027123601455)) (node (lf 1646729) (lf 135802974634054) (lf 1646729) (lf 1646729)) (node (lf 9298226494919463764140) (lf 999906878006476868) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 136352529252472)))) (node (node (node (node (lf 1106053) (lf 900827138327379996) (lf 1106053) (lf 1106053)) (node (lf 131404458745999) (lf 9297996769550045495326) (lf 131404458745999) (lf 131404458745999)) (node (lf 13893165199) (lf 16576938064) (lf 13893165199) (lf 13893165199)) (node (lf 8855513644349823500462) (lf 1071977664975962192) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1237139) (lf 1116999922052169780) (lf 1237139) (lf 1237139)) (node (lf 1466519) (lf 9150593972437638709312) (lf 1466519) (lf 1466519)) (node (lf 1117015867253227720) (lf 882780302345797640) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 8389615707)) (node (node (lf 14832607389) (lf 139654084452478) (lf 14832607389) (lf 14832607389)) (node (lf 139101174472891) (lf 806241099852414990) (lf 139101174472891) (lf 139101174472891)) (node (lf 8265145767599913156766) (lf 7305703371390492999706) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3514795)) (node (node (lf 15503515783) (lf 1117019159478976536) (lf 15503515783) (lf 15503515783)) (node (lf 1630403) (lf 1112510066856788028) (lf 1630403) (lf 1630403)) (node (lf 16711983273) (lf 7305793462074738245692) (lf 16711983273) (lf 16711983273)) (lf 3408231))) (node (node (node (lf 4764803079) (lf 1026927928028200990) (lf 4764803079) (lf 4764803079)) (node (lf 106114751783057) (lf 1080966176425066536) (lf 106114751783057) (lf 106114751783057)) (node (lf 14430134419) (lf 1071986465699643500) (lf 14430134419) (lf 14430134419)) (node (lf 2056437) (lf 1071978765695696990) (lf 2056437) (lf 2056437))) (node (node (lf 5838675991) (lf 963877535526600768) (lf 5838675991) (lf 5838675991)) (node (lf 8120639513) (lf 9372081019704308629600) (lf 8120639513) (lf 8120639513)) (node (lf 16846135515) (lf 8707863076682223829000) (lf 16846135515) (lf 16846135515)) (lf 70926889492573)) (node (node (lf 14966579351) (lf 131953476108340) (lf 14966579351) (lf 14966579351)) (node (lf 139100905906333) (lf 1071955127135223822) (lf 139100905906333) (lf 139100905906333)) (node (lf 1843421) (lf 891797393983979546) (lf 1843421) (lf 1843421)) (lf 3375401)) (node (node (lf 828759099802173576) (lf 8264916049926136627228) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 56629748359175) (lf 990899682174271556) (lf 56629748359175) (lf 56629748359175)) (node (lf 16040960235) (lf 1071960072789819452) (lf 16040960235) (lf 16040960235)) (lf 3391869))) (node (node (node (lf 40134926082057) (lf 131954482937896) (lf 40134926082057) (lf 40134926082057)) (node (lf 8855301943827497320592) (lf 1080987067414741036) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1810645) (lf 6493947543058389352456) (lf 1810645) (lf 1810645)) (lf 8389566517)) (node (node (lf 1269787) (lf 1144024269602144328) (lf 1269787) (lf 1269787)) (node (lf 16845873339) (lf 1112473779482869768) (lf 16845873339) (lf 16845873339)) (node (lf 558499136593936412) (lf 8117414147233648443406) (lf 558499136593936412) (lf 558499136593936412)) (lf 139104127525053)) (node (node (lf 15100780689) (lf 810733698323546136) (lf 15100780689) (lf 15100780689)) (node (lf 8523341855) (lf 1112492473865175088) (lf 8523341855) (lf 8523341855)) (node (lf 15906676963) (lf 846773492338098224) (lf 15906676963) (lf 15906676963)) (lf 3359035)) (node (node (lf 7315267629) (lf 9150422815860589019164) (lf 7315267629) (lf 7315267629)) (node (lf 1477224663142154308) (lf 990900775847247923) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 68177036607532) (lf 891820486949388356) (lf 68177036607532) (lf 68177036607532)) (lf 107214464483380))) (node (node (node (lf 25290780827654) (lf 878307492130979886) (lf 25290780827654) (lf 25290780827654)) (node (lf 16443187381) (lf 9150611980239078457396) (lf 16443187381) (lf 16443187381)) (node (lf 14967038151) (lf 8707655911099364409352) (lf 14967038151) (lf 14967038151)) (lf 974951)) (node (node (lf 981886983818403986) (lf 1035951072684589152) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 35738221977645) (lf 135798813491208) (lf 35738221977645) (lf 35738221977645)) (node (lf 53332690034719) (lf 891790800135438350) (lf 53332690034719) (lf 53332690034719)) (lf 1148555360443678910)) (node (node (lf 6778429481) (lf 837765192095219736) (lf 6778429481) (lf 6778429481)) (node (lf 11806492703664705601592) (lf 1071955129416925232) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 15503777959) (lf 8781541988576371720240) (lf 15503777959) (lf 15503777959)) (lf 3375445)) (node (node (lf 11142328850567594819598) (lf 9298275991627431346204) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1679555) (lf 135804450734160) (lf 1679555) (lf 1679555)) (node (lf 69826438324271) (lf 990900775847329862) (lf 69826438324271) (lf 69826438324271)) (lf 107213926793240)))) (node (node (node (node (lf 1204359) (lf 1026927927893983260) (lf 1204359) (lf 1204359)) (node (lf 35737416605737) (lf 9150611968144450551838) (lf 35737416605737) (lf 35737416605737)) (node (lf 1071978770998018190) (lf 1062970466325332060) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16175194349) (lf 122054381387856) (lf 16175194349) (lf 16175194349))) (node (node (lf 14161240211) (lf 900827140340645946) (lf 14161240211) (lf 14161240211)) (node (lf 2023591) (lf 1135039060378615872) (lf 2023591) (lf 2023591)) (node (lf 136354475983048) (lf 8707754990291166740488) (lf 136354475983048) (lf 136354475983048)) (lf 16980599019)) (node (node (lf 52228882915351) (lf 16107307032) (lf 52228882915351) (lf 52228882915351)) (node (lf 103916399599773) (lf 891790796242968590) (lf 103916399599773) (lf 103916399599773)) (node (lf 9371950412022486253726) (lf 7231970438291049119770) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3358995)) (node (node (lf 2751782921) (lf 6641539521041959993372) (lf 2751782921) (lf 2751782921)) (node (lf 55531042054213) (lf 1112511166368432188) (lf 55531042054213) (lf 55531042054213)) (node (lf 1117024664420122824) (lf 8707746011679214305340) (lf 1117024664420122824) (lf 1117024664420122824)) (lf 3359091))) (node (node (node (lf 4764917767) (lf 1135014319085289502) (lf 4764917767) (lf 4764917767)) (node (lf 97318390276241) (lf 1080987067146305576) (lf 97318390276241) (lf 97318390276241)) (node (lf 64327672045637) (lf 130853897240686) (lf 64327672045637) (lf 64327672045637)) (lf 2056439)) (node (node (lf 10671546515) (lf 131954483134528) (lf 10671546515) (lf 10671546515)) (node (lf 12953526441) (lf 1144050660901109880) (lf 12953526441) (lf 12953526441)) (node (lf 14967070875) (lf 1062924287440945160) (lf 14967070875) (lf 14967070875)) (lf 68727329366077)) (node (node (lf 87421577519247) (lf 131954818285640) (lf 87421577519247) (lf 87421577519247)) (node (lf 9298023808194401632412) (lf 806241100657721370) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 15504023779) (lf 891797397205205018) (lf 15504023779) (lf 15504023779)) (lf 3375413)) (node (node (lf 12550791331) (lf 6641611578635998052380) (lf 12550791331) (lf 12550791331)) (node (lf 459414445757054982) (lf 1062957276212330564) (lf 459414445757054982) (lf 459414445757054982)) (node (lf 16040943843) (lf 990895280705208380) (lf 16040943843) (lf 16040943843)) (lf 3539325))) (node (node (node (lf 92918464454791) (lf 878300894926897196) (lf 92918464454791) (lf 92918464454791)) (node (lf 434227) (lf 8486313017503677579310) (lf 434227) (lf 434227)) (node (lf 134705007206597) (lf 693629114774667272) (lf 134705007206597) (lf 134705007206597)) (lf 16712114405)) (node (node (lf 50031738740763) (lf 1035944475614822484) (lf 50031738740763) (lf 50031738740763)) (node (lf 16845856923) (lf 846751500763291656) (lf 16845856923) (lf 16845856923)) (node (lf 123709890928797) (lf 7305793436785970806798) (lf 123709890928797) (lf 123709890928797)) (lf 1139548160517701820)) (node (node (lf 123155906789520) (lf 1035913683047514136) (lf 123155906789520) (lf 123155906789520)) (node (lf 17114341567) (lf 891811144321777712) (lf 17114341567) (lf 17114341567)) (node (lf 15906676933) (lf 846773495559323696) (lf 15906676933) (lf 15906676933)) (lf 3522875)) (node (node (lf 12685025453) (lf 1080973872201269276) (lf 12685025453) (lf 12685025453)) (node (lf 13490512069) (lf 999907975236206643) (lf 13490512069) (lf 13490512069)) (node (lf 139104396091597) (lf 1071964470836330564) (lf 139104396091597) (lf 139104396091597)) (lf 116561319952468))) (node (node (node (lf 927828394321764486) (lf 1026927929101942830) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 466967) (lf 9298276004821570879540) (lf 466967) (lf 466967)) (node (lf 122609976631447) (lf 7305757404690416893960) (lf 122609976631447) (lf 122609976631447)) (lf 2023655)) (node (node (lf 6241361947) (lf 1144037463741677664) (lf 6241361947) (lf 6241361947)) (node (lf 33538661785629) (lf 999897532694511624) (lf 33538661785629) (lf 33538661785629)) (node (lf 69825364451359) (lf 1071934784022380558) (lf 69825364451359) (lf 69825364451359)) (lf 70927023841401)) (node (node (lf 54979071410210) (lf 1135006070465789976) (lf 54979071410210) (lf 54979071410210)) (node (lf 12953575601) (lf 135801498239024) (lf 12953575601) (lf 12953575601)) (node (lf 16175128805) (lf 1062946276331094064) (lf 16175128805) (lf 16175128805)) (lf 3359063)) (node (node (lf 16040468655) (lf 8264916051025648255006) (lf 16040468655) (lf 16040468655)) (node (lf 1794255) (lf 135804584968272) (lf 1794255) (lf 1794255)) (node (lf 69276682502190) (lf 108860241739846) (lf 69276682502190) (lf 69276682502190)) (lf 123158389325848)))) (node (node (node (node (lf 1597587) (lf 1116999920441557020) (lf 1597587) (lf 1597587)) (node (lf 35187660800044) (lf 6641611585233067819048) (lf 35187660800044) (lf 35187660800044)) (node (lf 786513) (lf 120954869743667) (lf 786513) (lf 786513)) (node (lf 132507124990128) (lf 8707863122861712195676) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 116560313417874) (lf 1026927929907249210) (lf 116560313417874) (lf 116560313417874)) (node (lf 3825639465) (lf 9372081002112122585152) (lf 3825639465) (lf 3825639465)) (node (lf 6241869851) (lf 999873890375827464) (lf 6241869851) (lf 6241869851)) (lf 17114816731)) (node (node (lf 52231030431759) (lf 131952670801960) (lf 52231030431759) (lf 52231030431759)) (node (lf 106115557138589) (lf 78073312182286) (lf 106115557138589) (lf 106115557138589)) (node (lf 70925010329681) (lf 8781496940485470027802) (lf 70925010329681) (lf 70925010329681)) (lf 3424537)) (node (node (lf 10920724719606218145800) (lf 9150296715071022415900) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 125908377247941) (lf 103362683920444) (lf 125908377247941) (lf 125908377247941)) (node (lf 1117024664419893416) (lf 8117459208518689669180) (lf 1117024664419893416) (lf 1117024664419893416)) (lf 3375481))) (node (node (node (lf 11208302727) (lf 878304193193394216) (lf 11208302727) (lf 11208302727)) (node (lf 132503030833297) (lf 1080959579623637036) (lf 132503030833297) (lf 132503030833297)) (node (lf 14832804051) (lf 7231763262812585050120) (lf 14832804051) (lf 14832804051)) (lf 9224480056518695862450)) (node (node (lf 14429642887) (lf 954873085252239432) (lf 14429642887) (lf 14429642887)) (node (lf 1531963) (lf 135799215906830) (lf 1531963) (lf 1531963)) (node (lf 1810525) (lf 7231916388498450808846) (lf 1810525) (lf 1810525)) (lf 114852675792889672658288700)) (node (node (lf 8191210140077751713934) (lf 131956831551590) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362592303) (lf 84667764465690) (lf 4362592303) (lf 4362592303)) (node (lf 59930162520133) (lf 1071941381092147226) (lf 59930162520133) (lf 59930162520133)) (lf 3506485)) (node (node (lf 128655344107682) (lf 6862999529118679597084) (lf 128655344107682) (lf 128655344107682)) (node (lf 8486430125394151096454) (lf 1112519962998456388) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2056427) (lf 8781713131959281877052) (lf 2056427) (lf 2056427)) (lf 3473791))) (node (node (node (lf 7379454313395251101828) (lf 954870334929666092) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1482931) (lf 8264979113515059462196) (lf 1482931) (lf 1482931)) (node (lf 1761367) (lf 8781343808202534502408) (lf 1761367) (lf 1761367)) (lf 16980549845)) (node (node (lf 405355854179819538) (lf 1144030866671910996) (lf 405355854179819538) (lf 405355854179819538)) (node (lf 35738222026797) (lf 1112496869227397128) (lf 35738222026797) (lf 35738222026797)) (node (lf 9298167940976811344076) (lf 8707745986390446866446) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 70927023595583)) (node (node (lf 1335331) (lf 810734797835190296) (lf 1335331) (lf 1335331)) (node (lf 12819226783) (lf 96765009854512) (lf 12819226783) (lf 12819226783)) (node (lf 1892455) (lf 8191237171017337569328) (lf 1892455) (lf 1892455)) (lf 3506497)) (node (node (lf 129754989985965) (lf 8486529180390187106332) (lf 129754989985965) (lf 129754989985965)) (node (lf 13490512009) (lf 1071965570347876403) (lf 13490512009) (lf 13490512009)) (node (lf 9298240007368016167116) (lf 8781641078763290329156) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 125357412974692))) (node (node (node (lf 9731956873) (lf 878307492533633076) (lf 9731956873) (lf 9731956873)) (node (lf 93696104730989123072213014) (lf 9150593969139103825978) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 16711868629) (lf 8781496930589865377800) (lf 16711868629) (lf 16711868629)) (lf 13872528070710259515448)) (node (node (lf 1286299) (lf 1135032463510175844) (lf 1286299) (lf 1286299)) (node (lf 4575080794195117899820) (lf 1071931485487259656) (lf 4575080794195117899820) (lf 4575080794195117899820)) (node (lf 567505785891504158) (lf 8781641049076476379150) (lf 567505785891504158) (lf 567505785891504158)) (lf 70927023808577)) (node (node (lf 6912548903) (lf 1008908577555300376) (lf 6912548903) (lf 6912548903)) (node (lf 12953526449) (lf 891816085010481203) (lf 12953526449) (lf 12953526449)) (node (lf 16175128777) (lf 8707854091473201627184) (lf 16175128777) (lf 16175128777)) (lf 3375457)) (node (node (lf 131404458762415) (lf 8264952079822667284510) (lf 131404458762415) (lf 131404458762415)) (node (lf 1925339) (lf 135805524607056) (lf 1925339) (lf 1925339)) (node (lf 140203907735783) (lf 990900778263347270) (lf 140203907735783) (lf 140203907735783)) (lf 138551552344088))))) (node (node (node (node (node (lf 286739) (lf 878300893853155356) (lf 286739) (lf 286739)) (node (lf 16040583343) (lf 8412553054010376405022) (lf 16040583343) (lf 16040583343)) (node (lf 129757137707204) (lf 8590590003) (lf 129757137707204) (lf 129757137707204)) (node (lf 140203773452463) (lf 1071965571556163654) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1204243) (lf 1026927929504596020) (lf 1204243) (lf 1204243)) (node (lf 2023609) (lf 1135039059975962682) (lf 2023609) (lf 2023609)) (node (lf 16711950549) (lf 8191237149027105013768) (lf 16711950549) (lf 16711950549)) (lf 2039993)) (node (node (lf 121508719730843) (lf 1144040762276560998) (lf 121508719730843) (lf 121508719730843)) (node (lf 106115557187765) (lf 135798813884424) (lf 106115557187765) (lf 106115557187765)) (node (lf 140202699579599) (lf 1062927585975828494) (lf 140202699579599) (lf 140202699579599)) (lf 70926620958785)) (node (node (lf 15503515811) (lf 1026943867054456856) (lf 15503515811) (lf 15503515811)) (node (lf 680003) (lf 135802303152188) (lf 680003) (lf 680003)) (node (lf 16175112393) (lf 999895882890199088) (lf 16175112393) (lf 16175112393)) (lf 3391845))) (node (node (node (lf 1613957) (lf 954870333990141982) (lf 1613957) (lf 1613957)) (node (lf 106114751783081) (lf 7084387486198430908456) (lf 106114751783081) (lf 106114751783081)) (node (lf 14430150867) (lf 1071978769118249054) (lf 14430150867) (lf 14430150867)) (node (lf 1007715) (lf 1071977666184069212) (lf 1007715) (lf 1007715))) (node (node (lf 1677910035) (lf 1144021520219095098) (lf 1677910035) (lf 1677910035)) (node (lf 8120705081) (lf 1144046261780856928) (lf 8120705081) (lf 8120705081)) (node (lf 8255135771) (lf 8707854069482969071624) (lf 8255135771) (lf 8255135771)) (lf 70926889607277)) (node (node (lf 12819095707) (lf 1135001673762045996) (lf 12819095707) (lf 12819095707)) (node (lf 103915996946589) (lf 999897533097164814) (lf 103915996946589) (lf 103915996946589)) (node (lf 15101321437) (lf 8191237158922709663770) (lf 15101321437) (lf 15101321437)) (lf 3490077)) (node (node (lf 12416589993) (lf 1080956280014962716) (lf 12416589993) (lf 12416589993)) (node (lf 8412670172895966150788) (lf 107764152664132) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8255283307) (lf 990895278289190972) (lf 8255283307) (lf 8255283307)) (lf 3506553))) (node (node (node (lf 13355901063) (lf 1008913530189774888) (lf 13355901063) (lf 13355901063)) (node (lf 7084346957107568115856) (lf 8265042159511796252716) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 14295916741) (lf 8707502788712033533960) (lf 14295916741) (lf 14295916741)) (lf 8121131061)) (node (node (lf 1261038683667218440) (lf 131954818703432) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 12819341499) (lf 1112467182413004808) (lf 12819341499) (lf 12819341499)) (node (lf 68725718556701) (lf 792711608333107214) (lf 68725718556701) (lf 68725718556701)) (lf 139104664527069)) (node (node (lf 15100797073) (lf 756690501989793816) (lf 15100797073) (lf 15100797073)) (node (lf 8523341883) (lf 84670985691162) (lf 8523341883) (lf 8523341883)) (node (lf 7315693637) (lf 1071941382300352538) (lf 7315693637) (lf 7315693637)) (lf 3473719)) (node (node (lf 7315267629) (lf 9150395794262824747036) (lf 7315267629) (lf 7315267629)) (node (lf 40136939708425) (lf 108863664291910) (lf 40136939708425) (lf 40136939708425)) (node (lf 59930498072620) (lf 8191246189211708604484) (lf 59930498072620) (lf 59930498072620)) (lf 94567664214060))) (node (node (node (lf 2013388806) (lf 1116999921515298860) (lf 2013388806) (lf 2013388806)) (node (lf 7852236853) (lf 9297996781644673400884) (lf 7852236853) (lf 7852236853)) (node (lf 12618104422856248573974) (lf 792708306576998408) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 9298276040562678857908)) (node (node (lf 837756402579759250) (lf 1135024766928781398) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 68723570860085) (lf 74772159815688) (lf 68723570860085) (lf 68723570860085)) (node (lf 9298167940976408625308) (lf 8191246159524894654478) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 140204578693311)) (node (node (lf 6778331171) (lf 837761893560287256) (lf 6778331171) (lf 6778331171)) (node (lf 70922862583857) (lf 1112511165563125808) (lf 70922862583857) (lf 70922862583857)) (node (lf 15504007367) (lf 8117459201921619902512) (lf 15504007367) (lf 15504007367)) (lf 3424585)) (node (node (lf 61026184060943) (lf 9298194926834138529820) (lf 61026184060943) (lf 61026184060943)) (node (lf 876635) (lf 120952453726259) (lf 876635) (lf 876635)) (node (lf 9298240007367613317292) (lf 8781713136357328388164) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 138551552508028)))) (node (node (node (node (lf 1204357) (lf 954870333855924252) (lf 1204357) (lf 1204357)) (node (lf 8781505959783715618958) (lf 8265105202209998159902) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16040845519) (lf 999920069864292403) (lf 16040845519) (lf 16040845519)) (node (lf 9372026984762365821102) (lf 120954869743696) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 1269907) (lf 1135014320561684532) (lf 1269907) (lf 1269907)) (node (lf 1564839) (lf 9298167925027583557696) (lf 1564839) (lf 1564839)) (node (lf 123159665344712) (lf 891787498379329544) (lf 123159665344712) (lf 123159665344712)) (lf 8389615675)) (node (node (lf 14832607389) (lf 1135043458626453624) (lf 14832607389) (lf 14832607389)) (node (lf 103916399665325) (lf 846754799298174990) (lf 103916399665325) (lf 103916399665325)) (node (lf 9371954918371161194654) (lf 792718202181648410) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3547567)) (node (node (lf 8486285992611741450374) (lf 138554572242968) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1728707) (lf 999902477677985843) (lf 1728707) (lf 1728707)) (node (lf 16712081609) (lf 882808886426894396) (lf 16712081609) (lf 16712081609)) (lf 3457383))) (node (node (node (lf 1543626759) (lf 1035935127282958366) (lf 1543626759) (lf 1543626759)) (node (lf 132504104607919) (lf 9150422822457658785832) (lf 132504104607919) (lf 132504104607919)) (node (lf 8043744303020015894674) (lf 1112519965682810988) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2007267) (lf 1071986462277091436) (lf 2007267) (lf 2007267))) (node (node (lf 2080563219) (lf 1008913531800387648) (lf 2080563219) (lf 2080563219)) (node (lf 12953526453) (lf 9298276031209849946212) (lf 12953526453) (lf 12953526453)) (node (lf 14832853147) (lf 8781650052977196253192) (lf 14832853147) (lf 14832853147)) (lf 70926889492541)) (node (node (lf 12819095695) (lf 131953878761530) (lf 12819095695) (lf 12819095695)) (node (lf 7084401006900703232156) (lf 78073915924494) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 6913040483) (lf 8117459189826991996954) (lf 6913040483) (lf 6913040483)) (lf 3457321)) (node (node (lf 11745468579) (lf 1080958479038251036) (lf 11745468579) (lf 11745468579)) (node (lf 459414445824204866) (lf 1112510067393658948) (lf 459414445824204866) (lf 459414445824204866)) (node (lf 15906726115) (lf 103362683600956) (lf 15906726115) (lf 15906726115)) (lf 3416479))) (node (node (node (lf 21991843241990) (lf 1116999921246863400) (lf 21991843241990) (lf 21991843241990)) (node (lf 8855301943827497287824) (lf 1117024660526923820) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 16443416773) (lf 6936669400828223897608) (lf 16443416773) (lf 16443416773)) (lf 7852564565)) (node (node (lf 17044376608787) (lf 963886881576763476) (lf 17044376608787) (lf 17044376608787)) (node (lf 138001394393243) (lf 792708304630841352) (lf 138001394393243) (lf 138001394393243)) (node (lf 558497487125119004) (lf 8191201123528620867598) (lf 558497487125119004) (lf 558497487125119004)) (lf 1139548161054703836)) (node (node (lf 15101075613) (lf 837755296490422296) (lf 15101075613) (lf 15101075613)) (node (lf 12953575611) (lf 882803945067020336) (lf 12953575611) (lf 12953575611)) (node (lf 15369789637) (lf 8117414165925346115632) (lf 15369789637) (lf 15369789637)) (lf 3391803)) (node (node (lf 499757) (lf 9297996768450533867548) (lf 499757) (lf 499757)) (node (lf 1477220814650114056) (lf 990900781685899334) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 139104396091627) (lf 990899676335702084) (lf 139104396091627) (lf 139104396091627)) (lf 107214867136570))) (node (node (node (lf 96217938927759) (lf 900827139535339566) (lf 96217938927759) (lf 96217938927759)) (node (lf 16443220149) (lf 9298185932829023305780) (lf 16443220149) (lf 16443220149)) (node (lf 14967038103) (lf 8781442887394336833544) (lf 14967038103) (lf 14967038103)) (lf 974935)) (node (node (lf 981886983952621714) (lf 131956429316192) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 35738221977629) (lf 990866690986631176) (lf 35738221977629) (lf 35738221977629)) (node (lf 69825498701911) (lf 990869989521752078) (lf 69825498701911) (lf 69825498701911)) (lf 1148555360443547838)) (node (node (lf 6778429485) (lf 837768490630152216) (lf 6778429485) (lf 6778429485)) (node (lf 11806492703664705601584) (lf 96765613596720) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 131407143526599) (lf 891809491833110576) (lf 131407143526599) (lf 131407143526599)) (lf 3391829)) (node (node (lf 11879702695) (lf 9372062967922403770396) (lf 11879702695) (lf 11879702695)) (node (lf 1794253) (lf 122052099571763) (lf 1794253) (lf 1794253)) (node (lf 69826438291503) (lf 999907975236288582) (lf 69826438291503) (lf 69826438291503)) (lf 107215269134360)))) (node (node (node (node (lf 1335431) (lf 1035935127148740636) (lf 1335431) (lf 1335431)) (node (lf 288257317273960488) (lf 1144046257351671838) (lf 288257317273960488) (lf 288257317273960488)) (node (lf 6443114568) (lf 1071977664975962163) (lf 6443114568) (lf 6443114568)) (node (lf 132507192107185) (lf 1071986461069115472) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 14295670941) (lf 954870335869190202) (lf 14295670941) (lf 14295670941)) (node (lf 9076653869361316282518) (lf 1144046259633373248) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 136354475966664) (lf 8781541966586139164680) (lf 136354475966664) (lf 136354475966664)) (lf 16980599003)) (node (node (lf 34636696870927) (lf 774704907478728732) (lf 34636696870927) (lf 34636696870927)) (node (lf 139100906021037) (lf 891811142040076302) (lf 139100906021037) (lf 139100906021037)) (node (lf 1843297) (lf 7305757414586021543962) (lf 1843297) (lf 1843297)) (lf 3391763)) (node (node (lf 3825606697) (lf 6862900449926877265948) (lf 3825606697) (lf 3825606697)) (node (lf 46184320770114) (lf 1062952874139287612) (lf 46184320770114) (lf 46184320770114)) (node (lf 1117024664420122792) (lf 8781532987974186729532) (lf 1117024664420122792) (lf 1117024664420122792)) (lf 3391859))) (node (node (node (lf 79187223900077411688054791) (lf 1144021518340046878) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 132503030833321) (lf 1117024660258488360) (lf 132503030833321) (lf 132503030833321)) (node (lf 12544308438262509879364) (lf 5682236760618164142088) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 2056419)) (node (node (lf 14429642899) (lf 1116999922857476160) (lf 14429642899) (lf 14429642899)) (node (lf 16711688377) (lf 1144052859924365436) (lf 16711688377) (lf 16711688377)) (node (lf 14698569883) (lf 1071931486695702536) (lf 14698569883) (lf 14698569883)) (lf 68726792364093)) (node (node (lf 122606218076303) (lf 131955623592020) (lf 122606218076303) (lf 122606218076303)) (node (lf 9298010295745849426076) (lf 846761396367941658) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 15369789603) (lf 990876586591518746) (lf 15369789603) (lf 15369789603)) (lf 3391797)) (node (node (lf 102266259734690) (lf 8264925057125391384604) (lf 102266259734690) (lf 102266259734690)) (node (lf 127008023060679) (lf 1112518863486812228) (lf 127008023060679) (lf 127008023060679)) (node (lf 16846282987) (lf 8707863105269526151228) (lf 16846282987) (lf 16846282987)) (lf 3359103))) (node (node (node (lf 110512261177481) (lf 864785690951942188) (lf 110512261177481) (lf 110512261177481)) (node (lf 483379) (lf 9150395804158429397038) (lf 483379) (lf 483379)) (node (lf 14832804037) (lf 8117261021547782684680) (lf 14832804037) (lf 14832804037)) (lf 16712114389)) (node (node (lf 261225272941174802) (lf 131955624009812) (lf 261225272941174802) (lf 261225272941174802)) (node (lf 9224227824150620029082) (lf 846775145363636232) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 139103322218653) (lf 882783597659455502) (lf 139103322218653) (lf 139103322218653)) (lf 1139544861982818492)) (node (node (lf 123158188507292) (lf 131951864545304) (lf 123158188507292) (lf 123158188507292)) (node (lf 12819325103) (lf 891809491229130800) (lf 12819325103) (lf 12819325103)) (node (lf 16443547845) (lf 7305793455477668479024) (lf 16443547845) (lf 16443547845)) (lf 3375425)) (node (node (lf 15906250925) (lf 9150593952646429409308) (lf 15906250925) (lf 15906250925)) (node (lf 110514274869385) (lf 999907980940656710) (lf 110514274869385) (lf 110514274869385)) (node (lf 139104396091565) (lf 107760730112068) (lf 139104396091565) (lf 139104396091565)) (lf 117657408553027))) (node (node (node (lf 927837190414786694) (lf 131954482987054) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 417831) (lf 1080969476167958586) (lf 417831) (lf 417831)) (node (lf 9076798001593970114710) (lf 846751502105542664) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2023639)) (node (node (lf 51131384569883) (lf 1035953271707844708) (lf 51131384569883) (lf 51131384569883)) (node (lf 68723570810909) (lf 1112511162878771208) (lf 68723570810909) (lf 68723570810909)) (node (lf 69825364418591) (lf 78073916162062) (lf 69825364418591) (lf 69825364418591)) (lf 70927023841377)) (node (node (lf 54979071410216) (lf 900822184887795736) (lf 54979071410216) (lf 54979071410216)) (node (lf 106115557171377) (lf 882808885621522483) (lf 106115557171377) (lf 106115557171377)) (node (lf 16711999717) (lf 1071953475720052784) (lf 16711999717) (lf 16711999717)) (lf 3408215)) (node (node (lf 97318524477583) (lf 1080958479172468766) (lf 97318524477583) (lf 97318524477583)) (node (lf 1925327) (lf 129749620490291) (lf 1925327) (lf 1925327)) (node (lf 69276682469422) (lf 8191345269503022563398) (lf 69276682469422) (lf 69276682469422)) (lf 125357412614168)))) (node (node (node (node (lf 1597603) (lf 1135014318951071772) (lf 1597603) (lf 1597603)) (node (lf 35187660783656) (lf 6862999535715749363752) (lf 35187660783656) (lf 35187660783656)) (node (lf 6443114568) (lf 120958292590684) (lf 6443114568) (lf 6443114568)) (node (lf 1007733) (lf 8781650099156684619868) (lf 1007733) (lf 1007733))) (node (node (lf 116560313335940) (lf 1035935129162006586) (lf 116560313335940) (lf 116560313335940)) (node (lf 3825639449) (lf 1080987069293789256) (lf 3825639449) (lf 3825639449)) (node (lf 6376087635) (lf 1062924286098538504) (lf 6376087635) (lf 6376087635)) (lf 17114816699)) (node (node (lf 10551960982613777399830) (lf 900814493138354220) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 139101174472885) (lf 135799216144398) (lf 139101174472885) (lf 139101174472885)) (node (lf 70925010313297) (lf 846761400931418138) (lf 70925010313297) (lf 70925010313297)) (lf 3473689)) (node (node (lf 97318121824393) (lf 9297870667660967264284) (lf 97318121824393) (lf 97318121824393)) (node (lf 8412670172896167502018) (lf 135802303545404) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1117024664285675688) (lf 8191246184813662093372) (lf 1117024664285675688) (lf 1117024664285675688)) (lf 3408249))) (node (node (node (lf 13355786375) (lf 878307491728326696) (lf 13355786375) (lf 13355786375)) (node (lf 106114751733905) (lf 1080962878158569516) (lf 106114751733905) (lf 106114751733905)) (node (lf 14295916741) (lf 7305550239107557474312) (lf 14295916741) (lf 14295916741)) (lf 2007157)) (node (node (lf 963857191810515078) (lf 963880284506996808) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 67624193450011) (lf 135801497608240) (lf 67624193450011) (lf 67624193450011)) (node (lf 68725987057755) (lf 7305703364793423233038) (lf 68725987057755) (lf 68725987057755)) (lf 114852565098911132447113276)) (node (node (lf 10671595665) (lf 136355549151352) (lf 10671595665) (lf 10671595665)) (node (lf 4362592287) (lf 98416626106394) (lf 4362592287) (lf 4362592287)) (node (lf 7315693667) (lf 84670985928730) (lf 7315693667) (lf 7315693667)) (lf 3522869)) (node (node (lf 128655344124066) (lf 8264952078723155656732) (lf 128655344124066) (lf 128655344124066)) (node (lf 8486466154191170060422) (lf 107760730013747) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1941613) (lf 1062952874743267388) (lf 1941613) (lf 1941613)) (lf 13087408152))) (node (node (node (lf 900812293645844612) (lf 963877534184423468) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1532083) (lf 8412553066105004310580) (lf 1532083) (lf 1532083)) (node (lf 52232641470535) (lf 693629117995892744) (lf 52232641470535) (lf 52232641470535)) (lf 16980549813)) (node (node (lf 405355854314037266) (lf 1008923977362178134) (lf 405355854314037266) (lf 405355854314037266)) (node (lf 35738222026781) (lf 891787497708085256) (lf 35738222026781) (lf 35738222026781)) (node (lf 8265136760400524181660) (lf 8781532962685419290638) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 115457138711704186634616894)) (node (node (lf 319523) (lf 837756396002066456) (lf 319523) (lf 319523)) (node (lf 17114325167) (lf 135801497845808) (lf 17114325167) (lf 17114325167)) (node (lf 13208400242012121219142) (lf 8707746005082144538672) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3522881)) (node (node (lf 1433647) (lf 9150611967044938924060) (lf 1433647) (lf 1433647)) (node (lf 1646789) (lf 1071965574978715718) (lf 1646789) (lf 1646789)) (node (lf 9298240007368016167084) (lf 990899678751719492) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 126456924602470))) (node (node (node (lf 97316511015049) (lf 900827139937992756) (lf 97316511015049) (lf 97316511015049)) (node (lf 1515699) (lf 8486529196882861523002) (lf 1515699) (lf 1515699)) (node (lf 15101255881) (lf 846751505326768136) (lf 15101255881) (lf 15101255881)) (lf 1693419988264583224)) (node (node (lf 12684861595) (lf 1144039662764933220) (lf 12684861595) (lf 12684861595)) (node (lf 4575080794195117899804) (lf 1071955126732570632) (lf 4575080794195117899804) (lf 4575080794195117899804)) (node (lf 140202833862871) (lf 990869991937769486) (lf 140202833862871) (lf 140202833862871)) (lf 70927023611969)) (node (node (lf 6912598055) (lf 1026922976333217816) (lf 6912598055) (lf 6912598055)) (node (lf 869299194305118384) (lf 891816092325429308) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16175128745) (lf 8781641067768174051376) (lf 16175128745) (lf 16175128745)) (lf 3440993)) (node (node (lf 131403519221903) (lf 8486313008707584557086) (lf 131403519221903) (lf 131403519221903)) (node (lf 1053962173398220994) (lf 130849266335795) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 132507192058031) (lf 8707863110767084290118) (lf 132507192058031) (lf 132507192058031)) (lf 139651063988248))))))
set_option maxRecDepth 524288 in
private def p32796 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x39520d9c01b036603b27e4c3db00b53eee6a68e6f1b363eec6654fc78222019a7e2c52d1d053f0e20583fe9f0312b47c04fc18232019a768c38d07a63b427ddc10b00c63eea7dfc1a900b13eee63b802b00ce04447dd8fbd9e2e3462741c4011d053eee63b802b00ce044408c8fba80c7020c1ed80629f7736a425485291d8710247614e6f9a9a3eb46d58faf1cdd3ee6040852d1d0e11341be81551c62010c0fb80771f6f0fac1fa84de9cdf31dc6c783c71cdd3ed62a785570c793ece1c58449074d3ec636d85f49dd7104425485291dd53ebe1c583df1da13c062098f009f5b020c7d5c3e500c53ea634c81bc9f4f04440aa4f9d80763e727d2c37503fa093a7d1c1910aba16627d0c385076211742968449091d3e7e04180629f3b00f414b4f9b8b4617d2737c3851cdd3e6620784a90a5214327cbc3c508353e561c58ed09f27040436b4f918792106a7c7c1191b513e3628e841c9f17077c0dc406383520186030800d00c53e2632d86d09f0f16e40fa81b89f0b1adc2664e4f84fa18ac72787429f07010c10580769f0312ac31e4f7f87ca016a7bec1ab052d1d2e13e87610e953dee22084530c793ce62dd8f389ef30a5c021820100f53dce32986d0971b12d409b8f7297172e2c5c682969eef0e3c1ff4d919b221ab46cc4e3d84be38f27bac8af11761bec45b4f7381d2005403a4f71824a3c5a7b7c69d0ddd3db635b85c89ed71a1c24b4f69840a0a5a7b3c03906b3008c02c42d784be0d6416b4f65802a3d8e1048e3a9ec3097c16b4f5f841216e40dc4f5d8d5e1adc67f4f5b84ca027a7acc5bd0c793c4607a8f111a313c8629484a91e413d5e2dc81ba9eab3d446d54f539b4e3d463568dae8f2f1e5c3154f4f832208627a0c2090b723d02395c7810e553d361c583e31da13d267a4863c8ecf1e8c3b34f4b8f421dfa7a4c3910b760ffa7a3c5bd0b7618f27a2c2091e453b6e2548eda8b6b16dc2da863c9e87115c2734f41837e005c03d4f3f871600941f083a29d47005c0df476f9d461dba79ec10b09bd3cee25a80ea9e73058c0df4f378dd2144279ac699037d3a162008e849e670e4431e4f318a361332797c09f1e5b09940bb4f2b856a0dfa794c431099d3c9e10482bd1e4b16e40ee81ba9e4716e43074f21889a137a78fc5b9037e007c1ff4f1d8b720ffa78dc4a90a213c6632e86d09e2f023c36b4f15807201f403a4f138b7206fa788c08f1e1f12d407445158cee19cc28a4f0d8cee19cc2854f0b87e208040b081b89e1304ec1af807a9e0f0fc41f585690c321832782c44d09c13c0e0408f0183fe01da77fc3df0d0e125c1ce85949dfb1c1410e4efb859603aa18ec09b063a027a77cc02500bd3bde228809a9deb1adc0e985c89de7098c13080209de306640b842d385a61a8a777c56907aa0ef2776c20900ed3bae098850c9dd33b9c0d182969dcf06ac02f4ed1804e10047684e6d880a39b2718c12b025e0a5a289c17d1c61143e28983f50a1d3b961fb83fd0a193b8e30085fb07fd3a7e339835b1d3d1bbe33986ee9dc31a643684edf804a0f841d24edd850a0a0409e4edb8a52138a76cc35506fd3b5e2c88494858b095c06882c49dab095c16247b78f721eda769c4a302320362768c44907413b3e3368e308ebf1d7c3b087b48e731e8c39c474d8f721d32766cea104d13b2e2a6863c9d573aac1344ec9865a1782763c67309fe1bbc14884769d8b3a94134473f84ae0d140688669055a02a439f4ec388da1432760c43d0c793afe21e84de9d730d7c3064ead8cb63ab273bc2b506aa09041bf47758cd21914721867f1d721dd239fc11f04fa39dc394470f8e1e1cfa134c25504d13af633986930dd53aee3d7876e8e8309f433f87411d731ee43ce4eb7855e0dfa75ac5d70da91e863d187a09d670324758c70d0f4d3abe34986d09d5b17443684eab8e6e1e7a290c7230a421c3c3c14ea9889a0282753c65f0da51c763d1871c8ef31de43c7c7930f1d3a9675080c49d471ebc38d47958e320312388c7110f2a18aa750c71b0e6f1ebc39b4e9f8d3e1bba74ec7110e8209f23c5c7b90f153a6e0628e4d84fa393438c436b818a0dac38e87a30eb53a6631d82968e5f0aa40ce80c90e5e1e4c38f4e978ad60a5a3abc75706d53a561f2805e9d270f145704721817e0a5a386c70d0e413a4612f86730d3e18f2138c25d04e13a3e34782c384ae0b0a746c3ab19013a2e3dc87749d131a4c3764e878a5a042c0ad46d7895e03a236ac6d70c5a1b52559ca9315661be455a4e8582163a0e22b84de9d0304a473fc08f01d139f61aa86ee9cf711b41dd4e79851e0dfa233c66f08cd39de3d18744877b0e341de47bd8f7a1cce3c987329ceb071410d4e7383ea1832738c3831cdf151c1cc4429885218f2736c5b307fd39ae2d683fe9cd3058c31e4e67896218f2164c2c9024e039a732c6c70c79398e0198e6183ce01a272fc4b507fd397635b85ca9cb7066472cc3c71caf00b40294e5583e601da729c1a900b93946231862b0eee393e3d787969c9b1ee43a04e4b803e005c2b483bc9c9300cc0344e4786c21a4c7204e458676095c16e82c29c8710842314e418ce614043774e3f8cea060c14b4e3d86b61a7c16b4e3b882601ea303c6730c0e38e60c585729c6f08d40ee4e35834e068414b4e338cda19bc5504e318a5e158233dc6690cf5) (ReplayFast.packedGroup 6 0x36a468c849b1c86369c07a8dab1fde036c2d182bd1b5a082478984131e4a005c7814f539b56390c6d3805d19963d4c6a681cd1fd236b47f185a1041238ec00b8fdc9fff184c2878ffd8aba11741da4fe999963d4c6a681cd0b463f8a788c411081a3c427a9cf0501023d4c6d64fbf87ea07cc03c4f538b4607cc0398079008a1044788cd9b1b52067e1c28ff480bb3fa478881111c86369c6d58b83170e3f34011805d00d6019c0ef80290066366c2dc8f25071a102c15e819f1a3203d47a8c49d01b5067e07e808f01ca0b5404d809900420ffc3328163080e111c31e405d82223f340118da717062e1c041805d01e203d468c81270246023c0cf809b00b201847ce837d090a056a02ec1111f9a020c011805d07ce3d4468c80fd011e026c2188daf0d5a133a7a8c1f501b60af478980171f7d3c460328e431b4e36ac7a88d4d039a3ffc07880f51e2234646d4808f09363d4c8018517099210c436a809b00463ff2801c065093636bc0aa851b010a1324011843101353ffe7a88d4d1b5607347218da71ea617241f38fff099d3ef607e8fbc9fff36ac7a88d4d039a1734218853b1c861b547ff8edf0a8e363a7ffc0651ffb02140ee89269eab00440dc4f539b56390c7a94f519fd2390c6d38dab03a23f8c2d081f51ea203c407a8d19011e39fc07383f507de12dc7fe8f550b993ff629d85471b1e009c30c83a70c1e183422d85651d213d466d38fff03a23f8c1f38ffd1a3239fc1f78f510b9a133c29d85470862363c800c3df073d3ffe6d380fd1a323ff60e88fe30b4207d41f38ffd00463d442e684cf0a76151c2188d8f07c60e927fec1d118ee3f3401581191b52103c7a885cd099e14ec2a384311b1e009c30c83a7074a183478383c30aba0ecc6cd4ffb8a3636ba7fcc55d0b2901760888fef1a32020c5c18b870252049c0918da9033e126c1f48383070a363c6cd8025007e0f5c02e4fef893a3fbc06c4fe99b5636b47218fe91b4d3fde33282709feb126c1f44ff38862132a7f8c49d01ba3fbe00483e89fdb0f8c0304feb86fa055a7f4c5a303a23f8a7f3c55d0db217c27f2c0fd1a313f8e7a885c89f6710040138fb29fc316e47efc40b1fb315a43064fcd98ee3d9601580669e87102c1dd4f378aca14e2782c08103fe104c03c4e6f8f46366a721cf651e6e332c72181251a3204c46d484a31cde0844085852d1b563d0c2d18dad04123c9416b86a10d323c127a1c3e90b920e0c3528d8f08023d0a7b2c52d1e6e332c7378e43021636ac7e68dad08263c5463b8fd91eca1b5a7ecc2091a32104c1088e3b002e00a40228d9b070a3f646d484a307d216847eec1dd03713f66254850d08ba0ec41e38e831b1d3f3625e85a30b92171c35286491fb2077c7e686d7095e005427183eb00f53f6610e821b0bea0d0415186f90d160db43afc75f0d793f3668c81df1f9a36a425183e9070a366c7ebc40d008a01ea7e6c4a90822144476d807b1c7a0fc47514f379e6e0444737821100ce01ac01981df03ce366c6d685b91e4a3f341088f250b72102c1c68fdd1b553f362058e3d1fb13cde2968f369f7b023c04d4f379c8639bc0858fdf1b5639bc79b8da91fae36b4108810b03be3c947de82bd1f9a128c033800101bd063e2b5818e9e6f042c7218e6f0a523cdc7efc21d1fab0d940ab4f378a5212a46d5810b1cde3f546d6840f0a2214347ef821103be16e47928e3d0dae003c00a8f369fab12a42948fd50a221b647e74fdf80ca084404281549fbb03941ff840103ba363c73881b90786392a7edce9f1fb315a43094fd78b46079c7e7806900d613d400283e89e6f3cdc22e80331c920ec41da81df078615740ab805f1cee18327eac40f081236b47318d9a9fa704647698fd18002019a7e7c5a303ce17d27e6c111019a046471e8da91ee314a4254840f0a213d161ec83bc9e8315a41de41a5808a1d820cfc19f034a0a5a79bc46d1b353bbe206804500e93ba601580689dcf38f42884e7b88263d02721cdab039a39ba5c6c0231dd11ee601c805a8f5f008c77347ad881e3cda289c66d0a251e8e2048e7a8ac719b42b1455f8cda157a2b0c66d0ac11e6e1c1839687370e0c1cd439987060e62160c25705811186337846088c719bc23147998cde390a340c6690d0119f6334867c8cff19a433f44658cde119236fc66b0dbd1b8633586e0876b0e141da43af870a0eba1d9c38507650ec61c283b08f2f03f47b8479388263d123c0c41117191d862058eee8eab1d843aa47318ec21cc2391c7610e451d163d187448e2f1e8c38b40378f4600da3bdc7810ef51dc63c087708ed71e043b547278f021c9a3c4c7930f111da63c987688f0f1ebc3cb47138f5e1c4a3a7c7af0f591d263d787868e8f1ebc3a7408b8f72022a315c79b0c551d163cc862a84fb1d2413e47438e8e09f238bc74504f91c563a1827c81171c5404547138e2e022a01bc713006d3eee01283a29dbf0e2c76f4e898ce63a2273ec6731cf90f061c683c087730e341dc46eb8ce61baa379c6730de51bb633986ec885f0e3c21743a187160e82378c6730de138e633a8e388ae719d42b943bf871a0efa1ddc38d077514e61c88538873f0e2c1cf43a787160e9a1d2c38b07490e8e1c583a29c97102c72544778cee11da7c1c4131f0538ce3348e329cdf39bc6cd8d4d1f763f2e0408045081a)) (q (ReplayFast.packedGroup 6 0x14dc6c783c71b4e017430d85b303ae31dc72481df037600ac033811101c641b41f78e7f1a3203d44ea506d8c36178c2f08699209b154c36945378806413211acccb1d7e31dc02e8537046a41ae6a690031dd236b40ef8fd98b5a102c30a8fd8846b01742028c770056038c5c18b870c3614b47d5906509be138c21e844b0d8218f42d785670bc2166411a823302b5419625484af1b523f0468c4fc38b5a3f0a29bcccb1d7e31dc02e8d9b20ca14dc6a690698332395a29bc5371b35419620283c720ca363a833c05d080a41962aa8449073d3afe1ec8ebe8147099404ec0a3001e0272831c19900a5418677481df20bf16cc0eb81b8a0bb000c0b9505b824a01ea82cc1191a313efe25b863c9d7f31dc75f8ccb07be3efc6c7504781023c140ff8f83025e04ac7188e3506fa093a7e6c4050bba3dde36386c11f023ddc31e4fbf9b360e147df8da70f023f327f5c1251fb93efe6cd8fcd1f732e1c5c180e31f713eae20285530a9a3e0427184df0d823b027c7c1251f7e3f723c0c0e301021e041f480e30f0201742d081d703e606ec0dc82bd002e01cc08881251a323c4607a80da9d7f366c63b83df1b1e3c446d68fcd18ee00b4033811101c601740eb8ebf1f0d3c460168067022239240ef80e300ba400c6a685b303ae06e475fc01b0022026c04c8453090a3fac138453780ba186c296840501c62e0c5c38e4903be16cc0eb81bb037217842f186990a6e154c31e8f811d7d3bde0138ef681c7038c7c7803f1e22411c6658fab1b5a412e2058f40a08f3e3c78880e31fcb01f401187b89f57038c7d58f8f1e2200fc7f280831a9a079c10d81912057008c02f4fe581c63e3c01f8f1120753e3e0718d9b1f1e332c03e803920760f940714f8f81c601742d98b83170e00cc8158d4d00ce392408881df03ce36b41f286151f1e05347f28da9081e3ffc30686e30aba15941da845d091e1254286865708513f960198fe500cd3e3e02e902b1a9a39240f38dad03be185407185b300660f94033806103563e3c81dc02300b53e3e5c18b87002e3e740df835b05a2183c68c840f1f1d40ae7d680e2a02b104c104904e9f77100c2aa8fba9f1716cc0eb90289e230f6c07146bb899e132c28d86ba81c731dc7d5805d01c616cc0eb8d4d03323c446cd8f8b081a0114828904e9f1731dc02e85b301c6075c6a68f111b36332c8018dad081615a430a902b0c193c46078819900ba396c72b8d8f07860e2c201855507460e7c00684310892369c7c58dad2006332c788904f1fb7077c73a4f1188223c446d483e71ff53e2e30a9015208e1772071c0e31b1e412c7c58d9b08163f6c6658209008a413a7edc05d18ee3e2c6cd903b1a9a102c2d98fdaa077102c2d9861703ea3f627c5c5e900ba16cc63b83c707323e2c665903b1f9b396c6a64f8b98ee00b45c08b851c923f347c58e5700a20ecc0bd8349015e0aa48178512a09731dc0718d8f1b5a412c6a690031996396c6cd840d008a413c82bc1df20ab066473a504f80ee04fc03d504b9b5a01742d98fab18ee412c6cd838d1f96332c0858ee91b4e077c0dd81b9002e186c1ec904f0f4617b4829ca530de70d6c34f86f2a09701742d98fab18ee2e0c5c3802d078e0e641d9853b0c3617841f5904b199639240ef85ef01fa06ec71e8a529d97154c765504f871a0e0c1ec87a31fea36a2821c3eb07ee178281dc081207540be3c7874281c731dc7d5805d0716100c2d9904f205e35340cc90431996103402283ff20a206ec03d80e3017141460ef821aa08731dc6a68403200636b42aa9042a09f01742018c771b3600b48178d4d0332014c1e1904d8aaa11441cf502fa05e0172825c0810c36412c0d381a11c6201d403c804103f60a5a825c08104a2092c1ba814106fa07dc824c07500820a5a823c6a5099d41162d690438c2a17827d5cfab1996070402e81c51a9a16cc0f980810372005c03981410c360932820c08701b940fe2088510a0773c1430b81ff0282093281bc43f089e18f2819c49d01b940ae0ef90329f5740ac6c781c100ba07146a685b31f56020c63b90330056077c03381b9206e005c00f8d9b07b21e8c6d48fe582323f927d5d02b038a35346c78fab207540f61e1805aa07701742d981c51a9a07045c18b8718ee40cc0ef81b90036005c0b08fcd022240dc6cd861b049609340d38375052e40e623880bea06f0f1c72b816b073140be2d99028a05740ac817503586ae3d82815c05d0b6640aa819cee918ed40ae815805ca063100c2ac85e50cba0e9a817c1c51a99403e0128451201d40b632e86d2a0570704814c4030c3615542f04f8b80660e14005806902ba3e2a813c6d5124d02e635082d6816b02d405c8020a04b14b4271502388920e82810c19104353f6e015806903be3f6c0dd501b8d5a17327edd01b1fb5407e00a805a9fb7396c7ed8d9aa03b3a7c309501b881e066472d80531b360f0c23690198ad20ee280bc3a3074210fc330854f0c79397e2078e5ea02b126424d83ff081e36a2809c451074140460ef80689ff73fec265500f87c20e82806c03f0041402e35685c8a01311b41dc500787863e523c0c49d093634643c08da8a00b066410d5003805639827f4c3e5092d3f8e3c3878c9fbb03f473f4f538a561432721c6830b6936ae0f8829680bb01746658e431b4e3d4c0888131024a) (ReplayFast.packedGroup 6 0x19f2070c0e11ec205628b4c68f068a430e861879ca2cf19dc3388490816f02dc010516584c2058c7c051638aca18328b0c6750ce6184a8afc1c5039e354a8aec02b00d9456e2258f80a2b31edc3be5157804602128aacdd10232335a85cc64721711ed638787b4a2a70ff41fa91518cea19cc304514f806600ac632514d8056014a8a5c0110379452602383bca28f267c4ca82e7132d45165948e4917b1450e7ce805ea283003c00680be876f11dc1db8496a27f03fc895513d839a172289dc1110a1944e607a849d01b144de3cd84190862145c27044e780660eca270c4e107de139a89ac3f1037d44ce36d84faa26300cc1d847b9804a0f5c3dc4fa78a2e3e9a897c5b3037944b61358098a2570fc41f782cb225303b4893c01b0379449601683b0a247023c3c1c2cb01d9179e321867a8bbf177c1f885e68c471c8c3c14463815a0a7c06287190e363a2c39b84630c4609a2890c0211de6061414b511f8d2a1a5c1ff511d804e41ee1e9907aa2370f7401f904aa2330e2c20083fea22f1a4c36751158c8e19fa7b0c34f1ec1444e022840d00ed444632582a505e209a2887c35f0c063a22886c65f0d323d841408270a2171be4884c34106d9441e2fe86f085af02a406240e181c20b5a882c5ad0bc5440e34986ee9e63126c79851018952103c1ff50ff8c2e104c30650fd8a3243ee24d84f8882f146420b50f98a3e105a87bc6a509b943d635285e2a1e73b9428583610dd943c6040813102b1411e30c9046a1df0ff42f050ed820212bc26f50eb87fa137a874c6a50a2e1372873c0f5093a132a740c0fd1d01439633885968e8b179c2f086950e89438e2aa8fb2a1c3155482250df882204c403a47138e261c52782c1311e0940fe098903e8eab1d543c850dd802a017a86dc5ad0c1d43663318270a0d716e483550d78d323d8286ac1c72145434e7be8058a1a3005404f50cf802e06e2854c4b32151433625984b10aa1432e3a587a8a19312cc1ff50c78066019a862c4710775430e3a682c2a1830f9403050bf87be404a852c451214942f60f3806aa17700fc1c683db0f4542e6150867ca16f151c80d50b589c6137c32e86950c7942ce1ec904aa1630114857c38d07b21e8a856c69f06b61bb2855c1111ec915462a885590c7942a62de83fea14f1124852c3d30741428e2a390889f2b0f5c7ca50a18a4e137284fc4050bc1427613281709efb068c7be509b895239b2106c3951161082e105820d052d426629384de9ed308047b4413b827204ec14b5097894642562d183e8a1270414848c08f01d9423e239842ea11b15741da4f2d809a3cb2845c54703a242262d185c6a10f128c06c50858082010c14b44a7894a129c21c90838ee218aa840c5b107fd128625083e88eef108423184391d761dda83fc403201d41ee2019012a0cb151c1cd4fc39d3a1cb40ce4fbb85a20b543764fb98c1e15d43094f9f871a3f0a769c555073d39be02482969b53023c6d3c0231b37113404d4d8f88d210ba6a6c445085d116620286c708b2139268cc5ad1cbd332e0158050970f16e472f4b8386ae083a11ac51b0991038e2b4859880bb08d483d80e317062e1c7cf805d199600e403e80610356068c7dc405d846a038c6cd81ab00ba005400686ba80bb017411a907b1f76363c6cd81ab0706038c0118d4d1b4e1aec00d801d010e023c68c849d01ea037476982bd1b5239bc72483e903be16840df4d4d846a41ec7cf8d4d1b3607140d58191089a017420280e3013a099413881710d8e000c83284e4a0fb1b0431e85b10ace36b60b185389b3708d483d8f9f1a9a01747dd8d8f01c6008c02f8015007e026c04c8d9b08621994724839b04e2079c29d82b31b5a18542cf507b87ca08d283cc1ef037141de08c806a9fab04447ea506d8132199404d4ffb8d320b5a7fbce9d0e3203227dcce3100e63e0e0a98f0386a20dfa776c13108223c5275fc07d08263e0c7188f149ccb0fd478a4c7780fa00e45c2c4131dd92e06226809c8f03104c78145b18b621d162d7863c8d7702647fb809a8a930ecc0ef855d0c19109635284c8846b038c02e8b83170e31dc75f82350f0235347328da71f72366c1c6840d008a0eec1de845d0ad2159c6d685371b1e0e0c83687a308d636a424d85b3038a06641f485a90b5641bc1cd853b0a92109404e84530c7a1aec07a8d19011e41ca35dc49b1ff5109624d80e300ba16fc5c18b81170a2e1c1328171000e10943a287b10d7603d468c8125011e39fc073807b20e60fbc0d8863d0cbe179235dc49b0d7541be21883951e5b3cb404e506d81c607140cc80530f36000c21880a3814605c27dcc7811a9a41bc02e4e6581c601745c18b87080a3ee41c6840d008a0ef41dd85670a5a11ac7328f810d8e112c2734e65880a0ffc27185b11cc9419e7c0863d0b620ffa7dcc7811a9a366c8338e5b1b1d1e063c08fcb1b351e067dc8da7070a1e02835c209037d10ae1c5840307fd08d675f8c7700ba332c11a906d1b3641ac8368d9b085631da83ac6530da541ce25c82d501d941c6306906183be3ba2215c05d0c360e3401580e320c2019c00d801702221e8c2d981d702c636a408c8d1901d20fd41f7842b0aa6178282cc1d70bc110ae1c68b83170e1e8c1dd8da9085618f403384b920b141b663b805d20da3534837ce5b0a6e363a836cc7700ba))) (q (q (ReplayFast.packedGroup 6 0x36d65ee8daf80660e146d2c25b04b2002a6ccc25904aa05c26aac05f032205c268fc4a921410b2607f82c899a7075416381f1036d31fe2d98b9f858e06ea5cdc1e71ce911866d7846118fe3eb491c8cd308360f0c2308c7f1aaa2e6c6cc83c51b4a00fc88d90bb1b8236ec0f391c7083a01ac83b8db50a2e044468f8f93095e0404075800f02ae017c1a78f2a973748e4669846118fe41fc20e92351b76145c6aa8b9f173642ec6d280331c92398c03381df1b82044420785b91e4a45ac7ff8e3d0dc612d481b850d1dbe11a42ab8e90a473106c1e1846118fe48e46d283c51b32009491dc03900fa016a91cc46118fe00e420d83c3173e2e6c20683bb08e201f478a8061246f04bc7be4e53804a0f8c729523588c231fc28c8f4d1b693b8632f8ee0a467007c0dc5231878a39c2915c05d240b0f2c738446188c2366490283cb1b5d481620d8daea36f101426f509f9c6a0942804c5b3213d3cce23683d920311eae02290b28d7b1c443d586bc9b7f0e3c7994b9d88360172230d2311b4a11849178dbf009601745ce8d55010a07342068045201236ec8e3841b1b6a0f0c1de85691f663704808c53b211140265ce92311b4a012c2308b9901092e7602e92311b4a118420d83c3173a3704804808119a540269178dbf00ba107428b85a324623694015806702223f9c6dd9205238e347c6da8401089243b27f3c40908da40247f3850e973b2e7c5cd840b239a40643b085690c32334c2368015001a00a40348067240a077c0888d1f0c1618348db80ef06b61a6c3774b99808a469a230c3df00ba48bc9188da508c2370420591cd1c9616e43b085690fae334c01481dd20211f5e2dc86191ce511869178dbf03a236945cc8b9d0b46171c2e4853b0a8a14fc7d9922b1b6a0fa48e386a9070e36ec315846d0ef611843eb522b8b8e172420e853b097e48aa918cf9100b948be2aa845124593a0625a8e80a45b100c800522b9f6636d2914d02d073d489e25781011f89489620183d31da5429e2d981b881cb100485340b981ca02e2911c3c722614886236848ea40b01949028066a02340440dc46118a763eca305c61107ee182a90fc08f01cd4876237850ca4371bc474f8355066948663288268a42f0d4c05d813ca42b02b4062521381523b340605211809a0672907c64d04d14836157920b8cbe09c2904c35f0de1481e34586dea40b334c08c8dbaa40319f48fbc6bd0e9e1e7a8edc6910dbd474e29d8398806300bc0188716815702ac05480669ecf077c1274ee78d9a178a76cc7db0041357e15b8ed8976f0ff489146d78316083a120d1f723b6322412091d31abe33747b384a90a5242ec36b8dc9021a0404019840f1c92019c0ef81111dce3c9236bd1d31ece14a425491f7081e357c66e91db19122ed45db90bb1b9200cc1f28e4900ce077c08885b91ffe14343d6815708de3df4900805f001e004436b81bf0372480e1848e3ca403005400b8f9d0dae06fc1bc8e3ca3c7008c86e8d9a9ecf37846e991e30839357e8ed8c89007247dc20982411abe01f403b81df1ece064473a51d39ba6474c6ed470b86d21ac438551ff8a2e14428fec21b054608728fdc1c91b29478602d859300b1476e6e991db23ee374c6f491e10786406423691f99f1a37828fbc2410c391e0e2578782a3eb1b2c31e4efb895e041c77d51f38332071410f51f18596039a06cc08901520362891c103224546368c6854aa3df407478951d3a3a61072820c2bd208147b6301861ca3d3117424a51d586d24752309c5b90c2509066e9824123d210728f5c409201147a68f08dd3191237a41e48dc90786145c28e8de1081211b41dc857b092909068f083c30482479e0418060a3473ba40bd802b00ce01440548349234547961fd8020a3c714746f451e18836374a8efc35508221bc28eec03f077909066e9824103523222120c2430456090466e911323b73e446e442418482090c8ecc02b00ce1074088851702b1475e7188072a3ab1ac418051d38a3e37a28e8c00101b1473e049812301d14736022904aa39715742fb4143829a050c77751c980f6051c03b51c78a321072877c3ef21dd471601283a4a3871adc8e0c5a30b9146fe12b83450e9546f60be91bb8a5e158a8dcc3230da946de1f784b9202d46d616581baa36716b420291011ede0ffa3ddc7bb0dbd1526019854900d146c61e5879aa35f11248be51ad8a5e169c7f18ecea27700cc898806708ba44ea2e7c40507fa173c27251ab805a0eca2e2c6a50b8946a600687a2a34f0e341e987a286ef0ddc124443b853e031213ac0b30f31032e260864b0875030e0658275018539be0238e6ea34b19641598270847f08fc795516f879600ac034806700a645bc054834902f6468e1548e9aa34303cc7e9519f81e627428cec02d078e01428cdc01b0022027a20fc395083d466654b823d1489465e2108438a32b147420c51938a5e393a8c8c045081a0eea80cc40b2031463e28b841ca31b19fc3a4879ea31705ac0b68304a3130f4c1cf5187879610628c2c3cb0835460e0f3821aa303000c0b8517f82323d928bec401073d45ee087809ca2f3134c32e86cea2ef14048bac3610de145ce33482ad01521c5a754c25d04c63aa23bbc4f10eed45c671e860ea2df0f2c028516d805600b458b42038406081c14b516b8a9e15946d650cba196) (ReplayFast.packedGroup 6 0x6f481a81b896671e5c59b40d784b6095c5a48f21166603cc06b80dd022212642518b6508224932790c0cd095e3c8259bcdb5157a2cdc5ac805d17ce2f7478b86a5167a44347f54b379b6a2af45b083591e2e3e7c59b8bdd0d622d1a7cfcfeb1d020fbc1fe85e50d4a2f748e38b8e96c32d848b58e811f3d36d68958db517ce3c5c59e91db81fe049455dc5b31575470e00d80e69b6b2af46da916b168b0d6478b81c51b76471c5648eed16890d6612d825904aa0e0c0e2800b1b7605c40148aef032201f41ac516b96663c5c5b04db5821204946da512b880a490288ac5b30bc944361f783fd0bc940261e187a29f3f471c5b24bdd84ae09545ee4f219fd62cca5eec1c901f20c0a55ec61b01be3e7c55e8b0f17ba037c7cf8f2120122c82790c0df1f3e3c8455ec61b1f3e037c55e82530b662cec5908f171612305e081912b182d43fe208813100f141267189048a1cb10f427250bf8cee02ec14b50a58cea43926c7c5691b1d3e7e2d981f30372005c0dd861b010201cc03b824d07d63e7c2f18699024a3d82850c5790491405e20286cd021a3b6a790cf21161d305e04781030b66305a7cfc5b303e6178c0dd830d04993c8607c825704aa073c5ea83030a761a942ef4f0983a6470a773c3df202d3ae675e921a85af0a7c16b4dad8c8619fa6d4c0232259363e0ff90fe8117096c0454c7f83b231fa6aac34723b5303e2dd916a97c3009c85f4bc5862644325c6c2a122292e262588d8e96fb009c8524b5388223c225a1c31f24192b3e2dd8dac84a30fdc2f140df84a2037c0ec85b316a62d0c20286cd0bca14ec91e8acf230a2d625a9c0df03b216cc30d8b3b16873c84128c0df03b216cc12884050d9a178c2f285890b0e0e0c6d280292055094612884c316c22d0c75c8bcd007e446c57e81e720ee42bc6074b4384a2130c06f81d90b6601945a182cb236a06f40ef81851c922f3488d820f06ba040c90f4b3b880a3b9a128c0df03b2186c0d4808306f6094206fceb916762e342028b8916fa037c1c1825b04b236a40e7800b00562b3c56484af1f3e2bf40f3821d06d22c0a59dceb90b662e345c48b7d01be0e0c12d825904aa42840e0800b005235540e0840516762d4c2578101185614ec5f085d7178a463c2714be1880a095c12a8be10bb9428675c85b3171a10145c48b7d0706096c12c8255039e002c01490a11aab0f740118d54a143073c12b825516a630ac29d85e517c31a945f0836905f92e3606f84c30706096c12c8b43001600cc0158bcd171a2bba5c4c1d7171136a61c1825b04b2428456f4b8996fa2e2479084050c3636a2790c4c30706096c12c90a115dd2e260eb8eb903522e24202861b16fa36a62d985e117bb14ec5eac1cf18552e2626182ff17992df691c802b15aa130c5c480df166e04160828da885ff00fc5ee40df84b6095c17f80f316fa2e3c08c80de96fb130c17f80f3171210140788f2085ff130c1c18da500563f4c17f8b7d181e10145f7924f231e2f52927c4c3089a303a5eacfd30986303c12d825701ba126479e4b7d8986492c85d8aee85ff096c12b80dd0932035c0888fd30706369401984c304aa2df45e68bd5080a14a4085815709c60d9435282fea49b14a412b909b0a2238f40858808a49710241c6909aa49312bc08084e2a48f049c77d524386a2083a920c5b30d9a179291ec1c5185530962d185f295770b2c89380e68987130c55d838304b6096491e8c25178948f678b8b3d171b094c57944c395763ae478b84c315fa2e3459d8e81238e2f525c6c03f07b640ac0c8802300b6094c0418af317362cca579c03f07b640ac011808f01fa41b404c87af04e20b245798471024602fa579c03f0f5e2e3471f8677077d2aee91e924324823c5c5738ac91d723a0456f8af30a32126c55d8ad501f213343588b0295770e3455d9245811e0b241bd80fd22460b2c0ea83fd243e06f419781bb0246005c008826b2241490e78b84c315fa400c5738ac9238e3a045795241a47a2b3a91fc51b226548d621890129eff008c7bf4f2b81fa049c90f834f02ad130e78b92351d72130c88d8b3a8f470e343d144c39e56130c7409239005200cc8e3904b17a948f61c1825b04b2428291ac4c3246a48e61c18da4a46b00a4019802b20962b7a850c02b00153cae26183831b4a00a4019904b17893c5e07a8f1689873cac1e190a10f36130c20c50a19e56428407a83c3167a404c8f8c4310f3546a60fa91b4a1430e0c12d8259001600cc01583d915bd3cae1e183831e5636940158ae7082e3c5c5798e8115913cae75c83c307060e5c2188f171e56404e0118fbc9e570f6c59d4f1784b6095c8194eb9870600cc6d24bff9d72182257ecafd17fd36d604791f0986712a484c4c258066002a06fc4a301bd305e89182cb0bc6178483984b7037a196c7344bdd87b640aa5dcc51f08392dae35285cc95fb2f745b5841b182e2ee41e58fad15f9305e6da838b08360f0c619841d0a3e147460b8c25235203926d7c313234930ae12c825502e92f7620e841b1e2e3cac1e18daf18562f745dc838b08060e8400687a31b693c5e78b8c2517ba11445dc4bdda30a0f1457e90bb17b93cae6128f178a3a30ca778c027202536be20d83c3039a096412a81751b7636646d7854715fa06445ee8bb9007e3be26e0c1051e2d36ee12c82551de1)) (q (ReplayFast.packedGroup 6 0x1a1c0c88b471c61495e2269256a3af0c8c0ab50cf862a0772750d23d094a327c72d8df098bb193414f82691d42030a250c5ab09412f6e84e809e967b0c9c0ee44a58706106c1e183cb078a129459e8c6518da011420683bd0f461eac2ae8c6b1e8231ba59ec41b07863f92590c65b0ab5129620d83c507960f0c1c18bdb094a011420683bd0aba2c840e68b3d083a433c28e91d70a3a103402283bd0aba0eec22e838318b9475e0ef8c25196d31767eb8111024a31742759095196d317627e83e7094617c462e50cfa4fe168c84a8c250b9217c434681e5097e1bdc36fc6df22b2148a7a0c5a3212a4a1c20e4b3d881a0f0c0228f4096430f0c02287a3078a2f6c1e58cad0983107428e8cb4894b106c1e183c517b60f2c64a81cd094a104c2a38b2120ca17342d084310d4a10741048517098249ac94084e103ba433c82744a5839a2b8c56f8383192e10742d190952112145c2e4868d0a8614f425f8c91094a324c275849f1f3617c43c381e30f1a46ea252c4990b462b8c56f841102622cf428881df03c61b6493785f1002a46ec927878d18a612943c34bdb80fa01840c88bdb1fb6444a5edc19100fa00e45ed81cd0436077c03b8073082604bc095841d0a2e06ac92690d517bd2f6e0c8807d00722f645ed8e75034606ac0ef91d6a50f13ac2f85285832236d2941c10b09c14a0608684e0a4ff42c4657527d822213f293dc2af052d49e612f82611e2549de3438494a4eb454c28a527384d60272938c52909521eb2937c411026201ea936c0ff07fa03aa935c7ab192149a60888eeea4cf01d400a8099055e054a932c6770ce6143a54fc51f153d498e13582baa4c30f9491d525f825649767be8060a4b7113424b5259824a3bea92bc10b0135495609882091fad3d162068f44a4a71a1c14b5251815a1e628f7c5b923dd493e0928f9286730ce40d88332a49b068c1f28f7d217e49063388494a47b01f4599473ba4160272399c7330e7548e635284e0a43704446e0435786ae0a5a906c2cd0c7947fe8cd81be9ca310d42198e50a3b70d54378512b888244aa8d8c6af0b9945ae234863ca2b72b3c31e512b81222e2258ac41304121e4c58a807aa22b044427d509387b20eea841c11101b5419e2109083232d1e3e3c787a4a0b31e1c3c68512a06b1e2c3ce867e8c27104c33986750412184a7cfc49d21293dfe131825d013d3db6011808d01353c8601c8f629e2f3df46da4e65820603b217ec3690d5e0bf26ddc0391b6b0f948154d9987960f1457247b1881a1ec25eecbdd078e43546f94d8f83963db25eed0d519412d2663383c71ac92d1e0b0818e968b00447894b3d8b46107459e85f48127024c0774b3d8db247fa599c0391efd2c3e2268b0e8e8f1d1c38a4b2f895e03aa592c2cb06692c862a381c70b8d2c3e58584df0d963e02585c4e322b61382584c5ad1b1d2b5625790929593127407a84cc9587326428e8c92957f0dec19c4abd87de0ff42f147b18cea19dc02283c08b9f10142ef85cf0bc91ae604081fb025e01ca314ce270a3a387a312c5190a3e32c220fc37b08c10d6636685de85f716cc82c4139808204e423780bf811a02fa13cc675078109de202906684a30fac128425b89460fa212cc49d093634e2129c5b303e606ea06fc41f09a1035e131825f01d900de12981c101ae037c01b825704aa07645878dbb1586096455e82fa84b303e40798b21020a2c2206bc03704a6037c0eb8b0a806f2afc1ac82530382035c01b8dbb166500de1ac803704b21e5c5a3425984a607042308dbb15aa3bb47cf403784a607041c1825904b6002c1ac84bd01be09e431482770c4a095c12a85bf15922c9418182fb06d21ae43d88dbb1f2e00da592c35902162c92564c38304b2096c005802906b210140788b2501e62cf489b83c316920f2c5644b2586b2094c0e091371b7636641e18ad503222c0e03e806081af094c55f835903ae035a1accb25157e0d645f3805d17ba1ac46034359968a094c1ac81c1165e2f743588b611b762c0a5b0c1251e2a0fd47f54b2f824a36ec7f58e6515a92c965928b6116b12c960eb8252962b044436c84fa957f07641294abd86d22cba129cabd01be2afc1298b0f04b6095c58c85b31b6a2c842028f17161203cc06e84a31f2e2c949258b149e2f36d45908b0b03922c6408084af020a021456187c92362461c1ff84310a2e3eda6dacb0b1632072407c8f17161203f47408917164a021424d85191fe6404a129c0df157e2c6455f80df04a646145614253957e037c1298b210d9a10140868edb164a36d458484a304b609641c1913700160fa41e180230052168402f8b3b0b1217926dac10d167b12bc812425381be2afc58c80df157e094c78b8b091d022c9428c8417230e0f145618af316292cce12d825700ba2b9c7768bef0f2e2cf407984a301b92b062579122957f2afc5998ac0966f12e47df4abf957e2cdc5604b4980fa40ea55fcac1157a094c55f8b49021a14b47d54bd587fa138a5a4cabd23b645aa599c53b157a2cca59bc53b24792cce91e853b17aa2d22560cabd1b6a2cdc20280d7158201743cb8f2095832af46da8b3701ae10145998ac11e4344545a3c1c904ae0954352830305fa03cc1b48b469583101456085b30bca1b1c2308f210d822d9400f8e6d08223e7e20e851d171d3c86256916516cb) (q (ReplayFast.packedGroup 6 0x167c2ae84e703d603e42618b9722de01720f5c3d91bf1033e21880f1013a0e648a6802b1ce20e0c0678419226e019c28b8b432125033e0b3800b00ce044406792c6832b332c8a682a907321e6c0158e710706186420d8e1717f62fdc0ca81671dd2019c00581eb0152108c0678712a59739c420d8cf2a593147468344d18d6213421acc1cf06b14b1e6e08d3aa58b006c0088098a587023c960c0fd0131474e202861b23a60bea8f1c3e523c50d667d68358a57b07c463f52bb805201a21acc35917394ae628f8460a52b186c20282faa2671b3420285e486b30d641cc504381ea34ea1cbc4750a190d661cb904306b244cc30d92b8a26739c48994359872e410c0e0853b252a0d6430d90ef224605ac8a6841b257a315294ac16b1ce24a5495d914d15f64a4e9228c5aa087410c29d861b0382177c877810925254ae60848918a08739c46238cf302120dec0ad8517230d173e30d90428b77418412443978b76070429d92b907060e5c21881091ce24b040b5914d0b9e2cca960c1c10a764ae421881091ce205ac96085cf8c36173c2ef52c199f6311c6798e5700a6105c6748029215e3402899c16b22654afe895863ca57b03d48a68c9aa57703d48a68ca6a573491495986750ce208a41188596a527448c3cd84310b9f16cc04e8bc5037a006c2e745bb8a7607042dd816b06b239c4899d14d1667106c64f4b2b8946046489945cf8022026a2ddce71072616ec3cd43598c360d622ddc1c102120dec949853b0862173c6238b2b19e63e4467483d90b75173e36685ce83fb469404f41f983f207f203fc07f166539fe0818e7ea56f19d4338859ca56b370408890c69ce716e473947838222077c03541fd83fa0a5a125c61903ea092a083c1070f0549ee12e927a9e4707d47914e3b9f0e005c71d52b3a2460ff48da52b1a56237d41e38ca2a5630f141e58c98a55f097c13081bea36303e40798d36a2931a941984d998d5e4702123cfad048e39c48458d9923620f1c7e59148a36332845748aed208d45266f990ff97962f1c8234d99a11639c47d682471f960f2c1e28c971b322b8482350f1978e0f1c57441fb810243fc0fd852b0262499486f8043082241241be90f0a147491469e47818f02005c0ff8613208e097c7894f2d8102393e0f990fe985704a476142678d5a4702123c267048e39c47d68c2b19460f1c7b38df49857091c133854703a230ac0c8817302ba3e1c0ea8e4e9857074412382670a8e18646158e4fa3620172615c37b124f07d4490c1d5049119960ea8f868b4b0dec086833284cf39c41e583c5048e07447d68f671932151c83285cd08621a9435786ad18ea4a5c64842479ce2074412381d504ce422c2a38fad196e46c463e426787860f2c1e3805d2146386c67a8df30d5e151c01585cb07ce019c8328111086249ac70680f91e62133470985172441091e12381d11f5a099c8518ca084cf091c7d681d10a8e41948448431196e173420e86a50d5e1ab428b8c7d250232a2123ce7103a20f2c1338547048e16fc1bd837d0b4a249c94786d48b4b017435786b7251e383a123d08919ea248477481df048e162412642679ce207441e383cb0706151c832826700ba42243328df284cf10c46158f2d1c3633d460186af0056172c2d085a50b4e3ba403381df069206e40ae817302ea002c0ca819b04ce108c0578e4e9e5b168c2e586a50d5e1adc707852d250519960e88e7107860f2c83284310a8e16fc1c99089180230142dd8e0d021249147968d3d01ea25222ddc10d0a5a19947db862f0ace058c2dd9149077a334c0dc8e351cde08c43438534a55b125c00a857707794aae01f83bea41b04cc2864abf87063fd2332c52d021a0dec9558abf252e0cd4332843d24194aae36286cb1f0218f421e846b1f6e10bc00a83baa5530c4c0de52a78ace2b3a952c6a5252d4a8e0858b46a54319cc3055245a2460fe4922529f83be4a762ae8c24a537125494cc6871cdd4a5e2969280a52b0dec743529384ba097c197529183aa091a947c10b089a1cec5a340e387b2038a946c54723614a2e35785c89e7704a407f82cb1e754a2673787a2849f00ac0298191049d4a1e79c863ca4ff2cdc077515d9f5a310229ac59f0b3a14d42ad424f82b2093c08881df22b9424e08881569ecf102c2b487d69eb300ac0298ee903223d9a760c453092d3a862258ec0969319ac33685f0967b1ec45e949f5837e3ce47ac40a38006028a2fcce3d1cf513ae2ae859a894b129459e8d7503a22d242528b3d070642c46b987ab1aee35d42d180451e8a15747fa825b07d235c468784990a5a04940808fd701d6077c2fc84eb09ea27d2253c49d094d2d262528b3d1aea39c491e8b48967b3a8486a8ea1039a2cf491e84a521262f740e6840d008a413c7389065033241ba849c7ab19412cbe0808b2e9d430714252923d167a1eac70b8c9f200a1034022838303be3f5c9378111024a384469d825b094617b427e845d212527d60d889f497bb077c8024b478a5a11342704b3d9d422cf491e84a517ba39c259ecea1039a129459e86131cb62f1c2a38e71033241940bb8431168e099400a800d013d49ae296810b09c2055c5a1809c967b073491e84a515da2ba410485b91ce241942188b47002a003400b809f01362cf40dc4b4788620f0c10484132392413c03d849720de) (ReplayFast.packedGroup 6 0x2ade37e8ab6a6131bd454a4ab78e062ada547c6f50df62a3a113c227056a3c0a3b5c76b0f4d08fe1a7823ea60f468c029526786f2056a0c4c07500f200340c4926720910b3e25c82cea60b3a1c0858b8116862d1a212c43108494c0e2528084a60344042d085c4a5ff0e0c24e83e8a5fb115c3b752fb82523e4a97cd1a7001a039297bc1370a214bce13480fb0e4e1cf282cc66d0a5e4162977c1c5039e3522976c2510c1d16be2d78538a5cf08247ec51018716100488052e380ee0d7403a46918d220b0a960c34f0d45308e022840d07792e060858b809497008c52540e784be098c09280fd01cd292e12e82632581037e9668a4b01be106c97183c325d6077c611905515b5308e0ef821105160a247f28b11041e392461152e3a5a62d3a970c0230131037e52592d301bd498625a825f04c64bba56bc3d915ad4516366928095af15a42ce40df81be292c20d83cb15a20714976821d25b64b8c56b4c2d96da41ac58640df8046037a06bc10101ad2f662d684052201037e06f9261201a3e5c58b40df94963dfc218826304ba0264084810b01e21e6c1e2839b17b2446c5bf8bcf01be2f8a5ecc06505160a249734b2987ca123a525d2f315f23eb49668bb525e62be497a8b2905160a2413f828d16d230b4034914500d64b84724802907ba292c107841d255e16845ec84f30be94bd603f84a4a5e74b348c28bb4985b077c0f38c2ca5e3168495752cd804e4b32977c12901dd4bb60ef92eb8b664aba974c1df24f14b9e2d992e5841e4aba971c369160941ae130825f20d530b6130825f1e2630b2970cb29228a3ba488d8af8a5bf100c2aa85dca5bb070489752db83b244be130825f225d4b66145828904c2097c0db81bd0b72083a96bc3e7099d308e88d8ba097b32f643d18c22a5ab15dc24952d384c2097c0eb912ea5a3077c78952cf87960142966c4511efd3a4e1e58e92a59707fc20985ad0c2e1832806c26104c60e3480652c7871a0984131802320194a5601c8da6a523446c5aa40d7895e035a911c55304ed39960029094859f023c1678e648447088c7eb522183a636622e2c4010892347c2e2917ca3eb198c31e409588d602528e9d0f908c144de0e89121a11243de29d90f3804e11441ef83a49a9b0fd42724095812a353284dc3f70a4e11a487950939f0243da2e2c53b0b893d561cf83a507e23d52848c5b3085540ee208909a9f530744308c61121113d6620185550c363b4c21f87449e7b10c4769c40307be3b4a78cc08f1cc93c460e885c69d3300941f0923a9b4f0e2c0128ef284a7075c1294ccb87c240ea42ac85502da218a618c6390da130be1f786d90a1530560f9905e979307cc9484a4b985a30bc14b4a49892212ac23b4a47821e369a038c3f500e203ba362c6c523e926ae0ea81b8923f18d474c473b87ea0fac7db8f1909c516ee22280910135108e2028f3c86c704243668b4686b30c9c04f424f893a133a0fed12103120a5a0f5d0bb1c09033e07a8fd281173ea45b2405180a207f406740518846033c028835908361e6c0458c9b0862186c1cc853b03d6323c2739131218e14bc0598111182a326c218845d19462bac30d80370d4a093c02e8531193a3944295868920ea1242127c1db02120dec87781571fba145c5648c5483d70e6429d861b07b22e5c64e8ca30a3614c402e81db0212247c8778a471356051c07a8fdd18a9022e30d83990a76022c60a40ab855200ac774806702f607aa045cccb0f360e642dd805d0c9e4534154802b0c3600dc1c1824f06c602ac91184e71c9202b4297817f02ce0314045800a81571e6c1cc864f199645341548ded1bea14c405580c50e321c8c74587a908ce19fc0eb8a49149e120c52543638cda139c5e4424f8f360e6429d85bb0c3645340c890a508620f645cb80e30b3e166475e86830d0e15b4369873b0c761a64127814d029e3d62127c79b0862123c238829706ea093c09f81f106c516ee30d914d0322076c1bd85ba982b075c2ef4b9787b2130a312c625194a14746554051819e07f4028479983ae178a0fec79b08620e6429d87990352186c01183e51b6a167c00a81fc8f331e6c21883990a7606a430d81db0bbe008c6da8015013e0cac04d474583b6177c36487448edf12a408590988a6303e4490405186b21e6c1cc864f019e474c01b83830ede106c6208b1d19c633bc0168e5708660144154879919e2067c89291ab0a6202b40be80c50e321e2c38884a11d9d1e6615484e91d0232ec24e80f501b2031438c8e8b0f32449206fc51f0d62037a3b7c3990a761e6c21891d30c360f64261841b19e233bc3b7805d01f22cce67b89218d623cc23b7c1db021243bc2ef89ab013a03d4189909119751c4e28e8cfe898714ac91044a7a34a125a211c3990a764a5406741f983f2183215fc56704ed045e2b38fcc819f3eb4067408b88461c6438d8e9d01161c4475d8117094e0afc788843883d702a41a48e9a819f4b2c73880cf166506560b081be819f39c41c18ccb00561e6c8a683990552033c6d281951dd205ec0f58bfb1c16059c219800b014e031438c8e9d01160d0c1a48f5083d710648b78c150a3e30c20cac3990c9e0aa41c184bd02ce002c21180a708721dbc06240cfa29a06443cd84311ce203c404e8195019e3ba40ef81eb06f624820f5c3990a7645340c891a50b2e))))) (q (q (q (ReplayFast.packedGroup 6 0xbac6c54f6187d60fbc2884f3188c2018428e805c83df07bc0b091e5037d36460288ce09b171c042304d519aa236445a34d518d621abc6ed4d4f86a219d40c5927a9a970fec630c01f037d2e7634c8f60969b07348fd447388e63cc25a5d1a3229911ce2398b9d1a922d345a58d8b08ae352a5cec05d08e631847608d4f09863542239c473173a3fb483f81dd261a248a7f6cb9d08e63fb42c490f2973b01746a48f3121762e727e4c03f1f9143361f5860c9f73436404f447380ba11cc95c8d4e9aa335446a54f319f720182253c6ad1e6111ce2538c6100ba02147d78d491b164c0c1e584731a952e766a583c517393ee602e8f8d08c111ce5a68b4b1f721014085840d071a12a4775845907fe11cc2d84fa188da1e8c7d08ec2894f0f94253508187b2129e29684a69f7301848ca84609f4304cc94d4e6b8b0a125a6c5cc6100ba0f1c20d4d898e9a0dba6c3c1f51ead360617292189af31a6c3754d6f88a2125a6b1c181041d344e2098e6a894f11342538b80998f0fc48754c718b6606ea5b2c6a116c92e5e31686370ab52dd6147828103592dce1c590cd21012dc686690ee88af11b4204852b22560f648578b9723d6125422985670d0e18f473784b324190afe15f8d871af2115c6b18fa1083635e25b7c44d0edd115e8f38d6f08ae36048e98cc71af22dbc638907f1b120f8c15f8d871d02344c019838516e22dd42288be121e614ac72483f1092e077c7cf85851f72362a5b7c03316e62dbc1e49306a3a735bc15f8d871af23bb48e951e7857e130c6c350998b5a103c2154457857e361c22b84a90802479c0879098a3cf438c6c482bf1b0e3ecc29d8461262642246c58f958b72440215fcd79057e471c6c04f15824a3c5215fcf9523ce35bc5b88b75244610341c683d9089a2e04296848f092e36c432c846b057d488e7ca91e71ade482c042803f07ba1ebc1b1928ea417042c9114f95a3ce35bc7688d63021636242529223010a3e5488d8d632116362a8f3cd79075213a49058d63078a479c6388023082e3604594c44d021614b47b685bb08ee2ca28f3d20b1ac6479c6638b7316de45ba911cb81254614b47438155063e0abc1a9837ea417479c663802708a23ef46898119218d479e91e91d39f2231c2615c52b096a30aa8d6c3731ef93e861e58fa118e13f9e7e38fe69f430f147d051a98896347a864c3ef1ffd42d600d80ee9fff0e2c8648ee69fc30fc49954fb9881e00941f2860f0c1a1b8c2ae8565076a40dc22e92d507493e8685d8d6e9d1f3a7c78942b18562482a1b8c25d05620a5a1b7c3451d1d09ce1b8827306dd394e16a89f4956f1bf451b4ab39ca62acc55b8a969e8b01149374ec188024bf21ebc02507ae00fc02f4e538db24c22547c6fd151d38ee1048e3a8d0b1a147604dbd870a096a579c44d24d52aee0ec8aba9497292c5794691868e1a426dcc0231efd025625b80949b6f04cc9384db3881e49d205fc03b017d36c60228f449b4316e48d44bf981be2fe26cfc40f1ffd150e2a191ac9b2b0ff485a4b47968e01726c9c69b07fd333e0b98003009d2d1e6678db3168e354e8e3806098f704940408eee968f31ec5a38d9509870f4c22884c299a3020c7294ccf968e36542008b7d18f736846678db3168e36546a88c7b1d3233440198fad1aa601a473081df1b7a3c942dc8451201e43cc80983eb1c7a3ee26a8c3c923a5333e6d08b471b2a333c63d83c9005a0f7c7d04ccf968e3d346ca46958d2a022a5c9c02708a23ef25a3cb47264a31ea5a3cb471b6635445c98cce9aa32d1c8e98db2999f333c6a94b478836042c1e183c51b4200fc5a38b810f5e482a667c21125ea33448e983c51b42446c17f8dbd0322457c8c14b9387963eb463d4b9189e201825c7c1df1fc11d6e1c290948e2f3a0468a406180ba4c8c5c880611e9a364a030c0611b722e4402e911b1f2e367a030cb9100c23eb46a840619722017403081c51f2e364c83f8db70b460e142e490951e9a107425f8db080c32e446cf805d08360f0c03081df03ce333c1b6c07d2225018602e841d038a2e445c78b931cea08748fe81910326018403e8ccf1cc242f4017833f0e2e1d2c3ad879106da1bfc2fb85f50a66158a783c3c323cd31e62a6922297232e446db8c7900ba2e741e183cb0a6e364a5cac19922992e460e8805d18f23e446cf9327240a364c9158c79172a2e440408ccf005601a40ef8f071b724704844931d0a764ca2783c7610c323c1c0068fdf265716dc7735327a45602142df84a51b2631e402e8f911b3e01146a883d50ec2308c6dc855d0b4644f420e85f10dee1182915cc7900ba4c9c9158d9308024c8e6d892b9a5721072915d323199e4cac9158db6a65701745c78b93080645bc6c95323a64636e402e8f910f56367a991d32b1b6e4c8c9968d50a65f12fc20e532d80ba3f2c7c88d9ea65701742018d9307962e7205cc41301714ca67d98db0a64f31e45f08d93264b461402e532380ba3e446cf9003199e0114889929f1e894c863b0800d20f544f62d1913ca63f0f1c2a4531d8d5a118298dc43f07414c660e8826681732e142dc8209002e00641ff807901723c4a8d4c1d523514c5e35686b708c1407e007901ea62b1b3c199531383a607246c4531186420c2e18581bca61f180c1af86eca61b07448af530b83a20902984cab32612) (ReplayFast.packedGroup 6 0x3f0a835c5ad0c2a18223dbc497091e1a0c8b5477d8f6e1df22d2c5a5037d316633b924098af3b346894acb95963152566c13102ad2b2e5658c571772317a565cacb18be10145b78f8d18b12b2e0788c5b159631341238faf18a12b2e5668acb04223ebc62884a51f2e4c0c629841b083a0f0c28b8e8708ae11340aa9217091d2a965518aa50e062a2a824c449252d15be1ed856f23b940c60ec910ca043151c83285cd08624a92806d0c11f6304ac91b40058b460fa40028e609f4b499c8244b3b8b66076459d43b98cee19d41dc4fa1848e2d1a7cfc1d90b6639b476691329e333ed47d94aab880212ac2568fb5073e11545554b0b8a5a12a47d04aab87ea0ff47c08567155614e2556c4050d9a3eac58584e30ace0fd42d78aab802e0ef2548caab155a1c0c5484f078c2e44121acc35901353b3625583f518f13a9e1fd801f069e0d440df4311862206f2364c5d711691b0e36186c91b7d08d624d86ad046908060b08201214d17be0bf85ef1d9d39961a28ed5023e1cae39587529b4f02049278125002a01ca616c369184f070c10e4bdf81fe2aea5ddc6db1f6217dc1f3855d09f211749554bb58c3206a40418fa500b52e2e0e6908896db16dc7ef47b980fa1ee25b4c68f058927be0dc81bb02c60b3481b49db859606f40b18f1893af276c4f786ff13ad276e37e870713b506160c2820e96c7079c36d85f68ae301242b883bc96b712fc89e4b5583ce4082223c0270b6640c420185550746479c2f085e5088e15f4361915a8dbf1bdc36f4b39818a3ac485c4b35855a19049004b27854e191476682d68ebf13143af910a962f19142108786961b12cc2854a1b86563a9a05ec0ad019102de05e80b68c670c7c1bf45a58632435a02dc05b00764972198c25d1702015412f825d0b4a0dec1988a1b0c7618cc36745a5a59a18145d68ba714362ed45bc86b701f216945d8926116722b2428f8bc095c31a942664ad1864a1b4a499c3c700a11816499860500a928ce1e391aa94374b4c02a4933848e0152302d2d317f1169624d85190999107e0a58a9484c71a94794426181ca0034859405580aa4b1c5aa8385083e2db402a828b0512098412f82630b4a18145a79295161a083c8638111037e0ff40778b351e9a3e7c5b1460596aa3e5c5ad45a581be2d6a20fc055083e4a54586802504c2097c789900d03be440220fc055169e2d6c06f92312521015602a85e915a2098412f8f1320c230b202acb5b01be2b449028b4f07be01540e0828b04fe06b45ad80df16da168c0db9089238214ec2cc855d0be2107437b82be80ab44bc5b481b704ba07442d2805502da28fa02acb6903a2107c0db828b04fe248c50d81ad00aa369a2d2d08915c22db227ac14900e9107e2d28b4e836f107c27a81b703822b8430e45a5894a4b6227ad2dd036d107e9698bf903a206da146c4110a5204c478d41b7851a2c5c27a92d317f2168c130825f04ba107c02e81d5036e08bc519441f962e168c2e486af18110a3606f8b172112107c58b80df0b4613d4302863b0512097c12e86ed0a8e2f042e4828d0d4a1abc2d28b78883f2c5c06f90890a7613d4302863b05121bb47d9828d81be10742d185c90d4a0a2c144827f051a107c60f86af0e0a1bdc5c5837b233224ca20fc0df0b46097c12e82671dea118420f833183aa0cc258bc4f50c0a2c9c57f81a9162d2c9e3028c0101be13d41238bbb1f222f7c20e8c350a3e147460c92f9184d2c5e3028c0109ea3c1c20d4a218dea22ea27aca21162e164c27a4b17962e2d6c3028c01144206448c18b1a89eb28847f284f48f77175c37a88b889eb0a2c13f81ac8683168c5a481e71f9e3984035821d23fa1a2c1a08e6509ea00c43dd4a21964e2884302828b05122c5c600819915d236ec107906b174e0f5c58d81e724f541ae835854725d62fe2835c60518024bac8448bf8962f181458b4bd784ba098c9704b278c0a2d6c58bc0df0eb316fc30e42738f0e1d641394a33a2921722513d0b9098a47da510c6050c3a16fc06f8c0916b60a2413f825f04ba4b6c897837f00ba175c1b48a21144e0b9c5194b058fd22bd637e87e495c341ac96c46058c3218148358ae115d22c6c015826104be2c12570cae1057e2b445eb918508362d3c1e1876120321074006846d0a3e14740728c1095c3098412f8af515c245b47c88b17160b4b440344ae184c2097c5708f970b723c4c0ef8b2695eb098412f8f1303be4014582841b083a0f0c28e901908da2bd25ebcb551f222b42302c0232236098412f85b91e2641ac0ef86050c062f5c93d51019c922d525ebc26104c644045f18b1700d201ac20e80290222145c28e92070a222f5a880cf97164f392420e8b311622147c28e8b2322022c9a93dcbc724eb392458d5239873610c491c85cca4e314241b080bb0dde18e423b45b78ec200341ea901907e216dc1d083a3084e3ed21a4c34901523a725b9c55916e529f653e80d1142149ae1f885bd1dcd48ae3518dbea44716b4976520d8d3a399a3b6c76d0a7e1c427dfc5471ae93c6678c82cf1f7d481e1fc80209c7f167c71f8594a3f70fb41fd85e4a3cf100c1d346df8d1613cc1a686de858b0d1416251e589e60d3490351d38cf63d2e7a58522a34720540104d55807201ca3dbc7b71aa9465602e8c7307923632875c01b037d35361f58d4c9fdb)) (q (ReplayFast.packedGroup 6 0xc240a287390c02180c0a88673036e1b8c2868475084e4a1a23ac14502a21ce4300850d0dc617ec301824506aa4404058830906420c8c4c683790ce606dc270873d1dc6101c607863d08ea1dde0ca82968e7b1764771473986aa1bb434d91db048a44040588321028a26341bc8673036e18742ec83ff0a0e104404287359f3a1ca605f8f168e4b26e40b689a08cfb1944326864713c216144f6411f848a0d5488080b105b20c8419180cb028a054408f8951133227644df87791b121cd208fc0b102a20514065824506aa0c8c190830905b2440404e811f12c227f4509874f053e19343bc868f13f21cd439e873706861d34386879f0cfa3b5208fc24506aa44040588321013a10c40a880cb06460b641a280d10e72262c53580a90eee1c9439480fb023e126c2644777853e1c7638e80c48e73032c068824506aa4404058815105b22da43a887530e721c9c07d84bd0f1e25c490782a10eee26223c7c0cb0d1e09141aa910101620c8404e82d9131a02a473284e923b63b8c2ec8451080d1de614f920e8eef16142c8898702da25a233ec0c5015a283c23e867f14f9189e068894681970514065426980363c4a065c0b106460c2416c824506aa440431380cb04d229945058a8904aa0a7c054920f0e6a1cf438680c1009619f431b869d0d361d3c52c829d1506441c8a3818d0eb349bc042474f8162091430181d90c3919f698786ed14b217f4541829d8cda1e3a134c0cb048a0d54058832306420c2416c910104d216142c8829d015227ec4f8816d140d0a762c785910b0a09140a88355053a287c4de8a6714ba296c52f82a9098a013432480c90e321c6c3c5874f0a2617a437686890eb21afa14ec777053a0a7c33e8a788eef0a7c514867d9d4a486214ec29f009a032438d816d0e6e483c54042698b0a16442bd8a2b14fe2982065c62701620c244c180cb0af62602065c0b1061209141aa8627130605444be910112de257c190894f0646261432684c50cfa25dc16c826909e225ec23e80ca84d302c4184824506aa44044b7895f0c4e260c190894f06462614326815112fa131433e897705b209a423e8f0f0eed09a64bb898512fa25bc065c979019616444b340cb8c9a0a74134873d0b0a1dc44bf839501951dde23e85850b2225ec4bf8967075646f43bc84668cfb120c244897b12f202cc3bb4627848a0d54058832306420c2416c9101102e1bbc98786ed09d217a42fe81510cfa25bc4a7898512da26044be82a10e0205fc313882e8cfb0b64156867d137a442c4cb467d855a19f405489528cfb0ab43da8a6714ba190438084c51e9619f23c7c17f0691189e31390b90f1e158240bc0b1061209141aa9101102e0a84156896e902f054440b4953950a27ea40bc0b105b20c241908323048a0d54880895314ba281440b897c92a70b644a989bd139e1c0485c879f0e6e483a4a9c689105f20bc4b789850c8e1c04513482f84f62834533881781521ed63238ec484f71c042628b34816309141aa910103820d941bf8d5f1cee052c0a88145053228247558693102e02c413d8fed0f6a2974885897c8f6b1ed44de910b129d1ed63da8ead12dd1ed6054910514ce1904758867e84f719b45328983145e282c4e68a8904aa05f417b920f08e61cd41a4821c81633aac34e824506aa440473b814b028a28241bf829902a2357c058827b105e476a13dc69d0d261a2427486e301d618742df85d30bb2138c13d89a913be05b44e3427b8f6a09ec5088a7d1312251e0548e648f6b0bac1728a7484f7118402e89530a3e034450a8a01143219446c087b50d7d02c640b824506aa39dc880837f05063aac34e869b0d261a240a5814514120a640a8897323b644bc2748a0901d6279c28384110c3a083c2e9827b128e267c2308473016225843808964816303447328d1d197202c4730499f85d60b944ba495388c2017428f8d1a928f251c4a9816d129909ee12b866d04f626dc4cf83450152288c74e879d0cfe2e3432189c0944705f40bf89a093ff02a48df49b78cda26dc4cc89bf02fe0d243ce8b8c84f709ec39f89ff13fa283c50ec2e508c527fe59c8a5484f709ec0be817f220a28724f3c3ff131b0074009809892e71a74417c6030c02362c78f4817848a0d5473b910106fe0a0c75586370d3a1a6c8a3869302960514504829902a2357c41789730c0618046c5881707fd25ce12283552202357c73b814b02a205141bf829914120a0c75586370d3a1a6c8a3882f0d26476c274861d0bb2205c1ff85070822083c4b989e7229226342318aa092e727fc4b98a22a293279c5424817902e240c482888905d62a128a3c5fd220e15cc1c6840907fe44be2ec861c93cf0b9417389e6a21b3acc33f4ead9d5a2612885c0a9220b2e34758ceb101893fb64fd8a0b132e283417b8a849e1f02cc4bd4eab848a0d540a5930f0dda05145048eaa9d5b1c0417b84609d5717ec1aa9101258a06fa6c5c5d91e49267e4cf91471b152ce61728a858c8e29ee7558b8c94ab3fb4501497394aa29c44e1897302f61cfa417c82f14c226045418a2b14f602a459c8701150a1a4c7568a7f82da29fa504c69f1d3e38f43768f0f096a00748828ee2905f20bc504869f1d3e38f43768b87220b17640ee5101855e0c6c1bf418b8c12062c3074f49a1523d2286bc40307413f0e19e817b0546) (ReplayFast.packedGroup 6 0xfe41c583f30f3219c43399151177a243448486db0df61bf45d988ef116a052428a49519216242438188b49297254447747998c360fec1f6894b0f31254e3f3814d11e5254648587011211252e10883311295253e48686fd1211253644286ff1121252e4a583fb003e075c0de494b8c360fb41c786991d960bea4a3c90d0df2242a43dc04d0ff91e3e1fc878e90f33b2c2ee4723863206f2106c20d1155120e3e687dd02da1f121adc35b09060e34391806510f2020c958805090f31c8c24183fb07f20fb400f83f3057e21e4019887b128e053409f80671c92398c0ef8e1b1e3e06e418a8fdd07f20fcc69f8e3d0232144470a494790f61c8c43c8033057e0fec1fc83ed003e0fcc00e8067022203a47248e631a7e077c70d81191e3e06e470a852b0a22480c0ab487b90f23e5c1ad48798e4601942418085071a0afc1ad801310f20f0c00c805f035606440e28be517c60fec1f6801d10f641941cd8e050a76251c2298dbf12961aec4a686c30bc9252e24183f907e60e34078813f01fa34d47e98e01029a252c286494d802600740ec86ba92970e345f28be309060fe41f980f1027e03f469a8fd31c0211bc28886e71ef9251e009801d10ba026c1ac8945829a125a43dc013003a10c41ca8f2e90f30e3420d8df48e470d6c2418013003a0e3439182bf10f233b40e2807d256232643cd819920c610c40018bda90f30d6c241887900fa1c8c15f8e5b1f2e328a43cc35b1f2e33da391c35b09060e2c1c6808301024ac46c8435b87161c8c15f838d1b9a2f046eb848307f60fe41f6801f002600641f98f91038a323403e8ce11c92431c73181df022237ac78f81b908360f0c02f8191035621e4306860f0b0615e474f835b1c7e14ac90e48798c2a107410f81dd0a2e0d943ecc31502ad1c8e1c6838b1b9a375c24180831f223232241c38b0906375c391841a8907120c15f801907e60e343ec8e5500a11f667d692b08e470e2c1c688790e45120e1c5838d10f625142418723a56237341e48c8c890721ec4a287d3003e004c00c801d24ae1efc4a587c5128e0aa40618cab0e321c8c74587a90d021f94245848309123b643ec87d50a3249424a5c5930fc5251e0cc87c4928b21ec1c5838d1bae37d472d8ca290f721e41f287d290f3004c00c903c905f202c44982eb1171205e2018b7288ab10042249188888712a41c5845508863d223dac6311861188e291862301851d6607f87588f1f0074074831501dd1d660928aba8eab0b2c0ec912889a3147c268474fa1a240aa049c123012510be006800f08d610bc1fa83ba891b19c4246473d949e294c37d8a4c86b3027c1ac91a48e730cb43004727a1d603b2392c1f31b4d1a760e691828ca3081c2dc81bf03720b1c0ee464d8d263dca300c4db2059176618f82af045e3c0a283c87b0e0621e223ac4b508224bda21dc6450cfd0d0e054833f1d390bde1548dac85af0a7c32682f71d890a76056843a84f7135c75a40eb87c23be2058c35501620de4052869d028a4c3c07583fd048a0c84184910122ae43ac04c41958756324208fc66f04fa1dec23340a58e9e0914058814506f2029404280eb86aa19cc0db85fb0c02477a065c51b0a3234fa052c67306aa02c41bc81b71f3a029408f824522020c241908323019605144c6815101d60d0c0ca85910b1e450c16b85d9168a18720cac2d9032a012c13d80d1053a13145b4836f81f61d4a14ec993155e0a7c328829c868706dc2e985890b0e18745a29142853b0a749098992853b034426292f284f70b640ca804b143231744b1419585422ce2075c35522020b64184832306f2065433981b71f3a0c8407583e505ae0fac2ec861d168a17a42fe8f3900be16442c48f7d053a1a241a1827b01a20b141b78753097a03ee39380fa84f7257413d8a0286df034416287510f420dbc4ba8a6f072f0ab46d6436f898a1c046a1434394ae29d45388a0114da0dbc0bf87551d9d0b5e16b86011e3d0b5e1aa8673036e476c376869b0e52141c1ff429d8ce61bbc1cb863c832b19cc0db862d0dde1bb43008b45243a19f2064c0d11cc9029608f824506aa440405882d906120c8419180cb028a26341bc815104ae19cc0db87390bfa180c30080c90c7e18b437781950bf60a744ad894b12aa0d0c336817f010a2d1423a89590cfa0a8438080a521950a7614f81b70ce6180c30085fb0c7e17f412b8475010a012c5a2867d014a44344f289bb133a0a7438c82d68cfb3df41f291428bf7421403d44758c2a180c32b85850b1e13847718407074a47140068758832b18fc30185fd0bd226544a689c9136a270c347817f0cda11d44ff81950f22271c7678585138111d61568683138d03261228355220202c416c83210196051439c86030bfa17a423a8e7d0d1203244ca894d136a270c2fd82ad0552271c2c889a28bf719b40bf89ff0f2215847678621138206542c289c6819339f434485fd028a032c058832306420b6433e80c91336255414f819513ca16142c889dd02da26920cac345218619fa064c0b106420c8c33e82451cfa1a242fd860306f20514065835506120b6433981b7037e39ec0ca80170022021414b804b014a3a542c8873d053e032438c87230e9a1ea4161867f06861c9239ec66d04ae256c4a5894512b20dbc1a1817f05421d1a392c9bb0b0a164439244758162))) (q (q (ReplayFast.packedGroup 6 0xe2c6ac838b071a355c1e4887a929f227c4a8858b118d227e2c3858512a921ee3c28c6285e30d6c15885150e2a0e2c6ac887b04ea06446a482f1083a1c143d991a5111d21ee1c5841d0a3e14746ad90171ab91cfe43d88ca8e2b09d410a82b10b7e0d6c39f8947113e26542c7857b0b0a1c5444cc74912261bfc47947498e0a1be447a47158e92051c38a47498fce1be43f4471586ce0a8c0c8838b0026006438a89131196241441a866b02fa1ff402f804d01522b647fb471586ce0a8c0c8838b0026006437c88cd120e23fc41b866d02fa192429787ff00be152c02680a90e922b6438a473f84ea0ac41b2819106b60fec1fc83ed07220e2c009838f0032007439f85dd12a2242c3f185530b161c1474888c711de22840a68147103603a441887f900be03440268c508e7f0ac413a86150e7e16148fd858f06b60da428a81910716004c00c805f03b2131a39fc35b06d2084c1b28391071a141c303930f24122564344869f09d205f43d9873f12f21c0c4c184ff0fca228c41988e5029a02cc064881c8e7f243c3f388a511e605340a3881f106a1cfc3fe47b38e0a1c1c48745e192f2243c38388f2856309d428a835b07160ac42f0825d0cbe1ecc44c8dbf0d261a644a782151a920b7445186fd114d253e44f88670bae242244fc6fd12fe21aa44ccb5106d22dea3d9c3fb003e1dd619492a88bc309d428a87750bc206443c245e1871617843618b5103322b723bac275032214541ad838b11321dd426387858026006474a47758d4a14541ad83fb07da0e441c583f306d22d447bb8d5b0716004c00e8099013e03c407e8431049e342a158c671113e0ac43ba45e1969e066456d44c79a92066463942b18ca619c413a81910b7e0d6c1c5801300320e34243848900be1afc3618dbf130a1a4c4a684c70dfe229c15888cc898f0e2c1c688c111360ac616d919484eb14542df835b07160fcc13a8785098e0ac43388653129e2584243847d09121afc3618dbf130a1a4c4a68b0d0f66178442347b387160fcc2c8858320d61ecc6cb80610db624324b0c775129f19c444fc25d0d86469244ccb4f06d22de23d9c2d905b6262c44a889f075622623bac013003a027a2f0c6ff109a443c42942b1898e1e1413a835b07220e343d982b1221e181c1af8595220613a448482a70e0e23bc72384ff1062238c0598775090a235a158c7b3098e1e1413a85bf06b60e441c685e1036e18542eb8e39129e213c47d88671206164c46489610d8605bc158888c92c30e2c1c6867717460eac472494f854e1bf447f89070c8614bc8c645e187f60fb42f0897f12111ece263878506b617444a787850bb6154c1fd8391003e0e3c74881bc898f1e14263883f12c21ecc45b85bf116a17442bf88b11166190c297854b0e921e7c321867f055a1fba4b0c4c70d921e124afc3ab11591e1613a84c70b7e0d6c4c4897d12be254430a85890b2615fc4aa895912c222dc3dd88b11172260490486490a5e1c0441284e90a9622bc3c284ff1d1622b41d580b308cd25861ad898912be25f44b0897f132b244437c890e92c3145413a898903020d6c263895f12a218542c481b703be0e2c00c867306be482410789611316265c4ca90de932f39d46a4499586d201f46ac89939f22318a4c5c38b071a355c1b48d8c931309d426385bf06b60e441c6883f10a225744b487050c0e2134423884b0c2a163c2c2917724122104424882309d213fc324852f108a152c1d580b30f0a3a2c2334275898e09d441f83fb003e06e40df89711312175c426498986b625a471e884d130f18547dd49858ce20fec1f6839107e61a647bb907484eb0fec1c8801f07e64abc0df897104ea19c42c8858d12be3f3434c907484eb25c41fd801f037e06e4263835b04ea1eec71e8fbb0c2a22d23ddc8b711761eec45a427587f6007c0dc835b04ea25fc48889090df2175c487497f8e061bf448985d7121909d64b883fb003e06fc1ad8391071e38f474f8e911f7613a430a897f05621974445890911ae1c1c4778b8d1c8e13fc3ce883111c63a2c13a498386b625e438186f922ee24424c0c35b117222dc37a8701117645dc457495f87f60fb42c8858d0bb920f6042895e898f14541fd801f098e0ad44b784c7107a07644be497f87f60fb41f986150c1a15e42ee497d87f60fb42f1858923f520f626382b50a2a0fec00f8ea706fe0c34401c32303791ece1fd83ed0b2216342f044c7898e21342eb85d1107221245a1816f10751afe06f8ba6898f14541ad8851109a1854263884f0dea1c04429884706aa1bb437891770d121a7c27484ff104620f442280b30d7e0abc41d82e722d22e3235fc35506fe053c16c80c91005131e28a884d10a216fc1fd83ed0af6161415b884b0bca212429786490a961e243d9897705b20c841848803107a1a3c35f84c5098e211c243884292f705343f249798e061c14478497787f6007c4b7cf0312de0dfa4bac01907e625ce03b814500f525c61fd801f03b206e24b7c34f037d25b61418e7892d3214437c885285e30bc44b3c8fd12cb05b442849638ce61a4c6df496187f60fb436181d90bc90cde73b814b066d257e3f387e50e061f42283c50710d925764ad885092b32564482495b907e1c0c427495992061c0c45949559152232438188ca8f33243448486fd1169145630d835b07f6) (ReplayFast.packedGroup 6 0x1ab46e2478984ea1eec1ad870507160e3412086ad1b8a16443c4857b0b1e201c0b68847109621041d584811089201e442888910fe0eac24088828f130e341c58dc511d615ec2c788f711860eac24088e089eb09d440388210b221eec43288f90f12170c27a888a904309d43dd8821109a21940b588f8904309d43dd835b0716090435688210f12170c2c5884890430e2c00c88391b6a163c3f68c85009a216a40dc04d1d19201e1ad87030d4a08bc1fd801f12a2201c4ca46c987f61b24185872384ea1b54196801f0e451b2636488050615201e40381b890130e441c5816902d6223c47e86630ab5201e1fd801f261e1a7c0de4225844a47b203ac01907e601d403b860322ed20161ad87b38f66254a3a1c23d0fcd1b2618586c90e86201419391a4900b2004447827512ce1eee1c8838b0f7520062c8890a8fd716144854743861609d41c8838b0f121d0c3ddc6550ab51e261fd801f062246923a1c6c911fa21a438ac16f111d1b26185827507f6007c36a86530d9e1a6419681bc89eb0e2c120816f10c90c2e117827506b6202c18584f5103a1b2438286ff103e208432991168d9313d440e88130c67007400985e3890e026a27ac30b045e202c13a835b0e061c1c37e881f1026208436a91171c8e0b6432e865f1002203c2f18806861708bc405835b07f20e441c7801d061613d440e87070dfa204c410881b09a619cc7238693036e203c07488010d8a36fc71e865f1012201c16d85e3964e1faa27ac22f10160c2c13a835b07220e3c33884f510261bfc40d88210bb706dc362864c89eb08bc405830b00260074272c4d301350c2e1ad83f907da138c40f84e50e06121c40e422f89ea0c2c117827506b60e2c36a8d51121513d6085830b0026007404c906d055e09c21a8c6fb12110c2e3c483fb003e0a56185898d07f6007c313423b803e3e1a117c2950b1e164411780130032017a117c22f04ea0a5415b823b12ee0c241fd801f0b0a164418d81bf0c3a0d4410480850f890d4613a861d0412227a117c3fb003e08bc13a82950ce2163c2c88351003e0adc1fd8f0303710d460db83f907da0e441c58013003200742f1883910b61f240a5814502a2201407487ed00be013456580f5161e321214ac275036e176c1a882950bc613d40a887c88bc70e2c98544f586e60de41bd827506b60e44009838f003a219c43086fb0e0221ac43486730d2618cc36286cf0cba02821a8c5db04ea0d6c1c585e312ea13d41a8930b10ce218437d86c90c0621aa2f1c5db07f6007c11785e28d931bec380886b1d1221a22f1c5db04ea0d6c1c5896d0bc6490c301930b0f92219c43581510df621822f1c5db07f648ca2edc789047609d40ee45538c0606fa28ac5011d3d0ac611d83fb003e08be11781b8852b0fec00f931084eb0ac428a838f0bb606dc30a86c904ea154c2f18351041e076438a82950f7647ea2f1c97104e9154e13a86c90bc60ac41ad8391071e1d0c18491fb0aa63a4427a86a28f770b34765474384ea1c561fd801f03b206f2351c6a30e2a23d437a88f28e2b1bec38089128d47243c48886f711e113d600c83f302a213d2313c3070379131e41588131136189c3fa4275856214541fd801f04ea0abc4b742758a2a0ac44b686c90bb618540db83fb003e1eec2e98275098e0fec1fc838f05260d541a786a31d95131e10781b884eb1eec2a985db0ba609d428a82b10d92178c0db871506b60fec1c8838b003e0e3c4ba83511e060a1414381bd0e863a4426381c310d2219c37a886a8f77145415882750322004c00c87bb12ea3a5444fc08510f71f340b687dc8f77176c30a8391071a1454158896d0ae6178c13a81910b360f0c0db871507160d44781820f050a0a1c0cc87430836320a3a1c013003201f486946c98bb60ac413a85d70ba22d0c2c545e38bb606dc1fd801f0ce2178c2eb86c3130a06f22f1c5db0ce206dc2f186831b7d178e2ed82b10b0a0fec1f685e50a2a07643a145db8b7e0e2c35f83fb07da176c2ee85530d920ac433885e30a2a36fc3a1878986360c844c64743856e0fec1fc8d5f25820dfa364c3fb07da176c2ee855305621d0c3c482710d911e261fd83ed0bc60c8418d835b12960524485888b0ff2206c41880a905ad1d0e15882af0d930d6c4a58013003a053c04c45db8bb60ac45a1827510ca05a444545db856214541fd801f0646176c15b896e8bb71454158832312da09d40c885db07220fcc1c685970d9215cc86d83512202222c0b688f88d9309d40c885db214a0ac4191851507f60fb41c8801307e600741aa869322020dfc13f8f77205a027a2a5c82524e222b2158c54b03b20ac413a835b10b222d41fd801f037a1b240b588b08a97152c1c5851505624bbc42c46c987220e3c2c285d10aa622dc45c8e911441152e44f86c9234a2584158835b117222dc38088af0c8209d4155866910f622c43dd89510b7e06c42ff835f0c06224c45986f11302095c0be852f09fe20942a588ad068a1e24059874292c30ac41ad86c9113e46943dd895107f6007c0df89871c7917fe1c8838d0bfe38e2364c2b10d91227e158887d056209d443d816d116121ee15885d3116921560688d148e2b0e2c28a8d5904ea064443d841a8b1721540b4816b110d0bc6454889f0b162542158c275032214541ad836505621c54178894f10f7)) (q (ReplayFast.packedGroup 6 0x8bc1ad88bb11721bdc11b88ae81db035403a80f1045e09d41ad83f907da0e441c5838f003a0e3419a832711720c2c32c8e9101da224c11b88af09c613144038d25116a03442c7857b104a22a4459927112bd0cd606a807501e209d400986530d26258c75486ce864f035403a80f104ea0d6c1fc83ed0716004c00c801d071a08dc271832b0b2215ec2c7805f013611f419387fd11ce232c428881b12090cae485870511dd0c9e382880711be23041d588ec846f035403a80f10c6508961e68f7481ab01d4078822f06b60fec00f80d512a2089445b88b90dea1c0445d88af062608dc34f8e3d261e06e4187898c846f01d4117822506b6035445c88b70dea22ec13a838b12a2090435686a70d5e0fec00f8237104a154c4c04237912603441b782c4844b01d4078898d00ea03c41ad80d50bc20954189822f12a209d418a8237066a089412a83151a9508de03a80f106b603542f08255062608bc4a8801300320fcc11b91770c32180c8e4814723c220f211bc38b064e1c0c451823710650c9e1c588a5046e20d218ac391071e38f41378e9086270fe400e80ed0a2a03a212ac9950e061bf448940d581aa0c2c13a82ab00ea08bc1ad831304aa1b52189c25d0cbe258c00e80f100260c4c45d86fb09ca22ba189c25d0cbe258c00e80f1002613941e643118ce61a4c0db8dbe861701d4078898c846f0b7c42a40d581aa0d6c03a822f116e08dc26980f105e3004c00e809a8557197c34c83130da109561fd801f053503561ad8075045e22dc11b80f104ea0fec00f86d501aa45e434c829b1319035613a86d500ea0fec00f80d50d32095414dc329037909560788013003a028206ac27500ea03c4009801d01aa1b3a11bc0f1002600741e688f10ce61a4c19381b71b7e197406ac65f014101d606a830b00ea08dc08791a4846f01d415580d5061609d41ad82370e061ecc1ad84d706560a6a11bc07505560354185827506b6095411b84d70537197c75783cc84ab0fec00f8310846f0d6c15585e112f60c2a03ac2ab01aa0c2c117827506b60e441c5838f062a14ec12a829b12a2178412084d50cce0bc4487888d132a170c7488867029a01d40b6895d07f6007c11b42f184aa0a6c185835b05e20aaa11bc2370b8206fa14dc25505560354185835b09ae0a6c1c0c8ef064f1c1c484429b86b60aac12a830b01aa135c1e68673062a09d41c8838f036e1b1414d8707111a05b40b7838110ce08dc0ee429b86b60f3444288f1053605b4423429ba21e21cc0db86730d2636fc31f82750afe23b40bf857f11da0a6c33f879d0f163b3c0b785e9064e21821e6c3cd11ea1bf447843cd8e0e1bfc4884381908e1c1c427425585560354185827506b6095426b8381079a193427a8591108e1bfc42944f584ea0f34326830b01aa135c155835b086f243437f88ee879b0354086830a87030954329830b01aa135c18a853b055609d41ad83810c761b44196858a870319c41c8838f0d8a19340b6894c84ab0c5412a888f1002259212ac31505560d6c3828255070205b44424381862a0c2c0b6814d0f99095618a864905560d6c38280d5097a0c2c12a888b11de120426a88e311ae108421b87730e1e44443fc4255862a1924155835b0e0a035425e830b04ea0e2c12086a70b2220ec423825509aa120442188450cde10843b68436862b0aac06a830b04ea0d6c18a83910716135c1c08b2111d61c1c47d438187220e3c33887bb11d61bfc47c85db11fd0c56155830b06b60c5447e870511d605343ee431581aa0c2c13a83f907da0e441c5855b0f76198426e897b06b609d415587bb06160bc6381880485570354117827506b60fe41f6839107160aac2ad87bb0cb6198c33082f1116e22e44a8887d09ba1bd438085890aea2e3445d88b30f4a1e243b4841d07990aae06a830b045e09d41ad8391071e22c436481b7055622e426b88af062a20fc2bf8591116622dc37d88bb0ce6443c362886d070205fc43e8b8d0f3a1e2c0b78ecf10b217a4193c2370c390c5611788b1055622e413a838b0d9209041858327065a0c542c54327845e0c2c06a82ab1172135c4578327070308bc13a835b0cbe469436888b70d261bec45d42ab84ea0e2c364824101aa0c2c117835b071a192435786a70b8621641c088b70cd21bd438088bb115e135445584f5107e0894155886d02f6043c5bb853f0fde19fc3ce879f06922c5c2a544f581aa0c2c08684f48b830d7c3018d6289eb08bc13a8e370fa10e0611786c901aa0c2c1c08591107d0e0608791a5064f05b443e431586560c9c45c85c310b1035618584f507f608bc06a8723117103561c5835b04ea354411780d50f7622c418a883f02da05ac41043158b2222d206ac38b06b609d44038d510d4a08bc1c0838d116e254437a824111761ab441c857f0b26162445988a911620eac2e185c1115a216493883150f1e20944498d2501aa0fa241cc22f06b622dc38088af0dea22ec13a838b0d4a2544120895b107222c417885750f1222ca41cc5c302da208642c832710f91e261e1822f04ea0e2c1c7838d0aba0eac2cd88ad172e3b1a364c22f11690c46193831089eb0c2c1c5835b04ea1b246a884f5064e1e241ad870312f625e23c4c35b04ea201c38287bb0f1223bc47c888b0902238c0b6884d0916160c46383ab1201201e1c5838d1b92) (q (ReplayFast.packedGroup 6 0x1d44274917323b6441c30187df02fe1f2a16bc2d7029e05443e042d7803e004c00c801d1026052c76c429b85ae38f2149c34f055e0c1c1bf423781da047c1fd801f116e24441aa8237055e0a4c880862706fd0a4e08f88b706b60a4c14d894a85af0fec00f82d6846f08dc3fd42d78d3e0c24151d30f037108de0768911071a08dc05480ad106649c44724237823e22dc44687e502960b5c40e40ed823e0d6c36c80ed0d4608dc37a88b7053705443f24293848a1f9211bc6d906b603b408f88b9046e1a8a13ec3fb07f20a4c1a7922a846f05443f340ed86b603b411b820f12161bdc47742378b1e161411b88fd0db201d41fc801300320fcc1c688cb072a236c13e857b0b2211f4479890510a2017c39f88e70a1613bc1d58c92846f1614076835b0dee08dc10788ea846f163c1ad86f70db219ac1fc801300320fcc1c6823704aa09f4468847d0fea164446f850b0af6211c02f80ad11da013415483ab02fa46f456f8c930f221b743a5427d81da083e243820e84ab230424388bc846f0d6c37b80ed00ea10c41ca820f1181084e0b6887e841f004c00e814f013503b636c811f00ea0d6c0768487116a22ac2c2848b11620e54454411f80ea0d6c1b2811f0db21be40768255128e122c243858502f3232c46d839511f9047e107891306b608dc1b2890f054e047c47e864302f240d41094179841e244c1ad82370bc20d9448782a7023e23f40bc895508fe239c321866922ee42b441a88a5067e095c059874106b62544151859312b905e6487807506b60e5446d8dad0f3a1ea43c58e8b042645dc41a90ad114a05e423c88e682f319a405991bf06b60e441c681790ae625640bf83ab0a0e119c2749208842725442f486030bfa141c4ac819d82fe3b3a08fc19d06b60d9411b820f122625442ba89590bc2243c153827d05362574151895506be180c98786f122ee1a7c27484ff106a2294473833f04ae0eac059811e833b0d6c1b28237041e244c4a8857512b2243c153827d05362574151895500ea141c109830b10d20c4c0ce83150bd20b8218ac7310f521cb43c585610c4219fa189c38d07960f1c3f3823d1ac90c2e10982a7071a0c2c0ce83cb078e202430d8d6486170a9c39687310e9a1ea433f8391071e187c31f8e451d222292170c5d30e861872151c95102fa05ec4ac85ff0a0d0a6e1ad858912a109f611b835b06ca161c4a84237841e1fac107807506b623f411b832b0916232c1ca848711b508de10789130af6241447e807507220e3c2c8858f10a2232c1ca88db0cae3a44452817d0cda0cec12b87fd054a013423e88e7015a393405e420f86b61c14189820f046e204c195858511d61644423858f11820a6c0b68097110908de11b8313041e01d4243827d05c2122c2ff83cd09020d7c301930f22ee1bc4344869f09d216441858327067e0c5442188d50fe6233c1518896862b0e5442488f70fee238444e82a3854605f405683ab04ae047a185c841117a230c3f888bf112a2314151817d0c9602b4337842104ae0cec8c942e184fa01d4117833484fb0d6c1b28391071e163432a85770b0a251c46b884d0ff224042408e91054619b40be88e3114210840568257067609f43bd84650756253a11bc313041e0d6c03a82e106de121c11b830b128e122c2c283cc861701d41fd83f3090214548bb830b0d12122c18a84d58aee161430643158bd20c544638841117a230c45f88950bfa192c2108257086f41644624315845e17f421b839510ea212447b87f711c20c5444e443790e2210c46a87f3119e225c18ac2130cda01340568314846f122c2c88237118d0f3646688ff072a23721b7c35b0e0a0e3444c832b10e649c446f859106b60cac42382a302f6084c2bd85850b1e23b447588c1075646ec3fa87910e624842170c313041e0d6c38282e1065621cc4158591108e084c1ad832b11320e441c7857b0b1e23b4460866d0536195c3fa8e910152013444d831584ae3f0a170c313062a083c1ad8391071e251c43b8831090e120419e88d711c619bc1b788f90b1a19544268e91054605ec10987f91142095c17083430ead0dbe03a8395066b122c46343158626083c03a801f0026006400e848b062a20342c291a3072a121c4074327905a0e544134315829a1f2c0a687c30626083c245814d0fa61efc05485910f8a01340bd82130e5d08ae462857f1081083e1ad8703103a25ec2f04121824217f4301895902fe141a090c17906b625441c8838d0ae625640bf817d0a0e25741af9209045613a4107806502421cac161431386b61c1438183650026007407882f3064e25442f08255062602643fd809b062a0a94451825706760cd44198361130611e428091070c0623944ac8e330a0e02b40bf8e9a866b02a45b4871d0ea10c9e078835b0722004c1c7801d20da026c243848908fa226419587f51dae237c748857b054a211c33780ad113623b40be80c504ae0cec726430b86c2390214dc07506b60cac468858504eb0e54475423780ea16342c8822f91f20e5446b40ed913222ec45c86f7115d035621b88b480eb0c2c13a83fb003e0354155807505361b5203ac07501e2004c00e8d9a81ab08dc1ad80ed045e03544a3859112d215ec2c7838b002600641c689131196241437f88f30902017c39f8e8d11cd08de1ad80ed045e08dc3a4422f81da) (ReplayFast.packedGroup 6 0x2204469887102de217411e85d70c3a17a42fe88d502fe40d4767421582d60854153863f072a29ec21d42158cbe08ac1ca888105da0bbc10a885c845710ec17682ef10c6085613d880f072a2052109c1b7042608b408f4213842605ac0db88b1072a08544554213836e05ac109822b06b61784116c65b12c508ae0db88eb072a234410ac195023d084e0db835b0bc21c1c4b1865d0cb6083a0b5c8c7036e084c0b5821504560b5c08f422b82d6084c45488c106a2232210ac8a91182233437f835a842705ac10a8213118e06dc4b1865d0ca6125a109c21502d6230446688c706b61bec46485910b0a084c18f91a48427230c109884083df08b40f7416b82d6231a10ac121119505ae1158841042a232404b835b0242232c14a88c3046205ac2eb861d0b3617f446686fd048505ae420816b118508c604b823d02d705ac42d42159082025c0db851707220e3c33885850902095409087f1118622fc32788cb055202b433784210ca6258c31e88cd0d121a6444a8257068e0a744548215046208f4437885b02f61d1c72242158242232c33881b707220e3c329863d0d32225418885d70d86216c10a82dd08e50c4609088cb0ce206dc1c8838f0ca618f434c889504ae1a242c288c30c3a17a42bd8436853b054404b422b84561644464422b812e04844658295118608ac121c151115108ae321812111960d6c0c8822b012e090c0db82a70dfa19fc466879d221e258c3c5886f0cbe05fc43f8ecf02de17a442d85d70c390a5632d8294841f0c4446c40978fc6025c1a9829d0faa1f8c0db820f0cba258c1ba8b0506b50d4e2438352862323241ca88fa853b0a7404b848b0902131c188843106ea01d41ad87dd079a0e5437e88c8898f025c107838f071a1a4c763431186ea0d6c57a87e3041e196c188448b853a10c43f1809706a6124a14ec375012e122c23f829d054a0a9c3fd429d841e0a74263865b0fb9131e1ba87e306b6131c37e858711f5131e3f181b7041e258c2c388fe8877196c32f8886853b1f8c0db820f053a1f94263843b12c5131e1ad83750dfa1fa217cc3291d690a763f2864f06ea1f8c04b820f0cfe1e7c3d387371d761c340b7921905b20bbc14e881104f6217a14ec7e3041e0be414e84bd1d6a1fb2241cec9131911961d58c8e86df097432f863c86a31c1c1ad4097812e0d6a14ac39107160a5204bc09706de1f441a887da87030e0445a436f841e194c1b787da8877197c3e64375812e1f421b7c0970fa2083c37f87e306230c443f443518e0e1f921a7c8ad09de22ea19fc33f10a50d161a888ee85af194c4b14097812e083c5a1898c812f025c3f141958cba258a0a7c3c71939025e0a0814f041e0c94078819507f20fcc3ea82d70f86180404b84db0d321a4c3e68eb50f9e1fa428887c909e60b8c0304195868a06543f1820f0d2619cc1c8838f036e18f432d865f10f506563f487e3041e0e441c581950cb60a562e8855a832b10c41a787db00ea1f740ca836f0f960a542f7857d0fbd0a5621883530fca1e2c3ce82950f7d0dbe1a28191041e1764241435380ea16142458194869f01d41ad86fb0fca1f8c2c2858f03290d1621887c50fc6162403a859303290cfe19f84f310450cfe27484ef0176211219ac3c7078a319a195c391071e09748fa4321894a374a05dc38f071a02ec23b4315855a0a9445b43139f7e356208fc11f024222e2076c12101da244a185c4f111d108ce2558232860f16cc3aa42f98c8a465a175c67324190b861f08d6e856f0ab490a42b18dee479214dc40b0add09ee196827a852b0ab421d427d8806438213ac40b0ae104863528120847706ac92642398956439211bc5a30a8508ce31c909a84430fc46ca420f82421f9a0f7c239037106563ee87d3072a1f520b6c27511a10486076811f07f20fb41c6812103de22ec10788af116a15ec45987ef02da202c0ab84e3098a49c445685910b1e1e1441f88a9009a06520b6c11f03de048445a8585116201d40b68097044105b608f812103de21f40b688b4844322ac1ca858f115105b62c288b10b2205b441f420f823e07bc14d8633024107be090820f024203b41fc838f07e60e340f7829105120d541a9834f04fa0dcc47a88a7106e144432c8477112223a41738b9083df07bc09082b706fe0fec00f829503de048415b837f064244044c641ef846603b4158890d06ea048415b80130032007411086ed0de208dc0f7891e846f0fe41f9812d243908861fd823b04423184119c35b01da0ac4486837b024201d400f801300320fcc00e838d1c7a3a7c85681f525f639cc7c3905f047208cc02c82370b02231a11bc2370d621abc65383c71bf108de5a3805d0d5a0f140a4c3cb192104861ad82370e0203b408f8149117622bc090852b1d3d04861ad82370e02047c0a488af0242051c3e84121823e05241ad82370e0222bc090829b829a1f42090c11f104a224c347880b105e0b143a887ef068a095c076811f11760d6c4a880a9024245ca0a4c35b046e1c0407683f9003e004c00c801d05ae03c40a486a312963b641aa80b1028a218441580e90fea0be414d889b04ae1a3c1a28b69098e1d44274917323b6441c30188ed02fe21ca0a4c35b0e020b5c07883f9003a05240a880e90fc61f0c3f487bf05c20a6c3e742e181520d543f182570d1e0bac1a282c50192)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14ec2ab854f0b9a3e04874841c827f103c791412181fa487a08fc5b3037d03ee03e8d5481db0ca486c40d59e9a336a063c3351aca0f2c63240bd895e46da05dc013030e063401040b180263dbc6c986ee815b0a941a18794814b195422791c4812f2d6c84a408382ca002a03ac2cb01fe470c0df4057837e0c3c0dc401f8cee1232009c01300e900668f483b480270064009811e803b0bcc3af40138242004c00c801d121e122400c820e803b00640098679016200742c988510ffa161c47e82f70f4e1c3423d82b711cd007633c801d0026121c24280b08027025c0a88012803b006407d40138026006402b80fa8027007404b83fb003e07bc0098d5e80af007400c809707f2029409080570b0a163c0bc4057824200641fd83ed0162164c2c385e510a22024434401d803203b2009c013003a0c7200cc01900ae02b404180bb06b5020e041814b012d020e1ad80ad00ae0064009801d010608f4244809a8107006404180ad00ae02f40ab809700260074122808512ea176404c40bd86b6025c0a280bb81aa163c11240ad803a02b400c8013090a026a056c14d012d015e05d8019017a025c02b80ad2606025c1fd801f02d102f60568019012e02f432989630c0a08441f29302817b02ec05680c7017a0fec1c8801f071a05bc2cb40c787220e2c59040bd82fe02ee05680bb03ba0cb400e80130ce61a4c10a8098817719cc3498215002600741088605032a027a056c019015a0f942df819501be0e345e386050167396c57440ad803a19cc34982150026027a041c3e50033083400c801d027e004c2f180b08033007405886530ce208ac6df8699071a05ac00c813f2562025c0098083029e02b406a8145045a11f404d40ad82d60e340a792b1027e02c404b85910b0a15ec0568145045a11f419383cd09e605b2056c157017602cc3fa88df113623b442388f5009a0aa433780ad017a095c1a3817d1c9902ce1c6851d067e0d3c37f87ff11d2241c0268464810702c40b5809707f20fcc586851108fa051406a85850165006605880130032017c2c8858d0106031c05840838162004c00c805f0b220fec1f985830c12025c041807d0ca619c41158dbf0d32007c1c781a306b6035492189f4845702c40b58097071a1814115807d042206dc145828907f6004c00c83f300be160c30492e4841b04fc058820f0ca619c40b5809707220e3c1c6869312c63a4410a82890c0a08ac881821100fa13a429592d9041a0c8c6af420d836e0d6c1c6815724e2083440587ef10fa224c50e88ac841b0da447187f908c6222a09fc0b1041e194c0b58097002600641c6814b029a0d6c09f858d0b0a017c06a822b12c504fe1ad8097029a04fc0a580b1041e194c0b583f9002600641f9838d045e017c11589630a22053c116847d016705b4059820c845f0d6c058865302d60fe41f9859101aa258c14491030a1a11f4117420f841e047a109c1092349083e1fc8097029605140a880b10ce205ac00c83f3071a048407688f3106a0d544c6825d05e211f439488e70a1a13c40a7c14f078a0f2c649414f829e37ba063c487042502ce37f83cc816302c404b835b01661e640a8823c816702cc058829501d902ce05880c7048602cc10784d3018e02c404b83fb07f2007c1ad8799029a051c4c68fdd05f22f140de40c7812e0544063820f01620d6c11e8097048a08c44ba80848463025c009801d0bb208c211ec3451219031e05880c7047a090e112835a847b083c0098b43012e0074118c14b0131031e0258231016605ac0588097003211e481582430afe0d6c0a88255047a24443fd88e512060c5405683ab0a5e031c38c878b1d16157c36d8466847b190c15386fd0cfe23a411e87fe84ab22dc45687ef015a0ab47598396848702c404b81510f320d6a118c0b111f608c41ad423d8f4e02b438680c6846323fc37e86fb11620a74475422d845a23d41858836845b08b441584ef105108b627984f711bd083e05880ec816705ac05883cd041e025c059820d06b61bec0a8816c81671bf41ad40b1816202cc04b8151023d08ae74990f0816302c405980fa845308a41e383c5193d08a664a83cb1be103267be859e81670324058867307f60fb43498215016608a432e84d322f2120c3694229819202c4109c22f02d502ce059836501620e041ad40b38ce61a4c10a80b1042602cc445421587220e3c1b740b3819202c40b580b3032a08ba059c2a10c8e1814108828904fe097c058816b07f6007c1ad80b310060dfa064c0b10ce60324349822d065609fc14486050422084c44582a1042a22d41bf82d91509085606480b106ca08b4144869306b61bbc295838081670a2434983810dde391c27f84e9104a22b4059867f0f3a1e9c745870d08ce0f1c06387ee842702c4484416f8c0e06e20b4c229037103ee4a5835a8193048448580b18ce6025c0db816f06aa09141ad8121042608b43fe80b1111e0abc149832b06fe22943448151028a052c16c88f3106a207c05480d1058a03243a9851b01f502c604b81b7045a02c41fd801f02d21a7c151416984ca025c058812110d20cdc0b48850842705bc09080970162084c43488fd0e2a025c058824507f6007c14981bc8427025c0b780b102ff0fec00f910f037105be0db816b012e084c08f910f12c60654116863f0cbe083c10682a7042a) (ReplayFast.packedGroup 6 0x3e4406f841d038a106c1e184ff15e2310c65384030aaa3b4c1d1800d00221894655841124de08c40ef9037043a16bc37f91ca89ff2ee49178cb486b3071420d83c3083a3e442df85a3044a42248e0853b19560b4e30e87050dee087c7d185f082a303ac0e28f9105a63d340a890e3196505465808aff02a10b4e27f907f05a6388c5dc8e2e85a70f8c012841d0a2e0b4c60d8c19247633f4019806903be49ac879845105c2163477c8315002e0d640dc42d3883a145c0e28bb9238e0f8c0128c59201e43cc2288db905c20fbc1f8853b0a9e123c71686870b9a0fec237867d0d4a1b9c16944ff9f2232a47c884db977232da26bc105080a0d8c7f2838a873b1adc96b8ef481d70e7407584ff09b631dc2968f9115b605a420e8c8d0a3a135c64344db89b62c445898ce1083a147406a8db70a5a0f94011810b089a2e0492d8f6d234a09ac33e44ff81d60e7427bc4f1247a336427acbb919c113c67c8830b1909082e10585fa89cb3e4464444db9f2230f21cecfaf0739118e11e903688531394636439d81d60e74214907f1d3233ec5dc8d06885303ac1ce84631f22037c1ef841d0a3e10a465a446381be0f7c7c88ca715e2310c2d686151da6100c2aa92df0826136a1cec4f11d320e745918bb916610e7620e84f50a2e3a642318cf9081e0f7c62c80251fc2303c7ff83fb07de1b8c586851108ba11bc099823b0cfa3a543438029073a125a231c3df0a2e31640128fe1177213dc2078c0f08c513de74c8d0489eb3a6428c871289e310747c884f10a2e16fc26b862489e33e4462184ef9772312a26dc23d0746136c81b44eb8a56135a272c3c9082d136e00882f089af04c42dc8f631cf6005c16e81dd06121f62075c0eb09ab431c269c11115e5131e202852d0d9a04347d585dc891b05145794483802e004402f4481881e00cc03490c703be04443068ffd1f310d56042930481d7120c1aa80eb0b72431c088803300d2077c5d683e50902376c30a848b1bb2103c307860d0aba15941da841d08ba145c232448b88f61072240c3e5218e0444019806903be2eb45d785bf083a101c28b847b1bb2103c6cf848b045511ee28e8dde887f3e3415f40eb806601a40ef9279083a145c23d90c702224994207803300d2077c0128fe1055a120437486e3087e10dc81b8fb5243a03aa23dc41d0a2e00cc03481df091a00946098c111fc211ea240c3e30901123620e803300d2077c7e083e30a2e147462c8c1f1a8616e460780ef206e12068e28e6b0901120e1aa91c70906123406f8033177201a486381df022237a46f28bc3062316b430a840f062112362df84071772107428b90c702220f9462c8de51782103c2dc8255055a122e3748503092a1a1c39a44838906077c7244483883a145c24140eb8aca14e47be801701d5120e2dc847a81df12e4077448187c600948e283a1092e15dc866447ba01e43cc17083eb09a90e761ce84eb0769119e7be831488cb143424a82eb8d060baa156c03300d20ab486344639ffe0fec3718f61025a04cc33e868705c10d3e1da834f09f1111e0ee892288771adc528434f8aba0d3a21bc3ef09623ed479f44258806155496f8425073d10a630a85ad0806155496f839f0746197400882f105f218921aacf910066106c1e18069218e10740ef92e9022210dc1aa85b9181e2bc428b90c7022200cc03481df0852189221bc517238e147c6468cb1160e16e460784299b3e0ffe37183fba06e1eda1fcc6b7204d0fce0ca8c6887db147464643cd8a3a3572077c2d501dd0eae2968fa4872f103c12a85b903190d4e1a98cd887230af4638438f8d4a4a8a1c6cb8106524a8a1c5cb6f07032bcc1bacedd251d0dbe0fa8d871c7a182a1adcebf035636ea1aac3c5079232121a9ceed1bb10d461e283c9187908ce2088232869f1b64305433f8826100419f4169882616b430a915102d10d1e2d981d9226508ce29384a91e1a1014115840504d208ca1a2c58317fe3df219fc4a904a90cde6248f4d19bd09a636391a8846708cc2d840efa18e392408881df04d203ba19ac46f017d0cae2dc840f04620b5a193c40f04aa08c421443238cda19bc1d7431d881e454c78643118c1a15741da845d06210c5600790dc86230f9405f82c686172ee464642f9881e08f416b42f783b2111a178c5650b5d0bb67b69273052d0b7610481b885af103c8a88e6704550b1e2d6840f2256436c30686e30dd21594765863d0d06032215bc40f04610abe16681bc855b04440ef8d9e854f2dac26e42a3804a0f7c5f0845121e6332c86083eb07e2407c01d803d0b1215e404f915117fe0dc2009c0131f3d02d600980b483fb004c0fe40b7802602da150c0131a250a760098d18852b004c81d427b802631e213bc01304ed095e00991b284ab004c78e424580262e1a121c0131de508f6009911e8463004c854422f8026397a116c0131cd908ae00983fe8043004c01042258b4607442e4932f0eb508561638205037502c628280b0841f1674721860c82d3004c30a85ad080a344c0b48ecd0c5e15948b28538841b004c5ec41ef832205da0cacbb9057d06365b281bc830b06f41ae818481733c0400b86650171061e33a92a082ff137c6638fb722c63e020bcc01b011505be09d85fa82db0da410f416b81f23e120b4c0130b5a104c2028c571f9905462008fb30892)) (q (ReplayFast.packedGroup 6 0x4d483f861501aa024c00a8017005200ec10381df035e392466b4207838a16b406a92eb037206fc0ec82bd00ba118c60683e50c2a16b406a82c719ee3a7c70a90c70c1e3f0408883f51fba34fa0d7c3e5004603541038311050e09fc0d5868724ba167c29d839b0862251404d409380f604d41f280230c2a36d43d781910126061c06a813500f606bc30a802307ca1ebc6da81910126068c12181c5070a093c01990c702220bb47e0834f00ba0d6c07c89211a7d0d6e04780fd0d750d3e24d81d909ee4acc22e80cb069d0bb60888e1506b6118c02e81d9021213dc63f8f5705da11e423e8e9f0e79118e07c91d486b7044415e811f0242057469c80d30015093e6da81910046090c678824f011a00840ae817104ca0264078810916660172127cf7d19ee31fc0dac53100b906be6da81a307ca1ebc01182430c2a16b4207835b025a11bc8a88291011a1c82049c1c501aa077c1888e49011a00840ae81b5035e05cc0b8853b04ca43bc2ef8099013e024c35280f10862093c65d431183be0c447248b1e86b70f9430a85ad081e454418892eb058d0c460ef9275040504ee09987ac826b008c01c82430c2a16b4209915106b501ee06a8d7100f633bc06a81351936396c9178dce826b03545f68be90c2a16b472481df218e044409a8e09023234dc07784ef20263f74229844107de1b4c43c413597d22fb472481df00660c4203dc0d517da2fa46b886150b5a104c03d8c9b0412183472d85651b9e100c013855525be118c8f3407b81aa2fa45f680390c2a1e4c790836100f634dc09a8f1680f7035430a85ad08260824306856b0f263c841b0803917da2fa41f28db500f61ebc2c18e09217e12542518517162901ee01c83e5082618542d6860d21b601ec2b585010276142628492768adf40b476945618d4a3cf426744bb853a14ac094840f0c2a0fbc7b087ad0a1a487437184691efa3b2c2cc859f0ad6494a183c1d90466411425b84b91d9508ce07f830680df104c088806f046613ea050d12313b60b3c25a845301410cb619691d6814318c413784bb011e040c050455f811e00822adc1d3039a11ca2a9c0f5159507f60fe85fa817702ec2b9454b862a3e4a2a1c451013914564eb89d08a1703e407a871700c1141e25a9098817f02fc14b45058a561b8c81f44ff8212027227bc5b303b231fc08481b90036005c0b08da90e4113c62d984ef83b246d2117c403045d0e2e202844d21da0e2a227cda1168d0be62aa840307be0e8c0088ed3089e16b417882f925bd13562028b6e86170f7c24b408b9cd2022a153c61b049b075c126425184a23eca06acf9701a909462a78225821a2c3a06acf910616035412882a7044a07040e881cf1f5a127c7c58fad07be4b34019838515f62d1c26a8cad0a563cec62d849d07d239242d081df037606e44f782cd02c61eda26acafb1f824a4a112c2510616035415384d51f160892272c51909361092112c0d5218e044411283ff238e13921ffcc0f0c320f7c9668db307fd13967d68bb9196108967d68429044a3eb426d44d59f163eb46538af107be4b348908ca90c32303c26a8ca507ff14ac1ff813e89ab13a420e8fad0c490c2e7c880d5054e13547d6830a89ab3eb4642449f9f16329a128cf9104a1094e20881a1034e05ba128c0d5054e09447d692cd04a607ec1e4447b8c26411a214cbb919690f26312841c84a73eb46218fad09dd06a60d481f520be005c0088e9484a30a9c27b424d8102094c60a81f3002e093403b807306f609440928ffa854f135415343ad8c32084419881a9004a4adc5da42a7883603541e482a7075a020403f861b04220cc4871852d03f63234643851d12710eb67d690e318790a9e1e480d5054e0d4e0409304854f08441988fad0a5a30f46238ac708023ecc22481d10a76155c2a78f81054d0d4629d8ff8866f30b40ef870b04671b6486d420b86e6082a0a8c5f90f2503ae1f284d681ab3e5c06a80eb02a208cc0ca8d7e82a30354119833702a203ac1a8922f07be31b46be83c90852360c29582bf0c3a2a7a1a8c41b044a0f24634433782a208cc06a907f226e06546be42d383ba1a52119cfaf02a303544c980d502a206546ad4151887e357477684d5197903561198337083a106c1e18e6302a20d4c06a82d309ae1392169c0df0a2e147462c835119c103560a8833704660d4c20e81c508360f0c73180eb0b7e168c84491c10a760eb4169851719c231647768bb101aa0d4603e90c1032206ac0d18e751c620d421d6c1c5066e42242a2853f23820e1484a868d0b462d242df815104660d4c25e841d0836398c28e8f41093e0eb46d287110d7a1e7416c85e703ba338403e90c1124616444924353883a398c23d8353177237947768ce089cb33747768de088f7146423d435183be03ea119c33702a203ac278841b1cc60d447c88adb083a13fc272823307db0fb464344ff838a0e3c8e0433782a203ac7c884ff083a14146f18c8b1dda135419b45058a3a37aa27fc0eb02a20d666ee8bb91bd50546075815106b23d341ac81c508360f0c7c8861101be100420e851708923ecc87183a1003e155c2a7800f00223e0474184dd0892489c0868c5b03ba022c2d08f471b7a2e24656435988360f0c731835920fe13fc2828e9919f514165dc907f004a48ec68344ff838a44821acc3591cc6) (ReplayFast.packedGroup 6 0x4d602d8019026a08bc6488ce5172a0f0c1e585371b8908be02d801902ce08bc1e58b9521f233b2117c01900b6059c2df80df238e08bc66a81a919cd08be5dc8b95078614dc6e6413580b6006409a8c911ace3e2c9678dc4826b016c00c8135006e08bc6328cbf16ae45ba117c0510796059e5dc8c98826b016c00c813502ce16fc06f841b045e00642df80df0b5a185c188833501ea12741a7836f05f233521b7c40f093a03d430b83c30b7e037c00c85ad1dd2077c0c3860d0c1e1b8c1b78dcd0aca147c7f982ec86df16b430b840f0c1e1b8c201902925be15540ed9228869f371c2b092de866b348417c8d30862316fc06f8c9305f23202117cd571ad206a630a82f882cf00640d4816719224b3c6b341678a32461c0b341a9803206a46488ce522fe34ba0d4c019082e0f0c0d48cbf1a1a453c7e041a9893614642d68617035203d47e9842519a906a629b8d2082cf314c0678c3e826b00640b3813503523a046b441a980a23a040a74135803206a463281351acd06a600c81a9259e32420d4c05100320f2c0d48da118e906a629892b082cf00642d681670352355c1178d68835300640d48f8b19aa32046e3802b096a3ba403381df0222373428f8419078639fc2d6840f0c2e183c371860d0aca2e8c2df80df1b9a363407c84d108620bb629587b682cf00642d681671ace355c28c849b0c2a0bb20b3c01902ce3e2c6e241678c2e00642df80df062233545d18c811eca04440908fdd0d420fbc25b8ecb0e8a059a188c49b0a32185c2d682ed88320f0c21241358796105a02dc13500b50b1e85d8e088543008c2af4175862a0e6c0ba84311eb506a66fb85071b89016e88d805a81d70afc6b885311ae5029e0ef839080b703ac00c81a90b5a18541508d6519c637b45e38bcb038a0f941768df500b637bc20780a70a5634b424e80f50212090c16381df062210c42678efd09950c4601183e5092e026c1a2831480b700645e58bc700b6033c69642ed87ca00645e58bc70c2a017407c8df50a621ac46f780a70a5634b4121849d058e133c2188f6b04050a8600c81a90b7e037c30a83e505420bb46728bd31ace37f40e2841d0a2e14746fb810904860b1c0ef830780d60bee7ea821c85db0abc30a83e50b7e037c5dc8be505da34d407a8fd31c0214ac0848243058e077c0358069022200a40ab91ad20550bb65f282ec85e3026c837819106290bb62df80df00b50a861f285bf01be18542d6824f05422f4c6ce8d671bfa0da420e8c2d043e14740ef81911bee103c053860f1c7a120c78942a185420abe5dc8cec85430f942df80df0c2a2ee45f2846101f20a847008243058e077c03480290f5e080a150cbe50b7e037c7e9805b1a690a1e6e2827d97723732127c1cf049d09b607a8d0c849f07142394243825a0cd2105c1d9055d03260918f7c818b076489f8306814f0f9425d4019803216b430b80c503b609f4108833101aa02cc06480a700320dec0ed861703ea361c4938e9f1e46182c2bc85ce836704dc0eb8e3a8337185c0eb8d871d3e1e4a064ccd700a20f1c8ae40c581920314740801903ae361c16a861702ce0fac74f8f2282cf075c30b82fb209a3c1a064c0c50192438c20284af0542035400c8cd700a20f1c0d48c4081934ad4062c093003102ce2099151208d029e00c86170b5a103c1088331006615248638e49078604440ef860d21b615742b283b508ba14ac23240938c2e07d40eb836f1b0e38f479192230b9e2e74850407b8272103c08481310a5602740ab826b0415016e1f2808f0046185425d8fbd01fa114c220805b059e36a4164863d0dde450c2b28f7d20d60fd48e7405b811e008c07e80991f7a11041f286bb234a0a1414080c908ee016c76584950972051c7ee406f895e1014296810121da3eac271843d08964114360863d03660bc200cc01901d6024a00cc0d5003217a4633922f1ab20f1c01683851cb2066c8ce839902ce002c05380c50e321e2c28983b28033006403d80d50b5a01bc1c98e5b016618540b48085188200cc8638481022232747e08c550a5a081e080815480df006403d80d50a5a16b42df90e30c2a1afc5d584c702d20e2a021c04324dd0066917861501aa02cc00c80850486335c5d58e49218e01bc0ef811122aa081c69142438032021406a922f0166185472d8c4115da00cc72490c703be04440378c9d1f823154103c0fd1fba03bc0a983f51cfa436a037d0c7022239240ef86150b5a103c295912b0a92183486d815502b20f0c2b286e30dd204241bf86850c79006606a922f016618542d6841322a201bc641802d20c60f0c3c982090c1a15742b585650032005c0218e9f037d006610484131ec647247188687003101be30a85ad0826454406a922f016601bc00b8793041206fc30685651d3e010e021800d002a104c89586e90dc605bc31e845304da027a037ce5b0826185406a8209170a3d8c937905b193a0964037851b194506be0928120816702cc5d340bf9d02343a049c09301aa04d4660803307ca2d7c02a807b0c2a39240ef80bf002a00ec16382bf1ae614c47e0805d1a1e04246d482c91f3902fe06a8cc1218e044401983e516be015401187af017e35cc7e08d0f02420b2c1ad40bfa18e044472481df006618542d6840f0c1a436c2a4855d0ad61ba41e183b50f5e117405f409380f6))) (q (q (ReplayFast.packedGroup 6 0x3ae44f58943154e03d40a38abb1975047636d82d90422000c95e86f112862a9c54b81471322285c152811d02360daa25ccc0519ea384c0158fc121450bd62688dcf190609e46e88cd70972126c015805d1f82076c17a85b31a4644fc87a84cc89a312ec96783c8897711fc20e44b99b9e09e46e886b109360cda17acdcf175603d49228d2285d328c455b8a3a85cb341428c8cfe85c70b8c4d78a3f05ca2902171c2e305ea0ba453142e393960b8c4e24043808612e438386ff156912e60218a970df62a4a25bc3d901c6094a242c0c71ab1120e706851b1c2511fe28f851d1bb1118e2988e12862311a41884335866a37b428d8dee81630fd405844378392118a1cbc4b3086d0916122839685fb072c17e401d8e0a00721aec63906b90c46208831085cf003c173447d808e40e2221c4b30a090eb61f183ac831b0ff40c6443d8962423a105c5bd041509a62028268814b0f84052430d861a2e72216c44d2501109633b867c88330f645564417a2ce1eda209c4051eed0f363379066877b4abc4f743bb8cde39421bbc40108850dbe1ec8b0a803b1a2c00e43618c8a474a1aec6351ca508de336823680274b6c009434f87aa2aaa1a1c2a506850bde96d82f6827b1a0c95f40b5816a04f2196c0f9065905266f681491b890cde07c84cc866b147c28e8df6865b345c07a8d9c862304c47a942f99aca14746b4420d86d20832173c42d016d05460a88df6816f02dc23b42dd876e124216dc03f07b6017a14ec40b04ea0ee412942799b9e146c6e8426d890a0eea131c2630a36147c6b942639af614746b84257927e250c37a894084a739bc8628296849726cc4d886fb1359062e0c5891e841b29dc53482e7152907064e989cb05b627120cdc3c108fe0ef20b4c453013903a65488a8f15521be454640e38cee09e2062c3cd057d01be8d8805c80b70d841ae860e809b2cdc0744043954e2a8c37e8a8a80330d8488140038006016c00c80e3191e2f1c021816919c62f2c1068def22fe01bc69640438006016c00c80e31bda01346b28043010a066c0e0801917962f1c07a80c51a5907060e281d90212245a0cdc00300b600640718c8f009a35940cc8ded0086338c8a683c30c2a2f2c5e385ad00ba03e40e08dc308064b7c2aa8c0f073e066c32e8327093637ba0e0c01901c6000c02d8c8f1bda010c671804d1aca066402e80f9038a453404285ad038234b424e8df523aa0da43588093057a085c182843103be09948ff41c181fa3a048378def09363d947d384ca8087000c00c80e31bda16b4021820903b213bc16e81bb1a5a005c15e80f5093a420c7b14093899e132c38291f28087104c001801901c637b430a85ad00ba08243c9860d0aca082407c8bcb178e010c6f789211be9013600c800301c637b402d8c8f0b5a0704671802b009a076c6c381f509de0af469680f51f8237bc7a8811106f604242958156809b00646478ded0c2a01740e780f903ae361c0fa8f8b1f0e024c16a8dc302c601441298191009a092c124814b1291094e0ae8bcb178e05c41328f7b233507060718003003243fa071d2e701c616b4001805b1ece021412b81c1038a319c66082531a1e0b2c0de80172165094e0158fc104a5095e30a81d91245038e001805d0c2a102c2d6856917fe45447ec81df2642016c9738f6704ae098c0c8819915d2320c071853b07320f0c82592990b39098e0e7905084af319c7748cc084a73ccc6b9422f99ee3f4c70a41a9808a416a0cdc4030bba098c1cf40038006016c0d4819b00320834561841c83ff14b41c541a9800616fc06f819b02d206a4871801903fe3e346e641ff87964b3c20c851d19da2e5415f41a98032000c0cd81a9041a438c6e341a98b7e037c0b483cb259e08346738b951ad1066e001840b0b5a18542b4906b17fe095a09ad05d00a5000e02d8003026a066c2058fd90ad2077c20d83c3239a0ef495d8c428337000c0cd90611fb1066e09a800303364b9c117419b826a000c1e581a9033607fc661422fa64233620d4cb09259d04d609a819b0006016c0d48fd903be06cc03441a9881615a483586d907b23ccc80c8c4508ba43f209ac003081604d428c849b0ad241ac36c8419078606a480c41358336000c09a8fd92642077c12983cb1dd23ccc11742539dd23ccc66d422f998a07fe83181b3805242ca0d4c45d09f1066e973800282df00441d041359ece000a03dd0b3008e01ea059c551245901ee7378e350d0e2b5a001c05b003204d403d8c910166359c0cc81c502de37141e5800282df01ec00c85bf01be05bc0d48df682df10740a8c51d1bf902ce59e84130b7e037c2d6861703fe4b2c307819b1bee1ba42b5825302de0be40d9809280f7016c09a80b3062208bc1e5841700f606640e2800380a61e6c0018029086205c41329015013901ee30a80191ad20f2c20985ad22a216fc06f81311d021e6c218807b02a108be09a80b300320cd4117851f245e3732117c05b0622104c2df80df003216b430a9151045e06640e28419078609b46e38dcd066e082410f91950c1a183c1b2856b0dd205bc29581310d0e29341968aa484db10ac24c8424845f18542d68d571ad2100c117829d04d90cd600c85ad0c2a105c1e184e504f90c4600c8166816716b430b85bf01be02ca17cc1db06ed08be21592df09322b820cdc4e90335) (ReplayFast.packedGroup 6 0xd048e0402f839a168c0f38b8b0d3a39847e78e63217a47f42f9817d237a00bc1a6902e81f706ac29a40f78ca23df2049c1cd0b9901c696685551eb20f7c33a86710b2901661118eee80631b6c0f38943241224aa005d27f00360d72000c0010016016403880311ae62fd45f88b3b00c20da48f980c1193901c602c80010f2e01640058001000601c4030809306d2072407b821f0322106c8c283c316060f0c2df80df029e2bdc2d9840d2322308c235827b022d03de06a806103920da46938dc701e601142068115083a30b437b841903be0c041328973209e0af40e040938b7e037c049918501ee01fc5b380c081ef0934635407196760166005800100e20164704875900c209346b98437057a06ba038c00b000201647048d3904b23824038806101ee1ac412685b31ae60da40e48437060a133c15e82650862466c8f981bf193a077c7a78dba80e338240ec80f5049a35cc0e28109135d0166005800100b201c2049c24d1ab901c6030809306d2072406a821d03be01c420d8bb9083a0f2c6fb836d0c49024e5dc824d1af50166000800b00b201c420e81c5230a18940ec807d124501c65dc8dd880b3000412682488017016400580931f1a000c038805d038601741b486db152e12344a140719676016600580931f1a1b6c0008003023a065c02e83690a6206d402c86f3035d0166092805d03922a5c52981411bda396c64d803900fa3c5407d81b1044e01c40078058828304940a08fd701e206c490f41b5832e01741b486db000606d40e1c6f10de6476c3758ebd050218b4138820c836b01bc4f58a970296250a08ac115028327ac54b814102963bba0cbc6db000616cc0ec82150de20714529411d8016024c7c686db1b9e09e408e870b00b904767c68bab0b7e1afc0cb811d01ea348a0cbc00b0db6000400185b303b2085437889eb154e05344a14093812600043cb80311f1a00040498b3b16be0cc4060800b1f1a00c468784a31ab20e0c0008093032e0fa42d484a11aca2d6425e8c67090a44943cd83990c9e0f320cbc6db0006103459d805d045a12b425786eb1a1e03cc08589ea81273e340188d71036a3e340188d7116be0cc400586db0002000c2d981d9023a085468786f1012504563789209025e3f5a049c0f5021227aa029c0d51aad002e000800300163e346ea805300ba070c1b48003180a30041088463022a32840cc8e5b012637cc28b8045081a085c0ef83d91b62413c8c885671f5611ac1108fcc822b301460080c08127070c0cc8e5b1be60114206821703be06a482791c912e6467c69e40539f1a000c59d84831f1a000c000800b1baa383424d8053247a3282029c1c503320424049843120de027402982652301024e0018e5b1be6103402280930736132407a853b0d4a34f42ef81af0362416a005c0010006002c1268d76818301f46dd810b03563ec47c180fa811340347774031849a0002005c0010a3a000c005824d230e48f4637400b849a3582000c00300160bd40448e1319e235cc0f38001185a0182000c2d905ea02245f880031c26002c6b98cf103ce2fbc5f98bf5038a2e6c0cb8b3b023a07647048d39147a0874730825901ea48241b380010062294c06e87510d21022617a847d0db60a8425c84c7167601741b484d103be07940f18b3b00ba16cc0e2800323e6087c0cb8089197604042578dc10e4e42b44a18145152d022607980c1022a022484340c196322c7474e87190182042c4ab44d1967630b402e44b989720a8423e82f509a2017408d853119dd134623e82a10db6000c0e281d914a61bc49048c7e898f12e4150847d0237079c36d8037038a2e6c7248197032608745b185f5217a0d9c33685330ac6046c81744b988fa0a8417a8cd703ce2eac2df86bf185a41dc02e811d1a450a8617a800b09722cec2398b5f19820cc400185b32342343c08084af045a1054263803f1b82044403581df0e4e0b548098459088a39a415044c7998246846878c670977486c7b244b980160bd46608d710a6201745af8331023a033c687447d85ea000c67a847d000630146008e0d08c6017408e80cf1a790bd617a847d967607fa20cc6ff0dee0c121c8c10d0d9a10142968bd5098d0dae08683378a5a106217ac00b000612ec7c6814905ea2ee467c42f5849203540f38003038a2ee45cd841d230a37dc0c88ca505b60044616821d1e621bfc0ec820b0dd6294a124c263083905265dc8e1e823b076460b400b801607fc20286cd021a076c55e902480173eb400540af8d620cda027c6f3241231c2005c4d100160dec02e800323b60d940e78463009e32746788e091dd21ac407c81df0602075c1c8404f86f601740e786db03ae294a005c2f509a2047402e800b193614c464e400b8006073c2318051006e0e0c1e3814917e633c4704802b1dd21ac407c806703be07a40eb85b318e206e412482bd02ba0644180800b009e02bc056414984220cc4298814919de2fb47b28ee922fe04440ef8d3703ae16cc63881b904920b441b5446388c6383208ec00304220cc426881db023a326c64e8ca118822bb428d8c171656315208ec2f500a2000c108833109a2076c25c811d029e2fd4678802b0b664af403381111dd2077c4d5824906d7006c23e8e34823b076c1088331023a33bc5f68c1722fe34da08ec6db03b6000c28d811d0212)) (q (ReplayFast.packedGroup 6 0x67667a8d3d1c1a033c70940c182fa16fc10b80df01aa38045f280c107220672060c21702fa03545f28e010b7e037c8e3841d1bfa145c060838a842f37d40be82bf0006386c91e82159cc633da0f2cd591cc6335a0bec005057d056e1e9810916fa009c2288ef707d64ab41d2411789563ed208ac10902b5007633a83be8033126c28c816a800b007400c80051bd102de1e1855d1845001605b8019000a007408a811717862f0406a8dcd083610741e185172322308c23585670d8a10b208bc115016e045c00c801d03ca34ac23080d501e6373420d840d008a0f0c611904b0aba37ac0be8f4083cb04543cb8004822b045400c8005003a045c0f28215191a34ac8bf8ce0842b323467090ab1df5079608a808501ad045608a8019000a007408b807d01ae1f8463b92591a56425c6f54115816e006400e81e5038e2efc67081151bd5079606a911b1b9902de00e8dd7003302dc00c81e5230a32d2103d15f088d079600c84a51a0e02dc00c8005022e035470283dd223638bc0f38b9b217a41dc0c881110a963512083c19105fd006600c80b7094a041c8c28c4a820f006405b84a501aa422c676911b1a1103be29681011f262cbc0ab823f0629006605b8117094a001400c93032609035e0ee81c71245006606b81c701de0b6402584d3020e248c4b589f7028a290c15292a301860064386821714a5041e1c680ef83ba071c077837513ed03be06a81191a6a435488d8d4681af03bc2969247020212bc8e780d7020e39c41e18c5908cd03be08081dd038e26bc49180ef13ee0514521846105e60b7c1778a5114823b8451f40ef82222cbc74f8a5309e614b452640b7816e3862035c1190706096c863806b217a16840f240b7822e02dc002852d094a33dc65193031eca044408c82071a7d02de2528005022e30246068c07181633dc0178e1b0b72446c6fa8033218e3f040888d3f1f263bec29683e5020212bc8e780ef001e006c18a873b068a02da002c005022e08840028e1883cb37c40ef8fdf1c2d078e06a8dcc81db16e41048fde816f125c24a8427016d00160768117000a03540cec215083903b60768117094a06740f181e48447126c3ad8c771ba90706067819f1c92431c69185a10381083619d82c2833b03b49818005033a0f0c738419da56224d2076c01d1bad0016076819d000a045c20e85192236422c713419d800a0134076c005003a045c20e85191bbd01368c283c8800b013400e8117033a446c252800521aa3832002c383093603b400280cf1a7a078e91a9064833b373c24d819d19ae001488d8dd4833b446c6ea807d03c5013600e81171bae12949818dd7009a328c24d81e3070633dc77483e903be16847ef8e1a809b326c677819d1dd22e3c706401d841a007402680d51c090836106801d17f20f5420080e508923ecc913852d002210bc00f8fb5069e3f1426e810d05a508868e38e24842f1d74884420d809a1074026801d022e1464712401d822e013400e841d041a3d3406a82158a3237f2106c41d1d323d341f085192236389c0cb8cfe803b013406a8117003a107428c8faf1bf900760268117003a10747688624803b0f4c0e6841d0a2e007420080e508921154006801f0a7642cc84485cd186a1a941a784dc803b107428c83d31842307c0cc8e7523e6077c00e8cff032e2db4713401d883a146460f81cd1b621eac2068045232206a47eb855d0ada389c827845d1a86044409790bf227a42247a084a309fa0a642a2801d103108160848ef6809b013470c41e59c1e33dc0678d3e833b078c8018cee809b06740268ca3038e07948908e1a83cb303460487ab081615a42db907119ed078e2d187e11fe907060ef811100e906760268117004e3ebc87984511c1e328c6fa853b1f7a073469f819902e603d4117815d09361d6c70d82091d1e1e4a02dc60d00b63a5a076d09519e9029601283e3074a026c2c68314809b3a64026802505b6064488d8cf70d3a386a026ce99038e0f8c0258393009a43046658191005224d407683d10b0616343b18cf7127a24ec3c5869d033a01a2026cf4d1d32071c0128117009a19c40528c091c1e33dc6fa849b00663f049358d3f0eb639248638e1b03be044407780750d9e01740d7c1dd0875013622883e31dbe125c2498c09181a33dc6fa854f0aae05340a38141006601347e08d3e81db24d4491893f07a21dac2f386810cf62e34320893b053224b407689408283006c1734117822e0afa08ec0d51ad2446c8458d84822f38ac70a80d5023a050408b808503c6324c8c28dc6822f06bc08b41b5a11606ae66d81971bc505060da811d9c2a03541c9811d097a3d340a080850a5a3ecc22483df127224dc49a852306c21dfc49f87670b1a0f3c0cc891c8283385408e84010a5a3ecc22483df0742045c8c88c23085e11c42bb83b6823b38ac70a8141023a06ac0e0808503c70f6449a81c39bca0f2c65841c1835606d62528de48357047470a8141036a0f540d585b91fbe077c73a8199196106d60d283d5184638b42ae8045081a107471081cd0b461724262809702fb30940ef904f10310506715811d028205f40d7d11b07ba06ae6828e2d032f1a740c881e7171614ec94e859882fb0f74252807d22263bbc3d88bb1040a497a0a0c7b9004a446c68282db03221a74716411d9c2a045e06a8e00822b) (q (ReplayFast.packedGroup 6 0x3545dc80b12042035e1f2851718b2101c5e783351bf60adc8328431031e105c0b18650816300fc06a80b101ae038c6c640d781121abc1b480b1169a077406b8a51020a1b52058c1c7007e05ec05840d783ba035c5288a4316860c340a582e282f70f9497a808901aa072c0bd80e3199105ee1b486af2442087c10e85cd0b9206440bd841d0a76169c28e859f0cf21c241a581ed0f7a1b820e5c3e50112065c20e928d1e6203bc85d84a901aa14b41f28c5916fe368c2078db70b7208ac060818f03be136418341838a8e1732058c03f01121b5405886d501aa04a4357829882533674071d0bb1e621072058c6ad053100fe01f80b1021235646ba80c983a202ba058c089007e35d402e86af0ab60c4c2e640af804639c483283c308620bc201fc03f015e0c8467940af807e073405780e3021a14b49518b8101620c7c0648acd19ae03ee2a3923881c700fc05781cd0112101c011810902d2038c0948fc900fa03ea094c1cd011204240b480e301f612947768dcf1b86088c6e840fb99de32ec35680f5159217244f4851b0b461b3c67882b719e9038e5b08cd7216e33ba057c08900ba1abc0e580af210201aa057c05d039600fc057805d0192042c0828eed197603cc0ee89ae815f0224052c05d0d5e01ae36a8298807f029401f8dd32176292c035403f814a292c17f80af021205a45eb80b1032201940e6869d007d02c60848bd705fe008c1ed852d24ae4a8c226925b0b76316400d86c5198e16342c18538807f06441ed90bb007e067410f821b08163d0c14d827506ca077c071846b08e218f42da860f1d3e1b943498371066502be52580892176019402e86af070202ba052c0b11be202948958bf917fa3a0407d810902d23d1c7318e170902084a07dce491cc6077c70b840f018103be2958129020203bc0aa40b1814a14ac274804b01f602c425e838d038e25ac5268521018502c620380a501f601940c1826f016238320c1c1cd1d02060c0888271218e34b20c1c10917ae14ac932815706ca0de41b9821f1f3a4a1207dce81011214ac02e86af015e2dbc9518b8107d6197c36886931e3604cc75b91a5008502be044805d06d21b5403780fb0419029605280c91c1602940648ded17ce2fac02580af039a392448a81e101861c64863834306920aa410f40c980462ca2057c023014a02246f68e0900663f048638d3702224b0c064812104ca017415e82fc814b029425e8089030638446f8849b0a3600cc49c80af1f82017469d810902d2404c0479123028e121c1648f6f04ad060e05284bd0112012c3568183053e03c403791b102d224544a080c30d9e1c6434986990e9a250c348892e853f1ab425e820d9232250408486d483071ab425e901308a625040a3c6d5059e1b3a052c0a5097a101c1f28089097a03240848bd702d2008c032804b0306410c0e3820d0d9e18d4344823d0d261a6420a8147013203de00d808d01ee0c520a3c2d906520c7c4b58a531482290c06186ff0e3229343a68147058a27da106c1c70d5a0b64528898f01861c6438d874d0e6e0834539829f2432406a106c2d906360c3c54a8a87067603d4160418392ae275406187190e3e1d343b483d105b212f403581c70d5a26bc4f491b9062e1b3c4e989cb0d120832035cd3b00d63842064c10917ae05a401182cf2026023c96186cf059244b43778183156619c42438489228603240ab4183828a0a4c09040a58112029402e83690d6212f436a91b101f7107c4f440a5a026114c1f2802325860d6c8d280fa8113060c04480a51dda42ec140c0d50006381c15f8ced04070f94011805f83ce39d40c8805f03d700a473041af97a20a020c7c497091e1a1c237842504063e7414b8f7d0022063a052c2bf011206bc0f5810901490a861bc8373052d02962958451014a0b82138cfd1227107ae0d781830112035415081eb01aa13a402590bb0a5637f40e6838d04e10a860c180d5011207ac25e84070306022425e80d51d0242ec69a8dcd25fe168c0588e06835f06bc0c180891d0213a402590bb08c2035469a8dfd01e61074085862312ad06be0c1808901aa07ac25e86d508c2072c0d7429983ba2942140c02f1bf509c6526862312d5060e0c182be847f08bc07a826e842b383407a823e8307060c001821484df37b47318cee849b03d405f42459dda330401981091f8e055a11fce811a7907966ea81e51b85060e15f8183042b022485d8eed1c3608546fa422f9a7a34b47318cba842f168c97f41838b72060c04490bb1dda383c6fa848119ed060e25e80890486008c295831d081e16e410b83e1201e114417083ef1b7204ec11782970406450c0c1860c845f008c15982b90e9d085e0448213880e02c20d8cdf51c9233da060c5b922e23c92058c2b70b72090c295831d018204245eb816905ae02c40b181b904060de413586cf067105a61378168816303040848bd7056e16e4121852b063a0b5c0b18651016206c4101837904d64c52058c40f04aa16e42958f390c1e0c24058815681830adc2dc80230a563bb40ee92d9048a006c0b182d708a641b48cd82131fd102260be80c107b6135c06082bf02fa000c2df821701be08843d8808884430bfc52581910442089e20e8b9b05c908866848e271c5a033c6a342179c2a3034604821719ee022603e8088842f383c0678a4b1a7d) (ReplayFast.packedGroup 6 0x6c3ba403d806e000c0ee85b90046041492b8179254500de0128039006e00f406a805f1b8a377c20e90bb08fd017e01b803d09ea020c01e803700462ee402f8dea810700f401b80d5223609f2035cbcd035e37e201ec03701aa01ac01e80030162008c04c90bb0442107428e805f1c3d00f601e803701aa01ac0848025038a01540578df880d700dc0448003010600dc03580898112029630e8024811300dc01e80d50212446c0e2841d0a3e02bc702403d806e0354044803d014a02c66728cff21763e3467c40a5806e03540018023049e04a404c82db217606440b682208133035402f8dfa811300f4001803700d6020e85d8bb9044101ae5dc8280807b00f401b802500aa03546728bcd17a237e420e802f01ae37f201ec025007a015688d861c807b00dc06a806b00aa0cb495c80d5007a01f60528e04807b1adc01e839c80d707240e68b4680ab00dc809844100464b0c74083e506b646941428477231e125201ec5cd072a106a01bc025007200dc66b803d000637545cd819105fe079201ec03719ae009402a84070c3a374c88d8dc307ca373c35685b9039a06dc2e483e72036431c29d8111007a103c295822b055a17f42818acf08c900f66e782791ba205ac0e0805c806f009401b8039807201f401191e080770f9418a8db50212005c01e803b1b5206e41ab81bc806f01ac0018055006e3834677808302360b1a01bc1c5004a01541f2806b000606dc04c8b1f19ea00dc85d8cf10a3614c436d849b1776017427c84fb03be117408884f6806f000c67a85b3163e2c7401b804b0046022402e810903b2028465d823f093a4bfc4a480d901861c6405891fd043608740c983671d3902c60ef85ed037642b44d94099804a01540358003036e02c404c40d397be08cc278812707ea1b5c8ee40b1a176292c17f8b550339026600183e5040602246028df300ba39242d981d90212077c8da81bb214e08bc0ce90ad059a058c07a852b027a092a035c02500aa187488d840700d6382c6778ded0a8e39c472485b901260e6c1e181df0d5e10c4863805d022201d469b81191c12103c295822b055a140c247406b804a015430e911b080e01ac6798df1218e0444012861d223637c42dc8e4903be00cc5fe83e5036e008c07b808900ba042403a81690136026469d80571f82058c1938e10811303e4058406b8d5a07140c14055a47a01540018cf71c36079c5cd8107036101566eb8e0f1c32071c2a38093262e00fe08480ae804b00fc83f8024807f009401f80892176000201fc02520fe00940448001007e015426a80ee80ab00940448001007e35646b280551ae2135401240558a563bb46608033004a000c6bb83e516be01540448067022239240ef806b0d0e1a0c05f81d918fe429c6388f9d003605840b182cd22d61c8205fc24d0066019c5ac84e908e61ac405f8e4900664bfc24e81130b5216ac2f584cf07760ed2035c495092e117421883b506a20e6a01fc02520fe0224012800109aa00fc06a8089004a0004776806b17723392035c03f01120094001802301aa01ac02fc41b0786017a035cbb91bf500fe012808900020f947768003007e335c67a8cef038a000477680031d0208fc03580b1804607141b486b1043e0c140c8918b02ca05d201fc025007e0222041cded1cc6383201fc003040638340008e810006375410a8df31a7a0e0c0e28033218e00fc035c05d021207644d7403f838a0da43588437043e0c140698082804b00fc7a6806b004a02246ba8bb91af901ae01f8f4d011201ac05880252176107408ec51f0a3a3872058c03f1e9a02240358025014b03545dc8df880d700fc7a680251c1600fc04481c500d60714058406b968e1ac40354025807e3d3408e8089004a02940a4d0bb049104760448025014a03be06a80e39772359a012c03f1e9a022401f80a5004a074485d80e2804b00fc7a680a51aca029401f8e99198200cc1f080891ae207445af8055004a099c0348d7703be3f84071852b081e0ab430686e30aca0fea071cd711ae614c4058805c814b00fc05280891e9a3a645dc8f8d01c60f5c85d819119f21a7488d8e1e81c703547a683e11d322f4c5e68bcf19ca37dc0d7852b081e16e460783fb072e1b8c28887830c1d029604481c7007e3d3405280b187c2009422881090a863b7c04d82650a7607bc18a403f807e02c407180d51ad6022485d8f8d1b05038e05880e3007e107406a80c52176355a071c03f011202c420e80d50a2e147c28e811d2176359c0e885470b9a48e4357810d08e502c6058803f0112038c06a8dc9217647e2071c0b125ea00fc5fc808901c642ec88d80ef1f1a3402077d0bb0292107428b851f0a3a3874714810d038a03ba0a4cb4706d21074613851d03ce38a2071c3e501aa33a40e2841d1772145c28e8df91bfe038c08681491c0603be0f382fb2179038e0e28b4703ba081c07783691a66290c079814b135d02c601f80e3016202240c78197217648f40bd419781aa33547768f8d1b8d063e1f28065031e42ec88d8f8d0355063e1f2819701aa2e846e5841d177214746e28dc7029304346db814882f73e3466d41498a5a2bcc121823b23c5038e044803f1f1a073497a80b107ca038c85d911b036a40840a440e3811200fc0e680d517724bd405880e320423392071c3e5039a00fc044841d032e))))) (q (q (q (ReplayFast.packedGroup 6 0xafa099c10500f60cfc099413d8d0e0c2a082c1050265038e0719118826701ec007801901aa359c0d28027001e00646bf91371afa035483d8d6680f7003c06a807b026604f41308cbe827b098406a8f951ad245fc9138d0c826701ec082c00f01aa04cc7688104826703547688fa91ad9046e0868c32820b438c6b5407b801e006403d8105087e35ea082c0d51e66359a03dc00f0032330c03d8105083a098c15f41059afe03546b38cc3096a10248488d7d01aa359c20d83c3020901ee06a8d670662344404c917f1af5003e007807b023604b606a8c80823701ec0078019190a3d9c645811b0c36492c0008c8c823732242d181d1071e172203dc019001e01ec7d7811a8253035464a411b81aa324203dc331001e0064768807b093e44dc65440f78c360002007c331001e11ec0078019066203dc06a8f671b8a035466a8ba308360f0c08d81279b8e3e340f1411b9b6e12a420786190a5a3ba47b281df02223e647b8921d08d21b8c71a820f0aca3a8417640f7801e006419880f703ea14b42248401000618647d983df030e153c2ab83a11f0205fc00884dd021a1ed436885b51e6903de06a807b19ca03547b28dfd02223e341ff8df6801f006400780f706a603547e58dc481ef0cc400c800f01ee035408d8b1319aa0dbc044ccdb0112107208dc10701ed0326064836e820f00ac7e38af281ef03546e28baf08ae122c6ec400f8032003c07b8faf1e5a03540a8841c81ef3f2c00740e388aa11ac2ab8f46816f309405b841a801f006419880f701c6041c007811b01aa3e2c674411b801e03547d48cea801f00ac29380670222499477481df0892100468f8fb307be155c1d0800f00222e244fa86991e31041e06a8dfb01aa44dc7c58df881c7038c07b41058b4600ac20e85171fcd03ee20483d507720f54200840906ee08c41d0917d001e10f47da40f7803203dc7d780d519ca37dc7c58df901aa107408380fa81ef006407b8ed1020a044e67c8f8d19fd041608283d303a20dec20e8ee903be041c70f8c131c4242248e086f70a761c140ea8f55148a35e41de41078b7e14748bf803d1a8504161d480fb81f6333467e8f5d03a6470207dc02b03a210747988ee900ce18a42d181e91b3247048448b491c42307435a86ab0dbe13b42f890950a5e46ec1c38fe2803b19dc00e40f797263e2c76880ef99f638748bf8d4081d7471c63540e38662026206bc3df1f6a0e7a052d0ab00b703f47ee812102aa054c1fa829325860274006847904d900660ca805b0032029205fccad0a6232d2052c0d502cd017e06a8c968033017c02d8fcb0662029400c841d0a2e056a00cc0d7013202fc00c40d780f631f200cc07b1966006465740bf8006471c04c8cae814b0cc406b80a4807b03fc1bd81d5059602fc197865f0079035e0848ef716fa11440ad801500360fac04e819b04d6334c2b684b680e349140389122807b1b3c2de803c814b0294784841d0a32130c03040a5972644746238b4718b646842618cac80e30fd41dc405b80be016c03880a50662035c78480991aa503661e9931a81af029419880991f162ee420e80d38a3238aa064c67523d502fe07f8b2480e301c405f80a4818b471c68240bf866202642d1837b05b207445dc841d0b92171c28c86b30d5212fc29f9095169230a41c381d5017d01c605283310132471c20e851f00e238aa04cc3d50812469c236852b0772012404c813324ee094a052d137014902fe1398856816343cc29d8f1080e3186c03840a581aa48bc5dc8e0480b7016c05280b0817b02047c740b19f9602ba052c33108f5016e02f80a500b602bc0158bb9004e130c2288fbd1c5a3f046a340af81aa2ee47034099881214ac8d3846d1d86003477290c880b7016c00180d50056026470280af1bfe3f04298844f1a6502be015806702220ffa02dc09901aa00ac02d8bb91c023f0400c80af1a69016e1ef86190662103c29581f50b7245841ff8f23025a142402d40af9b421182052c05f014a2ee468440a5813203541574099866201ee20583d3077218642b485b717fe01ea02fc33101aa2ee46e6805f00d710241ec83b908ad017e5dc91c71bc901560eb8c70807714ac761403980d6339201bc4090461009635b92d71b1d008e011907f004a1874011802507c20a8c87985890b0a0c54170814d1ded008e0128039004600dc01d8d571ab242ec01fc0c5083900ee011803701aa3562011c037013200fc01183e501621014366810d0a5a138c62c83f50025008e01b803f0132000c5af8025036e008c1b5805e804735c41f280031982008c6b280d32176343c0678d72804716cc0ec803316be00940db8023014200ec68781a31f8235cc29582430542091201fc03f014a026406a80370a5a043402a8d6b03a203ea052c03f013200dc06a81090192029202ac055004900fe04c80371aea074401f4099815e07fc04c40af815e00dc058c0d5057e052407140af806e026466081ff006e35c40018d77057e11cc07590bb017e359204cc0af08360262057c099006e0f142398025261a0afc30e911b251a35aa052cd7d1ad6471c85d8d82813300dc2398d750ab64a3415f40898a3a338201ed12720e500de01b83e5007a135c0524083880a14b408080bd012a49247d5844b20f9017e80b8415002500f601e80370b7214b42168a471702) (ReplayFast.packedGroup 6 0x2ee41b48dc5021a363201fc0490032003c108803f010a47cc1b291d919be3ccc044403f80920064007905503be3d1420d83c3239a00fa024c0050b46006400781c701aa012420e85c923e61c146e64049800a168c00c800f038e0124801841d0b9247cc3828ce0809300142d185e90032003c0e385bf042210742e490b123e61c14014c61d02f9001600280290252035400280290032320402490e319210126014800502cd00a60148019001e035400281c5033237240248fb30a76401c09a404981aa00a4002807c805300a4001801901aa001402490e31b95012601490e30032003c014800501aa066420e8b9b19aa0a546e3851d1b9900a6917801901aa0a1c002c049003200a40028ed11911012601480050852329a014c0050296438c9258019190e00647c68c8c803b32140f3841d0a32321c0148068800b00640078211000a0194042801d00923b44030804d07aa019480180831c4603bc72582cb20ae3c4a041c41d023a034a030c21120063ba40ef804d00c209840ad40618422018420585690b72407479240619c46471c71440498482400c7748b8f1bcd007606f911d003900fe6f18f8d1bd5007600e8003005600fc8018bbd1bc63f040418d28807f400c6f191c71bb90076925800320060d62002c01901da028c06f801d007e00140268d0125921072002c03f01be028c00e83d5232210343d880df2162038c1ea8c230032003c2b687b101be084482a841d03be04748898fd7000a38c40a2857f0af6498a01fc0df0146007400c800f007e054420e401d80920f5483d8555244a003400892a7003a082c81b4049809200640308cdb16260dac8e38cd880c31ec4206801300c2012600c800f042242c402490ae8147006405180ed800603b40d2826119f63ccc8e38d0081db09040768cdc814700640078211014603ec0a6841b0786054c042815b8c3a081a0a9d191081a1ec400c800f01be10740a880e3869e038a0a8c2110482378428e8004829b03ec051841b029a00648718088829b0f0c2d980df0f621034611856708264a8a07dc0a301be03ec925803e8147028c0a58019001e084420e811d0c3a00120a5c0a3223a0182075c36923e5018620e801908fe377c00c85191bc9013606f8098807f00648588cdc8033018400c821126064c1402680d5007e46140758f33192103ae01f80d5230a3ccc0b3403fa30a00fc0a540c983d61e8a01fc061003208449819305007e461474083c8807f00640308211094a461406481e70706106c075841d012e00fc577802e81d7018457c8ca7238e03ac65640c9988e310c10b8c3680c3000c8c280c900c2017a03dc12502423fac07e82d107ea0622030c07b06c6461406a80c900c231d403d841d19322b0c1b48295184e079c61f407b819203548c28c9100f6106a024c1d90091052e26d8ca8819303240a5841b029a0f0c064810d003208442df80df00060764024801d066d05363d8840d0025052e06481ff08360f0c611919101920a54206822d095611c42968b81089a46941db40498b66005c02481bd1706429a064d185083a18942df80a381be01aa038c1990146418a029c1810bf500fe335866d0bed0066038806100a600640078331007e05440a6403f807e0f14648807b97724ac201fc051007e052c03d83c5048e43e465a408ba22a054a01fc1db01020dec0848153025604bc06a8ae5007d01ee1238c9480e30184029800f00f6022c1e18070811731ec028407b80c2014c00c800f0662022c03d83c302a2091c06484c102b501ee03d805082a3043420286cd03b614b4271861b157902fe28e8cb680f70204206804522264b8c0fb807a8117014c00c800f0662022c0a5824700d6471c656408b801e014c7e580190726022c0288409017d022e030800f00a64af47e58019072601441e183b9011602fe30d8001189632ac62f80cf0385022e1e1806102120cc48049289002a00348964029805242ba030c00f0032014c03080bf0662022c0a88ad525460aac5c0415b848e32b20a8c39300061c94257822d082a020c30d8001160d05260798aca817f014c030808b06a60e02045ce8100a6003c198814900320cc4030805303ae492c05f85b3080a12a4085876f08b23b6c22286c1011502fe06a8ae480c30184029800f017e3e820a6c247025102fe007801900a60184198814b029200640078053048e02fa0a5c247194d05260a48e4f02650526040813380a2091c075c06b0451018600c83c91d02003c00c805301d60e4c09982a70292018462780cf187505260a482a707262ee40e18c4b2342317a0a4c2a700a104ce30d8001195503ae00c80d50266059c64840538032052c0758c6900a6006406a8c6515a60522075c01918da003c06a8c6501d63ccc6158c6f042e3132075c01901d5052e0a5801915a60cc406a8c65029a30e420d83c301920dac635847301064684626414d80320354632814b15a60cc4206829508360f0c61191910a5a159c238846b04ee112c34183b6829700641f9414986620dba099c33100d5028605082cb22950416088805a80f7043420687b1075500fe30d909e80334614007c00f007e0064029c43f18d50066007803f01aa3194631801925f231a201fc00f00f6014c08290b1007d0416007808500f600649828d5a80f70414007807b034a0354099841d05f2)) (q (ReplayFast.packedGroup 6 0x8c042817d260a051c0c1817f030202b40d2817b02f2073448a86ad12463ba44a091b903c2431c0548930828f04fc0328023010a4c140be814700ba1b5412981b10a62064a129c05d048a25020a3c13f00ca008c0429305021205a40a3824b836a08a40d581c10066418a0a3c17d0046021412786ad1232250407a814701c6094c076413f80ca08441988fad04ae05fc0bd90c702222bcc203817904b23a04295824b025e127407a8f29027d09660888065044204bc0908fdd1d3e0fd47914257848e08a402842558542055a129ce5b01c9093e011819d015e093672d80c8827f103c12a86190fae04fc2b2850306561a0c248424b8d5a05b2124c4a702d908c620783c7046107d60fa901c848b1abc35b819084870eb401142418046025a11fc023031108ee03a805c8467126c25e805d000a3e12118d13b07fa4c7a113c109225906162d981d9059613c40c28aba80db474403640ad8046061a054c0a90159039e969822680f7039c03d416182c241e2117c4b10621028656080a0845b03d47f841efa0064c6415f41eb8ab2116c916402f83d607bc0ce802f0325036e04b8089042e00bc0e040a7870a127427383e90bd63ba2036c06d014e036a113c5b303ae429c83c8daa80df07041238186800b00140374223800a0962110c00522a908760028c02842f00145734215800a2ba2109c00517f5083e0028e16841b0014576420b800a2d02103c00517f9080e0028bec80bb001402e41f7800a2fc20f7c00517d507ae0028be683d3001460441e5800a30020f1c00517ed076e0028c04839700145fa41c7800a2c7a0e1c0050a4907060028c9e836b00146f841b1800a38420d7c0051c3106ae0028d74834b00146ac41a3800a35da0cec0051ae1066e0028b5c832f00145ac4195800a2d7a0c9c0051c1506460028e0e831f0014704418d800a38520c4c0051939061e0028c82830700145d24181800a2ea20bfc0051ba505ee0028dc282f300146e74175800a37420b6c0051bad059e0028cd682cb00145d3415b800a2eaa0a9c0051ba905460028e12829b0014650414b800a38320a2c0051c3504d60028d72825f0014691412d800a32ea094c0051a75049e0028d3c823b001459f4113800a34e207dc0051a6d03be0028d3e81db001462a40e5800a34b2071c0051a1d037e0028df281ab00146f740d3800a323a064c0051bd903160028d64817f00145e540b7800a37d2057c0051935028e0028ca2812f00146334089800a2baa041c00519e901f60028cf080c30014677405f800a2c6a026c00519c501260028c40807f00146794029800a33da010c005198100760de90410041001600280199f5a008a007ccd10045001600c8029007e04b400c8029007e10741f68019007e00a40028adb15ba0dba002c019005200fc642841d0a32321c0248019005200fc0028c3d003a003a002c019007e00a4642841d0a32321c2368409000a011492a926f07824a7c64540499e66322a01fc03f01aa00a4024804d192210747ca8ac2809b03540148167009300fc1308029083a01f4312803f005202648d38ac525d24aea01fc04d0032003c06a8005005200fc56f8ae300be00bc61f403f809a00640078005039a012401f80612022115201fc3d30052006401f800e809310740148aff01320122026c41d009a01f400c800f01aa00140e68029083642241e1853b0106324c28c91af1921020e0028019001e073484485a30b92192420d83c3005203545718adf0b8a324404b86a907120e1c3c38765079d01f67688b9900c310740148624809b00a406a8c97083a2e64024c0bf195d00fe04c80c9158900e60ef91ee805300640078005039a00a401f803900c20f7c0028019001e08442df807c807300640078005039a00fc026803908023ecc224853b16d6347a01cc019001e0124002802901aa16fc01c8bb91c0e400c676404d800a00fc1ef93010032003c1088049010a00a406a8083009a3392041c019001e084404280d5177201346764049807e00a402483df0032003c00281cd042216fc030807d9f6614ec2e686a5080211241d08011244e14b482484dd03ba0632030c0d500c22ee47c68df680c303546fe91c71c01012601f8019001e0014014804907be01849808443026214ac93280d520aa077c937807d179e2ee45f1407d802e00341ef8fe107f6153c79b406187be035482a81df24de00340578dfb0802408a024c0050032003c0e69121007d00a60028019001e00fc1088029010a0124030807d0ec20034072804d02262ee4062407d87aa073420e90550a2e077c03e840108aa112429d854f0aae007c2e385cd25e2424a03ec04d19fa471c6814061809200a401f8019001e00140e690890a76107489e8455033247cc38282268093006400782110052021401f80491e660264596804da3e60d948ec404987aa001400c800f039a168c844841d0a76145c20491a708da47ac006855d074630bc2f840298052012401f80050032003c82a91f303be3f5c1b283d51846011420681a50b7e08448e4812f0c3a1bc40be804317723e342bb84551c3d01265cc803e805300142d185e90032003c2df8211039a106c20e85c9016e0f0c0ef8c231e8a15742f886f7005100fe00c800f01aa084401f91f306ca049c024808523b23352024d1f306ca03542958acd1b9a) (q (ReplayFast.packedGroup 6 0x1d6c018403d8032002c740800f025e12743ad806b02f5009698c80ee801f00f4012800f0032053457e81e5043a002c055806b01bd00f600c800b001e44ac0a68afd03b6079410e84e9004e114405a8ec11d0214ac1c2814b024e12747b2811107d22d2c72485a10786077c77883a5092e123c7b086870d0611bc2a78fb51d221b9c3bb4031a63202da015cbb70141002e00581070121002e018800b012200ac033803d00c604bc05381292006038c30d800101dd029e730824701c5018e105811d005648bc0948e6100c60234071403d812245fc018c09100ce3d94269818f006206c498c818c8063002c089806500ce0244018805d1eca00f41108451200604d477481df09a6063c08290d7223a0f0c05380d4807b002c0338091022600c402e81cf1eca134c0c79003026a3ba40ef85e925fe03f42f681b10c3601540eb9052806302440188107031d00c60338091039607dc8018135011a063498c80f70361002e048800b00ba040c16590ab243d002e018803d031e024403380651eca0444774900303be04d40e581f70bd20414060800b036243dc08c400b811e417c0f58163001503060ba80fd018206c2082c011004e417c0ba81b101fb151c08c403d89760242018c0310a5a12bc2268ad517024a8c21182aa806300c45c981790122019c77481e7033a091c0c880f7032500c6018805d0122019c07c8f650222400c29882bf1dd217a45c980fd024205b43798247157e06bc2f6861b13d500c601e80670122019404285e901fe06140f78030807b041408880ff157600f2082cf650121033e24d923e8123041404b8215041a06240678187172603b404691a100b90236228820503aa04240b4801b0122023404e8f4719a609ac09140cf820a025c10a820d03120e4c03785b303ae04ec050836301da033c057413b80ba041404b839300de019409d81ff015d04ee0c4810f8a62028a082c065042202140c48067260a02bc0678e63217a03b408280d280cf003c033814b001e04f40328153260a4a8c0428247041e1b340ff40a5885a1b2c226810f198e2e048b391650ee9019e09e813b001e05440a980cf024e019c05281a30c3600040a240a5819e049c0328211010a396c05280de80cf083c12381a300ce037c1e3814e815746740558e58827b04ec007802b027a3f040a8413d9726049a09dc00f0299048e0b082968233168c0e98e5c822b09a42d840e1804a400c0d240d983e22e7a065c52d04a1007e1ef84010a5a3ecc224853b0a9e155c00f90930b9500c6007861d02fa06ac01881b08183186c000818c8017100c0058b37206e18f484880d91712105205ac0df02a2079404c4025804a054a056c7390da61a0c24b40a9a16a047a005c62d0c6e0b540054075859649b403a409583b216cc20190a7077a05ba02cc11100b1024e934817a80b73f6c937401d83b2007201ac3b3075e00d41dd400f804a00e4001800f0362016c001800f02520094121917f0381003e012800f007311442959167004e3dfc1ef813d1fc2123c2378451004e3dfc29591672256103c1ef8be121e6125c1f78fb50b0a04ec371818a801f00e402d8025001e001404a818f044601740b5851708a2009c8798093027a3ee204ac00f00ba016c01c91a100c703ec0658232801f00e402d8025040a018c007818f044603d4049c01508a20f7c3b0818d02821ab424785170999003e0318119004a081400a800f011a006c22880271efe016c03283df17c243cc3b083eb07e2050424986710b0a15dc0608bff010a02d448d4063804a081400a800f0122006c2288109013a05a40138f7f00b6082c07685b51dd2077c02b405b97260092025c6ad099900e67d78025804a3ccc01c802500ca000c0ba805b009600ac7e0812f00c602140524063807205d4012800300b6024c0b281810306018c0bc849b012a3cac054829d07862d2a054c0fd06fa42ac0ab409582f2145c0b5803d00b9018e07e802508162e04296844d254602545798ad5198e048c6d782dd03e9016e03180ac80730094799805b004a102c77483d91c9615a401c406780964c0c052405b80060094031823f00464c0c98280af019e03b402d81110366019a031c06300dd024e001817e804b02a4001802500ca05ec0498187022a101c0bc8619010a3ba42dc81df02da431c088813f1d0214ac15b815502120384792413f822205d41108531047604ba08ac61906a9024e054861900450096012800300ca06d412380c50046073404280b7241642dc06440258152000c2f48619004600940f08e710355009605486190006008c981920b027e3a041e38229018e4ac405785530d5a0454049805d072a009209fc0a90c32008c00193030bd24c140a3813f03c3053c72d81c0829f00cc1c181cd0f360e64724864f0a7a07846d283232262139c2108ecf046e1e342e483e90d1a1e1a09fc0a900061864011813e828f053c1e38229018e4ac405786ad0a36126c0498395099104fe0a381aa8153000c05440c18d0e15dc0fc40a980ca04fc01180850152103c740852b046202b401580671dd204440ef815502120302118c13f00ca008c04280a90a56482c08a805d0462156c12781dd07f1092e3be81c2846306d411881c0822b019401180850a56042408a815506ca04441258147218e47cc0694147818e39c2054c065027e) (ReplayFast.packedGroup 6 0x2ae37d86ff146e28c43298ad0814f1bdc1589159038502960498eed0262097c13f8289051618ec0db833124c21bb4108811d042a07a429581ad033227cc51a8a2d1476034437f86f7134e28c451c832506fd014e0298296814710447bc40a1878e4492049c0031e0a13aa02cd1f306ca0da402c805c812302dc83482be811300640514083828a1d6c05b407d803201241e3802d20c6008203ac0630362091c25240579cb605d2009c7b1017d00262268007801206940b68057002605d4616805d1e7604bc03a81cd000e05fa03ac009034a015c00c9005030d01660868acc80af004c0ba81df001201a402b805902a616fc098926f1cf6005400680171ebe433c04d405982da00240d28057039a168c805817924420174952913c80af004c0ba80690012077c0d2817f038a49bc14a85b3002e05e40df81b9057a076402e850b23aa05b2009c01302fe015c03a8059001205fc03e805d0a5a06940bf81cd00d2042c941809d0d4a099489e83031e4e054a03ec009034a14b400c8187039a056c0b28069021a331c0cc91f306ca055c095917b00c2011a03ac12f02b6059403480f101ea03cc0bc805d0a5a2e04052838d04d62bcc26f8f0b1c61015e00481a50032061c03e8069024a015c02e905700e901f600481a5002605fc034812500fa493c080852d002a13847b186a5227a054a03ec17f00b309240bc4013802604bc034875900b1015e03480f90f2e05e2009c01302f2001c02e853102d9001e00480570032061c0098179034a076403d82bd0332001a03dc19900f5001e81980070212027413281c502e101ee7ed8c708027056c00980598012069402e8019030e03ac0b64013821a1b346a6801280af056c0b280f101ea03cc0bc805700b9002603d812f00fa01a4040808902fe168c048805d03a603cc041806904b636f400487c702f60164843409180fa02240bf8069010201ec097816506f607ec0ba80911d0e05e2048c4a30b4601a407a875b01263fba044c2a700d1020e727817480f7056c034808100f501f60a9806902ca11ea005c00b038d01b600581ec80d3002c0b34067801604b2032c00b0105018e005807c80bf002c02f404d80160132024c00b009100fe005803e8053002c014402180160082030c15d213a466a02bc4050d9a0d1c6a6823904f5011e1358046803b16cc00e40479ed2015a01ac1d502c2036414b402b801601240238187005601bc252402b815e011c0c3802b001601240c48e8101da03d424e8139042a07ec04b81310a56000c0a68383041a085c02a805d039201841e1879b0732150485880d307d216ac01a85eb01460da4358918b04310186005804903123a0407680f5042a07ec106852b026204e402a805d093a002c0248097041a085405186b106d2071421b84cf060a0af42188265092e466c3438f69023d01560ec810904020952015c00b008e061c02480af054e0e0c04b81c51fea000c0a685a90b56043c02e8109041a08540ec802b0aa6126c04482171292030c38c8055086610d438840558996146c0514047808e02bc0c4820d042a0154046810f00b901560308055000607040c484a7014501865c9855280ab053491781c121ee2e2c04b4047801601241068215015e1044023814d08a244ac02a81c1102e48b202ac00b00922e6406985a300aa03b424e875a80ab002c0248137096a39fc03140478016012410480af008e01542a980030382025c0e680a3026249bc73d8015057a08148ea805c80ab002c02484b51fd5011e0058f05009100f600b811e8067002c03040318a5a0892011c023010900be259869b045500961428291008e12da007c3c70731002e0128019001600bc00784d5015d003e012801900161354018802f001e400c0ce40318032002c108833100d600bc0128065245e00c4064893302f100c6012801909aa002a017c00f0032002c01782150062025c0f38e4900d6034a018c019005e00c4076849d0aa600940eb806d006200f4017801901da015471e82bd00160444295850f08ba11b40698033001e08b403485eb0769015601285b303ae00640058055037a077c00b90af1c92034a01ec025003200bc0ec803101da12742a9800b00ca14ac084806d022205540ab837b010900de22880b2805f00dc01780250032002c0328e811dd2077c82f8017215e48bc0728933025d00de0078ee903be03d4066802f004a17a400c800b20be015400d80170022058c15e90af017608b42f585ed0c36278c55881091c7900be0178331004a0064005819703362d2c1e1853701c201ac063403180323a040054025804a3ebc0188019006e01bc04b4037820e0092018c00f03ce3ba41088030805f400c0074025805e009400780318032036a017c025001e00c40f7802e8063009400780190356400c0e04025801e009400c80af0326168c0058065016244ac1018211066205e4203805112660f0c064846d23d600dc2b3863d08a61a0c2494025801e006400580250062168c01e8f3b00c73bd402e403d80320844198800f0062002c076849d00de02643ad80d2806300640e04025804a081c1098bf903c6006400580651eca04445a58ee90786077c018813302fd00c6740852b225611440138ef1011a125c1d28f610caa469471e919b13e900961088331048e0064005800f1d0200f404c8025093a)))) (q (q (ReplayFast.packedGroup 6 0x2c007844d0065002e005800f006614b48a281fe8017005c032803f001601a4123802a8017005c032803f0b46002c02e81d3251600a2005c00f0066100402f800b0195005e00b800f006600847d780688043000c123803e802f000c01f81d10052018c0078033002e006401080850332087c1b4805d021a008c29d85471f6601a2011c36503a2171c2e683e70e0a1be4045400f8052003c033800500c6146c0118003007e1ab4564400f800a018c28d849b0046000c01f800f01fe05ac02e400f801e2e4c034400f802e008c001803f0a8e4194738800f08620f0c026808f2096003404d402ba1aa0082011c06500464c640144023807e48bc034802b09d200fc032802f0c36008c01080290a621b6c02e81d9009e0714494402f872600fc01584e9000200a2015c00500c5009601b8025005600c400b84a5030e100410a820d005e4a0c8008e850d2e045a01bc52d005500be0188025002e00ac252802e806300940e0802b002e07cc00b80811b4e444c00b8081004a01bc07680d3080200c405c814c806300140c484a30eb500be2248186804b00ac1068215080a00941a3854d006100960128097038a01740448369005e099401580170f2e05241c78304805f2e040154025854e005e00c8048800b00140128069005e091c00b803e805f00140128021005e013402f806a805f01a400c8e5b00910096002802f004a017479d806700be026402680370072019201bc49d00161d6c17b803e804b001401b803f004a3e2c0028019009200840758028804b001401b803f00be01a400b807d00d6013200bc0050b6614ac00c804900be002c0eb81611266014402683c3081211b4857802524ee005c0734037800a00bc2958e8100ce00ec15e80f90d6e1274267843103a60b6401b806504ce00a201dc0f90d6e1274267843103a60c0c18080dd1ea209941b280870222027c0ac80270046091c03440378b7200142df8019009200dc01081dd033201840de4037800a091c01c8068805f001401980050032135401f8ec100d2091c1aa4005812600dc77684bd00563cb401790b1000a068c06f8e5b02a500167768037097a00ac01790b11e5a14ac00280a50262104401d80c5034a031c3cd8399086214ec51991250aba1174567850d05d6124201dc1c5005e00dc25e8eed0056024c796803b21620014856804300a601540498005215a1b642fa81df007a49ba02ac5a11cb602dc358805d03b206647ed81ba80a705b4358805d03b201ea021c02f006e12f4776802b01263cb401d8005215a13a402183e700a6001c218807b099e07642854053805e00dc25e8eed0056024c796803b216214ac0028673014a04c42088e5b016e014c90e80550dce01640cc805a808700bc01b84bd1dda00ac0498f2d007642c400290ad0db204c4021808325620242041c131000a024c01b802f097a3bb40158f2d007614ac33980a50822014c90e80550dce01645ee926e80b3005400681fd044e020a02ad0ad0dda2d4c1af803c80a7024c00290ad07fa12cc3768b5306be3a8a021c17b070a0fa42fa8499093a077c054812e807712940bf816d02a606940e68266805f024c796852b000a19cc052813108222e6401d8637096600bc34d86e70856487430e8f79050615cc77f403b812600148568673014a010a01bc0050ce6024c2088037007612a488c869b0dda2d4c00684010952104488c80a5045e112468f8115074e046c7c4403b800a00dc04990ad0ce602940988f2d0076010e3768b5306be003400b91351dcd00ee0ce814b07be19cc36c841109661a6c373842b0c3a064c2d181cd21123e6c2f8853b03be15742cc8595057217ea01bc005012604c401b804516a61bb4259803a806f00dc0218f2d0339010e0218eed1dd6117479680c5034a031c8924043814a07ec12040379dda084401b802b030e0a542524037806e09340bc4037842214a414a84a500b205b2002c0930a5640fc25980a5026249941178f2d000a187401b813101260a34295850f08da1174776802b0086037c05081528087014c14681310a56143c23680b700863bb40158055010703ac02e4055812614ac052813124ca3cb4002861d0a1e11bc02a40539dda0a3401580430262024c2958f2d000a187481f84b3014a49941178ecb0a1e117424c8385005a44941f483b5078e15742f5816d000e2b3c616863d00ba1974818404381260a34295903f096604c479680050c3a3d84287846d08ba0ff4776802b018a00b402980430349014e05281310a5649941178ecb08223ffc06b8011206e42342d74005812604c4295850f08da40fc24c8f2d000a068c06280530eb606aa029c005051a3cb477680a5045e04c429592651ec240fc1fe84b30a1e1174236802b018a00b402981a50aa22dc405585dc80a70314021c0c7076100161468eed005606640218053051e03c414681310a56143c237847524ca029456682a10009014e0218053026214ac287846f24ca0294051405381e20a342958475159a0de4002404381260a34098852b0a1e11bc236903f096612641fe92651e5a3bb401580a5082213a40538b7500a60ae415a8acd008602dc72c8e751cae020c0b681df078606bc96f8b71012a02b2055c1d90add029e4f98a35134e28ec0538a391436289405581c304961dfc51687a1063242e43698683146d) (ReplayFast.packedGroup 5 0xf64027847100960064012801f0042001c87985790aee125c0218041013a48246a7819905d1003e026804b0aba0014228801302ea054c2d185f10db605b2004ced1001e0134004400f82160084001800b009614b45c092a3089a159c663825d0825000e1d480030022003c0268015880a042c002844d0a5a2e04579836309be008c8d28a4880233ebc001400f8012000e0078019004a00b4013803500720f1c02883b108ba47c40268005005e14c402e8109013a000c01b80330662033c0888015002245042d98046802b0424002802f09363ef404d802b002a006c07a801c804f003c0138019004a001402b4027801e00640128e5b004e001c0bc816d086214c428d805d21ce01640974027809a004c003817902da10c411a4013809a05fa007c019004a0014007922f032600ec0d88199038a1144879853b035e05dc298826509fe0172007c00521e62e4c29d800f0eb6009c00c8025000a004c0cc803500a200bc5c986ad0a362b24015401383a200140bb82652586004c015803500a200bc02dc0f5094d004e0e8817302be05dc00c8025199e17348f9821b048a1de419e873300d9002e009800a808f011c00540598eb2002a006c00d02f901560d4800a80a725cc0054051801a0afa027d19100150136005800d0949012e6d8800a80931eac00540459fae002a021c143001501068e4800a807f413c005403d9c62002a01dc00d035500e600681a4806f00340d14035801a0672019c00d032900c6006861c805f003409a402b801a038a014c00d0189008e095800a80431034005401f808a002a00bc0e9002e1c0437d87071539005e00b86ff0e0a2ae200bca990dee2a6a006c00b0f02002c7e5800c801f088c0c784a301f50036011801f04220cc40148017040e00340c981af0a620082006c00b03e60f7c04082110662003c00640298016008c01482a7041d00a6005802300520e1403f8025003e00ac02e801703c6084c0bf82290f360e6432785410942449422f862b0ee206bc29884388057002c153800b06f602041088331040e07cc5e481a1034e38c403c807307ee010401a40298016008c15381b48047091c011838502f63ebc011838501be07440648267016d008e00f800f0046039484b80de8047091c00f800f0046049c0a984a31f5e052c0a280f50a36012a011c247001e168c0118dbd025d008e2d1800f1b7a3ebc0cf80fa803f00141088331001e044c0a880d5070a005c03a81b102ea168c0e8801e8043023402e401f800a0fa400f849d031d005e153800a801b14b420084491f660e842a78557001a00447c080770d723a0c26e83f70b49003e05e800b800a)) (q (ReplayFast.packedGroup 3 0x14c405b400b886206648378070801303e407a805d00b20392003c49b0996146c05b40018092000c005800907b2012c2b68007001e001488e80010af615fc00980110019004e0db8005003e00840228053008200f48ba8497002e0aec135902d0baa08f2008c01920ae0092007c009000e447400683d9009e117400c8025000a06340a28191223a05b41c1849b033239d40ef8ff5008a17b493e400d809600d40288005005e00dc2ae801f0042000428d86db0af617dc0ef8055008a014c020803f005645d407a8514800f00241ec804f08ba0014018800d000e00bc01b80350a361b6c87d4007800a003c018800d009a) (q (ReplayFast.packedGroup 1 0x400280d5000e05ec7d78b93245e032407281b500b602da003c001009a00540008003009a00a400c8025000a035406481c50012001c005810900ba) (ReplayFast.packedGroup 0 0x6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32796 : (runProg 6 (evenMask 217) (s32796,get4 s32796 0) p32796).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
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
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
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
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1463 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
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
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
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
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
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
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [24, 58] 0 1 (by decide))
  have Z5882 := (m.poolC false [6] [24, 58] 0 1 (by decide))
  have Z5906 := (m.poolC false [23] [24, 58] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [24, 58] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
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
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [24] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6149 := (m.poolC false [6, 46] [24] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6165 := (m.poolC false [6, 63] [24] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 46] [24] 0 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 46] [58] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6523 := (m.poolC false [29, 53] [58] 0 0 (by decide))
  have Z6529 := (m.poolC false [29, 63] [24] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 63] [58] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [24] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 46] [24] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6597 := (m.poolC false [34, 63] [24] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6653 := (m.poolC false [45, 46] [24] 0 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6663 := (m.poolC false [45, 53] [58] 0 0 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6669 := (m.poolC false [45, 63] [24] 0 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6685 := (m.poolC false [46, 63] [24] 0 0 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6707 := (m.poolC false [53, 63] [58] 0 0 (by decide))
  have Z6709 := (m.poolC false [54, 63] [24] 0 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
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
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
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
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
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
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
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
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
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
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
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
  intro h6 h8 h18 h38 h39 h56 h74 h80 h85 h104 h108 h116 h128 h134
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u134 := posOk (f:=f) (i:=134) ((endpointIff z 5 (by decide)).mpr h134)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u18 (R u6 (R u1 Z41 1) 6) 18)
  have u70 := (R u6 Z247 6)
  have u10 := (R u74 Z459 74)
  have u76 := (R u108 (R u80 (R u74 Z604 74) 80) 108)
  have u16 := (R u80 Z777 80)
  have u82 := (R u18 Z883 18)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u194 := (R u134 Z3372 134)
  have u195 := (R u134 Z3373 134)
  have u198 := (R u134 Z3375 134)
  have u199 := (R u134 Z3376 134)
  have u201 := (R u134 Z3378 134)
  have u203 := (R u134 Z3380 134)
  have u204 := (R u203 Z3613 203)
  have u162 := (R Z3641 u204 204)
  have u163 := (R Z3651 u204 204)
  have u165 := (R Z3670 u204 204)
  have u168 := (R Z3696 u204 204)
  have u169 := (R Z3706 u204 204)
  have u174 := (R Z3749 u204 204)
  have u202 := (R u201 Z3756 201)
  have u175 := (R Z3757 u204 204)
  have u182 := (R Z3816 u202 202)
  have u200 := (R u199 Z3823 199)
  have u183 := (R Z3824 u202 202)
  have u197 := (R u198 Z3854 198)
  have u193 := (R u194 Z3866 194)
  have u196 := (R u195 Z3868 195)
  have u192 := (R Z3888 u196 196)
  have u5 := (R u37 (R u6 (R u1 Z201 1) 6) 37)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u129 := (R Z3317 u193 193)
  have u132 := (R Z3352 u196 196)
  have u135 := (R Z3382 u193 193)
  have u141 := (R Z3441 u193 193)
  have u146 := (R Z3491 u197 197)
  have u152 := (R Z3546 u196 196)
  have u158 := (R Z3602 u200 200)
  have good : Claims4 f s32796 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4124,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u85 Z1186 85),Z5244,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u101 Z1936 101),(R Z6622 u104 104),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2840,(R Z7790 u128 128),Z2840,Z2840⟩⟩,⟨⟨(R u80 Z387 80),Z4436,(R u80 Z387 80),(R u80 Z387 80)⟩,⟨(R u91 Z1379 91),Z5696,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2255 108),Z6839,(R u108 Z2255 108),(R u108 Z2255 108)⟩,(R (R Z3077 u44 44) u52 52)⟩,⟨⟨(R u80 Z701 80),(R Z4696 u56 56),(R u80 Z701 80),(R u80 Z701 80)⟩,⟨(R Z1524 u158 158),Z6024,(R Z1524 u158 158),(R Z1524 u158 158)⟩,⟨Z2418,Z7164,Z2418,Z2418⟩,Z3276⟩,⟨⟨(R u91 Z967 91),(R Z4997 u76 76),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1659,(R Z6501 u104 104),Z1659,Z1659⟩,⟨(R u116 Z2681 116),(R Z7677 u128 128),(R u116 Z2681 116),(R u116 Z2681 116)⟩,Z3763⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4188,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1229,Z5341,Z1229,Z1229⟩,⟨(R u57 Z2067 57),(R Z6672 u128 128),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 Z2916 57),(R Z7836 u128 128),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u74 Z510 74),(R Z4500 u56 56),(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R u27 Z1398 27),Z5829,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u37 Z2290 37),(R Z6861 u104 104),(R u37 Z2290 37),(R u37 Z2290 37)⟩,(R u121 Z3150 121)⟩,⟨⟨(R Z749 u16 16),(R Z4807 u8 8),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1540,Z6145,Z1540,Z1540⟩,⟨(R (R Z2457 u16 16) u44 44),Z7353,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,Z3437⟩,⟨⟨(R u116 Z1022 116),Z5074,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1760,Z6534,Z1760,Z1760⟩,⟨Z2700,Z7702,Z2700,Z2700⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4276,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1245,(R Z5450 u56 56),Z1245,Z1245⟩,⟨(R u108 (R u74 Z2147 74) 108),(R Z6740 u104 104),(R u108 (R u74 Z2147 74) 108),(R u108 (R u74 Z2147 74) 108)⟩,(R u57 Z2947 57)⟩,⟨⟨(R (R Z586 u10 10) u16 16),Z4564,(R (R Z586 u10 10) u16 16),(R (R Z586 u10 10) u16 16)⟩,⟨(R Z1468 u21 21),Z5910,(R Z1468 u21 21),(R Z1468 u21 21)⟩,⟨Z2341,(R Z7110 u104 104),Z2341,Z2341⟩,Z3192⟩,⟨⟨(R u80 Z806 80),(R (R Z4899 u8 8) u56 56),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u27 Z1560 27),(R Z6264 u104 104),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u18 Z2551 18),Z7385,(R u18 Z2551 18),(R u18 Z2551 18)⟩,Z3572⟩,⟨⟨Z1095,Z5121,Z1095,Z1095⟩,⟨Z1817,(R Z6566 u128 128),Z1817,Z1817⟩,⟨Z2758,(R Z7732 u128 128),Z2758,Z2758⟩,(R Z3980 u8 8)⟩⟩,⟨⟨⟨(R Z192 u76 76),Z4344,(R Z192 u76 76),(R Z192 u76 76)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5593,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R Z2191 u44 44),Z6818,(R Z2191 u44 44),(R Z2191 u44 44)⟩,(R u121 Z2980 121)⟩,⟨⟨Z647,Z4628,Z647,Z647⟩,⟨Z1504,Z5994,Z1504,Z1504⟩,⟨Z2378,(R Z7136 u128 128),Z2378,Z2378⟩,Z3237⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R Z4930 u76 76),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u91 Z1598 91),Z6469,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2616 u52 52),Z7650,(R Z2616 u52 52),(R Z2616 u52 52)⟩,Z3620⟩,⟨⟨Z1154,Z5181,Z1154,Z1154⟩,⟨(R u108 Z1859 108),(R Z6597 u128 128),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2802,Z7760,Z2802,Z2802⟩,(R (R Z4035 u8 8) u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4144,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u85 Z1190 85),Z5253,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u101 Z1995 101),(R (R Z6626 u104 104) u128 128),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2853,(R Z7803 u104 104),Z2853,Z2853⟩⟩,⟨⟨(R u1 Z417 1),Z4452,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u91 Z1383 91),Z5705,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2263 108),Z6845,(R u108 Z2263 108),(R u108 Z2263 108)⟩,Z3105⟩,⟨⟨(R u80 (R u74 Z709 74) 80),(R Z4712 u56 56),(R u80 (R u74 Z709 74) 80),(R u80 (R u74 Z709 74) 80)⟩,⟨Z1528,Z6105,Z1528,Z1528⟩,⟨Z2427,(R Z7172 u128 128),Z2427,Z2427⟩,(R (R Z3286 u56 56) u192 192)⟩,⟨⟨(R u91 Z979 91),(R Z5039 u76 76),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6509,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u116 Z2686 116),(R Z7686 u128 128),(R u116 Z2686 116),(R u116 Z2686 116)⟩,Z3780⟩⟩,⟨⟨⟨Z88,Z4224,Z88,Z88⟩,⟨Z1233,Z5357,Z1233,Z1233⟩,⟨(R u121 Z2096 121),(R Z6685 u128 128),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 Z2925 57),Z7846,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R u27 Z518 27),Z4516,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1402 27),Z5850,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u101 Z2304 101),Z6872,(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3166⟩,⟨⟨(R u80 Z754 80),(R Z4812 u8 8),(R u80 Z754 80),(R u80 Z754 80)⟩,⟨Z1544,Z6158,Z1544,Z1544⟩,⟨(R u80 Z2465 80),Z7360,(R u80 Z2465 80),(R u80 Z2465 80)⟩,Z3463⟩,⟨⟨(R u116 Z1034 116),Z5085,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1765,(R Z6539 u104 104),Z1765,Z1765⟩,⟨(R u37 Z2712 37),(R Z7707 u104 104),(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4292,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1249,(R Z5469 u56 56),Z1249,Z1249⟩,⟨(R u108 Z2154 108),Z6746,(R u108 Z2154 108),(R u108 Z2154 108)⟩,(R u57 Z2951 57)⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4580,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨Z1476,Z5965,Z1476,Z1476⟩,⟨(R (R Z2350 u38 38) u174 174),Z7119,(R (R Z2350 u38 38) u174 174),(R (R Z2350 u38 38) u174 174)⟩,Z3202⟩,⟨⟨(R u80 Z813 80),(R Z4906 u76 76),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u27 Z1570 27),Z6449,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u18 Z2561 18),Z7633,(R u18 Z2561 18),(R u18 Z2561 18)⟩,Z3578⟩,⟨⟨(R u6 Z1109 6),Z5125,(R u6 Z1109 6),(R u6 Z1109 6)⟩,⟨Z1825,(R Z6571 u104 104),Z1825,Z1825⟩,⟨(R (R (R Z2777 u38 38) u56 56) u182 182),Z7738,(R (R (R Z2777 u38 38) u56 56) u182 182),(R (R (R Z2777 u38 38) u56 56) u182 182)⟩,(R Z3992 u8 8)⟩⟩,⟨⟨⟨(R (R (R (R Z323 u5 5) u8 8) u39 39) u135 135),Z4364,(R (R (R (R Z323 u5 5) u8 8) u39 39) u135 135),(R (R (R (R Z323 u5 5) u8 8) u39 39) u135 135)⟩,⟨(R Z1330 u10 10),(R Z5604 u56 56),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u108 Z2197 108),Z6823,(R u108 Z2197 108),(R u108 Z2197 108)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R Z666 u69 69),Z4648,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1508,(R Z5998 u104 104),Z1508,Z1508⟩,⟨Z2382,Z7142,Z2382,Z2382⟩,Z3257⟩,⟨⟨(R u18 Z894 18),(R Z4945 u76 76),(R u18 Z894 18),(R u18 Z894 18)⟩,⟨Z1621,Z6482,Z1621,Z1621⟩,⟨(R u116 Z2626 116),Z7655,(R u116 Z2626 116),(R u116 Z2626 116)⟩,Z3656⟩,⟨⟨Z1167,(R Z5188 u56 56),Z1167,Z1167⟩,⟨(R (R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39) u165 165),(R Z6606 u104 104),(R (R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39) u165 165),(R (R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39) u165 165)⟩,⟨Z2806,(R Z7767 u128 128),Z2806,Z2806⟩,(R Z4048 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4160,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1201,Z5295,Z1201,Z1201⟩,⟨(R u101 Z1999 101),Z6654,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2857,(R Z7809 u104 104),Z2857,Z2857⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4468,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u91 Z1388 91),Z5737,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 (R Z2272 u76 76) 108),Z6850,(R u108 (R Z2272 u76 76) 108),(R u108 (R Z2272 u76 76) 108)⟩,(R u57 Z3118 57)⟩,⟨⟨Z724,Z4728,Z724,Z724⟩,⟨Z1532,Z6130,Z1532,Z1532⟩,⟨Z2432,Z7337,Z2432,Z2432⟩,Z3341⟩,⟨⟨Z989,(R (R Z5053 u56 56) u76 76),Z989,Z989⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6514,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u116 Z2691 116),Z7691,(R u116 Z2691 116),(R u116 Z2691 116)⟩,Z3792⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4240 u56 56),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1237,(R Z5369 u56 56),Z1237,Z1237⟩,⟨Z2117,(R Z6707 u128 128),Z2117,Z2117⟩,(R u121 Z2933 121)⟩,⟨⟨(R u27 Z529 27),Z4532,(R u27 Z529 27),(R u27 Z529 27)⟩,⟨(R u91 Z1422 91),(R Z5865 u56 56),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u101 Z2313 101),(R Z6877 u128 128),(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3174⟩,⟨⟨(R u80 Z759 80),(R (R Z4855 u8 8) u56 56),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨Z1548,(R Z6166 u128 128),Z1548,Z1548⟩,⟨(R u57 Z2493 57),Z7365,(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3515⟩,⟨⟨(R u85 Z1070 85),Z5099,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R (R Z1787 u39 39) u163 163),Z6550,(R (R Z1787 u39 39) u163 163),(R (R Z1787 u39 39) u163 163)⟩,⟨(R u101 Z2734 101),Z7718,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3876⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u8 8) u132 132),Z4308,(R (R (R Z163 u2 2) u8 8) u132 132),(R (R (R Z163 u2 2) u8 8) u132 132)⟩,⟨Z1253,(R Z5504 u56 56),Z1253,Z1253⟩,⟨(R u108 (R u74 Z2158 74) 108),Z6769,(R u108 (R u74 Z2158 74) 108),(R u108 (R u74 Z2158 74) 108)⟩,(R u57 Z2955 57)⟩,⟨⟨Z621,Z4596,Z621,Z621⟩,⟨(R u85 Z1487 85),Z5982,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R (R Z2355 u38 38) u174 174),Z7125,(R (R Z2355 u38 38) u174 174),(R (R Z2355 u38 38) u174 174)⟩,(R Z3206 u128 128)⟩,⟨⟨(R u80 Z823 80),(R Z4914 u76 76),(R u80 Z823 80),(R u80 Z823 80)⟩,⟨(R u91 Z1584 91),Z6456,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2573,Z7638,Z2573,Z2573⟩,Z3593⟩,⟨⟨(R u18 (R u6 Z1114 6) 18),Z5141,(R u18 (R u6 Z1114 6) 18),(R u18 (R u6 Z1114 6) 18)⟩,⟨(R (R Z1844 u44 44) u52 52),Z6579,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨Z2790,(R Z7743 u104 104),Z2790,Z2790⟩,(R Z4008 u8 8)⟩⟩,⟨⟨⟨Z346,Z4388,Z346,Z346⟩,⟨(R Z1355 u82 82),Z5644,(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨(R u108 Z2205 108),(R Z6828 u128 128),(R u108 Z2205 108),(R u108 Z2205 108)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z671,Z4664,Z671,Z671⟩,⟨Z1513,Z6008,Z1513,Z1513⟩,⟨Z2389,(R Z7147 u104 104),Z2389,Z2389⟩,(R Z3262 u128 128)⟩,⟨⟨(R (R u18 (R Z904 u2 2) 18) u146 146),(R Z4984 u76 76),(R (R u18 (R Z904 u2 2) 18) u146 146),(R (R u18 (R Z904 u2 2) 18) u146 146)⟩,⟨(R Z1632 u16 16),(R Z6490 u128 128),(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨Z2639,(R Z7661 u104 104),Z2639,Z2639⟩,Z3713⟩,⟨⟨(R u85 Z1176 85),Z5196,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u101 Z1892 101),(R Z6610 u104 104),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R (R (R Z2827 u39 39) u56 56) u183 183),(R Z7773 u104 104),(R (R (R Z2827 u39 39) u56 56) u183 183),(R (R (R Z2827 u39 39) u56 56) u183 183)⟩,(R Z4084 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4175 u56 56),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1223 u56 56) u152 152),Z5310,(R (R Z1223 u56 56) u152 152),(R (R Z1223 u56 56) u152 152)⟩,⟨(R (R (R (R Z2033 u8 8) u38 38) u39 39) u168 168),Z6666,(R (R (R (R Z2033 u8 8) u38 38) u39 39) u168 168),(R (R (R (R Z2033 u8 8) u38 38) u39 39) u168 168)⟩,⟨(R u116 Z2892 116),(R (R Z7816 u104 104) u128 128),(R u116 Z2892 116),(R u116 Z2892 116)⟩⟩,⟨⟨(R (R u74 Z506 74) u76 76),Z4484,(R (R u74 Z506 74) u76 76),(R (R u74 Z506 74) u76 76)⟩,⟨Z1394,Z5750,Z1394,Z1394⟩,⟨Z2276,(R Z6855 u128 128),Z2276,Z2276⟩,(R u121 Z3138 121)⟩,⟨⟨Z739,(R (R Z4764 u8 8) u56 56),Z739,Z739⟩,⟨Z1536,(R Z6137 u104 104),Z1536,Z1536⟩,⟨Z2437,(R Z7345 u104 104),Z2437,Z2437⟩,Z3432⟩,⟨⟨(R u18 Z1001 18),Z5066,(R u18 Z1001 18),(R u18 Z1001 18)⟩,⟨(R (R (R Z1735 u2 2) u38 38) u162 162),(R Z6529 u128 128),(R (R (R Z1735 u2 2) u38 38) u162 162),(R (R (R Z1735 u2 2) u38 38) u162 162)⟩,⟨(R u116 Z2696 116),(R Z7696 u128 128),(R u116 Z2696 116),(R u116 Z2696 116)⟩,Z3837⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4256,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1241,(R Z5413 u56 56),Z1241,Z1241⟩,⟨(R (R Z2140 u10 10) u44 44),Z6736,(R (R Z2140 u10 10) u44 44),(R (R Z2140 u10 10) u44 44)⟩,(R u121 Z2940 121)⟩,⟨⟨(R u91 Z555 91),Z4548,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1429 91),Z5872,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u101 Z2322 101),Z7057,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3179⟩,⟨⟨Z768,(R (R Z4885 u8 8) u56 56),Z768,Z768⟩,⟨Z1552,Z6254,Z1552,Z1552⟩,⟨Z2537,(R Z7372 u104 104),Z2537,Z2537⟩,Z3566⟩,⟨⟨(R u85 (R Z1091 u69 69) 85),Z5109,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨Z1812,Z6561,Z1812,Z1812⟩,⟨(R u101 (R u85 Z2742 85) 101),Z7725,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩,Z3881⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4328,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5529,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u74 Z2162 74),Z6774,(R u74 Z2162 74),(R u74 Z2162 74)⟩,(R u121 Z2976 121)⟩,⟨⟨(R (R Z640 u5 5) u141 141),Z4612,(R (R Z640 u5 5) u141 141),(R (R Z640 u5 5) u141 141)⟩,⟨Z1500,Z5989,Z1500,Z1500⟩,⟨Z2373,Z7131,Z2373,Z2373⟩,Z3211⟩,⟨⟨(R u80 (R Z828 u76 76) 80),(R Z4918 u76 76),(R u80 (R Z828 u76 76) 80),(R u80 (R Z828 u76 76) 80)⟩,⟨(R u91 Z1591 91),(R Z6461 u104 104),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2584,(R Z7644 u104 104),Z2584,Z2584⟩,Z3615⟩,⟨⟨(R u85 Z1130 85),Z5176,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u116 (R u108 Z1852 108) 116),Z6590,(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨Z2795,Z7754,Z2795,Z2795⟩,(R Z4020 u8 8)⟩⟩,⟨⟨⟨(R Z350 u69 69),Z4412,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u27 Z1369 27),Z5666,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u108 Z2250 108),Z6834,(R u108 Z2250 108),(R u108 Z2250 108)⟩,Z3052⟩,⟨⟨(R u6 Z691 6),(R Z4680 u56 56),(R u6 Z691 6),(R u6 Z691 6)⟩,⟨Z1520,Z6018,Z1520,Z1520⟩,⟨(R (R Z2403 u39 39) u175 175),Z7158,(R (R Z2403 u39 39) u175 175),(R (R Z2403 u39 39) u175 175)⟩,Z3268⟩,⟨⟨Z936,(R Z4993 u76 76),Z936,Z936⟩,⟨(R u80 Z1644 80),Z6494,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u116 Z2677 116),(R (R Z7666 u104 104) u128 128),(R u116 Z2677 116),(R u116 Z2677 116)⟩,Z3721⟩,⟨⟨Z1181,Z5228,Z1181,Z1181⟩,⟨(R u101 Z1898 101),(R Z6618 u104 104),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R (R Z2832 u39 39) u183 183),Z7784,(R (R Z2832 u39 39) u183 183),(R (R Z2832 u39 39) u183 183)⟩,(R (R Z4108 u56 56) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4128,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u85 Z1187 85),Z5245,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u101 Z1937 101),(R Z6623 u104 104),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2841,Z7794,Z2841,Z2841⟩⟩,⟨⟨(R u80 Z396 80),Z4440,(R u80 Z396 80),(R u80 Z396 80)⟩,⟨(R u91 Z1380 91),Z5699,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2257 108),(R Z6840 u104 104),(R u108 Z2257 108),(R u108 Z2257 108)⟩,(R u116 (R u108 Z3092 108) 116)⟩,⟨⟨(R u74 Z703 74),Z4700,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R Z1525 u158 158),(R Z6025 u128 128),(R Z1525 u158 158),(R Z1525 u158 158)⟩,⟨Z2420,Z7165,Z2420,Z2420⟩,Z3277⟩,⟨⟨(R u91 Z971 91),(R Z4999 u76 76),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z6502 u104 104),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u116 Z2682 116),Z7679,(R u116 Z2682 116),(R u116 Z2682 116)⟩,Z3764⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4192,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1230,Z5347,Z1230,Z1230⟩,⟨(R u57 Z2074 57),Z6678,(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R u57 Z2917 57),Z7840,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R (R u74 Z511 74) u76 76),Z4504,(R (R u74 Z511 74) u76 76),(R (R u74 Z511 74) u76 76)⟩,⟨(R u27 Z1399 27),(R Z5847 u56 56),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u37 Z2291 37),(R (R Z6862 u104 104) u128 128),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3155⟩,⟨⟨(R u80 Z751 80),(R (R Z4809 u8 8) u56 56),(R u80 Z751 80),(R u80 Z751 80)⟩,⟨Z1541,Z6146,Z1541,Z1541⟩,⟨(R (R Z2458 u16 16) u44 44),(R Z7354 u104 104),(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩,Z3439⟩,⟨⟨(R u116 Z1025 116),Z5075,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1761,Z6536,Z1761,Z1761⟩,⟨(R u37 Z2703 37),Z7703,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4280,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1246,(R Z5460 u56 56),Z1246,Z1246⟩,⟨Z2148,Z6742,Z2148,Z2148⟩,(R u57 Z2948 57)⟩,⟨⟨(R (R (R Z587 u10 10) u16 16) u44 44),Z4568,(R (R (R Z587 u10 10) u16 16) u44 44),(R (R (R Z587 u10 10) u16 16) u44 44)⟩,⟨(R Z1469 u21 21),Z5957,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2342,Z7112,Z2342,Z2342⟩,Z3193⟩,⟨⟨(R u80 Z807 80),(R (R Z4900 u8 8) u56 56),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u27 Z1564 27),Z6269,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2558,(R Z7387 u128 128),Z2558,Z2558⟩,Z3574⟩,⟨⟨(R u18 Z1106 18),Z5122,(R u18 Z1106 18),(R u18 Z1106 18)⟩,⟨Z1818,(R Z6568 u128 128),Z1818,Z1818⟩,⟨Z2771,(R Z7733 u104 104),Z2771,Z2771⟩,(R Z3984 u8 8)⟩⟩,⟨⟨⟨(R Z193 u76 76),Z4348,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5594 u56 56),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2193 u44 44),Z6819,(R Z2193 u44 44),(R Z2193 u44 44)⟩,(R u121 Z2981 121)⟩,⟨⟨Z654,(R Z4636 u56 56),Z654,Z654⟩,⟨Z1505,Z5995,Z1505,Z1505⟩,⟨Z2379,(R Z7137 u104 104),Z2379,Z2379⟩,Z3251⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R Z4934 u76 76),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1603,Z6470,Z1603,Z1603⟩,⟨(R Z2618 u52 52),(R Z7651 u128 128),(R Z2618 u52 52),(R Z2618 u52 52)⟩,Z3652⟩,⟨⟨Z1155,(R Z5183 u56 56),Z1155,Z1155⟩,⟨(R u116 Z1860 116),(R Z6598 u128 128),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2803,Z7761,Z2803,Z2803⟩,(R (R Z4036 u8 8) u56 56)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u5 5) u129 129),Z4148,(R (R (R (R u1 Z18 1) u2 2) u5 5) u129 129),(R (R (R (R u1 Z18 1) u2 2) u5 5) u129 129)⟩,⟨Z1193,Z5255,Z1193,Z1193⟩,⟨(R u101 Z1996 101),(R (R Z6627 u104 104) u128 128),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2854,(R Z7805 u104 104),Z2854,Z2854⟩⟩,⟨⟨(R Z429 u10 10),(R Z4456 u56 56),(R Z429 u10 10),(R Z429 u10 10)⟩,⟨(R u91 Z1384 91),(R Z5734 u56 56),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2266 108),Z6846,(R u108 Z2266 108),(R u108 Z2266 108)⟩,(R u57 Z3106 57)⟩,⟨⟨(R u80 (R u74 Z710 74) 80),(R Z4716 u56 56),(R u80 (R u74 Z710 74) 80),(R u80 (R u74 Z710 74) 80)⟩,⟨Z1529,Z6121,Z1529,Z1529⟩,⟨Z2429,Z7333,Z2429,Z2429⟩,(R (R Z3288 u56 56) u192 192)⟩,⟨⟨(R u91 Z980 91),(R Z5040 u76 76),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6510,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u116 Z2687 116),(R Z7687 u128 128),(R u116 Z2687 116),(R u116 Z2687 116)⟩,Z3784⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4228,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1234,Z5358,Z1234,Z1234⟩,⟨(R u121 Z2102 121),Z6701,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 Z2929 57),(R Z7847 u128 128),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u27 Z520 27),Z4520,(R u27 Z520 27),(R u27 Z520 27)⟩,⟨(R u27 Z1403 27),Z5851,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u101 Z2307 101),(R Z6873 u128 128),(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3167⟩,⟨⟨(R u80 Z755 80),(R (R Z4822 u8 8) u56 56),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1545,Z6160,Z1545,Z1545⟩,⟨(R u108 (R u80 Z2468 80) 108),(R Z7361 u128 128),(R u108 (R u80 Z2468 80) 108),(R u108 (R u80 Z2468 80) 108)⟩,Z3465⟩,⟨⟨(R u116 Z1035 116),Z5092,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1773,(R Z6540 u104 104),Z1773,Z1773⟩,⟨(R u37 Z2714 37),(R Z7709 u104 104),(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3873⟩⟩,⟨⟨⟨Z141,Z4296,Z141,Z141⟩,⟨Z1250,(R Z5484 u56 56),Z1250,Z1250⟩,⟨(R u108 Z2155 108),(R Z6747 u128 128),(R u108 Z2155 108),(R u108 Z2155 108)⟩,(R u57 Z2952 57)⟩,⟨⟨(R (R (R Z591 u10 10) u16 16) u44 44),Z4584,(R (R (R Z591 u10 10) u16 16) u44 44),(R (R (R Z591 u10 10) u16 16) u44 44)⟩,⟨(R u85 Z1481 85),Z5966,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R (R Z2351 u38 38) u174 174),(R Z7120 u104 104),(R (R Z2351 u38 38) u174 174),(R (R Z2351 u38 38) u174 174)⟩,Z3203⟩,⟨⟨(R u80 Z817 80),(R Z4907 u76 76),(R u80 Z817 80),(R u80 Z817 80)⟩,⟨(R u27 Z1571 27),Z6450,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2562 u52 52),Z7634,(R Z2562 u52 52),(R Z2562 u52 52)⟩,Z3579⟩,⟨⟨Z1110,(R Z5134 u56 56),Z1110,Z1110⟩,⟨Z1831,(R Z6572 u104 104),Z1831,Z1831⟩,⟨(R (R Z2778 u38 38) u182 182),Z7739,(R (R Z2778 u38 38) u182 182),(R (R Z2778 u38 38) u182 182)⟩,(R Z3996 u8 8)⟩⟩,⟨⟨⟨(R (R (R (R Z324 u5 5) u8 8) u39 39) u135 135),Z4368,(R (R (R (R Z324 u5 5) u8 8) u39 39) u135 135),(R (R (R (R Z324 u5 5) u8 8) u39 39) u135 135)⟩,⟨(R u74 Z1345 74),Z5636,(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R u108 Z2198 108),Z6824,(R u108 Z2198 108),(R u108 Z2198 108)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R Z668 u69 69),Z4652,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1510,(R Z5999 u104 104),Z1510,Z1510⟩,⟨Z2385,Z7143,Z2385,Z2385⟩,(R Z3258 u128 128)⟩,⟨⟨(R u18 Z896 18),(R (R Z4962 u56 56) u76 76),(R u18 Z896 18),(R u18 Z896 18)⟩,⟨(R Z1627 u16 16),Z6485,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u116 Z2627 116),Z7657,(R u116 Z2627 116),(R u116 Z2627 116)⟩,Z3658⟩,⟨⟨Z1168,(R Z5189 u56 56),Z1168,Z1168⟩,⟨(R u101 Z1889 101),(R Z6607 u104 104),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2819,(R Z7768 u128 128),Z2819,Z2819⟩,(R Z4052 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4164,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1206,Z5296,Z1206,Z1206⟩,⟨(R u101 Z2000 101),Z6656,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2858,(R Z7810 u104 104),Z2858,Z2858⟩⟩,⟨⟨(R u65 Z443 65),Z4472,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1389 91),(R Z5747 u56 56),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 (R Z2273 u76 76) 108),Z6851,(R u108 (R Z2273 u76 76) 108),(R u108 (R Z2273 u76 76) 108)⟩,(R u121 Z3132 121)⟩,⟨⟨Z735,Z4732,Z735,Z735⟩,⟨Z1533,Z6132,Z1533,Z1533⟩,⟨Z2433,(R Z7342 u128 128),Z2433,Z2433⟩,Z3343⟩,⟨⟨(R u18 Z990 18),(R Z5054 u76 76),(R u18 Z990 18),(R u18 Z990 18)⟩,⟨Z1712,Z6515,Z1712,Z1712⟩,⟨(R u116 Z2692 116),Z7692,(R u116 Z2692 116),(R u116 Z2692 116)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4244,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1238,Z5371,Z1238,Z1238⟩,⟨Z2122,(R Z6709 u128 128),Z2122,Z2122⟩,(R u121 Z2934 121)⟩,⟨⟨(R u27 Z531 27),Z4536,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1424 91),(R Z5869 u56 56),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u101 Z2316 101),Z6881,(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3175⟩,⟨⟨(R u80 Z760 80),(R Z4858 u8 8),(R u80 Z760 80),(R u80 Z760 80)⟩,⟨Z1549,Z6245,Z1549,Z1549⟩,⟨(R u57 Z2499 57),Z7367,(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3540⟩,⟨⟨(R u85 Z1073 85),Z5101,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R (R Z1788 u39 39) u163 163),Z6552,(R (R Z1788 u39 39) u163 163),(R (R Z1788 u39 39) u163 163)⟩,⟨(R u101 (R u85 Z2736 85) 101),Z7720,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩,Z3877⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u8 8) u132 132),Z4312,(R (R (R Z164 u2 2) u8 8) u132 132),(R (R (R Z164 u2 2) u8 8) u132 132)⟩,⟨Z1254,(R Z5505 u56 56),Z1254,Z1254⟩,⟨(R u108 (R u74 Z2159 74) 108),Z6770,(R u108 (R u74 Z2159 74) 108),(R u108 (R u74 Z2159 74) 108)⟩,(R u121 Z2973 121)⟩,⟨⟨Z630,Z4600,Z630,Z630⟩,⟨(R u85 Z1488 85),Z5984,(R u85 Z1488 85),(R u85 Z1488 85)⟩,⟨Z2367,(R Z7127 u128 128),Z2367,Z2367⟩,(R Z3207 u128 128)⟩,⟨⟨(R u80 (R Z824 u76 76) 80),(R Z4915 u76 76),(R u80 (R Z824 u76 76) 80),(R u80 (R Z824 u76 76) 80)⟩,⟨(R u91 Z1585 91),Z6457,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u116 Z2578 116),Z7640,(R u116 Z2578 116),(R u116 Z2578 116)⟩,Z3595⟩,⟨⟨(R u6 Z1115 6),(R Z5144 u56 56),(R u6 Z1115 6),(R u6 Z1115 6)⟩,⟨(R u108 Z1846 108),Z6580,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2792,(R Z7745 u104 104),Z2792,Z2792⟩,(R Z4012 u8 8)⟩⟩,⟨⟨⟨(R Z347 u69 69),Z4396,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u27 Z1363 27),(R Z5648 u56 56),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2207,Z6829,Z2207,Z2207⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u6 Z679 6),Z4668,(R u6 Z679 6),(R u6 Z679 6)⟩,⟨Z1516,Z6009,Z1516,Z1516⟩,⟨Z2392,(R Z7149 u104 104),Z2392,Z2392⟩,Z3263⟩,⟨⟨(R (R u18 (R Z906 u2 2) 18) u146 146),(R Z4986 u76 76),(R (R u18 (R Z906 u2 2) 18) u146 146),(R (R u18 (R Z906 u2 2) 18) u146 146)⟩,⟨(R u80 Z1635 80),(R Z6491 u128 128),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2646,(R Z7662 u104 104),Z2646,Z2646⟩,Z3715⟩,⟨⟨(R u85 Z1177 85),(R Z5204 u56 56),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u101 Z1894 101),(R Z6611 u104 104),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R (R (R Z2829 u39 39) u56 56) u183 183),(R Z7774 u104 104),(R (R (R Z2829 u39 39) u56 56) u183 183),(R (R (R Z2829 u39 39) u56 56) u183 183)⟩,(R Z4088 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4176 u56 56),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R (R Z1224 u8 8) u56 56) u152 152),(R Z5323 u56 56),(R (R (R Z1224 u8 8) u56 56) u152 152),(R (R (R Z1224 u8 8) u56 56) u152 152)⟩,⟨(R (R (R (R (R Z2034 u8 8) u38 38) u39 39) u56 56) u168 168),Z6668,(R (R (R (R (R Z2034 u8 8) u38 38) u39 39) u56 56) u168 168),(R (R (R (R (R Z2034 u8 8) u38 38) u39 39) u56 56) u168 168)⟩,⟨(R u116 Z2898 116),(R (R Z7817 u104 104) u128 128),(R u116 Z2898 116),(R u116 Z2898 116)⟩⟩,⟨⟨(R (R u74 Z507 74) u76 76),Z4488,(R (R u74 Z507 74) u76 76),(R (R u74 Z507 74) u76 76)⟩,⟨(R u27 Z1395 27),Z5751,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u37 Z2278 37),(R Z6857 u104 104),(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u121 Z3142 121)⟩,⟨⟨Z742,(R (R Z4780 u8 8) u56 56),Z742,Z742⟩,⟨Z1537,(R Z6138 u104 104),Z1537,Z1537⟩,⟨Z2438,Z7347,Z2438,Z2438⟩,Z3433⟩,⟨⟨(R u18 Z1003 18),Z5068,(R u18 Z1003 18),(R u18 Z1003 18)⟩,⟨(R (R (R Z1737 u2 2) u38 38) u162 162),(R Z6530 u128 128),(R (R (R Z1737 u2 2) u38 38) u162 162),(R (R (R Z1737 u2 2) u38 38) u162 162)⟩,⟨(R u116 Z2697 116),(R Z7697 u104 104),(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3840⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4264,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1242,(R Z5414 u56 56),Z1242,Z1242⟩,⟨(R (R Z2143 u10 10) u44 44),Z6737,(R (R Z2143 u10 10) u44 44),(R (R Z2143 u10 10) u44 44)⟩,(R u121 Z2941 121)⟩,⟨⟨(R u91 Z557 91),Z4552,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R Z1446 u76 76),Z5874,(R Z1446 u76 76),(R Z1446 u76 76)⟩,⟨Z2325,(R Z7060 u104 104),Z2325,Z2325⟩,Z3180⟩,⟨⟨Z770,(R (R Z4890 u8 8) u56 56),Z770,Z770⟩,⟨(R u27 Z1554 27),Z6257,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2541,(R Z7374 u104 104),Z2541,Z2541⟩,Z3568⟩,⟨⟨(R u85 (R Z1092 u69 69) 85),Z5112,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨Z1813,Z6562,Z1813,Z1813⟩,⟨(R u101 (R u85 Z2745 85) 101),(R Z7726 u128 128),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩,Z3883⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4332,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5588,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u74 Z2163 74),Z6776,(R u74 Z2163 74),(R u74 Z2163 74)⟩,(R u121 Z2977 121)⟩,⟨⟨(R (R Z642 u5 5) u141 141),Z4616,(R (R Z642 u5 5) u141 141),(R (R Z642 u5 5) u141 141)⟩,⟨Z1501,Z5990,Z1501,Z1501⟩,⟨Z2374,Z7132,Z2374,Z2374⟩,Z3219⟩,⟨⟨(R u80 (R Z829 u76 76) 80),(R Z4919 u76 76),(R u80 (R Z829 u76 76) 80),(R u80 (R Z829 u76 76) 80)⟩,⟨(R u91 Z1592 91),(R Z6462 u104 104),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2592 u82 82),Z7646,(R Z2592 u82 82),(R Z2592 u82 82)⟩,Z3616⟩,⟨⟨Z1136,Z5177,Z1136,Z1136⟩,⟨(R u108 Z1853 108),Z6592,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2797,Z7756,Z2797,Z2797⟩,(R Z4024 u8 8)⟩⟩,⟨⟨⟨(R Z352 u69 69),Z4416,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u27 Z1374 27),Z5688,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u108 Z2251 108),Z6836,(R u108 Z2251 108),(R u108 Z2251 108)⟩,(R (R Z3073 u44 44) u52 52)⟩,⟨⟨(R (R Z694 u10 10) u16 16),Z4684,(R (R Z694 u10 10) u16 16),(R (R Z694 u10 10) u16 16)⟩,⟨(R Z1521 u158 158),Z6020,(R Z1521 u158 158),(R Z1521 u158 158)⟩,⟨(R (R Z2406 u39 39) u175 175),Z7160,(R (R Z2406 u39 39) u175 175),(R (R Z2406 u39 39) u175 175)⟩,Z3270⟩,⟨⟨(R u27 Z941 27),(R Z4994 u76 76),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u80 Z1646 80),Z6496,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u116 Z2678 116),Z7673,(R u116 Z2678 116),(R u116 Z2678 116)⟩,Z3722⟩,⟨⟨Z1182,Z5235,Z1182,Z1182⟩,⟨(R u101 Z1899 101),(R Z6619 u104 104),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2834,Z7785,Z2834,Z2834⟩,(R Z4112 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4132,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u85 Z1188 85),Z5251,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u101 Z1939 101),(R Z6624 u104 104),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2842,(R Z7795 u128 128),Z2842,Z2842⟩⟩,⟨⟨(R (R Z402 u70 70) u104 104),Z4444,(R (R Z402 u70 70) u104 104),(R (R Z402 u70 70) u104 104)⟩,⟨(R u91 Z1381 91),Z5700,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2260 108),Z6842,(R u108 Z2260 108),(R u108 Z2260 108)⟩,(R u108 Z3094 108)⟩,⟨⟨(R u74 Z704 74),Z4704,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R Z1526 u158 158),(R Z6026 u128 128),(R Z1526 u158 158),(R Z1526 u158 158)⟩,⟨Z2424,(R Z7166 u128 128),Z2424,Z2424⟩,Z3280⟩,⟨⟨(R u91 Z973 91),(R Z5000 u76 76),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z6503 u104 104),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u116 Z2684 116),Z7680,(R u116 Z2684 116),(R u116 Z2684 116)⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4212,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1231,(R Z5348 u56 56),Z1231,Z1231⟩,⟨(R Z2086 u169 169),Z6681,(R Z2086 u169 169),(R Z2086 u169 169)⟩,⟨(R u57 Z2918 57),(R Z7841 u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z512,Z4508,Z512,Z512⟩,⟨(R u27 Z1400 27),(R Z5848 u56 56),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u37 Z2294 37),Z6869,(R u37 Z2294 37),(R u37 Z2294 37)⟩,Z3158⟩,⟨⟨(R u80 Z752 80),(R Z4810 u8 8),(R u80 Z752 80),(R u80 Z752 80)⟩,⟨Z1542,Z6149,Z1542,Z1542⟩,⟨(R (R Z2460 u16 16) u44 44),Z7356,(R (R Z2460 u16 16) u44 44),(R (R Z2460 u16 16) u44 44)⟩,Z3454⟩,⟨⟨Z1032,Z5083,Z1032,Z1032⟩,⟨Z1762,(R Z6537 u104 104),Z1762,Z1762⟩,⟨(R u37 Z2706 37),(R Z7704 u128 128),(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4284,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1247,Z5463,Z1247,Z1247⟩,⟨(R u74 Z2150 74),Z6743,(R u74 Z2150 74),(R u74 Z2150 74)⟩,(R u57 Z2949 57)⟩,⟨⟨(R (R (R Z588 u10 10) u16 16) u44 44),Z4572,(R (R (R Z588 u10 10) u16 16) u44 44),(R (R (R Z588 u10 10) u16 16) u44 44)⟩,⟨Z1470,Z5958,Z1470,Z1470⟩,⟨Z2345,Z7113,Z2345,Z2345⟩,Z3194⟩,⟨⟨(R u80 Z811 80),(R Z4904 u76 76),(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R u27 Z1565 27),Z6273,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u18 Z2559 18),(R Z7396 u128 128),(R u18 Z2559 18),(R u18 Z2559 18)⟩,Z3575⟩,⟨⟨(R u18 (R u6 Z1107 6) 18),(R Z5123 u56 56),(R u18 (R u6 Z1107 6) 18),(R u18 (R u6 Z1107 6) 18)⟩,⟨Z1819,(R Z6569 u104 104),Z1819,Z1819⟩,⟨(R (R (R Z2774 u38 38) u56 56) u182 182),Z7735,(R (R (R Z2774 u38 38) u56 56) u182 182),(R (R (R Z2774 u38 38) u56 56) u182 182)⟩,(R Z3988 u8 8)⟩⟩,⟨⟨⟨Z300,(R Z4356 u56 56),Z300,Z300⟩,⟨Z1307,Z5595,Z1307,Z1307⟩,⟨(R Z2194 u44 44),Z6820,(R Z2194 u44 44),(R Z2194 u44 44)⟩,(R u121 Z2982 121)⟩,⟨⟨Z660,Z4640,Z660,Z660⟩,⟨Z1506,Z5996,Z1506,Z1506⟩,⟨Z2380,Z7139,Z2380,Z2380⟩,Z3252⟩,⟨⟨(R u18 Z885 18),(R Z4935 u76 76),(R u18 Z885 18),(R u18 Z885 18)⟩,⟨Z1606,Z6473,Z1606,Z1606⟩,⟨(R u116 Z2621 116),(R Z7652 u104 104),(R u116 Z2621 116),(R u116 Z2621 116)⟩,Z3653⟩,⟨⟨Z1157,Z5184,Z1157,Z1157⟩,⟨(R u116 (R u108 Z1864 108) 116),(R Z6600 u128 128),(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨Z2804,(R Z7762 u128 128),Z2804,Z2804⟩,(R Z4040 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4152,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1194,Z5256,Z1194,Z1194⟩,⟨(R u101 Z1997 101),(R (R Z6628 u104 104) u128 128),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2855,(R Z7806 u104 104),Z2855,Z2855⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4460,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u91 Z1385 91),Z5735,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2270 108),(R Z6847 u128 128),(R u108 Z2270 108),(R u108 Z2270 108)⟩,(R u57 Z3111 57)⟩,⟨⟨(R u80 Z713 80),(R Z4720 u56 56),(R u80 Z713 80),(R u80 Z713 80)⟩,⟨Z1530,Z6122,Z1530,Z1530⟩,⟨Z2430,Z7334,Z2430,Z2430⟩,Z3337⟩,⟨⟨(R u91 Z982 91),(R Z5048 u76 76),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6512,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u116 Z2688 116),Z7688,(R u116 Z2688 116),(R u116 Z2688 116)⟩,Z3786⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4232,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1235,(R Z5359 u56 56),Z1235,Z1235⟩,⟨(R u121 Z2106 121),Z6702,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2931 121),(R Z7848 u128 128),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u27 Z522 27),Z4524,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1404 27),Z5852,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u101 Z2310 101),Z6875,(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3172⟩,⟨⟨(R u80 Z757 80),(R (R Z4834 u8 8) u56 56),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1546,Z6162,Z1546,Z1546⟩,⟨(R u108 (R u80 Z2474 80) 108),(R Z7362 u104 104),(R u108 (R u80 Z2474 80) 108),(R u108 (R u80 Z2474 80) 108)⟩,Z3508⟩,⟨⟨(R Z1036 u82 82),Z5095,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨Z1775,Z6546,Z1775,Z1775⟩,⟨(R u101 Z2729 101),(R Z7710 u104 104),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3874⟩⟩,⟨⟨⟨Z161,(R Z4300 u56 56),Z161,Z161⟩,⟨Z1251,(R Z5490 u56 56),Z1251,Z1251⟩,⟨(R u108 (R u74 Z2156 74) 108),Z6767,(R u108 (R u74 Z2156 74) 108),(R u108 (R u74 Z2156 74) 108)⟩,(R u57 Z2953 57)⟩,⟨⟨Z618,Z4588,Z618,Z618⟩,⟨(R u85 Z1482 85),Z5968,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨(R (R Z2353 u38 38) u174 174),Z7122,(R (R Z2353 u38 38) u174 174),(R (R Z2353 u38 38) u174 174)⟩,Z3204⟩,⟨⟨(R u80 Z818 80),(R Z4908 u76 76),(R u80 Z818 80),(R u80 Z818 80)⟩,⟨(R u27 Z1572 27),Z6452,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u116 Z2568 116),(R Z7635 u104 104),(R u116 Z2568 116),(R u116 Z2568 116)⟩,Z3589⟩,⟨⟨(R u6 Z1111 6),Z5135,(R u6 Z1111 6),(R u6 Z1111 6)⟩,⟨(R (R Z1839 u44 44) u52 52),Z6577,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R (R (R Z2779 u38 38) u56 56) u182 182),(R Z7740 u128 128),(R (R (R Z2779 u38 38) u56 56) u182 182),(R (R (R Z2779 u38 38) u56 56) u182 182)⟩,(R Z4000 u8 8)⟩⟩,⟨⟨⟨(R (R (R Z326 u5 5) u39 39) u135 135),Z4380,(R (R (R Z326 u5 5) u39 39) u135 135),(R (R (R Z326 u5 5) u39 39) u135 135)⟩,⟨(R u74 Z1349 74),Z5640,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R u108 Z2201 108),Z6826,(R u108 Z2201 108),(R u108 Z2201 108)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R Z669 u69 69),Z4656,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1511,(R Z6000 u104 104),Z1511,Z1511⟩,⟨Z2386,(R Z7144 u128 128),Z2386,Z2386⟩,(R Z3259 u128 128)⟩,⟨⟨(R u18 Z898 18),(R Z4967 u76 76),(R u18 Z898 18),(R u18 Z898 18)⟩,⟨(R Z1629 u16 16),Z6486,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u116 Z2630 116),Z7658,(R u116 Z2630 116),(R u116 Z2630 116)⟩,Z3707⟩,⟨⟨(R Z1174 u21 21),Z5190,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u101 Z1890 101),(R Z6608 u104 104),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2821,(R Z7770 u104 104),Z2821,Z2821⟩,(R Z4064 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4168,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1212,Z5300,Z1212,Z1212⟩,⟨(R Z2009 u104 104),Z6663,(R Z2009 u104 104),(R Z2009 u104 104)⟩,⟨(R u116 Z2886 116),(R (R Z7811 u104 104) u128 128),(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨(R u65 Z450 65),Z4476,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1391 91),(R Z5748 u56 56),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 (R Z2274 u76 76) 108),Z6853,(R u108 (R Z2274 u76 76) 108),(R u108 (R Z2274 u76 76) 108)⟩,(R u121 Z3136 121)⟩,⟨⟨Z737,(R (R (R Z4747 u8 8) u56 56) u76 76),Z737,Z737⟩,⟨Z1534,Z6133,Z1534,Z1534⟩,⟨Z2434,Z7343,Z2434,Z2434⟩,Z3401⟩,⟨⟨(R u18 Z992 18),Z5060,(R u18 Z992 18),(R u18 Z992 18)⟩,⟨Z1726,Z6516,Z1726,Z1726⟩,⟨(R u116 Z2694 116),Z7694,(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3833⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4248,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1239,(R Z5399 u56 56),Z1239,Z1239⟩,⟨Z2134,(R Z6710 u128 128),Z2134,Z2134⟩,(R u121 Z2935 121)⟩,⟨⟨(R u91 Z550 91),(R Z4540 u56 56),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1425 91),(R Z5870 u56 56),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u101 Z2317 101),(R Z6882 u128 128),(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3176⟩,⟨⟨Z761,(R (R Z4864 u8 8) u56 56),Z761,Z761⟩,⟨Z1550,Z6246,Z1550,Z1550⟩,⟨(R u121 Z2516 121),(R Z7369 u128 128),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3563⟩,⟨⟨(R u85 Z1079 85),Z5102,(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨(R (R Z1791 u39 39) u163 163),Z6558,(R (R Z1791 u39 39) u163 163),(R (R Z1791 u39 39) u163 163)⟩,⟨(R u101 Z2738 101),(R Z7722 u128 128),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3879⟩⟩,⟨⟨⟨Z173,Z4320,Z173,Z173⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5516,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2160,(R Z6771 u104 104),Z2160,Z2160⟩,(R u121 Z2974 121)⟩,⟨⟨Z634,Z4604,Z634,Z634⟩,⟨(R u85 Z1493 85),Z5985,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2368,Z7128,Z2368,Z2368⟩,(R Z3208 u128 128)⟩,⟨⟨(R u80 (R Z825 u76 76) 80),(R Z4916 u76 76),(R u80 (R Z825 u76 76) 80),(R u80 (R Z825 u76 76) 80)⟩,⟨(R u91 Z1586 91),Z6458,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u116 Z2579 116),(R Z7642 u128 128),(R u116 Z2579 116),(R u116 Z2579 116)⟩,Z3596⟩,⟨⟨(R u85 Z1123 85),(R Z5153 u56 56),(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R u116 Z1847 116),Z6581,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2793,(R Z7746 u104 104),Z2793,Z2793⟩,(R Z4016 u8 8)⟩⟩,⟨⟨⟨(R Z348 u69 69),Z4400,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u27 Z1365 27),Z5650,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2209,Z6830,Z2209,Z2209⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u6 Z680 6),Z4672,(R u6 Z680 6),(R u6 Z680 6)⟩,⟨Z1517,Z6010,Z1517,Z1517⟩,⟨Z2398,(R Z7150 u104 104),Z2398,Z2398⟩,Z3265⟩,⟨⟨(R (R u18 (R Z908 u2 2) 18) u146 146),(R Z4989 u76 76),(R (R u18 (R Z908 u2 2) 18) u146 146),(R (R u18 (R Z908 u2 2) 18) u146 146)⟩,⟨(R u80 Z1640 80),(R Z6492 u128 128),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u116 Z2674 116),(R Z7664 u104 104),(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3716⟩,⟨⟨(R u85 Z1178 85),Z5215,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u101 Z1895 101),(R Z6612 u104 104),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R (R (R Z2830 u39 39) u56 56) u183 183),(R (R Z7775 u104 104) u128 128),(R (R (R Z2830 u39 39) u56 56) u183 183),(R (R (R Z2830 u39 39) u56 56) u183 183)⟩,(R Z4096 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4180,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R (R Z1225 u8 8) u56 56) u152 152),Z5327,(R (R (R Z1225 u8 8) u56 56) u152 152),(R (R (R Z1225 u8 8) u56 56) u152 152)⟩,⟨(R (R (R (R (R Z2035 u8 8) u38 38) u39 39) u56 56) u168 168),(R Z6669 u128 128),(R (R (R (R (R Z2035 u8 8) u38 38) u39 39) u56 56) u168 168),(R (R (R (R (R Z2035 u8 8) u38 38) u39 39) u56 56) u168 168)⟩,⟨(R (R Z2909 u104 104) u128 128),Z7834,(R (R Z2909 u104 104) u128 128),(R (R Z2909 u104 104) u128 128)⟩⟩,⟨⟨(R (R u74 Z508 74) u76 76),Z4492,(R (R u74 Z508 74) u76 76),(R (R u74 Z508 74) u76 76)⟩,⟨(R u27 Z1396 27),Z5752,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u37 Z2285 37),(R Z6858 u104 104),(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u121 Z3143 121)⟩,⟨⟨Z744,(R (R Z4795 u8 8) u56 56),Z744,Z744⟩,⟨Z1538,(R Z6139 u104 104),Z1538,Z1538⟩,⟨Z2443,Z7351,Z2443,Z2443⟩,Z3434⟩,⟨⟨(R Z1014 u52 52),Z5070,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1755,(R Z6531 u128 128),Z1755,Z1755⟩,⟨(R u116 Z2698 116),Z7699,(R u116 Z2698 116),(R u116 Z2698 116)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4268,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1243,(R Z5427 u56 56),Z1243,Z1243⟩,⟨(R u108 Z2144 108),Z6738,(R u108 Z2144 108),(R u108 Z2144 108)⟩,(R u121 Z2945 121)⟩,⟨⟨(R u91 Z558 91),Z4556,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1447,Z5882,Z1447,Z1447⟩,⟨Z2329,Z7108,Z2329,Z2329⟩,Z3181⟩,⟨⟨Z776,(R (R Z4894 u8 8) u56 56),Z776,Z776⟩,⟨(R u27 Z1558 27),(R Z6261 u104 104),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2547,(R Z7375 u104 104),Z2547,Z2547⟩,Z3569⟩,⟨⟨(R u85 (R Z1093 u69 69) 85),Z5115,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨Z1814,Z6564,Z1814,Z1814⟩,⟨(R u101 (R u85 Z2746 85) 101),Z7730,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩,Z3884⟩⟩,⟨⟨⟨Z190,Z4336,Z190,Z190⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5591,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2170,Z6777,Z2170,Z2170⟩,(R u121 Z2978 121)⟩,⟨⟨(R (R Z643 u5 5) u141 141),Z4620,(R (R Z643 u5 5) u141 141),(R (R Z643 u5 5) u141 141)⟩,⟨Z1502,Z5992,Z1502,Z1502⟩,⟨Z2376,Z7134,Z2376,Z2376⟩,Z3221⟩,⟨⟨Z830,(R Z4924 u76 76),Z830,Z830⟩,⟨(R u91 Z1596 91),(R Z6463 u104 104),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2594,Z7647,Z2594,Z2594⟩,Z3618⟩,⟨⟨(R (R Z1147 u70 70) u82 82),Z5178,(R (R Z1147 u70 70) u82 82),(R (R Z1147 u70 70) u82 82)⟩,⟨(R u116 Z1854 116),Z6593,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2800,Z7757,Z2800,Z2800⟩,(R Z4028 u8 8)⟩⟩,⟨⟨⟨(R u80 Z384 80),Z4428,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨(R u27 Z1377 27),Z5690,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2252 108),Z6837,(R u108 Z2252 108),(R u108 Z2252 108)⟩,(R Z3074 u52 52)⟩,⟨⟨(R u80 (R u74 Z698 74) 80),Z4688,(R u80 (R u74 Z698 74) 80),(R u80 (R u74 Z698 74) 80)⟩,⟨(R Z1522 u158 158),Z6021,(R Z1522 u158 158),(R Z1522 u158 158)⟩,⟨(R (R Z2408 u39 39) u175 175),Z7161,(R (R Z2408 u39 39) u175 175),(R (R Z2408 u39 39) u175 175)⟩,Z3271⟩,⟨⟨(R u27 Z945 27),(R Z4995 u76 76),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u80 Z1649 80),Z6497,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u116 Z2679 116),Z7675,(R u116 Z2679 116),(R u116 Z2679 116)⟩,Z3758⟩,⟨⟨Z1183,Z5240,Z1183,Z1183⟩,⟨(R u101 Z1901 101),(R Z6620 u104 104),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2837,(R Z7786 u128 128),Z2837,Z2837⟩,(R Z4116 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4140,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u85 Z1189 85),Z5252,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R (R Z1957 u70 70) u104 104),(R (R Z6625 u104 104) u128 128),(R (R Z1957 u70 70) u104 104),(R (R Z1957 u70 70) u104 104)⟩,⟨Z2850,(R Z7796 u128 128),Z2850,Z2850⟩⟩,⟨⟨Z406,Z4448,Z406,Z406⟩,⟨(R u91 Z1382 91),(R Z5703 u56 56),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2261 108),Z6843,(R u108 Z2261 108),(R u108 Z2261 108)⟩,(R u116 (R u108 Z3098 108) 116)⟩,⟨⟨Z707,Z4708,Z707,Z707⟩,⟨Z1527,(R Z6028 u128 128),Z1527,Z1527⟩,⟨Z2425,(R Z7171 u128 128),Z2425,Z2425⟩,Z3283⟩,⟨⟨(R u91 Z977 91),(R Z5036 u76 76),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z6504 u104 104),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u116 Z2685 116),(R Z7681 u128 128),(R u116 Z2685 116),(R u116 Z2685 116)⟩,Z3776⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4220,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1232,Z5352,Z1232,Z1232⟩,⟨(R u121 Z2093 121),Z6682,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2923 57),(R Z7842 u128 128),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R u27 Z515 27),Z4512,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R u27 Z1401 27),(R Z5849 u56 56),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u37 Z2296 37),Z6871,(R u37 Z2296 37),(R u37 Z2296 37)⟩,Z3160⟩,⟨⟨(R u80 Z753 80),(R Z4811 u8 8),(R u80 Z753 80),(R u80 Z753 80)⟩,⟨Z1543,Z6150,Z1543,Z1543⟩,⟨(R u108 Z2462 108),Z7357,(R u108 Z2462 108),(R u108 Z2462 108)⟩,Z3456⟩,⟨⟨(R u116 Z1033 116),(R Z5084 u56 56),(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨Z1763,(R Z6538 u104 104),Z1763,Z1763⟩,⟨(R u37 Z2708 37),(R Z7706 u104 104),(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4288,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1248,Z5466,Z1248,Z1248⟩,⟨(R u74 Z2152 74),Z6745,(R u74 Z2152 74),(R u74 Z2152 74)⟩,(R u57 Z2950 57)⟩,⟨⟨(R (R Z589 u10 10) u44 44),(R Z4576 u56 56),(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨(R u85 Z1475 85),Z5960,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2348,(R Z7117 u128 128),Z2348,Z2348⟩,Z3201⟩,⟨⟨(R u80 Z812 80),(R Z4905 u76 76),(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R u27 Z1566 27),(R Z6289 u128 128),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u18 Z2560 18),(R Z7397 u128 128),(R u18 Z2560 18),(R u18 Z2560 18)⟩,Z3577⟩,⟨⟨(R u18 Z1108 18),Z5124,(R u18 Z1108 18),(R u18 Z1108 18)⟩,⟨Z1822,(R Z6570 u104 104),Z1822,Z1822⟩,⟨(R (R (R Z2776 u38 38) u56 56) u182 182),Z7736,(R (R (R Z2776 u38 38) u56 56) u182 182),(R (R (R Z2776 u38 38) u56 56) u182 182)⟩,(R Z3991 u8 8)⟩⟩,⟨⟨⟨(R (R (R (R Z322 u5 5) u8 8) u39 39) u135 135),Z4360,(R (R (R (R Z322 u5 5) u8 8) u39 39) u135 135),(R (R (R (R Z322 u5 5) u8 8) u39 39) u135 135)⟩,⟨(R u18 Z1325 18),Z5596,(R u18 Z1325 18),(R u18 Z1325 18)⟩,⟨(R Z2195 u44 44),(R Z6821 u104 104),(R Z2195 u44 44),(R Z2195 u44 44)⟩,Z2998⟩,⟨⟨(R Z665 u69 69),Z4644,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1507,(R Z5997 u104 104),Z1507,Z1507⟩,⟨Z2381,Z7140,Z2381,Z2381⟩,Z3253⟩,⟨⟨(R u18 Z887 18),(R Z4940 u76 76),(R u18 Z887 18),(R u18 Z887 18)⟩,⟨Z1615,Z6476,Z1615,Z1615⟩,⟨(R u116 Z2623 116),Z7654,(R u116 Z2623 116),(R u116 Z2623 116)⟩,Z3654⟩,⟨⟨Z1158,Z5185,Z1158,Z1158⟩,⟨(R u37 Z1885 37),(R Z6605 u104 104),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2805,Z7766,Z2805,Z2805⟩,(R Z4044 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4156,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1199,Z5285,Z1199,Z1199⟩,⟨(R u101 Z1998 101),Z6653,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2856,(R (R Z7807 u104 104) u128 128),Z2856,Z2856⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z4464,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u91 Z1387 91),Z5736,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 (R Z2271 u76 76) 108),(R Z6848 u104 104),(R u108 (R Z2271 u76 76) 108),(R u108 (R Z2271 u76 76) 108)⟩,(R u57 Z3112 57)⟩,⟨⟨(R u74 Z716 74),Z4724,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨Z1531,Z6125,Z1531,Z1531⟩,⟨Z2431,(R Z7335 u104 104),Z2431,Z2431⟩,Z3339⟩,⟨⟨Z985,(R (R Z5052 u56 56) u76 76),Z985,Z985⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6513,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u116 Z2690 116),(R Z7689 u104 104),(R u116 Z2690 116),(R u116 Z2690 116)⟩,Z3789⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4236,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1236,Z5360,Z1236,Z1236⟩,⟨Z2112,Z6704,Z2112,Z2112⟩,⟨(R u121 Z2932 121),(R Z7852 u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u27 Z524 27),Z4528,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u91 Z1421 91),Z5860,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u101 Z2311 101),Z6876,(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3173⟩,⟨⟨(R u80 Z758 80),(R (R Z4845 u8 8) u56 56),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1547,(R Z6165 u128 128),Z1547,Z1547⟩,⟨(R u57 Z2490 57),Z7364,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3512⟩,⟨⟨(R u85 Z1069 85),(R Z5098 u56 56),(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R (R Z1786 u39 39) u163 163),Z6548,(R (R Z1786 u39 39) u163 163),(R (R Z1786 u39 39) u163 163)⟩,⟨(R u101 Z2732 101),(R (R Z7711 u104 104) u128 128),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3875⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u8 8) u132 132),Z4304,(R (R (R Z162 u2 2) u8 8) u132 132),(R (R (R Z162 u2 2) u8 8) u132 132)⟩,⟨Z1252,(R Z5503 u56 56),Z1252,Z1252⟩,⟨(R u108 Z2157 108),Z6768,(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R u57 Z2954 57)⟩,⟨⟨Z619,Z4592,Z619,Z619⟩,⟨Z1483,Z5981,Z1483,Z1483⟩,⟨(R (R Z2354 u38 38) u174 174),Z7123,(R (R Z2354 u38 38) u174 174),(R (R Z2354 u38 38) u174 174)⟩,(R Z3205 u128 128)⟩,⟨⟨(R u80 Z819 80),(R Z4909 u76 76),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u91 Z1580 91),Z6454,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u116 Z2570 116),Z7637,(R u116 Z2570 116),(R u116 Z2570 116)⟩,Z3591⟩,⟨⟨(R u18 (R u6 Z1112 6) 18),Z5136,(R u18 (R u6 Z1112 6) 18),(R u18 (R u6 Z1112 6) 18)⟩,⟨(R (R Z1842 u44 44) u52 52),Z6578,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨Z2781,(R Z7742 u104 104),Z2781,Z2781⟩,(R Z4004 u8 8)⟩⟩,⟨⟨⟨Z334,Z4384,Z334,Z334⟩,⟨(R u74 Z1352 74),Z5641,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u108 Z2203 108),Z6827,(R u108 Z2203 108),(R u108 Z2203 108)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R Z670 u69 69),(R Z4660 u56 56),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1512,Z6005,Z1512,Z1512⟩,⟨Z2388,(R Z7146 u104 104),Z2388,Z2388⟩,(R Z3260 u128 128)⟩,⟨⟨(R u18 Z901 18),(R Z4979 u76 76),(R u18 Z901 18),(R u18 Z901 18)⟩,⟨(R Z1630 u16 16),(R Z6489 u128 128),(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨Z2632,(R Z7659 u128 128),Z2632,Z2632⟩,Z3708⟩,⟨⟨(R u85 Z1175 85),Z5191,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u101 Z1891 101),(R Z6609 u104 104),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2824,(R Z7771 u104 104),Z2824,Z2824⟩,(R Z4080 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4172,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1222 u8 8) u152 152),(R Z5309 u56 56),(R (R Z1222 u8 8) u152 152),(R (R Z1222 u8 8) u152 152)⟩,⟨(R (R (R (R Z2032 u38 38) u39 39) u56 56) u168 168),Z6665,(R (R (R (R Z2032 u38 38) u39 39) u56 56) u168 168),(R (R (R (R Z2032 u38 38) u39 39) u56 56) u168 168)⟩,⟨Z2889,(R Z7815 u104 104),Z2889,Z2889⟩⟩,⟨⟨(R u74 Z504 74),Z4480,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u91 Z1393 91),(R Z5749 u56 56),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 (R Z2275 u76 76) 108),Z6854,(R u108 (R Z2275 u76 76) 108),(R u108 (R Z2275 u76 76) 108)⟩,(R u121 Z3137 121)⟩,⟨⟨Z738,(R Z4753 u8 8),Z738,Z738⟩,⟨Z1535,Z6134,Z1535,Z1535⟩,⟨Z2435,Z7344,Z2435,Z2435⟩,Z3403⟩,⟨⟨(R u18 Z1000 18),Z5061,(R u18 Z1000 18),(R u18 Z1000 18)⟩,⟨(R (R (R Z1734 u2 2) u38 38) u162 162),Z6523,(R (R (R Z1734 u2 2) u38 38) u162 162),(R (R (R Z1734 u2 2) u38 38) u162 162)⟩,⟨(R u116 Z2695 116),Z7695,(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3835⟩⟩,⟨⟨⟨Z113,Z4252,Z113,Z113⟩,⟨Z1240,(R Z5412 u56 56),Z1240,Z1240⟩,⟨(R Z2138 u44 44),Z6732,(R Z2138 u44 44),(R Z2138 u44 44)⟩,(R u121 Z2939 121)⟩,⟨⟨(R u91 Z554 91),Z4544,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1427 91),(R Z5871 u56 56),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u101 Z2320 101),(R Z6883 u128 128),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3178⟩,⟨⟨Z765,(R (R Z4872 u8 8) u56 56),Z765,Z765⟩,⟨Z1551,Z6249,Z1551,Z1551⟩,⟨(R u121 Z2523 121),(R Z7371 u104 104),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3564⟩,⟨⟨(R u85 (R Z1089 u69 69) 85),Z5108,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨Z1799,Z6560,Z1799,Z1799⟩,⟨(R u101 Z2740 101),Z7724,(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3880⟩⟩,⟨⟨⟨Z186,Z4327,Z186,Z186⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5518,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u74 Z2161 74),Z6773,(R u74 Z2161 74),(R u74 Z2161 74)⟩,(R u121 Z2975 121)⟩,⟨⟨(R (R Z639 u5 5) u141 141),(R Z4608 u56 56),(R (R Z639 u5 5) u141 141),(R (R Z639 u5 5) u141 141)⟩,⟨Z1496,Z5986,Z1496,Z1496⟩,⟨Z2371,(R Z7129 u104 104),Z2371,Z2371⟩,(R Z3210 u128 128)⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R (R Z4917 u56 56) u76 76),(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u91 Z1590 91),Z6459,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u116 Z2581 116),Z7643,(R u116 Z2581 116),(R u116 Z2581 116)⟩,Z3614⟩,⟨⟨(R u85 Z1125 85),Z5175,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨Z1848,Z6582,Z1848,Z1848⟩,⟨Z2794,(R (R Z7747 u104 104) u128 128),Z2794,Z2794⟩,(R Z4019 u8 8)⟩⟩,⟨⟨⟨(R Z349 u69 69),(R Z4408 u56 56),(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u27 Z1368 27),(R Z5659 u56 56),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨Z2222,(R Z6831 u104 104),Z2222,Z2222⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z681,Z4676,Z681,Z681⟩,⟨Z1519,Z6012,Z1519,Z1519⟩,⟨Z2401,(R (R Z7151 u104 104) u128 128),Z2401,Z2401⟩,Z3267⟩,⟨⟨(R (R u18 (R Z909 u2 2) 18) u146 146),(R Z4992 u76 76),(R (R u18 (R Z909 u2 2) 18) u146 146),(R (R u18 (R Z909 u2 2) 18) u146 146)⟩,⟨Z1643,Z6493,Z1643,Z1643⟩,⟨(R u116 Z2675 116),(R Z7665 u104 104),(R u116 Z2675 116),(R u116 Z2675 116)⟩,Z3718⟩,⟨⟨Z1180,(R Z5218 u56 56),Z1180,Z1180⟩,⟨(R u101 Z1896 101),(R Z6617 u104 104),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R (R (R Z2831 u39 39) u56 56) u183 183),Z7782,(R (R (R Z2831 u39 39) u56 56) u183 183),(R (R (R Z2831 u39 39) u56 56) u183 183)⟩,(R Z4100 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4184,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R (R Z1227 u8 8) u56 56) u152 152),Z5340,(R (R (R Z1227 u8 8) u56 56) u152 152),(R (R (R Z1227 u8 8) u56 56) u152 152)⟩,⟨(R (R (R (R Z2037 u8 8) u38 38) u56 56) u168 168),(R Z6670 u128 128),(R (R (R (R Z2037 u8 8) u38 38) u56 56) u168 168),(R (R (R (R Z2037 u8 8) u38 38) u56 56) u168 168)⟩,⟨(R u57 Z2915 57),Z7835,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R (R u74 Z509 74) u76 76),Z4496,(R (R u74 Z509 74) u76 76),(R (R u74 Z509 74) u76 76)⟩,⟨(R u27 Z1397 27),(R Z5770 u56 56),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u37 Z2287 37),(R Z6860 u104 104),(R u37 Z2287 37),(R u37 Z2287 37)⟩,(R u121 Z3144 121)⟩,⟨⟨(R Z747 u16 16),(R Z4803 u8 8),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1539,(R Z6140 u104 104),Z1539,Z1539⟩,⟨Z2449,(R Z7352 u128 128),Z2449,Z2449⟩,Z3436⟩,⟨⟨Z1021,Z5071,Z1021,Z1021⟩,⟨Z1759,(R Z6532 u128 128),Z1759,Z1759⟩,⟨(R u116 Z2699 116),Z7700,(R u116 Z2699 116),(R u116 Z2699 116)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4272,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1244,(R Z5439 u56 56),Z1244,Z1244⟩,⟨(R u108 Z2145 108),Z6739,(R u108 Z2145 108),(R u108 Z2145 108)⟩,Z2946⟩,⟨⟨(R Z560 u76 76),Z4560,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1463,Z5906,Z1463,Z1463⟩,⟨Z2332,Z7109,Z2332,Z2332⟩,Z3183⟩,⟨⟨(R u80 Z805 80),(R (R Z4898 u8 8) u56 56),(R u80 Z805 80),(R u80 Z805 80)⟩,⟨(R u27 Z1559 27),(R Z6262 u104 104),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u18 Z2548 18),(R (R Z7376 u104 104) u128 128),(R u18 Z2548 18),(R u18 Z2548 18)⟩,Z3570⟩,⟨⟨(R u85 (R Z1094 u69 69) 85),Z5120,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨Z1815,(R Z6565 u128 128),Z1815,Z1815⟩,⟨Z2753,(R Z7731 u128 128),Z2753,Z2753⟩,(R (R Z3976 u8 8) u76 76)⟩⟩,⟨⟨⟨(R Z191 u76 76),Z4340,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5592,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2181,(R Z6778 u128 128),Z2181,Z2181⟩,(R u121 Z2979 121)⟩,⟨⟨(R (R Z644 u5 5) u141 141),Z4624,(R (R Z644 u5 5) u141 141),(R (R Z644 u5 5) u141 141)⟩,⟨Z1503,Z5993,Z1503,Z1503⟩,⟨Z2377,Z7135,Z2377,Z2377⟩,Z3234⟩,⟨⟨(R u18 (R u1 Z833 1) 18),(R Z4925 u76 76),(R u18 (R u1 Z833 1) 18),(R u18 (R u1 Z833 1) 18)⟩,⟨(R u91 Z1597 91),(R Z6464 u104 104),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2615 u52 52),Z7649,(R Z2615 u52 52),(R Z2615 u52 52)⟩,Z3619⟩,⟨⟨Z1148,Z5180,Z1148,Z1148⟩,⟨(R u116 (R u108 Z1858 108) 116),Z6594,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨Z2801,(R Z7758 u128 128),Z2801,Z2801⟩,(R Z4032 u8 8)⟩⟩,⟨⟨⟨Z385,Z4432,Z385,Z385⟩,⟨(R u91 Z1378 91),Z5693,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2254 108),(R Z6838 u128 128),(R u108 Z2254 108),(R u108 Z2254 108)⟩,(R (R Z3076 u44 44) u52 52)⟩,⟨⟨(R u80 Z700 80),Z4692,(R u80 Z700 80),(R u80 Z700 80)⟩,⟨(R Z1523 u158 158),Z6022,(R Z1523 u158 158),(R Z1523 u158 158)⟩,⟨Z2414,(R Z7162 u128 128),Z2414,Z2414⟩,Z3274⟩,⟨⟨(R u27 Z954 27),(R Z4996 u76 76),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R Z1654 u128 128),Z6498,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u116 Z2680 116),Z7676,(R u116 Z2680 116),(R u116 Z2680 116)⟩,Z3760⟩,⟨⟨Z1184,Z5242,Z1184,Z1184⟩,⟨(R u101 (R Z1904 u69 69) 101),(R Z6621 u104 104),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨Z2839,Z7788,Z2839,Z2839⟩,(R Z4120 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32796 ok32796)
