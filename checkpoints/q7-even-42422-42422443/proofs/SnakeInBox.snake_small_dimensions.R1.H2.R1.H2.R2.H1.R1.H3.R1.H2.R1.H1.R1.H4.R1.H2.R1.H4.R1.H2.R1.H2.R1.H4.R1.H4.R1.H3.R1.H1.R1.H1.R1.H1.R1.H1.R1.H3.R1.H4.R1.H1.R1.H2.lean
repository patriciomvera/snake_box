import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s31240 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391859) (lf 57349) (lf 57349)) (node (lf 124256760676515) (lf 9150620984139798331438) (lf 124256760676515) (lf 124256760676515)) (node (lf 57729796874249) (lf 7674638242969750470664) (lf 57729796874249) (lf 57729796874249)) (node (lf 2007157) (lf 999883786651680794) (lf 2007157) (lf 2007157))) (node (node (lf 17985282052) (lf 105564391079976) (lf 17985282052) (lf 17985282052)) (node (lf 97318524477583) (lf 1112497969007476748) (lf 97318524477583) (lf 97318524477583)) (node (lf 12839366271999406669852) (lf 8781442889593360089100) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 9445872513900345000124) (lf 8781641067768174051376) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 14429642887) (lf 126458870415456) (lf 14429642887) (lf 14429642887)) (node (lf 1564839) (lf 12013797408) (lf 1564839) (lf 1564839)) (node (lf 61029942616135) (lf 846754802251038734) (lf 61029942616135) (lf 61029942616135)) (node (lf 3383707) (lf 1153035862406922320) (lf 3383707) (lf 3383707))) (node (node (lf 121506572230805) (lf 8486285992607378423848) (lf 121506572230805) (lf 121506572230805)) (node (lf 4228243487) (lf 120958292394076) (lf 4228243487) (lf 4228243487)) (node (lf 61030076833839) (lf 8781541973183208931348) (lf 61030076833839) (lf 61030076833839)) (lf 3391803))) (node (node (node (lf 1409392645) (lf 3359103) (lf 1409392645) (lf 1409392645)) (node (lf 11745419427) (lf 9150611991234194735176) (lf 11745419427) (lf 11745419427)) (node (lf 1630351) (lf 8191246156226359771144) (lf 1630351) (lf 1630351)) (node (lf 16443547861) (lf 846764697855688736) (lf 16443547861) (lf 16443547861))) (node (node (lf 1204243) (lf 98967723868206) (lf 1204243) (lf 1204243)) (node (lf 1369129474381430824) (lf 846775145766289422) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 69825498701911) (lf 120955675049996) (lf 69825498701911) (lf 69825498701911)) (node (lf 9445881521099734106302) (lf 130854501072956) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 6789122479188201341064) (lf 138555109113976) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12953526453) (lf 990890336124108848) (lf 12953526453) (lf 12953526453)) (node (lf 66528037642343) (lf 122055320911886) (lf 66528037642343) (lf 66528037642343)) (node (lf 3293455) (lf 140753461313646) (lf 3293455) (lf 3293455))) (node (node (lf 18144022454287) (lf 8486529186987256873000) (lf 18144022454287) (lf 18144022454287)) (node (lf 35738221944865) (lf 7674476113383164837896) (lf 35738221944865) (lf 35738221944865)) (node (lf 70926084202577) (lf 8707854076080038838292) (lf 70926084202577) (lf 70926084202577)) (lf 3342663))) (node (node (node (lf 4764852231) (lf 92369177608216) (lf 4764852231) (lf 4764852231)) (node (lf 97318121824393) (lf 9372081028500401651824) (lf 97318121824393) (lf 97318121824393)) (node (lf 6107619411) (lf 8707854069482969071624) (lf 6107619411) (lf 6107619411)) (node (lf 1153058410315284664) (lf 10738270240) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 29139004497941) (lf 136351522422836) (lf 29139004497941) (lf 29139004497941)) (node (lf 1080969475564880044) (lf 806241100255068180) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 70925010329633) (lf 8117234003248553295886) (lf 70925010329633) (lf 70925010329633)) (node (lf 70926889590849) (lf 122059079008326) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 837756402579759250) (lf 8486313007608072929308) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 138001394393243) (lf 999907980940656710) (lf 138001394393243) (lf 138001394393243)) (node (lf 108807456308923179341512744) (lf 9445804900524521013262) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3326235)) (node (node (lf 105014166282383) (lf 1116991675178090548) (lf 105014166282383) (lf 105014166282383)) (node (lf 141300197630113) (lf 8707502788712033533960) (lf 141300197630113) (lf 141300197630113)) (node (lf 132507192107217) (lf 8117360110635189665818) (lf 132507192107217) (lf 132507192107217)) (lf 3539287))) (node (node (node (lf 79791760605869319544422404) (lf 11544018974) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 130304812884109) (lf 999873890375589896) (lf 130304812884109) (lf 130304812884109)) (node (lf 1761367) (lf 7674512144379207122956) (lf 1761367) (lf 1761367)) (node (lf 70926889492541) (lf 8707755012281399296048) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 6641530511650192507012) (lf 131954281152576) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 93091568025198314593337364) (lf 846775146571595802) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1153045214564843680) (lf 7305631307199385174030) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 9482770506747171700960) (lf 8781713137456840015942) (lf 9482770506747171700960) (lf 9482770506747171700960))) (node (node (lf 18143888187405) (lf 837764099294576670) (lf 18143888187405) (lf 18143888187405)) (node (lf 139101174472885) (lf 1153035865829670992) (lf 139101174472885) (lf 139101174472885)) (node (lf 139104396091621) (lf 96766955749396) (lf 139104396091621) (lf 139104396091621)) (lf 3260715)) (node (node (lf 10625612834976808796184) (lf 1035953270164340836) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 125358554284164) (lf 7674539163777948139528) (lf 125358554284164) (lf 125358554284164)) (node (lf 111830139851395718072385586) (lf 8117504225823265783834) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 3309929)))) (node (node (node (node (lf 548871) (lf 3408249) (lf 548871) (lf 548871)) (node (lf 160535408869380) (lf 9371954894725486215220) (lf 160535408869380) (lf 160535408869380)) (node (lf 14027399305) (lf 792708308187611144) (lf 14027399305) (lf 14027399305)) (node (lf 8121131061) (lf 1153006175592972314) (lf 8121131061) (lf 8121131061))) (node (node (lf 10470137988) (lf 136350717116456) (lf 10470137988) (lf 10470137988)) (node (lf 131403519221903) (lf 990890333708189708) (lf 131403519221903) (lf 131403519221903)) (node (lf 139103322218709) (lf 108861046964236) (lf 139103322218709) (lf 139103322218709)) (node (lf 2089087) (lf 1071953475720249392) (lf 2089087) (lf 2089087))) (node (node (lf 18143619768329) (lf 139653010145376) (lf 18143619768329) (lf 18143619768329)) (node (lf 2023591) (lf 98417028956192) (lf 2023591) (lf 2023591)) (node (lf 108203214755541699262988326) (lf 8117459183229922230286) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3293449) (lf 129757136912476) (lf 3293449) (lf 3293449))) (node (node (lf 88521223348365) (lf 6862999535715749363752) (lf 88521223348365) (lf 88521223348365)) (node (lf 12953575599) (lf 122052770775091) (lf 12953575599) (lf 12953575599)) (node (lf 13503584177088541573166) (lf 8191291198819703324692) (lf 13503584177088541573166) (lf 13503584177088541573166)) (lf 3277117))) (node (node (node (lf 10000343173) (lf 3277185) (lf 10000343173) (lf 10000343173)) (node (lf 1384489) (lf 9372026963314640552008) (lf 1384489) (lf 1384489)) (node (lf 1071978771065127054) (lf 8191291192222633558024) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 1040503) (lf 8117459193125526880288) (lf 1040503) (lf 1040503))) (node (node (lf 1812127763) (lf 125356003328046) (lf 1812127763) (lf 1812127763)) (node (lf 1369155863667154984) (lf 1112503466699915278) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 52232909938719) (lf 130851279847436) (lf 52232909938719) (lf 52232909938719)) (node (lf 2105473) (lf 8781641074365243818044) (lf 2105473) (lf 2105473))) (node (node (lf 828750302635278472) (lf 1080958478770372632) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12953526441) (lf 891816092325429308) (lf 12953526441) (lf 12953526441)) (node (lf 66527500754985) (lf 140747018862606) (lf 66527500754985) (lf 66527500754985)) (node (lf 3178773) (lf 1062970465587101788) (lf 3178773) (lf 3178773))) (node (node (lf 52229017165839) (lf 8855473075661373751336) (lf 52229017165839) (lf 52229017165839)) (node (lf 96718788228421268288241712) (lf 630578721601978376) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 62129722695761) (lf 8707863083279293595668) (lf 62129722695761) (lf 62129722695761)) (lf 3260747))) (node (node (node (lf 11208302727) (lf 131951596797976) (lf 11208302727) (lf 11208302727)) (node (lf 96768366002312) (lf 806229004821676040) (lf 96768366002312) (lf 96768366002312)) (node (lf 14295916691) (lf 8707863076682223829000) (lf 14295916691) (lf 14295916691)) (node (lf 2056315) (lf 8707854082677108604960) (lf 2056315) (lf 2056315))) (node (node (lf 83418980840616371656237074) (lf 123157785346106) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 483379) (lf 12013699092) (lf 483379) (lf 483379)) (node (lf 123710025212113) (lf 8781316789903305113614) (lf 123710025212113) (lf 123710025212113)) (node (lf 70926620958785) (lf 140750776959046) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 102265185853586) (lf 8855337961075482624028) (lf 102265185853586) (lf 102265185853586)) (node (lf 1126004372998078618) (lf 1062958375723958342) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 893035) (lf 84672327663636) (lf 893035) (lf 893035)) (lf 3326241)) (node (node (lf 105014032031887) (lf 1135009372222488634) (lf 105014032031887) (lf 105014032031887)) (node (lf 9445602264933595480224) (lf 6936642379230459625480) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 132507191877809) (lf 8117414153830718210074) (lf 132507191877809) (lf 132507191877809)) (lf 3244381))) (node (node (node (lf 110511187370119) (lf 105563719991326) (lf 110511187370119) (lf 110511187370119)) (node (lf 129754989961356) (lf 98415418343432) (lf 129754989961356) (lf 129754989961356)) (node (lf 1108007568553951382) (lf 7305604284502109274124) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 114852675792889672658419772) (lf 8191291214212866113584) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 7822230220957683957892) (lf 117661166649416) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9002857885867424759956) (lf 16577151002) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 15369789603) (lf 8707583856803861233678) (lf 15369789603) (lf 15369789603)) (node (lf 9482770504547611443392) (lf 129756331606096) (lf 9482770504547611443392) (lf 9482770504547611443392))) (node (node (lf 51129505521677) (lf 6862999530218191224862) (lf 51129505521677) (lf 51129505521677)) (node (lf 7084401006900703232156) (lf 16577708126) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 138554573168868) (lf 8707655917696434176020) (lf 138554573168868) (lf 138554573168868)) (lf 3178801)) (node (node (lf 88521357631641) (lf 1144039661221429348) (lf 88521357631641) (lf 88521357631641)) (node (lf 47833655336967) (lf 693629116385280008) (lf 47833655336967) (lf 47833655336967)) (node (lf 2007251) (lf 8781587012478017601562) (lf 2007251) (lf 2007251)) (lf 3260781)))) (node (node (node (node (lf 1204357) (lf 3506553) (lf 1204357) (lf 1204357)) (node (lf 1368103) (lf 9371954901322555981888) (lf 1368103) (lf 1368103)) (node (lf 876635) (lf 103363220307976) (lf 876635) (lf 876635)) (node (lf 7852564533) (lf 96767761055776) (lf 7852564533) (lf 7852564533))) (node (node (lf 1171471) (lf 12081004596) (lf 1171471) (lf 1171471)) (node (lf 1071961176731410574) (lf 135799082123276) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 138553499295956) (lf 8707754992490189996044) (lf 138553499295956) (lf 138553499295956)) (node (lf 115457138711704186634616894) (lf 891816087292264508) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 31338296188937) (lf 139653278580836) (lf 31338296188937) (lf 31338296188937)) (node (lf 4362543157) (lf 1112497971423395888) (lf 4362543157) (lf 4362543157)) (node (lf 1108016365720846502) (lf 8781541969884674048014) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3244301) (lf 129757271130206) (lf 3244301) (lf 3244301))) (node (node (lf 121506840682637) (lf 9297996775047603634216) (lf 121506840682637) (lf 121506840682637)) (node (lf 12819325087) (lf 1071978769118249054) (lf 12819325087) (lf 12819325087)) (node (lf 1974385) (lf 120956211920916) (lf 1974385) (lf 1974385)) (lf 3408193))) (node (node (node (lf 1220741) (lf 15033172035) (lf 1220741) (lf 1220741)) (node (lf 3288670217) (lf 9372063005305799114848) (lf 3288670217) (lf 3288670217)) (node (lf 184725470322760) (lf 120955406614536) (lf 184725470322760) (lf 184725470322760)) (node (lf 2089207) (lf 8781541979780278698016) (lf 2089207) (lf 2089207))) (node (node (lf 10403094675) (lf 138550143057966) (lf 10403094675) (lf 10403094675)) (node (lf 106114751783081) (lf 16577052686) (lf 106114751783081) (lf 106114751783081)) (node (lf 12913288357932669026334) (lf 1071933684510949388) (lf 12913288357932669026334) (lf 12913288357932669026334)) (node (lf 70927023808625) (lf 114362497499206) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 50031738740763) (lf 6641584557038233780252) (lf 50031738740763) (lf 50031738740763)) (node (lf 16711622825) (lf 990895280101228604) (lf 16711622825) (lf 16711622825)) (node (lf 62129454227497) (lf 9445723835731228196878) (lf 62129454227497) (lf 62129454227497)) (node (lf 3293461) (lf 9445804943405474496604) (lf 3293461) (lf 3293461))) (node (node (lf 86441664369572614550798358) (lf 9372026945722454507560) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 141300197744817) (lf 6493893499862860808200) (lf 141300197744817) (lf 141300197744817)) (node (lf 62129722499121) (lf 7305631313796454940698) (lf 62129722499121) (lf 62129722499121)) (lf 3211601))) (node (node (node (lf 13355835527) (lf 95667980976156) (lf 13355835527) (lf 13355835527)) (node (lf 7181131823) (lf 891811141637423112) (lf 7181131823) (lf 7181131823)) (node (lf 14832804051) (lf 1071931485487693832) (lf 14832804051) (lf 14832804051)) (node (lf 8255266875) (lf 1062937480238268448) (lf 8255266875) (lf 8255266875))) (node (node (lf 99516339626131) (lf 136351925076026) (lf 99516339626131) (lf 99516339626131)) (node (lf 1466531) (lf 81370840195092) (lf 1466531) (lf 1466531)) (node (lf 141302345490593) (lf 7305604285601620901902) (lf 141302345490593) (lf 141302345490593)) (node (lf 141304359002337) (lf 8781641079862801956934) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 33537319477275) (lf 9298167905236374257692) (lf 33537319477275) (lf 33537319477275)) (node (lf 68723570860085) (lf 13960110160) (lf 68723570860085) (lf 68723570860085)) (node (lf 1941613) (lf 8781343814799604269076) (lf 1941613) (lf 1941613)) (lf 3260709)) (node (node (lf 8191210140627843104918) (lf 1008923975818674262) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 680003) (lf 8117233999950018412552) (lf 680003) (lf 680003)) (node (lf 141303419117745) (lf 7674737332057157451802) (lf 141303419117745) (lf 141303419117745)) (lf 3162463))) (node (node (node (lf 756688309476966532) (lf 131951999451166) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 4228259887) (lf 1071955126732570632) (lf 4228259887) (lf 4228259887)) (node (lf 6241869907) (lf 7305631306099873546252) (lf 6241869907) (lf 6241869907)) (node (lf 141304224719069) (lf 122057602613296) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 5838675991) (lf 136352864600136) (lf 5838675991) (lf 5838675991)) (node (lf 1515699) (lf 1062947928685772826) (lf 1515699) (lf 1515699)) (node (lf 7315693667) (lf 96766553096206) (lf 7315693667) (lf 7315693667)) (node (lf 3227907) (lf 990906274210873424) (lf 3227907) (lf 3227907))) (node (node (lf 51131384569877) (lf 1026915284315570216) (lf 51131384569877) (lf 51131384569877)) (node (lf 9298010295745849426076) (lf 2023528) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1135039063399366828) (lf 8117414150532183326740) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3391797)) (node (node (lf 106113677893785) (lf 8412580084404233699374) (lf 106113677893785) (lf 106113677893785)) (node (lf 12027736550504384708614) (lf 7305631303900850290696) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 2023603) (lf 129752707727386) (lf 2023603) (lf 2023603)) (lf 3211631)))) (node (node (node (node (lf 1089541) (lf 3375485) (lf 1089541) (lf 1089541)) (node (lf 11342766243) (lf 9298276011418640646208) (lf 11342766243) (lf 11342766243)) (node (lf 1958097) (lf 8707709954294892953608) (lf 1958097) (lf 1958097)) (node (lf 16712114357) (lf 7305757417884556427296) (lf 16712114357) (lf 16712114357))) (node (node (lf 1215997190170861574) (lf 16107536496) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 35737416622121) (lf 806225706689396750) (lf 35737416622121) (lf 35737416622121)) (node (lf 1135030266232471708) (lf 8117504218126684389388) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 141304358887615) (lf 120958896275516) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 88520954929289) (lf 139653412798566) (lf 88520954929289) (lf 88520954929289)) (node (lf 8120705081) (lf 11811577904) (lf 8120705081) (lf 8120705081)) (node (lf 62129454243941) (lf 8191291195521168441358) (lf 62129454243941) (lf 62129454243941)) (node (lf 3162383) (lf 15972810856) (lf 3162383) (lf 3162383))) (node (node (lf 121508719730837) (lf 8486403086197690269736) (lf 121508719730837) (lf 121508719730837)) (node (lf 17114325151) (lf 140749501890664) (lf 17114325151) (lf 17114325151)) (node (lf 62129856946225) (lf 130851816718356) (lf 62129856946225) (lf 62129856946225)) (lf 3162439))) (node (node (node (lf 2617319431) (lf 1080962874132160564) (lf 2617319431) (lf 2617319431)) (node (lf 7046766601) (lf 9150666050922397696102) (lf 7046766601) (lf 7046766601)) (node (lf 16174948553) (lf 130851011411976) (lf 16174948553) (lf 16174948553)) (node (lf 113643749955258445950943288) (lf 936836690403262496) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 14161240211) (lf 123157382692916) (lf 14161240211) (lf 14161240211)) (node (lf 132503030833321) (lf 1062947927880466446) (lf 132503030833321) (lf 132503030833321)) (node (lf 70925010329693) (lf 6936642382528994508814) (lf 70925010329693) (lf 70925010329693)) (node (lf 70927023743041) (lf 8707800060372300988486) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 10404369013426501156891) (lf 1008900885000749084) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 4228341787) (lf 1112503470458011718) (lf 4228341787) (lf 4228341787)) (node (lf 66528037642313) (lf 1062927584633618446) (lf 66528037642313) (lf 66528037642313)) (node (lf 3195163) (lf 1071986461069115496) (lf 3195163) (lf 3195163))) (node (node (lf 105014166282395) (lf 837768498280611892) (lf 105014166282395) (lf 105014166282395)) (node (lf 141300197728417) (lf 78074452492296) (lf 141300197728417) (lf 141300197728417)) (node (lf 70926083956785) (lf 8707583863400931000346) (lf 70926083956785) (lf 70926083956785)) (lf 3342673))) (node (node (node (lf 40134926082057) (lf 123155772080156) (lf 40134926082057) (lf 40134926082057)) (node (lf 19999309882) (lf 9127223304) (lf 19999309882) (lf 19999309882)) (node (lf 14832803989) (lf 7674485122781442850828) (lf 14832803989) (lf 14832803989)) (node (lf 17114816699) (lf 108863462883376) (lf 17114816699) (lf 17114816699))) (node (node (lf 99516339658901) (lf 117660629778496) (lf 99516339658901) (lf 99516339658901)) (node (lf 3825639445) (lf 1112518860265586708) (lf 3825639445) (lf 3825639445)) (node (lf 141302345375905) (lf 8707556835206096961550) (lf 141302345375905) (lf 141302345375905)) (node (lf 141304224686305) (lf 8781650087062056714310) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 51129237069845) (lf 9298239962830412316700) (lf 51129237069845) (lf 51129237069845)) (node (lf 11658900736126696718364) (lf 999913478498795600) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 1639371844329750628) (lf 720657311219318804) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3457321)) (node (node (lf 1318945) (lf 1035951071141085280) (lf 1318945) (lf 1318945)) (node (lf 15369674885) (lf 8781316786604770230280) (lf 15369674885) (lf 15369674885)) (node (lf 1153054011731607728) (lf 891797395594592282) (lf 1153054011731607728) (lf 1153054011731607728)) (lf 3162467))) (node (node (node (lf 900812294652502150) (lf 11544100904) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 3154436111) (lf 1112473779751305228) (lf 3154436111) (lf 3154436111)) (node (lf 104576584825608357357961242) (lf 8781370831999322030092) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 139104664527069) (lf 140749300564016) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10268893319) (lf 138552693194836) (lf 10268893319) (lf 10268893319)) (node (lf 2023609) (lf 1112497970349654048) (lf 2023609) (lf 2023609)) (node (lf 15906676963) (lf 8707655914397899292686) (lf 15906676963) (lf 15906676963)) (node (lf 3318163) (lf 8707863116264642429008) (lf 3318163) (lf 3318163))) (node (node (lf 103914654638235) (lf 1144008874627416104) (lf 103914654638235) (lf 103914654638235)) (node (lf 4362592303) (lf 15973376110) (lf 4362592303) (lf 4362592303)) (node (lf 62129856929839) (lf 8117459186528457113620) (lf 62129856929839) (lf 62129856929839)) (lf 3424567)) (node (node (lf 1008894837821505688) (lf 8486529190285791756334) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 1646665) (lf 720650714149552136) (lf 1646665) (lf 1646665)) (node (lf 1859795) (lf 990876587396923418) (lf 1859795) (lf 1859795)) (lf 3441009))))) (node (node (node (node (node (lf 155653) (lf 3539315) (lf 155653) (lf 155653)) (node (lf 6778429481) (lf 9298194936729743179822) (lf 6778429481) (lf 6778429481)) (node (lf 14027399367) (lf 96766150443016) (lf 14027399367) (lf 14027399367)) (node (lf 8389599349) (lf 8707863086577828479002) (lf 8389599349) (lf 8389599349))) (node (node (lf 17985404941) (lf 125355600674856) (lf 17985404941) (lf 17985404941)) (node (lf 131403519221927) (lf 936847138179645452) (lf 131403519221927) (lf 131403519221927)) (node (lf 12839492374438441861148) (lf 7305757406889440149516) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 9445872513899808129212) (lf 999895881279586352) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 7895918115861830975622) (lf 131956428636256) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1564823) (lf 10738393120) (lf 1564823) (lf 1564823)) (node (lf 61029808365639) (lf 8781496933888400261134) (lf 61029808365639) (lf 61029808365639)) (node (lf 3178761) (lf 8781713142954398154832) (lf 3178761) (lf 3178761))) (node (node (lf 103914386186381) (lf 9150368779262130241576) (lf 103914386186381) (lf 103914386186381)) (node (lf 8523341871) (lf 1071977669606621276) (lf 8523341871) (lf 8523341871)) (node (lf 69826438291503) (lf 9445624759837960749076) (lf 69826438291503) (lf 69826438291503)) (lf 3522875))) (node (node (node (lf 106501) (lf 3383707) (lf 106501) (lf 106501)) (node (lf 15503515811) (lf 8855473093253559795784) (lf 15503515811) (lf 15503515811)) (node (lf 1958111) (lf 891787499989942280) (lf 1958111) (lf 1958111)) (node (lf 16443547829) (lf 8707709967489032486944) (lf 16443547829) (lf 16443547829))) (node (node (lf 1543675923) (lf 102266258800686) (lf 1543675923) (lf 1543675923)) (node (lf 11216124835161333678120) (lf 891811142040076302) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 53332690001951) (lf 122055186694156) (lf 53332690001951) (lf 53332690001951)) (node (lf 9445881521099733975230) (lf 140750105870396) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 720660063086346376) (lf 139654620758136) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12416622761) (lf 98418102698032) (lf 12416622761) (lf 12416622761)) (node (lf 62129454243913) (lf 9530310670) (lf 62129454243913) (lf 62129454243913)) (node (lf 3326223) (lf 999920070535397468) (lf 3326223) (lf 3326223))) (node (node (lf 52229017165851) (lf 8855464068462118993960) (lf 52229017165851) (lf 52229017165851)) (node (lf 70922862567473) (lf 76974940848136) (lf 70922862567473) (lf 70922862567473)) (node (lf 70926084202545) (lf 8781641052375011262484) (lf 70926084202545) (lf 70926084202545)) (lf 3162443))) (node (node (node (lf 4764917767) (lf 98966247473176) (lf 4764917767) (lf 4764917767)) (node (lf 101716705222793) (lf 806221308240166920) (lf 101716705222793) (lf 101716705222793)) (node (lf 5839151123) (lf 8781641045777941495816) (lf 5839151123) (lf 5839151123)) (node (lf 1153058410315284664) (lf 129753110380576) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 46732801155093) (lf 138550545711156) (lf 46732801155093) (lf 46732801155093)) (node (lf 1080969475564880040) (lf 846775146168942612) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 70925010313297) (lf 8191020979543525720078) (lf 70925010313297) (lf 70925010313297)) (node (lf 70926889525313) (lf 13288407110) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 86871888846994) (lf 9150395794262824747036) (lf 86871888846994) (lf 86871888846994)) (node (lf 855787295844221082) (lf 1112511167039520838) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 108807751488355205353373736) (lf 6493947549655459119124) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3440927)) (node (node (lf 122606352326799) (lf 1135006073687605300) (lf 122606352326799) (lf 122606352326799)) (node (lf 7121298999747529801888) (lf 8781289765007005958152) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 132507192107185) (lf 792718203792261146) (lf 132507192107185) (lf 132507192107185)) (lf 3539291))) (node (node (node (lf 9740205152083657170950) (lf 95668115193886) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 103365905588364) (lf 999897532694511624) (lf 103365905588364) (lf 103365905588364)) (node (lf 12618104422856248672278) (lf 81373255860236) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 70926889361469) (lf 8781541988576371720240) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 7822122132367603810436) (lf 136352327729216) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 103916265447573) (lf 891811142845382682) (lf 103916265447573) (lf 103916265447573)) (node (lf 6913040483) (lf 7674566188674247294990) (lf 6913040483) (lf 6913040483)) (node (lf 9482770506747171700928) (lf 120960238452816) (lf 9482770506747171700928) (lf 9482770506747171700928))) (node (node (lf 33537319477269) (lf 963864888861179934) (lf 33537319477269) (lf 33537319477269)) (node (lf 106115557073053) (lf 1153057308252569680) (lf 106115557073053) (lf 106115557073053)) (node (lf 132507057823917) (lf 8117360107336654782484) (lf 132507057823917) (lf 132507057823917)) (lf 3309867)) (node (node (lf 10625756950164884652056) (lf 1080989266438127716) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 15302557828) (lf 84671522357256) (lf 15302557828) (lf 15302557828)) (node (lf 2023669) (lf 8191291202118238208026) (lf 2023669) (lf 2023669)) (lf 3178861)))) (node (node (node (node (lf 548883) (lf 3424633) (lf 548883) (lf 548883)) (node (lf 1315106070263562244) (lf 9150620987438333214772) (lf 1315106070263562244) (lf 1315106070263562244)) (node (lf 114362699792520) (lf 8707655911099364409352) (lf 114362699792520) (lf 114362699792520)) (node (lf 8389566565) (lf 8781713113267584204826) (lf 8389566565) (lf 8389566565))) (node (node (lf 11543879812) (lf 138549740404776) (lf 11543879812) (lf 11543879812)) (node (lf 855780697969049742) (lf 999897532962947084) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 123709890928797) (lf 8117459182130410602508) (lf 123709890928797) (lf 123709890928797)) (node (lf 70927023726687) (lf 108864268189756) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 18143619751945) (lf 126459138850916) (lf 18143619751945) (lf 18143619751945)) (node (lf 2023575) (lf 1062947929088426016) (lf 2023575) (lf 2023575)) (node (lf 108203214782563847118569510) (lf 8191246159524894654478) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3326217) (lf 130856648556636) (lf 3326217) (lf 3326217))) (node (node (lf 103914654638229) (lf 7084360464600666636328) (lf 103914654638229) (lf 103914654638229)) (node (lf 12953575583) (lf 122057804021854) (lf 12953575583) (lf 12953575583)) (node (lf 13503584177088541540398) (lf 936830093333495828) (lf 13503584177088541540398) (lf 13503584177088541540398)) (lf 3326269))) (node (node (node (lf 1122437) (lf 10603749406) (lf 1122437) (lf 1122437)) (node (lf 2751782921) (lf 8855464099248444571744) (lf 2751782921) (lf 2751782921)) (node (lf 1712209) (lf 936823496263729160) (lf 1712209) (lf 1712209)) (node (lf 974951) (lf 8191246169420499304480) (lf 974951) (lf 974951))) (node (node (lf 5570256915) (lf 126455514972206) (lf 5570256915) (lf 5570256915)) (node (lf 97318524526761) (lf 9529876494) (lf 97318524526761) (lf 97318524526761)) (node (lf 69825364451359) (lf 140746884644876) (lf 69825364451359) (lf 69825364451359)) (node (lf 70927023841401) (lf 8707863105269526151228) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 828750302635262088) (lf 7895918118056491204636) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 12953526425) (lf 12617932860) (lf 12953526425) (lf 12953526425)) (node (lf 57731273269289) (lf 990869990327156750) (lf 57731273269289) (lf 57731273269289)) (node (lf 3195157) (lf 1071977664976060508) (lf 3195157) (lf 3195157))) (node (node (lf 52231030448159) (lf 9150620980841263448104) (lf 52231030448159) (lf 52231030448159)) (node (lf 96718788228421268288241696) (lf 5460875831733246869512) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 62129722695729) (lf 1062930883168501780) (lf 62129722695729) (lf 62129722695729)) (lf 3293515))) (node (node (node (lf 13355786375) (lf 138548666662936) (lf 13355786375) (lf 13355786375)) (node (lf 101166412513416) (lf 806232303356608520) (lf 101166412513416) (lf 101166412513416)) (node (lf 14430134419) (lf 8781650052977196253192) (lf 14430134419) (lf 14430134419)) (node (lf 8389615707) (lf 999887085186564128) (lf 8389615707) (lf 8389615707))) (node (node (lf 83418980840616371454885892) (lf 125356808634426) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 417811) (lf 990873288056397844) (lf 417811) (lf 417811)) (node (lf 141302345490653) (lf 5903651735997144842254) (lf 141302345490653) (lf 141302345490653)) (node (lf 70926084087873) (lf 8191345269503022563398) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 1286173) (lf 9150485866255372320796) (lf 1286173) (lf 1286173)) (node (lf 1548349) (lf 1153030368271532102) (lf 1548349) (lf 1548349)) (node (lf 909419) (lf 8117261028144852451348) (lf 909419) (lf 909419)) (lf 3178789)) (node (node (lf 122606218076303) (lf 1135012670757371968) (lf 122606218076303) (lf 122606218076303)) (node (lf 9445602264933327044768) (lf 7305577260705321746440) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 141303419347153) (lf 8191201130125690634266) (lf 141303419347153) (lf 141303419347153)) (lf 3277149))) (node (node (node (lf 110512261111943) (lf 109961766567966) (lf 110512261111943) (lf 110512261111943)) (node (lf 1062952877965025420) (lf 74774777495560) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1108003719927611542) (lf 7674539165976971395084) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 114852675792889672658288700) (lf 936845486496284720) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 7822230220957885309060) (lf 123158724870216) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1098979476296319124) (lf 990890334647713818) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 15504007331) (lf 8781370833098833657870) (lf 15504007331) (lf 15504007331)) (node (lf 9482761497348356702400) (lf 130855843250256) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 51131384602653) (lf 783720904437121064) (lf 51131384602653) (lf 51131384602653)) (node (lf 9298023808194401697964) (lf 852019) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 131957302001836) (lf 8781442893991406600212) (lf 131957302001836) (lf 131957302001836)) (lf 3211569)) (node (node (lf 106113677910173) (lf 1117019162968784998) (lf 106113677910173) (lf 106113677910173)) (node (lf 12027736550504451858498) (lf 8707556831907562078216) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 2007219) (lf 120956614574106) (lf 2007219) (lf 2007219)) (lf 3309933)))) (node (node (node (node (lf 1204359) (lf 3539321) (lf 1204359) (lf 1204359)) (node (lf 3154452519) (lf 9150666030031676768320) (lf 3154452519) (lf 3154452519)) (node (lf 181426532859970) (lf 8117414143935113560072) (lf 181426532859970) (lf 181426532859970)) (node (lf 16980582645) (lf 8117360113933724549152) (lf 16980582645) (lf 16980582645))) (node (node (lf 148436083138566) (lf 12886310976) (lf 148436083138566) (lf 148436083138566)) (node (lf 8781505959783715618958) (lf 1062947927746248716) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 123160135106716) (lf 8781541968785162420236) (lf 123160135106716) (lf 123160135106716)) (node (lf 141304358985967) (lf 8707755018878469062716) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 10330428900450345598996) (lf 131956831289446) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 3825639465) (lf 936845484885434416) (lf 3825639465) (lf 3825639465)) (node (lf 1108012517094375590) (lf 9445624756539425865742) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3260685) (lf 130856782774366) (lf 3260685) (lf 3260685))) (node (node (lf 121508719763613) (lf 8412580081105698816040) (lf 121508719763613) (lf 121508719763613)) (node (lf 17114325179) (lf 1153043562411065438) (lf 17114325179) (lf 17114325179)) (node (lf 62129856946281) (lf 122055723565076) (lf 62129856946281) (lf 62129856946281)) (lf 3440961))) (node (node (node (lf 1105927) (lf 16912449603) (lf 1105927) (lf 1105927)) (node (lf 7046832169) (lf 8855473108646722584676) (lf 7046832169) (lf 7046832169)) (node (lf 184725470445649) (lf 122054918258696) (lf 184725470445649) (lf 184725470445649)) (node (lf 2023655) (lf 114359947362336) (lf 2023655) (lf 2023655))) (node (node (lf 14161191059) (lf 139649654702126) (lf 14161191059) (lf 14161191059)) (node (lf 132503030849705) (lf 990890333842407438) (lf 132503030849705) (lf 132503030849705)) (node (lf 1144037465621446814) (lf 5682263785514463297550) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 70927023808609) (lf 8117504250012521594950) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 50031738707987) (lf 7379454319987958022172) (lf 50031738707987) (lf 50031738707987)) (node (lf 16711622809) (lf 103366106349628) (lf 16711622809) (lf 16711622809)) (node (lf 66527500738633) (lf 999877189581914126) (lf 66527500738633) (lf 66527500738633)) (node (lf 3375385) (lf 1062971565098729566) (lf 3375385) (lf 3375385))) (node (node (lf 86441664369572064459407374) (lf 900815594529030190) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 141300197744801) (lf 6936615357632695353352) (lf 141300197744801) (lf 141300197744801)) (node (lf 70926084153425) (lf 7674566195271317061658) (lf 70926084153425) (lf 70926084153425)) (lf 3244369))) (node (node (node (lf 7305658333200028598407) (lf 98966515908636) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 19998916654) (lf 936823494652878856) (lf 19998916654) (lf 19998916654)) (node (lf 121510330785941) (lf 1152996279988322312) (lf 121510330785941) (lf 121510330785941)) (node (lf 8255135803) (lf 1071944679627227168) (lf 8255135803) (lf 8255135803))) (node (node (lf 117108525670547) (lf 138550948364346) (lf 117108525670547) (lf 117108525670547)) (node (lf 1466515) (lf 98416223649812) (lf 1466515) (lf 1466515)) (node (lf 141302345474257) (lf 7674539167076483022862) (lf 141302345474257) (lf 141302345474257)) (node (lf 141304359002305) (lf 9445723866517553774662) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 51129505521691) (lf 9371954881531346681884) (lf 51129505521691) (lf 51129505521691)) (node (lf 68723839311925) (lf 13959618640) (lf 68723839311925) (lf 68723839311925)) (node (lf 68727060930667) (lf 7305631310497920057364) (lf 68727060930667) (lf 68727060930667)) (lf 3309861)) (node (node (lf 8191210140627843104910) (lf 1080981569856733270) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 811075) (lf 8191020976244990836744) (lf 811075) (lf 811075)) (node (lf 1153054011731837136) (lf 108861986488346) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 3211615))) (node (node (node (lf 900803497552822404) (lf 136350046027806) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 3288719375) (lf 806222408020246540) (lf 3288719375) (lf 3288719375)) (node (lf 6241869851) (lf 7674566187574735667212) (lf 6241869851) (lf 6241869851)) (node (lf 141304224653533) (lf 11812012080) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 5838725143) (lf 138551887888456) (lf 5838725143) (lf 5838725143)) (node (lf 1564857) (lf 1071955127940530202) (lf 1564857) (lf 1564857)) (node (lf 64328745951333) (lf 8117360104038119899150) (lf 64328745951333) (lf 64328745951333)) (node (lf 3252619) (lf 8707854109065387671632) (lf 3252619) (lf 3252619))) (node (node (lf 51131384569869) (lf 1035922483570327592) (lf 51131384569869) (lf 51131384569869)) (node (lf 9298023808193998979228) (lf 15839158380) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1957999) (lf 8781496937186935144468) (lf 1957999) (lf 1957999)) (lf 3424565)) (node (node (lf 123705863938201) (lf 8412616113201252728878) (lf 123705863938201) (lf 123705863938201)) (node (lf 127007083520135) (lf 7674566185375712411656) (lf 127007083520135) (lf 127007083520135)) (node (lf 2056419) (lf 130852219371546) (lf 2056419) (lf 2056419)) (lf 3285391)))) (node (node (node (node (lf 872488965) (lf 3416479) (lf 872488965) (lf 872488965)) (node (lf 11745435815) (lf 9372062987713613070400) (lf 11745435815) (lf 11745435815)) (node (lf 1712271) (lf 8781496930589865377800) (lf 1712271) (lf 1712271)) (node (lf 16980549861) (lf 103364830920736) (lf 16980549861) (lf 16980549861))) (node (node (lf 96217938911367) (lf 16644407416) (lf 96217938911367) (lf 96217938911367)) (node (lf 62125695688745) (lf 806229005224329230) (lf 62125695688745) (lf 62125695688745)) (node (lf 1826911) (lf 8191291194421656813580) (lf 1826911) (lf 1826911)) (node (lf 141304358756543) (lf 122058407919676) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 88520954912905) (lf 136355548954736) (lf 88520954912905) (lf 88520954912905)) (node (lf 3825541145) (lf 12013928496) (lf 3825541145) (lf 3825541145)) (node (lf 66527500755045) (lf 936826794798612494) (lf 66527500755045) (lf 66527500755045)) (node (lf 3211535) (lf 17180917864) (lf 3211535) (lf 3211535))) (node (node (lf 121508719730829) (lf 8855337967672552390696) (lf 121508719730829) (lf 121508719730829)) (node (lf 1581121) (lf 1071986465699643500) (lf 1581121) (lf 1581121)) (node (lf 70926084202601) (lf 140747421515796) (lf 70926084202601) (lf 70926084202601)) (lf 3211591))) (node (node (node (lf 4764803079) (lf 1080987063388209219) (lf 4764803079) (lf 4764803079)) (node (lf 57727649128457) (lf 9372026979807314968678) (lf 57727649128457) (lf 57727649128457)) (node (lf 132506252353737) (lf 140746616209416) (lf 132506252353737) (lf 132506252353737)) (node (lf 13872528070710259515448) (lf 8707800039481580060704) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 7748434236364146507923) (lf 125356405981236) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 132504104607917) (lf 1071955127135223822) (lf 132504104607917) (lf 132504104607917)) (node (lf 53332690051105) (lf 7305577264003856629774) (lf 53332690051105) (lf 53332690051105)) (node (lf 70927023611969) (lf 8781587036667273412678) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 10404369013426366930962) (lf 7379508363183486566428) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 8254873627) (lf 13289021510) (lf 8254873627) (lf 8254873627)) (node (lf 66528037642281) (lf 1071934784022577166) (lf 66528037642281) (lf 66528037642281)) (lf 3244315)) (node (node (lf 122606352326811) (lf 864790096044884020) (lf 122606352326811) (lf 122606352326811)) (node (lf 106115288670369) (lf 8117206978352254140424) (lf 106115288670369) (lf 106115288670369)) (node (lf 111225898279995991999184944) (lf 7305703371390492999706) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (lf 3359063))) (node (node (node (lf 9740061028098481635332) (lf 131951865233436) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 103915728511117) (lf 12013600776) (lf 103915728511117) (lf 103915728511117)) (node (lf 134705007206549) (lf 78074720927756) (lf 134705007206549) (lf 134705007206549)) (node (lf 2072701) (lf 8117459201921619902512) (lf 2072701) (lf 2072701))) (node (node (lf 117108525703317) (lf 123158187999296) (lf 117108525703317) (lf 117108525703317)) (node (lf 4094074901) (lf 1071955127537877012) (lf 4094074901) (lf 4094074901)) (node (lf 1153045214564942032) (lf 8781343811501069385742) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 141304224686273) (lf 1062958370959196230) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 33537051025421) (lf 9372026939125384740892) (lf 33537051025421) (lf 33537051025421)) (node (lf 103916399665325) (lf 114361222627408) (lf 103916399665325) (lf 103916399665325)) (node (lf 1639378441600868458) (lf 8707583860102396117012) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3162411)) (node (node (lf 18144022470681) (lf 1080987067414872160) (lf 18144022470681) (lf 18144022470681)) (node (lf 15302557896) (lf 6493947543058389352456) (lf 15302557896) (lf 15302557896)) (node (lf 1153054011597390000) (lf 8707755000186771390490) (lf 1153054011597390000) (lf 1153054011597390000)) (lf 3424615))) (node (node (node (lf 900812294652502148) (lf 95668786282536) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 7449600047) (lf 806241099718197260) (lf 7449600047) (lf 7449600047)) (node (lf 1810525) (lf 7305703363693911605260) (lf 1810525) (lf 1810525)) (node (lf 139104127525053) (lf 8191345257408394657840) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 14429659287) (lf 123159664394326) (lf 14429659287) (lf 14429659287)) (node (lf 1564851) (lf 936836688792412192) (lf 1564851) (lf 1564851)) (node (lf 16443613413) (lf 7305757407988951777294) (lf 16443613413) (lf 16443613413)) (node (lf 3326211) (lf 8781650092559614853200) (lf 3326211) (lf 3326211))) (node (node (lf 121506840682651) (lf 6641611585233067819048) (lf 121506840682651) (lf 121506840682651)) (node (lf 8523358271) (lf 15972884590) (lf 8523358271) (lf 8523358271)) (node (lf 69826572574823) (lf 8191246162823429537812) (lf 69826572574823) (lf 69826572574823)) (lf 3473719)) (node (node (lf 1008911880453079196) (lf 9150611976940543574062) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 57729796874311) (lf 8707583853505326350344) (lf 57729796874311) (lf 57729796874311)) (node (lf 1859763) (lf 8707854079378573721626) (lf 1859763) (lf 1859763)) (lf 3457393))))) (node (node (node (node (node (lf 548869) (lf 3252619) (lf 548869) (lf 548869)) (node (lf 160532187643908) (lf 9297996781644673400884) (lf 160532187643908) (lf 160532187643908)) (node (lf 13490512009) (lf 8117360100739585015816) (lf 13490512009) (lf 13490512009)) (node (lf 8121131109) (lf 8781650062872800903194) (lf 8121131109) (lf 8121131109))) (node (node (lf 147336437276676) (lf 126455112319016) (lf 147336437276676) (lf 147336437276676)) (node (lf 105015240155279) (lf 12013633548) (lf 105015240155279) (lf 105015240155279)) (node (lf 12839492372788973043740) (lf 103363488743436) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 9335178535360133824700) (lf 8781650074967428808752) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1253401) (lf 136354475212896) (lf 1253401) (lf 1253401)) (node (lf 2023615) (lf 16577200160) (lf 2023615) (lf 2023615)) (node (lf 61029808136231) (lf 7674737325460087685134) (lf 61029808136231) (lf 61029808136231)) (node (lf 3211529) (lf 122060555403356) (lf 3211529) (lf 3211529))) (node (node (lf 121506572230797) (lf 9297942731852075089960) (lf 121506572230797) (lf 121506572230797)) (node (lf 8523341855) (lf 1071977665580089436) (lf 8523341855) (lf 8523341855)) (node (lf 13503584177088541573222) (lf 114359142055956) (lf 13503584177088541573222) (lf 13503584177088541573222)) (lf 3178813))) (node (node (node (lf 172037) (lf 3441023) (lf 172037) (lf 172037)) (node (lf 15503581351) (lf 9150620998433449492552) (lf 15503581351) (lf 15503581351)) (node (lf 1826959) (lf 114358336749576) (lf 1826959) (lf 1826959)) (node (lf 16443416757) (lf 7674737335355692335136) (lf 16443416757) (lf 16443416757))) (node (node (lf 1812111379) (lf 105564793733166) (lf 1812111379) (lf 1812111379)) (node (lf 1369155862660497448) (lf 1112497969141694478) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 69825498701855) (lf 9396092940) (lf 69825498701855) (lf 69825498701855)) (node (lf 9445881518900173848766) (lf 990895279094595644) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 828750302635278484) (lf 139654889193596) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 12416622745) (lf 1062947930162167856) (lf 12416622745) (lf 12416622745)) (node (lf 62129454243881) (lf 129751902421006) (lf 62129454243881) (lf 62129454243881)) (node (lf 3391763) (lf 8707863122861712195676) (lf 3391763) (lf 3391763))) (node (node (lf 18144022421519) (lf 9150611973642008690728) (lf 18144022421519) (lf 18144022421519)) (node (lf 70922862567457) (lf 8117197971152999383048) (lf 70922862567457) (lf 70922862567457)) (node (lf 62129856716849) (lf 9445723839029763080212) (lf 62129856716849) (lf 62129856716849)) (lf 3195211))) (node (node (node (lf 9597689991) (lf 109961363914776) (lf 9597689991) (lf 9597689991)) (node (lf 828759099802173576) (lf 806222407751811080) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 6107586579) (lf 9445723832432693313544) (lf 6107586579) (lf 6107586579)) (node (lf 136905708437688) (lf 130852622024736) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 83417800140907063963435012) (lf 139650057355316) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1080969475564863656) (lf 891811142442729492) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 53332555735073) (lf 666610817155891214) (lf 53332555735073) (lf 53332555735073)) (node (lf 70926621089889) (lf 129755660517446) (lf 70926621089889) (lf 70926621089889))) (node (node (lf 102265185861787) (lf 8412553052910864777244) (lf 102265185861787) (lf 102265185861787)) (node (lf 1126004373065261234) (lf 108863664488518) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 7449976939) (lf 7305604288900155785236) (lf 7449976939) (lf 7449976939)) (lf 3178785)) (node (node (lf 122608365609119) (lf 1144013272942362676) (lf 122608365609119) (lf 122608365609119)) (node (lf 9445602264933595545776) (lf 5682263782215928414216) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 141303419363537) (lf 8781442897289941483546) (lf 141303419363537) (lf 141303419363537)) (lf 3178845))) (node (node (node (lf 9740205152083657170948) (lf 98966650126366) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 129754989985965) (lf 999873892053663752) (lf 129754989985965) (lf 129754989985965)) (node (lf 12618104419007622332438) (lf 666609717644263436) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 68727329366109) (lf 114361021104176) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 7822230220957885309074) (lf 138551351017536) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 846777897163571348) (lf 936847139119169562) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 13060772241828668530754) (lf 87970459942926) (lf 13060772241828668530754) (lf 13060772241828668530754)) (node (lf 9482770506747171569856) (lf 122059750096976) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 51129505521685) (lf 1008900885134966814) (lf 51129505521685) (lf 51129505521685)) (node (lf 139100905971885) (lf 14765416540) (lf 139100905971885) (lf 139100905971885)) (node (lf 139104396091565) (lf 8191147083631627206676) (lf 139104396091565) (lf 139104396091565)) (lf 3326251)) (node (node (lf 10625756967207516225564) (lf 1117018063457157220) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 1630279) (lf 8117261021547782684680) (lf 1630279) (lf 1630279)) (node (lf 2056437) (lf 936833391868379162) (lf 2056437) (lf 2056437)) (lf 3195245)))) (node (node (node (node (lf 1161964988953313284) (lf 3449251) (lf 1161964988953313284) (lf 1161964988953313284)) (node (lf 160535408967684) (lf 8855446067257749012544) (lf 160535408967684) (lf 160535408967684)) (node (lf 745539) (lf 8781442887394336833544) (lf 745539) (lf 745539)) (node (lf 8389566549) (lf 7305703374689027883040) (lf 8389566549) (lf 8389566549))) (node (node (lf 11544002701) (lf 139649252048936) (lf 11544002701) (lf 11544002701)) (node (lf 1071961176731410598) (lf 98415686778892) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 139103322218653) (lf 8191246158425383026700) (lf 139103322218653) (lf 139103322218653)) (node (lf 69826438225983) (lf 8117459208518689669180) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 31338296188949) (lf 136354743648356) (lf 31338296188949) (lf 31338296188949)) (node (lf 9076653869361316282518) (lf 846775148047990832) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 131407143526567) (lf 891790798524825614) (lf 131407143526567) (lf 131407143526567)) (node (lf 3178765) (lf 140752253354076) (lf 3178765) (lf 3178765))) (node (node (lf 121506840682645) (lf 9297969753449839362088) (lf 121506840682645) (lf 121506840682645)) (node (lf 17114341567) (lf 122053777490014) (lf 17114341567) (lf 17114341567)) (node (lf 17114734831) (lf 8707800032884510294036) (lf 17114734831) (lf 17114734831)) (lf 3350935))) (node (node (node (lf 10000375941) (lf 11274838056) (lf 10000375941) (lf 10000375941)) (node (lf 7046766631) (lf 9150666047623862812768) (lf 7046766631) (lf 7046766631)) (node (lf 1513271053890756680) (lf 8707800026287440527368) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 974935) (lf 891800694129475616) (lf 974935) (lf 974935))) (node (node (lf 82814444134824463330082835) (lf 131953073193006) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 106114751783085) (lf 12013649934) (lf 106114751783085) (lf 106114751783085)) (node (lf 69825364418591) (lf 990868890815528972) (lf 69825364418591) (lf 69825364418591)) (node (lf 70927023841393) (lf 8781650081564498575420) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 1269787) (lf 8264852999531353325596) (lf 1269787) (lf 1269787)) (node (lf 16711688377) (lf 16577429564) (lf 16711688377) (lf 16711688377)) (node (lf 66528037642341) (lf 8707854072781503954958) (lf 66528037642341) (lf 66528037642341)) (node (lf 3227925) (lf 1153042459476688988) (lf 3227925) (lf 3227925))) (node (node (lf 17044242358287) (lf 9298194933431208296488) (lf 17044242358287) (lf 17044242358287)) (node (lf 96718788228421268019740704) (lf 5682236760618164142088) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 70926084186193) (lf 1071938082557460500) (lf 70926084186193) (lf 70926084186193)) (lf 3342667))) (node (node (node (lf 10134610055) (lf 139648178307096) (lf 10134610055) (lf 10134610055)) (node (lf 828759099802173576) (lf 806241099449761800) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 117661972979858) (lf 9445732839631948070920) (lf 117661972979858) (lf 117661972979858)) (node (lf 8389615675) (lf 8707863089876363362336) (lf 8389615675) (lf 8389615675))) (node (node (lf 83418980840616371656237060) (lf 126456320278586) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1482931) (lf 990890334245060628) (lf 1482931) (lf 1482931)) (node (lf 123710025212065) (lf 6493947546356924235790) (lf 123710025212065) (lf 123710025212065)) (node (lf 116061638510497148122693696) (lf 990900776652734534) (lf 116061638510497148122693696) (lf 116061638510497148122693696))) (node (node (lf 18143888236565) (lf 8265105201110486532124) (lf 18143888236565) (lf 18143888236565)) (node (lf 35738222026805) (lf 1153057307581481030) (lf 35738222026805) (lf 35738222026805)) (node (lf 876643) (lf 693635713455046676) (lf 876643) (lf 876643)) (lf 3195173)) (node (node (lf 7010483411371519295630) (lf 1035937877001551944) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 9445602263833815416992) (lf 7674512142180183867400) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 141303419347121) (lf 846761399320805402) (lf 141303419347121) (lf 141303419347121)) (lf 3293533))) (node (node (node (lf 92919001325701) (lf 123155906297886) (lf 92919001325701) (lf 92919001325701)) (node (lf 1433647) (lf 135798813687816) (lf 1433647) (lf 1433647)) (node (lf 1108007568553853078) (lf 84671790792716) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 139105067180253) (lf 8781587024572645507120) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1237015) (lf 126457259802696) (lf 1237015) (lf 1237015)) (node (lf 1098981675319574676) (lf 999897533902471194) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 126459139874978) (lf 7305703364793423233038) (lf 126459139874978) (lf 126459139874978)) (node (lf 3162371) (lf 140751448047696) (lf 3162371) (lf 3162371))) (node (node (lf 33537050976269) (lf 864785697729937448) (lf 33537050976269) (lf 33537050976269)) (node (lf 9298023808194401697948) (lf 1466472) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 138554573168812) (lf 7305757411287486660628) (lf 138554573168812) (lf 138554573168812)) (lf 3244337)) (node (node (lf 106113677910169) (lf 1135033561478299750) (lf 106113677910169) (lf 106113677910169)) (node (lf 12027664485213765386246) (lf 8781343808202534502408) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 2023651) (lf 122056126218266) (lf 2023651) (lf 2023651)) (lf 3342701)))) (node (node (node (node (lf 1335443) (lf 3187075) (lf 1335443) (lf 1335443)) (node (lf 6912548903) (lf 9298239982621621616704) (lf 6912548903) (lf 6912548903)) (node (lf 1712327) (lf 8191201120230085984264) (lf 1712327) (lf 1712327)) (node (lf 16712114405) (lf 8191147090228696973344) (lf 16712114405) (lf 16712114405))) (node (node (lf 148437156880390) (lf 15302230116) (lf 148437156880390) (lf 148437156880390)) (node (lf 1071961176664227982) (lf 1071955127001006092) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 138553499295900) (lf 9445624755439914237964) (lf 138553499295900) (lf 138553499295900)) (node (lf 141304358985951) (lf 8781541995173441486908) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 10330428896601853558792) (lf 136354877866086) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 8120639541) (lf 936847140595564592) (lf 8120639541) (lf 8120639541)) (node (lf 1108016365720617126) (lf 114358739402766) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3293453) (lf 140752387571806) (lf 3293453) (lf 3293453))) (node (node (lf 103914386137229) (lf 8855301938875533361192) (lf 103914386137229) (lf 103914386137229)) (node (lf 12819226783) (lf 129754385449064) (lf 12819226783) (lf 12819226783)) (node (lf 70926084202605) (lf 9932963860) (lf 70926084202605) (lf 70926084202605)) (lf 3522881))) (node (node (node (lf 1006706695) (lf 810740296400142376) (lf 1006706695) (lf 1006706695)) (node (lf 3825541129) (lf 9150621013826612281444) (lf 3825541129) (lf 3825541129)) (node (lf 1513271053890756680) (lf 9127657480) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 2023639) (lf 8117504229121800667168) (lf 2023639) (lf 2023639))) (node (node (lf 10403111059) (lf 102266661453876) (lf 10403111059) (lf 10403111059)) (node (lf 132504104607919) (lf 999897533097164814) (lf 132504104607919) (lf 132504104607919)) (node (lf 1843297) (lf 5903624714399380570126) (lf 1843297) (lf 1843297)) (node (lf 70927023808577) (lf 8191291226307494019142) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 10404224882845128286226) (lf 8855193845887406506012) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1531963) (lf 1071960077420576828) (lf 1531963) (lf 1531963)) (node (lf 66527500738601) (lf 8707863079980758712334) (lf 66527500738601) (lf 66527500738601)) (node (lf 3490073) (lf 1153043558988316766) (lf 3490073) (lf 3490073))) (node (node (lf 88521357615255) (lf 1035923583350390830) (lf 88521357615255) (lf 88521357615255)) (node (lf 106115557105825) (lf 7305550239107557474312) (lf 106115557105825) (lf 106115557105825)) (node (lf 70926084153393) (lf 87971265249306) (lf 70926084153393) (lf 70926084153393)) (lf 3260753))) (node (node (node (lf 1122313) (lf 102265050841116) (lf 1122313) (lf 1122313)) (node (lf 19999309870) (lf 936847137911209992) (lf 19999309870) (lf 19999309870)) (node (lf 14295916693) (lf 8781713103371979554824) (lf 14295916693) (lf 14295916693)) (node (lf 17114833147) (lf 103365904662576) (lf 17114833147) (lf 17114833147))) (node (node (lf 117110136283283) (lf 139650460008506) (lf 117110136283283) (lf 117110136283283)) (node (lf 1482805) (lf 81371847262228) (lf 1482805) (lf 1482805)) (node (lf 123709890896033) (lf 84671925010446) (lf 123709890896033) (lf 123709890896033)) (node (lf 141304224751841) (lf 999907975907491910) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 15944730714125) (lf 9298185919634883772444) (lf 15944730714125) (lf 15944730714125)) (node (lf 11658630518499585720348) (lf 16577593424) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 68726792478821) (lf 7674566191972782178324) (lf 68726792478821) (lf 68726792478821)) (lf 3326245)) (node (node (lf 8191210140627843072142) (lf 1144031964640034902) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 15369674953) (lf 666607518621007880) (lf 15369674953) (lf 15369674953)) (node (lf 1153054011731837104) (lf 8117459189826991996954) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 3318163))) (node (node (node (lf 900812293645844612) (lf 138549069316126) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 7449485359) (lf 806225706555179020) (lf 7449485359) (lf 7449485359)) (node (lf 6376087579) (lf 87970325725196) (lf 6376087579) (lf 6376087579)) (node (lf 141304224653501) (lf 129754184122416) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 10268893331) (lf 139651399532616) (lf 10268893331) (lf 10268893331)) (node (lf 1515687) (lf 1112519960179884058) (lf 1515687) (lf 1515687)) (node (lf 7315726437) (lf 8191147080333092323342) (lf 7315726437) (lf 7315726437)) (node (lf 3260675) (lf 8781641085360360095824) (lf 3260675) (lf 3260675))) (node (node (lf 88521223397525) (lf 1080958479844114472) (lf 88521223397525) (lf 88521223397525)) (node (lf 1564735) (lf 16577822828) (lf 1564735) (lf 1564735)) (node (lf 62129856929895) (lf 7674737328758622568468) (lf 62129856929895) (lf 62129856929895)) (lf 3359031)) (node (node (lf 123708011454617) (lf 8486403089496225153070) (lf 123708011454617) (lf 123708011454617)) (node (lf 127008023044231) (lf 87970057289736) (lf 127008023044231) (lf 127008023044231)) (node (lf 2056403) (lf 140747824168986) (lf 2056403) (lf 2056403)) (lf 3309935)))) (node (node (node (node (lf 1409359877) (lf 3441021) (lf 1409359877) (lf 1409359877)) (node (lf 11342766215) (lf 8486466154184659615816) (lf 11342766215) (lf 11342766215)) (node (lf 1827015) (lf 108860778528776) (lf 1827015) (lf 1827015)) (node (lf 16980549845) (lf 8117414157129253093408) (lf 16980549845) (lf 16980549845))) (node (node (lf 11745353871) (lf 16912842876) (lf 11745353871) (lf 11745353871)) (node (lf 62126769446959) (lf 806232303759261710) (lf 62126769446959) (lf 62126769446959)) (node (lf 53332690034775) (lf 936825695286984716) (lf 53332690034775) (lf 53332690034775)) (node (lf 140204578824383) (lf 12617318460) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 101715094446217) (lf 138554572243056) (lf 101715094446217) (lf 101715094446217)) (node (lf 8120639529) (lf 11812134960) (lf 8120639529) (lf 8120639529)) (node (lf 57731273498697) (lf 8707800029585975410702) (lf 57731273498697) (lf 57731273498697)) (node (lf 3244303) (lf 130857722298476) (lf 3244303) (lf 3244303))) (node (node (lf 8117414157133615939732) (lf 9150485872852442087464) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 35738356260897) (lf 1112519965682810988) (lf 35738356260897) (lf 35738356260897)) (node (lf 62129856913489) (lf 8191345242015231868948) (lf 62129856913489) (lf 62129856913489)) (lf 3227975))) (node (node (node (lf 1543626759) (lf 85772107743256) (lf 1543626759) (lf 1543626759)) (node (lf 57728185999369) (lf 9298276037806919712880) (lf 57728185999369) (lf 57728185999369)) (node (lf 131956429430984) (lf 8191345235418162102280) (lf 131956429430984) (lf 131956429430984)) (node (lf 13872496543863466164280) (lf 120957017227296) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1220629) (lf 126455917625396) (lf 1220629) (lf 1220629)) (node (lf 864788446912544936) (lf 806229005626982420) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 70925010329681) (lf 7674512145478718750734) (lf 70925010329681) (lf 70925010329681)) (node (lf 70926889590897) (lf 9445669823322025230406) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 87421711769747) (lf 7896017197248293535772) (lf 87421711769747) (lf 87421711769747)) (node (lf 94905178124558541550665754) (lf 16577511494) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 62129453998121) (lf 1152999578523205646) (lf 62129453998121) (lf 62129453998121)) (lf 3277083)) (node (node (lf 88521357582479) (lf 1035926881885274164) (lf 88521357582479) (lf 88521357582479)) (node (lf 141300197695665) (lf 8190993954647226564616) (lf 141300197695665) (lf 141300197695665)) (node (lf 111225898279995991730552880) (lf 7674638252865355120666) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3408215))) (node (node (node (lf 9740205143286557491204) (lf 136349911810076) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 130304812916909) (lf 9127780360) (lf 130304812916909) (lf 130304812916909)) (node (lf 16443416725) (lf 639588119879991308) (lf 16443416725) (lf 16443416725)) (node (lf 68727732019293) (lf 8191246178216592326704) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 117110136316053) (lf 125357211287616) (lf 117110136316053) (lf 117110136316053)) (node (lf 7852236853) (lf 806232304564568090) (lf 7852236853) (lf 7852236853)) (node (lf 1013431976714698912) (lf 6493974567954688507918) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 141304224555201) (lf 1071965570348154950) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 51129237069837) (lf 9298275991627431346204) (lf 51129237069837) (lf 51129237069837)) (node (lf 139100906021045) (lf 1062963873282097232) (lf 139100906021045) (lf 139100906021045)) (node (lf 1639378441399517284) (lf 8781370836397368541204) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3195179)) (node (node (lf 35736342749209) (lf 1117015864433901664) (lf 35736342749209) (lf 35736342749209)) (node (lf 14228717700) (lf 6936669400828223897608) (lf 14228717700) (lf 14228717700)) (node (lf 958563) (lf 8781541976481743814682) (lf 958563) (lf 958563)) (lf 3457383))) (node (node (node (lf 1155085) (lf 98967321215016) (lf 1155085) (lf 1155085)) (node (lf 7449468943) (lf 846775145632071692) (lf 7449468943) (lf 7449468943)) (node (lf 68725987057755) (lf 7674638245168773726220) (lf 68725987057755) (lf 68725987057755)) (node (lf 9445872513900345131228) (lf 990888682024828976) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 14429642899) (lf 126458199326806) (lf 14429642899) (lf 14429642899)) (node (lf 1466535) (lf 936847139521822752) (lf 1466535) (lf 1466535)) (node (lf 134156258156770) (lf 103363622961166) (lf 134156258156770) (lf 134156258156770)) (node (lf 3514795) (lf 1062963868517335120) (lf 3514795) (lf 3514795))) (node (node (lf 86322065875085) (lf 6862972514117985091624) (lf 86322065875085) (lf 86322065875085)) (node (lf 4228341807) (lf 16577839214) (lf 4228341807) (lf 4228341807)) (node (lf 62129856897071) (lf 891794097059708948) (lf 62129856897071) (lf 62129856897071)) (lf 3522871)) (node (node (lf 1008911880453079192) (lf 9371972905825460846638) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 44535120453641) (lf 8781370829800298774536) (lf 44535120453641) (lf 44535120453641)) (node (lf 1728691) (lf 8781641055673546145818) (lf 1728691) (lf 1728691)) (lf 3482023))))) (node (node (node (node (node (lf 155655) (lf 3375481) (lf 155655) (lf 155655)) (node (lf 160535408967720) (lf 8486403092794760036404) (lf 160535408967720) (lf 160535408967720)) (node (lf 114912455614601) (lf 8191147077034557440008) (lf 114912455614601) (lf 114912455614601)) (node (lf 8121131093) (lf 1062934181703385114) (lf 8121131093) (lf 8121131093))) (node (node (lf 94568470126724) (lf 131952670539816) (lf 94568470126724) (lf 94568470126724)) (node (lf 131404458762415) (lf 16577036300) (lf 131404458762415) (lf 131404458762415)) (node (lf 12839492374438441811996) (lf 7674737324360576057356) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 9445872510601273245884) (lf 1062946276331290672) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 13745439023113) (lf 138553498501216) (lf 13745439023113) (lf 13745439023113)) (node (lf 1368215) (lf 990890335050367008) (lf 1368215) (lf 1368215)) (node (lf 108203214782563847118798886) (lf 108861181181966) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3227913) (lf 14764802140) (lf 3227913) (lf 3227913))) (node (node (lf 121508719730843) (lf 9371729708147047514152) (lf 121508719730843) (lf 121508719730843)) (node (lf 12953575611) (lf 1153042462899437660) (lf 12953575611) (lf 12953575611)) (node (lf 13503521126143666995246) (lf 8117504222524730900500) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 3195197))) (node (node (node (lf 9463472261) (lf 3473791) (lf 9463472261) (lf 9463472261)) (node (lf 15503515783) (lf 9150666034429723279432) (lf 15503515783) (lf 15503515783)) (node (lf 1958031) (lf 8117504215927661133832) (lf 1958031) (lf 1958031)) (node (lf 991351) (lf 108862389141536) (lf 991351) (lf 991351))) (node (node (lf 5570207763) (lf 123156980039726) (lf 5570207763) (lf 5570207763)) (node (lf 1369155863667154990) (lf 936847138313863182) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 69825364451415) (lf 129751768203276) (lf 69825364451415) (lf 69825364451415)) (node (lf 9408965512754617893054) (lf 8707854098070271393852) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 828746454143238280) (lf 6641530511643681980440) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 16711622837) (lf 1071955129416925232) (lf 16711622837) (lf 16711622837)) (node (lf 66527500755017) (lf 130851414065166) (lf 66527500755017) (lf 66527500755017)) (node (lf 3522835) (lf 8781650099156684619868) (lf 3522835) (lf 3522835))) (node (node (lf 34636831121423) (lf 9371972902526925963304) (lf 34636831121423) (lf 34636831121423)) (node (lf 70922862469153) (lf 8190984947447971807240) (lf 70922862469153) (lf 70922862469153)) (node (lf 70926084186217) (lf 999880488116797460) (lf 70926084186217) (lf 70926084186217)) (lf 3244363))) (node (node (node (lf 10134560903) (lf 123155503644696) (lf 10134560903) (lf 10134560903)) (node (lf 101166882300070) (lf 806225706286743560) (lf 101166882300070) (lf 101166882300070)) (node (lf 14430150867) (lf 999873891047030792) (lf 14430150867) (lf 14430150867)) (node (lf 140754200477880) (lf 990879885931806752) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 83418980732527781374738436) (lf 105565599039546) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 434227) (lf 936847138716516372) (lf 434227) (lf 434227)) (node (lf 70925010214945) (lf 8707529813608332689422) (lf 70925010214945) (lf 70925010214945)) (node (lf 70926621089857) (lf 130855172161606) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 102265051635858) (lf 8265006121918684200988) (lf 102265051635858) (lf 102265051635858)) (node (lf 1126003273486450842) (lf 135802974437446) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 8255283307) (lf 7674539170375017906196) (lf 8255283307) (lf 8255283307)) (lf 3277089)) (node (node (lf 87421577519247) (lf 864793394579767354) (lf 87421577519247) (lf 87421577519247)) (node (lf 9445602264933595545760) (lf 6493920521460625080328) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 141303419363505) (lf 103364428267546) (lf 141303419363505) (lf 141303419363505)) (lf 3195229))) (node (node (node (lf 92919001325703) (lf 102265185058846) (lf 92919001325703) (lf 92919001325703)) (node (lf 129754184654988) (lf 74773770428424) (lf 129754184654988) (lf 129754184654988)) (node (lf 1108007568553951430) (lf 6493947545257412608012) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 68726792364093) (lf 8117504237917893689392) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 7822230218758660702340) (lf 139650862661696) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1098981675520925874) (lf 12013748250) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 15504023779) (lf 720654012684435470) (lf 15504023779) (lf 15504023779)) (node (lf 9482770506746634698944) (lf 13959495760) (lf 9482770506746634698944) (lf 9482770506746634698944))) (node (node (lf 33537319477261) (lf 1144008873956327454) (lf 33537319477261) (lf 33537319477261)) (node (lf 139100905906333) (lf 14899634270) (lf 139100905906333) (lf 139100905906333)) (node (lf 139104127590573) (lf 792714905257377812) (lf 139104127590573) (lf 139104127590573)) (lf 3440943)) (node (node (lf 10625756967207516209176) (lf 1135032461966671972) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 56630687899719) (lf 8191047997842755108872) (lf 56630687899719) (lf 56630687899719)) (node (lf 2007267) (lf 8707800036183045177370) (lf 2007267) (lf 2007267)) (lf 3244397)))) (node (node (node (node (lf 1106053) (lf 3473785) (lf 1106053) (lf 1106053)) (node (lf 1315106070263562244) (lf 9150593972437638709312) (lf 1315106070263562244) (lf 1315106070263562244)) (node (lf 876611) (lf 7305757404690416893960) (lf 876611) (lf 876611)) (node (lf 8389566517) (lf 7674638256163890004000) (lf 8389566517) (lf 8389566517))) (node (node (lf 94568470126724) (lf 11678351406) (lf 94568470126724) (lf 94568470126724)) (node (lf 1071953480082833550) (lf 76973800751116) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 139103053717661) (lf 891789699013197836) (lf 139103053717661) (lf 139103053717661)) (node (lf 115457138711704186634747966) (lf 8191246184813662093372) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 31337759285257) (lf 138553766936676) (lf 31337759285257) (lf 31337759285257)) (node (lf 1515577) (lf 891811144321777712) (lf 1515577) (lf 1515577)) (node (lf 1108016365720846534) (lf 8707754993589701623822) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3195149) (lf 14899019870) (lf 3195149) (lf 3195149))) (node (node (lf 103914654638221) (lf 7084387486198430908456) (lf 103914654638221) (lf 103914654638221)) (node (lf 12819325103) (lf 135804585050206) (lf 12819325103) (lf 12819325103)) (node (lf 1144046262788341934) (lf 8781587009179482718228) (lf 1144046262788341934) (lf 1144046262788341934)) (lf 3375425))) (node (node (node (lf 1155205) (lf 1409091) (lf 1155205) (lf 1155205)) (node (lf 3825606697) (lf 9372026976508780085344) (lf 3825606697) (lf 3825606697)) (node (lf 184724396580936) (lf 8781587002582412951560) (lf 184724396580936) (lf 184724396580936)) (node (lf 2040055) (lf 8707755003485306273824) (lf 2040055) (lf 2040055))) (node (node (lf 10134659219) (lf 136351119769646) (lf 10134659219) (lf 10134659219)) (node (lf 132503030849709) (lf 9530433550) (lf 132503030849709) (lf 132503030849709)) (node (lf 12913153249393756520478) (lf 999876090070286348) (lf 12913153249393756520478) (lf 12913153249393756520478)) (node (lf 70927023841345) (lf 1071960072790016060) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 50029725442067) (lf 9371657643955939688476) (lf 50029725442067) (lf 50029725442067)) (node (lf 12416524441) (lf 990895284127760444) (lf 12416524441) (lf 12416524441)) (node (lf 62129454227529) (lf 8781641049076476379150) (lf 62129454227529) (lf 62129454227529)) (node (lf 3277077) (lf 8781713149551467921500) (lf 3277077) (lf 3277077))) (node (node (lf 52228882915343) (lf 9150666016837537234984) (lf 52228882915343) (lf 52228882915343)) (node (lf 106115691323553) (lf 5903597689503081414664) (lf 106115691323553) (lf 106115691323553)) (node (lf 70926084186161) (lf 8781713109969049321492) (lf 70926084186161) (lf 70926084186161)) (lf 3178833))) (node (node (node (lf 11208351879) (lf 86871887822876) (lf 11208351879) (lf 11208351879)) (node (lf 101166882300040) (lf 846775145363636232) (lf 101166882300040) (lf 101166882300040)) (node (lf 1744981) (lf 1062924286098735112) (lf 1744981) (lf 1744981)) (node (lf 8523833403) (lf 8781650066171335786528) (lf 8523833403) (lf 8523833403))) (node (node (lf 86321931657363) (lf 131953878499386) (lf 86321931657363) (lf 86321931657363)) (node (lf 1532083) (lf 990873289868673044) (lf 1532083) (lf 1532083)) (node (lf 141302345490641) (lf 6936669404126758780942) (lf 141302345490641) (lf 141302345490641)) (node (lf 141304359002361) (lf 8707854103567829532742) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 18143888236557) (lf 9371909845535072895004) (lf 18143888236557) (lf 18143888236557)) (node (lf 68723839311931) (lf 13959299123) (lf 68723839311931) (lf 68723839311931)) (node (lf 1007723) (lf 8707556838504631844884) (lf 1007723) (lf 1007723)) (lf 3227941)) (node (node (lf 8191075032088930599054) (lf 1080980470345105492) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 581699) (lf 81372987424776) (lf 581699) (lf 581699)) (node (lf 132507057660081) (lf 8781496940485470027802) (lf 132507057660081) (lf 132507057660081)) (lf 3342685))) (node (node (node (lf 110512261243017) (lf 126454441230366) (lf 110512261243017) (lf 110512261243017)) (node (lf 3288719399) (lf 1062947927477813256) (lf 3288719399) (lf 3288719399)) (node (lf 6376104027) (lf 693631315408535564) (lf 6376104027) (lf 6376104027)) (node (lf 139105067180221) (lf 120958090969136) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 2080579607) (lf 131954818023496) (lf 2080579607) (lf 2080579607)) (node (lf 93696104730989123072213014) (lf 98416626303002) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1876069) (lf 7674638246268285353998) (lf 1876069) (lf 1876069)) (node (lf 3195139) (lf 8191345275000580702288) (lf 3195139) (lf 3195139))) (node (node (lf 51129237020685) (lf 1008900885806055464) (lf 51129237020685) (lf 51129237020685)) (node (lf 9298023808194401632412) (lf 974952) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 138554371768492) (lf 103364025614356) (lf 138554371768492) (lf 138554371768492)) (lf 3309873)) (node (node (lf 123705863954585) (lf 1117024660526923888) (lf 123705863954585) (lf 123705863954585)) (node (lf 12027736542807803314182) (lf 9445426594857286320136) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 2023635) (lf 10335617050) (lf 2023635) (lf 2023635)) (lf 3162479)))) (node (node (node (node (lf 89070240841860) (lf 3219847) (lf 89070240841860) (lf 89070240841860)) (node (lf 6912598055) (lf 9372026958916594040896) (lf 6912598055) (lf 6912598055)) (node (lf 1827025) (lf 846751503716155400) (lf 1827025) (lf 1827025)) (node (lf 16712114389) (lf 792721502327144480) (lf 16712114389) (lf 16712114389))) (node (node (lf 148437157003279) (lf 15436447846) (lf 148437157003279) (lf 148437157003279)) (node (lf 1450033) (lf 1153019920293822476) (lf 1450033) (lf 1450033)) (node (lf 138553297895580) (lf 114358605185036) (lf 138553297895580) (lf 138553297895580)) (node (lf 141304358887647) (lf 114361826410556) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 84122774184073) (lf 138553901154406) (lf 84122774184073) (lf 84122774184073)) (node (lf 4362543145) (lf 936845487502917680) (lf 4362543145) (lf 4362543145)) (node (lf 9076870067985174806694) (lf 8117504219226196017166) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3326221) (lf 15838576744) (lf 3326221) (lf 3326221))) (node (node (lf 121506572181645) (lf 8412616109902717845544) (lf 121506572181645) (lf 121506572181645)) (node (lf 17114325167) (lf 130853897093224) (lf 17114325167) (lf 17114325167)) (node (lf 62129856946257) (lf 129752305074196) (lf 62129856946257) (lf 62129856946257)) (lf 3547567))) (node (node (node (lf 1543577607) (lf 1080956277062393896) (lf 1543577607) (lf 1543577607)) (node (lf 7046897705) (lf 9150666049822886068324) (lf 7046897705) (lf 7046897705)) (node (lf 15101206729) (lf 129751499767816) (lf 15101206729) (lf 15101206729)) (node (lf 2039929) (lf 8191291205416773091360) (lf 2039929) (lf 2039929))) (node (node (lf 14161207443) (lf 105565196386356) (lf 14161207443) (lf 14161207443)) (node (lf 106114751766697) (lf 98415820996622) (lf 106114751766697) (lf 106114751766697)) (node (lf 53332690051153) (lf 6493920524759159963662) (lf 53332690051153) (lf 53332690051153)) (node (lf 70927023743073) (lf 936857581124190278) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 10404368998033204142098) (lf 9150341751067296202780) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 4094124059) (lf 936857586157355078) (lf 4094124059) (lf 4094124059)) (node (lf 57731139051561) (lf 8781650056275731136526) (lf 57731139051561) (lf 57731139051561)) (node (lf 3162395) (lf 8781713150650979549278) (lf 3162395) (lf 3162395))) (node (node (lf 88521357615247) (lf 1116988376643207214) (lf 88521357615247) (lf 88521357615247)) (node (lf 141300197728433) (lf 7674485120582419595272) (lf 141300197728433) (lf 141300197728433)) (node (lf 62129454063665) (lf 720660609754202138) (lf 62129454063665) (lf 62129454063665)) (lf 3293521))) (node (node (node (lf 22541666164743) (lf 116558702215196) (lf 22541666164743) (lf 22541666164743)) (node (lf 163834346553390) (lf 936823497270362120) (lf 163834346553390) (lf 163834346553390)) (node (lf 16443482325) (lf 7305550241306580729868) (lf 16443482325) (lf 16443482325)) (node (lf 16980598971) (lf 7674737344151785357360) (lf 16980598971) (lf 16980598971))) (node (node (lf 86321931657349) (lf 116561118134336) (lf 86321931657349) (lf 86321931657349)) (node (lf 4094107701) (lf 1062947928283119636) (lf 4094107701) (lf 4094107701)) (node (lf 141302345474209) (lf 693632414920163342) (lf 141302345474209) (lf 141302345474209)) (node (lf 141304224751809) (lf 8707863110767084290118) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 33537051025429) (lf 9150666010240467468316) (lf 33537051025429) (lf 33537051025429)) (node (lf 11658900736126696767516) (lf 990906279244038224) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 13429788193594314408036) (lf 87970862596116) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3424553)) (node (node (lf 8191210140077751713934) (lf 1026943871886327904) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 15369576581) (lf 8707529810309797806088) (lf 15369576581) (lf 15369576581)) (node (lf 1085498367919390896) (lf 8191246166121964421146) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 3342687))) (node (node (node (lf 7379454317793297612932) (lf 139648580960286) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 61026184060943) (lf 806229005090111500) (lf 61026184060943) (lf 61026184060943)) (node (lf 6107586587) (lf 720652913172807692) (lf 6107586587) (lf 6107586587)) (node (lf 141304224522429) (lf 130853695766576) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 10671562903) (lf 131955623329876) (lf 10671562903) (lf 10671562903)) (node (lf 1515671) (lf 891811143248035872) (lf 1515671) (lf 1515671)) (node (lf 7852630117) (lf 792711606722494478) (lf 7852630117) (lf 7852630117)) (node (lf 3293443) (lf 999913473465630800) (lf 3293443) (lf 3293443))) (node (node (lf 88521223397517) (lf 1116987276863143976) (lf 88521223397517) (lf 88521223397517)) (node (lf 4362592315) (lf 15972810803) (lf 4362592315) (lf 4362592315)) (node (lf 69826572574827) (lf 108861583835156) (lf 69826572574827) (lf 69826572574827)) (lf 3408183)) (node (node (lf 864779649745649816) (lf 9150485876150976970798) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 1035945575462789254) (lf 8191075019440519381000) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 2056371) (lf 8191345245313766752282) (lf 2056371) (lf 2056371)) (lf 3342703)))) (node (node (node (node (lf 73733) (lf 3539325) (lf 73733) (lf 73733)) (node (lf 15503532199) (lf 8486529204579442917448) (lf 15503532199) (lf 15503532199)) (node (lf 1958087) (lf 8117459179931387346952) (lf 1958087) (lf 1958087)) (node (lf 16980549813) (lf 8191201133424225517600) (lf 16980549813) (lf 16980549813))) (node (node (lf 95668115988614) (lf 17047060606) (lf 95668115988614) (lf 95668115988614)) (node (lf 62126769446953) (lf 806241099852414990) (lf 62126769446953) (lf 62126769446953)) (node (lf 69825498701915) (lf 8781587004781436207116) (lf 69825498701915) (lf 69825498701915)) (node (lf 9445881521099734106334) (lf 129754989428796) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 101715631349897) (lf 139654083887216) (lf 101715631349897) (lf 101715631349897)) (node (lf 8120639513) (lf 16577331248) (lf 8120639513) (lf 8120639513)) (node (lf 57731273498665) (lf 120955809267726) (lf 57731273498665) (lf 57731273498665)) (node (lf 3260687) (lf 140753327095916) (lf 3260687) (lf 3260687))) (node (node (lf 1302559) (lf 8855446054063609479208) (lf 1302559) (lf 1302559)) (node (lf 35738222010401) (lf 1153052358504087662) (lf 35738222010401) (lf 35738222010401)) (node (lf 62129856913457) (lf 990873288862040084) (lf 62129856913457) (lf 62129856913457)) (lf 3293511))) (node (node (node (lf 2617368583) (lf 86871619387416) (lf 2617368583) (lf 2617368583)) (node (lf 89464347826477860678582280) (lf 9372063014101892137072) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 5839167571) (lf 990866691792273416) (lf 5839167571) (lf 5839167571)) (node (lf 140754200477940) (lf 122056528871456) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 29138736029715) (lf 131953475846196) (lf 29138736029715) (lf 29138736029715)) (node (lf 8855301943827497320616) (lf 806232304161914900) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 53332689952801) (lf 81373390077966) (lf 53332689952801) (lf 53332689952801)) (node (lf 70926889590881) (lf 120959567364166) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 102815008792731) (lf 8412526031313100505116) (lf 102815008792731) (lf 102815008792731)) (node (lf 105016045559963) (lf 990900781685899334) (lf 105016045559963) (lf 105016045559963)) (node (lf 66527500509225) (lf 8781713106670514438158) (lf 66527500509225) (lf 66527500509225)) (lf 3293467)) (node (node (lf 122606352326807) (lf 1080962878159061044) (lf 122606352326807) (lf 122606352326807)) (node (lf 141300197695649) (lf 639585920856735752) (lf 141300197695649) (lf 141300197695649)) (node (lf 141303419363565) (lf 96767358402586) (lf 141303419363565) (lf 141303419363565)) (lf 3424599))) (node (node (node (lf 9740205152082650513412) (lf 138548935098396) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 130304007577741) (lf 990890333439754248) (lf 130304007577741) (lf 130304007577741)) (node (lf 1098999269653364884) (lf 7305577262904345001996) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 70926889492573) (lf 891809490222497840) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 117110136348821) (lf 126456722931776) (lf 117110136348821) (lf 117110136348821)) (node (lf 7852171285) (lf 806241100657721370) (lf 7852171285) (lf 7852171285)) (node (lf 1153045214564941984) (lf 6936696425724523053070) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 141303956119745) (lf 1153030364848783430) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 51131384569883) (lf 9372080982320913285148) (lf 51131384569883) (lf 51131384569883)) (node (lf 139100906021037) (lf 1071971072536854608) (lf 139100906021037) (lf 139100906021037)) (node (lf 1639378441600868452) (lf 7674638249566820237332) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3244331)) (node (node (lf 53328528793625) (lf 1144037462198173792) (lf 53328528793625) (lf 53328528793625)) (node (lf 15302459524) (lf 7305604282303086018568) (lf 15302459524) (lf 15302459524)) (node (lf 811091) (lf 114359544709146) (lf 811091) (lf 811091)) (lf 3228009))) (node (node (node (lf 147336437276676) (lf 102265856147496) (lf 147336437276676) (lf 147336437276676)) (node (lf 91277957943850287122137102) (lf 891811141905858572) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 12839492374438441861204) (lf 96766418878476) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 9445872513900345131196) (lf 8707854091473201627184) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10671546503) (lf 138552827412566) (lf 10671546503) (lf 10671546503)) (node (lf 1466519) (lf 936836691409895456) (lf 1466519) (lf 1466519)) (node (lf 1892455) (lf 8117414147233648443406) (lf 1892455) (lf 1892455)) (node (lf 3547567) (lf 1071971067906293840) (lf 3547567) (lf 3547567))) (node (node (lf 103914386186389) (lf 8412499016312405999656) (lf 103914386186389) (lf 103914386186389)) (node (lf 8523341883) (lf 17181335680) (lf 8523341883) (lf 8523341883)) (node (lf 69826572574767) (lf 8707754996888236507156) (lf 69826572574767) (lf 69826572574767)) (lf 3359035)) (node (node (lf 1008911880453062808) (lf 8855473078959908634670) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 57729259986953) (lf 7305703361494888349704) (lf 57729259986953) (lf 57729259986953)) (node (lf 9224480056518695862450) (lf 9445723842328297963546) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 3359091))))))
set_option maxRecDepth 524288 in
private def p31240 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13608d9061048609047fa804d03ed0eee0db814303f6004c05a83af0776027c140830c8fab1f543fa508988160f7a843c5491fa501367fa83af05620c34026809ea0ff046c83f508587764202841c7050e3601740498105033e07e2840c04700920c3283fc0e3002601c283ec19120711c2e3c6870aa0f71ec483cc70f00fd01ee1fd843080f30ff4218400f80f2003c03d50778cce120a83ac03b20251d3e17785e10e9e1dda839c61b0d0941c60e3830ca0df16ac77f47cd8f9a157282ad06f02ce4152837cc7302b636ca836c7630e7d1df617787970ef940f6373903d0dd11ce640b8738a0d70e8471950698e0a1c3e40b870ea0b3006c82c5067874e3a8a832c1b72041418e333855aa0c3011482fc02900e1417647388db0d66238a82dc23305451f6e40687daa0b308ec7cb48019002178282bc02d02fa02c4074505582a231aa829c0f71fed4146240904f8f8e1ec23f2c7e5102e1ec2395c70500cb205c395406380ca0004031504d86060f0a383c707100a1db2396c8050e59412e052813a8f7f20343df504984360a321a2c2cf06891cde39b88150e89411e022802700e941163dc87498f1a1d22821c3a103c941060c68459093140fe05280c4a07b184c342503b8cae0d1281cc027011126463b5875d902e1d7412a4787902e1e1a4c6c991069a263281bc32b078540d625c8482a0673e543f15031823601ca817c26d04a940b62048ffa8f131fcc3c447178f1a1c5a815c15b01051d1e3f987468eb71d6c40a87688f8f205c3e350278742409a235c63508d540a619b88d2a04f08c415450258c3a19fa811c16b090540860588142a03f0644044501d8036020280dc2a920331dbc3db501785fa17ec2885015832607fa809c01b00bd404605080e2a01f13d4766473d8fe61cf2806c02b00ed402e1198f9ca013400404050078cce05cc2ad8f4d010540162ad87cd8fd61f321d9c3b3077e0c32801c2d305a2005a800cf4d0ab53ffe78284c51c7d3e6e00d823b1f353ff632d855a8edf1f543b7408f8022023a7fdc03108b20f727fcc02102c201fa7fbc07500e60cbc0924ff5837a07041864ff3898a10d27e9c021010a3d342ac47eb8faa1faa07ec0fd08d11a8e31883931fa50d6e31886a285cf0b3c1ad82e686870b3c1a14ff180ba1c6638c88150e053fbe17b82f303ad3fb626684948f5b1eb42094feb81023fa62178fe78e2e1e343dc434387220d0a321c62f0c853f9601a8fe381021c4402f8fad900a1c1a410c62f1f59191e31786468ffb1ff44104fe18e363f7e40b87e49ee718bc7b94fdd8f220b1a7edc3331ee50cf6164833c90471e3c320c82310410cc631783310c813f6623a81af026d3f5e3cc87e29f5704dc7aa870c903f1e74402871c8f2b1e543cb881e8ee720343b9477f90461dfa408c21f0a25202e158828e90130bbc7d5874285c3158c13442c7858e0b8237ec6310caa1a7a08ac6fd02291ff641188068c7b0c74313863c8eb31ff43ac47ff8f261dc6406880a8dfb1bf440842ed859a0bb231ec23f0c7a1d643fe880e83a71dc440441cf839e0c0c0e946ff8dfe1e523eec7fd0fb91c0638087ff0bc13f5627385128f231e443b8c81b0ee13f4e32c86a28eeb1c043ba82ee8eaf20343ab4f6582260bbc7b287328ff71ff43fd47358c460baa37ec6fd0e690d2616783489fa30b3417342eb859a0baa1a4c65906913f3e2a4855a8f77208c3dd42918caa1a82147c28f06020a42397c0f5024d1a1e3f9872e85cb0b3417246838d0e17943414fcd859e195c1a34fcb8c6a03ec22384689f9318bc30a8fa49f8f186c3428fc58be613f27e1c2cf06853efe3178fbe9f830de41d682ef1eca1e3a7d0c62f1f410f36319822309d61442095c5e50bea117a091c12b05ee048a1e4c3cd05e60f227afc413010a3d7c3d14fbf8662185c3224a2f942228bc3638a309f7b0bcc180824a947b284c51e86af147d3eee0c6845909253ee60c88fb7805e02227dac1890fc13ece06d87e1805a022237cc6f90fc13ec618083c49f5f00b40cb80889f5b0cb43234767805e0f7a13fc27f05de1d9c7d5c80d0ef13e9e3178fa69f5300bc0454fa78662191a127c21f0a29092612482f5049d3e9619886449f470ccc3234fa1866619127cfc6150c7d3e760118f9b81023e66152870f102e1daa7cbc3ff1eed3e5640a875a9f2705cc333808309063e4638987cb8fe61f2a7c7c1a11f1b01040494f8b803e08e402f47638df21d8a7c4c11b01c11d4e3ea87529f0f106420d82949f0b3d4412a4f83902e1d727c0c0411eff09dc04a4f7d9eb21d2a7bdc0951ea33d443ae46f380461bca7bcc6670ab93dde01d805e9eeb152c13a82549ee7184c3214f7180ea01cc7b7c32f048d1d3e40d88008de708243a786f30e2202023ccc8150f313db602f8f6b8e9a205c3824f698b3215627b3c5490ab13d9641187749ec7042c0f14f618eb63d7e40a870c9ebb010404a49cd8a0227327adc70d1eb3205438c4f5782320c327aac8150e6d3d4e39c8f51902e1c6a7a7c27d04a93d363f587d50e293d2e3888f49900a1d3a21fc4f50ab1035e21f8462819f033c06b801686930e4c1a44f3f81f611ac20e8f3e9e8f0cac0f881249e8b089428b4f439e8628e429889aa9e87146428f89ae9e83087c2884f3f81f611a279ec311069a0ea279dc4e30a0d) (ReplayFast.packedGroup 6 0x13bc3b3427f86fa09fa8d9c5490ab246c63f58778a35f1df440951ad8a921dda3d1c79d0f45430e05890c320ad46ae2a4877aa353102c7fd51a784ee025a8d2c54904a9468e19a8258a343051c3c68142a33f0614044519d862a18e28cdc27d1eb919660529170872719641c986a087230e440a3519984fa465e7bd8f4e91f723ac47d83e71201465612f808aa32709f486b4809835212ec8af41b3901206ca8c8c4f909f617fa8c7c03b003a0ffc84590e9229146367ab915723171c8c3e7518984fa3d3c7a88f5ca30f007401a91490e063d648ad5053a0a601ca8c2c1a11051436e1e7804103421bbc86d44eb8e7a0032111c22309d608028c1c4051ff5460601484591e7a038c0748623023a3f428bfc22909de1bca8bec30d023a41827b4c5451ed145ee3878ff8a2f311d43bb4f5789763d5a8bbc18122eb02c40a351738e0a1c3c7d54783867a1e0c2f05171834645be23a8136a23f058488f9148a2db152c12a5071839241c28b5c77d0f82118c06b8471090145a639b81e2a2cf11cc0d090dd026d45963be87c0a2c73d4404b5161833e024a8afd15703c645763a3871ea2b706840495159814a031a8abc1a90125455602081a1029e454e0498f5b00fd4546050814888b719e422d8496a29f125c0a3878d87221e32226c44d0bfd453611c8f96a29700d402e51498216017286cc49709de43628a3c4b908fd4516139809486771d8c37b433986720cec3a740bf840a02fc378514384be02328a0c07f0d0e1c4a89fc1af0fbd44ce8998f5ca27b0ca4123513b835e025a89cc0e10c4a038a3f7c41f0fdd44de26b8494a26b14041f551338e3644c63878080a25f188c176512d814a05547ec512b8b9a44a6339856c9e9f152c7a740eb81d60812893c54b0eed44962a5877aa24742dc38c805a889b02cc22640eb85aa0396075801101c944861189013a03a41a4809511da0d2020282cd11d20b1446e88d807ea23f41a403f511da0d2407288dc7111f5a017288cc1af0125445e38691159eb243ca889cf5b1eb9439e01590e6a223161c3f8910f9f063dd2886c04503d207040de910b8fe601c2884c6730ad1441e0118085220b3d847ba47ef809600ac20290e71fb60f7403a84f9048214443f75103a1e6440638d870f010543fe37690faa1fb097c7d450fb8e1a021287cc6eb0dd243de32a86a6a1eb0e4c32c86a6a1e709cc7ae47dd84fa206a177c7dd05dd43c67b08254a1df170c2b550ed8e7a104a7abc46f0901047e08f8f568fdf1fbc1fb4681a0f21e6a30ec61d0d0143ae22780c6a1d31e6438150e7880a012c03950e58ec60952871c7eb0ded43860528159026d437e7ac8092a1bb1cf438f8092a1b71c6c04950d98cb6157286bcf850131435627783dea1a70f74868c62109f9433e012820f019613bc22783e2a19b012c00b50cb8cbe16bc2ad50c989de0822863c54904e6095237dc5490df61eb2862c0e92187038c31183251fa143063d687650df60954019826d013d42e685c8254a17f1f1424050bda10201c2428c28f10a142ee12a90330ab142e63b287aca16f00d47bf50b5878207da859c3c103f942c60ba9020a15f1c3404150ad88e604e2855c4550bfd42a61e085c70585429e0b780210109429601883e2a147156c850c4110905205e0ba8816a13f139c27e509d8d2e1b9a34cc699213704643f950998faa161a84bc04b080a01d2847cf5508e6423c09b50958e4e2092849c46f0eed42467aa84730276423e0058776a11b11cc825508b8a020fba842c3ef20cb161c82fc7d50f3d40ee1d790849f57006c03f4f3f8236417a79ec03108b20f8a79dc4750fbd20a601a8092903700d404a48178162038a40ac081101b000404a4805835e3f64401c007012520062a282770b111fce120824306191fbe2238f3e8fbf00847d547d98c563cea284c62b0a11142e315850a8a0f18ac28344638c5a118a06bc62d01ad18ee313863a8c73189c31c44658c5a1192348c6290d211a3e314868e87e30f3c1f843eb879e0faa1f7c3cf07dd0fb61e783ec8fa30ddc79e479782ea41923c6c2cf207502b63cb80ac8f071e5c3c14727901a1c9a37dc78d0df51e2e3c6878a8ecb1e343b247558f1a1d523a0c78d0e811c8e3c687228ef7205c3bd46ef902e1bba3a6c8170e991f0e40d88008deb206c37a478190361e023d5c7f310511bc640286f08f5320143ef479d900a1e72272c81509c91dde40a87768ddb205437647a7902a1fba3d2c8150fa1178640185e089cb1f6427244798f8611e2209c7a908251e8e3d384128ef71e9420947798f56104a3bbc7a308250bbe3bd82ee8e4f1de417747258eee0bba056c72701591bd639280ac801b1bd400646ef8dde003237dc6fb00191bde37b800c8de31bc400646ed8dda003280bc17701113f6e01583de902318bc7ed444b8c66204207ec44b01f90a4631882909fab18cc7ea4fa38c5e3e8a7cfc62f1f3d3e963178fa4849f18cc127469f8c621a7a1a3c2cf068d1a9e31886a68d4318c435046458c5e191231fc62f0c7d1a9631886a481770b4c05d42e9859a0ba2289c6330a253d163198f448a2f18cc28b450f8c66143a7a0c6331e81144631985108a2b18cc28a420185a20802233c63508cd11a631a846888db18d423645f18be2405a7d5c155014a3eac04247f5848609040dc81b50619)) (q (ReplayFast.packedGroup 6 0x1fa192c0090129037619280dca613185c7d0481f903e422a7d3cfa31f4e003a3ebc7230fad3f660d78fd91ea60262983c473066e04ec8368256a60b025c8e182a6a60705a40415223a44601ea980c2a5062e0a9a97fc17301054bf611882a4a51f00dc94752fb82fa1f8297ad0b704ee4bd20f0c15703420e8408581e0a5f309cc97bd14525eb470c15241e183c2457441452f384e60a92978c4c508653d8e0b28f6286af0e8c1ab42578a96095a969c03b07fa4b4c03c52ef8db607fa976c32505c94a7e085929ea5d7152c2c387f704a94ba6020908a83d3011481c81e9013d424619b854b21214b9e05280650e721e1c06292e5826a07741aa52e3a09e120a970c03d034a024a903d20700b9453600f914ca0cb419495147f78eca1fda96fc4e70a1d4b7638a87631e9d4b6e7a78f61214d0186030872b018943a68748060a5b30b6c4de52d785b6230a96ac03508624b4e8f2805ea5a3009c0454f9780760ffc7cb90e921153fd6022824304823fd404f4f9984ee3e6404143578cc60d5a967c71b0e1e429a80ac3b52029103e0dc81f6881b1034005840f02760cdc966c73f25971d8c12c52c9831e096c043413b866e057c09d52c7830a40e2962c007026d06d605a81b502854b0e19182e4a58305ac82141cb82fe072a95fc0af022e039a94bc54b252d4af691e90a6a57712dc2194ff184fa3fc21f0c02b07c1142633385452001138e10a84e30a114ae60d489caa56f165c21952b58b6e10d2959c549066e1de43b19238a563098404652af87420aa2956c47302a604da955c16b097641de2379076a553059c04252a78b62152421992a58fca1562951c03b07dd3e6e1398f9aa543100c1ee4f919f22021294fc23100c54a7633a8570a3c3132c8f0529b9f22020a13fc27f04b14a6618a863aa52f1a2c2c2529582b62012949c02f07c54a4601a920ba4160172947c0390ee91ed63da842e9fd33fa403f492785b6249a946c5a508614a2e7ca825290af00ac1f1483d907a214c0618856a51306bc41452838c0e18ea7e0c3990d4928960cd808688d711ac20e8468933b189c18f80ef0e4d2666512899d0a4226624e5c035240e017a4e4c0a5004249dc09d49c785b62b024e1c2cf059a4a0a4ddc19306dd26e64dc89cb13860d344e449b99372271c1a889ba93730d3c1a989b881f303dc0eb40dd81ba3f0207ac0f901ea005a943c18d08b200c40744ff1806a3fc404a5285832619dc24c528383260ee433b836c900b3d547ac8804a5031cf43da527f8e1e49f63d88430841f08cc16d820ea4f716fc2b65279a276499438d800320f149de39e871301093f0631282ea92ab19c4310849881af128406b49458532084c7e040998082026249fc955127e0d444a2519d8c12467293ac7710ff11dfe3bf8818944b14ec2928a248a47148c29c853d135549ce59d83fb16a149c600f926f806a017a936c401006a48aa935c3fd186949a6052815724c9499e15391c31eb9499689d92639ea63f62930c5b700f5497e2a28776a4bb16c421950df806a437c386525b82ba11cc09b525982de429c7c8cf910901495e237877aa4ab01041f740ff81fe03dc039525380e601d410d8f6ea4a3009c8ca524f8336493612d808ca4971c5c3fb5001a0020212924c3b50581491e0e281bf0fe549160bd8142a48701041f65241823e442a870c47321c148fe04f8281023d48f67f38432a4770474171c2e301c148e62a48258a46f00ec1f647298216053405280c70e523d648c2523580e601d407b87f2a4671a9434f82f30bca190a31ec2250a21016602c853f0c79088600b900304420c32918c3830d1d095e13a8256a45f11bc3bc51d19f923efc1f04a21804613d48e84997944226744cc851b132d288651085350a52287a510ca250a3e28823ffc6c1063218ec3ff83aaa45b16c403c522b886247e404a503588de40d2914c0230101489e2ce8430a44b13d437951e9879e47a2911d1f91eb9488625b842ca43b00ec845859d2439487e2a086f90f3d48768ef8078a43705a483d91f2a43316ec3fc85df8fb61efc28385df08c50e461c89020a42f070c0fe43bb82f60eea90ac17b092545260168197010d42ae00e914888bb1174855521382fa4082908d20f1fce47ca907c01b241b05a403f520ba3ca10ba904c1912285481e86f8702a347468c0a3520588261f2c23f520382ea06ec8105201838607ea8ffc3c1058947f63f58558a3f713140d091f7085d47e639187b8a3ef1ebc7ac8828a3eb029423986faa1b7029486d51d789ea475a8f9c4c5085d479e8ed91e6a3e316a48f7c54909ea47b62ac82090eab1d543f651eb8b52479a8f4d08b0a8a1e8a8f3c01f229a01ec8f2c70b0f71478e37a8724a23f00ec00d911ea3c319cc24851db8e0a1c0c3a68799041214641f751cf8e2a1c343a9879907de149428c8208a263006c8e7913123b5477e3ce87b2a3b700ec382879b23b547768278486a3b70fbc2929074a3b315248ebc5590fca01ea8eacfdf0ab1474e3f587b7086147462ac8f4d0101473e00d807b239b3f9c04051cb88e61dea8e4c7c108c5471e0108080a38b0a9404b91c39eb21da28e0c4e909ce005c1fb841d01f946fe7ac8f8ca37b1c8c3d641cb83964082861c02f218546ee3118fd0a13342643bc51b9a1da04ea8dbc40b0ecd3dae7b58208a36b) (ReplayFast.packedGroup 6 0x5ec0a240af815e50d2a36c18d09314f660bd93d8a8d705bc32f9000a8d3067c0db8dd11e763ad2a33c23b1f2d41be2cc906ea8c7053c93b9462a8cb0b340735463829e45c2a30c65b1f9d517e2638434a8b7516c80b4257866e095a84cc545213151763d79220a8b700440db8177028551663f2842ca88711bca219220a8af199c2af545584ea152c85c54538a9642622a0c5010a8151460db9244893f127c216544f8436091aa26c7e50abd47a623a91e8a8970544085903f85b640faa1cc54521251cde0a894390e6e4a62a24c10b1b09511e2a2877a871b0e343525445896e10b492b87b0a88746ac3d8544184da163aa1fc4c51cdd50f619b93a4a8770544a1cc337278d50de71e86671c3550d605881d0a86704ec74f543185b60812075c23100c6041407541ab835612c2153c3a1054d4f8e13a93e2a85f12dc5fb542d8a8a156a851c66702d6428a153c275054d45d60be9174a85742ac63154298f664d02a13c4b50859509623a92b2a84708a42a0542188e6497aa0fc7eb0abd50761c58363078546e623a91b8a8373e0c8d25419898a39eaa0bd1f31e1150560cd8264a82710c480cd019054950460ca8086822f00a408b80af01c54e662dc9398a81f05fc0a353f981ee0c32081c117015e040a94cc1a327f1074e0e99298a81b16a42cb8e88a81711cc95954098b5239caa03c5a50b6e3ce2a02c5b71e2d500e3f58f66a80340cc8d253ff897e3ffa9fec4bf08594f862a593e0a7f711d492f53f982a2410a9fbc7eb0a923d9c3b1875304120a6c12a53f588e64fd28a7c5490412415e3aa855c8f171e2c3f64365a0ae05f48a48365229d4fd60a98480a7e74d443e292aaa7e311cc97893efa4be1eba9f6c185092d4fae0c18264a7d3054419b825720da4f1a257c1a308ea12ba9f3c47521da1962802d2ab0cce40129f2cfdf0ed54f8e1d08337054e4a2c3b44781867a1e0439251118a9609d488853e184ea161a9efc3a503c94f760b3816d1aa94f6e1da8372a7b306dc0a253d7850a070404f4be788e611bc5f34c4d896e130c62653d5823641822b8c25d0cf615c29e9c25d26194f460b48f56a79f167421653cd979a2f8432c8c28a79711bc89353c988e611bc6f153c788ea068c09c53c585a60b3c0a353c384a60a6c1025141a282032a9e0c04520614efe25f8432a77b1ec495d53bba47a01fa9dcc0b102914ede45e857b11894ed633d81931fd94ece0aa8134a763045c83053af8d16247a9d6c59b26d14cbe11486f2a55303dc09250919fce4bc24a2c15f2121083e012820e862f0c5c4a251c18bda470287fc02321fd459e0a991668d471bf4351516384fa458a1d5c6c1075544fe23a913e939305544e4521d88024872861d0c3252520062cc8800827711cc09d526b80364aa24ccc3fb24d51ca600e87288a47148c4cc523b805248ea898c3ff226113961e984e4815b0b2c05646f585961bd23ecc5190fb14afe01492be8d230dfc34844e38a3e138a942c4d7250942360ac908c86c30d8499753ab805e0f7207ec63501f94ea68e68430a74f0b249d2c54b04b14e8e34589259246239c3608924a7430ed4162539f8dda1c0c02f539d84fa06a48b1539b82f612529ccc3a7054d4e5e33d937aa72b16642c353938fc615729c8c04b206140ee2bf84b0881f00a4818811b02ea426c81d840ea71f06e41d781faa71b139c7a0538b899a124a9c4c4c308654e1e343800ca70b052c7db5383830240829c0c4051fb54dfe2048fdaa6fb0ff4951537b830e125a9bcc179067e06e40a0509ba6f201cc84d8074a6f30124023811f0fe6003a9bbc1bb26eb05e40a1537384c2022a9b8c195207149662379258a06300a4818481f8082207c7c0536f84ee3e729b6d2f11fce4c0a9b5c5b724454da62808912a6cf09dc932536584ca3ea29b1c7b11f06431a9b0cf490ebd420e01a9082a6bf12dc217535d806a455a380c46f090519ae38088190cd5453e0cb80b1229e484a32cc14d0cb145660a69158a6b74a9403c534d803e4d329acc6170c7d4d5e13a8209054a4d567a4876ca6a7165c2185351879e424a9a7c3ff23d10f6e27783daa69b08e48f8534b806242223dac4810f961ed29a4c02b080a0f729a3c2390802007c96a51f7a3ee47ca9a2c231006a007c9a1d33d00bd4d0625f842ea67f00b4043533d8e063d648a2533b888e119a99cc3fb21154cde1ff908aa66b1514999c5930ab14cc62d4807aa2bf06a48af4fd9814a3f628dcc3370a9646e283bc4b724be1f1483b531d82de05b460946a38d4a1a8c1c6836e8c23184416347d9842e15f43ec46058c0a14d418e8638a35f0dfc98e479581de46ba301cf6123490eae18c8603069e19341d587950cd14cbe1908f738c3e3f42196c6d7065a3dca665ccdf066e332a871c54921c6156294cc60925314cb62bf86b90c9e48c2995c3970d4906fe0df81c522154ca62008f18a1bf437c7d551f5804a47d28b1d1631e9d3d2e7a5820ca64f056c0b68d488fff180c3ff53258cee1252991d17b0f611a463278690a64306a46f65173803600d48b9805ea63f0c8c39a531d8c9e129434853178c324c5a98dc70d1eb2206a98cc2590a963c7298bc3270c894c5619386191fa10d961b28496a627173433a856ca623008c7f5530fa61e33940d18d20a61f06bc0d08e3ea61b19ec2b6530b8046))) (q (q (ReplayFast.packedGroup 6 0x318c63a83fb0b3a0114212809f194e328c9fe87b10f5e019439c87990cb2422c63680070392071c3f98071024a041412e94b3190947f62108427050214546528c890b3a47f28efd509084200ac02280232a42477c04f8425246a167401593a907f2414a91ac19f008a35f47168ed51ff212fc79d870f1bb21ec40e4842f07f248d2a90d50923be31c40158045013e1094011905307f23904a8fc0810e1e1ec49a08f0ea4971f7c0aa84112495542664b95092a3b108475855099c660cac77391df2a115466003908aaa2f093c28a807105ea4aa2a84c02b008a027c82983f91b0a152c28083cf084a008c0b080850e2a1c343a987d50f321ddc89a95170b22166c77283cf21263ba477695091dc5545e2c284a71dc954362778856aa1319cca8651df84da008c8ef51fd8a0247b648982af112d477e8128080893f1c54386870f0faa1ddc3d8849f0b0931c62ce8c70a05f14c41024c778a5e14f4104432b88360caa092c071024a0af2638c3fb27520004229c43123be422a195c545008a0cac11482430482108421284530b2613d463b85590fc61f9c7aa8f951e921ea4817809f20e247b42a08c69191a317c32c8c708a830fec2a051ed8046082263bc45309ea164c19584210486109412082290a8a0114a8b809f20e231dc6358c7318c2321ca848c9a98ef008c8f644538656108412184250482151402284530b2e47f46328c8f079e31dc8389519013d47f62cb854500464ea41fc80811fb61c5427791fcaa330aac159889888a70cac1218425084209042a28551008a327475b8d8b1dee008c1e794731bca41c404f826d08a50cae015804500ea0fe4195859309ea5464a8dd1d32905546664b84f50b26151401185590fda1c5c0428e3302c23612a8bc26d09ea164c2a290ba865700ac022807507f201c4a8b832b0b223b9ca898ca4aa2f15441368453194a54562cb951380464ea2229cc9d0046114a925c0852496161aa88c4f512e107a608f828103d152ce012816305b6031207dc0fb08d948fe1da804527ae06dc91f94b2aa1f0cdc966c54b259a412aa79c04527ae047c14094f2aa1b4f4c2b48e9709de542e16d820caa130f3c9f34f4b82da0b6c7a58084aa0f1f94a41541184b65042110c2850441541601382ff06163fd4155808aaa07164c8025501a0da04d263bccaf18ee4f9c6374ad995b22b5c18654ffa066520a53cca7914ee0c323a8c7390fa612c2343c6870ea153f69e587af279d53ee65794a7196153e6976800e93c30114142809f07160b0a4b8c9e112e214a44f24b9d97362e7418654a58b665292a7bc7af294952560fe81f70ad612d40a58591292952ce0db94b2a9eb4f2c3d754f3808a027c0f682c2a94f152ca5354f18782135c0ff5327a64e05546e3517da76245f2a77d3ff085d0ede12e83b6a9db02740a453b3814a4ecaa75c045013e07b415e54e9a8a206dc0fe84db29d205242f2865721ea3e9437154e98292050c0bc8344876f17341db54798cf651e2a73cf031df2379c2a59472a9cb15142c98fd2a9c70214812cf6122d9114e77e8d8b1c7205842294d878cee51e24a8c1691b0d251e4a389510d5e254a513d23d0101180e24990250929114e30180848657011404f82c3024b03dc195812481c73fbc0fb40b388a602cc0714a238a46289c5118529133504e609c94e188220962956c51924a9496e01a90aa867f06e419f94349007068440192aca023120492d844f202115c60c983b504ba19ec1b98571263e4e82a6fc2db137d015e102800700ae0312203c04b080e40c2a6ec15d1009521e0d094869023131c764432d90220cb40ff4f658fba3c4a22dc31b006a3d92226c45b092e19b422654db8f6253663a68204a71706349c554d783160ed40ff54d58cc640d2a69c1a319a54a7612e929ca9a30e1c161507f805241fa7b2c22b012a024c07783811ec9533e05894cd82ea0382a65c1a125590d761ae80e88adf19ec2b754c983523e32a20c4ff28814f769ee8e96a98b0a0ca62546585a65192a37c19928dd531e0bf9020876f0edc16254c5850e0c32a61cf5d0afa4952a60ce1d1c324d4470f54bf847208223c6d38322ee1e34a3b548f896a10f20efc0810e1e1ec43868f59291e20a40ef842e828f052c0a354bd8f321c32a5dc337247152e633083a506b152de2d6945e8d131a2482e86b50d762412a5ac1b7029152ce0bc81f6a9631e6491b54af82e6056c6f054ad9dee3bc4a55d3cb02e643eaa54c4d70775524e3309492a94f11d485c54a5897a10b257acaf315ea0c32a51c65f292552863e58484a1db11d4876912c94db012c1fb4a6994da29a4186549f8a8a16542ab549d89aa1252903c035240d526e318858ea93311bc23f54978b2a1514a4b507f831a41faa4bc66102da4002a4ac0851fce10b2a49c5952859524626a818d0925523e80e90692295523631786310dd1522e0ff80f703f552262e8947ea90f0cdc85654858a8a165c2ad54838a8a165c2ac5481a1e20202a3fc4d9087951f630180809ebf11cc7af450982e61422a3dc33702b64a2c87d46298c5218ac2c25479830e125234dc69b0dd151de0c08496a8eb055403f52bf8b2e4ea208bc10308ce17a42238117257e062c7e8547382aa45e487d546f884a124ca378496854f1dbc153470189761c02a38c337251551be33b84e0a86b) (ReplayFast.packedGroup 6 0x13bc1148209112e1d2c74b8f95287903ee07d8c750482106c07d8ca5192e12fc1fd8c6d050b152c09e41e983d2377a07dc41b01f60a141708e3307f6129a170c2850482126c1e780c5005211647fd8f3d013a090c037889723760394073814b014236d48dc8e1a850b090407d85010936106c06282e1097e16741fd93cf050a1edc79e809d0df213bca1142e1848203ec20d82e1050b126c210842709ba0a141278344850b03142108045084e4ec4142849b09ba07441a283010a290b86120849b08360f3c062802908b23fec79e809d048601bc44b8e972376059c07380a12372377a04ecf3d008a4ec444b809d050b027c140828522f902760e8838b013a278417082bc81f7390424d841b008a031421084271dce12fc07d83f926821ec43d7870f11f619aa44bc41b112d23ee20d83cf112e4f2c783489788b251ba335c08302ce3a7207dc0291ff601d403984dd049e03ec47d4241883601140628029084a049403a83f903da09046518ca50cd6129c639466b879e325c65084bf29f9090602280c5005202c400b812500ea0fe421383cd084a106c12081ed0cd6140471f84dd1dca4ffc480466b9dee392c011951e8483011421380c5005202c400b83cd084a106c0929061276201d408e822107f207b426e8241068a38cc253c59d079e38f4a7a9220868b14041a28493897e24021a2c3cf1dc6008c0b493cb21f5090672084dd079e3b9c25f94ef114e24043d8858124ae3c1a0f6c45928de1e3209ec3cf027a4f3a0f4cf550f3254648b8413da2f21eba092c241048600a402280b120e2027ca768285002e4084100817f0be60d12062c045024a4f5c06280d7804e035c0f4807081af01149eb95050fe5031620d80c501ae10846bb40d7827a049406281ed01ae108464440d7804a011409293d7084a124c210809f033e06f40db802b2216443408281ef094e375c05281550fbe0214239871101ae3b2a253cf3b1ba5124e0128045024a4f5c140811f0056426c885807107f206f415881f703fa052c25a907b279d07b60128045084a47f42a581ed010a1c543b1825504da1084a34809e83db05b40aa8e97247e10846e840d78e5a031e8758492818b0494015813d018a01149eb909b07f202d42128d85018e3fd403894f301ae364c2ce83cf1b2e35242e6854b22f253dc6cd40d78b3a14041e7854509ea15643f187990f4e497c89a8585094e364a062c045024a4f5c015813d084a109c0628c97018e027c7fa807129e607bca7580d71946329c2e6825d0d4a32ac9768c85097a1a2c16d8a0881af16742a291d6818f167402293d721360fe4280826d0502047c2a5910b00e2161c0de82b10faa07f43db9426818b011409293d70a020f9421380c5013e0a0408f851500e20aac44b40c5804a011409293d721360fe405a8501084a109c0cf81bd221a1fcc8858105023e53cc0f681ef04220a042c882bd0cd624c449f8ded014a05543ef924b010a104438a870d0e221c3c3ea8f550f321cb43d885850c524ecc89a908b018e031421683830592010c06b82d922c924fe79d8df10b9a09742b286a51bea4c9c25e8946926314041e7854509ea1564a7287e302aa1e643d3925f226a16142538dec8cd700941e7866b29ce173412e85650ac63e8c7e192ed1d2e05b416d893f126214d44a1466b89ea539423bc1551bbd04f609e91df00460494212804508ee10846be8ed51bb2152c79d8155033e021404f871504da439223bc02b016904f61e7813d008a04949eb8425084e00ac05a8477013e09b4140811f00e20ac40fb814b0cd6369ca538d4c8cd700941e7866b29c653ea335d4e318dd11de02293d7016a10940cf81bd221a1fcc885811f29e607b40f78281057a3654012854b1e023ccc6578e010aca1f7c24a84731e4504f62108ec3079e11dc2cb813c88ef0f3c022812527ae00ac84d83f9027a11dc04f826d0502047c03882b103fa12d4216941b0f61192e011947288ef049401580b50aa201149eb8425084e067c0de87f32216047ca7981ed0502174c15e86a904d20d2c6ca8545004a3c045c68caf171238040aa87df1fa64004325847708e613dc278866a9e030f3c65294731bdd02d602293d7084a109c0db809f0502047c8858071016a0ac415994e8827b15140928425193a362c77b802328e6379491f8e97292e52b4a548f00824b106c8f6812524a204f42108ec4827b1094210812523da48d427a85930a8a009c02290bb013e04f40388243048241c495453fb804a47c2954c027008a01c411484f50b26151475891f10ab2001401287e31a8a45e46bd50bb84da42ea91ac4211d8547b60929235084a4aa428083e524a247b42ce8ee8a55310942c9850107ca47b67d48027008a109c8f6809f2a2e04f403882b9122547b621382810a2a47b291ac12524a23c5c7208425024a3ea412d8027008a542404f905307f204f403882290486090483895211e1e0f3c91a87b10f5e1ce43a692a927f63532954c0250cb2081416d8dcc827b3edc01392a901ee0bd417981d1258e04f400b82010bf2179c274845f07c5542613682ab208e0fe4a8495218b2e3b9aa84d1a50ec61edc7879235a7fa3b9a092c41b0249409681290a6a3fb108464351df8842323a195c4c7086507263d89226838f108475b4125a3be108464495090656477c65291fd0056)) (q (ReplayFast.packedGroup 6 0x3bc40698ef685630ac418bc5ef079e01346aa8bf315f62bfc01d801d0a963edc0178fa90296097c12d8e3b1d2e0b6c1f48db3084a467c71b8e3508de199c92f90b90df61f8c3a587850146528c102831706b10d1622793aa856317bc026924f1f6e0d140c28e970216007401d83cf056202946ef43a5874a1984a4986cd0f561fa2335c5970b3a313a2f7c5ef0cd61ef43c58c748f7b1e2c1fe87bd0e0a3e0c7d687b30e061e649be878900f11ef601d942a8f170ff400f808127521c5438687630f324df43c4c57d22d91d4601d93368cd719ac71946f5814a43fa346c1a30cb211d43a8412582c60b6c33081248cd717bc00f9449027a3b9a265c4cb09221b9c22886950bfd18d69e787af079e4f2c2128ba68bdf17bc0268ba28bdf127c2f7804d17e917be02689992a2616745ea9323009a26649a084251865129e3ea9296893f0134612449387fa447a1f4c0a5066e1bc43af93a4873f1d8ca1e43458296493c0c28e9717c20b6c0528337274a1d7c3b0872d0e7a1e2497294b28357110c37a87bd0e4a118c34684bb08de06aa184c473066e1eb43b293a485634e1ca5941ed803e07b2069c66701a50a062a287eb0ea61d8c2ae820d06a24e92110c03b269d07b611c8f96838f197ca4f41bd8a02164c1ff823909ea487c951416784b6060c046413d87fe00ec11c90e921150496a5c878b0abd047e333848681a74f2c3e28700816b15142c3941b0fe102761cf9094809b013404e842716f9027602680b5150e01342108b3d009a10945b4809d009a011420d8b5501a60fec2ce8501079e00ac2f785ed06120c2c10080170a964bac24f826d013e06dc57480bb027a40ac08d84b529ae2cb2069cb710099027605a804d013a2a1a05ac02b008a01342f785ed0bc60c2418592511f6e13f41009293002e034c22f92c70175027604e804d084202d45a38af90b3a04742128b42823b008c063d1cd277d02d604e80b518e201342128b8e816b0274022804d005617b41848201002e02845828023079e18cc31a80810e2a1c3438787630dda1ec48b69341277e15f41f488fc813b106c5aa804d808a0314026809d084e1084763404d813a109c2128f13084e027420d80b5009a031c7758e45084e12fc6548f1924a2047a063c425013a109c789811d018e106c05a8427009a02740118e451be63c6425f814f07f63fa208ec0c7008a106c05a8427084a0134015809d0162049483093b100ea041408e83f9044207b404f819f1c8a3c2c25f94ef02d2035e82281e2818f106c06340b5813a02d40b381bd008a4f5c06b41bd884e32a20b3c09d068a031c05a8427013a32a47228f1924a212fc08fc3fb050a3c72063c09d02cd02d604e8427038e3664010804527ae00ac84d83f9016a109c212809d02ce0ac47028155010a1c5438687110ea61d8c7aa872d018e027c136828128f6469408f8ead1e6e01c41da825d292a08a486440c7814a01149eb8425084e067c88681bd21c2442c793810503de031a158c09d005601149eb80b502ce008484d83f9084e0f3c24980a502aa11d479d8085033e1c54389809f21821d4c3e582810a92047c038822905560ac410481f703fa13bc25a83e3292a113c24584811e5d124e2138df2838f02740e38345884e0b862128f12838f008c04e8427038e36b46c78d5d07f647349a041c7813a071c2138e44850b152427a85a9254a10b20e3c42702ce3fe438787b126820fec78c4167884e3baa04ec09d022f0114062c02b2005027602280c5084200a4212804d013a3ebc928841b2822045c7db80fb029605f41fc8167038e3b2c76b82419bae3a3c0f4c473081a4aca0e3c1c71db63b3c7498ddb0b3a0a1491041c7838e36c47148e1908ea103483b41c78b2e4ff43d887c71fbe520c2779293089e3d5c80741679c4a3ad47598eb9038e3a5c2a29502822f031404e841b24a23ebc0268425008a3edc9b8814b02fa03ec1fc811702ce3ffc0f482411e663c9475593cf050b25143d74241879e165c21687b10f5e3f7ca10948309ea3c8a0f4ce011c064f3c27a950682cf011407d83f91f5e059c2538e4082cf011407d83f924a23ebc9ff816708ea07a41428f1683d30f3c2cb93ef27f9059e7db817d24a237c402280fb07f23edc0be814b1f5e165c9fe87b10f8e3f7ca4184ef2526113c7ab8dea822f0f3c74b81171df2378ca058eee822f3a5c1e781171b66509471d41179dce07a477484f50a961f8c99940fb9f6e00a403980db27550276062804d01f610942108ec1018a013407d84211912031402680fb0842045c04e8e270842374c25f8023028d0276062804d01f6106c08b84211c4a37440d180c5009a03ec20d8023084238946e8814f0a960274759908f21f5051e23a81a3029e518c03f800b0e1a1c3c3d291790f6212c42bb93be822f031402684250052108402284270162106c00b83cd024a41849d88075020a04741fc822103da027c26e819f1d62389c9ff849329de229c3dc85830e9224240f190f5028d01362128029084201149eb93d5009a1fcc121910d022d03ee21280fb1946109407d8e3f018a109412080fb1e1e0b841fd92270f621ebc38787992116000403f814f02d2059c6fb88971b950b862128241083603ec6f1814f083603ec21280230482378c1e7854b013a3d7c777409d883603142128f3d013a) (q (ReplayFast.packedGroup 6 0x2b0a3e0cb1b0c522d94399935f0f621c3c02687c1108a29bc9818a43112f00b48ca48458e1e11bc02691ab000a4bec0408a428f832c6c3148b650e6648443e092fb0fe710ac53f80d30fcf109c54a47c185a20b4c0288017005a2a123decb3b00a200c400b47bb809a296a3d5c2cd07fa1eac562810b1f52210c12d82db16511eae16882d300a21e9e01780168f17108453f475d9ff2483c5234733809a296c366c3fd0c6b108459d4629809a0b3c1699177278a05240c2819f150a2b240a584bf004201fc389874703c6042c52d45ef89ba23aa2f0c10b1089141616882d32199140e0c293c4893f0b4416980292199118e1a68fdd0fa1061e0c393c486b3232445c834d11b50c6e09480e0862f098404342df814a459a0e5cb790b4a2c6a063c04306b20b7c21080c71912165c2a2804d0636127c60f8169200e4bc460787b10f5e072c3878bdf062e01fa18dc5970636118c75f411da4523d34a4140c788420b7c1ac80431912165c02680c7023a3082063c5970636006c23180c71d9513962008f06893f165c7fd8f3d07f213bca8d44639ff60fe411b444181620d04a07411f82d6047a1acc043009a108460e804308420b7c6448d770b2e3fe438787b108621004761431ba122483a18bc00528410c2611c80628227044c77242df992e151477382818b262882089c4bb1dc5010e0898043005a4654a088faf01a60f3c97d82811c46392418b8db88503044c02192fb005a50447d780d3079e0f9402685450502165c16f830903921562184c7e3284236d216fcfaf1c790a0671a8e97281636ca089c04d01a62fd40698043017a0a0408980d31c650b6627782de8503034c63a411380360ff401d83cf1fc602049d4870d0e221c3c3cc8fad0f624df491b805d085e15d4078831b0eee044c220849d0e661eec231423780364afa069c043079e013406982371f5e00b4a0892fb05020f3c6188c1128162f8a140c02d232a01342a58faf1882504460c92fb06122faa11bc0d3009a08dc4cc849e846f034c021804d06b208dc1408c71035630fa11bc04d175208dc16c8ba488f31ec4221c70f24510d66069849e85b3131431a41ab8046486a069c0d3008600b48ca94111f5e013497d81ab05b20ff4a0b87b10f5e3e0c1ac8e9f128a37c21accea7287a37ea16cc3e50a8a072416c41ab9d2e4bec7d783cf0356379c77983178a960c220d5ce9725f606ac1e7940b1bbd06ae7d78ee281a7010c06983fd0356484490e82371e0d06ae06983fd0076010c05e8237003e07b45478cad23e61ec43d787b30f321e947d6937d246e017c02e8505046a06aa16fc54b05b3165c9ad428187ca46a211bc3e5009a46a2069c03b00860f3c2a580d3192e006c11b822d03da3bc404081690e2a1c3487f87630eee02849d28473066a503c6f242379d2e49ac38687990ea23b9a116c1990cf6116424b40d38086034c64b822d03da3bf2116c01b0a9600ec1e780810e2a1c343f587630eee08b411b816908e600ec1e793a521fe0cd4050940f1bbd08de9d286ed066a0284099940f1bc108b60cc845921b23cf2069c0431d2e325c77480bd24d61c543b193a701a60fe400d803121aa0a02069d26b0e223eb438687990e2a1d8c00d803b079e48dc1f7907500ba45b49d2862d0a0a08d408486ed04f60cdc22191e2814700b4a084043809a17bc02180a301a643f45fd40d38146010c2f780d321fa356a069c5ef01a6010c0518fa9003e0ff401d83cf04be096c711854b07d236e42128e4d1f6e061472484b708de495c85c879b0f624df42be842c8147010c0268bf501a6010c05185ee839313bc8db40a39aae3ea412d80a307fa165c2a283e51f6e052c21281c929823874a2e8e1e8393007c1e782db039213bc949844f1c7a199ca4287e30fd24f2c3e58fff090d0726a4180ad8eaa0832051cfb704b6061470d801f00760f3c1f48db48087034c2f7804d0086028c0e483fb015a0b620e4d0fd189d02b61e7804d1f6e00bc7d4814b04be096c627866b0a9602b45f5919f084a3104a228c48815b306416d8025066e4b9c0e440a383da028c87e8daa8087034c2f7804d015a010c5ea8fb71f520fec27a828504b6520c2628bc90fc62f447ca8185274a0cdc5e24043809a17bc06980ad00860f947d4825b08160c5a021c999249e3edc23d80250b2e15141e7814b030a0d64281850109ea47c49759483046e08b413d87e30fce3e543cc87a70eee13947a493a5274e422c89a8629041a194c02184410efa0b7c19c84788a07009460b8be905b60cdc97387b126a50d6625f93e7050a2fa2056c5970a8a0f3c01d83fd00f204f490e87b10f5e1ecc5688ad51f0644943cc8fad003e48e49be923700ba1bbc9ad86530a0611040848133015a13dc2f042d9a1fa2f5a0d5c109079e44943778473059606aa051c3fd00760f3c00e90ab0e0a1c0c7d6874d0f321ecc9be92370c5614142a5875d0dde15f413d82cb014e028c21a84bf08c61f043be82d9046a081218bc3cf009a1d9c277842529061f8c3f38f49004a083416d8c1327963052158c25b1f5104f601d807923ca42aa069c5ef009a034c5e68d8b037a43f46c640d3862e17bc02682b101a630ac613854b1f52097c12d8c2d1d2e164c21290051851034e15883170bde0f3c00e810b1f6e3ea40a5825f04b63a5c212813d1dfa) (ReplayFast.packedGroup 6 0x51c2d887a7008a00cc42084ef03561d9c13983f9245521069fb8721228a2ab218dc7a7001a01143bd89311f5209840a388fd157e2c2c57b8a9d004a43cc9fb8720801b24c4006831b10822c1a18dc147052e24c400682f105fa091418d8a5f1083066c7db431b828e0bfc1788931063604841188fb71082066c0858acc905b042c420413d87fa04f2006c93106360bc417e8147052e09147d482610f4e0bec0068a4b161608c400f85b125a62bdc028828b128e2a7218dc02f05e20bfc16682d3032a0c6a006c00d1f6d1cce2d892d2801b0bfc1788121028e0bf414b824512623ea43d3803305f6060c1b187331492291c012800d03bb08cc534400d814a2204416884103ba003439e90e08e6708c43998840932b00744c9c5b704764b4a4b0c3fd215524c64988147052e4d924a1c2cf059a24fe45b88c706a22392498c14716020a5c17d82f107860bf4498893f149e0914118894315420a2c4a3c27310f5250e00f82310f4e014459492d30b6e2cca49fc7a70ef601145948aa112022cca498c1470742051c14b82fd05f60bc417f8931048a2204119823114d124c63d3829705fa0bec17882cd008a0a2c12389311102080c45b4931914a09cc55b85b7046626544b6856313252406139936a91fb13bc3b387a7028e17ec2f582fd05e21dec0358b090a26191411988679112146c442486586a248e2415cf490409078e19d9238815b02b42ae41ab89ea2ada0a3cb1b028e2c040d581e28f4f00bc80141e383c62ab23a2c01b080216a49d441e383c61d140a78083105606843868f590f4e024a415c7450342078c0a790df14b51d160f1874500822b9c16782d3278a052c041870d1eb221123a2cae70e8a078c9e2814b14b60b3c169882b21bd1d160f18745109f1c3491447459eb20b3c16987a70126067c3a2804b01891e9e01980c48e8b052457141e3950a1d1416882d303c6213c01987a6909f3d6416782d3108b024c415c19f0291078e0f18ae68e8b1d1454281e315ce4f140be87af10560fe48f98b64905717ac2fe845f27551efe012950a8f57096c0ce4745950a078c2818ae683c71eac54282fb05fe04b40e6874503c51dee01385048e8b053405e81a1025a213c158819c8e53461c394834587f20d120f1cb73034217dc2f582d1059e0b3416981e3004e20ac4338865002e00cc049871b1eb21ebc2a98acd28221a144228b2e8aa71f1c262815308e64bc43bd85530905078e0f18acd11f6291a0f1c1a1005a23f452f84c502a611cc3df87450f8a078c2408105089e519247ecb6511f706844148f590f5e1c6c3e38035098a054c239916725e2120c00585530ef521161a888748f570bec17f812d039a2a1492787aa8fe7009486d47ab908a0684167886683572c040a38b1b0f5606ac54287f3155922e6018886188b251923f9c14f05f60bfc09681cd03421fcc12e80830e1a3d647aa8093000e04d4422c33716551fce0d088608f7f3d647aa8802893f19d41b541ab828e2c043d581ab05f60bfc16782d315ce05240cf81d508462a147fc870d1eb22ab404b827d16f106ae16781ab093e45dc573449f859e0b4c53a8a99157a4f140a58149033e020c3868f591f1a025c562827d083e2b6a0d5c1ab155a2b2424f865114b5127e21587bf093e49cc54647bf8f7e03123e0d1bf0e191efe5b293030e1a3d645738033059e1f020d5c7bf0fe62acc0d58a728fe71fcc0d58b648fe70b3c5218a7714ea2a248f980c50f5e00cc7ac87c18f7a024a3dfc7c116ca0b3c8fb92110f7d1f06559921114e51efe53b8a750f7b067c9dc47ab828e2c043d58b1a8f770cdc4b047aba4a2296c328925114b62ab417e82ff24a200bc80180530066097c04687ab1052461404a819f0f763eb43d991f30f7a061413e841f15e51ef616782d302922baa3ddc02f200600cc12f808d21562b240be8ae68f5700bc80180330e3a3d647d687af215647cc5b2819715911e2e33392d6828f051c580475d829605549e28adc8e67042c564465188022db2073c031059a0b4c00d92110ca2039c07481050296446a328c45916c9119627e83e2828f2c6c0a3842708c918a616782cd1492293c257c2db066e22d2232c465084a2e42232c4210856034c2128b40828f2c6c21582fb05fe126c31481d10e66051c2138421095e3ebc23281a315e6034c57144af9706034c59f446588421d7402682f105fe048441f810b0f15051e026842b05a20b4c5738147084e1d743dd80510032005a0a3ca8508ea068c25f801b028e518c0a7800b015602a47d5870d0e261c3c7aa87a522f21d1c3d893c7095e12c432881e526824efc1bb86b90d1e0ff441287bf08c91cce16882d30e661eac3de47bb897e29c40a38a428f5710ac23787330f56013452d83e507fa48443f947ab805a109c210919528221eac5718b4903d22ca23d5c2fd05f60bc417f83cf01a62e6c59a92b315e91d760268a7101a62942399c04d14b6013417f82f1024210ac39987ab084e10849af87b10f661ce47d6875d0f172b6c0698ac48ebb42ac32c803b15c51cce026875d0f621ccc9a0475d85fa0bec17882ff0e1e1ce43ae8a790cb229d2314cb1b009a18a45b2873326be1ec43d9870f1f5a1f043ae87bb108a29d4855803b0f1521163dd90fd0f8e00bc17e82fb05e20bfc7db9003030600cc8558ad92556))))) (q (q (q (ReplayFast.packedGroup 6 0x3120a3c0190bf617ac17e82f11fb613bc0a383690046110c282851311da191447885212751110e215927300964cbc03a41479fb6003417e82f1048e051c0e182330b6e2a1404583ef8ac6221a0e1ca7b20724dcc7da81770c1d051e01180810e2a1d4c58d80231fb613bc0a0c2330411039e0738aad00320b441698117002e00cc0288b730282296c0e181472025070e2008a8682830bc408b82fd048a0b44169801700a200cc00682cd07de290c53f8a7b07fa007c11883cf00be21f438287031f5a1e643d983ed08c2050453a928715124d7c969842f251a2a2c2dc84b5152a070c2598697152d050616d8a7d0282110c53b43ef85e20bf4122800d059e0b34a2d93731f6a183c3148231095e21f443f83ef165112be1e783fd095d18a63148a468c1f2c34560832b15bd12be00f82cf059a21f443f805f0e0a0fbc5618ae10887029437743ef85b60cdc55e42bf88be4a4a073c01901ce0afc5b94369a1fa2a1215fd0fd150a0b44169801700a200cc026802301021c447d6842706d20afc1fd8a8686d329441b58b44857f008c040870f0f621c447d6870d0f321c543b183ef15420afc8a6908b14e10afe3c48b9681cf006455c90fd14e60b44169802301021c443878fad0f62005c01980e700962adc55183fb239e01ea073ca4500660dac55b401981ce0064556429d846221ea0e5c3b506d1006601581cb08860a745378035003202043888fad06d62e5214ec02b00320a74136827304fa0afa24fc25d24910afe15f8b23149a100411c8fe4857f0bf4178824b001a09741da82bf0b22170c5389347172d0a76015801905fa0bec17882ff093e020498d829d1499127e0158019001a0b3c166825d076a0da40a5807f0e1a3d6440d8a5a888700bc54241cb805e2a140738aad003202043888fad039600d45b6836b88023e2a0e5c031005600bc00c82fd05f60bc417f8a43148e293c16d80810e2a1d4c7a5820514d214dc29893a881cf00ac0738a6f005600bc521800d003200c452381cb149a48a438a87631eea109c538429d94f229a20a0c2cf05a606dc0bc81408397109c5388425053a152c5318a490c5251cc12e882e81cf00c45648b73005e039c01587e7001a0dac0e543cb9eea09d41b6c75b05490dae2b982fb05e20bf414e8a77065629f412e8245051a29ec118827510f50cae16782cd095d0a7616782d32969072e21285f70ae60bec3538a8b059e0b3414e8891113e29ec16d868b14fa2a5c1da849e828f08c458d40e78d9a039a090c4b724b1039e2138421167600649d480810e1a1e6438a876326fa1e245bc400d85fa0bec17882ff028e0a5c0e5800d06562c2c08b8a6f01ce400c018824515b20484118882c81cf072c195800d022e29bc5858931006601445a483fd223e039c56b436384ce2262195c147126248a438787b106560d8c9168a5a86c718d4006432b822e003214ec29705fa0bc4118824510f10036556814704e6003214dc7b10f5e1c3c7ac8814801b00340a3829703960bf417d828b04ce223a0e5c147059a0dac0e5829b08861c543b7829d053e0a94456888f1142158c10188a8853f09d4525429d8396110c38787b116024efc38a87630536051c2128b9122da09d45c8429b884e051c2a8889306960dac0e5829b0d5219d42df829d0ae624c458082cf059a233c45f88ad123a193430786692452206438786410f6248c49df891f0d2e2ad214ec27311590a6e14d81cb160224c40a3829705f60bc41e582cf059a224c33d836d0296020c38787b1277e0a742118b92853b24c4041870f0f62072c1958b0085372c040e584430e1e1ec421992f1098e2e1a0e5c1470b7216dc5cc81470b6e24c44498b010536061c0e5842708462adc5778b8b04e6053c93c41cb828e0a5c0e5429b96022a3c54c84c5028e0a5c1b582fd05e20a6c14e829f048e21ea036c06d00ce005a14dc89306d6051c14b85510b7216dc33a86df06c60bf417888a50536091c44043638cea16441b1856c8dbf0d2c16782cd06da217c42a885310b2183c32686df0cd2217440e877123392a660a385b717012a3e0a385b712622c040b48b80888748a4498436b91262c04006814704da2a641b5867b151e4e643b787b708864bc45444443828e2c041368a8f2732110c3b54a8f91260dac33d867515322c040068a9726da2e1a1b5c2fd028e0a5c17d828d04da003454785bf06d62a5c53c8b9886d72a3c44982cf059a051c14b82fb05e20bf414685bf07960dac2b1836d02962a641368b01001a131c9cc876b0ede1c3c3db8083086a2a3420083fb14864e0453f4a8f926248a454c82fd028e0a5c17d828b04da1c54387876f0ea61ec41528aa115760144801801904662a3a55dc23316892a861f2807b150e10c254ed0f126052a660a385b716d92a3e17e82fb05e20bfc062856914d213bc1188208950f0bf417d82f105fe2d141fe811714d129e62db900a94bf470c1504893828e0a5c00682631125292e1398aba941300d48a248939656051c580829705f60bc41e183a1112524c60068a849083011480147f3804e4dca18dc04121ad0036498800d26e224c43d3800d008a28243bd8fa904c2051c019831b0fe621040128a99157a152413981a121ad1fce17e82fb05e20bfc56c8b4915721fcc5784a0983064f124f0c273228a23f67a891a49083) (ReplayFast.packedGroup 6 0x366016808b055e22c404482b91116084c14b88f300b30364461860900b2212c7d983dc81b3037c06c88f91096181c02c49d1832a27424e5c1af13952b062a58ac095af007c56b4b9b8eb61fb2560c59f15812e4e1048b918eaa3d9a5c6ca0f23e51a0600d868124a92e26018919107bd2e1e0208a1896bb44b47a99288967f13bc566d507256d277e01d8acc93ab01048fa49d184c24cfa285c5bd0a161f6c3fc477fa4ea16f2334c62b042a08fc3ba801f04aa4a3c054833a867b1934334877f0679259e1918f7292cb0e5c87b496392c627444b284ad13bd258e4ea89630942259a4eac4a3094a275256ac04b080a00ac87380751f964e345364a19a68247e48ab470b879e00ec1fe939e80f328646428ad500f21e843858b3f15aa1c748794a1987fa40743868b8914312b561fe8fad15aa2d7203cc03b07fa0fb49be871d0f663d747c68079085e15f45c34b5d87fa00ec3ce83ed16ba321480e8b8987fa1c343878f590f62270c7c6842f170f3a842518b8388463a6a5aecfad167f00ec1e78e55005e2cfc70d901f1f6a43f474c8d6f1f6e3a7c0bb91f51b8d2cfe1fe842b00760f9402a90ab1ade46a474c91f723f6067c9098dc6966b455c8fc93be965f007c1188f76965700ac202804b00ed2ca61188233182d2b860d18ae081a707640694b0b879e45e2583c5b120dd2c162d8940695ff16c4a064afd83d6507257dc1d927fd2be62d4926c87570ddc1d54af582fa430a579c3cf2249051e0c78146872302c41c8475d82c21d72081c5cd2539011e023810295e3003457e4aeb80322d7219cc2c906712ba60b192e680c3007403047a38a961e8c3a844a78ea21404253879e95af43cc7be8ad695cf02940ac926494eb113c85f4817805629d20f7c03108b24e0c7dd81ef102d1f7e1fe847528ea1f7c38684a329612b8e7ac87770012455a570c659097e0534085916895bb0f3c92f4adb8002451256cc2330795283e3d88a0f0f5d2b5e2b5823107f246d41044ad5846249c2569c43123ca452a23ec7b108fa4ada0efc01b03bd2b4600f8f6b24dd1cce1188732959b0ff49054ac58a8a46c47b441f39f6a40e4968937f0c421024015807303e62afc22f8ac38bf213f21e5c59f07952b06280827520c92afe21e85630ecd2af613b900a954309dc8894a998bf2179c22f4a979f3e4d648524a9588b200c49504a8f83ea003a545c11b031607da520d2e920be28f62c985010a8a161a50cc79924852856a0187148d5b24943568a3d14822852356c6b10d721ab450c4a418d8e1ad45204a158d621aac50a4a418d822902159c2b3289d2a261398a5f228920260b2880886cb11641b2445b88b6452a53ed17b0e3529de9e88169231a1f3c0008717241929d69c084050096470442a4181805602c40c08459230206660cc937a94e306147db4a63830a450a527c673226d2936277929294974a4c0468567092d29260b68fd2948f0a248544a3184e651f250dc5a527c528461308a24941f1ce47ac880293871c6c3cd87b11385271e22c938a9387530c21847e1832a1f824bec5450b32418a09ac27d066e025c7a9813492f7166498246178c2e1912498cfa10dc92266268909c912713142d892f10f621f1c7ef90a290bf098433a927a90ab4e04868934890a71694219435da14215720ccc19901620d748bb484588b241fa417c53b2339144631f86470bce0bd428846cb905e1b2c50786b914611b2e35b86cb143520be36386c50d62284240cc8191e1a12dc776482d8d56239240ec6891211206625c84bd1dc5205678a8ee509863c123f3c67324f506260c490388f13057403f476587fa48423adc76504b1194617e82fb05e20bfc3288a6888c349cc5b641cb80320034011875b2a2616b42cb80810e2a1c3c3b187b117322e5c2a4825908c22e0414e89c303962bba230d35f08c11d6e00c86df8b52544a09bc739026d1b3601482cd05a6046ca6644eb866e0094052840d09d642322b5c2310ad518d69468629a21e1ec2307c0291f1115ae01a9342896708e41198a4c895f063c958444385b622fa1b4cf4f172d0a760bd93c483970cdc5994147859e0b3412d81ca81cf05dc81c401996e62db4073801914b600d4200823920260da40a34245806a10040e1c2392025051e52d803505fa0bc412281470386407438687111eb23eb41b591451645070e17e809105f60a2c53d82730539051e17e809105e2091417d828b14b6007c01a800d028e2c8c1b582390e0a1ce43a681c3011a06440bb8189031e2c8456f8ac1161a029409d41c384c208145868fb5138d051e01a82cf059a09cc1189145267a25ac4be897b0e420dac130876f16660d3415040c584660a9200cc0e70032003416882cf05a603140e18a8d0046051c04087150e1a1d8c7ac8f4f172e170c2218b33095e2bbc00b8033108912be0ad880508c3108c5c54443876a0974162917f0ad5070e81c93731f6a05dc5998ad306562bba0a3c0c516460bf4178824701ce0064914870d1eb243cc84b8b44818b00640a383f9018a070c01193a90b6e2c6a0e1c2fd05e2091c00681c30b6e08cc20285eb05e219142fd82fd0a26221c44288890a36220c2b18fa91509031687e8a850bd60bc40a386450bf60bf4202851307f2008c06293a90886245429288888887148429d8884857b0a5415e40c580d6)) (q (ReplayFast.packedGroup 6 0xa5c7da80bd00b21a0c7e686a90ba2026c03580d10d0a1954057891b123e1b5420b841b1206233c0e78871094a4c5474d834d117d02be14b86830d52034434280d9055602ba068c61b0c26088c468890d062204d2057c6830be6195405780d1082a03b2068c6550c9217cc0808419082a0342080c37706f2228a068c6a90856040406888b311aa15f41a68eae82030404108844b11550406225891881db1a0c3548fc70896040428c88cd115603b448c4101919622a448880ed8fa2208c99640af8caa19244b386830d52228405788c52462209420c84150fb6093c7e388bd0fb222ea06cc39b0d0617443548297058604a411186850be603b41bb80d9262a21f408084190c7a149445e40d981b22302111c6130c3e2302094c6830d520c4409486850c36184c468890d026b1f441a687910c2104a6188826d0d061aa407687d1069a1e4c74f87730c2246942a48f95272503b632a86490be61aa4215887f11aa0dec20c863d119a1494068c57b025101ae04d839b1f5e028c01691950d06174435492fb1f9a0a5c05e806b058603b4068887f04063f1c46540ed817a3f340768319026a0ddc1bd88b511aa187c32a8684826b1a0c354842b01b221f429d81010d0a18042f38639101e1fec2de8573082e10544b28f45276d040621585f30c9219544628419082a04a47a2857b117903b634186a9119e034445f80d99ee60bd41798f8681a30c64068406b81360c647d780a3005a465434185d10d524bec7e68297017a259c03588cf01a222fa035c0a312ce026c18c8faf005a465434186a925f63f3414b80bd00d614b47e388cb117603463048462815f22842bf88c480d7028c04d839b1f5e00b48ca86830ba218dc97d829700d61ba47d780a3005a46547e384370ecd01ae18c863707361a0c3548089029610ac3688655082e10f43428419083618042f390f90c720c041ba8fbd101e204c100806b0ff61bfc00b85bd07520eb46918def1e1e02840d4813481373ebc051802d232a1a0c2e886a925f63f3404582970856026c15582b712ce229447088c7116e02bc471831501a2467406c880f11be1fec2de8573082a093a068c52d1f8e2372057c37d11c21a0c354842b0d9e239c327857f083210540948fc7049e237428c88de81373ebc051802d232a1a0c2e892fb1f9a022c21580af01360c3c18e83131ee6230436b88b6815f1a0c35482971102221c43f86d3055a1b5c446887b11120dfc327857f025214b47e3888281373ebc051802d232a1a0c2e886a925f63f3404482971f6a10ac06888e1118e0b0c07688e30a760894403880f0c821fec04d85bd0da20e5c2b9841721f1026e47086a90856239c374837f0c9e133c094857b11be088c348810111b212b443481cf072a026c0578016820303f400b83f5020211b2112c53b105e18e445b860701be235a076c8e10d061aa421586cf0daa239c20b88db207a106420d84150be6073c7a2886911be46bc292857b01d903467d780a3005a465434185d10d524bec7e6808b1f6a1b4c15686dd06c21b5c1de84170832106c0e780d1123621cc49188af120a15fc2528d371c0a068472740d1882e4bec7da841b039e034445188ad10c6229c45088b3235e1ff441740d1852e10ac06888d5119e22d42bf853b0efe20ba068c213082e4bec7da841b039e0a5c21582c906fa03444818871123e46bc4128771133a4a0c4248fb311ed03461be82c9042614ec068864f042315fc094c68f01db16f43fd882681a314ec3138877118a20bc403880f0eea1d6407680ef047e213402a812880b31444490802d0112022c14b805908722474068888b05560adc45888e506321b1c108852d0a42243c48b84e7043e100c2894211923a10ac06c8917043e084440787fb0b7a15cc20a8514842318e48ce86071186037c47c40d9842e15f410840d180b210e448e8511124200b404492fb01163ebc05182971f6a10ac18e853b01a2245c10a80d9055a22c42be82110d521b14483841709bd08462de87f90fb61dc428385dd0c710366051802d25f6016421c822901b2234c7da919501160224288892101a2245c48e853b063a20cc7d7829711ca0b0c363826d04221bac26782251b6e37e46e68e071c02469495587cb0ec108961bb82c9066e3a7c1d485490f261e3c3ab866884233a8c19b8e0881b33f0c1c794d081a30844111831d0452189c14b842b123a105406c830705ea0c0411382251f86033c00b88b10586106c469884b01a20df41e381cd0592230c35488750f2a20ba06cc5130bce139c4878203118603447e8801706420fcc47286c701b1084614b842b0422084c45882af055a247447286c7082a036629d8fd50a2a243c2b9877f0c0901662888921005a4bec0458fb511e6106406c891d082e106c20a81cf10ea142c44580590422085428a891680b300b404580890a222484479841901b2247420b841b082a4bec7da81cf10ea142c445829700b1142e29c829708560aac15b824f1162239448b838106321b1c10b857d16ee18ac2de850b0ff20f9c39388ff01da11b2288c0a3005a4bec8ca851111163efc7e492928a23305430a890f0a62147c48e89170ba2172428846158c2a427c54b89170ba2149448e4c15a62a230c101890f0c2a2a5c27e86450be60ef41a388e511a60d3474e4ba78406243a323c5d10c8d) (ReplayFast.packedGroup 6 0x2ae4139856b12fe14cc4c14187822e061c1d185c9078e003452a87a700662d6c2fd85eb09fa1d9c00f823909ea08241fc8f6c878f0bc42f583a30b8e190c08b81870bf617dc17e81470cfe092c27e83c709ea0b3c16688bb11962254487890d05760d4431c88dc878f0b345cc8b330cc2222c5d388c28747061c1d183c70c622d6a31ecf671fc24512318c00d0bf617ac259c5fd09fa4a4c7dc8fb508bd0f1e1d182f105fa045c12681870bf617ac1e384b30c9e077427e88828967061c08b83a3078e0bc417e824d047617ec2f58630878f17dc2f582cf162a00347db8fb9031e05dc5908685161a2b7c33390288747045c1d182f105fa09342fd85eb09fa12cc1e346398d823a8a318c4fd078f13d444143a38746061c2fd85eb168a13f42018766874717140c38b1b0bf60bf41f285130bd617f427e83a30fc23edc949819b08bd0f162fd82fd07ca144c17885eb0c8609341e281dd0c710f162f585fb09f9045e08b83c50b922c6a1e2c117030e18f41e381170c7a2bac2fd82fd030e1dec28985eb05e22c545ad85c70c8613f41e243c7801a17ec2f584fd078d0f1627a83c512150f1e83e8fb5057d0f1644a890d057214a431c4117830e1dec2c8811701220f14318855100322d6c59b83c70c9308cc02092f68c6318c41398091052e0bf417d828b04ca223a318c5fb0bd63edc3f0819b09fa0afa1e2c11701220a5c17e818705f60bc42e082470516251c3bd8abb046617745ca43a3852e0bc417e82470bd6190c2fb867f074608cc31c43a3852e0bc417d83c517320e8c5994117830e16442fd85eb022e18c42e086488c63009c4208aa6822f003400c81170c61061e2138aad0ca216440c38a850d1e09cc00c86cf8a9228c400086919ef60952347c1ab16b51a0e20085f28ca31a0c0c3863d15d616443288a8314864d34546465195d61a3c0e5854914421942341c1870c7a1a0c542468f8c822d6a341c18700562d442fd85eb03960fe427e83de8cd313bc9bf41878b82061c32ac5fb0bd6192627e937e835709cc80541878b8a170421385910c92061c5498b950c2a3e6c55c4187830e06ac5218a451ece1f8c3f68f590e2e2b6c04041ab8356195453941ab83562a3432aca15203906ae11d82731ece4f9415241878356061c327c2fd05f60bc417f84f514d1061e01a84f5151a407438a870d0fd615247ac855b0cb613d45cc90cb0cc22e04599818715de4a245c584c9092a064c8ad8b088c9317242e08591164a2c8c53d86418a92288231ec5510b86006458a46399112221428d88828c6f17ec42a46318ef62a8c1e7907d15663ed407382bf153613bc23991b2857f17ac2fe82be8c4f0f3c4ea4615803229542e08a6e8c23063c7db41dd84620bf417d82f105fe0772302d3630861180600f8231172517967db85e51f5117ce00d93a88bcb063c132434d91860d3446943a38746250a2eec27311fa43ca1e3c273154d077e01a808103be0f1c80941339f0646ac3778133247116f6024807488c7118c48d457f8afe24dc4a5853d12ad15fe2bf89330a7224d22bfc53f0a762522296ce150a5a384a2bec301048d0aae155886a8af723cc48b83e711fd15d6355889e8717009c043438987160e2429a455392a2355229ac045013d14b625d84b71c1d148e57d8e3c8a332f945d2815b1825145672a817302be319a0e8c38b03a1144640c881488db11b435e86ab12b5142e0a98cce89bf010c5f844cfa0aa3a5a1e6ca6d083e0f32250c62f0c621b82236c95912ba1ac44af445388a6288c29185270a7e26a2231c5291225116e292891488a7288c2918a390a5626ba225c9970896147429b85331355112e22585270a562692225c9a10a7e28d2057c96f0a6a2772035c06b1e8628dc0578a3487eb165c795421d843a0fce1f9894d095a254a1f9c4a50946253a10ec92d12561284497407999fa3a2c03c8c10809f013c04f4219843a08621e3c7111f5a1c347ac801b08b50eb620e8ad4875306a423784c50e361ec43e9809720764bc21cbc65f20690e3ea83935286ff06a4903437d9eb6455a1bdc57525450dd631f8f9f0c2615a21aed36324b9023e0c2825f0b86023c8d0856c863b06848b3809300161c6c7ac87af0aa50c6e0d491a686333e3492184a3085d0c4e2ce84528433086400b43118b3a4bc2187c40318390b0e26291dd23e50aae9878db526423352111d4d90ed504d609a8e7d046230fa09ac2330472301204dcf8329750166155813500b2026c3338fb5005a46540518faf0446105c78282ad866e50ec8369238855704d402c809b0cce3ebc97d8dea813700b48ca8faf25f602240a58059026a3ed4051809b044508fe7a88252844b152c8c9409b8836105c04d823f044a068469a423f9c0606a466c409b882a106c20c823f1bb6382c66c854b013508fe20d841708320cdc1128f251e6e34d4856906d1e9d089619b841928761cfc3b19318844750dc721413581463a7405192fb1b8e04d401680a3082a465474f8e8b0a92105c74d8b0b0fc615642c9821188323a82100c27d148104d6016919501463a7c27a80a31d3904a62f28fc4820313a410040ed8f8e3f7c1ae40d9803e52fa068d4a10fd102be29289a4813709f418d406b80d6026c4d1851b1351026e29a8529146501ae29d85210a5a268202cd2fb005a022c7d780a3232a))) (q (q (ReplayFast.packedGroup 6 0x51e0a38b51028e0034098c1cb026211820a3c02b001a106420483dd082e17dc17d86a7015e10f42f582f10bfa191422f84d509a6122c2448ac90eba02bc42e846d16fd014e0298b6c80d705a416782d327a21204239814915d9014e58d8147015e17ec2f582fd05e219140ee84150a26014c1fc824b08a5014e17e82ff082a014c0359002838700d40e141dd801a2d4400c81cd8b5219020c3c50125d5051e210841b14b62cec1ff80af16a2102c00c85a911dd01ae2fd82fd0a2617ac1788645015e092c511840b08120bf417883d7049601aa056c68b0d1900360068a850bd617f401787a7030e02b487e80590112051c0e6848b08bd073605782fd05fe10f4204841b00a5051e2fd85eb08c902b601785f70bd60b3c16680ad21fa051c7dc8fb501122bac74b8b570d0a2b1c0bb866705b62b9419b8a04815b061c59b80ad0086109c5af40ad830e2cdc1e787a705fa0bfc02992511f522bac12d85491d2e073428192fb16ae2b1c15f8667004a0b6c27780ac839b2a9c57882fb05fe0b3c1668ae5039a0684a05833716ae25a47d782db158d061e0c38fa904b610545ab8e971f5e140c563832b15c9061e017808b04b6097c2fb847b0bd61a1416782cd082a3a5c57586671186234c16d8337158e4bec57241318032154431b41178df604cc378871b0ebe024c098923880d702bc2fd85eb05fa0bc420186450a2601aa057c24d015e00640c38aeb0b9a2d8417885eb0c860bec2fb81170d422d6c2f881dd1d2e09741b4804d0966172417e824b047225cc4bc89770b061ad44b582b512d90936057853283bb0d2c0c380af00320da402684b30b92045c2fd82fd05e20fa428b82b90876173c1e38b95049608e428081dd12e626b415d824c8877061c057801906d2013425985c90b222bac2e68b5b16c2129c2128b5887d310841b443c78bee17ac2e785d10cfd0ae60578019030e2cdc2e78b48855f00941f440af96da0bec2fb8117030e0f1c2e886a106d202bc157842105720aec2f885c9009a10ec52885510bf617ac27e84f5047214a44d08583134d10ee0c383690b9201340de8a5a878f0da4210843b16b60f1c59b443b8aa2045c1b48187084217c402685c90876112c31c860f08020fec528460f8aa217ac2fd84fd0c1e18542808a1e88970bf417d82f105fe112a31cc18706d20134318c4210815185653f823714a1183e327823709ea2a3221dc5fb0bd600bc27e9088815f061c1b48fa9009a172417e82fb05e20bfc21d8421015e112e5438a69046e2a32057c369087610840c38fa9009a17240578a43037a29fa057c1170be2061c1b4804d0b9202bc2258a51080208da225c3fb139902be057818706d20134205443b86d202bc5ad83c708422cda1e3c18706d2013452a81bd0b9102be2a885fb0bd613f40574203879e1e8a057c2f10bd6061c2e8864306d2045c2f8804d05fa0b341258203015e54445cc420393ca25dc10189c0815f061c1b4804d05fa0bc4166824b05f617dc08b85d10d4202bc4f489c5040625e2057c18706d2013417e82f1049617ac2e88643022e17c42e485510d161aac35983c70c1e112c21d80ae8c1f10945c543c785e217ac32185f712e2279c4eb8b8b099219f21b4c187078e0da42e786548a530bc42f5864312fe27c44fd89fd13f21ad42948b98878f0f1c5a84369878e17241b48aa714aa17167a78f510fb914ce0c385cf16e50da617e818705e2092c2e785eb0bf613f42e8864305f6045c2f885330b920bfc2e2844b156e29a4546901d0e2a1d8c1b445c588062db45b98a5b037a2cea299c1870bf617ac17e82ff0f4e014c29984030ece173c27e4533878e14cc55345c189de1efa299c5c90f4e146e0199198896729542e78a6e878f172400c8545022e16440068a2124521c543b18369156d003600c8551001a17ec2f584b315090a7e01192dd01010a2e0209338830f0a2c20d81868527006ca334187822e14cc08b8187053e2a7c28d82fd05f60a4c145859116462c9c59285450be2105458785c1148228f44c0853723aa1fc214fc187022e0bf417d8293051617dc2f582f10b9617c459186a11cf2190c29983c6830f0bf417d811705260a2c2fb85eb05e20bfc30785c5053e18540c38b9d0b961a8432183c7173d061e08b860f0b8a0a7c17e82fb052618c430a828b082a146c17d81170bee2d242e586a116962aec0c34615822e146c2e2829f0c2918c628088aa8c2b0bf417d82930aa217ec2f584fd046613d44bf43c7878e10ec45388af0d6622ca307c1170be1172608b8b788b8b0a2c20a8117172e2adc5a28f750ec61c847c045c1964e14045874533853e2c9c13e8a9e8a370bc417e8246878f0f1c29989b313ee158c28d89f28a67147429389b70ac627ea1e3c9f5136a28042b1853313f10f1613b92f687471f8c7ca8f7485470b34169860e851b1524803428b822e2d4400c85510bad093616782cd13160d444c741dd859e0b344c682cf059a0d3c1a98988830f045c2c882fd05f609d47ba828d12d6261c7ca85650ed2261435782a2822f17ec2f582fd05e2045c0c385510b8617042df80190c2a093458a864316b6077420f8513166e4534382874d10ce03620c3c1170bd60bf4178818715d618545ca85c90b8a2c941268643078a2d242f585fb09fa2e54210801f164a08ec17e82fb0516) (ReplayFast.packedGroup 6 0x1a02289c2b7001d089e02582270a250df62cc936e865f0df47fc42a3865e0a8a307c48f0c390bc617982f505e20be417b92408c0b39cc2fecd23009a30d22fdce751a4a013461b45f7a75617ae54c90d0893b152424e40f58ace41ca036c32f01ea01b409341f183e240da1e1c329056e0f0a2bcd27f010515de01a92f887cf25041f3893c8ae3096c96843a988de13141d492570af215dc04b87d7096114a650784328a0709cc367449984e62b9a23bc1a923890ad601583dc8547086c15140f98a52055407c8be28283135c99240f9856a11dc0b081551b6a05040a580bd02da140c2b8802101f2126432d8df101021c543f58fcf0b5a16a470444998cee084207cc14b02da05540b08db50a0605042fb85eb09ae07ec24c94f1009a115c7f680f9073224c22f5c1550bd637d22fbc3b5042117ae0a580bd02da05540b08db50a0605042b880211be216b4040870f1fda1ec42fb84328ae3084433d93b50ae20ed412e850506e626ec2e690f5262e37d46f693a31be5178691e9228828317840a0850302c205546da802102da052c2f584d7092a19dc6e345eb9be216c404085eb27521c541fc87eb1fb613bc2af865b1fda17de6fa84bd1bd917c67cf935907c517ae0408fe724b905060aa816d1b8e052c0aa85030042178433d80810e2a1d4c2f584ef028237ba2f5cfdb07f23fac25a84948bc305546df42b582aa008415a84151ba6106c66a841901022a846f942b582aa14a45f18dbf082a013420c8cd51ba637cc20b8ded056a37ba2e4cf590a8a1ddc0048f7e8b074b7c50e452982aa160c294841b19a914a629484768b0714a40aa8ddf02aa10642e28df28aff09cc7ce456b8cf619dc2ea453381023d6c7bf45298a0614a40b081551b6a00840a58def275216a42d98df1149e37d2294c155080237ba28bc549201114162e1856c8a0705540b78dea89fb0bdc17981d4833300c422c819885ab0b5410344b38822155a254c46f0cbe451a253c5b10c0912764c882a485d3187c174430988020c2223cc3fd23e50de61bc87fe88db11bc9024465812647e48f9446184be021a1e6c025014a045a1e3c4b708de1ed2108c2111d2e01e4608804d19fa0f3464292511d3e0f1c75084610ece13bca7f8f4e88c30f1c75082111d2e01e460883cd190a494474f804d19fa0fe440b8e9d04023a2a1e3c2111d2e01e460883cd190a494474f8e9d09ea0f1c0268cfd102e3a2c2a483cf07f6156414287e30f321ddc921849d17050f361088e9700f23044026807d079a3a72225c54504fa52040008f7b234908461088c1126fe01340158409083233f41ee8ea1075a3a2c020844b1d3e43f46428e9d0046140413e8f4f25d61d7c7a4879d18ee422a225c2111822013467e840926fe106401583dd075a3a2c750827d1e9e3e0c3f88a3d1d3908461088cfd08423a2c74e841903da3a82108c5c504210f6e22783da8503151414044479ed21f8c3f68f590e2e3dfc000808080f711e403d443b84e644ca1f6c27314f10f366428cfd079a0fa4745431387f60c4a1f4c0230082473401183fb0862473c04043cd80f23044202802b0096321459687ef00ea3a7c1149224878f16dc2d48e5524a23a7a1b6c44708920f3400b407986da3a6403c8e1b098a3a74200801f04720f1c67e842f23ca49ba1e3c4211d3a10041b68e9900f2386c2628e8b085e1ecc1b4cfad229901e603c8c851d3a0da472a90fd269a3a7a1b4ce9d00f232147da8d6f003a16dc4c9836907d23a2a1b6c079190a3ea474e8079190a0db474f8239003e100412f8e550ad60f2c1e38cfc87af1ec47ef84f51ecd0db61b683d707d3108467e43d79d3a16a41eb8e1b06da00d459a841d1d350f5e03c8fb919090e5611882d286db01e4642802f00aa407c70d8e8b07fa10ac2058ffb06d901e602a8e9d072a3a2c03c921d078f109c75043959d3a407438787b10396107c750436d9ade048c2f043698476100496a4331a51206bc23a80a5026f04dc38d432b8b3e08ec97a4327a0a210b217fc501222102d6280827501690bf61b68f7485f700d493787191efd0b4e2cc92f485a3152483142cf8b524d1a166c5c327a50afe011911d22990ae67d487ab1f6d0ad6280802300820f3c7a7827d0a961d7c975822521723d243ce84a918ee0fb2151c39527f1093601582192019092e30c832705d5077611c8e408397100491341478b424e22098c44f149903a67d494151f6d033e0cd92b0815f15cc354859b0d161bf45148a3b0a4e14ac51f8331136101ae2a587ac80a715143d6400d96360034029804d0056051c0348409082a3fec1ee8417089e033c5b2806b15462d0453b8af680d701340348147015e10247fd8417001a00ac1ee844f019e2d9416982cf05fe0bec0ea8149087a12d4580806b0f8a3d640748ab51f1e2bb2074ca771559033e057843d096a0a8c0a58b6716ca11bc94d4069801a04c40068147009a008c03480cf15c901a6553806916ae00ac16786cd0a0a2bc459b920d0e1a3d643de8f8c819f0034011814700d22d5c01580af0bd60bc40ae80850e2a1d4c067840516b63f6c1ee84ef0c8a0824114857f01b62caa067c00d0046051c0268aa700d22d5c0ae8085015e0b3c59b804122aa2bc4151818b1d2e2d6c19b9273239e233a034c02b05a20b341698ffb08b221840748069019d)) (q (ReplayFast.packedGroup 6 0xafc2f78e7311661fcc74e48b382d613142138d230c7222ae2118f0e8bdf0afc262842b081626642f748a99e0e0afc2628f19111639ca453d3cb1ce1227e2d282fc8bdf108c2f748959cee4bec4a28dbe85c34bec7ba8ea11be650ec170488d8742419a445c62910a5220e23c91e50fdd142e0b5850a90ef067c0d092131bf921d662185a518090afe15f8e26900f170c3374781808221d215fc8070f02013415f8c751c820fa467248258a9210fa337c25d0cde15b2403ce11104a21dc403447d8a8a165c011922920121c34387847d15b92206277811c90ff16749d448078046201c9d4487d8a924694819843e8137026c38d47e58fca0b4243bc5b71c8121d613e854b2109219e96194f8904b0afc63a443f8b5210fa40ad02f0f7d1d6e7ca879904aa510492a46538a921d6a0c3c27d030d0afe15f8653104a389c017919f1b6a46549278faf079e390c40a804104220cdc1e692390ec61edc9988d58902b32d466f8ccb0a92205412c8865a6c21efa412c8251c4d209e2d2882690c70294419d26322311e1e139823e8ca71e040138fa90f0e465412d86531c5238bc70c81e91b6a4bec6a98e2d0b5213d440982d08ca71e043c388331c7a194c72088618b520fec41746538f0e194c7d44855a66213d4077c0ef0f61213628f925490271d543df4787904a38343c38e291026108c7168e2b109709cc2db823320324aea3c3c787104b204c4128e10908301041e783cc9067009c8ca8e42905f474c168482784ee48aa412c9011c81208e02092f8847f0cdc11f913a90330094377481589ea339a409c2bf19c9203e40287ae900f0fec72043d984e60cdc11f90f286ab437485642bf857e0d54215842707b10d562138354890711bc25b848286ab00bc7db83551f5e467c0cd8db50f0201144038e0d1c62386413a85a5066e4a2c71687690189201e7088e450b4a09d47db814b005e3dd43af8f951f061cb43b487f1054a4f84114850100e238846ac8105004a40fa3fec0650e9a433a1aac3550f0f38347188ad91c590d5672283550a960f3c7098e1707f61674a2284251c290d562d2854b079e3dd417f87631c8e48bc2128e4a85330cdc3d887af0e9a1e1c945820505320d523c0c2bf17e91d6e82b87be80d7152c23983370eb601aa15fce27057e47ac72040f1846a1d8c3cc82cb1f5a48dc02e80f104fd1c96319949a8ca7096c10844cb84b6289215fc725003e389c1fe84cb18ea194c3c082bf203a3fac3868f590f323e3491b84230946392a3c0d13119cd194e3fe85c50f01132e39286531c4e132c40384270ff9201e2138c788ffb44c4729433182ae0cc23e1c4a3246d1e0667381ed19d51c9632990fd1c851a5620593aa8ca73844713801f13263902326c16d1f55182e22c8197149509fe2a4827f234909ee7c18fdf22da4e9457982d104f6194c3c04559803e264a222d1e526bd083633394590ab503be2a48fdf0e9a3e0c2ae88650419024e01a801f25aa2b4c218922b045608d43d887af1fbe3e0c7ac809301de0e0439285492472156c2ac864d0c1613c43e183d10dde11148d544df8b3a4d1a265c42b0086389a1ecc04d09be2ff217ec27504620bf2165c2cb0dd9087e10f8fd4877b12d426586730aa200642e684a109f612540a5849101061c543a9845123224f4c1ec83d508b213bc1088695077a0f0432286ea877b1c3c3d884a105e60ef4373869321361ff43ffcd95179e072c6cc47fd8e2a1d4c3df46958f7e355a265c4b50b9a19cc2508551003212fc3fe91e10c4213e422884cb0bfe0ef434a86450dc11ff627786730b9a124422c8d9327a61dc474d447f8b66517a1f0d0d31fb50e460d7815d22a50b9e03c8c1083ab39bc02c8ca081c3065c07091488287113c1f040f78cbe16b407b844f0286156c2088433209e11fa0a1c7eb0f6e4bc207bc5ad27564a4c1fc84ef289a52da070c0b1005a45d40a1839103aa13f407b913905ce0382357cddf1b0a3454772912d192d033635786b512410326066800301911fee3c6867b28ed1fbe1fe8b2e8fd3008407c80848a6f147c29b92548fb308cc62847d7829e1f5a2f5d37f0bd61bfa3ebd1011f1d1f4e2d484011fe51f4611882391d051ef61dc86ea8f6b4df4a5e901c8f5b05a434643a983520ea2283c2150a0d1eae7948ecf0a023cba3d3c2f720991e8e61b87959c86042c6cb479383060c5a2bec3290afa0f0a3c8cdef27d23c3a3c7c3371b791dfe3bd8e6b160e3bf23bdcb0515fe3a1a3bace591ce6140473b4377864646ea19ec37706791dce13a827d19dd1dc60128f4a8283064c0a0476184ba4c4a035c3cf00d51d761ff8ac08eb30134608430f88120c3a3abc021292d1c9e1088e548dff102415a40bf9e9202fa02bc00100ad1bee2cb93f08dbb0084a3546d784be205a36acabf1f5115062ce8540818f076406346d3803e512a366c3cf288d103e366840e87770a741dd46d1835e36d2367c39905211a8617a8fb08d1f0104346c1a922a51a1619b81388cff4d6431f8613092119f67ac8799298514a626285288cc308a408280708cab08c4385463b84ee44ca18fc18f01110456078831f022a18ea089cafb02251946224845e8c9f05b4985414582f206ec0a2464384fa026231cc0410352024c8ae90428c6f310c2138bba8c3b16cc73c461999761d4466446158a02) (q (ReplayFast.packedGroup 6 0x31522a1c0a3112e0f947da82bf23e61ecc7d687b11fbe1f1c2a182c70421150e8a68bc084cb150c3f08fb507ca0afc13288831cde0b862db823305c24abc1528275084e3aa244acc41062b00ec18a836a8edb13bc3b687a9182600ec1b5801f1ed51ea62db92ae8edb13bc3b6876f1f5a1ea43db8541256a12fc44a803b06d5225662184231879150e13284b31a3d0c56382874d01b10b863b787b724c10b1e262831484cb220c17082c70fc2099496842c788560f949a584ef058e3ed415f88c123e50c562d4811e858f0f947da82bf24c21edc37c876f0f621d3405e81d38b6e08cc95782070a860aa43048315058e0e9c0e942e189660f947da82bf23e61ebc1708cf1084e274444a8e5485c312cc44185b707ca3ed415f91f30f6e1dbc3d88f830e72274411992af19fa109c1704695889e1a52468c03b003e21de1b5823923cd12ce44184b307af16a41eb9330896721dc44184b308560f947da82bf11a240e49a58c4109de08e456848d1829605f40ca8dfb119f3a7c342c1a11f1e1c6c39c8f830d09232ea1f828490ef00b48ca84b31106232c1f28189057e233c0208313143210c491187af1eb23e3443b8273084639ea467c5b71cdd232e44184b308560f941248135269613bc7d48563119623362db888691972b4460244b391060f942598fb5118f231c15f44b38082220c18984b307ca3ed497d82bf14322e3470184231c15231e2628284918b16a48ec48c18f621ecc7ef8fad229a302c2d48f668967220c460804111060c4c1f2925103120afc8f98a1908ca2e343d7819f1eb243cc25988c3884639c2460c02d232a24040208313118610c49a38c0d08462302461c041062623144618c0c918b010421188c126be301c461c239003e476c1b548c18f5e1ecc7ac8fad1f1a45340cf9213180e06bc5ed488380fa0f9439547e5896e3482399c44f15e91cae7da80ec8c7b4d14693413180760074085813112c118e60268c5a8bbb16c431e44f7809a347a16cd0f31b8504c63959158823f0b64098811e827b04f46b144b3a4263712153c2a70f6d0b6633384b309ed03b6652809b81da0afc16c84230c721ccc02080910fca026c25f81a914320fe49d59039258e122c441409b805e177473884cb258e3a6c04d8dec8fcb00bc0208f0f2992286459a871b07f20ff42d8874d0ece3fec60184ef179e132c3df82e68e67108c31c85510fca1ccc69147e5986a1f9415f48bb821632fa3f2c03b07fa3c3c3f288c08c73108c45d8f17005e010404882bf14223c3c74e84bf29921c7438f8fad0e8e230461a92511ce618e494c81631bde03846ca48c1885601544b088bd88163fec6ca48bb884e348a1a2c34521e522de39c8f830271220e0e7886c8fcb3eb4a14479192c217be39586d285b303b42f78f1923123c6415f82d90c0a1df62a8829701d11d6e3b18f950f6e1f8c9a994830e6f0fe48da42d98b2e10ac37d813d05b232fc0218d6085b30b6479e4733809a03a237dc01f0e6517be07685ef23123c6232ecd950e5237ba2f7c5ef0cba349421586fb009a1df237dc6fb04ca066c81c8c368df74b4461b465d9a4a10ac78e8043113e39d22f7c5ef1f52098412f82bf186a348c33092c7084a18143c88e9c8bdf3ea415f805504c2097c1738f191f5e17bc384876f0cba39ca330cd271d4239dc96384251be63c4c25f87368cbb169481345ef80760ff43f790ab1ac111e66788cd51a4e286c67e43c387120f0a1c5c70505b6536218ecf8304ad03b62f780ed194903de19082e481db0afc07b8f071e2e11e418e838b01da059c73940ed9d3a1314333816b09e20fe48f982c30f62113ca8680ec863b0afc18e8dee89e315243e644799e2e0afc78380f708f2348c243c04d20724fac9684479879e11e42438cd719ee11cc15c92b301463402243c3cf009a370c37d84271d1111e626285b1112613c2238c7e525e10e2e262835c868b09cc7c2431d898a2e341a28f8f23164fd213dc7b10f721f1c0328749090e03241a981e68223096c0c1838a82130e84957866103cd026e04d8f8e81ef0afc78381090082076c627831d17d21e0c60b81db098a03dc6298893181246242a48c510cba1f342e38c4707f21a5c3ad91f282130afc0848c4f177e13142a4811127e61094623411194d6299c60b811105623022088c3cf0b62497423887b082130afc26283cf08560ff401d84791106007c3d887af0f66277c3cc8fad022204249be805f0c5608ac45b88bb0df6165c1e782cb04f522ee3158f83059609fa45bcd391d0e010c2138f388f9b199c01793ab07be113c27787cd023d1e0e0c18fb68eb71d6c3d7465d879e11bc8de94c88c5b0a5c7db93eb1f51076e23c87af1eb23d743cc937d042e18ac1fe92370f663eb43d887c723ee06940d38041143213141e7801f24de452c165823503b645aa27bc667204513c692e87b10f5e1e641f5cf831fbe0f3c7b3923909de0b243b3847107f218ac31683ea88e33e0c7ef85491ece3f3c8d291ab2472472c27884f70cba09c423887829167113c9fa437f82160dfa454cbc10efb010c62a46ef9e5e010c69645ef8bde22a49288ca4814f09e4377877d014e4722454c2bf115217bc87e8ba907fa00ec4598cb1084e317450c8423195d22ce23c87af1eb210ac021919b18b922a62f790fd194117be4548f07194a) (ReplayFast.packedGroup 6 0x9bc15c8dc084ff14043c0426f84ca017c054813304de029415c8c05026a0074385426f8572358a099c07d07ca02a407681330b6e10ac1f284a6846b47ac5e8413380fa0f9405480ed057e017c13281331a9637ec5f2803b231e08ec4b08dfd0e123eb43b787b308fe37fc42f87a91b9104ce03e83e5015203b414b805f026a16dc15f842b026608d401280a505fe19546208c4310be311423f87b10e9a203a11ac26517a236843ae914d1b463eb442f87b308fe3692099c07d07ca02a4076829700be04d415f842b0eda46da08bc297026a2f446b8914d0e0e1ea2054c05f1bd609bc012813301523edc0c7805f079e029411a8e6f009a09fc67f8041022d09fe0128055108221540d84235846a04ca137c1331f6e063c16b42358aa20a5c2f241ada5024ad2099c05f1bd604cc01280a91f6e063c02f83cf014a06b4928804d1d3e34b4115c337008209ba0d6c05f1cde04cc7db818f00be3a640128fb70296017c16d829924c23c1a099c05f0e5502a601780a9035a0a5c96482dd00be0e2c6f5803b004a0f3c0528133079a078c38586f70e0a1ec41648337046a08ac3b1805d26a62cc4083827e871700941e78be51826029419b923903c61d6c020863685bb06b401792c901520b5e02f8265079e352c6b88337256648e423a875b1b3a108c6d141ad80be37ac054805f05ae30c430881ac85af09946b186fb17a102a6017805f04ca0f3c05492c9232a3a7c6fd8c411b4200ec00e8271814a0cdc137c6f10dee104496540a980be02a46f540ab803a0e2a054c05f01523c24017805f062e02ac137802f062e06b600e803b014a0f3c32a81ac84df30146098bbb02ae009416d8299084e21d421840ab805e0c5c055801d008202941e78ad7035b1bdc72a8763066e538437840ab980a031460940a9805e09945658acf1ac62f446d083171ae20cdc00f82310fde19543828703015202ac3a68f832516081412c827104de0b5c16e854f0a9a1d3a062c025079e01041a284110de1017e13280c505721564062805f1be215246f793310f623f7c21f405f805e4b241e7887700be01347db814b005e4b2413283cf1d3e06b419b806b082636bc66383d904a3108c6d441ad805e4b2474f805f009a3edc0a5829704ca0f3c19b806b1b560294128871b0f361ec49af8431085e130c0d68d3880bf017c01792c9052e218213cc7591765017e7db814b005e4b2413283cf1d3e0cdc02f82790827029484682510e7e1cec3d887530e5a10c416d87bf0a62433a13cc8d117ad017e01792c91d3e01ac19b8473052e0f3c46080a5211a094439e87050f361ec42098431085e153426185bb0ff21f6c61b803b003a4df4283805e835b01041aa8f5d24aa490c0d68279243123061328d9690ef502c108486183d21c9a2acd0fd018909462398739235650ca062c251018a36fa1f5c025007621da062c251018a0fac1f285590bca0afa1f5c0c504a20f942ac83eb057d15668f98b8d0f621ce432c8cf1084a39c21f5c025005e11cc1e783171caa1bc403580411cee109c67842518ab20314430825124c21ec43a682330e861ebc3cc85b712020bfc1f58e0b084e336244bc4c5057d21862ac80c510c2094493087af1eb21ec43a685b704ca08cc3a1819d004e0c5c87982ff199e109c6e74251a4c21ec439c83cf239642343db876f0b6e08cc1284861a4c21ec43a6842b07ca209e0128233101f07241044743804a50c2128c251054915662ac807d07ca179407645598ab201f41f280ed018a203c02a8027062e39546e187430c09203e2ac807d07ca03b40628dbf005e11cc01283171caa0f3c601803b0de11d0e1e780410d0b11cc311c0250de10c5e0c783168ab315646f7438b84620e2c3f7455980fa0f9407685590bc9177e31192928ab3031401793731d3a00940ac82db0a820a642184541804a029419b813b05b61cfc3a98763278513de87988190e35129e0e491d8870308cc2a040c5870209942538d6109ee09946a4847324c21edc3b787b10e7216dc1329039029632fc062826d0a6a15640cf92c5062515662138d9889ef099427b8bc7196e07b42138d6a89ef09942db92610f663eb427b855905fe109c5ec44f78fde2eaa253c38104ca3534239826509ee1ec457984a689ef4d7c6c984251a45129e66284271b590e0613283e507020afc8f98b8d0f5e44546a1438184ca0e044808d431f6e18440a58e5507b23594430868487b3203c9af438184ca359c253804104ca0e044138d66870309941c08f590f5e4d7c6cb8265095e359c6c984f707b2108c6b9438184ca43cc6b3421784ca35820cec02726e6067404441b19a56013461f40f39f1a3d7492a92430702085c07981b10bbe1d0a378c157014a0cdc378873b209520ce0208832912b36849288bd0910712dc738472b84ca3642342c2651ad212bc72a806b084635aa27bc4231aa109967d782648967054434241d38fde1c14384874d0ede1be40e9413983420cdc0a88138858f455c25f8f590f5e4ad2132c07d07ca09941fd872a84cb12cc1328883058e13dc259826511060b1c016842b07ca4d2c27791950a87231444a42c787ca150c928804d01463ed415f84c523e61ec416382851d3d0b1e7ef87c7058e34922a1c42b07ca3ed415f88970146150c021821123e61ecc7d687b11fbe1f1c163914d084e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x88c9574109846609949fd8cc0815700bc1328cc123d634b43c980ab19fd0196053805f07ca04340ed8065052e0a2c15f91f30f663eb48a6810924a217ea084c3e500be0a2c15f91f30f663eb48a6802f232a017c145842b1782109c454406583b6043401780a700be0f3c1f2806501ce0afc8f987b10f6e1ebc3dc87c70ede1d2409887930322109481c84270212229c73b410982960114262812d085616dc119810905520a9474d83a704da0f1c38084dd0a6a183419e813f11910646678805f005e1e4c1f280e7057e47cc3db876f0b6e08cc9578cfc8263121c692406583b6043401780a700be099421583e504160afc8f987b10f6e1ecc032874d1f061dbc7d6914d0262085c3c982511caa2f1c0b582db004a109c0c8800704f6032a128c02f0f2616dc11992af084e3dd460d421797ae209c60541318f062ec45d581311765082e0ed810d005e029c02f826528b6082c18b8299243a007c12889930846085a14ccbb117562ecc9308233004a0b6ca6d4251a29a007c7d689930f664d7c67a420b99f22f044ca8cc683b7043402f83e50516231a0d2c1670421043602f807d07ca0a2c07640a7858e01f41f2829901da0afc020805f04ca00bc053810d034a076c0b3925108c2052c128820b0626310a105c025231e496c08582391d521c1416d80650e9a03242278a4d041509466d181ed1129076e1f28299057e01f407682c7014e04340d2804104ca076c1898e810b6e2654930823318861edc3f9876f255e3aa20edcd63103e368a0d2c3e51e5e1eac2ce8780821b029c03e83e5053203b415f805f04ca04340d2816704a2076a0d3c2db004a069a128c42324a2097c8778d9d1d3630f4277802505b6496c11c87050e9a082a0edc2c7014e3c220d3c7b10f5e1d343cc8205109a1efa0d2c07d07ca03b421189011cf504361f28299170e0afa053c2c700fa0f9414c80ed057e010402f826508ca47cc50c83130f5e1e6492a92430c56076c0868167034a069c0538e9f24a2306a0d3cdaf24a22f620d2c16707ca0afc0ed826504a22e0c053c7b10e9a06940d380a704f7113c2e0929284a30944928842317a504361f2807d01da1ebc7ac8f5d00820c4c08682731ced04361f2807d01da1edc3b782c91185029e3d78041079e009416581651eb23d743d884c504f6043405342c9805e0f9415f85b704664abc31684230f263a6a163c07d07ca0a641eb80ec8533017c145c1771f6d085e13283eb1ad506461898c0c826716dc9a3413184661d0a04dc07d07ca3ee4076405f8136017c03e83e51f72085a04dc28b013604c402f8265026643f46a7802504724534382924f0e9a50c474f4133851604c402f807d07ca03b49048df0813704c4099805f08560644145809b053249440268cd885332eb4213804317d9026e145809b24a204c46f8427f8e9a1efa04dc05f026604c40c883e500fa026c145826517d6097c14c8bed0b3a09fa14ccbc50b8643bc28287e70c364c345f782ed17ba16cca6f428b826604c46df4191a0fa06445ed914317d504c6163813103b201f41f2821787ae026a098c13300be0b1c10b82990262015401384cb1d3e12cc2fd41ad8e361ce47c1813882630b2414c8217035a0b1c0ec842b051604c44548ae1231e3cdc2128d3e82630b1c0d6829905920a2c21583e505ae1a5409842d7884e2f02145c14d014a3e3c8c388330e3a31243ce828b08463152164c299042e06b4163805f04ca0b245eb8027009a40e42658cc70296233a164c1d904ca10ac1648cc70086109c6d742c99f1e0da438e4299a1fa085e0998e75005e06b4163813300be284472a8151042e0a641648cf1084e1094330859d1ce212fc32c928108690b2605283e51f1e20cc38e879d24aa230c3ba4299842e04cc017805f1422395416381ad04ca10ac1f291b709f60bb414c82c9084e0b5c01d879085af0f9496f842b181a0b6c280840b140d0a660528133005e017c5088e5502a201048c38833053106b616381d903590b2621583e5236e13bc18a8bb0858f017c1f28fb9057d085e09982168533301c8cc8423181904ce099877d00bd074e0cd9038835b0f9403e80ec826706b402a83e502660afc03e842b013646dc277899503a509be1f78fa8835b06b46f8813307ca01f404d85b7005e0afc02f826514220a641638cd5008a40e42138425029637b425f826f05fe373a163c3e502660afc020881f058e37b42118df2853316dc21591b7178a2f742778233041e4d54957426f8b6e4ad43db87b90ede1d2408441ad87ca04cc15f829700be01f404d829901d204cc02f826505920b5c1f282bf00fa026c0d6802f142216dc212826e85af0f9409982bf00fa026c132805f059206b40178a11052e0b5c211847885af16dc137c26f1d350b261f282bf005e284465f8427084a36646b793e91b2506b625f81ad0cb109be11982c882673ee402f40a9879e2f0402084f680bf099403e83e500be02a415f80ed02660ae413782d7119639fa16bc265033909be1f280a900fa03b41eb805f1bd609bc03e83e5015203b42db8133057e017c13282d7033a0bfc2138f2e85af0a642db8d2d04660bfc69782c919fe217c698847f074e406a164c025255e0b6c19b8ae90ed50a667c78f590f5e4982137c1330152017c132819d1b4104f609e8c04826704cc054805f04ca) (ReplayFast.packedGroup 6 0x3a053c05d0b6e01ec053423583ee06c411a822284f701ec02f82658846328a11ac23500f6017c650807b00be108c65185c327a601741fd88ef008201ec02f8c8504ca10d43d781a71eb2318c88c818118d9099625a84bd195619cc884825187aa124211ac05f00f631fc02e82331045088e02e81f7008201ec02f8313195107de03d805f0c7207dc105c07b00be109c62d41f780f6017402f81f70b3a16dc64041f780f6017402f8ca905fe31fa0d8c07b00be329c1eb805c828f1c6c3cd87b1063101ee02e913100ba0fa40a3805d00f60fec01181b104163fac21384230fc906c6011887e828f01741f4805d07f601ec086802319e210944418fea80f7017403d814707d206460c88d1e828f01ec02e83fb021a39ba03dc1b100ba0fec0a3807b07d2170c01193a91fd616cc0fb8217877a442203dc3e900f61674105cc39009a349a0fbcd29009a30ea0a3c1b100ba0fec086802307ca051c0fb82bf08463fac25f8e7083ef0fec36f8019021a01ec2c885b31cf219cc88484d709f6128424881df88a2464434986e10dce0efc322414780ba0fec08681470b3a39da0d8c05d07d201741fd810d0dbe17ea0a3c07b00b9050e27c844c826f1a742c7410d804616dc9d440f5826e3e32079cf590f321f0c7c640f189b6240a02ec05f00ba3292069c011234102a691d908080bb02a402e802301021c5438687631eb2050c011805d01ea0a5c06987650c09034e040870f0f621c343cc842b036234ac1fe84312546034c7f593410b2213fc79584c71e460a242c786971e5901761f282bf01ea0a5c006802301021c3c3d8805d01e63c1c5b8810d186a0fe4015909b05e6077c787820b1e2e3f6c27d864501e23c6c0a381f681e313442e680f0841711f40fbc4231e31077e0158b7100820e446f7840f1b2a077c090405d81021c3c3d887111f5a0a5c7838d230c0a0ff401d805d1fd64d7c08284b509863c3c78d83c1242d077e22783dc81db03b491c40f387fa03ca0edc4c30b5a289a0c8c04d186103c61d8869a81530f9405482bf01e2008c04087150e1a1d8c7ac8143a9923c3c2118f4f1e3103c61f280a9057e03d421585fd00aa124c45e40a98152008c078810d9fd60204386879924863d647c684a30e1e270c4558f1881e3008c040870f0f6202a47f584b501ea10ac1f285fd00aa2dc4691840b0776109c2128ffb1bde1ffc3ef8f0e819334f42d08d3a81530fe47fd83fd015203d414b800d0046020438a87530bfa010461a8b711b2a00ac7ed83dd09de11448c891990f7e3c644038e9c8153032407a80a90076076401193a901e6404c1148d231e2e03c452385ad1e3502a601180811fd64ea43868f590f3202a47c692430cfa128c0868c510846311a086c0231fd602043868f591f1a1e6492184a324aa13fc0cf8f5d04da4ea433e8591096a0a5c0068f190846163c7998b8f0b5a3cd48548699216502a60868c4f177e5454054410d809a348a064c0f507f20ff47fd8297001a008c04087150e1a1c443f58f590e5a17f47c6819f16e230d478b8d951fb600ac27783dd2136520c22783af1e32108c787913f1bde05ec19f81f71d3a041416d816d019103ce0208023079e02047f593a90e1a19f47ac879905963e3492a92430c56128c0ef80f302aa1bd2078c0f116ea3c742d08f1f09ae0eec6f8884f021a11d42128f1081e300ec0118297079e48a4a8a87b520261c54386871116f60854078410d879e043209ed257277903d607a8e72821b1ddc3cc837a81eb03d491487150ec63dd40868f18826313bc08bc3a31ed1044602f8ca8821b109c69180f500ca39ca07ac05f194903be38690a681db0cd48a840ab833e42c2053c05f18fd026e277814280cb445c914405f80be0fec04d806480bf0194538805e80cb01941fd8f0700fa0f9403283fb01da0fe413280a721fa1d9c9d58f170c2218841768fa905160f3c0558211025603d43c540ab9ade502c6a440a780ca0fec1fe80ab0c0a02ac03e83e500ca0fec07680a701ce0f3c6f784731a46109ca2a8f18815701f41f2806507f603b40539039031e039c13283cf008202ac72a8dc30d0a359a055c07d07ca01941fd80ed014e0fe43b39039031e039c27780ab01de031474e40ef9b9a0b6413f871a815709946ca40a780ca01f41f283fb01da0ff413280a7179e30245df861128b62f8c60b80a5260e02a62138c50814f01941fc802f0ece01f41f283fb01da0ff41328091014e2f3c60480ab01522f8c18b80c5182d02a605480a517d502ae6048177011a13bc62790f304c21c6c13f8c16814f01941fc876707fa300c02084ef0bb9019602f8265014e019408680ab022e494402681111a5a330467f933109ea009407741178156043403283e5085600bc8ca81c90a85042687e8d2c8157017c0538065021a02ac0848e6f00be40e40c183e528b60afc086806505c1042601783e500be029c032810d0156516c15f8265026a042408b8c0517a231042db80250f2604c4609411780be019408683e5014e02aca2d82bf021204d48a6801f0e0a1c243a6876f022e3c243c9813d2862395209ec5b7255e3a6208bc3e528b60afc08482651b42358c3c981168213099499885a9046a13d409e87b7004a4fda055c26507ca330467980250b6e08cc01780ab1776039c15f81091a5a1e4c67f813185b6)) (q (ReplayFast.packedGroup 6 0x3f2c595824705ee11a2141c4b708de414495d4017802e089e0328eb082033af42da857e802f019400b81011a12322c72d83ed1d9904062118065002e0a6c141806500560a640328551003200ac011822701020404386870f07f239643d88fdb07ba13ec27c84550bfe110416b8ed51bb2537468642d78b6e4aec7604227844e0fe472c83dd2452113c389870f0f961ec476084b708de4aec24085b702e63a4214dca8116222d0c5a38023096e16dc51342998046048608083f907ba35dc22781211d81040608080808507019400b8c57191e32344258c7a826f4aec3db876f25e5005e0328017083e3ac200bc06900ca107c75f841f0846170c1418017191204dc1fc8227a452040638787b1020104de08d85c300563f6c1ee909b00e613e422e8287044e04da141c6330c5e2a045528b43168e1c9414c84b704da1bcc14d842f0a5e10ca00bc41f08460a5c00b824399121c9c91487150e1e1d4c3d88d770f7e13bc7ed83f902034d7c76040178b860974403849f274243bc14182430202005a160c337058101ee3d887c700f50b060af835728e21e12154cfef03f902de08d8f3d08b20634422837701c9005e143802b298a464484080b7002d0a8e16d80251029083e176862509f6215a065c02505b6083c34380ca84e308641234253938e02ca070c47302ba3e42055c02504e1019607080ab04be109c92885c300ba0f3c032920927a64524211808f1d2e094c5db8d19197a334c00f803b0581094e02e804104a60a8c38d871d0e723eb49e682a9063242aa160c4750de10aa66c4943b1a8d0a8e6da8bf31c6e0cc46aa40ab81c2170c05593d300c9094e7c6832f00ba0c5471b40ab80ca01740558c96840b13049ef40ab8156109c211805d1d2e094c15182051a290a8e9ee84590ff50816857804100ba3d643cc8f8d0552067c9c180230546021438a875304090aa671c91571ded0a8e6aa91571b11094e05584270552213c02083cf1eb23e340cf92450046028437640ab84a602aa13dc04105bd094e032842304a508ae01280a50455094e02e8e9701c209ec82a82530582326c639943b0e7a0a8c38f804d1f1e3162160c05d1d2e0b042138ce31a32008c93b943a8583017400187d71c6d094e213825284f7017407084271bbe0a5c006805d07ca094c13d8aa9016646a213dc05d192e017474b815b00063b92129c05d1d2e09ec02e8e97079e0104129804100ba3a5c1e7815b00061bd46c440039066201400190fa84f7316468c8cbd08ea0b5a129cc9b18c211d4311423f82be31aa070c0e100c906b617686250cf2125a070c2e100ba399412981ad01c2017464b804100ba0f3c7d78c2506d23612070c23f04f60174048842301c20cf4773423f80ba039c64b41ad84a601740d6827b08463b9402e80cf1d2e1e1c02e82c0835b094c02e827b004e284474b81ad04e608fc6ef41ad80ba094c13d802714223a5c211907d1bc638dc0d6831486f70f244344369803e02fa197c1a90da10b263fe876a84a7109c129805d02873454011805d05923b9a059c02b0236063405984591e7a119c0a1431987fe3b9a16bc337139102fe1189145267a02fc38e42c195ae2f8205fc0bf00b502ae02e8dde80cb019402e8ee280cb019416082d70082017421180231dca0e446ef406588460b0403282d7063248a4055870c8633010402e837b00461eb4719406580ba3b9c03282c105ae094c197805d0b860c64853870d1eb23d74136849f1d2e1e6438a875300420812197c2c105ae010402e842306d20e2c1978e328717108c1bdc05d1dc90da62a98d551b12008c34642d780ba0b5c87e8c9681573d640558f8c86ab057c19b81af06a90c56020805d22ae3e3c6f1420585b61efc29b820485bf06841aa42d780ba0194732425380ba3992032c05d1dc60b0418a806505ae0174020802f05be3a5c56b825318550c5618a82c106d23ed4119805d13a23a5c020805d20d62a221b4c2c1067b0c6401282c8863301746c243158582019413d4253a28a09cc38d871f1f061d1c12983371bca108c0738ef71c7206a425d92c086271d3410742df93a20c5c3c98d8b1c720b7c6f242e180ba109c68a42dd849221e216cc3ff17450b5e20c827a859716d497b42c9846601048a282730e361c743a6879d04124bdc29792ac858f149492a42c1884e1064154c05d1a290a8e02e83e51742327411c914d003e1c143a6820909de4d2a14cc4630a76116a144cb291ca909961328c2b04ca08cc600427b80ba325a132c231047239aa128c5a907e908d65e4817317a1088e5f1815d0a31082e0fd81ff05460b020fbc4dd10b1069e2d88578833311640cc878c828f19942798556822305ec7f740f38b7e4422053c5bf046901ee25b949880bf0fec652405d80ba01ec02f82650221017602e80a7229a1c0c0a383fb1f5a1ecc079842e828f082c088c05d014e07b408840a780f6017c5d1807b00be088c13281f70082029c03d805d07f6017c1e783e526be28640a387af057e3d647c69119033e31b48588c63034e206464280a126e9044603d8110814f01ec02f80a7174508d633981b1a212135c12840a783ee08d41f280a7057e01742ce804100f60fec02f8ca9143209ea053c07b00be328402f807b00ba08d42d985910362029c655827f8ce644241e084d709f61bac7d28fa104a2) (ReplayFast.packedGroup 6 0x1a2c1d843bb8d520dd21d8c5a10d5200541d886fd123d0ec600a85a10d520ec448f823f871a08fa1d8d233123d0d861d890fd097a00542f08ca881831234244863f10b605f40fa83611092039445f80c11b310ede1a38132876316cc00a8f18840b06a49ae915d04090e9e25e89028747168c345839184ea0d5a1c5d3c908ea37820e0c6a52656070429a43578a960d5c7ba4387851e22b21b8d10524510da62a5827d1e9e0d5e3fb858886ab008c9dd43538a96192a13dc24904ca221a00bc01704f60d4c73540bf8d9602fc1aa86c90d7628fa1aac0bf0d96285c3598a1286a7168c77f434f8b4239da13dc59b0b6a39b200bc5b9002e1684744424384f6090c48d86b3123d09ee48489050d62240a0a9c15304f5088e03e8222846b4c7411a434d84621f6215bc2b70af9044e24d811283e707cc37f40af893602ba05ac59901690cf62cf82fe849b012412641f3a0fa07ca198c8ef11e214844764319857e389218ac15b02da3512189c89b0aea2272186c32f29a6338a11fc23f061a1b0c3638920861b238c35e88e485ef4174344881d0d92248a178d3170dc50b8629684bf283109be48d891f0d562472121c6c50d6e248a0bec17d04861b1c35c89228487246c35a891e847f247448d86c111c1089e46488db069e241a066c925019a20b447141af82663a8c3448924835b24a44df89ef13a6182408a417d91c2238c35888e6826724fc1a6834f06a622d2080ce97295e08fc64c40bf8d9628bc51686b51419005600a841f044d023e04782f3070e1cd41b9408f86e20dbc190873480cb00d49378719012900560808133019e107c0808133002a019404780bf181e308c5ff82330b6e109c5da92f3236e182c3b584ef06262f2a05fc01500ca0404099841f011e0924211801f084e02fc0be8239080206b42db826f236d06b672e8dbb139633b20bece911daa376468687871cbd02fe032841f020204cc2118427003e00540478249030a02fc11c840102fa16dc8db8fa91496158c1ea899a82fb100472e8ced257249bc15f8fad149e1ecca528e78817f061400f82491d22343472f803504623ebc6be81ad05b620d405f408f88464824213808f04be141415f81cf2292090c6108bdf176a06bc0be4243803e090c11c82e105e2100495c42f199762b8466842e19af6375c3948d0a859b4d04940943a84ff042c01a880884873b546ec8ae11af904ce080813304c23ea2099c41f0266090a0becbdf181e3f343dd41338846109c20f8101002a019474582cd026501ee03d935e826705f472d8d0902663b320becfa905c209240be82f104fe00d409083551bb109fe2b18ced04fe3432170c2e105160afa178cd0b1cba3b543e880350b6e4be20bec01f26964a4c3b3844f07f20bc49af83c70f6605f40b88fad24de32ea178cd0b268a3972170c4c525f646dc27782e10e961d4c7ac87b7085e1004686935d1da90b8606c87bf1af9015e3a9872d00ad0b7e7ff84b70a4505f6118823905bd021e016817d010d0b7e73e8e5502e2359a16bc4c5285d0b3687e8100853709cc98d4101883e040411342878d52136a13fc2311199090e0328015183904e65df8be9252a305a053c4b70272008c05340f3804603ca0efc4c518e9040620f8100836b05c4a6a4101884e00540328c89020206d403282451a0d06d60328c1c827312dc988412186d61004222410180ca3b0a00ac427002903fe1db8fc90dc503ce7f580a7944e14bc29e86f2802b107c0328eb100ca00540538d070846019476182bf00ca396476085b7046609cc23b40a7802a019492880a701fe0b3475882bf1912008c0408d0701e63afa07fc0a724a2005403280ff1a0a321c74b8dd11c4a133c01180850e2a1c343b18f55027103fe0329251014e005415f8c8900460204683870d1eaa1c543b18e8b0272374a079c70d1eaa3d644018dd2814f494400a8065014e03fc0bf8eb1057e097416685c300ca108c3b084dd15f6276c49c80f302d23b340808ed281ff029c00a80651d620afc12e82cd24a2170c032802b08461d8426e8afb06ea276c4ee80f300463fac09085391d9903ce64785b31929029e9288065014e3ac400a82bf00ca00a40c0842315f6322401180811fd6289c38a871307f21d4c3e583dd089e31dc7668e911daa05cc7ab4047805203fc02340a780ca3ac400a806524a20a5c2118243057e019492880a7102206d40128c891fd6289c1fc8fdb1d9213bc2d987711d21029e6bb80f31ff21c3c0538e8b0f623b0476182a3277d03ce6418c8b01e6029c2e041b598be35f46c18101804606d2053c7530e2a3fe46444015883e019400a842301ce41f40c492511cb23afc6838dd31aee126476040178b6e187200ac41f002e00ac032801503be395c6828c871d6e2cdc59c8233014e04020efcb3d0056154400c80a71912108c0118ec91d8606d6040870f0f6216cc21984bd1d81029e07985bf014e135c33984fb03be0f7200ac01700ca01a47588c89167a170c9e980b7041e00ac2e1827f0be24f4c05b80231aee0a6c22b8451050e3f6c2b483f90cda183c2448feb275217fc00a80f910ba1b147644015836a4e3c8d08013002a0bc4276850d06190a1e2e1802b07aa464484d8301050e1a747ea858e8537008c015885707ba0fe47f584b50922159c44882db0421005e20f80168533))) (q (q (ReplayFast.packedGroup 6 0x1c3c75f90a71aed0ba602e80150236012c1b682e90b6e10cc3d8910f00ba0d82174c05d11163b72127c04f049e0ba41ac8d5f1cf2008426b8673022a12449cd8e97089e36f407c80a505b645021acc24f009e0ba47768ee71b0a135c339811509224e6c74b844f01f2377c183d109014a13bc06542e99e7a046c22c91831172063427d825301ca0be43178b6300da3f42127c24f1cc90b8675881ad805610149a4938109f606b422f424f849e013c01580151dd63b9c2cf81e51a2a1084758850112260a6696f850f15320f8a025c40526924e04595804b08aa13e47a083f708d60c1c14c424f8236013c00a8eeb1dce167c0f28d1508424184758824f26d1089e7398e6f1cee12dc9e741e584ee152c88794810e360d6a09fc0a502ae4d9a04bc7c10105013e04b804f1ce9025e04b804f07ea027621083be812f111423e804f079a025c6788e65005e38440d4809d233e3ebc0e7812308ce20fa04ec0fb077d025e0278cf108fa13741e6804f088a025c70882e103523edc7d4886d039e13f457e878325f604fc72a835905d2089a04bc47d088a013c1e68b171626383c7338cef0976025c74b84dd0f0610ba04bc4bb08de4aac04b87c50a8a2b8a04bc1a908de4aac0b587c50f9e3d643d28ae30e92455c97080970962151c0f2803f24620e0c04e447d8bca111223cccf71e9e3a2223bc4011ce50eb62a483ad010111a60c581fe888b013c22244679c22300c0858d60888b1114732846598fe39cc3a28c02888b399440b83bf80ba39620fcc4d703de05ec0db945103f207ec1df872e87f70fec72c44298b2614221fac04f1cc908563b787d51eb208520d1cbaf03462eb21f5c05d18ad0ef66e992951d150d26133834906dd0eee01a89e0876341f464b435b80023dfa180c71b012d04f61ad85c880f70174767404f827a01ec02782df80ba3b120e9cf17080230da09ec817009e01eca02807b0492221c1188233189d01ee02783cd05be01ec18083b103a60eec83e82bf00ba12fc09e43bba0fa0afc2d893bf0f721d2402e84bf20724b1c213890309164a4c2778acd1d2a4a646ee43b1809e0ec41dd43a789ea3c1a16fc0fb00f70c0402783cd05be01ec7dc805d183a0afc25f83a7057e16c49df87b31f5a01743b38f3d07f24a7c6bb407b85be0c0402783cd0762017475f82bf0b6212fc1d3876725260fe422784dd00f50ec62f28300827b0d74683407b907628ac03d855502790eb6002813c874f13bc95343898ece4a4c22783f9064d0de602e836d896e3afa16fc30101d20b7a1adc8010956469a1a5cc3504e621f216fc2df009e0f34124834b06ba15242d892a706b60d9e27a8bbe86b708c441b813d1a3d0d2e25b8247269a3c1a16fc301009e0f342f285b1049201441fc82df09ba20ec4cf944302690c8e11984f504110c3602e8c8886030ef402742b587f23fec5e7427b897e2fd2126d34d1949091e25b8c30835b012c1b6411589ae064c1dc806d250a4c240ff404f809e3ba205dc0bb0431044e237854913c200243bb404f88ca013a06ac2730939013e13d8465102e044c02780c39f6e039c83e818f1d2e01be77181e91bbd019e01593ab15320f82027c04f00cd01b626b86770f79019e13389e309ea3b9a027c04f02260f54033806f0185019e033846700da030e7738267046625d2036c0551f92035498f80c304d63bb4942806d192d035605e8267139e24a44f789d30c0e0452036cfc90452015498f80c304d63b8c6c2806d02de0d9c41e406d8696076477683b91f3a238448e83791235019e2f48ac2809f3f6c0d685e709ce013c0338fa1074d019e007804f835a139c27485f9025213bc015811301aa3fec1ee844f048e04640338f6f00da494c18080a10176013c214858f06b6050474b8ee7192e36140b680ca809f06dc027424780560fbc23440d5835a00ac08980d502362a641ee40d5805647440d685f9056a2a6418680d506460934123430d817a119c02a83ea835b00ac1f040c3939e24a44df80c303590ade2228c9883e30fd4630411388ca38cc1d8811308ee3ebc09184131091044e232811281f74d249c0841f075901ce022802f01f6411c0398ff7060e3dba0e8c38903e1044e1d883cd005e3edc7d48113233e3ebc0cd8e9703a241ac47041d1856e1e9c0e88f4710e201c4022830c88ef0f34089c4dd0226240a234c3ed192d0ec664b83b11dcd11962d58ee688c711bc0b484bb253511767ea821f0b79116e0b1892688a7196c9cd43338666049a222c5031a2d10be0e7830d10d9104ea248c2487eb140c65e43ef808a01ca1f6c5031a29000e0ae800287d7099c0d643e9896a4962089c1131c650f361e68e7087b30fec76043cd9e223b942d883d9079a09242d88c470fa2221a1eccee500ba205c76043d79a42140c65143cd849208cc443405180a200bc3b393ab23824342103c755040d0f2602e8e5c878f017476043bd8b620d8a1ddc5b106fb137416f8902842b16642a28277088e0df47bf88011f02469c9808587042a138c01e838505dd0ec627a82330b56008c5c943a788a63b9a1b0c5e119250d3e74a82db1b010a1e9c083ad269103061d386a909c2005435483610dfa0d3c9d783a7002a1aa41b086fd069e0a1c33c80c0874f0d3c1d34361802a0d3c35483bb047e09ba1a7c361002a16e41a7436186c2) (ReplayFast.packedGroup 6 0x3bd2035c01908424f549e083f9084a1e5c74b806b0032108400b81a7025614d2035ceb51df601ac6f1412b833e04aa0d3d04905e60aca095ceeb1d623b9c6ef930b0e1a3d543cc951922dd03ee213801981f6006204dc1ad00971074025401980320efc00c8e6480ef005440b401981f60062027c4052721006600b85910032175c027807720fa030426b8673273641040d3805d1d160174095809a83e308cc16d82c9054904ae02e83150af20fe47638fdb1f3213bc11987711af901de00b80190bae013c03b812b034f341c02e804e825701747458591034e039c7d4820f0ac61594147827325262284458812b06a20d1c45141a7834e017404d41a780ba03167618abd1d8d01de02780170032164408d8fb506c2017403b809b80be324c314843080ef0174015806f80ee3b1a027c0170032175c0608e97009e41f433984d7273641046c28d15192e008407c8ddf010a1c543b1806f04ae3aea037c0f92205013e68a8e97002e00642eb8591009e325c0738fb51f52083c2b18565252604ac1a3806f1aea3aec6e880a5260e3aca041c35b1b1d01be062813304ee0e6c933404f9dc63a5c0b981e507ed006600c804f04de005400c804f00ba0c340738ec51d16017475f81e91ba5013e00c83b1002a3ba400c8e97192e039c0374019802e0054060801900ba026c02782df1d1601742c8808302da140c65d408389ae017404185790e2a1c341fc8d070fd63f6c27784230abe196c9cd83bd1d81026e02e809b19f6140c74f409b80ba3b1402e809b034d006600b80c10032013c00a8ee91d2e01f41a7816d03e10d3e26b80830e2a1fac1a78d05079e0d8c32d939b0846334ca128d1886c716447e7434f81061c347aa8f5909ae01f421186af1d623b940bd92151f1a163499d83f2809f135c08d81ef138e3cf422c818d12aa51b407286db03f63fbc7e84019802a01f40278e97002e16441a78ee71a2a3ac421180191dc90d3e00a8ee880db01b48e3426fa0fa0c32127c05d191d0856011902b0e2a1d4ca1841c180da02020d5c24f1d2d03c636c92ee8183176c00a85d880db1c5410a870c803311bc02081731f26020c04b87150e1a128c3f5879907e2515c28e9242802f005c0368015050d005e00b8e5900ba399400bc06d002e03c42128019018210941e340f181e20d8400b40f180da00540488019002e01747638277069d005e03680f10056006435485f10356005400b8d15008a10940e0824304de05f433d86a103ea44f403840f1835601b400a80190d52005c68a84250a2203c21a7c0150d52005c1c341ab812201b400a80190d52005c0d580e71f6a184474b828f069d06ae0d58363190e0cf464e436383ca06ae00a8c9f03563bfa03bd51307f201da1a7c0c504ee168c45640c59d7637a40628d8e860f4b3c7c0406d81f60c1c03682de860f01b4774405f80be3222036c5e500d90836106841125c610b2036c817060e01b41df43079cca01b60368c97003216bc77380c3004647ba061c2331dcd01b600c85b906c50066061806d0032109407d8360831333540f48cfc81870c1c00c806d0186184407d8fb5084a01741b88015051e062410788ad117e09dc1a7437180ba039c83e8ebf00ba18446e98e8b03d23b121b0c05d1a0d0c5e2d285b71a75030e03680c3002a0a1c1df806d0186005402e8287191201741b88ec680ef09dc2d292291f3a1c341148f5900ee00cc7bf41898b4a16dc76e40c3860e01b400c818900da0064061801900da140c20e805d084a341a183c01900da017420e8e58834f140c6844189883a0b7a061c41d0619026e2d8866725fe05cc80387150e2610443f587cb034e1214a2b83f9013501b673283830186009c18b8e970312039c00a907d01f6083c183806d06c23aca061c38320fa006477186111d2e3ed407380c31bce3634052930708463c0a1fbd1031d750e0e7328c970032109468a838303ca3baa0ddc1bb02f207ea1c1c42300310ade08d8468809f3bcc15b8e66803303ec02780192072063c0a5907d0312039c00a83831caa0f6473d8e811ac6370423a950e87b3395473b8e59079301ac6df4383809e00541c180192072063c83e8189041e0f241c585a507b201742218e8c87b335e419e8d9e8793062481c818f041e039c17483d907920fd602e8e8a879316941fa83c928aa0b6c41c43f580d60cf46f743d99ade0f646a283c9081a51521ecc06b1a910f3602e8ebe879311cc2378dd6871701747684383809e006481c818f029641f40c480e7002a3a5c1c18e6d1cd236f46af878f07164b321c1c04f002a006481c818f1d2e41f40c480e7049d0d86036833d1de10d6e19e8d8a860f3bd46c78de90a82110a127ceeb1dc601b66c28ddf014a4c1a00cc04f002a0a1c00c830d00d9089e02e8c9280db006464b404b8236012a00cc04f049e089c00c8e79022a098c8944019802a0a1c0598551003201740368ec91aee135c339811509224e6c745844f01f20c1c6e942e980ba3b1a059c05d1d8501b679e811b08b2460c0c680b301ca0be43178b4d00da46ea113c24f009e0054174835b035a0f2473983fb1cde089c6b0816f0f62008483c435b809e005408d804b049e0ba472c805d049d0ba602e82e906b206b4760435980ba005408d804b1daa3b641ec863485d3017417481ad06da3b0c2db84330f62)) (q (ReplayFast.packedGroup 6 0x3ea412d828b005e02240a584250482165c25b8b3f0201030e23d842b0186010c08c90fd1f6a102c0864119818603c4212854b07fa0f3c652859d021f5114651406b821601aa061c0f108f610ac0958119057e225c64490fd0186043a08cc12b02323222095c2b11911046687e828b021f3a7c0378dda81e3006c078409f8a9609549d2826d066a027c0098148821b17dc3b340f1a39a03c2083c05d1a0e017426f8ec281f743f464440f180ba072c76140398072108417484270071030e21284dd25f6048c423810b1aed030611c8e50810701740784071885603c2022c1e91d2100e601c8071008a020a05dcea103d237ca041cca900f3091478c4045885600540228079084600d40908f1080f310ac05d4045808a1d1420f80b2808b10ac00a8039194e00e402240718072020c62d87451a4501161678ca4807300bc02290fd05163ed49648fb7029600e474f8057006a37c42758d9680af33646638473003a029409d840d05b61cfc39d80570de100e601792c9051603046e380391bdd01160228071018613140418b8d230a0fe438d93ab0f8e22ca038c04500e201e447d8d57014603060f482e680f323ec720801d11f611cc20085a915f22b4c96a84310426041c08787b11fbe1ce48468b030a9246ac0a383d307a20ce2038c07919ca348c0388cbf014633f203ccce51a46042c03187d2808b011403c8df3085600546f84079818201e401a80fb021a4bec6ae410d885600542118e510242393207dc079021a03ec97d8dac821b10ac00a8f1701f700d420091f30f663eb41b5407980f24bec66440f1802a3b12062cd11002a343a060c0830182030e722842b002a390a060c01d08561314085929108023c6405dc0151e2d020e6938079885600546924071898a16a43e987b10f8e3f7c08f404580e236d426280790cce05ac0228dee80f336d403c80831bdd01e603c80a31a91020e085801d098a10049488cd480e306949c2803900e2059c72080390cce131427883f905861ccc6ca40718072390400e84c5021613c41fc92911a4501be239854b287a1d8c206877880d7072c031d1e50611012e2378ae2808b10042d4820c807310042d4882e806f042c2628171062210043d787b30f7225147d687492156018c7b181e7001200e401b823d073a4f2c0d94019808a0f0c0e88070802f006400b80c10282012c037806b0032184418681ad00321844035806f102e0c32025c083102e0054025409b9f063dd4654408380d60064308830d00df006400b80c10282005c04d806f0106175c03581ad077d026e03780170106175c035804b077d01be00b80c10032050400b80830bae026c0358017010601bc212805d0b220314683406f80de01ac00b80830bae164402e85e1017604ac1b683f9021a3b5205dc5e100ba3b1c6838379157a3b52037c06b00ba005c041802b0b22046c05d842500de341a05dc0170106175c035805d06b23b1c1b6888a8107006430880170182005405d8817010601ac02e8e5f1cc20fec36f40bb877202ea041c42700d6005400c80170b22108c02e86111d8a0f5c1bc85e080d7005c00c86110b2201ac0418c7d190e327406185d7193e012c9c08c6109de08cc01293568187020c00c861100d601dc643408380d654747328017018200640a080170106175c035859101363aec75b8abd1a0902ee0c9867709ae4e6c82080c28107005403588171a0a140c75c406b80d600643088c9680d7399400c80170182050405d806b084a020c77b833d1df5020e03580831de20cf477a408380d6005c1e7801901820ee401580f101f604647758353010504660ae846f0236062c15b8a8b096a067c985815d0e1a1c4c7aa87cb202103ee6f4833d1bc903c605d806b0f2e06dc775853504da40941ad40e5a35a43ea061c34904ce1b9412583728177050c732406b884e00541f68ee88033030c00c842107ea030c0358017018203ec2eb801909ae19cc9cd80e520fa10842c880bb07f2017464483150af1030e7328e9700d6005c06080fb0bae41f464b80e509ae19cc9cd8d851bbe030c10a40bb808a00ac1f7807507ba3dc408c84510175039626b811b031a03c4820406b8032109421080170b2203ec2eb806b1cca039409583f902be039c1ec8e6e82bf39bc72a8d611ce205c491087b10e1e4c2c63f40e59cde109408d8fb527aa1e5c9e083f90a2a3954210802b0b22098c0d385350686039474283c91cb901ae00c8421084a005c07d85d70b2201ac7db80e71f6a4b440a585630356057c1c5805d15b23b320afc3c7020312dc237838880d700642108425002e03ec2eb806b020204ac1fc83f50b22057c113815b02be328c0af81eb02e2318a0f5d2210f6e1be423784b700560c9c22783e309de32941c08c8882bf4ea42bc805d004205cc6bc410180d6006421080fb002e4f041fc8101190a01740868e90820310849e083f90f2e1644080815b0b2210943cb93c107f2328c9ea811b0056098c0d38535068603940af8c6c81cb48843d887c708de12dc1938483089e196c1f1837701ca07ac4dc415b80ba322a080c05d0af205cc0ad8dd480d703ec00b85d70b2201ac080412b808a00ac1f780751fb60f747b784fb0ca20862080c2e11dce0bfc775406b8032108407d80170b221e5c080812b00d6327c64e82ff190d04ae7598ef105fe) (q (ReplayFast.packedGroup 6 0x30f2031c00500f2018c060842b002a15cc04980d700f63ee415f805d1afe29c46ed8729084e031206bc42b002a01747d78ece8127024c02e8427269a3432049c0d7079a3ee415f802f099601740918093030a04640ab810b08b63a2a06bcfaf0799030620f806280c301846da406380f2001403180c108563ea401790fd04b6035c74f81091f723ebc8cf82bf00ba35fc770810f1bb5042687e8fa904b63a7c0488ecf079e00ec377828b1f6a37ec0558da081af3ea412d80d71f723ebc08c802f233e3ebc08482bf02160174091884305b63a2a08cc2ed08ae177a084c05d1b0235b40848d4481af3edc0a58fa904b604ac15f805d1da2165c3ad8119084a4bec04f8ecb1af2067c25f93bf0216035a095c28b1f52096c08cc05d1da23a346ea81098eb650f2060c42100c7018c0b8409382ae01743948dd280c701e40028093021203040af8faf005e407c2658d2504be298c67288bb0232018c263912b1a51046669d8cc91a06336c2f7830880c7018c6628d0119ae043e369839f0e610306060810f0256074c53181188257043c017812b14c617140bf412ba03e1e5400f9207034204ac8cf8e0a8257407c3ca801f1fe1043e01a802f032e11848cc8f1c818300bc80f85c51c89018674f8d5b0f2a03040304109821e1714084410fa1fa3cba049c41d0126043c0d285450256057c9a987b11fbe0622095c597006a2cd426f8f0e821f00bc80f8e45005e407c09581a30996151408741a3805e407c79e84ef071e068c67541a59a4e0b3c78c4189887e348a087c189021e068e1678e52821f04ac087418999be32d467382db087e13d411c8206821f165c087801d03ba4b52049c4e504a206245bb8d2f170a024a0c4c4e526a61ec47ef83a7290505fe6f98d990e52349a03cc07902fe107c215805d002a3b1402e87451d8505fe03c842b002a0934653416b83260ed4266920081e33d84a1e407980f203c4186415780ba35da078c05d01e23b1a031c59d00c5051e0db809e80f3108403c40c98cf6064c24b4079800a051c0ab80791a3e057c00d8d2527523fac05180c880f3051c2e2807882af051c0b581470896055a0b8c05d1a0e01742e28ec682d7349c11b815f8802348a0abc1570b523c620abd3290be505262299008828f316c2e28ca8819303242ce85b31a8104862e28f0a81e707bc9cb834108ae114417582f9232215ba053d0f50d4619d41b740a38b9a085a030c0a502ae0b6c0304005800a300c00283bf0842028a031c0630869028e00280a319e203cca0480a701e710ac00a8e74814f11dc58c8b1d0125028e0028cf1000a029c20080a3083a171474240a381464d7a053c5c51d11028e01a87b11f06048423c406b8b8a39da01bce770b8a33c2002c037000a015e02e8c1c800b00dc210800500d62ee407980571872029c0a3825b0f06028c046814b029216a45f48bf917aa11cc5c681a107f243849d58f5514e9051e0798c39014e057c02b84330f623f7c1688c1081e730e42158015051618440a340a78856005461b406b800a01ac0538ba302d6057c079416b81e619049b68bf881e72fec62784c501e5029e002806b02d60014053806b174630e41da8c3702e248a40bf87150b8e22643f5946082ff008c0ed8c3a82e330dc61992bb0f621c3c1d640a780d6029c0b5cc3702bf16a461a40a780d630445d1828d186d01ae215801518710016002806b014d05260a48bf480d718443c1806b17ea2ee40a4c52917c5029e00290fd014e051e61b82e703d22f8a053c00521fa0a2c02b866b05ce10cc3d88fdf0f8e029a09dc433020f1ec4061cf831e9d029e5fa811f186d00160028ba280af13145fa4005883a001402b81cf08f60b5c21584dd10da30cc19781a280af001416b8057014e05fc061816917e900160a18057000a029e6198c35014e167495e8baa814f30d42ce8106800b029c5f38143186a167409d8433000a449c3d74143896e30ca09dc4330f621c3c3c48be2814f062c1da8573016211049bc86a7177204ec0a1844b014e31220a1c13b0b3a050c6268c33020f10cc08387ae8287097433a85cd05e20dca09dcc47020e213a09cc54504fa42e400490d6820f3d6413e83252795030e23d842b05ae07da02bc0571746107423d823500d630cc25b835480d7167461a405780ae2e8c173841d00d50226985870d1eb2152c13e880d290101ae16b842b08f61374418806b0b3a2fe45df83a9188d01ae16b817306a9015e02b803100d60f742278ba3083a11ec1118be7186612dc14184810b3a04e43e2406b88f60fe45d18223186a16742bc405782ea02c49018039089e2e8c61a8c11186616740b98282807300c486290a4806f00e40618421020e171401b861101463394691806b197d00de06181070b8a00dc02b813b083a142c6908089089e4eac1fc8cfd059a335209dccdf00de36d201bc05725f6339467e8aab155e348c01b8cbe81130a0c2ce8d2280af00bc14590fd1f6a02240a5818900ae3a7a095c4011c810466200865c821f137c6ac4107820e329426f8c5a820f041c2e286831a45041e2ce85c51a45030e2158107018604641e7804307fa043c14586110b2e1514a2284251d3607a46f6410f8232041c06180f10b2e151421283cf07fa043a08cc42b020e030c0788c890232225c0e48acc8233041c07880c31912) (ReplayFast.packedGroup 6 0x178c0eb8a8b05d5028e12e867b076a26ec0c9837301e6013412980c908ae0372047d12f05da115c42b401980f2006403dce5915b23b0a01bc4bf1d8100660628079000a00640269251006e3fec0c083f900f602dc15f80a32622315c0848c6880f708b400c4037818a006403c803709de0014026807b011e001402692510b3a034c14f8d06811f34346be80731d2101ee01b8005009a10ac33d825d01f60afc0c983b527b6023c39a931f05ea01ea07dc00524a20134080859d01f63432080c0a3000a49442f08c88806f00dc0028fdb07f20402069cc8f18be320c62b80d3004a0b6c13e807325d61d7c28f882a82030014928804d24fa1c3c7c1922901a500de2c89109006d028e00292511022028c64440d39e9e315a062c0d3003203a403c8ec5018a13bc08040c5818a040427a8c8e8203047464440e3800a41f464440dd876a064c9ed8fed01ba038c17540d380f23b1403c8005009a034c644875b1e9e341a069c881018b00147ed83f92a2901ce4328f4e8033017403c8ebf00ba041c02e807300f210ac00280d3009a005c15f813b00324db409e4019800a031403c80d3009a04ec039842b002e00ac2128fa91f6e00647db814b0856001400b84dd1f52225c15f837d11b6158c0808e9b0742397209ec005027610ac00b8897057e31ec0a18c82818b01e400280d3009a04ec039842b002e0afc09e936d018904f600280d3009a01cc9b240c58856001400b82bf18f6320c4498c9080e7017403c80d3000a01cc026813b0856005c9b682be80e70014015807326e6001403c80d3009a04f2039c079000a034c02680c5085600140268017112e04f403983f9085a1ec47c18f751cc20a1472f413d8856001400b8897111631ea08fc8652879034e03c83cd01a6047a083c0791d8d034e03c836100ba034a07dc29f191d034e08380d300f20a7c07d409d813a136a07dc42b000a03ec00b410780f2041c09e4143854e214a09ec2bf00ba04ec97886291cb104ee2d2859d1cbd04de9288c88820f01e415f80d3020e04dc02e8d0d0b3a4db209bc07901a6041c002925107d5041e0029251053e0c32069c07905d201e416f805d00f2034c15f8005020e039c308875b1e9e4e94668833719f5041e02e80791a0e017403c844b1911034e06984c500f201740838e631a220d74770410780ba01e4762805d098a01e495b85450f623f7c083843f1a19041e2628107256d034e069811f80f20ba2069c07901a6165c2ce805d1db5034e03c80d31f52096c262805d08661ec43e38fdf026e343c08f8cfa826f131409d40d380f2131421987b11f0601749b68c5704fa0a7c8d28c90818b16743bd4079850e001202bc1df194101465328bbd14c201b45e9400580a2015c00280c50a0601e202bc05d01a6108460e405180a2034c02b41199eb204f2049c27328023d9a028c05100f2034c002834b018901e60698bb880a3034c08c8137174601e47dc805101a6024a028c0c50aa201441fc8157000901e60a1800501a601e40abd2b50f623f7c41280c482870fe43b384ef01a600140628079254d04de08c80d31746108c09b80d318720014062928d0f6e1f543d88fdf0b623d9c13a93e10a3e504a09bc0c50aa20fe4028411981a630d2078cca1096e328a069c0d3000a03142a8811881a710ac07880d3236d03c620f80f0808b3b340228dd8826b08c41698d2281e303142a8800508560a5c2eb85b101e1034e27780c5000a16c430040c580ba031409a8c1c818b04d416f813501a6031209ac1710842050c09a81570856005461c8005177209dc215801502be00bc14b9373026e3dd41ab91630c521d7c7ca84a5086a3d243b483f9056a4bcc3b385c1051104de20e8c32826b10ac00a84210286001420e8135085600540af800502fe2f0c1a68137189505fe215801502be001403c817e819702940654135826a310a0abc1430842055a0bfc6290865055e215801502ae00145dc8ba3186a2af461c41578856001400a815682e3050c61b4135852e30fc09a83ca82bf00140abc5a50b6e314207fc23b01fd050e0a18421000a08c4a0285771a49050e0028421085600540a1815704624ca497a815e82af10ac00a80050842050c00282fd0c79050e2d2831726524d12095c27304ea349a08cc29704ce08c416e40d781ae3662081c23b079503fe00e82fa81e30a5c1188249110d035e0858e4481a7227c00240c580ba10ac00a8ec6813b097405386750b9a03fc081407b802a097415e4079828601e2035c337034222dc38d915b000e540412c4063830a467c0698494806f16742d08ede800b018c6018063013a018c0358005085600dc00a80e880d7018c035842b002a119473a406b80c633c4031806a800b018c0028e6e80c7018c03d8056818303c4815407b80c60014215807b1862031400a8c37005e035c2658c35179e030410840d78856005461b802f017a0ad41b284cb083a3ee406b821117c60ab461940d797f22fdc13d8284818b01ec00280631862031406b90fd186d04260d0916281af00bc26580d718a2306c5ec80c189ea030206bc545179e30d410884f5102610fa062c07b000a018c7d78c308183204c412407b80c601ec5d1842b002a30d40e68c3680f7018c03d806318720a7c5d1409384f630ca03dc421177100e606484f9007203f42264079848e))))) (q (q (q (ReplayFast.packedGroup 6 0x348c20a81bd1a0d01162b980270996467c7d7806100ee011408380db034613d408f4073811601cc9278059005e10548cf8211026604046cb8df1021e30da099cc351b2a043c6f74101820206f46bb810f1ba504060d78c1c80e703fc0ab8faf005e132c0d18f4f0ebe3d2427a80d900e6050a047c17102b61ca4080408b804e132c8cf82110366009c26582111f5e022c8cf903908121bfc9bf808f035a123c094843d068e0aec09941b38312152c03540619f5e009c045919f099640e420b84090dfe4dfc04781ad091e04a421e83470ba20aec7cf806082a3134c6c340c381861c6a035c15100d5006656c8c7e800308cc2cf801900020f1200cc23304ee167c00c406998b6019c01b80690082105c65181a9044906be2c98186835b4eac2458fb6800b001420941ab800a09920d3c0050ee506960028a528347001474b4189800a377a0bfc00516a905c60028c2c82bf001471d415b800a36320abc0051dd105160028ee4828700145e6413f800a361209ec0051dd504ee0028c2e823b00147764115800a2d3a086c00516a5041e0028cd2820300146f340ff800a3b9a07dc0051c7103ce0028eb081e300145f940e3800a309206fc005180103760028a5681b7001465e4077800a346a02ec0051a2901160028d1c804b09a40124037806e38f401b8f0701b6105406d803700ba328420b8d1f008a09dc7da802f0c22405c1958bd1187a304c9348be4808b011401b8ca11f6a0fe403b810c80bb011401b80db19423ed481c80e7082e10540c7805d01ba34ac6cf8df91e4604fc75240dd9a3e167c2b98fb5082a009c37f81f3053200cc1e280b387f208a429f852b001e4c2448a405d806e036c03b805e808b00dc06d805d19423c1c20a8fb5008a02cc60f8d791a1203fc72d40b39cde207c68f4045a1fa3afc0228f0880bb00dc78380db00ba00dc81c814b0ae63ed420a80e7082e07cc04d80330a0235e46ea8d0910c63b2a04dd37f08124b7c476405d994200de06d805d18ea00dc04d8e41016602de20a8e2681670ffc5fa409b9f5e4b1c6da903903360fe420b809b1c22339413b8d571c7e49a470d409ba072066c20b8faf258e4b442b9925110ce1bfc9bf848f091604a421e83470ba20aec7d380618d3e06ba01bc4151c8231d47d7809b18ea339401b806117e2354c07f8e0c80c3207c7084037805e132c8ca919f00c2338401b8ce880c3389c01b804100c22fea04dcc75258e102420b81cf055501767dc80db016e0172038d2e90f421c8c8cd405d80ba01c462d8573174631fc85b809b0e3501c66528c5b01b6105402e857318fe322403885010165017606d80dd194a017416c8069882a322202ec4151912135402e85cf00d210f206ecca501b60a5c00684d50ae603741fc841729123e9c655843d0b9e52249bf802b07c204a42f6869f21360ebc17b40dd81b610542b9937f08124b7c47685011911036e0028ee3000a38cc069cfb900cd006615280190ed5031627a8072816f1164a484099a0721bfc204848b0da901c626a827700e20fe420b843d18c6328c9bf8561016d01c6280859f04ee4ba43cf87a10faa1c8c2c58099082e14042b98071095a328a05bd49d2736052c7ec8c6c8167135414b840926fe10f496f85d50282318c642826b011e4b62054c0051dc5020e0028e6480f30014719407780ee396c87e8c8a80ef0f3c65090fd19e6384c6b18041005e12bc80b8e55055e3702038c6ff08124dfc99d858280d310245d18c5b0ea2030c3cd4067800a325a022c04507fe30c202fc40900cd00de2c9803680bb329c1008c5a808b08040de8bba806f06f40c38bae804b0f048ff948d041500663a68322800b011400c842700ba341c022805f008a01a4012800500ba396402e803706b901a62118018800b10ac0028025002e011415f4013876a2a2c0c5811b038a004c0df405f8856020c00c4025808a017400c802500e1015e2e38114804b006420f805d004a3b0a022c019000a10ac03b4025839a10ac00c8015008a0ac46538019083e01141588079004a015c02f8285049d009600c841f000a0114158804d18b6031405480b3000a0114158805f076a10ac03480b71522323c1e78041004a31949238a8a818b01141588ca500f2011415880f100be0a12054c0b3000a0114158805f076a10ac034804d018a2a4462e8c8f079e010401280a918c9009601291f518de05149bb80c9866a02840f140c5800a0114158804d18b602de05b82848153062c5458f3f038a004e00980a8816f01141da8005056212d464481bb056e31b43138c62816701141588079194101160228079016e00147d4842b0032005436b82df000a3ea436b83cd112e08440028fa9207210ac00c801501660fe43b393ab00ce04a47e380db25f6037c28983b68167199c0028fa90dae40e40a5820d0b5202ca05bc42b003200546538079008a006420f82bf02b602dc02e8c8f0b5211c205bc05d1905011600c841f00ba10ac00c80151d8a0174002830d00f2039c7da80190856005403383f9008a0a141b684231d8101e62158019002a001440b8005005601e4265830c80f30014026842b0032005403c82bf00ba322481c92c702963b147458d071ba61524035407980ba038a00cc07905d2017400c40a384ba19ec02693b5076a064c4dd837301e6028c18582f9060a) (ReplayFast.packedGroup 6 0x426c2f584d502f64e3a064c0cd052e00340098b7d26fe00ac277909b0192135406d8591210e052c9c780f88193004c20a8ec7082e3c4c0108f0b02de11bc0c64081814e0fe4010809f019203340098f0b1cee020420b870d02263c4a066c4191e3903261fc80a7013e03247848e75082a0c1c76240c98042032473780c702de1054237818d1cb103263348446818f105c738409f8042032c26a8417087a10642c880c7013e39c431d8ec0813f105c20c84d5087a164406380cb01923b142a58e751f021c843ea82770b0e140404f40c9819600842a280c901f2033413b853324f201046e940cd9cb236fc1e790ec8193164426a80210291031e26a80211e3a3c4c040937f0e2a44fc27787eb1be6114c2af40a787f2031c0538051804202f40488c3700a2300c61b8545012202f401080512912036c20b8591082a30ec61a8c33183a1a2c3ab85010e4e16140c987f1293a3f7ca3040c787f203040538c371806296452e806c818330c4a4480a7186e151461d85950db9029e61b80a1802630e204fcf171ce62dbc5b5806c810b4b6c054406182da087202bc01701ba04ea026c02309ea069c04240438b320bf2002c05d027a018402680e301d2010c0ab805700f2031c9278faf0346001404f405780ae068c9278067009a038c00d816b028a151421080f3079e00ec050813f0c960624a2880c927b102860f78f3d08b20624277928508ea46cc2ca811c80af034c02680c103121e5c0fc813f0eae0472021c061027a015c021409f8312043c09f405781d2018402b816b076a097433d819306e6293c0539317019a047202bc061009a038c074920900ce006c09e81a3084203cc1e7803b00ae04fc055818928a206dc050833b013d03a6030813d01d243f40ab8043015203b4097c611034503b6a2d80eb83d20622074c06700c204f40748043808603aa074c0a900c204f42a580e9034603b409f90a70e1a1094210814526a203ca076c0ff01da06240db94c681db01340718473040603ae21080f281d34bfc060871503121d8c0a340b1832e3fec22c83f901d5018609e808315b203fa02bc6311ff5009600984190315007e0748e108027004c00f84190a06020a009c41901da009414b800d003e00ac20c802300c201e420f80ff01e613d40208057004602a40bf807d0aa2429c97f8085027e068c0ae811b00260624a6b80b109b5018620c8549004a02a400f93030e1a012c0304025804a1064076c01f01c6407438a875301b203fa012c297001a007c03e85510832205c0798023079e0104076807901fe13d4012808500af1c543f587531ece31dc8e7402581fe13d42a4814b004a3d9c87191b30fc602840978f9523460622012c0ff0aa216442d3811d09ae015c01240ed80820f3c01192290fae1c5438681890ec63d648b080ec8373106400b40e99cde29dc738404588aa0f7200fc419008a019c0748083002e007c07140e99f7206e4054401f803e08c49a28737037d011620c855100ce152407480a9008a205c0dc80f3068a020a022c0e3008a068c333814301fd011607180790f061f8402241b98562068c33381e903124bec09f865309ea03fa074c55101d200bc03c85510996068c0dc800503120ab4030c4230289001603c8faf027e048c0028060837300bc26581a3102e467c7d780f3031206ac09f41ad839e06b2076c0ed0dd906361e780e4831700540ab414da126053209bc415026d041608281fa829b1f8c0dd40f5814a05340d080f48073271c22c8f3d031a00e20bad1730d021c54292851f283d02c608d8175216a171c1e081b90162046c14b800d0fea42f4162818b04d1041608281fe8317062c17141bf84124d8486341bd8036407411d906924dd06ee32f85a70aad06ce9bf86ff09f6117a0d6c29710da134c446837a80d701ac0d141ab879e08aa06cc4f501b105c60b38c1282a70cdc0a9415f80b205c207dc15f0b32024c277938101f5069e7a69334816702cc00788852612149c44441a5a25e0bb431292928337472c38d915a81f7057c07d8318831f0f9c49d40fb835e03ea0b8d25100bd056e0c7924c81a325f433380d0828713d400f8239229d04d62a2939481d7007c075413383aa02a208fc31d0e3504662e5947e81bf0f3c23640dd81be03740d281c102e102760c583b50052004c04e82b6820f0f3c239815d0f121a043868f590eee160440d4105820a067c00d92068203067c9c1832e80a3020438a870d0faa046420b805081b7135421e40cb882a005a04cc02b08120f842f6909a811f106400a408b806e0004034407787420a82030c1850346018422d4073803e00d4118912280c30bb430f862527d9011609f87290311000602280011a46018403984151a0e07b45dc40619a4601746789039258e40b437f937f0296066c66a8cbf089e13bc0658cfc80030114017806100022844039841500ee39cc61a8e9d04ee08c485b83a114bd01de508807704ee167c1958c11183a0e849334077980607b472c4073849215cc0d5828f034e21ea000c06100e610540008e731e2e04d461a400180ee00041198c371d8a007c7cb40779cea300c0de8e5880e7092401785730356175c4438faf233e1dfc2c9808e80c303a404c802f01d228440d1808301fe3ebc13b859f046604fc97b8163000e07c2022d0fd00e6011402e8bb91a4a)) (q (ReplayFast.packedGroup 6 0x212010c021087501fe01980111c4d00ce0288011017a027c05c807f006601041878ec1183a06a49bf802b08ba01d48298ec323a221ac437852710e502e601a807f80fe29f404a407f84fa01fa057c5451ef1029e1ff81c2813f105c028407f82c20144010841708323c4c3478ec680e31064028406da3123962028c015053e04f2008c0510022019609e80158026062a008c015006a0084008806d002601940388f0b0a6639ba038c06d0896429c032806d002639dc14d801480cb01b4009801100ca5224038816f214e1c4c3e5807f1e420e5c040c4171e2501fe225806c80e3004c2258f0a80db0044036801508320482036c417002a429c3868f5900da10647b2406d802a429c3868f5900da01c45048e7480e3023c3ee809e80db0054853870d1eb2206c13687130f961e6403282972912106403680810e4e10540da8f211e361d44764406d8fba3c72030c4731bd9004600a84190022067c414871b0e1e01fc00a84190022067c41487210ede1c6c38784d502f60184a3c8a4f0c9a3a843938ea304ee168c97e406180e2106478e8011002a067c414871d0f3a105476287511e2d0046038841700da13540328015006a01840088df100fe1c347ac8f7f015e36fa03fc0f91f55004626a829d273605eca1a924521ea195c00880b901fa0f7c03f8b6923223c4203fc657043a05b403f835f12c501fe74f8b2d232101866f98f1d1e2651e40bd9435248a3a8487a80fd00c101c626a80712736196c032802101b6164428b40718026105c0368015004203e4053807f0e1a1e6420a8def0ea2374a036c02102aa01fc00a8b5d025a1c343cc806d00e2004c20b80a680e300545ae870d0f3201b409684171e22023c053406d80da1d4403840af8b9e036a038c417082a3b02036c4171e1d019603680651e2e004c2258f1880db005421b806d07f206f2036c065002a01c40578e75002600847378e7702de01b2057c06507f2005401080af083202fc20182110182031c30a8ebe818f10a430a8ec481833c2c78e8ec70cce05d485340bf88060ed420c80af07f200540108417020a05e405380bf16ba3c140838ec0817f18546e940a7814e3c4a057c3f9002a052c0b680bf042101c6032801500e2052c07c816d015e08441fc80bf876a0412057d215273639d472a8013067e05442b582911cf24d64121407180e210641fc8015004201fc387841721063c4c0bd80a796ba37ca038c06507f20054201861508963b12036c07f0e1a1e643a884031cb1019602883f9080601b400a806503863b0a032c5cf083200540108f19229a08e4032870504da1c3c24f864f1d4101b600a803500da01c411c90750e063d6420c809f941239da038d1211cb101b620c8f1880a3171400ac01500da10240388051002a01b420c84170232027c20a843d096a1354053937f0dfe13ec96f844f017e196c2a580c1015e3b2406f8f0c81834b6c78240bf802a027c21e84d500e24b6c78340a7813e014400a806d0ada02f420c8417023210f426a8071014e3e9c37f802b0366112405f86ad25b63c3205fc1f5001e144c1948270814f1a7c2fa81b28147046420b84190aa2076413b80a3071a4cac91986fd0726229445888af0756228a051c4150232106413b843d01223e9c0518f1b26fe167c96f80848147168c0be88ad10162a3a04fc01500da0144038809782323e9c2e7841708320a1c9bf86ff25be158c2b0933b012e031c72c8e791ce61a2c280857b12322454360838d11bd025e13b809715b23c6a04bc88f26560c4a042c3311236149c4894071802a01b402884190812046479082871d8e010437f844f082e3c4c78c80711cee173c06d843d07d23c2a038c27304660b2a036c01500da106461c406d80da0054028802100e23044601816d220d01c62e78417082a30cc60e8211079e52ac61880db07f201c461a40818b9e127a036c051002a0244036825d0b9e4e8424f821b1f7a023c14a406d80a2300c0f28057811e30e200ac0e300a2005409e8051002e015c00a8287052e0034051808480af03fc00a828701e6061c0d1801705b602f410780ff002a0a1c079850102fe015c1fc92e90f361d34151405780560a5c006909b1fb60bcc27d845d0c8a282c29c8a0680a30084028806d0ae6015c04080e3012e047404f81a3014e164c07f40a78c9e1c343cc85450ae629242778fdb050e0fe407992e901fd027e0a08084812f15142b986a90b2a1d5c0d183b5012e1b740548193013e122419681fb0d9e174c05f409f8eae068c2ca81931fda05143458368812f1d5c0d185950a8a025c32d865f0152215c9bd84ef01d1025e2ca857301fe0a1c079802b0a8a0f7442b83f909de4ba47eb8556810301440ab406d80a2055c028801302790146036801300a2020461c8409082e1bfc20a80c91e26113c99d8ec7013e3c2c0b7846f11d24a6c251809680db0334028c051186e102420a80d31d8a39d404f8f81259e3c22028c081014e296452e806d1806014418782011869014602880c0814f151401080a70812027c9bf841509de111c0638e6f1cb24d440b790fa814f102406e408187f2029c04080c901a603762a280bd0bd64dfc2778297001a036c2c8809901ba0cfc074c0f91fa50376524821081a7032420a8ec5082e3c4405e827d01a603e47ec8df081a72dd414b800d0056) (ReplayFast.packedGroup 6 0x366413f80291e2500ae004800708f6057c0048033000e4b4481c802b00961054016803f009e3b1c750801f803e3c62027c00708f6023c2f5404b84c2060c6f880131be500ae0048007082a00cc01681d908f604b4239819d005603d476380131d8900fe20c8e76806700b40848033007e001c20a806c807f00fc87e800880934b0c1728321058900fe019802d03b200240038049007e39d402c81671b2e1c9c16d804b0f46048c0d2884280970024003847b02bd00fe01f8029005a39c423781a9027100fe2a2802d0012059c3938029007e001c20a91891d810126019802d03b20024003847b1b7e010602c82b8807308c403b40338a960a5c0038415068a01ea016c033005a002400380391e2e12bc74e8fb51b2a00bc20a90171d8606ac6f74039801200cc3088039005a3a7201ec02f254100e60198039005a07a46f7403985160022019ce41005b001c0168039007a00cc23784171c7d00ce0168039007a154402385010b260f3c004800708f6088484c8bf504ee00cc02f403d8012001c020803d07f2105c2a2802f07be405c27793350fc62b749a8806080830024009802f0c22405c05d403d801201048458a410f3609dc7ef803d0cce01163088726807b164ca164039805a001c05b8009005e001c80b831f082a374c0f48e8a805b00e401680070832004201cc02d00820f3c0038085001200bc0038fb5202e0c7c20c8d991be602ac750402d805a0f3c02080391c86002401790171be2184474f8fb50156365a01cc50100820f3c1f2800921fa00e4708859f21fa44447084039800e002487e802f0ae611ec0488fb5202e0c7c14c8fa9051e00e42cf8277065627fc2e585630aca4dfc5018c110cc630ea01cce551ac202ac6df402d8012001c01690fd082a01ea019cfb500b23842016c007082a3b1200cc7c50fc6071c1ed84a88013000c0168c750052328c0d4846f001200646548139194d00b60018009003232a46538545000e00b45d18409082e10549bf8ca3191213bc23786cd26a21fc43f181c71956522463f8ca504ee140409a402d800e000c0048ca7003232a40148ca308de000c20a8c8904423292014c417000d00660018013194d002600480178832001a004c003194a000c00b80090031005e0018ca88013000c00480251951002613e8007232e000c01a8041026e2e8a003c0070006019a003c065002e001c00484af2286068c0bb806f031100260ab8007025e001c14580ea800f0024003801708f60ae2004c007027e00240d1801700ca03fc13e854b0052494406281568053038c01a86908013059c00b400780f2002497d8065000e0622004c02902ad001e00380090066001a014c02d002e274412f925108c2068c043814b01c601e401a806504fa025438d8739290e062200bc01725f600e200bc03900ca00a400b8157031201e44e8854b00d5005e041803900ca005c0ab818901c6274485b811f034500a60418029002e0eec071402980ca020c2a28277007a00a40c4403d80ca020c2cc855101f60bf4078400788e615140cd8053000e1d04a6540398106019413b803d0072068c00a809100f20e8409f82db051e229407b88a0807f4aac02587c4807b005c01e803501c500f6041806501863dfa01cc03900f200f42578156807301940418277002a024409f81650072062405281a129963d4c8d3403d810601942cc810d022a44448cc91890722024c06a916309c600fc01e8385045e0bba01cc18310a100a601480090067002c8b340298342472c180401f84e63d7438e879d00820e8454492670a7a0b1a008c4151d8d000e0018032801f00c40228b888007003c0328419000639140078065083201c404040038006003c0328419002236642038f191d8e0f3c00f8f1d0a924dfc204902d082e13bca448f0b1e260534790401f801e019400185cf083200446cc802316fa1bfc204902d089e103c21e8f0b1be612d4070400f80060a5c00680110ae6003c09f817f003e013c07980ff035e055c01c809d015208440b98088803f003c03c800f002204fc13e854b22c62a740d080a903020622007c00f00524dfc277840900463d3c3af8f49041208a428d8074801f004420a91891aed000e00780650006003c00f808f0101011e72180131c89007e06680130101003e00181e51ce2105c04140038022126c02880031ac210249bf86ff205a13bc2278e6f003e11bc065811b2062396499d8047001e012410f84191cee015c73a8097023239cc9d68e7880af106473b80111ac22c7c0068add0fc6071c0578e790e4e13641d982b68007014403f805703ca000c042402b9b32004c6cb40038022032c9bf84ef0056102420c8d991d8e48a408d80030e2a003c6f9875304520b54a6740858832391202bc07f00a200449bf84ef010a111c02b809b1aae40b471e409b8812025c0514085810a40b47858013011e015a042cd990372355a03fc051273a1064038c0111b321bfc816844f14ee3c2a02bcd97205a3c22028c015027a020c13b828701fe03cc2cf864880670a7c01980251e3204f420a80a71d8d00ce0508057186d0046008841500a1008626080ac80230044019802100e23912010c5c5002200cc5fa802126fe0142010c03300a2004403f80211c22106472284090dfe00ac22e8e410a02026c05991d1122a0a0429c8e430b9e))) (q (q (ReplayFast.packedGroup 6 0x106420a801d00221f8c001855d0cb65272001c4ef26fe000a008c0110fda1c5c3f483cf004e02040238b0b138e0142013c417205a02448bc808c803b02240278077009a40b407c8078802300440428b0b082e0192008c1930282527402f8ffc8013023c03190fd0022004c2b9828f00110046009801d03b201f401b8029004200747da8261082a00bc00890170ae63dd4013875f260e1e740528047012e01a2014c26100421054008801d01ce102420b8119005200d413a833d058201fa01ac3a300a500761308021082a004c00e8011074209d47ba8f950ed200e42cf905a803b008420a804b067a0072014c035067a0122013c07f067a01ea008c05b067a0172005c47b00fa00a2000c001013e46d408b80018026009c0ec800108f6151402c800b082e00f4048808b09764fcc3e6840300f1002e01381d9000211ec01e8727004e151400880010082042c333800b082e050c029400ba5561f143e4800b0e5a52ca020c1d908f6105c01e8051013612ec9f9830f0f9900f602c81670571009e0088027005e405c038803d02ce010c037403d8022009c017901700e2000402b866702860072013c0110002009c01e847b008201cc0224041808201ba039c0010cce1514039855b0b2600e2039c001128a1f8a01ec081010636d40ad80870cce050c03d40278002004401380811b6a01ec308808712fa1f8c3cc8751082a01fa013c02700da02940008011007a18449838072807b00040ac8473014200f4308805a807b00044be80d10fc6113c56e803d009d0286000815908e6088430880a101a2113c01792a100e9028620a805c804f009c00084730022011c0348221082a01e2013cfb500d9000603e80370002001a008c011004e01b202fc5930b2a00d2008c05500220084204805f02621d9a02fc02108f6057c00940278042009c2a88fb5203e017a008c0010021027e01c80b50806102408180768017002ca1c409d8a922e6c168400380060d9a04dc00304f1025e0018618812b000c66a40938006343a048c003198502360018cb28117000c65c408980063442043c003199d02160018cda8107000c666408180062eb203fc00319a101ee0018cd680f3000c65d407780062ed203ac0031a0d01ce0018bb280e3000c5d7406f80063372036c00319c901ae0018c5a80d3000c6624067800632fa032c0031a6d018e0018d2680c3000c67e405d800633ea02dc0031a01015e0018cde80a7000c699405180062ef2027c0031a19012e0018ce08093000c689404780062eaa01cc0031a4500d60018d3c8067000c5dc402d80062ac2015c003155900160018004804b000c010842700090086001805c803f000c690401d8006339a00bc0031a4900560018d288027000c6784011802239bc00181908023000c2b980050836000c56c8d2a801309d444740079a3e000e0048007000601440544003800e000c048808b003e004c09e808100130024008801500963ed400b810110521c6c38e874d1f5a02c200bc011002a007c0098007072a3c2a00ac009000e000c04881330092012c0048003000e04cc00f801300b200b473b40118012001c00180110266012c0cb801500b240e460140118012007c009800700963ed40088c311e1638f481c81a9032a00ac74c40118066007c009902d005a30e2004c009002229c402540118012001c0018091011600cc00f80131be6004423a8009009600e400f855101ea3ee40234009804a012c0198007009e00240af8c308013013c01980090ba2012c01c801d0042005a004c04b009e00e40038009006a0074085935d0e3a3eb402d802122be130411c8f2c80430a5c0a58163011a096c39340098072012c019804f00120a5c0104009803e004c0038f31188615c47548f2b0b4e0022010c0210ae2105400f800700a63cb40d78ed280a7007c260868b0b2a0e9439340218096013c01c801f000e311461f80210b2a13d45f2812502e1013e00f8013000e3c2c0198415018606a4003831b0c86396a015c3a1005501260458064807f07fc08881fc8073001c6c8801f002600b46cc402b803e09dc4bd401f80ae076401c804f009600cc00380030122033c7d78053003e12d426984c901163a846cc8f131e42058c0d482051872494496381ad007d007e025803900c20614029804f019e015c0198007000602440458ea10056494420a803f003e3b1a015c053009e012c01c80cf000e0244001808b1d423ebc6cc82db00ae07640198123187200ac06b825f0b9e0124421406180a6012c01c8faf009e033c02b81d9000e000c04890392286018c045802a80af00e400380030122022c01c804b00a63ee47224053811e013a01cc039009e012c0198007000602446189251083239bc7858f75006e1d8c390831b00a3105c7824039806610640288025009e012c003805304ee01cc85b810b0e421dbc01c8d9113a23a62029c04b009e43f40038e6e80a3001c7854025800e01440128f0a80a302440038003006d013e003800301223c24012808b1e39012e0198007000602440348419195100ce00380a9002b005409e802d800e0244001808a8057391461c8ea11b3237cc0f08e768053000401b4017806a0dfc08583f9291e457a004c4f50249001e0168007001200cc0148017082a4bec3f08ec71be6054c7504029802e00cc016802b1872) (ReplayFast.packedGroup 5 0x4dc4000c029003e0044005803d089e0f3c001800700c6019c2378001002e0024035816f008600bc240400180420004035943901dd00f601080030dfe002c023400380421064001400b88320082001c00d000601b4005803300c600e403a918f00cd002e03a802700421bfc99d937f00064b7c036806700c600e4005806b02c21404010937f09de1bfc22b8451081200ac01694e5002e464401e806105da0b6c4de818f0ac6122c21e403d8042011401bc33d0025000e001801180ea003620a80208007003403180390006019c23d81d9006e14041f280210026167c149803326fe4b7c01084d526fe13bc06d8011008215842b18fa7002a27ac4ec86bf13d9004623d81d9006e005c008854514920182006c03900c6000c0ec847b0042102401b804b0065000e031804f002e008401e840901b616449bf84ef009e3ee40358545000600340348a4900b50036027803d00063ee4035800d02960132006c021081252249bf84d50252180a001cfb900d615140108055052e003404c833f000500f60278fb900d6008420a84d5004e018c02e8093007e014c01e804903260ed40fd8fc105ed014e1e085d100a500fe013805f078200fa02fcfb900d6008420a84d5007a064c1da901529160cca02ec02109aa009c02e85d100be4d643238fa310424854154405f8066008402e802700ca174400a84d500be23ac47886b30d7e23d437e88f280cb0ffc01c405f804210e402ec02109aa009c02e83c1007e014e87c86e906060bcc1cc812703f900fe01084d500be19c40298fa1007d017e01084d52736124498482a90c2d017601380150cfe090c37e823e809f008426a80270b9e010406d804f06ea1bf4121801480af13d45c880d880a7184c3224051882a018c019807503da00e2027c49107aa15a2025c293002500d601a8012808f0014003403d80ba01e43ab8048800b00140198063007a00e42378203082a01d2012c41b004900ce01980e2803b007404a40458b9e19ba021d3cb0f89010633985cb03620462019c41b006500662378add003100d682c8074805f12d401780250836106420a8041006a010c2e7843d002a00240358761052e01d40318727079e52ac00d84090065010e20d846f082a106403a8039079e004c03185010b3e04aca294035806a0094017841b08321054020804308de005c031807500260f3c02285930a0204ac84c4045804a106c01c404380c600542379489081200e400b8075044200ca020c025083600f6014801e806b009420d8029003e009420d84bb00d900be01484b9028a12e420d801e80531094013c4170041007619b809c802305042ea40038326)) (q (ReplayFast.packedGroup 3 0x84816803300362a5403a83cf003e066404a814f08ea0392006c001004200e48168033152a01d401d8ffb07f200a40f78419003e02548f48062800700e4010800d00d6005c0008059002616ac00180570065000e000802100b2004c2d5800300c24bec00e400d804200bc00b80390062002c031800d00ea102401a80292912007c00c8014806b01b40b4804c805f0084017800100da005c0098029003e11bc018840726fe01d427783cf158a1064031403180421064002402f802e004c98187150fd600e4017844f08c6007c0188423000900c6010937f083213bc7b48062805f000401880210dfe4a8401a80328007) (q (ReplayFast.packedGroup 1 0xc004806b0042008c000802d005610240078011079e011420b80612956007a001c0030002001c0068faf00d500360018007002e009c006806d0002) (ReplayFast.packedGroup 0 0x12800300160084000902d00a1000e00580390022001c0318005006e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31240 : (runProg 6 (evenMask 217) (s31240,get4 s31240 0) p31240).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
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
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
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
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 42, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 43] [24] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [58] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 46] [58] 0 0 (by decide))
  have Z6013 := (m.poolC false [3, 51] [24] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 51] [58] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6141 := (m.poolC false [6, 43] [24] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 43] [58] 0 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6211 := (m.poolC false [9, 45] [58] 0 0 (by decide))
  have Z6217 := (m.poolC false [9, 51] [24] 0 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6219 := (m.poolC false [9, 51] [58] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 43] [24] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [58] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6465 := (m.poolC false [23, 43] [24] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6467 := (m.poolC false [23, 43] [58] 0 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6506 := (m.poolC false [29, 43] [24] 1 0 (by decide))
  have Z6508 := (m.poolC false [29, 43] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 45] [58] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [24] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [58] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 46] [24] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6637 := (m.poolC false [43, 51] [24] 0 0 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6639 := (m.poolC false [43, 51] [58] 0 0 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 54] [24] 0 0 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6647 := (m.poolC false [43, 54] [58] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [24] 1 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6667 := (m.poolC false [45, 54] [58] 0 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6673 := (m.poolC false [46, 51] [24] 0 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6675 := (m.poolC false [46, 51] [58] 0 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h18 h21 h22 h38 h44 h72 h82 h85 h98 h102 h103 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u17 := (R u21 (R u18 (R u1 Z836 1) 18) 21)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u97 := (R u103 (R u101 Z1894 101) 103)
  have u109 := (R u103 (R u101 Z1895 101) 103)
  have u117 := (R u103 (R u101 Z1896 101) 103)
  have u69 := (R u103 (R u101 Z1897 101) 103)
  have u39 := (R u103 Z1958 103)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s31240 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3835,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z878 u82 82) u85 85),Z5578,(R (R Z878 u82 82) u85 85),(R (R Z878 u82 82) u85 85)⟩,⟨Z1837,Z6821,Z1837,Z1837⟩,⟨Z2946,(R Z7388 u116 116),Z2946,Z2946⟩⟩,⟨⟨(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R (R Z4788 u8 8) u72 72),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38)⟩,⟨Z1180,Z6068,Z1180,Z1180⟩,⟨(R Z2351 u38 38),Z6980,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3207,Z7676,Z3207,Z3207⟩⟩,⟨⟨(R u91 Z558 91),(R (R Z4884 u8 8) u72 72),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1387 91),(R (R Z6322 u44 44) u108 108),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2600,(R Z7124 u116 116),Z2600,Z2600⟩,⟨Z3341,(R Z7814 u116 116),Z3341,Z3341⟩⟩,⟨⟨Z704,Z5335,Z704,Z704⟩,⟨(R u27 Z1570 27),(R Z6658 u116 116),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2819,Z7263,Z2819,Z2819⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3880,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u91 Z973 91),Z5776,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u103 (R u101 Z1997 101) 103),Z6851,(R u103 (R u101 Z1997 101) 103),(R u103 (R u101 Z1997 101) 103)⟩,⟨(R u121 Z2980 121),(R Z7440 u116 116),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z406,(R (R Z4813 u8 8) u72 72),Z406,Z406⟩,⟨(R (R Z1222 u8 8) u22 22),Z6126,(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,⟨Z2388,(R (R Z7016 u44 44) u108 108),Z2388,Z2388⟩,⟨Z3259,(R (R Z7716 u44 44) u108 108),Z3259,Z3259⟩⟩,⟨⟨Z612,(R (R Z4901 u8 8) u72 72),Z612,Z612⟩,⟨(R u91 Z1421 91),Z6470,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2652,(R (R Z7153 u44 44) u108 108),Z2652,Z2652⟩,⟨Z3388,(R (R Z7832 u44 44) u108 108),Z3388,Z3388⟩⟩,⟨⟨Z726,Z5403,Z726,Z726⟩,⟨Z1620,Z6723,Z1620,Z1620⟩,⟨Z2867,Z7280,Z2867,Z2867⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4735 u8 8) u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1021,Z5871,Z1021,Z1021⟩,⟨(R u57 Z2076 57),Z6871,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R Z3100 u116 116),(R (R (R Z7470 u44 44) u108 108) u116 116),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z471,(R (R Z4835 u8 8) u72 72),Z471,Z471⟩,⟨(R Z1251 u72 72),Z6186,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2445,Z7047,Z2445,Z2445⟩,⟨Z3277,(R (R Z7777 u44 44) u108 108),Z3277,Z3277⟩⟩,⟨⟨(R Z665 u69 69),Z5122,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1483,Z6582,Z1483,Z1483⟩,⟨Z2670,Z7172,Z2670,Z2670⟩,Z3449⟩,⟨⟨Z758,(R Z5440 u22 22),Z758,Z758⟩,⟨Z1652,Z6745,Z1652,Z1652⟩,⟨Z2888,Z7337,Z2888,Z2888⟩,Z3724⟩⟩,⟨⟨⟨Z165,(R (R (R Z4769 u8 8) u22 22) u72 72),Z165,Z165⟩,⟨Z1141,Z6009,Z1141,Z1141⟩,⟨Z2170,Z6909,Z2170,Z2170⟩,⟨Z3173,Z7657,Z3173,Z3173⟩⟩,⟨⟨Z506,(R (R Z4855 u8 8) u72 72),Z506,Z506⟩,⟨Z1330,Z6250,Z1330,Z1330⟩,⟨(R Z2486 u108 108),Z7073,(R Z2486 u108 108),(R Z2486 u108 108)⟩,⟨Z3311,Z7794,Z3311,Z3311⟩⟩,⟨⟨Z682,(R Z5210 u22 22),Z682,Z682⟩,⟨Z1539,Z6626,Z1539,Z1539⟩,⟨Z2790,(R (R Z7231 u44 44) u108 108),Z2790,Z2790⟩,Z3522⟩,⟨⟨(R Z798 u8 8),(R Z5494 u22 22),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u98 (R Z1762 u97 97) 98),Z6771,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨(R u57 Z2929 57),Z7371,(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3859,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R u18 (R Z906 u17 17) 18) u22 22),Z5637,(R (R u18 (R Z906 u17 17) 18) u22 22),(R (R u18 (R Z906 u17 17) 18) u22 22)⟩,⟨(R u98 Z1857 98),(R Z6825 u116 116),(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u57 Z2950 57),(R Z7394 u116 116),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),(R (R Z4796 u8 8) u72 72),(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨Z1184,Z6078,Z1184,Z1184⟩,⟨Z2367,(R (R Z7002 u44 44) u108 108),Z2367,Z2367⟩,⟨Z3211,(R Z7683 u116 116),Z3211,Z3211⟩⟩,⟨⟨Z570,(R (R Z4888 u8 8) u72 72),Z570,Z570⟩,⟨(R u91 Z1391 91),(R Z6334 u116 116),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2618,Z7139,Z2618,Z2618⟩,⟨Z3357,(R (R Z7820 u44 44) u108 108),Z3357,Z3357⟩⟩,⟨⟨Z708,Z5340,Z708,Z708⟩,⟨(R u91 Z1584 91),(R Z6673 u116 116),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2830 u39 39),Z7267,(R Z2830 u39 39),(R Z2830 u39 39)⟩,Z3602⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3890,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z989,Z5785,Z989,Z989⟩,⟨(R u103 Z2009 103),Z6858,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7455,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u1 Z417 1),(R (R Z4820 u8 8) u72 72),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R (R Z1227 u8 8) u22 22),Z6140,(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,⟨Z2395,(R (R Z7020 u44 44) u108 108),Z2395,Z2395⟩,⟨Z3264,Z7721,Z3264,Z3264⟩⟩,⟨⟨(R Z616 u108 108),(R Z4962 u22 22),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u91 Z1425 91),Z6498,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2656,(R (R Z7157 u44 44) u108 108),Z2656,Z2656⟩,⟨Z3412,(R Z7837 u116 116),Z3412,Z3412⟩⟩,⟨⟨Z733,Z5408,Z733,Z733⟩,⟨Z1628,(R Z6727 u116 116),Z1628,Z1628⟩,⟨Z2871,Z7284,Z2871,Z2871⟩,Z3666⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4747 u8 8) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1038 u82 82) u116 116),Z5966,(R (R Z1038 u82 82) u116 116),(R (R Z1038 u82 82) u116 116)⟩,⟨(R u121 Z2100 121),Z6875,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z3105,Z7476,Z3105,Z3105⟩⟩,⟨⟨Z482,(R (R Z4842 u8 8) u72 72),Z482,Z482⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z6206 u44 44) u108 108),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2463,Z7051,Z2463,Z2463⟩,⟨Z3283,(R (R Z7781 u44 44) u108 108),Z3283,Z3283⟩⟩,⟨⟨(R (R Z670 u69 69) u109 109),Z5153,(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,⟨(R Z1499 u85 85),Z6590,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u37 (R u21 Z2710 21) 37),(R (R Z7181 u44 44) u108 108),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3475⟩,⟨⟨Z764,(R Z5452 u22 22),Z764,Z764⟩,⟨Z1656,Z6753,Z1656,Z1656⟩,⟨Z2895,Z7347,Z2895,Z2895⟩,Z3745⟩⟩,⟨⟨⟨Z176,(R (R Z4773 u8 8) u72 72),Z176,Z176⟩,⟨(R (R Z1146 u82 82) u85 85),(R Z6014 u116 116),(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨(R Z2219 u108 108),Z6923,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨Z3180,Z7662,Z3180,Z3180⟩⟩,⟨⟨Z510,(R (R Z4860 u8 8) u72 72),Z510,Z510⟩,⟨Z1356,(R (R Z6268 u44 44) u108 108),Z1356,Z1356⟩,⟨(R u121 Z2523 121),Z7079,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3315,(R (R Z7800 u44 44) u108 108),Z3315,Z3315⟩⟩,⟨⟨Z686,Z5235,Z686,Z686⟩,⟨Z1547,(R (R Z6636 u44 44) u108 108),Z1547,Z1547⟩,⟨(R (R Z2800 u102 102) u117 117),Z7235,(R (R Z2800 u102 102) u117 117),(R (R Z2800 u102 102) u117 117)⟩,Z3545⟩,⟨⟨Z804,(R Z5498 u22 22),Z804,Z804⟩,⟨Z1774,(R Z6775 u116 116),Z1774,Z1774⟩,⟨(R u121 Z2933 121),Z7375,(R u121 Z2933 121),(R u121 Z2933 121)⟩,Z3814⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3863,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z936,Z5737,Z936,Z936⟩,⟨(R u37 Z1885 37),(R (R Z6832 u44 44) u108 108),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u57 Z2955 57),(R (R Z7427 u44 44) u108 108),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z300,(R (R (R Z4800 u8 8) u22 22) u72 72),Z300,Z300⟩,⟨(R Z1198 u85 85),(R Z6088 u116 116),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R (R Z2376 u102 102) u109 109),Z7006,(R (R Z2376 u102 102) u109 109),(R (R Z2376 u102 102) u109 109)⟩,⟨Z3234,(R Z7701 u116 116),Z3234,Z3234⟩⟩,⟨⟨Z582,(R (R Z4893 u8 8) u72 72),Z582,Z582⟩,⟨(R u27 Z1395 27),Z6460,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2642 u116 116),Z7143,(R Z2642 u116 116),(R Z2642 u116 116)⟩,⟨Z3375,(R (R Z7824 u44 44) u108 108),Z3375,Z3375⟩⟩,⟨⟨Z712,Z5361,Z712,Z712⟩,⟨(R u91 Z1591 91),Z6682,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2859,(R (R Z7272 u44 44) u108 108),Z2859,Z2859⟩,Z3615⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R (R Z4023 u8 8) u72 72),(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R u18 Z1001 18),Z5851,(R u18 Z1001 18),(R u18 Z1001 18)⟩,⟨(R (R (R Z2034 u8 8) u38 38) u39 39),(R (R Z6863 u44 44) u108 108),(R (R (R Z2034 u8 8) u38 38) u39 39),(R (R (R Z2034 u8 8) u38 38) u39 39)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7459,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4824 u8 8) u72 72),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1232,(R (R Z6144 u44 44) u108 108),Z1232,Z1232⟩,⟨(R Z2406 u39 39),(R Z7032 u116 116),(R Z2406 u39 39),(R Z2406 u39 39)⟩,⟨Z3269,(R (R Z7769 u44 44) u108 108),Z3269,Z3269⟩⟩,⟨⟨Z634,Z5075,Z634,Z634⟩,⟨(R u91 Z1429 91),Z6511,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2660,Z7162,Z2660,Z2660⟩,⟨Z3418,Z7842,Z3418,Z3418⟩⟩,⟨⟨Z747,Z5414,Z747,Z747⟩,⟨Z1641,Z6736,Z1641,Z1641⟩,⟨Z2875,Z7298,Z2875,Z2875⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4754 u8 8) u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u21 Z1057 21),Z5994,(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R u98 Z2148 98),(R Z6879 u116 116),(R u98 Z2148 98),(R u98 Z2148 98)⟩,⟨(R u57 Z3123 57),(R Z7483 u116 116),(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨Z491,(R (R Z4846 u8 8) u72 72),Z491,Z491⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z6217 u116 116),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2471,Z7059,Z2471,Z2471⟩,⟨Z3293,Z7785,Z3293,Z3293⟩⟩,⟨⟨Z674,Z5176,Z674,Z674⟩,⟨Z1507,(R (R Z6602 u44 44) u108 108),Z1507,Z1507⟩,⟨Z2753,Z7186,Z2753,Z2753⟩,Z3493⟩,⟨⟨Z773,(R Z5481 u22 22),Z773,Z773⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6758,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2905,Z7362,Z2905,Z2905⟩,Z3750⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (R Z4780 u8 8) u72 72),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u21 Z1150 21),Z6022,(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R u37 Z2281 37),Z6937,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨Z3196,(R (R Z7668 u44 44) u108 108),Z3196,Z3196⟩⟩,⟨⟨(R u27 Z522 27),(R (R Z4865 u8 8) u72 72),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1378 91),Z6282,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u18 Z2548 18),(R (R Z7111 u44 44) u108 108),(R u18 Z2548 18),(R u18 Z2548 18)⟩,⟨Z3321,(R Z7804 u116 116),Z3321,Z3321⟩⟩,⟨⟨Z690,(R Z5321 u22 22),Z690,Z690⟩,⟨Z1551,(R (R (R Z6640 u44 44) u108 108) u116 116),Z1551,Z1551⟩,⟨(R Z2805 u102 102),Z7242,(R Z2805 u102 102),(R Z2805 u102 102)⟩,Z3564⟩,⟨⟨Z815,Z5536,Z815,Z815⟩,⟨(R Z1791 u39 39),Z6784,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u121 Z2938 121),(R (R Z7380 u44 44) u108 108),(R u121 Z2938 121),(R u121 Z2938 121)⟩,Z3820⟩⟩⟩,⟨⟨⟨⟨Z35,Z3873,Z35,Z35⟩,⟨(R u91 Z964 91),Z5750,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u103 (R u101 Z1987 101) 103),Z6836,(R u103 (R u101 Z1987 101) 103),(R u103 (R u101 Z1987 101) 103)⟩,⟨(R u121 Z2976 121),Z7435,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R (R Z326 u5 5) u39 39),(R (R (R Z4809 u8 8) u22 22) u72 72),(R (R Z326 u5 5) u39 39),(R (R Z326 u5 5) u39 39)⟩,⟨Z1206,Z6102,Z1206,Z1206⟩,⟨(R Z2381 u102 102),Z7010,(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨Z3246,(R (R Z7712 u44 44) u108 108),Z3246,Z3246⟩⟩,⟨⟨Z596,(R (R Z4897 u8 8) u72 72),Z596,Z596⟩,⟨(R u27 Z1401 27),(R (R Z6465 u44 44) u108 108),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2648,Z7147,Z2648,Z2648⟩,⟨Z3382,(R (R (R Z7828 u44 44) u108 108) u116 116),Z3382,Z3382⟩⟩,⟨⟨Z716,Z5377,Z716,Z716⟩,⟨(R u91 Z1598 91),(R Z6698 u116 116),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2863,(R (R Z7276 u44 44) u108 108),Z2863,Z2863⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4455,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u18 Z1005 18),Z5863,(R u18 Z1005 18),(R u18 Z1005 18)⟩,⟨(R u103 Z2043 103),(R (R Z6867 u44 44) u108 108),(R u103 Z2043 103),(R u103 Z2043 103)⟩,⟨Z3074,(R Z7464 u116 116),Z3074,Z3074⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4831 u8 8) u72 72),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1240,Z6158,Z1240,Z1240⟩,⟨Z2438,Z7042,Z2438,Z2438⟩,⟨Z3273,Z7773,Z3273,Z3273⟩⟩,⟨⟨(R Z642 u5 5),(R Z5095 u22 22),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u21 Z1461 21),Z6572,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨Z2664,(R Z7167 u116 116),Z2664,Z2664⟩,⟨Z3443,(R Z7849 u116 116),Z3443,Z3443⟩⟩,⟨⟨Z753,(R Z5431 u22 22),Z753,Z753⟩,⟨Z1648,(R (R Z6741 u44 44) u108 108),Z1648,Z1648⟩,⟨Z2879,Z7304,Z2879,Z2879⟩,Z3696⟩⟩,⟨⟨⟨Z161,(R (R Z4761 u8 8) u72 72),Z161,Z161⟩,⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u22 22),(R (R Z6001 u44 44) u108 108),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u22 22),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u22 22)⟩,⟨(R u98 Z2161 98),Z6893,(R u98 Z2161 98),(R u98 Z2161 98)⟩,⟨(R u121 Z3144 121),(R (R Z7653 u44 44) u108 108),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z497,(R (R Z4851 u8 8) u72 72),Z497,Z497⟩,⟨(R u18 Z1321 18),Z6224,(R u18 Z1321 18),(R u18 Z1321 18)⟩,⟨Z2481,Z7065,Z2481,Z2481⟩,⟨Z3304,Z7789,Z3304,Z3304⟩⟩,⟨⟨Z678,Z5188,Z678,Z678⟩,⟨(R Z1526 u22 22),Z6610,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z7198 u116 116),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3512⟩,⟨⟨Z777,(R Z5489 u22 22),Z777,Z777⟩,⟨(R u98 Z1758 98),Z6762,(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨(R Z2910 u116 116),(R Z7366 u116 116),(R Z2910 u116 116),(R Z2910 u116 116)⟩,Z3765⟩⟩,⟨⟨⟨(R Z192 u72 72),(R (R (R Z4784 u8 8) u22 22) u72 72),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u21 Z1160 21),Z6040,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z2299,Z6944,Z2299,Z2299⟩,⟨Z3201,(R (R Z7672 u44 44) u108 108),Z3201,Z3201⟩⟩,⟨⟨(R u91 Z546 91),(R (R Z4874 u8 8) u72 72),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1382 91),Z6316,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u98 Z2573 98),Z7115,(R u98 Z2573 98),(R u98 Z2573 98)⟩,⟨Z3326,Z7809,Z3326,Z3326⟩⟩,⟨⟨Z700,(R Z5326 u22 22),Z700,Z700⟩,⟨(R u27 Z1558 27),(R (R Z6646 u44 44) u108 108),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2810,Z7259,Z2810,Z2810⟩,Z3575⟩,⟨⟨(R Z825 u72 72),Z5572,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1818,(R Z6789 u116 116),Z1818,Z1818⟩,⟨(R u121 Z2942 121),(R Z7384 u116 116),(R u121 Z2942 121),(R u121 Z2942 121)⟩,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3841,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u18 Z898 18),Z5579,(R u18 Z898 18),(R u18 Z898 18)⟩,⟨(R u98 Z1845 98),(R (R Z6822 u44 44) u108 108),(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u57 Z2947 57),Z7389,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R Z4793 u8 8) u72 72),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨Z1181,Z6070,Z1181,Z1181⟩,⟨(R Z2353 u38 38),Z6983,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3208,(R Z7678 u116 116),Z3208,Z3208⟩⟩,⟨⟨Z560,(R (R Z4885 u8 8) u72 72),Z560,Z560⟩,⟨(R u91 Z1388 91),(R (R Z6323 u44 44) u108 108),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2606,Z7126,Z2606,Z2606⟩,⟨Z3351,Z7815,Z3351,Z3351⟩⟩,⟨⟨Z705,Z5337,Z705,Z705⟩,⟨(R u27 Z1571 27),Z6666,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2824,Z7264,Z2824,Z2824⟩,Z3596⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3881,(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨(R u91 Z977 91),Z5779,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u103 (R u101 Z1998 101) 103),(R Z6852 u116 116),(R u103 (R u101 Z1998 101) 103),(R u103 (R u101 Z1998 101) 103)⟩,⟨(R u121 Z2981 121),Z7441,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4814 u8 8) u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1223 u22 22),Z6134,(R Z1223 u22 22),(R Z1223 u22 22)⟩,⟨Z2389,(R (R Z7017 u44 44) u108 108),Z2389,Z2389⟩,⟨Z3260,(R (R Z7717 u44 44) u108 108),Z3260,Z3260⟩⟩,⟨⟨(R Z613 u108 108),(R (R Z4902 u8 8) u72 72),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u91 Z1422 91),(R Z6478 u116 116),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2653,(R (R (R Z7154 u44 44) u108 108) u116 116),Z2653,Z2653⟩,⟨Z3390,(R Z7833 u116 116),Z3390,Z3390⟩⟩,⟨⟨Z728,Z5404,Z728,Z728⟩,⟨Z1621,(R (R Z6724 u44 44) u108 108),Z1621,Z1621⟩,⟨Z2868,Z7281,Z2868,Z2868⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4738 u8 8) u72 72),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1032,Z5954,Z1032,Z1032⟩,⟨(R u57 Z2080 57),Z6872,(R u57 Z2080 57),(R u57 Z2080 57)⟩,⟨(R Z3101 u108 108),(R (R Z7471 u44 44) u108 108),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z475,(R (R Z4836 u8 8) u72 72),Z475,Z475⟩,⟨(R Z1252 u72 72),Z6190,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2449,Z7048,Z2449,Z2449⟩,⟨Z3279,(R (R (R Z7778 u44 44) u108 108) u116 116),Z3279,Z3279⟩⟩,⟨⟨(R (R Z666 u69 69) u109 109),Z5124,(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,⟨(R Z1494 u85 85),Z6584,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2673,Z7176,Z2673,Z2673⟩,Z3463⟩,⟨⟨Z759,(R Z5441 u22 22),Z759,Z759⟩,⟨Z1653,Z6746,Z1653,Z1653⟩,⟨Z2889,(R Z7339 u116 116),Z2889,Z2889⟩,Z3741⟩⟩,⟨⟨⟨(R Z166 u8 8),(R (R Z4770 u8 8) u72 72),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R (R Z1142 u82 82) u85 85),Z6010,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨(R Z2193 u44 44),(R (R Z6910 u44 44) u108 108),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨Z3174,Z7658,Z3174,Z3174⟩⟩,⟨⟨Z507,(R (R Z4856 u8 8) u72 72),Z507,Z507⟩,⟨Z1345,Z6258,Z1345,Z1345⟩,⟨(R u57 Z2490 57),Z7074,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3312,(R (R Z7797 u44 44) u108 108),Z3312,Z3312⟩⟩,⟨⟨Z683,(R Z5214 u22 22),Z683,Z683⟩,⟨Z1540,Z6628,Z1540,Z1540⟩,⟨Z2792,Z7232,Z2792,Z2792⟩,Z3524⟩,⟨⟨(R Z799 u8 8),(R Z5495 u22 22),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R Z6772 u44 44) u108 108),(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,⟨(R u121 Z2930 121),Z7372,(R u121 Z2930 121),(R u121 Z2930 121)⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3860,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u18 (R Z907 u17 17) 18),Z5644,(R u18 (R Z907 u17 17) 18),(R u18 (R Z907 u17 17) 18)⟩,⟨(R (R Z1869 u108 108) u116 116),Z6826,(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨(R u57 Z2951 57),Z7395,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),(R (R Z4797 u8 8) u72 72),(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨(R Z1195 u85 85),Z6082,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2368,Z7003,Z2368,Z2368⟩,⟨Z3219,(R (R Z7698 u44 44) u108 108),Z3219,Z3219⟩⟩,⟨⟨Z576,(R (R Z4889 u8 8) u72 72),Z576,Z576⟩,⟨(R u91 Z1392 91),Z6338,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2619,Z7140,Z2619,Z2619⟩,⟨Z3359,(R (R Z7821 u44 44) u108 108),Z3359,Z3359⟩⟩,⟨⟨Z709,Z5341,Z709,Z709⟩,⟨(R u91 Z1585 91),(R Z6674 u116 116),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2831 u39 39),(R Z7268 u116 116),(R Z2831 u39 39),(R Z2831 u39 39)⟩,Z3604⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R (R Z3983 u8 8) u72 72),(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R u18 Z992 18),Z5839,(R u18 Z992 18),(R u18 Z992 18)⟩,⟨Z2011,(R Z6859 u116 116),Z2011,Z2011⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7456,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4821 u8 8) u72 72),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1228,(R (R Z6141 u44 44) u108 108),Z1228,Z1228⟩,⟨Z2398,(R (R Z7021 u44 44) u108 108),Z2398,Z2398⟩,⟨Z3265,Z7724,Z3265,Z3265⟩⟩,⟨⟨(R Z617 u108 108),Z5065,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u91 Z1426 91),(R (R Z6506 u44 44) u108 108),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2657,(R Z7159 u116 116),Z2657,Z2657⟩,⟨Z3413,(R Z7838 u116 116),Z3413,Z3413⟩⟩,⟨⟨Z734,Z5409,Z734,Z734⟩,⟨Z1629,Z6731,Z1629,Z1629⟩,⟨Z2872,(R Z7287 u116 116),Z2872,Z2872⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4749 u8 8) u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1039 u82 82) u116 116),Z5970,(R (R Z1039 u82 82) u116 116),(R (R Z1039 u82 82) u116 116)⟩,⟨(R u121 Z2106 121),Z6876,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z3111 57),(R Z7479 u116 116),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z484,(R (R Z4843 u8 8) u72 72),Z484,Z484⟩,⟨(R u57 (R u27 Z1270 27) 57),Z6209,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2464,Z7053,Z2464,Z2464⟩,⟨Z3284,Z7782,Z3284,Z3284⟩⟩,⟨⟨Z671,Z5154,Z671,Z671⟩,⟨Z1500,Z6598,Z1500,Z1500⟩,⟨(R u37 (R u21 Z2716 21) 37),Z7182,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3488⟩,⟨⟨Z765,(R Z5462 u22 22),Z765,Z765⟩,⟨Z1657,Z6755,Z1657,Z1657⟩,⟨Z2899,Z7348,Z2899,Z2899⟩,Z3746⟩⟩,⟨⟨⟨Z177,(R (R Z4774 u8 8) u72 72),Z177,Z177⟩,⟨(R Z1147 u82 82),(R Z6015 u116 116),(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨(R Z2220 u108 108),Z6924,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨Z3181,(R Z7663 u116 116),Z3181,Z3181⟩⟩,⟨⟨Z511,(R (R Z4861 u8 8) u72 72),Z511,Z511⟩,⟨(R Z1357 u82 82),Z6270,(R Z1357 u82 82),(R Z1357 u82 82)⟩,⟨(R u121 Z2529 121),Z7080,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3316,(R (R Z7801 u44 44) u108 108),Z3316,Z3316⟩⟩,⟨⟨Z687,(R Z5313 u22 22),Z687,Z687⟩,⟨Z1548,(R (R (R Z6637 u44 44) u108 108) u116 116),Z1548,Z1548⟩,⟨(R (R Z2802 u102 102) u117 117),Z7236,(R (R Z2802 u102 102) u117 117),(R (R Z2802 u102 102) u117 117)⟩,Z3546⟩,⟨⟨Z806,(R Z5500 u22 22),Z806,Z806⟩,⟨(R Z1786 u39 39),Z6776,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u121 Z2934 121),(R (R Z7377 u44 44) u108 108),(R u121 Z2934 121),(R u121 Z2934 121)⟩,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3864,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u27 Z941 27),Z5747,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39),Z6833,(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39)⟩,⟨(R u121 Z2973 121),Z7428,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),(R (R (R Z4802 u8 8) u22 22) u72 72),(R (R (R Z322 u5 5) u8 8) u39 39),(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨Z1199,Z6090,Z1199,Z1199⟩,⟨(R (R Z2377 u102 102) u109 109),Z7007,(R (R Z2377 u102 102) u109 109),(R (R Z2377 u102 102) u109 109)⟩,⟨Z3239,Z7702,Z3239,Z3239⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z4894 u8 8) u72 72),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u27 Z1396 27),Z6461,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R Z2644 u116 116),Z7144,(R Z2644 u116 116),(R Z2644 u116 116)⟩,⟨Z3376,(R (R Z7825 u44 44) u108 108),Z3376,Z3376⟩⟩,⟨⟨Z713,Z5367,Z713,Z713⟩,⟨(R u91 Z1592 91),Z6686,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2860,(R (R Z7273 u44 44) u108 108),Z2860,Z2860⟩,Z3616⟩⟩,⟨⟨⟨Z88,(R (R Z4043 u8 8) u72 72),Z88,Z88⟩,⟨(R u18 Z1002 18),Z5853,(R u18 Z1002 18),(R u18 Z1002 18)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u39 39),(R (R Z6864 u44 44) u108 108),(R (R (R Z2035 u8 8) u38 38) u39 39),(R (R (R Z2035 u8 8) u38 38) u39 39)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7461 u44 44) u108 108),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4825 u8 8) u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1234,Z6146,Z1234,Z1234⟩,⟨(R Z2431 u109 109),Z7037,(R Z2431 u109 109),(R Z2431 u109 109)⟩,⟨Z3270,Z7770,Z3270,Z3270⟩⟩,⟨⟨Z637,Z5078,Z637,Z637⟩,⟨(R u91 Z1430 91),(R Z6518 u116 116),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2661,(R Z7163 u116 116),Z2661,Z2661⟩,⟨Z3432,(R Z7843 u116 116),Z3432,Z3432⟩⟩,⟨⟨Z750,(R Z5421 u22 22),Z750,Z750⟩,⟨Z1642,Z6737,Z1642,Z1642⟩,⟨Z2876,Z7299,Z2876,Z2876⟩,Z3691⟩⟩,⟨⟨⟨Z139,(R (R Z4755 u8 8) u72 72),Z139,Z139⟩,⟨(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u22 22),Z5997,(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u22 22),(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u22 22)⟩,⟨Z2150,(R Z6880 u116 116),Z2150,Z2150⟩,⟨(R u57 Z3124 57),(R Z7484 u116 116),(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨Z492,(R (R Z4847 u8 8) u72 72),Z492,Z492⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z6218 u116 116),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2475,Z7060,Z2475,Z2475⟩,⟨Z3294,Z7786,Z3294,Z3294⟩⟩,⟨⟨Z675,Z5177,Z675,Z675⟩,⟨Z1513,(R (R Z6603 u44 44) u108 108),Z1513,Z1513⟩,⟨Z2755,Z7193,Z2755,Z2755⟩,Z3495⟩,⟨⟨Z774,(R Z5484 u22 22),Z774,Z774⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6759,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R Z2906 u116 116),(R (R Z7363 u44 44) u108 108),(R Z2906 u116 116),(R Z2906 u116 116)⟩,Z3752⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R Z4781 u8 8) u72 72),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u21 Z1151 21),Z6030,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u37 Z2285 37),Z6938,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3198,(R (R (R Z7669 u44 44) u108 108) u116 116),Z3198,Z3198⟩⟩,⟨⟨(R u27 Z531 27),(R (R Z4866 u8 8) u72 72),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1379 91),Z6286,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2552,Z7112,Z2552,Z2552⟩,⟨Z3322,Z7805,Z3322,Z3322⟩⟩,⟨⟨Z691,(R Z5322 u22 22),Z691,Z691⟩,⟨Z1552,(R (R Z6642 u44 44) u108 108),Z1552,Z1552⟩,⟨Z2806,Z7246,Z2806,Z2806⟩,Z3566⟩,⟨⟨Z816,Z5545,Z816,Z816⟩,⟨Z1801,Z6785,Z1801,Z1801⟩,⟨(R u121 Z2939 121),(R (R Z7381 u44 44) u108 108),(R u121 Z2939 121),(R u121 Z2939 121)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3875,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u91 Z967 91),Z5751,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u103 (R u101 Z1988 101) 103),Z6837,(R u103 (R u101 Z1988 101) 103),(R u103 (R u101 Z1988 101) 103)⟩,⟨(R u121 Z2977 121),(R (R Z7437 u44 44) u108 108),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z343,(R (R (R Z4810 u8 8) u22 22) u72 72),Z343,Z343⟩,⟨Z1208,Z6106,Z1208,Z1208⟩,⟨Z2382,Z7011,Z2382,Z2382⟩,⟨Z3247,(R (R Z7713 u44 44) u108 108),Z3247,Z3247⟩⟩,⟨⟨Z602,(R (R Z4898 u8 8) u72 72),Z602,Z602⟩,⟨(R u27 Z1402 27),(R (R Z6466 u44 44) u108 108),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2649,(R Z7148 u116 116),Z2649,Z2649⟩,⟨Z3384,(R (R (R Z7829 u44 44) u108 108) u116 116),Z3384,Z3384⟩⟩,⟨⟨Z717,Z5378,Z717,Z717⟩,⟨Z1606,Z6702,Z1606,Z1606⟩,⟨Z2864,(R (R Z7277 u44 44) u108 108),Z2864,Z2864⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4659,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1008,Z5865,Z1008,Z1008⟩,⟨Z2054,(R (R Z6868 u44 44) u108 108),Z2054,Z2054⟩,⟨(R Z3075 u44 44),Z7465,(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨Z455,(R (R Z4832 u8 8) u72 72),Z455,Z455⟩,⟨Z1242,Z6162,Z1242,Z1242⟩,⟨Z2439,Z7044,Z2439,Z2439⟩,⟨Z3274,Z7774,Z3274,Z3274⟩⟩,⟨⟨(R Z643 u5 5),Z5117,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u21 Z1467 21),(R (R Z6574 u44 44) u108 108),(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z2665,(R Z7168 u116 116),Z2665,Z2665⟩,Z3445⟩,⟨⟨Z754,(R Z5432 u22 22),Z754,Z754⟩,⟨Z1649,Z6742,Z1649,Z1649⟩,⟨Z2881,Z7334,Z2881,Z2881⟩,Z3716⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R Z4764 u8 8) u72 72),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1135,(R (R Z6002 u44 44) u108 108),Z1135,Z1135⟩,⟨Z2162,(R (R Z6894 u44 44) u108 108),Z2162,Z2162⟩,⟨Z3158,Z7654,Z3158,Z3158⟩⟩,⟨⟨Z498,(R (R Z4852 u8 8) u72 72),Z498,Z498⟩,⟨(R u18 Z1324 18),Z6226,(R u18 Z1324 18),(R u18 Z1324 18)⟩,⟨(R Z2482 u108 108),Z7066,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3305,(R Z7791 u116 116),Z3305,Z3305⟩⟩,⟨⟨Z679,Z5189,Z679,Z679⟩,⟨Z1531,(R Z6614 u116 116),Z1531,Z1531⟩,⟨(R (R Z2777 u22 22) u38 38),Z7199,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3517⟩,⟨⟨Z778,(R Z5490 u22 22),Z778,Z778⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u102 102),Z6767,(R (R u98 (R Z1759 u97 97) 98) u102 102),(R (R u98 (R Z1759 u97 97) 98) u102 102)⟩,⟨(R Z2911 u116 116),Z7367,(R Z2911 u116 116),(R Z2911 u116 116)⟩,Z3787⟩⟩,⟨⟨⟨(R Z193 u72 72),(R (R Z4785 u8 8) u72 72),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u21 Z1163 21),Z6054,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨Z2329,Z6973,Z2329,Z2329⟩,⟨Z3204,Z7673,Z3204,Z3204⟩⟩,⟨⟨(R u91 Z548 91),(R (R Z4876 u8 8) u72 72),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1383 91),Z6317,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u98 Z2584 98),Z7119,(R u98 Z2584 98),(R u98 Z2584 98)⟩,⟨Z3327,Z7810,Z3327,Z3327⟩⟩,⟨⟨Z701,Z5327,Z701,Z701⟩,⟨(R u27 Z1560 27),(R (R Z6647 u44 44) u108 108),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2811,Z7260,Z2811,Z2811⟩,Z3577⟩,⟨⟨(R Z827 u72 72),Z5574,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1824,Z6790,Z1824,Z1824⟩,⟨(R u121 Z2943 121),Z7385,(R u121 Z2943 121),(R u121 Z2943 121)⟩,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3854,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R u18 (R Z904 u17 17) 18) u22 22),Z5596,(R (R u18 (R Z904 u17 17) 18) u22 22),(R (R u18 (R Z904 u17 17) 18) u22 22)⟩,⟨(R u98 Z1848 98),Z6823,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u57 Z2948 57),Z7390,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R (R (R Z272 u5 5) u22 22) u38 38),(R (R Z4794 u8 8) u72 72),(R (R (R Z272 u5 5) u22 22) u38 38),(R (R (R Z272 u5 5) u22 22) u38 38)⟩,⟨Z1182,(R (R Z6074 u44 44) u108 108),Z1182,Z1182⟩,⟨(R Z2354 u38 38),(R (R Z6985 u44 44) u108 108),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3209,Z7680,Z3209,Z3209⟩⟩,⟨⟨Z565,(R (R Z4886 u8 8) u72 72),Z565,Z565⟩,⟨(R u91 Z1389 91),(R (R Z6324 u44 44) u108 108),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2613,Z7137,Z2613,Z2613⟩,⟨Z3352,(R (R Z7818 u44 44) u108 108),Z3352,Z3352⟩⟩,⟨⟨Z706,Z5338,Z706,Z706⟩,⟨(R u27 Z1572 27),Z6667,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R Z2827 u39 39),(R (R Z7265 u44 44) u108 108),(R Z2827 u39 39),(R Z2827 u39 39)⟩,Z3598⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3883,(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨(R u91 Z980 91),Z5780,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u103 (R u101 Z1999 101) 103),(R (R Z6856 u44 44) u108 108),(R u103 (R u101 Z1999 101) 103),(R u103 (R u101 Z1999 101) 103)⟩,⟨(R u121 Z2982 121),Z7453,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4815 u8 8) u72 72),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R (R Z1224 u8 8) u22 22),Z6136,(R (R Z1224 u8 8) u22 22),(R (R Z1224 u8 8) u22 22)⟩,⟨Z2392,(R (R (R Z7018 u44 44) u108 108) u116 116),Z2392,Z2392⟩,⟨Z3262,(R Z7719 u116 116),Z3262,Z3262⟩⟩,⟨⟨(R Z614 u108 108),(R (R Z4903 u8 8) u72 72),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u91 Z1423 91),Z6482,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2654,(R (R Z7155 u44 44) u108 108),Z2654,Z2654⟩,⟨Z3403,Z7834,Z3403,Z3403⟩⟩,⟨⟨Z729,Z5405,Z729,Z729⟩,⟨Z1622,Z6725,Z1622,Z1622⟩,⟨Z2869,Z7282,Z2869,Z2869⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4741 u8 8) u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1036 u82 82),Z5958,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨(R u57 Z2083 57),Z6873,(R u57 Z2083 57),(R u57 Z2083 57)⟩,⟨(R (R Z3102 u108 108) u116 116),(R (R Z7472 u44 44) u108 108),(R (R Z3102 u108 108) u116 116),(R (R Z3102 u108 108) u116 116)⟩⟩,⟨⟨Z480,(R (R Z4837 u8 8) u72 72),Z480,Z480⟩,⟨(R Z1253 u72 72),Z6198,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2450,(R Z7049 u116 116),Z2450,Z2450⟩,⟨Z3281,(R (R Z7779 u44 44) u108 108),Z3281,Z3281⟩⟩,⟨⟨(R (R Z668 u69 69) u109 109),Z5132,(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,⟨(R Z1495 u85 85),(R Z6586 u116 116),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u37 Z2703 37),Z7179,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3469⟩,⟨⟨Z760,(R Z5442 u22 22),Z760,Z760⟩,⟨Z1654,Z6748,Z1654,Z1654⟩,⟨Z2893,Z7341,Z2893,Z2893⟩,Z3742⟩⟩,⟨⟨⟨(R Z167 u8 8),(R (R Z4771 u8 8) u72 72),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R (R Z1143 u82 82) u85 85),Z6011,(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨(R Z2194 u44 44),(R Z6913 u116 116),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨Z3175,(R (R Z7660 u44 44) u108 108),Z3175,Z3175⟩⟩,⟨⟨Z508,(R (R Z4857 u8 8) u72 72),Z508,Z508⟩,⟨(R Z1354 u82 82),Z6262,(R Z1354 u82 82),(R Z1354 u82 82)⟩,⟨(R Z2511 u17 17),(R (R Z7075 u44 44) u108 108),(R Z2511 u17 17),(R Z2511 u17 17)⟩,⟨Z3313,(R (R Z7798 u44 44) u108 108),Z3313,Z3313⟩⟩,⟨⟨Z684,(R Z5215 u22 22),Z684,Z684⟩,⟨Z1544,(R (R Z6630 u44 44) u108 108),Z1544,Z1544⟩,⟨Z2794,Z7233,Z2794,Z2794⟩,Z3525⟩,⟨⟨(R Z801 u8 8),(R Z5496 u22 22),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1765,Z6773,Z1765,Z1765⟩,⟨(R u121 Z2931 121),(R Z7373 u116 116),(R u121 Z2931 121),(R u121 Z2931 121)⟩,Z3811⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u17 17),Z3861,(R (R (R u1 Z18 1) u5 5) u17 17),(R (R (R u1 Z18 1) u5 5) u17 17)⟩,⟨(R (R u18 (R Z908 u17 17) 18) u22 22),Z5734,(R (R u18 (R Z908 u17 17) 18) u22 22),(R (R u18 (R Z908 u17 17) 18) u22 22)⟩,⟨(R u37 Z1882 37),Z6827,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u57 Z2952 57),Z7425,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),(R (R Z4798 u8 8) u72 72),(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨(R Z1196 u85 85),(R Z6086 u116 116),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2371,Z7004,Z2371,Z2371⟩,⟨Z3231,Z7699,Z3231,Z3231⟩⟩,⟨⟨Z577,(R (R Z4891 u8 8) u72 72),Z577,Z577⟩,⟨(R u91 Z1393 91),Z6450,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2633,(R Z7141 u116 116),Z2633,Z2633⟩,⟨Z3372,(R (R Z7822 u44 44) u108 108),Z3372,Z3372⟩⟩,⟨⟨Z710,Z5350,Z710,Z710⟩,⟨(R u91 Z1586 91),(R Z6675 u116 116),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u103 Z2840 103),Z7269,(R u103 Z2840 103),(R u103 Z2840 103)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z3987 u8 8) u72 72),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u18 Z993 18),Z5847,(R u18 Z993 18),(R u18 Z993 18)⟩,⟨(R (R Z2032 u38 38) u39 39),Z6860,(R (R Z2032 u38 38) u39 39),(R (R Z2032 u38 38) u39 39)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7457 u116 116),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z429,(R (R Z4822 u8 8) u72 72),Z429,Z429⟩,⟨Z1229,(R (R Z6142 u44 44) u108 108),Z1229,Z1229⟩,⟨Z2401,(R Z7023 u116 116),Z2401,Z2401⟩,⟨Z3266,Z7725,Z3266,Z3266⟩⟩,⟨⟨Z618,Z5066,Z618,Z618⟩,⟨(R u91 Z1427 91),(R (R Z6508 u44 44) u108 108),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2658,Z7160,Z2658,Z2658⟩,⟨Z3415,(R Z7839 u116 116),Z3415,Z3415⟩⟩,⟨⟨Z735,Z5410,Z735,Z735⟩,⟨Z1631,Z6732,Z1631,Z1631⟩,⟨Z2873,(R Z7288 u116 116),Z2873,Z2873⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4750 u8 8) u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1040 u116 116),Z5982,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R (R Z2112 u97 97) u109 109),Z6877,(R (R Z2112 u97 97) u109 109),(R (R Z2112 u97 97) u109 109)⟩,⟨(R u57 Z3112 57),Z7480,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z485,(R (R Z4844 u8 8) u72 72),Z485,Z485⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6210,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2465,Z7056,Z2465,Z2465⟩,⟨Z3288,(R Z7783 u116 116),Z3288,Z3288⟩⟩,⟨⟨Z672,Z5165,Z672,Z672⟩,⟨Z1501,Z6600,Z1501,Z1501⟩,⟨(R u37 (R u21 Z2719 21) 37),(R Z7184 u116 116),(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩,Z3489⟩,⟨⟨Z771,(R Z5468 u22 22),Z771,Z771⟩,⟨Z1658,Z6756,Z1658,Z1658⟩,⟨Z2900,(R Z7349 u116 116),Z2900,Z2900⟩,Z3747⟩⟩,⟨⟨⟨Z181,(R (R Z4777 u8 8) u72 72),Z181,Z181⟩,⟨Z1148,(R Z6016 u116 116),Z1148,Z1148⟩,⟨(R Z2221 u108 108),(R (R Z6925 u44 44) u108 108),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨Z3192,Z7665,Z3192,Z3192⟩⟩,⟨⟨Z512,(R (R Z4863 u8 8) u72 72),Z512,Z512⟩,⟨(R Z1358 u82 82),Z6274,(R Z1358 u82 82),(R Z1358 u82 82)⟩,⟨(R (R Z2537 u97 97) u117 117),Z7109,(R (R Z2537 u97 97) u117 117),(R (R Z2537 u97 97) u117 117)⟩,⟨Z3317,(R (R Z7802 u44 44) u108 108),Z3317,Z3317⟩⟩,⟨⟨Z688,(R Z5316 u22 22),Z688,Z688⟩,⟨Z1549,(R (R (R Z6638 u44 44) u108 108) u116 116),Z1549,Z1549⟩,⟨(R (R Z2803 u102 102) u117 117),Z7239,(R (R Z2803 u102 102) u117 117),(R (R Z2803 u102 102) u117 117)⟩,Z3547⟩,⟨⟨Z809,(R Z5501 u22 22),Z809,Z809⟩,⟨(R Z1787 u39 39),Z6777,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u121 Z2936 121),(R (R Z7378 u44 44) u108 108),(R u121 Z2936 121),(R u121 Z2936 121)⟩,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3866,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u27 Z945 27),Z5748,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u103 (R u101 Z1985 101) 103),Z6834,(R u103 (R u101 Z1985 101) 103),(R u103 (R u101 Z1985 101) 103)⟩,⟨(R u121 Z2974 121),Z7429,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),(R (R (R Z4807 u8 8) u22 22) u72 72),(R (R (R Z323 u5 5) u8 8) u39 39),(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨(R Z1200 u85 85),Z6094,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R (R Z2379 u102 102) u109 109),Z7008,(R (R Z2379 u102 102) u109 109),(R (R Z2379 u102 102) u109 109)⟩,⟨Z3240,Z7703,Z3240,Z3240⟩⟩,⟨⟨(R Z589 u44 44),(R (R Z4895 u8 8) u72 72),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u27 Z1398 27),Z6462,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2645 u116 116),(R (R Z7145 u44 44) u108 108),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3378,(R (R Z7826 u44 44) u108 108),Z3378,Z3378⟩⟩,⟨⟨Z714,Z5369,Z714,Z714⟩,⟨(R u91 Z1596 91),(R Z6690 u116 116),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2861,(R (R (R Z7274 u44 44) u108 108) u116 116),Z2861,Z2861⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4263,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u18 Z1003 18),Z5854,(R u18 Z1003 18),(R u18 Z1003 18)⟩,⟨(R (R Z2037 u8 8) u38 38),(R (R (R Z6865 u44 44) u108 108) u116 116),(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7462,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u65 Z443 65),(R (R Z4826 u8 8) u72 72),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1236,Z6150,Z1236,Z1236⟩,⟨Z2435,Z7038,Z2435,Z2435⟩,⟨Z3271,Z7771,Z3271,Z3271⟩⟩,⟨⟨(R Z639 u5 5),Z5084,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1447,Z6526,Z1447,Z1447⟩,⟨Z2662,Z7164,Z2662,Z2662⟩,⟨Z3437,(R Z7845 u116 116),Z3437,Z3437⟩⟩,⟨⟨Z751,(R Z5426 u22 22),Z751,Z751⟩,⟨Z1646,Z6739,Z1646,Z1646⟩,⟨Z2877,(R (R Z7300 u44 44) u108 108),Z2877,Z2877⟩,Z3692⟩⟩,⟨⟨⟨Z141,(R (R Z4756 u8 8) u72 72),Z141,Z141⟩,⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u22 22),Z5998,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u22 22),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u22 22)⟩,⟨(R u98 Z2152 98),Z6881,(R u98 Z2152 98),(R u98 Z2152 98)⟩,⟨(R u121 Z3132 121),(R (R Z7636 u44 44) u108 108),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z495,(R (R Z4848 u8 8) u72 72),Z495,Z495⟩,⟨Z1307,(R Z6219 u116 116),Z1307,Z1307⟩,⟨Z2476,(R (R Z7061 u44 44) u108 108),Z2476,Z2476⟩,⟨Z3302,(R Z7787 u116 116),Z3302,Z3302⟩⟩,⟨⟨Z676,Z5181,Z676,Z676⟩,⟨(R Z1521 u22 22),(R (R Z6604 u44 44) u108 108),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨Z2758,Z7194,Z2758,Z2758⟩,Z3496⟩,⟨⟨Z775,(R Z5487 u22 22),Z775,Z775⟩,⟨(R u98 Z1752 98),(R Z6760 u116 116),(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R Z2907 u116 116),Z7364,(R Z2907 u116 116),(R Z2907 u116 116)⟩,Z3756⟩⟩,⟨⟨⟨(R Z190 u72 72),(R (R Z4782 u8 8) u72 72),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u21 Z1152 21),Z6034,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u37 Z2291 37),(R (R Z6939 u44 44) u108 108),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3199,(R (R Z7670 u44 44) u108 108),Z3199,Z3199⟩⟩,⟨⟨(R u91 Z541 91),(R (R Z4867 u8 8) u72 72),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1380 91),Z6288,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u18 Z2554 18),Z7113,(R u18 Z2554 18),(R u18 Z2554 18)⟩,⟨Z3323,Z7806,Z3323,Z3323⟩⟩,⟨⟨Z698,(R Z5323 u22 22),Z698,Z698⟩,⟨Z1553,(R (R Z6644 u44 44) u108 108),Z1553,Z1553⟩,⟨Z2807,Z7257,Z2807,Z2807⟩,Z3572⟩,⟨⟨Z822,Z5546,Z822,Z822⟩,⟨Z1811,(R (R Z6786 u44 44) u108 108),Z1811,Z1811⟩,⟨(R u121 Z2940 121),(R (R Z7382 u44 44) u108 108),(R u121 Z2940 121),(R u121 Z2940 121)⟩,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3876,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u91 Z970 91),Z5763,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u103 (R u101 Z1995 101) 103),(R (R Z6849 u44 44) u108 108),(R u103 (R u101 Z1995 101) 103),(R u103 (R u101 Z1995 101) 103)⟩,⟨(R u121 Z2978 121),Z7438,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u103 Z346 103),(R (R (R Z4811 u8 8) u22 22) u72 72),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1210,Z6110,Z1210,Z1210⟩,⟨Z2383,(R Z7012 u116 116),Z2383,Z2383⟩,⟨Z3252,(R (R (R Z7714 u44 44) u108 108) u116 116),Z3252,Z3252⟩⟩,⟨⟨Z605,(R (R Z4899 u8 8) u72 72),Z605,Z605⟩,⟨(R u27 Z1403 27),(R (R Z6467 u44 44) u108 108),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2650,Z7149,Z2650,Z2650⟩,⟨Z3385,(R (R Z7830 u44 44) u108 108),Z3385,Z3385⟩⟩,⟨⟨Z720,Z5379,Z720,Z720⟩,⟨Z1609,Z6704,Z1609,Z1609⟩,⟨Z2865,Z7278,Z2865,Z2865⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4733 u8 8) u72 72),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1009,Z5869,Z1009,Z1009⟩,⟨(R (R Z2063 u72 72) u102 102),Z6869,(R (R Z2063 u72 72) u102 102),(R (R Z2063 u72 72) u102 102)⟩,⟨(R Z3076 u44 44),(R (R Z7468 u44 44) u108 108),(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩,⟨⟨Z459,(R (R Z4833 u8 8) u72 72),Z459,Z459⟩,⟨(R Z1248 u72 72),Z6170,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2443,Z7045,Z2443,Z2443⟩,⟨Z3275,Z7775,Z3275,Z3275⟩⟩,⟨⟨Z645,Z5119,Z645,Z645⟩,⟨Z1470,(R (R Z6576 u44 44) u108 108),Z1470,Z1470⟩,⟨Z2666,(R Z7169 u116 116),Z2666,Z2666⟩,Z3446⟩,⟨⟨Z755,(R Z5438 u22 22),Z755,Z755⟩,⟨Z1650,Z6743,Z1650,Z1650⟩,⟨Z2884,Z7335,Z2884,Z2884⟩,Z3718⟩⟩,⟨⟨⟨(R Z163 u8 8),(R (R Z4765 u8 8) u72 72),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1136,(R (R Z6003 u44 44) u108 108),Z1136,Z1136⟩,⟨(R u98 Z2163 98),(R Z6897 u116 116),(R u98 Z2163 98),(R u98 Z2163 98)⟩,⟨Z3166,Z7655,Z3166,Z3166⟩⟩,⟨⟨Z501,(R (R Z4853 u8 8) u72 72),Z501,Z501⟩,⟨(R u18 Z1325 18),Z6234,(R u18 Z1325 18),(R u18 Z1325 18)⟩,⟨(R Z2483 u108 108),Z7070,(R Z2483 u108 108),(R Z2483 u108 108)⟩,⟨Z3306,(R Z7792 u116 116),Z3306,Z3306⟩⟩,⟨⟨Z680,Z5190,Z680,Z680⟩,⟨Z1533,Z6618,Z1533,Z1533⟩,⟨(R (R Z2778 u22 22) u38 38),Z7200,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3519⟩,⟨⟨Z783,(R Z5491 u22 22),Z783,Z783⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u102 102),Z6768,(R (R u98 (R Z1760 u97 97) 98) u102 102),(R (R u98 (R Z1760 u97 97) 98) u102 102)⟩,⟨(R u57 Z2916 57),Z7368,(R u57 Z2916 57),(R u57 Z2916 57)⟩,Z3789⟩⟩,⟨⟨⟨Z247,(R (R Z4786 u8 8) u72 72),Z247,Z247⟩,⟨(R u21 Z1164 21),Z6058,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2332,Z6974,Z2332,Z2332⟩,⟨Z3205,(R Z7674 u116 116),Z3205,Z3205⟩⟩,⟨⟨(R u91 Z554 91),(R (R Z4878 u8 8) u72 72),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1384 91),Z6318,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R (R Z2589 u82 82) u116 116),(R (R Z7121 u44 44) u108 108),(R (R Z2589 u82 82) u116 116),(R (R Z2589 u82 82) u116 116)⟩,⟨Z3337,(R Z7812 u116 116),Z3337,Z3337⟩⟩,⟨⟨Z702,Z5328,Z702,Z702⟩,⟨(R u27 Z1564 27),(R (R Z6648 u44 44) u108 108),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2813,(R Z7261 u116 116),Z2813,Z2813⟩,Z3579⟩,⟨⟨(R Z828 u72 72),Z5576,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1825,Z6791,Z1825,Z1825⟩,⟨(R u121 Z2944 121),Z7386,(R u121 Z2944 121),(R u121 Z2944 121)⟩,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3858,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R u18 (R Z905 u17 17) 18) u22 22),Z5612,(R (R u18 (R Z905 u17 17) 18) u22 22),(R (R u18 (R Z905 u17 17) 18) u22 22)⟩,⟨Z1851,Z6824,Z1851,Z1851⟩,⟨(R u57 Z2949 57),(R Z7392 u116 116),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),(R (R Z4795 u8 8) u72 72),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1183,(R (R Z6076 u44 44) u108 108),Z1183,Z1183⟩,⟨(R Z2355 u38 38),Z7001,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3210,(R Z7682 u116 116),Z3210,Z3210⟩⟩,⟨⟨Z567,(R (R Z4887 u8 8) u72 72),Z567,Z567⟩,⟨(R u91 Z1390 91),Z6326,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2616,(R (R Z7138 u44 44) u108 108),Z2616,Z2616⟩,⟨Z3353,(R (R (R Z7819 u44 44) u108 108) u116 116),Z3353,Z3353⟩⟩,⟨⟨Z707,Z5339,Z707,Z707⟩,⟨(R u91 Z1580 91),Z6670,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2829 u39 39),Z7266,(R Z2829 u39 39),(R Z2829 u39 39)⟩,Z3599⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3884,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u91 Z982 91),Z5783,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u103 (R u101 Z2000 101) 103),Z6857,(R u103 (R u101 Z2000 101) 103),(R u103 (R u101 Z2000 101) 103)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7454 u44 44) u108 108),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4819 u8 8) u72 72),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R Z1225 u8 8) u22 22),Z6138,(R (R Z1225 u8 8) u22 22),(R (R Z1225 u8 8) u22 22)⟩,⟨Z2394,(R (R Z7019 u44 44) u108 108),Z2394,Z2394⟩,⟨Z3263,Z7720,Z3263,Z3263⟩⟩,⟨⟨(R Z615 u108 108),Z4908,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u91 Z1424 91),Z6486,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2655,(R (R Z7156 u44 44) u108 108),Z2655,Z2655⟩,⟨Z3410,Z7835,Z3410,Z3410⟩⟩,⟨⟨Z732,Z5407,Z732,Z732⟩,⟨Z1626,Z6726,Z1626,Z1626⟩,⟨Z2870,(R Z7283 u116 116),Z2870,Z2870⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4744 u8 8) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1037 u82 82) u116 116),Z5962,(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,⟨(R u121 Z2093 121),(R Z6874 u116 116),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R (R Z3103 u108 108) u116 116),(R Z7475 u116 116),(R (R Z3103 u108 108) u116 116),(R (R Z3103 u108 108) u116 116)⟩⟩,⟨⟨Z481,(R (R Z4838 u8 8) u72 72),Z481,Z481⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6202,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2455,Z7050,Z2455,Z2455⟩,⟨Z3282,(R (R Z7780 u44 44) u108 108),Z3282,Z3282⟩⟩,⟨⟨(R (R Z669 u69 69) u109 109),Z5141,(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,⟨(R Z1498 u85 85),(R Z6588 u116 116),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u37 Z2708 37),Z7180,(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3472⟩,⟨⟨Z761,(R Z5443 u22 22),Z761,Z761⟩,⟨Z1655,Z6752,Z1655,Z1655⟩,⟨Z2894,(R (R Z7346 u44 44) u108 108),Z2894,Z2894⟩,Z3743⟩⟩,⟨⟨⟨Z175,(R (R Z4772 u8 8) u72 72),Z175,Z175⟩,⟨(R (R Z1144 u82 82) u85 85),(R Z6013 u116 116),(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨(R Z2217 u108 108),Z6920,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨Z3178,Z7661,Z3178,Z3178⟩⟩,⟨⟨Z509,(R (R Z4858 u8 8) u72 72),Z509,Z509⟩,⟨(R Z1355 u82 82),(R (R Z6266 u44 44) u108 108),(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨(R u121 Z2516 121),(R Z7078 u116 116),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3314,(R (R (R Z7799 u44 44) u108 108) u116 116),Z3314,Z3314⟩⟩,⟨⟨Z685,(R Z5221 u22 22),Z685,Z685⟩,⟨Z1546,(R (R Z6634 u44 44) u108 108),Z1546,Z1546⟩,⟨Z2797,(R Z7234 u116 116),Z2797,Z2797⟩,Z3539⟩,⟨⟨(R Z803 u8 8),(R Z5497 u22 22),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1773,Z6774,Z1773,Z1773⟩,⟨(R u121 Z2932 121),Z7374,(R u121 Z2932 121),(R u121 Z2932 121)⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3862,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R u18 Z909 18) u22 22),Z5735,(R (R u18 Z909 18) u22 22),(R (R u18 Z909 18) u22 22)⟩,⟨(R u37 Z1883 37),Z6830,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u57 Z2953 57),Z7426,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),(R (R (R Z4799 u8 8) u22 22) u72 72),(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨(R Z1197 u85 85),(R Z6087 u116 116),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2374,(R Z7005 u116 116),Z2374,Z2374⟩,⟨Z3233,Z7700,Z3233,Z3233⟩⟩,⟨⟨Z579,(R (R Z4892 u8 8) u72 72),Z579,Z579⟩,⟨Z1394,Z6458,Z1394,Z1394⟩,⟨(R Z2641 u116 116),Z7142,(R Z2641 u116 116),(R Z2641 u116 116)⟩,⟨Z3373,(R (R (R Z7823 u44 44) u108 108) u116 116),Z3373,Z3373⟩⟩,⟨⟨Z711,Z5352,Z711,Z711⟩,⟨(R u91 Z1590 91),(R Z6676 u116 116),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2854 u117 117),Z7270,(R Z2854 u117 117),(R Z2854 u117 117)⟩,Z3614⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R (R (R Z3991 u8 8) u22 22) u72 72),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R u18 Z1000 18),Z5849,(R u18 Z1000 18),(R u18 Z1000 18)⟩,⟨(R (R (R Z2033 u8 8) u38 38) u39 39),Z6861,(R (R (R Z2033 u8 8) u38 38) u39 39),(R (R (R Z2033 u8 8) u38 38) u39 39)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7458,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4823 u8 8) u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1231,(R (R Z6143 u44 44) u108 108),Z1231,Z1231⟩,⟨(R Z2404 u39 39),(R Z7027 u116 116),(R Z2404 u39 39),(R Z2404 u39 39)⟩,⟨Z3268,(R Z7728 u116 116),Z3268,Z3268⟩⟩,⟨⟨Z625,Z5072,Z625,Z625⟩,⟨(R u91 Z1428 91),Z6510,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2659,Z7161,Z2659,Z2659⟩,⟨Z3417,Z7840,Z3417,Z3417⟩⟩,⟨⟨Z739,Z5412,Z739,Z739⟩,⟨Z1640,Z6733,Z1640,Z1640⟩,⟨Z2874,Z7290,Z2874,Z2874⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4751 u8 8) u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1041 u82 82) u116 116),Z5986,(R (R Z1041 u82 82) u116 116),(R (R Z1041 u82 82) u116 116)⟩,⟨Z2117,(R Z6878 u116 116),Z2117,Z2117⟩,⟨(R u57 Z3118 57),Z7481,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z486,(R (R Z4845 u8 8) u72 72),Z486,Z486⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6211,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2469,Z7057,Z2469,Z2469⟩,⟨Z3291,Z7784,Z3291,Z3291⟩⟩,⟨⟨Z673,Z5171,Z673,Z673⟩,⟨Z1504,(R (R Z6601 u44 44) u108 108),Z1504,Z1504⟩,⟨(R u37 (R u21 Z2720 21) 37),Z7185,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,Z3491⟩,⟨⟨Z772,(R Z5477 u22 22),Z772,Z772⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z6757 u44 44) u108 108),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2901,Z7351,Z2901,Z2901⟩,Z3749⟩⟩,⟨⟨⟨Z187,(R (R Z4779 u8 8) u72 72),Z187,Z187⟩,⟨(R u21 Z1149 21),Z6018,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u37 Z2278 37),(R Z6928 u116 116),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3193,(R (R Z7667 u44 44) u108 108),Z3193,Z3193⟩⟩,⟨⟨(R u27 Z518 27),(R (R Z4864 u8 8) u72 72),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1377 27),(R Z6278 u116 116),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2541,Z7110,Z2541,Z2541⟩,⟨Z3319,Z7803,Z3319,Z3319⟩⟩,⟨⟨Z689,(R Z5320 u22 22),Z689,Z689⟩,⟨Z1550,(R (R (R Z6639 u44 44) u108 108) u116 116),Z1550,Z1550⟩,⟨(R (R Z2804 u102 102) u117 117),(R (R Z7241 u44 44) u108 108),(R (R Z2804 u102 102) u117 117),(R (R Z2804 u102 102) u117 117)⟩,Z3550⟩,⟨⟨Z810,(R Z5503 u22 22),Z810,Z810⟩,⟨(R Z1788 u39 39),Z6778,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u121 Z2937 121),(R (R (R Z7379 u44 44) u108 108) u116 116),(R u121 Z2937 121),(R u121 Z2937 121)⟩,Z3818⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3868,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨(R u27 Z954 27),Z5749,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u103 (R u101 Z1986 101) 103),(R Z6835 u116 116),(R u103 (R u101 Z1986 101) 103),(R u103 (R u101 Z1986 101) 103)⟩,⟨(R u121 Z2975 121),(R Z7430 u116 116),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),(R (R (R Z4808 u8 8) u22 22) u72 72),(R (R (R Z324 u5 5) u8 8) u39 39),(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨Z1201,Z6098,Z1201,Z1201⟩,⟨(R (R Z2380 u102 102) u109 109),(R (R Z7009 u44 44) u108 108),(R (R Z2380 u102 102) u109 109),(R (R Z2380 u102 102) u109 109)⟩,⟨Z3245,(R (R Z7705 u44 44) u108 108),Z3245,Z3245⟩⟩,⟨⟨Z593,(R (R Z4896 u8 8) u72 72),Z593,Z593⟩,⟨(R u27 Z1399 27),Z6463,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2646,Z7146,Z2646,Z2646⟩,⟨Z3380,(R (R (R Z7827 u44 44) u108 108) u116 116),Z3380,Z3380⟩⟩,⟨⟨Z715,Z5376,Z715,Z715⟩,⟨(R u91 Z1597 91),(R Z6694 u116 116),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2862,(R (R Z7275 u44 44) u108 108),Z2862,Z2862⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4299,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u18 Z1004 18),Z5857,(R u18 Z1004 18),(R u18 Z1004 18)⟩,⟨(R u103 Z2042 103),(R (R Z6866 u44 44) u108 108),(R u103 Z2042 103),(R u103 Z2042 103)⟩,⟨Z3052,Z7463,Z3052,Z3052⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4827 u8 8) u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1238,(R Z6154 u116 116),Z1238,Z1238⟩,⟨Z2437,Z7041,Z2437,Z2437⟩,⟨Z3272,(R Z7772 u116 116),Z3272,Z3272⟩⟩,⟨⟨(R Z640 u5 5),Z5085,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u21 Z1455 21),Z6570,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2663,Z7165,Z2663,Z2663⟩,⟨Z3441,Z7846,Z3441,Z3441⟩⟩,⟨⟨Z752,(R Z5428 u22 22),Z752,Z752⟩,⟨Z1647,Z6740,Z1647,Z1647⟩,⟨Z2878,(R Z7303 u116 116),Z2878,Z2878⟩,Z3694⟩⟩,⟨⟨⟨Z149,(R (R Z4759 u8 8) u72 72),Z149,Z149⟩,⟨(R (R u21 (R Z1066 u5 5) 21) u22 22),Z5999,(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22)⟩,⟨(R u98 Z2160 98),Z6892,(R u98 Z2160 98),(R u98 Z2160 98)⟩,⟨(R u121 Z3138 121),Z7652,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z496,(R (R Z4850 u8 8) u72 72),Z496,Z496⟩,⟨(R u18 Z1318 18),Z6222,(R u18 Z1318 18),(R u18 Z1318 18)⟩,⟨Z2477,(R Z7064 u116 116),Z2477,Z2477⟩,⟨Z3303,Z7788,Z3303,Z3303⟩⟩,⟨⟨Z677,Z5187,Z677,Z677⟩,⟨(R Z1524 u22 22),Z6606,(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨(R Z2774 u38 38),(R (R Z7195 u44 44) u108 108),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3510⟩,⟨⟨Z776,(R Z5488 u22 22),Z776,Z776⟩,⟨(R u98 Z1754 98),Z6761,(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨(R Z2908 u116 116),Z7365,(R Z2908 u116 116),(R Z2908 u116 116)⟩,Z3757⟩⟩,⟨⟨⟨Z191,(R (R Z4783 u8 8) u72 72),Z191,Z191⟩,⟨Z1158,Z6038,Z1158,Z1158⟩,⟨(R u37 Z2294 37),(R Z6942 u116 116),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨Z3200,(R (R Z7671 u44 44) u108 108),Z3200,Z3200⟩⟩,⟨⟨(R u91 Z544 91),(R (R Z4872 u8 8) u72 72),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1381 91),Z6314,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u18 Z2559 18),(R Z7114 u116 116),(R u18 Z2559 18),(R u18 Z2559 18)⟩,⟨Z3325,(R Z7808 u116 116),Z3325,Z3325⟩⟩,⟨⟨Z699,(R Z5324 u22 22),Z699,Z699⟩,⟨(R u27 Z1554 27),(R (R Z6645 u44 44) u108 108),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2808,(R (R Z7258 u44 44) u108 108),Z2808,Z2808⟩,Z3574⟩,⟨⟨(R Z824 u72 72),Z5548,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R Z1815 u97 97),Z6788,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u121 Z2941 121),Z7383,(R u121 Z2941 121),(R u121 Z2941 121)⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3879,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨(R u91 Z971 91),Z5774,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u103 (R u101 Z1996 101) 103),Z6850,(R u103 (R u101 Z1996 101) 103),(R u103 (R u101 Z1996 101) 103)⟩,⟨(R u121 Z2979 121),Z7439,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R (R Z347 u69 69) u72 72),(R (R (R Z4812 u8 8) u22 22) u72 72),(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨Z1219,Z6122,Z1219,Z1219⟩,⟨Z2385,Z7014,Z2385,Z2385⟩,⟨Z3258,(R (R Z7715 u44 44) u108 108),Z3258,Z3258⟩⟩,⟨⟨Z608,(R (R Z4900 u8 8) u72 72),Z608,Z608⟩,⟨(R u27 Z1404 27),(R (R Z6468 u44 44) u108 108),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2651,(R (R Z7152 u44 44) u108 108),Z2651,Z2651⟩,⟨Z3386,(R (R Z7831 u44 44) u108 108),Z3386,Z3386⟩⟩,⟨⟨Z724,Z5399,Z724,Z724⟩,⟨Z1618,Z6710,Z1618,Z1618⟩,⟨Z2866,(R Z7279 u116 116),Z2866,Z2866⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4734 u8 8) u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1014,Z5870,Z1014,Z1014⟩,⟨(R u57 Z2067 57),(R Z6870 u116 116),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R (R Z3099 u108 108) u116 116),(R (R Z7469 u44 44) u108 108),(R (R Z3099 u108 108) u116 116),(R (R Z3099 u108 108) u116 116)⟩⟩,⟨⟨Z462,(R (R Z4834 u8 8) u72 72),Z462,Z462⟩,⟨Z1249,Z6174,Z1249,Z1249⟩,⟨Z2444,(R (R Z7046 u44 44) u108 108),Z2444,Z2444⟩,⟨Z3276,(R (R Z7776 u44 44) u108 108),Z3276,Z3276⟩⟩,⟨⟨Z647,Z5121,Z647,Z647⟩,⟨Z1476,Z6578,Z1476,Z1476⟩,⟨Z2667,Z7170,Z2667,Z2667⟩,Z3447⟩,⟨⟨Z757,(R Z5439 u22 22),Z757,Z757⟩,⟨Z1651,(R Z6744 u116 116),Z1651,Z1651⟩,⟨Z2887,(R (R Z7336 u44 44) u108 108),Z2887,Z2887⟩,Z3719⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z4766 u8 8) u72 72),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1137,Z6006,Z1137,Z1137⟩,⟨(R Z2166 u108 108),Z6908,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨Z3172,(R Z7656 u116 116),Z3172,Z3172⟩⟩,⟨⟨Z504,(R (R Z4854 u8 8) u72 72),Z504,Z504⟩,⟨(R u18 Z1327 18),Z6246,(R u18 Z1327 18),(R u18 Z1327 18)⟩,⟨(R Z2484 u108 108),Z7071,(R Z2484 u108 108),(R Z2484 u108 108)⟩,⟨Z3309,(R Z7793 u116 116),Z3309,Z3309⟩⟩,⟨⟨Z681,Z5192,Z681,Z681⟩,⟨Z1535,Z6622,Z1535,Z1535⟩,⟨(R (R Z2779 u22 22) u38 38),Z7230,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,Z3521⟩,⟨⟨Z784,(R Z5493 u22 22),Z784,Z784⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u102 102),Z6770,(R (R u98 (R Z1761 u97 97) 98) u102 102),(R (R u98 (R Z1761 u97 97) 98) u102 102)⟩,⟨(R u57 Z2926 57),(R (R Z7370 u44 44) u108 108),(R u57 Z2926 57),(R u57 Z2926 57)⟩,Z3795⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),(R (R Z4787 u8 8) u72 72),(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z1173,Z6066,Z1173,Z1173⟩,⟨(R Z2350 u38 38),(R (R Z6975 u44 44) u108 108),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3206,Z7675,Z3206,Z3206⟩⟩,⟨⟨(R u91 Z555 91),(R (R Z4881 u8 8) u72 72),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1385 91),Z6319,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2594,Z7122,Z2594,Z2594⟩,⟨Z3339,(R Z7813 u116 116),Z3339,Z3339⟩⟩,⟨⟨Z703,Z5334,Z703,Z703⟩,⟨(R u27 Z1566 27),(R (R Z6650 u44 44) u108 108),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2815,Z7262,Z2815,Z2815⟩,Z3589⟩,⟨⟨(R Z829 u72 72),Z5577,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1828,Z6820,Z1828,Z1828⟩,⟨(R u121 Z2945 121),Z7387,(R u121 Z2945 121),(R u121 Z2945 121)⟩,Z3833⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31240 ok31240)
