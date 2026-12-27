import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s20350 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 6862999529118679597084) (lf 57349) (lf 57349)) (node (lf 8412526037914533249156) (lf 846754799297871884) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 16443482325) (lf 3211535)) (node (node (lf 9740205143286557491204) (lf 864785692898099244) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 483379) (lf 7305649321597894688782) (lf 483379) (lf 483379)) (lf 69825498701915) (lf 3244363)) (node (node (lf 7822230220957885309074) (lf 7382392844) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 16845856923) (lf 7231970443788607258660) (lf 16845856923) (lf 16845856923)) (lf 8255299691) (lf 1026927927625547800)) (node (node (lf 121508719730837) (lf 122053777539166) (lf 121508719730837) (lf 121508719730837)) (lf 1728707) (lf 2040053) (lf 125357412614216))) (node (node (node (lf 1335429) (lf 9371909845535072895004) (lf 1335429) (lf 1335429)) (node (lf 335909) (lf 846761396367736844) (lf 335909) (lf 335909)) (lf 14430036119) (lf 3326235)) (node (node (lf 1206988890263601156) (lf 98962489540660) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 134702859460773) (lf 8191345238716696985614) (lf 134702859460773) (lf 134702859460773)) (lf 1859683) (lf 3162463)) (node (node (lf 1677910025) (lf 882786898811584532) (lf 1677910025) (lf 1677910025)) (node (lf 106115557187765) (lf 7305793462074738245692) (lf 106115557187765) (lf 106115557187765)) (lf 13503584176538181550126) (lf 107212987498526)) (node (node (lf 855771350710796430) (lf 6051171642093026263048) (lf 855771350710796430) (lf 855771350710796430)) (lf 98531217821735768159698950) (lf 9372081034554964132026) (lf 126456924258400))) (node (node (node (lf 4630618117) (lf 864777996316704798) (lf 4630618117) (lf 4630618117)) (node (lf 128655344124076) (lf 990895278289027084) (lf 128655344124076) (lf 128655344124076)) (lf 6376087579) (lf 3309873)) (node (node (lf 1812127763) (lf 9150621013826612281444) (lf 1812127763) (lf 1812127763)) (node (lf 1466519) (lf 846758101054357524) (lf 1466519) (lf 1466519)) (lf 134155788370116) (lf 3285391)) (node (node (lf 120407194820755) (lf 90167335870500) (lf 120407194820755) (lf 120407194820755)) (node (lf 9298023808194401697964) (lf 8191246189211708604484) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 2056403) (lf 878300894926897196)) (node (node (lf 1297089473536049180) (lf 8191047997842755108872) (lf 1297089473536049180) (lf 1297089473536049180)) (lf 1925315) (lf 2089087) (lf 711652310450946072))) (node (node (node (lf 4764852231) (lf 864783492264230952) (lf 4764852231) (lf 4764852231)) (node (lf 7449600047) (lf 122053039210508) (lf 7449600047) (lf 7449600047)) (lf 68725718605909) (lf 3309885)) (node (node (lf 83418980840616371656237060) (lf 135798813720584) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 12953526453) (lf 7231970438291049119770) (lf 12953526453) (lf 12953526453)) (lf 6913040425) (lf 3219847)) (node (node (lf 33537051025421) (lf 107764152893508) (lf 33537051025421) (lf 33537051025421)) (node (lf 12819325087) (lf 120953661915228) (lf 12819325087) (lf 12819325087)) (lf 16980549845) (lf 1035935128759353396)) (node (node (lf 88255274414894044026257412) (lf 8117450172732132589576) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 8043744303020015894674) (lf 3252619) (lf 6641584557038233780252)))) (node (node (node (node (lf 548869) (lf 7084387479601361141788) (lf 548869) (lf 548869)) (node (lf 11342766243) (lf 999877188910170124) (lf 11342766243) (lf 11342766243)) (lf 16443416725) (lf 3326223)) (node (node (lf 9740205152083657170948) (lf 1026915279752134700) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 1532083) (lf 8117414147233648443406) (lf 1532083) (lf 1532083)) (lf 69825364451415) (lf 3342675)) (node (node (lf 2080579607) (lf 882783596854009870) (lf 2080579607) (lf 2080579607)) (node (lf 35738222026781) (lf 8117450188125295378468) (lf 35738222026781) (lf 35738222026781)) (lf 1639378441399517284) (lf 878294296783290396)) (node (node (lf 120958896808084) (lf 16576790636) (lf 120958896808084) (lf 120958896808084)) (lf 11953940565910847266882) (lf 8523849851) (lf 138551552344136))) (node (node (node (lf 1597575) (lf 9150611967044938924060) (lf 1597575) (lf 1597575)) (node (lf 92919941079177) (lf 999883785980035084) (lf 92919941079177) (lf 92919941079177)) (lf 16711868569) (lf 3391779)) (node (node (lf 9961593097067773902854) (lf 1026922976333529146) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 9002857885867424759956) (lf 999877189984567310) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 15504007331) (lf 3514795)) (node (node (lf 101715094446217) (lf 81371242848276) (lf 101715094446217) (lf 101715094446217)) (node (lf 103916399665309) (lf 882808888440160316) (lf 103916399665309) (lf 103916399665309)) (lf 1007667) (lf 1026927928028200990)) (node (node (lf 999903581552427150) (lf 5682263782215928414216) (lf 999903581552427150) (lf 999903581552427150)) (lf 1035945575395639430) (lf 68726792364093) (lf 1117018065000661092))) (node (node (node (lf 10000343173) (lf 774711499716657192) (lf 10000343173) (lf 10000343173)) (node (lf 4094009381) (lf 891820483057057804) (lf 4094009381) (lf 4094009381)) (lf 14832853203) (lf 3424565)) (node (node (lf 14161191059) (lf 74774776741896) (lf 14161191059) (lf 14161191059)) (node (lf 1368215) (lf 882786898073387028) (lf 1368215) (lf 1368215)) (lf 134155788124324) (lf 3359091)) (node (node (lf 981871590655615122) (lf 103366106382396) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 4362592315) (lf 990899677409542212) (lf 4362592315) (lf 4362592315)) (lf 8389599349) (lf 94564442988588)) (node (node (lf 10699552943005363372067) (lf 7231862342004387381256) (lf 10699552943005363372067) (lf 10699552943005363372067)) (lf 7449731143) (lf 17114816735) (lf 9297915701458217795608))) (node (node (node (lf 10134560903) (lf 1035920280117641256) (lf 10134560903) (lf 10134560903)) (node (lf 12819226767) (lf 7305577264003856629774) (lf 12819226767) (lf 12819226767)) (lf 68725718556701) (lf 3195205)) (node (node (lf 117108525670547) (lf 98415820259340) (lf 117108525670547) (lf 117108525670547)) (node (lf 12953526441) (lf 7305793443383040573466) (lf 12953526441) (lf 12953526441)) (lf 8121000009) (lf 3441021)) (node (node (lf 4093878293) (lf 107764152909892) (lf 4093878293) (lf 4093878293)) (lf 532543) (lf 16443416757) (lf 1026927929907249210)) (node (node (lf 99517413499043) (lf 8117459179931387346952) (lf 99517413499043) (lf 99517413499043)) (lf 46734814781461) (lf 3178761) (lf 7895963154052764991516)))) (node (node (node (node (lf 548871) (lf 8412580074508629049372) (lf 548871) (lf 548871)) (node (lf 15503515811) (lf 738671705165299724) (lf 15503515811) (lf 15503515811)) (lf 1761367) (lf 3277077)) (node (node (lf 11342520453) (lf 8486529189186280128556) (lf 11342520453) (lf 11342520453)) (node (lf 93089501971846011145191444) (lf 7305793436785970806798) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 105785658228184424664121374) (lf 3408215)) (node (node (lf 10671562903) (lf 891811142040076302) (lf 10671562903) (lf 10671562903)) (node (lf 68723839311925) (lf 891802893421166628) (lf 68723839311925) (lf 68723839311925)) (lf 1639378441399468076) (lf 864776894657298443)) (node (node (lf 6375596059) (lf 738665108095467528) (lf 6375596059) (lf 6375596059)) (lf 125358554259650) (lf 16980599019) (lf 1035944475614822484))) (node (node (node (lf 873787397950718084) (lf 756691603649003550) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 92919873962120) (lf 882795691481792524) (lf 92919873962120) (lf 92919873962120)) (lf 16644751512) (lf 3309861)) (node (node (lf 11745222791) (lf 1117018059967332424) (lf 11745222791) (lf 11745222791)) (node (lf 93696104730989123072213014) (lf 8117261028144852451348) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 6778806341) (lf 3195245)) (node (node (lf 1269787) (lf 98416626352154) (lf 1269787) (lf 1269787)) (node (lf 106115557138605) (lf 891816087694917692) (lf 106115557138605) (lf 106115557138605)) (lf 2007267) (lf 878307491728326696)) (node (node (lf 4362330137) (lf 8117233999950018412552) (lf 4362330137) (lf 4362330137)) (lf 4899512329) (lf 14020088509751603462204) (lf 1135033563021803622))) (node (node (node (lf 13221666949) (lf 9297933724652820332584) (lf 13221666949) (lf 13221666949)) (node (lf 7315365933) (lf 107759522054156) (lf 7315365933) (lf 7315365933)) (lf 16846151899) (lf 3359031)) (node (node (lf 1220629) (lf 806234502379896840) (lf 1220629) (lf 1220629)) (node (lf 4362543157) (lf 990873289130475540) (lf 4362543157) (lf 4362543157)) (lf 127008828350631) (lf 3506547)) (node (node (lf 1286173) (lf 891820490371940420) (lf 1286173) (lf 1286173)) (node (lf 4228341807) (lf 107759522381892) (lf 4228341807) (lf 4228341807)) (lf 8389566549) (lf 878300895061114926)) (node (node (lf 1368227) (lf 738665112927502344) (lf 1368227) (lf 1368227)) (lf 7449731087) (lf 2089209) (lf 7084261378811794538524))) (node (node (node (lf 11208351879) (lf 1116985074618466344) (lf 11208351879) (lf 11208351879)) (node (lf 4362461225) (lf 666610817558544398) (lf 4362461225) (lf 4362461225)) (lf 12839492372788973043740) (lf 3342661)) (node (node (lf 99516071190661) (lf 107756703342604) (lf 99516071190661) (lf 99516071190661)) (node (lf 9150449853405299277976) (lf 882790196742488090) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 1621361843396968520) (lf 3408255)) (node (node (lf 6241624093) (lf 108863664537670) (lf 6241624093) (lf 6241624093)) (lf 12953559225) (lf 974951) (lf 1026927930309902400)) (node (node (lf 125905692598437) (lf 990866692060708872) (lf 125905692598437) (lf 125905692598437)) (lf 64327135043605) (lf 3326217) (lf 9150341751067296202780)))) (node (node (node (node (lf 548899) (lf 1035913683047874588) (lf 548899) (lf 548899)) (node (lf 8486285992611741450374) (lf 990873288056143884) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 14967038163) (lf 3195163)) (node (node (lf 106507) (lf 95663954657326) (lf 106507) (lf 106507)) (node (lf 103916265447589) (lf 882783599672721422) (lf 103916265447589) (lf 103916265447589)) (lf 122610177982622) (lf 3195229)) (node (node (lf 14429708439) (lf 78073312411662) (lf 14429708439) (lf 14429708439)) (node (lf 95507501207548606221221916) (lf 990882085357715492) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 13503584176538450182222) (lf 1026927927893983260)) (node (node (lf 52228882915343) (lf 990866690986311688) (lf 52228882915343) (lf 52228882915343)) (lf 1630279) (lf 17114816731) (lf 1026938375871692886))) (node (node (node (lf 2483101701) (lf 783713203023888414) (lf 2483101701) (lf 2483101701)) (node (lf 15772000419) (lf 90167201529868) (lf 15772000419) (lf 15772000419)) (lf 6241869907) (lf 3178801)) (node (node (lf 1163400) (lf 1135032458745249888) (lf 1163400) (lf 1163400)) (node (lf 1515671) (lf 738671709997269012) (lf 1515671) (lf 1515671)) (lf 6778560549) (lf 3342701)) (node (node (lf 85232590957988797898440714) (lf 1112510065246175268) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 103915996946589) (lf 999902478617788476) (lf 103915996946589) (lf 103915996946589)) (lf 2023651) (lf 1035920280117379083)) (node (node (lf 6510092317) (lf 6051225685288554807304) (lf 6510092317) (lf 6510092317)) (lf 876611) (lf 16980549821) (lf 6198808653873847435288))) (node (node (node (lf 1006706695) (lf 8412499016312405999656) (lf 1006706695) (lf 1006706695)) (node (lf 12684992677) (lf 108859033698316) (lf 12684992677) (lf 12684992677)) (lf 9224371956933029675162) (lf 3359035)) (node (node (lf 83417800140907063963435012) (lf 990890333439754248) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 8120705081) (lf 81371243315220) (lf 8120705081) (lf 8120705081)) (lf 135255433986214) (lf 3424633)) (node (node (lf 6241361947) (lf 990899678147739716) (lf 6241361947) (lf 6241361947)) (node (lf 12953575611) (lf 999907976310145094) (lf 12953575611) (lf 12953575611)) (lf 16980582645) (lf 878304193998700596)) (node (node (lf 88253503491431971867082756) (lf 8191201120230085984264) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 102157552558725185994768402) (lf 2040001) (lf 8412426952121298173980))) (node (node (node (lf 1122313) (lf 9150611973642008690728) (lf 1122313) (lf 1122313)) (node (lf 167130062766120) (lf 8117261024846317568014) (lf 167130062766120) (lf 167130062766120)) (lf 121510666338460) (lf 3293511)) (node (node (lf 117110136348821) (lf 135802974158860) (lf 117110136348821) (lf 117110136348821)) (node (lf 12819341499) (lf 990876587799576602) (lf 12819341499) (lf 12819341499)) (lf 1621361843262521384) (lf 878294296514854936)) (node (node (lf 51131384569869) (lf 120953661784115) (lf 51131384569869) (lf 51131384569869)) (lf 680003) (lf 2023655) (lf 117660831105096)) (node (node (lf 125906229436549) (lf 74774173548552) (lf 125906229436549) (lf 125906229436549)) (lf 14295916741) (lf 3260685) (lf 7822194192156302082076))))) (node (node (node (node (node (lf 90117) (lf 7084360458003596869660) (lf 90117) (lf 90117)) (node (lf 8412526040113556504708) (lf 882783596853706764) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 14832803989) (lf 3244303)) (node (node (lf 9740205152082650513412) (lf 94564443029548) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 417827) (lf 8117306060842591354894) (lf 417827) (lf 417827)) (lf 69825498701911) (lf 3260747)) (node (node (lf 7822230218758660702340) (lf 12013387788) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9224227824150620029082) (lf 8191201135623248773156) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 1925347) (lf 1035935126880305176)) (node (node (lf 103364630364308) (lf 135804585099358) (lf 103364630364308) (lf 103364630364308)) (lf 1859779) (lf 16712114361) (lf 126450682888203))) (node (node (node (lf 1597573) (lf 1026906483659112476) (lf 1597573) (lf 1597573)) (node (lf 2751766537) (lf 882790193923571724) (lf 2751766537) (lf 2751766537)) (lf 9076798001593970114710) (lf 3178785)) (node (node (lf 1206988891270258698) (lf 1026919677798645812) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 134702859460757) (lf 990869990595592206) (lf 134702859460757) (lf 134702859460757)) (lf 15504023779) (lf 3211615)) (node (node (lf 1677893641) (lf 1112510064172433428) (lf 1677893641) (lf 1677893641)) (node (lf 106115557187757) (lf 8117450201319434911804) (lf 106115557187757) (lf 106115557187757)) (lf 110621361574202983892762670) (lf 954870333990141982)) (node (node (lf 999886538786652302) (lf 7231763262812585050120) (lf 999886538786652302) (lf 999886538786652302)) (lf 126458200121538) (lf 2072701) (lf 136352529055840))) (node (node (node (lf 2483200005) (lf 86867861635102) (lf 2483200005) (lf 2483200005)) (node (lf 128655344107682) (lf 999902477677985804) (lf 128655344107682) (lf 128655344107682)) (lf 6107586587) (lf 3326257)) (node (node (lf 5570256915) (lf 16576790579) (lf 5570256915) (lf 5570256915)) (node (lf 1564839) (lf 7305793440084505690132) (lf 1564839) (lf 1564839)) (lf 134155788370084) (lf 3309935)) (node (node (lf 120409073901723) (lf 98417297440804) (lf 120409073901723) (lf 120409073901723)) (node (lf 9298023808194401697948) (lf 891820485607211076) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 1859795) (lf 878304193461829676)) (node (node (lf 1297089473536049176) (lf 693629116653715464) (lf 1297089473536049176) (lf 1297089473536049176)) (lf 1925339) (lf 69826438225983) (lf 6420223625954293252120))) (node (node (node (lf 4764917767) (lf 864783493874843688) (lf 4764917767) (lf 4764917767)) (node (lf 7449468943) (lf 122053173428236) (lf 7449468943) (lf 7449468943)) (lf 68725987057749) (lf 3350935)) (node (node (lf 99516071190675) (lf 74774173081608) (lf 99516071190675) (lf 99516071190675)) (node (lf 12416622761) (lf 8117414153830718210074) (lf 12416622761) (lf 12416622761)) (lf 8121016393) (lf 3375485)) (node (node (lf 51129237069837) (lf 107760126361668) (lf 51129237069837) (lf 51129237069837)) (node (lf 17114325179) (lf 122053173543006) (lf 17114325179) (lf 17114325179)) (lf 16980549813) (lf 1116999922052169780)) (node (node (lf 88255274414894044227608580) (lf 8191237149027105013768) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 1744981) (lf 3318163) (lf 6862945485923151052828)))) (node (node (node (node (lf 90119) (lf 9297996768450533867548) (lf 90119) (lf 90119)) (node (lf 11745435815) (lf 78072573444108) (lf 11745435815) (lf 11745435815)) (lf 121510330671253) (lf 3178773)) (node (node (lf 10268778631) (lf 1035922479141093420) (lf 10268778631) (lf 10268778631)) (node (lf 1466531) (lf 8191201123528620867598) (lf 1466531) (lf 1466531)) (lf 69825364418591) (lf 3391829)) (node (node (lf 5838675991) (lf 882803942785318926) (lf 5838675991) (lf 5838675991)) (node (lf 68723839311931) (lf 8191237164420267802660) (lf 68723839311931) (lf 68723839311931)) (lf 1639370194860933164) (lf 878296495806578716)) (node (node (lf 1302559) (lf 639585914816921608) (lf 1302559) (lf 1302559)) (lf 11953868501719538221060) (lf 8389615723) (lf 139651063988296))) (node (node (node (lf 1335443) (lf 9298185919634883772444) (lf 1335443) (lf 1335443)) (node (lf 101716168319113) (lf 84669643309068) (lf 101716168319113) (lf 101716168319113)) (lf 16711852185) (lf 3178789)) (node (node (lf 9961593105863866925062) (lf 105559559307328) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 9002839869819446395028) (lf 78072708431886) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 8634112179769926238370) (lf 3178857)) (node (node (lf 10268876937) (lf 98416223698964) (lf 10268876937) (lf 10268876937)) (node (lf 139100906021045) (lf 8117459208518689669180) (lf 139100906021045) (lf 139100906021045)) (lf 111830139851395718072385586) (lf 1116999920575774750)) (node (node (lf 2080612377) (lf 6051198663690790535176) (lf 2080612377) (lf 2080612377)) (lf 4899528773) (lf 14020088513050675347516) (lf 1135032463510175844))) (node (node (node (lf 11074084997) (lf 774711501327269928) (lf 11074084997) (lf 11074084997)) (node (lf 3020201997) (lf 990899676335603724) (lf 3020201997) (lf 3020201997)) (lf 16846135515) (lf 3473717)) (node (node (lf 10403111059) (lf 135798812934152) (lf 10403111059) (lf 10403111059)) (node (lf 2023591) (lf 882786898207604756) (lf 2023591) (lf 2023591)) (lf 1892455) (lf 3391859)) (node (node (lf 981886983952629915) (lf 135802303381564) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 4362592303) (lf 990899677543759940) (lf 4362592303) (lf 4362592303)) (lf 8121131093) (lf 1026927928967725100)) (node (node (lf 11208532131) (lf 7305649318299359805448) (lf 11208532131) (lf 11208532131)) (lf 5302181903) (lf 17114587327) (lf 864774696171208728))) (node (node (node (lf 11208302727) (lf 1116985074618269736) (lf 11208302727) (lf 11208302727)) (node (lf 104465350049934) (lf 8117234003248553295886) (lf 104465350049934) (lf 104465350049934)) (lf 12839492374438441861204) (lf 3227973)) (node (node (lf 117110136283283) (lf 135799215603724) (lf 117110136283283) (lf 117110136283283)) (node (lf 12953526425) (lf 8117450182627737239578) (lf 12953526425) (lf 12953526425)) (lf 8120999977) (lf 3539325)) (node (node (lf 6241361941) (lf 108863664521286) (lf 6241361941) (lf 6241361941)) (lf 532541) (lf 9298276040562678857908) (lf 1116999922454822970)) (node (node (lf 125906229436579) (lf 8191246156226359771144) (lf 125906229436579) (lf 125906229436579)) (lf 64327672045637) (lf 3211529) (lf 756690505747988508)))) (node (node (node (node (lf 286731) (lf 9150449837458353291292) (lf 286731) (lf 286731)) (node (lf 11745419399) (lf 846758097832804364) (lf 11745419399) (lf 11745419399)) (lf 52232641372183) (lf 3227927)) (node (node (lf 92919001325701) (lf 9150611975841031946284) (lf 92919001325701) (lf 92919001325701)) (node (lf 93091568025198314593337380) (lf 8117450176030667472910) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 122610245099679) (lf 3424599)) (node (node (lf 14429659287) (lf 999897533097164814) (lf 14429659287) (lf 14429659287)) (node (lf 68723839311917) (lf 891802893555384356) (lf 68723839311917) (lf 68723839311917)) (lf 69826438324271) (lf 107212853280796)) (node (node (lf 6375596055) (lf 846751500762972168) (lf 6375596055) (lf 6375596055)) (lf 116561454579844) (lf 16980599003) (lf 1117009268907638868))) (node (node (node (lf 1089541) (lf 756691605259616286) (lf 1089541) (lf 1089541)) (node (lf 101166412513416) (lf 891802890870751244) (lf 101166412513416) (lf 101166412513416)) (lf 16644735128) (lf 3326245)) (node (node (lf 11745353871) (lf 1117019159478976584) (lf 11745353871) (lf 11745353871)) (node (lf 1515699) (lf 693635713723482132) (lf 1515699) (lf 1515699)) (lf 6778806309) (lf 3244397)) (node (node (lf 85231410240267290920763402) (lf 135800021696538) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 106115557138589) (lf 8191345264005464424508) (lf 106115557138589) (lf 106115557138589)) (lf 2007251) (lf 107213658587176)) (node (node (lf 6509813785) (lf 8191020976244990836744) (lf 6509813785) (lf 6509813785)) (lf 1477220814650114056) (lf 16980599005) (lf 1144040762276560998))) (node (node (node (lf 13221798021) (lf 9371720700947792756776) (lf 13221798021) (lf 13221798021)) (node (lf 7315234829) (lf 990900775847247884) (lf 7315234829) (lf 7315234829)) (lf 14967070875) (lf 3408183)) (node (node (lf 46731190542357) (lf 882803942382665736) (lf 46731190542357) (lf 46731190542357)) (node (lf 3825639449) (lf 990873289264693268) (lf 3825639449) (lf 3825639449)) (lf 135255434215622) (lf 3252619)) (node (node (lf 1946378261) (lf 891820486345408580) (lf 1946378261) (lf 1946378261)) (node (lf 8523341883) (lf 990900776921169990) (lf 8523341883) (lf 8523341883)) (lf 8389566517) (lf 107214061240366)) (node (node (lf 1859747) (lf 738665113061720072) (lf 1859747) (lf 1859747)) (lf 1728595) (lf 2089153) (lf 711654507863588892))) (node (node (node (lf 13355835527) (lf 1134999473396383784) (lf 13355835527) (lf 13355835527)) (node (lf 4362444841) (lf 6051225688587089690638) (lf 4362444841) (lf 4362444841)) (lf 12839492374438441811996) (lf 3162439)) (node (node (lf 117108257235077) (lf 107764152565772) (lf 117108257235077) (lf 117108257235077)) (node (lf 1531963) (lf 891797395863027738) (lf 1531963) (lf 1531963)) (lf 1621361843396968488) (lf 3441023)) (node (node (lf 33537050976269) (lf 135802974486598) (lf 33537050976269) (lf 33537050976269)) (lf 106115624304824) (lf 974935) (lf 1035935129564659776)) (node (node (lf 125906229469349) (lf 990866692194926600) (lf 125906229469349) (lf 125906229469349)) (lf 12544308438262509879364) (lf 3178765) (lf 9297915703657241051164)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1116978477548503068) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1384489) (lf 81371108376588) (lf 1384489) (lf 1384489)) (lf 14430134471) (lf 3244315)) (node (node (lf 122891) (lf 1035923578652721198) (lf 122891) (lf 122891)) (node (lf 103916265447573) (lf 8117459183229922230286) (lf 103916265447573) (lf 103916265447573)) (lf 139652943790238) (lf 3277149)) (node (node (lf 14429642887) (lf 135799216373774) (lf 14429642887) (lf 14429642887)) (node (lf 95509714830349899919622172) (lf 999889284478255140) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 13503584176538450182190) (lf 1116999920441557020)) (node (node (lf 122606218076311) (lf 999873890375270408) (lf 122606218076311) (lf 122606218076311)) (lf 98531217821735768226848834) (lf 17114816699) (lf 1035945575126450262))) (node (node (node (lf 4630585349) (lf 810734800788160542) (lf 4630585349) (lf 4630585349)) (node (lf 15772115117) (lf 90167335747596) (lf 15772115117) (lf 15772115117)) (lf 8255152219) (lf 3211569)) (node (node (lf 1204243) (lf 1144039658134208608) (lf 1204243) (lf 1204243)) (node (lf 2023609) (lf 7231970434992514236436) (lf 2023609) (lf 2023609)) (lf 59930162274341) (lf 3162479)) (node (node (lf 87421711769747) (lf 98417297424420) (lf 87421711769747) (lf 87421711769747)) (node (lf 139100905971885) (lf 999902478752006204) (lf 139100905971885) (lf 139100905971885)) (lf 2023635) (lf 1035935127954047016)) (node (node (lf 6510092313) (lf 6936669400828223897608) (lf 6510092313) (lf 6510092313)) (lf 876635) (lf 16980353213) (lf 6346382606463792283672))) (node (node (node (lf 1543577607) (lf 8486285992607378423848) (lf 1543577607) (lf 1543577607)) (node (lf 12617883812) (lf 999920069864292364) (lf 12617883812) (lf 12617883812)) (lf 1810525) (lf 3391803)) (node (node (lf 83418980732527781374738436) (lf 74774038863880) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3825541145) (lf 8191093043734633545754) (lf 3825541145) (lf 3825541145)) (lf 1108012517094375590) (lf 3449251)) (node (node (lf 15944730714125) (lf 999906875724562483) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953575599) (lf 108859034009670) (lf 12953575599) (lf 12953575599)) (lf 16712114405) (lf 107214463893556)) (node (node (lf 88255274414894044227608610) (lf 846751503984590856) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (lf 14430150867) (lf 139654890193088) (lf 9150296715071022415900))) (node (node (node (lf 40133852209159) (lf 9150620980841263448104) (lf 40133852209159) (lf 40133852209159)) (node (lf 167130062749736) (lf 693632415188598798) (lf 167130062749736) (lf 167130062749736)) (lf 138553297944732) (lf 3457353)) (node (node (lf 117110136283269) (lf 135804450734092) (lf 117110136283269) (lf 117110136283269)) (node (lf 12685107355) (lf 999883786920116250) (lf 12685107355) (lf 12685107355)) (lf 1925227) (lf 878300893584719896)) (node (node (lf 103914386186389) (lf 120958292443228) (lf 103914386186389) (lf 103914386186389)) (lf 811075) (lf 2023639) (lf 6443040779)) (node (node (lf 6641602578041397330052) (lf 666610811518697484) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 14295916693) (lf 3293453) (lf 774704904257503260))))) (node (node (node (node (node (lf 155653) (lf 810733701276532764) (lf 155653) (lf 155653)) (node (lf 8412526040113757855876) (lf 891790796242665484) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 16443416773) (lf 3260687)) (node (node (lf 79791760605869319544422404) (lf 954857685445673004) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 417811) (lf 738668411462385678) (lf 417811) (lf 417811)) (lf 53332690001951) (lf 3293515)) (node (node (lf 7822230220957683957892) (lf 16576790540) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1548349) (lf 846766897147379748) (lf 1548349) (lf 1548349)) (lf 2056427) (lf 1116999920173121560)) (node (node (lf 120956816408724) (lf 7382859827) (lf 120956816408724) (lf 120956816408724)) (lf 1613893) (lf 2039993) (lf 126456924258376))) (node (node (node (lf 1204359) (lf 1116978477548699676) (lf 1204359) (lf 1204359)) (node (lf 466985) (lf 891797393312530444) (lf 466985) (lf 466985)) (lf 16711868629) (lf 3211553)) (node (node (lf 9887652997285959254020) (lf 1035926877187604532) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 6936804533563976614036) (lf 990869990729809934) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 15772459235) (lf 3318163)) (node (node (lf 3825410057) (lf 98416223682580) (lf 3825410057) (lf 3825410057)) (node (lf 106115557187741) (lf 8191237177614407335996) (lf 106115557187741) (lf 106115557187741)) (lf 1007733) (lf 963877533244899358)) (node (node (lf 999903581552459926) (lf 639585921125171208) (lf 999903581552459926) (lf 999903581552459926)) (lf 117661100425350) (lf 68727732019293) (lf 139651063988320))) (node (node (node (lf 4630683653) (lf 1026907583170740254) (lf 4630683653) (lf 4630683653)) (node (lf 128655344124066) (lf 103361341259788) (lf 128655344124066) (lf 128655344124066)) (lf 8255135771) (lf 3375413)) (node (node (lf 10134659219) (lf 74770213339144) (lf 10134659219) (lf 10134659219)) (node (lf 1564823) (lf 8117450179329202356244) (lf 1564823) (lf 1564823)) (lf 125909249589412) (lf 3342703)) (node (node (lf 120409073868947) (lf 999902483382517820) (lf 120409073868947) (lf 120409073868947)) (node (lf 9298010295745849426076) (lf 891820485741428804) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 1859763) (lf 107213927022636)) (node (node (lf 1297089473536032792) (lf 693629116787933192) (lf 1297089473536032792) (lf 1297089473536032792)) (lf 15705260226) (lf 14093884496544902529086) (lf 6862945483724127797272))) (node (node (node (lf 4765048839) (lf 92365419773992) (lf 4765048839) (lf 4765048839)) (node (lf 11142328850567594819598) (lf 7382859788) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 53332555767837) (lf 3547567)) (node (node (lf 117108257235091) (lf 98415418392584) (lf 117108257235091) (lf 117108257235091)) (node (lf 12416622745) (lf 8191201130125690634266) (lf 12416622745) (lf 12416622745)) (lf 8121016361) (lf 3391869)) (node (node (lf 51131384569883) (lf 135802840252484) (lf 51131384569883) (lf 51131384569883)) (lf 12819226783) (lf 16443547861) (lf 107214866546746)) (node (node (lf 95119098552483) (lf 882780301003620360) (lf 95119098552483) (lf 95119098552483)) (lf 51132995625029) (lf 3547567) (lf 7084306414808068325404)))) (node (node (node (node (lf 155655) (lf 864776895194464284) (lf 155655) (lf 155655)) (node (lf 11342766215) (lf 78072707661836) (lf 11342766215) (lf 11342766215)) (lf 134704470204565) (lf 3195157)) (node (node (lf 92919001325703) (lf 1116987273641721900) (lf 92919001325703) (lf 92919001325703)) (node (lf 1466515) (lf 846754802519474190) (lf 1466515) (lf 1466515)) (lf 105785658228184424664186958) (lf 3490133)) (node (node (lf 5838725143) (lf 882783600276701198) (lf 5838725143) (lf 5838725143)) (node (lf 68723570860085) (lf 882795694166409252) (lf 68723570860085) (lf 68723570860085)) (lf 1639378441399517228) (lf 878300893853155356)) (node (node (lf 2080595991) (lf 666607512983797768) (lf 2080595991) (lf 2080595991)) (lf 11953940559313576148996) (lf 8389615675) (lf 116561319559252))) (node (node (node (lf 1597587) (lf 9150620974244193681436) (lf 1597587) (lf 1597587)) (node (lf 828755251310133384) (lf 84669777526796) (lf 828755251310133384) (lf 828755251310133384)) (lf 16644751572) (lf 3195173)) (node (node (lf 9961593105864873598986) (lf 126450683084872) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 9002857884217955877012) (lf 6936669407425293664276) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1876069) (lf 3309929)) (node (node (lf 12416393365) (lf 135799619043348) (lf 12416393365) (lf 12416393365)) (node (lf 103916399599773) (lf 8191246184813662093372) (lf 103916399599773) (lf 103916399599773)) (lf 2023669) (lf 1144021518340046878)) (node (node (lf 4362330141) (lf 6936642379230459625480) (lf 4362330141) (lf 4362330141)) (lf 40136939708425) (lf 14020088513050675216444) (lf 1144039662764933220))) (node (node (node (lf 13221568645) (lf 8412490009113151242280) (lf 13221568645) (lf 13221568645)) (node (lf 7315234853) (lf 999906875724562444) (lf 7315234853) (lf 7315234853)) (lf 14832853147) (lf 3506485)) (node (node (lf 14161240211) (lf 806222407751811080) (lf 14161240211) (lf 14161240211)) (node (lf 2023575) (lf 891794097328144404) (lf 2023575) (lf 2023575)) (lf 7449927751) (lf 3424627)) (node (node (lf 981886983818403986) (lf 103361475477555) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 4362592287) (lf 999906876664299588) (lf 4362592287) (lf 4362592287)) (lf 8121131061) (lf 1035935128222482476)) (node (node (lf 1351843) (lf 8117306057544056471560) (lf 1351843) (lf 1351843)) (lf 7449862223) (lf 1148555360443547838) (lf 864774697781821464))) (node (node (node (lf 13355786375) (lf 8486457129393218813992) (lf 13355786375) (lf 13355786375)) (node (lf 3154485289) (lf 8191020979543525720078) (lf 3154485289) (lf 3154485289)) (lf 12839366271999406669852) (lf 3260741)) (node (node (lf 99516339658901) (lf 135799618306060) (lf 99516339658901) (lf 99516339658901)) (node (lf 12416524441) (lf 8191237158922709663770) (lf 12416524441) (lf 12416524441)) (lf 6778593321) (lf 3359103)) (node (node (lf 4093878285) (lf 135802974470214) (lf 4093878285) (lf 4093878285)) (lf 532537) (lf 991351) (lf 107215269199936)) (node (node (lf 99517413531813) (lf 891787500258377736) (lf 99517413531813) (lf 99517413531813)) (lf 51132995510293) (lf 3227913) (lf 8412471988117571960860)))) (node (node (node (node (lf 286739) (lf 9298023790048298139676) (lf 286739) (lf 286739)) (node (lf 15503581351) (lf 882786895388639244) (lf 15503581351) (lf 15503581351)) (lf 12618104422856248672278) (lf 3375385)) (node (node (lf 11342651529) (lf 810743596881182766) (lf 11342651529) (lf 11342651529)) (node (lf 93091568025198314593337364) (lf 8191237152325639897102) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 140202699579551) (lf 3490135)) (node (node (lf 10671546515) (lf 78072573747214) (lf 10671546515) (lf 10671546515)) (node (lf 68723570810925) (lf 8191345250811324891172) (lf 68723570810925) (lf 68723570810925)) (lf 69826438291503) (lf 954870333855924252)) (node (node (lf 6375596047) (lf 882780298318807048) (lf 6375596047) (lf 6375596047)) (lf 125357547602052) (lf 16980598971) (lf 1144030866671910996))) (node (node (node (lf 872488965) (lf 8412471989217083588638) (lf 872488965) (lf 872488965)) (node (lf 101166412497032) (lf 990882084149297164) (lf 101166412497032) (lf 101166412497032)) (lf 1794139) (lf 3440943)) (node (node (lf 95668115988614) (lf 1026937269984690260) (lf 95668115988614) (lf 95668115988614)) (node (lf 1564857) (lf 693635713857699860) (lf 1564857) (lf 1564857)) (lf 7315693637) (lf 3260781)) (node (node (lf 85232590831888008332066826) (lf 882803944261713956) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 139101174472885) (lf 990895279363031100) (lf 139101174472885) (lf 139101174472885)) (lf 2007219) (lf 107213658783784)) (node (node (lf 6510092319) (lf 666607518889443336) (lf 6510092319) (lf 6510092319)) (lf 745551) (lf 139105067049149) (lf 1135043458626453624))) (node (node (node (lf 882795696851320965) (lf 783718698971414568) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 59926403915789) (lf 999907975236206604) (lf 59926403915789) (lf 59926403915789)) (lf 14698569883) (lf 3424567)) (node (node (lf 46732801155093) (lf 1112496869227397128) (lf 46732801155093) (lf 46732801155093)) (node (lf 8120639541) (lf 999880488385232916) (lf 8120639541) (lf 8120639541)) (lf 135255434215590) (lf 3375481)) (node (node (lf 1946378253) (lf 1112497972765573188) (lf 1946378253) (lf 1946378253)) (node (lf 8523341871) (lf 990900777055387718) (lf 8523341871) (lf 8523341871)) (lf 7852564533) (lf 954870335063883822)) (node (node (lf 1351717) (lf 7231970428395444469768) (lf 1351717) (lf 1351717)) (lf 5839167571) (lf 2072825) (lf 7895918118056491204636))) (node (node (node (lf 13355901063) (lf 1144006672785342504) (lf 13355901063) (lf 13355901063)) (node (lf 167128854790184) (lf 6936669404126758780942) (lf 167128854790184) (lf 167128854790184)) (lf 139103053717661) (lf 3211591)) (node (node (lf 117110136316053) (lf 107760126033932) (lf 117110136316053) (lf 117110136316053)) (node (lf 11585104751533025091634) (lf 891797395997245466) (lf 11585104751533025091634) (lf 11585104751533025091634)) (lf 1621351947657871400) (lf 3506559)) (node (node (lf 51129237020685) (lf 120958292426844) (lf 51129237020685) (lf 51129237020685)) (lf 565315) (lf 2040055) (lf 1116999922857476160)) (node (node (lf 99517413499013) (lf 999873891315466248) (lf 99517413499013) (lf 99517413499013)) (lf 12544308438262509879316) (lf 3195149) (lf 9371702679952213475356)))) (node (node (node (node (lf 1106053) (lf 8412670146501176623132) (lf 1106053) (lf 1106053)) (node (lf 2751782921) (lf 81371242594316) (lf 2751782921) (lf 2751782921)) (lf 14967038151) (lf 3277083)) (node (node (lf 221195) (lf 1116988373153349678) (lf 221195) (lf 221195)) (node (lf 101716973625493) (lf 891790798793261070) (lf 101716973625493) (lf 101716973625493)) (lf 139652943757470) (lf 3293533)) (node (node (lf 1253401) (lf 98415821045774) (lf 1253401) (lf 1253401)) (node (lf 95509714816837451367415836) (lf 999889284612472868) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 13503516619794991923246) (lf 1134992876326060043)) (node (node (lf 122606218076303) (lf 74774038544392) (lf 122606218076303) (lf 122606218076303)) (lf 98530627489893313900199942) (lf 16846250171) (lf 1144031966183538774))) (node (node (node (lf 1409392645) (lf 8412526032412612132894) (lf 1409392645) (lf 1409392645)) (node (lf 102266259734690) (lf 882808885621522444) (lf 102266259734690) (lf 102266259734690)) (lf 6241869851) (lf 3244337)) (node (node (lf 1543675923) (lf 1135033558256894048) (lf 1543675923) (lf 1543675923)) (node (lf 1564851) (lf 8117414150532183326740) (lf 1564851) (lf 1564851)) (lf 125909316706469) (lf 3211631)) (node (node (lf 102815008792731) (lf 90167940317220) (lf 102815008792731) (lf 102815008792731)) (node (lf 139100905971869) (lf 103361475870780) (lf 139100905971869) (lf 139100905971869)) (lf 2023603) (lf 1116999921246863400)) (node (node (lf 1297071879068287000) (lf 7231817306008113594376) (lf 1297071879068287000) (lf 1297071879068287000)) (lf 12175328519692063621130) (lf 139104664395965) (lf 7084252369413516525592))) (node (node (node (lf 2617319431) (lf 810740298346299432) (lf 2617319431) (lf 2617319431)) (node (lf 1433647) (lf 120953527566348) (lf 1433647) (lf 1433647)) (lf 53332555817045) (lf 3522875)) (node (node (lf 83418980840616371656237074) (lf 98415418376200) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 8120639529) (lf 738675008532152346) (lf 8120639529) (lf 8120639529)) (lf 8121016421) (lf 3473785)) (node (node (lf 33537051025429) (lf 999906877402497092) (lf 33537051025429) (lf 33537051025429)) (node (lf 12953575583) (lf 999920070803832924) (lf 12953575583) (lf 12953575583)) (lf 16712114357) (lf 107214464090164)) (node (node (lf 88255274378863047984037892) (lf 846751504118808584) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 14295916691) (lf 3162371) (lf 9371657643955939688476))) (node (node (node (lf 40134926082057) (lf 783720899605282860) (lf 40134926082057) (lf 40134926082057)) (node (lf 1466419) (lf 693632415322816526) (lf 1466419) (lf 1466419)) (lf 138553297895580) (lf 3162443)) (node (node (lf 6641530511650192507012) (lf 12013371404) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16845873339) (lf 999883787054333978) (lf 16845873339) (lf 16845873339)) (lf 7449976939) (lf 107212584845336)) (node (node (lf 121506572230805) (lf 135804450881628) (lf 121506572230805) (lf 121506572230805)) (lf 1614019) (lf 2039929) (lf 6443040835)) (node (node (lf 8412526040113757855906) (lf 693632409685573644) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 117112149942421) (lf 3326221) (lf 9297933718055750565916))))) (node (node (node (node (node (lf 286725) (lf 9297969746852769595420) (lf 286725) (lf 286725)) (node (lf 1368103) (lf 990869989521211404) (lf 1368103) (lf 1368103)) (lf 14295802005) (lf 3293455)) (node (node (lf 9740205152083657170950) (lf 9298113870836938735660) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 1482931) (lf 7231970431693979353102) (lf 1482931) (lf 1482931)) (lf 69825498701855) (lf 3342667)) (node (node (lf 7822230220957885309060) (lf 806234502782550030) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 35738222026805) (lf 7305793448880598712356) (lf 35738222026805) (lf 35738222026805)) (lf 68726792429613) (lf 878288799225069596)) (node (node (lf 120958896808090) (lf 12013387884) (lf 120958896808090) (lf 120958896808090)) (lf 55531042054213) (lf 2056315) (lf 136352529055816))) (node (node (node (lf 1335431) (lf 1144000075715575836) (lf 1335431) (lf 1335431)) (node (lf 335881) (lf 990876586591076364) (lf 335881) (lf 335881)) (lf 14430150809) (lf 3277089)) (node (node (lf 1171471) (lf 1144013269855109172) (lf 1171471) (lf 1171471)) (node (lf 9002857885867424759972) (lf 999877189850349582) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 15772475619) (lf 3342687)) (node (node (lf 10330428896601853558792) (lf 135799619026964) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 103916399665325) (lf 882808888305942588) (lf 103916399665325) (lf 103916399665325)) (lf 1007699) (lf 107212987695134)) (node (node (lf 999903581552459918) (lf 639585921259388936) (lf 999903581552459918) (lf 999903581552459918)) (lf 126457193447558) (lf 68727329366109) (lf 1035953271707844708))) (node (node (node (lf 4630814725) (lf 1116979577060327454) (lf 4630814725) (lf 4630814725)) (node (lf 1417261) (lf 103361475477516) (lf 1417261) (lf 1417261)) (lf 14967087323) (lf 3391797)) (node (node (lf 10403094675) (lf 98415417589768) (lf 10403094675) (lf 10403094675)) (node (lf 2023615) (lf 8191237155624174780436) (lf 2023615) (lf 2023615)) (lf 1099004218327990436) (lf 3482023)) (node (node (lf 837756402579759250) (lf 1112511166368432188) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 9298023808193998979228) (lf 8191345268403510935620) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 9224480056518695862450) (lf 954870334929666092)) (node (node (lf 1335331) (lf 6936714436824497684488) (lf 1335331) (lf 1335331)) (lf 6375989319) (lf 14093884496544902398014) (lf 9150341748868272947224))) (node (node (node (lf 9597689991) (lf 1026913080728682536) (lf 9597689991) (lf 9597689991)) (node (lf 11745419407) (lf 7231790287708884205582) (lf 11745419407) (lf 11745419407)) (lf 68725987057693) (lf 3178821)) (node (node (lf 99516339626131) (lf 135798813736968) (lf 99516339626131) (lf 99516339626131)) (node (lf 16711622837) (lf 846761399589240858) (lf 16711622837) (lf 16711622837)) (lf 6912811049) (lf 3416479)) (node (node (lf 1946329101) (lf 107759522054195) (lf 1946329101) (lf 1946329101)) (lf 1581121) (lf 16443547829) (lf 954870335869190202)) (node (node (lf 99517145063587) (lf 882780301137838088) (lf 99517145063587) (lf 99517145063587)) (lf 51132995624981) (lf 3383707) (lf 756690504137375772)))) (node (node (node (node (lf 286727) (lf 864776896805077020) (lf 286727) (lf 286727)) (node (lf 15503532199) (lf 693635708220506124) (lf 15503532199) (lf 15503532199)) (lf 9003002017000365523092) (lf 3227925)) (node (node (lf 10268778629) (lf 1135001672419639340) (lf 10268778629) (lf 10268778629)) (node (lf 1482805) (lf 846754802653691918) (lf 1482805) (lf 1482805)) (lf 105784551419033653416149022) (lf 3359063)) (node (node (lf 84023517438318590189256710) (lf 1112496869630050318) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 35738221977629) (lf 882795694300626980) (lf 35738221977629) (lf 35738221977629)) (lf 13429788191944845590572) (lf 878304192388087836)) (node (node (lf 2080595983) (lf 693629111150673928) (lf 2080595983) (lf 2080595983)) (lf 11953940565910645915652) (lf 8523833403) (lf 1026937276360065108))) (node (node (node (lf 1597603) (lf 9298275991627431346204) (lf 1597603) (lf 1597603)) (node (lf 101166412513444) (lf 846766893925957644) (lf 101166412513444) (lf 101166412513444)) (lf 14363033752) (lf 3227941)) (node (node (lf 10671480967) (lf 1035953265466703944) (lf 10671480967) (lf 10671480967)) (node (lf 466967) (lf 7231817312605183361044) (lf 466967) (lf 466967)) (lf 7315693667) (lf 3178861)) (node (node (lf 828746454143238280) (lf 84669777731610) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 139100906021021) (lf 891816087560699964) (lf 139100906021021) (lf 139100906021021)) (lf 2056437) (lf 878300894658461736)) (node (node (lf 6509813789) (lf 7231790284410349322248) (lf 6509813789) (lf 6509813789)) (lf 4899528713) (lf 14020088513050138345532) (lf 1117019164512288870))) (node (node (node (lf 11074183301) (lf 9150359772062875484200) (lf 11074183301) (lf 11074183301)) (node (lf 4094009357) (lf 107759387836428) (lf 4094009357) (lf 4094009357)) (lf 14967070931) (lf 3522869)) (node (node (lf 7748434236364146507923) (lf 806225706286743560) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361316282518) (lf 891794097462362132) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 6912794663) (lf 3473779)) (node (node (lf 981886983952621714) (lf 103366106398780) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 8523358271) (lf 999906876798517316) (lf 8523358271) (lf 8523358271)) (lf 8389566565) (lf 1116999921515298860)) (node (node (lf 15235063971) (lf 8191093033839028895752) (lf 15235063971) (lf 15235063971)) (lf 6375989263) (lf 2089213) (lf 6198817663272125448220))) (node (node (node (lf 10134610055) (lf 1035920280117837864) (lf 10134610055) (lf 10134610055)) (node (lf 4362461229) (lf 666610817424326670) (lf 4362461229) (lf 4362461229)) (lf 12839492374438441861148) (lf 3293509)) (node (node (lf 117108525703317) (lf 98417296834572) (lf 117108525703317) (lf 117108525703317)) (node (lf 16711622825) (lf 882790196608270362) (lf 16711622825) (lf 16711622825)) (lf 8120770601) (lf 3383707)) (node (node (lf 6241361933) (lf 108859033698355) (lf 6241361933) (lf 6241361933)) (lf 12953575613) (lf 1040503) (lf 954870336271843392)) (node (node (lf 95119098552453) (lf 891787500392595464) (lf 95119098552453) (lf 95119098552453)) (lf 64327672045589) (lf 3293449) (lf 8486258964412544385052)))) (node (node (node (node (lf 548883) (lf 1026906483658915868) (lf 548883) (lf 548883)) (node (lf 15503515783) (lf 891794094777597964) (lf 15503515783) (lf 15503515783)) (lf 12618104422856248573974) (lf 3162395)) (node (node (lf 756688309476966532) (lf 864786792409727022) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 93091568007182266614972436) (lf 882783599538503694) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (lf 139652943790294) (lf 3178845)) (node (node (lf 14429642899) (lf 98415821029390) (lf 14429642899) (lf 14429642899)) (node (lf 68723570810909) (lf 990882085223497764) (lf 68723570810909) (lf 68723570810909)) (lf 61029808201775) (lf 107212853477404)) (node (node (lf 6375858207) (lf 891787497707765768) (lf 6375858207) (lf 6375858207)) (lf 1026937276495052932) (lf 17114816747) (lf 117660831187030))) (node (node (node (lf 1409359877) (lf 8412490003615593103390) (lf 1409359877) (lf 1409359877)) (node (lf 12550791341) (lf 999889283538255884) (lf 12550791341) (lf 12550791341)) (lf 6376104027) (lf 3457327)) (node (node (lf 1171593) (lf 9298185950421209350228) (lf 1171593) (lf 1171593)) (node (lf 1515687) (lf 7231862348601457147924) (lf 1515687) (lf 1515687)) (lf 7315693605) (lf 3309933)) (node (node (lf 85232590957989897477251082) (lf 891811143516471332) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 106115557073053) (lf 990895279497248828) (lf 106115557073053) (lf 106115557073053)) (lf 2056439) (lf 1026927928699289640)) (node (node (lf 4362313753) (lf 666607519023661064) (lf 4362313753) (lf 4362313753)) (lf 876623) (lf 16980549853) (lf 5829873772398985314328))) (node (node (node (lf 1105927) (lf 783718700582027304) (lf 1105927) (lf 1105927)) (node (lf 59927477723149) (lf 108858899480588) (lf 59927477723149) (lf 59927477723149)) (lf 16846119067) (lf 3506487)) (node (node (lf 46732801187861) (lf 891811141637423112) (lf 46732801187861) (lf 46732801187861)) (node (lf 4362543129) (lf 999880488519450644) (lf 4362543129) (lf 4362543129)) (lf 1108012517094375590) (lf 3408249)) (node (node (lf 4093878299) (lf 990899676335603763) (lf 4093878299) (lf 4093878299)) (node (lf 8523341855) (lf 999907976175927366) (lf 8523341855) (lf 8523341855)) (lf 7852433461) (lf 1026927929101942830)) (node (node (lf 55528894308389) (lf 8117414143935113560072) (lf 55528894308389) (lf 55528894308389)) (lf 5704933395) (lf 2072769) (lf 711654509474201628))) (node (node (node (lf 13356032135) (lf 8486529186987256873000) (lf 13356032135) (lf 13356032135)) (node (lf 167130062766124) (lf 7231817309306648477710) (lf 167130062766124) (lf 167130062766124)) (lf 138553297944788) (lf 3227975)) (node (node (lf 117108525670533) (lf 108863664209932) (lf 117108525670533) (lf 117108525670533)) (node (lf 94905178124558541550665754) (lf 990876587665358874) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 1621361843396739112) (lf 3539327)) (node (node (lf 51131384569877) (lf 135804450865244) (lf 51131384569877) (lf 51131384569877)) (lf 581699) (lf 2089207) (lf 116561319460936)) (node (node (lf 125906229502117) (lf 999873891449683976) (lf 125906229502117) (lf 125906229502117)) (lf 14832804051) (lf 3244301) (lf 7084324429206577840156)))) (node (node (node (node (lf 1204357) (lf 963856088607408156) (lf 1204357) (lf 1204357)) (node (lf 2751766537) (lf 738675003700232204) (lf 2751766537) (lf 2751766537)) (lf 14967038103) (lf 3293467)) (node (node (lf 1206980094170578948) (lf 8412580087702768582708) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 103915996881045) (lf 891790798927478798) (lf 103915996881045) (lf 103915996881045)) (lf 6510338141) (lf 3342685)) (node (node (lf 1677910037) (lf 882786895388893204) (lf 1677910037) (lf 1677910037)) (node (lf 95509714830349899516968988) (lf 90167336337444) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 13503584176538449985582) (lf 1135014318951071772)) (node (node (lf 122608365592731) (lf 74774172762120) (lf 122608365592731) (lf 122608365592731)) (lf 98531217785703672605851654) (lf 16846119099) (lf 125357412614240))) (node (node (node (lf 2483134469) (lf 864777994706092062) (lf 2483134469) (lf 2483134469)) (node (lf 128654538801314) (lf 891816085010481164) (lf 128654538801314) (lf 128654538801314)) (lf 8255168603) (lf 3260721)) (node (node (lf 1812111379) (lf 1144040757645852768) (lf 1812111379) (lf 1812111379)) (node (lf 1466535) (lf 8191201126827155750932) (lf 1466535) (lf 1466535)) (lf 134705543946405) (lf 3244399)) (node (node (lf 120407060603027) (lf 135800692768804) (lf 120407060603027) (lf 120407060603027)) (node (lf 7084401006900703232156) (lf 8117459212916736180292) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 2056419) (lf 1135014319756378152)) (node (node (lf 1297089471254331416) (lf 8117261021547782684680) (lf 1297089471254331416) (lf 1297089471254331416)) (lf 1794243) (lf 1139548161054572732) (lf 702645111196188696))) (node (node (node (lf 4764803079) (lf 837761896110571560) (lf 4764803079) (lf 4764803079)) (node (lf 7449468967) (lf 120953661784076) (lf 7449468967) (lf 7449468967)) (lf 68725987057755) (lf 3277117)) (node (node (lf 83418980840616371454885892) (lf 74774777528328) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 8120639513) (lf 738675008666370074) (lf 8120639513) (lf 8120639513)) (lf 6913040457) (lf 3187075)) (node (node (lf 51129237069845) (lf 107759387836467) (lf 51129237069845) (lf 51129237069845)) (node (lf 12819325103) (lf 999920070938050652) (lf 12819325103) (lf 12819325103)) (lf 16980549861) (lf 1026927929504596020)) (node (node (lf 88255274414891845003001860) (lf 7305793433487435923464) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 14430134419) (lf 3227907) (lf 6346436651858344083484))) (node (node (node (lf 9740061028098481635332) (lf 810742497369554988) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 434227) (lf 7231862345302922264590) (lf 434227) (lf 434227)) (lf 1826911) (lf 3195211)) (node (node (lf 7822122132367603810436) (lf 16576774156) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 138001394393243) (lf 84669778198554) (lf 138001394393243) (lf 138001394393243)) (lf 7449960547) (lf 954870333587488792)) (node (node (lf 121508719730843) (lf 122057804071006) (lf 121508719730843) (lf 121508719730843)) (lf 1630403) (lf 1693419988264583224) (lf 13087014984)) (node (node (lf 8412490009117514285188) (lf 738668406630367244) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 14832804037) (lf 3162383) (lf 783712103512260636))))))
set_option maxRecDepth 524288 in
private def p20350 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x28e04c80a2814b0264052465d8cca1972331c6db0cfd184e36d86128c67198c31946218cc61882304c6630c11195637086548c5b1b8431646958d521a52346c6a90d1919ee363867a8d131b9c36541c98dce0722342c6e70dc9196e373865a8cc31a94330410f8da6043a00dc6d3003519de36986768c531b7c31445dd8dbe1772341c6df0d751a0636f86a08a571b44295467f8d9a14aa33ec6cf0a550f6634483d8877b1a0c1de46578d020ef232ac67f0779194e34283bc8c5319f41de42b18cae0ac2309c6550561177e32982b0839318a40e4410f8c26043a00dc5df003517762ee801a98130dd41d884b5007631da5bbc3cb01362dda5ebc37d17ad135e2bc84d6977b15e45de4ba18af22e8211ac57904692e5e1d88b9687530dfc1d443a386fe0e8a2e6c5770b990f861c083e0819f0a3406742a9850e0aa25b3c57916cd136e2bc84da89a715e42694b658af22d9226ac57909a913662bc84d8874b0dfc1d244ab870612aa1c8c37d07210e5e1be8396872b0df41ca44238af6108a29ec53d1811102e1be840a98f30f8c23c4bc98132056c05f8bc9014931c633485ea981b112c63846c3809630321c9c6a50d8501ae026837d07fe0e4a034c06900d60b3a278c4cd09e131de1c68c759746142a2f8c6630be131ce1be83ff00a60e4a600c5a908dd081602f8c0083fb081401081fc98e311242a34c6f8d4a0bcc330831a8c331b8430c4c2985d20dca5dfc50318511a665df869898db0df41c94c6b98d628840ac8a4098d705540b78ae298d3089c0434c678bd617d637085f498cb07c41184c6387c610ca630c37d00a60e52360c03518911a6e34d86c10cd9317e2d4850c98bb00d411380a1173209ea602c0351809316e5cc827698b309a4167430385120d841814c5782da055c0b88a268c2f0a24181460b8c2e036c36f860a98ab00ec5284c5386d609da628c5050a8d313e0e682428c87198c3214c4d87b6151a625c22700fd31261138b828d971b2c2954c47804e07fa622cc390a8d310e256850a8c1b010425a85e0829306740a4408981b617ac370860c810f02240008086988317e431381c49877014c61d4c3f81be183e369860e987b185c36f86668d271b6c3494c3b839a080261cc3830a060f1261bc5050a06151a61ac1bd0c2e1b7c3114c3386d60702618c37d009a0e52617c201053a0b3a616c123006e02fc06c4c2b88a6052a614c1d30489309e1798240984b0e0c2a34c23823a01fa610c1cd0479307e0e681fa983b0bac1b94c1b8786091232fc6c10cbd3066128824f14ad17f633185fc982f0a3c08e80fc8c4f1b043134bfd848a2ff41204c1582e211ba609c0c71761052606384530291304601a80a0981f15ec2bb8496981b07340184c0b896a12e458f4c09857e151426a4c07807612e411186ad8d5a0e32602c09f0be617d436f86e10c2e17ac09a800d0105300e1478200980300d40414bff82aa2f6c05f8bc88c3b1b0430e4bfd839a096a5fdc1cd04892fe6026809697ef08845cf4bf584b207340ff4bf384a62fc65f280a097df101c07f4bed8b52095c0bc850d16da028a5f5c50d17d31adc34e4be7851a0a2c0184be596da14325f1c21f03b12f861298b9c97bf0d9c2ed4b9d806a089c5ce4bdd823a06ec04b821b04f519063528640978b01045e2440b80a2102c1c94bdb813200f40b3809e97b300f40528b6d0a151ade35286b697af01341cb4bd585de08ca5e9c28701da0b9415445ff8bfe1b7c2f446878d0e0ef25e8c5f7010617b636985ec8ddf1804358c6e10d610bde14082f68ddb1bbc3764bcf8882066409a4bcd97860282334c6e10cd12f2e33986ae979304d45e3cb710be52f1604f838b178717f433186708c931b6c32446598dde196226bc20f09ad1b6650e81551569193e1fb854682ef05dc51345e58bca193a14ac27f05291a2e373868a858b1b6c36c42ad850e0ab20d3c6470dad068e0d182c5034d2f060df85f5177f1b843124aad955a058c55e46c9894613022f3c5e70d9214aa323c6e70c8d19462f3865105612ef610a84d89777159c1554bb9851215dc2cd8546854f0a1c15342ab850e0aaa5dbc12b012d2ed62c682f585020bd2347c6ef0d1d2ece0e6823e8c231b043084bb1889a0522152c28705492ebe29f84c2975b15842df44c98af2084425484d4898b131429884c8975715942604ba985da08ca5d3c41d07492e965cb84b50d5b19bc27a85e38bc61ab25d1c6b30cd71b4c33544178ae6105a1d3c37f074d18de3638636846b083c26c423184620adc11a4ba1842a128c26a4b9f807e092c5cec0a1173709d45ccc5f50dc218ea5c1c3af17052e5e1ba84b500760e322f0c0a10bee1784335838c972b12d42854b938bf22e46360869a971f0dd425d804707192e362af8546971719bc318c6a50c612e260308b8784c602aa5c2c45307892dae01f8b6b014302640504b8380be020a055c09b01552e06023822109720772348c4150a561a4437386ca8ce71b7c3394b7f8c5a1b842f54b7d85621914377865096f7048c0df4b79805e00841ca4b7780c202aa5bac5f316e71b7c2ff4b718dbe185a5b7c6190dc218025b6c6b70d4a17ea5b5c1dd0bee18be369862e96d3118c2a885ac87ab0f5420a4b67842a136a44fc2d505b2227a5b2c20f09a907be2118113086507960f281ef0061) (ReplayFast.packedGroup 6 0x325e0238c969b83098c13a4dbf830204026dec54b0ad903ce0798a7f096a2a12079c4b9096e2a5a072c0f301ca00c26d7c0f51b5d36ee02080a09b7316ec23e4db784a636b2365cb7116e60f3c3654db598e22e0a664c041199136ce08b80308d4b0dd43524db18bf202926d7c569055536b6127824b160909261248a389b5730342db840108f936a62008c0c9b4f120c1ea4da5844e08844e84a2f84a609341288a2e9b4719643714da180822f341c5408380b2020a6cfc0210485353602780fc96df19a431d45e186ea17820ccc1990aff2dbc2bf40ff809e040407f82871a9936765a186c113c9366e1bf8d2d174e01cc05c4d9984a614326cbc18b093136560398ba69b271b1c09a4d9182c610f409a4d8f82ea35f46c6cb9308d9362e03683a49b1310941d24d8784c61472687c2631a1d36160aa82530145360e1e18143048936060208d668d8b17f43624be597ca02921cec0610739323621e8c8c825304a414d80fc9aff17ec30380a1000202a26bec03d02ea027a6bdc1631af3010404f4d63818e0bec0a64593842a13522c8c5910b260f125e9c3550b8922ce12e8057016922c601f84b71ac522be2c485c4867b0cf45e94303827a0c0a435c8af10d621a426e8866915f22c427584e5115d22c645984e1116135de22383c49aeb09540504d738002027a6b8c4b716d5195e1bb86568cf3133427ac4f50bc619e26b7c5a308ed35b631486af0a1935ae2238498881b0f0c23c43fd881a0ff26b4c0351acf05bc04f446b972211aa00dc01b0bed35960c780a88c6718cc35c46578dbe13f432b452b80be00d42954d638a1635865b680a09abf10f432a4d5d807a02826adc275015a35665b986389aaf190413d4d55879e06540564c7786ea12d463b4d5396e634da6a8c025012d353e22981a8980712b46014b7f84462dfa6a6c0c5059d194e37386529a97003c0414d498b2a185a66ec24d1a912dfe01c84b719ba2dfc0ee4d4989fa34ec6854b8b971607726a3c03101ce080a6a2c2270cc9350e2f880829a8332641c64d3f8cd20e3269ec00d00fd34462288d109a771adc3294d39808e12ec1c74d3780c20f2c05446578cee195a69ac4210749309e5b88c27026d34ce2478d3188220e92697c263015934b60368d2b86fe2e9a5c3c3d1170d34a61f68cb10d363282693c26316ee180c33b86de8cdb062c09a40818cda19c430885f10102036a692c47b08f21584691c5910a8d020600680809a4302fc6784cb1808a32c268fc5051949347603b84d50745336602f8037075e336268dcb910779336666c8d198bd2345e33986de9a2b1ac46844d13994233ac304869e9a2314141e24d0f831e0f44056851d1a1b0e4c3034d0b897634225c0c24b013e17ec3188b809a1313f42854d07823a025a682c55f0985340e1e686289a030b941544cff870e1dc267ec02b0176080414780d899f7111c23c4c5984ce3162650c49f1941212e138884a99f305f4063814c99ef07ac0184cf58c8a0a4a679c2b5034933c60c88cbf888204d2295c167197e3362222c06f00e20b3a221c443088a0fd4346852a990f10f40c78c8702692ede0248bb699df01dc1674ceb879e33aa676c0bf01b533ae0ca80a899d3031c673c049080604ac07f4ce588320f82671c3ab19b5338603083cb031e055466fc0a916ea027a66ec2231705336e02084b51993332404f4cd98246020266bcbc31789335612580a099a713ec12244ab83a612aa663ccc716ed06661e781990159334607e856901fd333e17182a6999b0f24266839a9997010412584b9014233265e1838c998f18042fa80a0998b13a43f846a38caa1a8a661c37d07892fbe0288bee99730f3c65c4107883603241f04101820e007c0804cc188aa151a65ec24b197a1b0265fcc67013d32f66338c10997705d41f686ba997306640544cb785de08ba659c3ab196532d65ba8b76996712e41c64cb187da0e2a657c6010bea028a656cb75014932ae2cd85cc8dbf0f2436f4ca9894613525ffc3d117fd329e30e83bc994b0fe42028546994710f409c4ca1886e11b264fc671193b17f404f4c9b8be6027a64cc6730ccd325e25c83b1071932561af8616992701346404c918ce617a2647c3dd019d323605f815f0269322e2cf83029913003c5c04c878c3a18140544c85843609d2641c43d0c5132062038c6c98ff15942614c4398860e5263ec0cf006131ee20e83a2980f1a5c2364bff80b22e1a5ecc4370d0d1bde21e813687fb0ff42a3465d8cba1bda5e7c175007a02925e4c4bd097e151a5e2c3ed071d2e962ad84a309851b9e1c9851c8dcb184c37946e1887a02fc09c46df899a0e7a36dc51d072619e2369c035013d19fe220867e8da3094c60846cf80e602d2366c26316ed1b2e0cc857f0d8f003405446c380da0dfc36146ad86ea1ab235dc09917891aa604e8bfe8d4b0ec460346a181322f622f0c0410bc107be2bd81ee8cff00f45e4460d86ea1832332c3b1174915fe04e8bce87170dd41c5438f86ea0e3a1c4c37507110e361ba838c882b15cc20a43d58ae60f522b6c56d0afd171e2b785c68b8b15bc2e243a186ee0e82099c09d026504e604e8138826f027409b439b86ee0e6a1cfc377073d04d604e8134815b026c056429184fe0a42149c27f05250a5e13f82968153026c054439d86ee0e7204fc099013d)) (q (ReplayFast.packedGroup 6 0x2d24336c403085d198e5a8805b13ca02dc54b82631c12293c6fe806d1bfe366c5a68195015a180430385f50c820e4c28e84fb17b62b2411f80490256091c64280968b7309ec5cc80a28967085413543d39bee123a1a3c6090d4d09de0568d5904ed0a660b780a284732c9c1278a4e818300fc66a405b9bea293c113805b164e093c1b5827a80b7016c2dd8a4f044e00d40608b4317062d42060c05b04720f4c5278df5068e2c34060836705320dfc1e2844704ba2d446ff8263048a2a5c17c832d195601cc23e8d890bb508e61e9834705320974113805b149e00d403c83c1078608e45a88b8304c62d0c54b847b08ee01cc0c0817f016a0e9402a83db023231f21e9ca4f068e2c3412584c500f208c414c825d060a089c02d845b12c225944b1895f1092214442683af0a9e13a42598b43109e16c42c085d10dd237fc429823d047e162417e85030cc60f4c2a3434785320974113805b149e00d40e68259047a08fc1e1850316a22e0c13185bb16862a5c23d847700e60ca42dc4299844e016c6fa8a4f006a25844b2827904ea0d9c123824b161a07341a58a9716a22e0c2dd8b4300e60a641a3823f047a0f0c281832908ee16e65d581fd16ca0e9a1a3ca4f044e0d2c54b803516a22e0c5a18073068e30e42c983a6868f293c6fa822704ea0d2c54b826904ce016c4b2896104f20d9c123824b161a16ec01a8b5117062d0c14c8073039a01e41e18447048632ac19485db17aa07f45d083a6853301cc0e6847b068e0f0c14c823f1a6a31622aac5bd0a8d0d2e053833f80f202e20e3c4470935030610f824b04f5016e527805b164e093c1b58c5c80b72d2452780c1159235f402d8a970bee17b402c80351895016e5278d7d0bee17b41828079044e36741bf8073174e2d340918a4f1afa17e431385f70c1e17b40ba803512c6257c03f800d00b6017406d80d907de127c70381c50316065c1b680b50ca209743228b9f0525042617d814681832d2419f80c1043e096458640c1949e37d4123827504f60d2c12e8c110bf22e442fb85ed0be62dc42fd863101a20c1401a896312be096458681c7068a2bbc0b1843d16a237cc12f8a97018201fc02b800d0cda02d2060c43d16e20b5c06086510c8a04240ec8015036204d2084c2950aae154c23840c18182042409a434582f6358a0e3c259161a091c0688305006a258c4af83c3086a0d14122802b038e00845b581d9051e0b442aa82950c8a16e403f8bb380b6372a2dcc11d01fa040c0a883e303760f521a2c03505e60bec57781630b710cfe5278b49006a01e419f83c3183e308c5a1805f068a2e7c5868de315de058c04f8c671b390d165278c1f1bea00d412e8bb3047e37b4586802b038e00842fd85f7049618c42f6827b03b201fc1a28c169847293c21a83c3077e309c12e8c23048237946f68a9705e62bbc2f981631a31309e5278c1f006a309c5cf802700e62c341218a971bc60bcc5778163013e17cc68ccb711a31307e10d821f161a0a7c0278c1e984f293c01a8b9f161a013c0e68de3048600c457782f30176058c5e38138984701cc5278035016a062c6118163013e309c2f94c239bca2bba19fca4f169237d403c833f161a087c1258b9f04f60d146b18aef02c608c43ef4345806a33542fb85ed0be62dc410f80d102a205ec577843d068a0bcc2dcc137027206c469e434586da00d466a85f70bda17ec318836706960974125821f060a258c4af823d038e07740ec8b510aaa0a3c14a825f1bd219140dd86510683016c03f433f949e2d246fa803500f20a7c02781cd040607ec10d833f02a205ec04f8aef0be617dc5b885ed1b3a0d141798243047a140c12e84c104f216e41a0434586fe10f409c8d1901762a5c0398030867f013c0e6829f03f6086c5278b49006a358c5778163087a027c2f985f716e217b419f82f3027202ec0068c2301f90cfe19f85d7068937d652780350c7617d47078e11169202846be809f048e093c564815102c62c9c5778df51bc5384631d85f5149e00d404f8e1102ce2b22708ce0f149e00d431d85f50142093c593809f02a2091c14f85bb068a0bec0aa8aee9c1f18ec2fa8a4f006a33545864c4b8246312a706cbff04c6382e6ac82749c130f445a8434186ce0d02703c16b16f5381627d851c9c070b2411642a585ca0a92700c3c1006136561bf8d94988f00746234dff804e13241d34de18792378236dc3c90db637826fec4cb099a2d0c6fdc06d074d37e625184d29bef1a9c30480a8992332440424df585f6031c1e1814c9a3310f40c781369707017c1d78d19170537ce1318df19736028a6f7c29f03f537b66f6824704962ecc5864ded8142028c01f8179161a2c9c6f5c259176537a61a0833f0b4605442378b930145379e2d484fd17c9379617d8240873b0f2c1ce4d97887a056409a4c0182e2127c21b8c009a6710dc3408b73093e33ac0ca80571a650e763398b7300c20e7405484111b2d378e0e682fb0485378602f839e9bbf094c0504ddd82de32762378c9d0d3d376e2a1853109460e542074bc7978e027a6ecc16f07ab3634051410d821a0f526ebc2d50ad933be03a8cee9bab0b241194dd3812a0bb40974dd1823a10ca6e7c12b086537360f7842c9b9701743284c69876231a26e4c1cd0405371e1bf83c49b8b05546bc4dc380e60e9214bc1a7052d) (q (ReplayFast.packedGroup 6 0x19a464b455987921562337c09d08821a8c6f34559899a12d427e838d0ab21ab4337826d0dcd38961ae833706e5104e143828b040108ae0028d96838713ec2864197850e0a2c29a85450982080208fc2c30349034e1b481970382034c0e1410f845608a416740bd817a018c08f8413021d388e0bd814c9c4309cc137885698a709446294e1f839a09646494e1d830211e2683cd070379125624a85da974f09645d34e1b853e36fa70cc1571865317e1288c5e9a8710f46a14d6d89fa35b270bc1231a42187c30d8e158c62372e2f68dca9bc7378c2884d4382b211b266ec37519b930066a18697180138460e68e10980f10dc24f816b07da301a709c0470976342c31981dc9c230bec12c823c8c17048c6908153017e182a6f3c1910882123a653c09d0882329c6904de39b9209ea5f5cc010b522faa6e4c6b10c7536be0b58dae9a9b031c0bd8d4c9b5f0fb46504c95813a32526d4c4bb049a142a691c4c10ace07ea34cc171093e300434c8c328b7b33e423c85bd181933e623d8da908f933de2268cf880cf019c0258be699cb059c0aa816f156125e60fc8cf6830f06244bc8186875315e42bd80730751335e21e8437138132ee2bc83a8996705bc6504c95888218a209bc441032204da643c28d0512053263cc44d06892e060208b8098eb097413c4bf9818e05ec027829f02092fb622b8cc0978b090c64a823e974f013c14f8dc89717133436d4985804600bc0fd4979818e053a153c567054d131e297853f098d25be2bd8119059d1b7631b86dc92cf011c5c5425784ae379a4a6c159190d22c612a88b0928302645f6431d806e0c72094c049025124be0238cb285070dd465d41c9850607221ecc37907b124a60228bc492030b545d348e3869e258a461c2591bc5113e2278ce48dc3057c370455998ea0e32255c5030955144e1728dae867b158c19e449187560e32142c44d1b8d0a061d586de84fb05f467441df886e123a056c0ad0a261242099c5670981006e48082850502077c4b3801b1af217cc5b8827d125e063c099427d83be259c1ba89010082026c1428283003635e42f985dd00ae01844b7805911c60dfc2fb860f04fa25e45fc89290092335a13ec3a51bf60dfc461828504fa09fc22683c5094e25040be892901be03641f1811d0866106c23b85591a452506226828504fe37bc4948c7901bd006e48081df12ce01041ba801b01360a141418151130a24a470885dd0be60284709892f1b0205b44bc89411299384e0aa89009c23240402b806100b225bc4718def02aa24ba6f7c04906fe335e0638dff006126160b38900928311344c28479118609f412a89411bc6140c17d8d2507ba0532609c4a316c9077e0ef88e3182624020efc901050a0a0c13f803519ae25e464089291afa05d42fd85f70c62183c06f83e3072231b425680531282088c0ef4cd799ae102c4944cd7920200d40b3831d0c2217e45ed4bf980820a1413f8d7d07da2fe2649c04f1bdd30fe0208cd71af9304e035804d12f231b4142827f07c6101c4948d7d007a2fe60ba8c3f0bed2f8e1ba86ba863b0a1413f8319824603620ecc17d1825006e123809b120207644718059003617ec608401b806a091c3188661063a250412c894d130a0c6400d897906ea31cc4b3431d850609fc5f141d983b2240218cc28104fe05e42d4831c83b3091c0ec894104b225344c28c9312de2fe44b380411bbe17ec330828104fe05b418c4bf980da0e940258c6d186207c42138bf89927261404d837700c2006c01e8929192601044b3401b850a0a0c00d8dde83b300fc141827f014217ec318822103b10c661b583189a1709346854e0f888e11da694c16b1a5138260268c6d07c637f624f84371b1d349e0308d269bef13343564df598ce021a6f6c0e3006111be21b846e984b0e046124de984a618326f2c3b1044e32ac5cb4d2182a634826ebc12319db054c6764dcb80fe003c0ee4d9d814235d62f98b7319d5358e2568d089a3f0df41e28c391a3d356601a86c118ce377a6a1c377086e0f1c3144d19875e195a681c4ad072132060288c809a030f3c6994cd5809a31b2645c14319152e2e5c5838c87a706541e7849f086e0f4a655cd430ce131f621b8d028cbb0ebc36f45c586a6163c17a865d0b8931ae0638146883f107c24c4c578b1a16b2625cc5718d5309e2b480f51a01308e2018476983f2db40514bb58cb22ed260bc55305292e9e2a68292973f158c1534b9981da060a5c4c54d1bad258e2c485c692bf16241a786450bca1bb437585c7093e16b2429c56d0b5a214634286d6909f01046ba8bc31a7121262dd847a8d4f0b8c2b381f30555198e2568cc8876b0ed409a44b385ce0aa2217c2e70aba0a9a1dac3b501510d7e2f6807e80b7016c4f280b7152e198c2178b4300da0e9c2c98c3906be063c0ca8aef08a62d321afc05b13ca02dc331842f168637fc03683a70b26129c259835f0486091c5a88a9704c638246ad827704420dac5868259164d10be02d89e5016e2d4454b82631c12293c6fe8b8900c2180430386030bea0e4c33b851d074213ec2088bdb159204ac2178403169205bc14c809f048e092c1278005161a2c9c6438de315dd198e5a8805b13ca02dc54b82631c12293c6fe866316862e2403086010c0e180c2fa83930cee14741d084fb08222f6c5648ded0256) (ReplayFast.packedGroup 6 0x38a459d470798c219c663684bd194919560288c6c8a130f4469740cb948619c405c80cb15ca14242058b25008219c45458ce1165a05546bc85fb0bc6100c6fd8e851b9e132c10d857d0caa13ca338c5090ce2102c5924671816e27640658ae502aa0ec466d8b388a13032c57286711516063c0d18abf02a6290c0c187070a122c944a3c06b017114260658ae5031e054c6bc86a90bf610d435b847b0a120f12338ca4301962afc0c18bdb0bf61adc3388b250bee17b405b89d9024631a2338c3ff18e60e4423e84ad0b462ce46db85108197032c59283db889a0ffc23b83910abe31cc7588cc28197032c59686711d7a290c55f83db167519c62018abf008a0f8c0658b2d07560e2c33885fd17b6290a1edce8d17b627642f980b716e61b3454540cb889a0dfc1e280cb02a205f45218abf007a0f6c5928d790bf617dc35b866b0a1211dc1f18945871e195625a8b388a1313ec2d18b39096a14221edc3ff18e60e4423b84a51a09032e4a28947089a0f6c065814c87b70dfc22683c5004a03341d384a71a49032e03a837f089a0f1432a80cb074e129c23c83db1a49032e01280730195195603a8dc3074a0094065ce75176101d603a80cb074a04645d84461896a13f41ba86b10cd219542308e649c7b094c71e4c4f84b2313a769c3ed02ea36345e74ed1807e0282767c4cd09fa0f2428e4ecd8496094c58b4ecb84a6016a764c36504d525be1b2896e95c7010457180a4993f010464f838e9d8f016c1268a309d8b382c761c05b096e28c2705c4b5097228e2055ce0b01553b0603b867c9d7f100c75ec44d02fa11e275dc2150cf93ae6659816f1a261a7c0008c2b8bfa359a17fc45705fd061e0c38c2a9d6f2dcc5c34eab80820dd404c843d0c5217cc7554eb59a5631ec759c01d00ee32a41ca4eb18a06130a757c4fd18bd3ab60ce849a98ff30c463f8cd4991f00d405244a9842212a426d4a21831e34da09dc04f053e080a08aca411426057c51040e9822a04ec0748c8e9a4f0eac693458f8b1e0bd2755c163013d045e1ef8117019d3aa603983a69d4f186409a47cd857e0acc14582870f99354e36b856c9a9f192437947cd846607ea0d7c2bf057a0a2c144826b047906ae0d781b30356203a0d7c7cd035e1ef2238c3bb08e1321e5ba8d78851b0af41608289051a051c6a78c86902b354c2f94809902a0c344044ea582620612751c0bf1299322e64586ce9d4312dc25a8a309c4705547114e9f82da05545704e9d8082029474dc5fb0d6e38a2711cb711c76005c67842ff818e0bfc711447382e211ca33ec4a709a919ee33d867c9d33159c2a34e97837e077c34086229d2b05ac5254e9388360f82734c18b060e06f268bce691c52000468b86ae846b08d46fc84c903fd2bae0aa8aea8193032408243e1819a0f82716c2e51c592b8e57185f69d23114c0ce8498889f03342274e8f99b2285232ec05f0cb919fe0c8867e9d1b0eb42954e8b818e388a68cc05f0792346264cc03904462e0a648c05f050232645cb46df875e017c1118c910dbd11ce2d48472855b158c15646338c66142a5f3c37d009a2f9a448c4b711213a2601f803d156d118623083888d7f1af435f86690cee0e3473dc0010dbd329e1e68ca69bef12e46fb4ae38cd60e3a448c891109a1394449415b82b62b8a558c16f1cf52ab60aa8af89313261c4c482ce82c32ab40b081791561339e0c08ce69d0f05540b38ab28b6b16ec72b45558b6a15525e1c4b917852a260b7816d151126fe0b78155137d33a60a88e811cfe33a45734e8580da2eda573c15502da2b9a741cd4f02993a060b3816d15810f861fb83e08d8f063c3638d969cff05b40b78b349cfb100c72745018a0218a273dc15515ed39e60c78d969cef114c1a24e7586c206a2739c287051607ea738c16f02ce26c24ebc16d02de275a617c383094e0f12037c04f0826009c0378c2e9cdf168c18f42e1850e0b82736c6ed0b8d39ae088812e9cd313f463b4bc3979e2f0c4944e619cc214426b0cd610a210ef61de8e67972211c2195c32b0485399627e85089cc7111c1ce4e618082358272fccef1a55397627e8c089cb72fb40a7425782f2095a096c12d081210ca72cc4770c9f10043274e57889a05fc23d4e55936e0fb44f94d4d853e3532628c245177e31426fac21f1bea03026f3c3cd1bcd11be24f846e9ca712b45d34e51830211f2727c1811b7139360208491896a1242725c4fd04a62e52714c4fd172903160628e28888711842214205875a081264ac3c7192939261138b82978f05545e38e429c8f094c25a83ab0bc139161c181cf006110fe280843f0c51390e0aa8cf097372e6c6ef4e418256386a71fc12b080610ca71ec24b16210b8617082ce9c770f3464a4d6d879a35b26dac03b172e089c6da4e3989fa194a71bc4110316077a71ac29d020138ce2bd8577093938c612885a90a2138be1288a469c5b309c154856308f9192e2ba84308c6f18dc3254e2b89fa31f25c7c191171d352e5d98cf4986b064461a8d20971f055c0de496789fa0f2431445f180762e3c25d824d043e19c44b385f11a951a461f583e50d21020601d812319620fb40b580809c4f09442d48d6c87f70fec7134e1b8806386a714c0c70349389e064844e98eb062c0d88c748d471a8c2f54c7598ea1b3a64bc4cb074d1b9e2db84768d47)))) (q (q (ReplayFast.packedGroup 6 0x83414f814702c20cc41168a351332205c10f884c8e1708340788397011a0a7c0a3816114ba292c25d8a34842705ac0ac8a0e841b0b94097808f1ba60234198832117ea0aac2ae820d105a21aa106c23d099221aa0bbc85118ad051e0b0808d06620ccc17285d9028e08346e981770e1605cc109871982de059c562470b86620ccc19a817308ca11a60b38ad0841b023414f820d045b0254118420d811a0cd419983310bb2051c14f846502c21c64106886a8427183425a889309de2132106c0f1072e038c0a38161011a0cc41998321066a0dbc17084c9042e0f7474582130fb9051e2ec808d06620ccc19082e5028e08b407880e3053e05cc04a820c845b17640a3808d0666374c0b9414782de094c0b0808d06660c840a3815502ce0d7457b8c6b15a1051e0b0808d06620c844bb82e102ce2b440788146842711943a2870b0e961d1c1c38aea828f038c0e840ed828e03b20e8c7ef03a2084c11e420d845a08343f744658ff211a4232888e88d311a42338884902f3b3452e824d14691fc674582ff19811fbe0e88e010485119623288868e3315e447d89771272092c44843dd877e00c2114c44d0892033a0b0c08d06660cd423e851306660cd4190847b0786313a0aec22902b9045608b80cf07ba10b2076c82b103a118c411408d85ca023416183728127121c1ab8962811b17640768b9902c204543f782e5045e2ea4049808d03e6079c389871909d21c6c01847198e3200c2389c71300611fbe0768b99022a05cc1728567054e07e40768b99022a309c63686c905491fb66108a2e86b3152c2a8882e85530b746de417382e6205a152c7ef0fe105ce0b984ed198905ce41484ef0fd903b6410835d06b2309c07683c302960cf423b817281db0aa41ac887901da0a9243bc44d08ed205e43b881690f30aa41ac882106ba31ac152cbfb054904560a8882106ba0aa41ac8c2705ca04546358c4b08fa103443c415b82b612320a3c14708ca119c45b4147916a11a445c411590420d74154835902a204540a3814b0056306a43ccbfb173d0aa6172835b06e505961ae81a482c30b9407182a8822b0544716811482bb072c0ff415b95ce059208ac15d022a05840ba815a822b057408a410d891604323eac49d0faa032a3f7c87909c613bc3f748798fce139440c482d86b615e410a82e09037209c0d047f190361fc4273882c82ef2f5c097417381da06220b2c157145505760b9815d141e059450c415d82ba05da0b9c17302c121de3f384eb103521ae43b886a85530aa429980ce90ef21dc26f84ed09d221ea43bc87709c6139c43c487790ee13bc46048279d06051a3eec2110fb920861728372903f11a4233878c8fbb085c64a435985ca0d641b947d58faa1f7440f848b104d1f76243848510411f563eb87d509061f723fec03d04ad08e611c825104a628f23fcc7fb0ffa118c3fc4cc3874e108a64ac0f11bd92cbe1068b2e9857082c0598ec885db0bb46e980951c051a7e615869e98b305ac6894c4180823672602cd6902de31025f8c1950a112cbe10480308b9712ec59741e38b960d9424d41db807201fa003c1e3000e076a5efc59f17892ec657d819514f52ebe2978bae967b399c35a4b3b80b22c0e01d8de483b31acc684417d879e05bc581407583b233dc0be80751ce92ce60aa86cb0be6371259ac19102aa2f046e243538cb20d4a295c3af0a552cce1d88080965f09545714b2d87da37f24b7c565081e150c5d545b18b1a16ac6d182f68b5f082c4b745258b5e14942d84b2783da10ba560c30118a12af615b82c9190204ba517ca2f09190136026806d012d2a360b781671579160e1d58d16825b160c096460b86ee325205ec1930179163e01b860a86a70d4c2c743e188920f8222ac4551d2529160208e8893b7027460246578792195a4a5c04f1a8d252600f8cfc8d770f0c692448f80763922246cb3d151a29142468b3b016e276c56082271c922cbc75484cb091e2c9c6408c7307b6060c118825b1b5a1f7a247c3751af20ec42fd85f70d76178c2f683e309ee021c2be8dd0891b2cd45468a451cfe02dc4ed8d690bf617cc2fc86410d022e445608b3d151a252c4a482271c922cbc6ca8dc300e6032c2088421079a10dc24f846f091a123c2d185c1031602d412e8c5904f216145ef4ac1807600dc5938c8115812c162f98d78951b2a345228b3301960f3c0ca8b0516762cb42f98b7316712cb65968d79164d2cee7408e7f1d7e2b9a596cc8118e62cb2582cb05167618042fa80c0967706541e78b399a5e2cf2599ca45151a366c05c8b2f19d22ccc2f98b730d9a2cf2599cd79164e32040358b2d958235f459a4b258bc617ba1afc21f006a03045b585f7001e0d7a36fc0390dbd2c0e69983d30be635ca572c3cf01362dcc314801119d52a2e27e83cd0a39259e1bb8966948713f469d8d0893b3150c26140cb8196290a4a2c24d03b9032e06589d9128a2c941d88de91671251659d8b390196276401a825309fa377c45885fb16061adc6b18c608197032c59d8b3904a6143c27e86af17e22dcc0008b87016e2a2a287c4fd1b3111c6618804d095a31b428783e308e1032e4a28b25186212b459c80cb1666094c14c85fb0d6e342459d4abf84c62fda4a2cabf0082032c5998d810bee19ac4a24abf967201040658b3308d2027c2fd86b704a6) (q (ReplayFast.packedGroup 6 0xdf41bf869594921334528468d86fa0dfc59084cd1651137626e87868d171d3c271874c8c9b065466f464b99da06cc64645ff877e126a2f0c0611881172626b87308b7b0bcc09b45b999fe1dba041c227010515e65ba8bfe8acf157c26043b5802a003c5b88b73076907d60f481f50061156e40483070622202a1dac18f076912ce259816d02e205a450c4555899232a4100454584a602ac1318001173514ee6ba8bda8a6b16542df45278ab61302259ca8d09662902261c4531d59105e2a4856c83fb04f41b081fc85a7130c16942b18ae60ac434a8416888b111405a42d385a6305a27ac1d509b701e411844c3976a1912259c16b02e2284a254cd111889122625484db070600c2235c36b02da16e2135c10b04d5104e24d8422881715ec32543f58082377a1f9c167135205444df816d13760fcc4e18e53190226f40208ddf04a617ec35b8d0913890fce4d48c81137a26e425c8c81137a270c12a83f307c6144a1f9c255008211f42d18d6086df08846fb435f99f216f41fb855486b715ec2bc83a286b331c4634434d9bbe2dd45c3433584960d7a199c2c3056a08ca198c113198506be3458685035e0fca197c4fd194d0c8627e88b0854b094c1524317849a087c70642e788a2172424d42e59d4e1802170c6e1187a24a2160c50505fa313a15fc2fb0486074c3f842bd844e3832041c059010617fc5c342b388d61ad2155cc31094631fa154c5a919390a4e13f834d16fa0a2206bc31701ae07aa145c54910a50906120804f085d09ae24188e304d6105a144c55306220a4a135c6950de909062ae84b2845b157417382aa8237046c6d941fd865e35220f5c551052a19342f2868d0dd60fd40d7c5270b59065e68085f2811f13f41e8868680cf065c0478247057e0acc145828904a6092c033893a832f023c12382bf05660a2c14481eb11de019e0d78243032e0f04033823283d723f4126808e832f151429a828b050e07ec0fe80530981038e32e84cd075e13d2067c45f12cd023e04788fd130e033c071896b029602dc46e414b806a3922071c0cf0a7a3aa2047c53d019e023c48182bf056602dc46382331d52089c47b84cd075e21a2047c53d019e065c0478ea9016e038a047c53d019e3aa427e80cf057e0acc05b82330296236446b808f0b06142c46986b9081617f46ae88ce82971b442fd86b70295065e29e80cf057e0acc14c85fb0d6e02dc1198ea901c63424047814b9a1212b427e8e29116235644a88c61126d038e07188e4822b127c0ef40e39ab225c2067c2bf057a0acc16080e31312038c0a5853d045a37ec06782a9057e0af4135896b099a216c110893b11fa012c0cb8b770c0201ac64085f512ea35f449240e3829614f41168dfb019e0aa415f82bd04d609042a2853505c238a408a84c112a207ac26680e2822b13f408a42e18d5e1ae43418eb70bfa3b3c00080a111ed090615f82bd04d60a2c14482e1009639cc120824485c3151429a84c31286088425b885885530afc15e826b05160a2413181af048a261c120c4fb120622c44a1804b03d609640cb84ad129e142c4a086b912f617f42058d5d1255033e29e822d1bf6052c15f82bd04d60a2c144891d12220ddc1e484cd048a245c27d83c3019e160c4858be700ae23a404c8d090d5e19cc34186290742146420884890b82125c489422d845a245c11682bf057a0acc1608241044e0164055898884832374116c53d02960afc15e826b045a0904472808f118e0a9627e850b0d5e1ae45b985fd170e0004050424185160a241138059160602ac4b489031ab230444b885fb0d6e0e9c122801d09f6310a116c91d119a033c4748213982207e65b68d0881c70a2c14481f91206250c4b480e3097617ec35b8cd30a1507e613183d109fa147435e85f50d62038c4778d0b11e5052e15982bf045e052c0f881ae8297086c15982bf046614f46fd8c310426052c0fc8e290b061ae448886431b81084e61882bf057a0acc160898912d225c425a83ab0bc2240a055c26307a202aa0a5c90b029625420fcc917029625aa0f5c04b082507462568d14829701841e582630155045628580f1895a30c2071cddf1da2010449a408f895a12dc25a88d1011e234a067c4ad096e12d4483890b011f014c209408d89c61ea2045c2e5011a023c2ec808b025e03c407a80e3053e052c2b3833106420744170835b0459022e2ec808f011a0ccc19083350426022c06781f3053e159c182802d077e212423d814d02ba090438a871b0e3e1c3c38483590552118c0bb40cf81160234109829f011e07e40f581f30bb20ccc19a8031022a15e429d80cf1cae1c2c1b7892302ce0a92385c57911da23ec0b582a486df15e40b782a4829715ec21641158426023c0f581f9011600c4046832106660cc404785d904260a7c0fc81eb0ace0a1c08a84a50485045608a80cd06de151c22b814b0e321c2c0d484970982109c63647198a8e115c0a580b318411c2e066854708ae17240d4814a8a2701045e6838e88f70e041be847b081d090638b8978845b3ac4120421385ca023c0958bba841b2bac52541618e323a5450a415d99ca084c51381531431051e025815c811f051c07a8513011a0b946e9812f011e2fd20a3c161011a0ccc19a80ed041a03c4046829f072e051c7618147011a083414f8e0a82c30834095870b011a) (ReplayFast.packedGroup 6 0x3be045810d05be035c188830b0626173c1c1837f01de1cc43a082370ea209c439784d7067503be04581a10aee0df4143859b098e07dc3a140d7821a022c16f85cf051620a4077830f05b2044438b875d01ae207c07a8d53077e191c3428289052a16ac25d80d10f3e04f62b2847a81eb207c033857707060e042c382dc81af0b645c480d70dae191c34280f482230b7c14580ef022206e4386411181160b7c086828b01de0c3c16c813d0dae191c1df85cf10520a2414a80d10222119c2318715055e11ea088c1d5027a1b5c34288290b9e019c2bb838306fa0e042d685250b0e162c2a381fb07c613142b540f5851216b4292858b03f503be086828b10520b7c2bb817703fa1e8c3b180ef0ed6166c1b183c1005e06ec0da87050e56044407a40ef8692163413987a901de075c2d58c570976116c14486450cb23a9417b41d78dd2192414481bb03aa075c38282ed0e7903be077830884e7019c1c1837d070215942a384c703aa0a242f286eb0376315c382845b01de103a0fec10d051620a416f82d90ada05dc086828b1052019c16f857707060df41c086d70c8e1a1413985650a8e161c26385ad03aa116c144840f0eba03bc0dd86fa83f734e45d18da882ef043414588290116173c1c1838106060e1c0fd856b0f1a212444f8bb908c604f40bb830683f70b7c086828b011607ec3748649058a07f4194828883fb1d8c16c813c83f7022c16f810d05160c0c15081fd0b9e20a462b832903f61d8c19dc4e30ec107ee1df84770512191c36b808b06fe0eac1d88b2b13d22e24219876b012a0cb40fd41fd88c607f43d1432983aa1d1a181c08b0f260a84271879085170434045806705be04cc19d828b0f1a0ca43c982d90a9215b436a86590eb20c1c2cd83028653022c424854b05b215b436a86d70cb21a143ac8b69060e161c181c329060606d439143078ece0e1c3b4428b8aee0e0c1c0856901f22ee42a3876f0b0e116c18382d905150c1e07c876f08b61ea42a785ad060e1b8a19dc2df061e022c09981a0861f1e8c0dc871a861306ec38243078cb21e72086c08b0b9e04343da42df81161dd415084e30ee50b762a382af8aca0682139c08b034313bc0d041fd89c61e820f7c57707060e042cd8bb9050e15a442841a18542208209ec5cf082e043627182a10f6103d609e830303420cb4059823e8117022c04985d10116024c3b6877f0f0e0b642e7878901ea043420b86d50cb200bc0118029005a06e40da87130e4203bc0888dd30e6609cc13887450ea608dc3ac8764821b1db43bf81b50e42125421640f58efe07bc3b640938eda1dfc3c580930f0e176c07a810d03df06ec37e410d8efe1e2c0178023005200b40868777103606e4389410d85b200bc0118029005a36f40dc86d50e2606d439081fd06a61d9207ac77f0f16024c3c382d900ce0efc1c0837f01ea0abc3bb8dbd0daa1a3c16e833d0eb60c1c3b281fd09361c840f7810d0ef10b7618283bf005e008c014802d0e2611e418783090eb61d942b18534855f0c140178023005200b440d8c270e260c3c3ad40f5870600bc0118381005200b421985610816151c2ca8765060e0c243ad84750e25024e2ea878901260c14189831106161d143ad8765164e1ccc13882370ea5024e2ea878901261bc4342858916d21ddc0dd842b0df9024e471809308fe120c390882b0ef1022e2eb85d301161ccc15780f50f090abe15785d90f161dfc3bc84830f1216243c382dd0676105c3a986d506aa39b2157c7890f1616243bf80f50f0a17643c382dd0676105c3a986d506aa1bb42e3809308fe20ac39040f58bb21392045c7890f1616243bf821b05d2019c2ec870b0f0e152407a808b0daa1bb440e80930ea616bc390408b97120b7c3ad86fd0226022a07ac7870a921de41ab86f3058a1a4c20b8b8905be0abc046875b0dfa369c35380f50eed0d5e2c4881d06ae1d4c615872086af0d5c245896290a31e4c424c787070e1ea2417c6fd070e1c0223ac0f908e9206e077856108eb0df41c08475081d1cfe1ae81111035153623f848310561e6a14bc54d052d1cbe397873e834f24040d38dbc850f0e0c1c082871d3109262468db7049120b615c8dd4852f0b5414b8b8890570e041bf811908450b7e16f856c9053154c2a487629043023437a878509d21eba40ec51517a51e763ba876b0eb316341a4830b05e912561c0837f023212542114485890a1e72398c31106161d62397c72f06221cc21dac1550769205e2238e1c901700dc70b4809893e3a5a221c551088501be038806e863300dc18c443f879a10fa3fcc15318691fbe1268e128fbb138c39d478f89de139c3d7478d8f1e1e323d5c4ed0e6107c60f884c48dc31b841c387958e6e1d5e27387a68dc31b843c847558f161eb41c387948e531d5c1c387548e471ca41c387228e170e0c1bf870a8f1f0e1c3cf476f86fa0e042b4840e82670e0c1be81328e9f0e0c1be85268e8f0df4262471f9a4607fa38ccecb1d8d0a861c1837f09a507ee1c1837d005e008c26284c1054207ea387c561081d0cee1c1837f16cd0cae19d832a8e171e1426b87328b930e0c1bf85c90ee51c2627684ef0f511bd61c1837f0f4e135c39b428985a20a2226ec7ab09be1e22046c4dd011a1e0226ec4df09b91b863bb84df0f1d139627284e70f0d1a2e34587448d63))) (q (ReplayFast.packedGroup 6 0x93c62d80a288f702fc64681b301b511d61c38b5486470e946ff832288d31324018437d896a0df2151c4690bf50406151810088d72054051446987260e1a233c2531ab9112e74f80a288470f3c2208157060638620fdc4fd03f506860b581a086ff0dd41bf8bf0882f09cc5f48e30861300d4184413d84a204f2209cacf018e2bd2204c221096e25121f8c4b71a110fa66e18e370d9d0f7e5e58eae878b14cc4ec43c1832a1a621dfc397002a2f1a1a3c43702de127c1ea433b82460cd20efc34703bd08ee015833a846f08ec11b8c8b03ad0ee610d82d0872f094c1108d70870f13f413183d1054a1514270851c870713f44a043818a120dfe304808e86fb01041298d6086df16fc5d684bf072d0d8e0208ddc85a7396c01582d286bb093c62d8dba858b0f3416242d38a820b4a19dc01f06750b7622582dc822715ec0894177878605da1abc4031ca10d562b9869085a3093c235429385a20a4a0d7c551035d0d4e12387ec85a714dc560409b861a0b4a047c09b011d0aae1558dfa867b0aec165823284db3884136886286770f7c08dc11b08450ca601d804500822632167c35b19de34d41674327915609bc44c4323822e00c2185c55b1002201c18588028203102408043158af632ea0d0c4b903410c4e0b581a0862312ac5f6430f82c610f44ed430980b200a2183c0bb00610c0e31286230c322dcc6c942db809203fa093c2db024d0686494869b03410bfe1f483f10d110afe01e8167195a33aa141c601000a34fa108c3ab050504161a282bf05fe114c20481048403089c1108990820b14cc1518459018e05ec08240ff818e00c2037c1cf009e01bc72282010422039c07580fe85fb00ec655838c85ef30dc46142e5996a2f6a0f9c151025607cc1728b2304fa2b82172c12b1c82353410641f3880e2fbc1728bd703e608fa176c16f08d10bae0b7816715a50b96203812b02010b7e0b7816d166d0b762d9847685b307340184225844a0db413d42d58afa13da077c0ef09110b1613085c30a410abe1b385c10afa176a153ca0700d6280a14aca5f052a2942010c02118d90a861728d36852b01ac4cf428b8bea359a049c22701250a1e5688cd916c106ae03081aa81ff38d407f426d84da225a139c5a9182909ae17d80ca847f007c6a841f5813a357a011c02303e9086601184a88237008c08d421780462cba108c0231929039601180e48417008c2c841fd804635da0f7c023129507960118d1083bb008c5c241d780460f120d6c02303c900c60118030835715fc65c41a799f236ac2d9864f08f1006600c83b90c6607720d0c3ed08d905de5ef8242827b12dc110813c808f011c1b7413d8a22001c188827a826706ac0da81b1035a1efa089c565189901366c58dfb1862335460984270099038621e86a881bb038400280dc821b01841e5894d000a338207ac2e303e60a9a077c0230422085c01840d78586173204ac1a50889024e11089d281170554045408d8046114c254408b995e2882017c3a51d660e8a016c03517a2323a011c02307060df41bf805b09a600bc045821b104207c4345802d04a61ac2016c37d005e0e0c1bf84d30116086c41084c503aa07c43458bab026600b43d887af0ec21e4416a8315034d00be1c1837f09a617642e8874f012600bc2768756805f008c2ec85d101261d3c1be805b005e03bc04a84df011a1cdc1828251164e1d2a04ac0230baa0f041df85d100ce15d401780ef0aba30942d080f50e9e0e0c1bf84d306fa016c39d87a70a0e1d341938b26811b008c2ea83c1077e174403385750aba309404a85a0805f17643a785d10126035c07a857500ce0c44046802e81eb1d3c2ea838306fe134c26e87b081df17642e880930e9e0e0c1bf84d30ebe137c3b040d78b92137c3b8408d804617442ea83c1077e1684046809585fa1a32046c553004617642e8838306fe134c049874f012a0df402d87a10b921e9c4af84b70511022e045878f0fba1cf2045c37f0e661e1c27284eb0f0a37e43c0402f8b023092014c16f0c99008e1c1837f0046022c26980290e6a139c3d040298046035c1c1837f011a134c04587950f5606ec01440238052023406b8023011616e40dd878c80470e0c1bf84d7005200bc04680230ba2035c212808b0756025407787b10ee61e84135879a81df022c1d58029005e023406b84dd09be1e7c3b8826b0f3102563d684df0f6500a601180d707060dfc04584d3005210ac38084df0e0500a608980ef07060dfc269808b0046174406b83bf0eaa03d404a8bd50852082c24b8729075627bc4f5851500520432089c3b1011503be1c1837f09a6022c01180ef08561be4273870281df0e0c1bf84d301161b8406bc38306fa149c011408d8bb2008a017c5d5004500b61c1837d0acd00a62a687a080470e0c1be808d0ace019c04680d7077e0e0c1be802f00460e04014802d06fe04f42ed84c1098a2eac26981330a5a2614219842d05d6044c209835d1c4a30741678105064608640598381005a0dfc39f80ef0bfe373209ec37d011a07c41c183c1005e2eac21980951752082c11f411184c60104663408d81160e0c1bf8709011a208437a84d709d21cf2086c10d0f4a1214396410d821a1c9c2418724821b121c245879681eb20bc37f40ef877e04f206bc5d305be043406b8311061603bc3b181ef0ed5) (q (ReplayFast.packedGroup 6 0x18401485fb0d6e02a40e3826b169e2d44229825309320e7420883a108a6137c28584fb03ad09ae01e8d670be62dcc69b818b16ee09741e58061005217e45c885fb0d6e059c053849b16c625fc4c1825305a602e466a8471194a16a41358bbe893707742298e330172019c24d8c3119aa165c2528ca489bb02a41ae81c702ce029c5a5897b12fa0d940ca8b5f08a602e468f8cd481530d7401e84dd0d1e13740e3803d014e359c29685f315e224c457a893316e60f2c69b866303ca02e43388cd515fe2b7c1f18d1f086a02a46c744dd807a13746b3852d0be62dcc01e86cd092a2bca26ec35d007a137424a8af689bb0d7401e80a719c213721aec1c702ce00f4068835d05ca149c639806b1c7a166c2bc80a48a4f167c5a142e584c60b921aec1c706ba0e2c0e3803d014e2d142b48b4f19c20afc578824f0b6a2ca21c5c0a7128d0d760538447181e019c4a3852716a1071e1ae870507160fb45b08bdb0be62dcc1ae870507160f8c3838b5b1a6e062c5b181c70b9e383a383c1951a6e2d6a1c5cbdb0bee19ac01e838b0e0a0d741d58b5a8e0b059c671825306ba2f6c2fc8b910c4e17ec3308167007a029c3828b59032a2ce46d78af509ba16d4598836b037a1b5c1f180d51cde21da382c35d12e625c401e80a70a4e1ac426e4527807a111c0f28c3903ae193c27d8e0f0b462fca28fc4fb17290d765ed85f316e614240c5848b17e21b342fd8393157e135c5888af316ae114c24d85c104c60f441ae851f091a13ec46140ad893e10dc0ca80ad0a4d15fe0b3803d0afd1c0e1fc844e860331ec6958ec103f90b4e297853f06020b4a338c0530e0d184624a8b4a8b670fdc10c455f888e0ffc63983911c1e157c75881d68aa3111c707855103ad12f661b828488e70b042d943fd98c2014c1608670873f321c366439b807e07e2154c179055107e612a84b703f20292139ceaf17d209ca19ec47317d23aba064c611048e36c2028c29f00a20b045d38e1f04b212fc25e87cd067a151c1fe80c886ab192c6a14063873e0e6c03183548e033a8c50d46ff84a209ea0cbc9f113ea065c6c041ab800a06aa37ec3b113d11bee1238d56820304044cc44e586d616a427246f98806205a20fc37517b1040659d8a5c80d304ac0bd810100d1066e0cd841e8deb0ec466d46ef817e054c0c782a08dd70dac2d4831a8627127c25a83128dcf1b9c12586e917862d72374c24b17b617ec3188c890a751b9e58b86bf0ab91b8605380b88db3003c29d46d7896a327a35fcd01180d1ac625a8c3e8d4f30dc348469b8b9e125a34cc4fb05091a4622681d68d1f2be46708b548c67196436c413382661edc31987d086130f3c4f7830916a91a365ac8eb916a917fe2fb860f19d90f065328a5f148e0f04531453987c633521b2ca5f0d1611ac5aa42c7858e05640b78a2c858f2ab452f428d82de17fa0e9c84104e220ca094c80f0ffe09c43f54069818e05ec094828d05f60b1c635853903a62efc1b280688d172d841298a5e8d0b2bfc5a88b3916c518ce08e81bb0c65198e0c7819515f919660b381531459193612982511325192611088348c8f0e5c58346338f8221040db87d68c4b10244d5462388a60e721b7c20b06dd182601c8037142117fe5e080a28bcb39a40a745d380da37ba2e4c4c902750b6e21b837e80d301a416d42a395920a94151849504a615142568033148a028c10d816d17ea2aea0efc3d1032a077c5f845c397e22d72163c0c702f60bec14687f1059a0b1c41345bf8cba2d4a2bac35b17da15d22dcc1f90145090e1218ebb047916ce5e48c608b5f07d43008d64857b094415e45ad9d5e16a459e45a189fa1472042c0390109139612684e486df014c1b7455987561562111c3ab044514d601d8534820b31e4082406f8a7201ba2cfc4d7158516765d384c68033002400c459b892a27b22cac49513c9164624a8b0c810700ec1d880828b1b09446298dc91c51162e13185898d9a3434767458789fa31dc5ca80011d6e1aba27cc1cd0e3d02ae110824d09f2000405544f98442098c12684f88aeb30dc6e344f9815609d400785750c75088e25a86be810b088c25b8085164a13e22a7c36b16410ea61d488f884db09b42a743e187f610641f081828aff063c66f457b95ae30fc5af45778a06230a2bac62d081115ce21e8a228ad709445004569968a018454c456588021b9a054c0c10be62dcc2fd864104a60e5c110800f04f606d40544563801e10222b0cd2d15a915766968b1a827704ec6098c928ab7159410c4553896e271a044cba50865021e01b8089010d15462d181c28a9f21f442588808a9b17d436842d980ae0b621aec36b06b9122e6e2818f0915152e0aa83f28a83198c5d34105820a0bec6cf453782a205640a48a2485270a4c18c4535807200dc55b45339cfa2b2208fc2c9023d08ae2fa86190456359a296c18f01c114562ce85148a4f10dc572452591860d161e183448a2b167c0eb44ef9a161bbc28444eb9d5e098c35c864318a5061e229818689cb088425b8de289bb11d454d44d78546119a0b1c43d02c636346bd44d3848e311a263c24f04a61232254c2530a2500ae015832a856716a41598c5e88eb2d4c6ef85fb072611d45a9449584a60a8c050448b96ea1422244cc19091a094c51f4487895a327a242c4b9187d011e1d580468907) (ReplayFast.packedGroup 6 0x144c41b821b1b7617ec3208023167205f456f81ed06fa20f4168822503d5001e04581d5181600a409580490116008c1108dbb0a262dac2fd85f30bee0f8c00783b50c6219ac6208007051e040c0638afd1a5a24bc209402981160104011809106b6362c696841100522b644958ad7167205f455a8ad3089a371c61c84fb0a0a193c6b78bf28053022c0488dfb099603041e880410046098c054856100522b42060c3d1011602446fd84cb0046098c054856116722fc45598607050a0e4c70240a987ea1b142d0409181160244020802301520304020802300c204441cf834d0496131c0a88e87124e249455c857706bd02a6020802315b224b44958acf07ea094c67085e10bf62ad456b86b708a602a42a8840104310246045802301222b641758ce3159d024602080230122030624a8acc81230104030839f069a0bb2045c09119aa10141fc8c31095a3204035808b0182008c152856115a22b544938925159a04340468ab28123022c01182a301222edc02b808b170e181c1c9838700b5024602d821b0a8a022e0608023014e02445a78b51159634b41298b4501162bc413e8453018e01a406f8b4b16520b7c0c5829906d616a40a78c6f0bf5024606080231902335456b892d12562b6469682531a3e2b3c04584530121030606b802301820414011813319aa0f8c75c8ad08267008c564410580d62b22060cc8116a22fc430085f5190206540608105048e093c4b28961161a12340568e4115de08ac5a4410581460a640aa816d03e62c3206bc3cf0dc2094c0ca8d7f0726035c08282630a8a0a9427085a0820b32040ca80df168a3a146c5821b082205f45a582d11cfa2ca206fc0a7011611ac578816d00d22ca206ece85182637ea06bc02301ae0a8c56540d7832a1b840268c3119aa01ac25683e3054a3ae417583648193091c49f893b015b0d140824097990226d2048cc81156900a66b380ad0be5008e37080291a5a025c011802901922f6c2fd86b701ae024458e8b1f18162ce4129850b0d322b7a048c0d70192059c04880df16c5024606b8029012e362c2108023009a13140648bdb0bf61adc6ff806d01a2029c25a82550a22213c2d183e308ee21dc11483dd0cc6068c048864881af00a404b80c917b617cc5b9804d004637ec06e84a7050a08f419080d681bf1b645c040d797e2122c56d40c98052013401180c9169e2c3c12582bf001e0e5c5a840c980520134011803d00b60c842c840978052013404b80c9047e2d22064c097005234b40118bdb0be62dcc064834b163103263748097005234b40118b5f157e2c5204bc0291a5a008c6c5841102fa025c0d484851639025e014804d0052362c208817d0046025c61f84b5090a157204bc0291a5a00f424a8b4c8047059c0148dfb0a7a37fc025806d062a362c06880a7064600c401184a71d7619f45b282b70586025c72f811d08520b9406484c10ace14bc06b8e1106e6176a064c03d028e03244a440238052362c6ff804b00da00c4068832302ce008c6e381dd050a04fc0a2814101be06a40cb84290bb204ca0d4c029009a362c2088b4f02fa2d2a0cbc02301a2065c2bd84b516c5065e0b381950fb21f4c27487da81bf00a46fd8ba117f5008e0148d2d0052013401e8023092a016a011cbdb0be62dcc01483d10bf60e4c5c3800d1bf6132c13185a10a12122c0538bb1039a008c2e18e050509008e5ed85f70cd6183c0258167007a0fb449480df095a0a3c1018247004503661298e9c804700a45ed85f70c1e012c0368023023a065c04b4023809600a406e8dfb094601b46ff8167007a008c1238203051e0c1c06c4023807a00a40b380dd1bf6128c2688023032f086c0b38df28047012c0368dff0aaa07fc4a4802281bb00a46ff8167064a2f6c2f985f716e6183c33586e100da37ec5b2819709ae06a40258097023a170c1f68929180603720d4c3250dc2065c26b81a886972fc458a4337906221940da886083531b9c014419780521b846fd853d064a2f6c2fe83750352106c0cb835b0696023c21a8336869700a43708dfb0a7a06a420d819706ba0d6c11e844d066f0b742b28546864b0d7426b805a847f0d7401e8610835334741d24197869600a41e880d1032e362c1d283a3003a015c03b857f09aa19f46ed82850a7627020cbc0290836065c200802900ce0d741ad80a7017212f40d4823d80b62f6c2f9826309162dcc6aa8afa835300a46fd84cb07a213f45ed85fb0726361a0cbc02908421094213841b07c60d740b3803d01a225bc387840f0a5e14c40d485950dae065a0d4c0291bfe059c06880a71bf613545b28593056e0b0c06b823f0352176c1b9823d030a05ca11ec109066e0c9411e435d8052029c1724309957a0222172c04d017109ae6ff835b005e014c338841b18da14bc29f82c11a3e15d40bb41c78aca30da056c68116e60f4405640a987ee113a014c1c701a200a4054826b0a4d02a6054826b85ca00a2054c029015200f4135835d1ace0c242f98b7317fe2fc44f5435d86ba00f423a430999aa0f8c61884ad015200a41358eb9054a2d5a135c0a70e06114c60780b900ce30c42ad8cd4805302a41ae81c7007a029c26e8d670bf61adc0148b4504d6077405c84fb18622d6c25682d384a6142a135cb590d1a14e41844029807a13746b385f316e634dc0c586730796))))) (q (q (q (ReplayFast.packedGroup 6 0x1c52d8a5f0dc234b42c58a5280571b840158067088e303c696808307160184003856500b2296425a83ab1cc6199c10c838d07f6011450e4059805634b41c58061010601ac02c858b091101ae01584470aca019c60785bb0b66383a015c08307160184013800714c601ac01580cb0156162c51b8a550096390403680a78b76395c191406b804e001c041838b00c22cec4cd4061804e020c00380a714a2293405c8d2d0b16292202cc08304c60f4427e8b950d5e1a0c2d086b90c86161c27382748057098c2c68082804f009c04180591606009c03c80610056320406e8e7d020100ae0038c8114a1009e0308c8100c2020c00380dd1d7e009c4ca899f01be263a013c06101ba100c00b8007025601ac14a8027148e06046738dbf06ae10340154027800e01ac04180dd00c206541e78ebf145a1104095866d009211fc128836b02ae108c36583030d5e18e45c784b517ba1444013806d0b46046c2248c2280d70374030812b0cda065423f808304c6142430383931516132c6fd823b19ce0412030c08300d6040c03080dd000e029c4a3811104c604542c48a24822b001c22081150dde292208ac44106fe020a088c0dd0b6a0442048c045012104460358103020a0182086c0450ab104160418263079e001c5f886070c820e4c62985a1099a28fa030c083002e001c52c806119d618043348105052a0114248410580c233ac30185ed006e3122081c0a70172362c08281170d86037405389470172040c0828195010613f46fd84cb1a1e001c5118083000e13bc50f4105814e037405c8d8b08360d6c142844d00ce071a081c0a701ba02e46c5841b00ce0d6c081844d038e0a12081c06b000e020c00b80a7017201e414a80451b1628b432c81171a421b2c30e862b0c0a1b0c6758563147504060418007132a0af451e40dd802e001c06e8a530106297c13183cf014e2fc430382e50726292c2d084cb1bf6040206ec083002e001c2c58a5e818313f426682230a31024614084b507563502035c00701062874060809100d62852048c00701062874060809106d60dfc06e8a128183005c0604091802e0244060c007143102460038091000e020c50e806b98e601ac0608a1081bf11041bf4091942a0dd40ca80070106287400b8a19070202442208251141e16d450940dd888216d450740c1862e2632041c00714ca005c52e80830182295c0238a4f190201ac50d899d00863922060c083000e0884532826307a2005c52e81d506022984370806b1bf63b142658d55032a181c6ad86410726178c12482790a4213cc2dd82ae81530b3415d812f0815024613183d1032a09da041c091000e005c52e8c73149e29941e88263015229840608a57010626740258dfb00da132c6aa86070726147427d86c30d2202ec51583230332036e73e815a8183001c00b8a5d18e6293c00380c08153005c0038a5d14ca0c046938a568123001c51c408f8246036a046c4510b2e075a045c3ab01160a0200bc0a90122023404786e108b6001c00b8a591a5a362c1e08a630822340435f83d30c562874007800101ba10245d38a3a81af10dc32940178dc2005c6968dfb0996023c27e80a90122001c16d80ab09d6343c51b80cb145203267088ebb1185005e04780a901220234370800711ee23e416d80ab09d6005c52a8a33147e114c4618259009638440cd850309f2078c08740a9811a023c370800719aa01341fc840514b223dc47c80ab09d6005c51982f7147d024604686e1000e29245288d2d1b162934208849f03bd0236047858b000e0244531808d14a20eac04784b50152114c1ce86af0cce38c46588a471cee2872054c08d000e29441d5808f096a116c1638a2d087a063c510828305410246046800714a20eac04784b50dc2116c053847f1a5228741e080910cce01a41c682c7035628b2046c0610dc2001c6408cd507c602a450e808d18b2298a046c007190202a450e86e1120a240c66a840507f201841e58ea3011a28b2054c58b011f1b8400388ff11fa02a45308d2d14ae01840648a4f19aa023c1fc8405011a28aa064c0070dc202a45308d2d14ae03066938a648153001c370849f14ca2fc40ef8603082219dc6c58a5700c20a045278c8119aa286c1f18c58812306541e7800716e61a046758d37022a015c6988a58802f001c00b8a24811f001c53283d119021c0200bc08f00220f4400b808f887a13f41e885af011e00343108e78802f005c4a6408b88c219d2014c0a316da143a011c361177d001e00386e0803737ec6ff813a800f006c00380290256022c1258253098e122c0118add174e386c55880dd073e2bca011cd4d0191006e00380290116098c6dd85fb0be619045b98b8700ae32145db40078052022c00380410496094c2638b1f0a4a2e9c57f80dd19c22d6a003c08b00520124003801b004636ec2fb866b01520242011c02316721784620841305b22c4a054c01b0116001c0148dbb0be601040548b5b19c20eac3118afe815336ec2fb866b0be62dc45b985fb0d6e393425a8b130a260df45ca83e30b460edc7078b550d8e38c457a8525166102465ac8e4d16c5006e0458dbb0be62dc40038385003600a40248023014e3a140368d2d1bf603746c5820f0822174c6ff84d50d0a068c33184a1096a144c01880bb0122260457e837d02aa110c09a4091896a) (ReplayFast.packedGroup 6 0x94c190812d0b7105161f98d790bf61adc4e28e4b138504b62568c61137104464f3899513ca044400b83830259032604c80c8825b044400b8145132a02640b789e5004e094c14c85f3029a127c22f812d13c505360888017132a05bc4f282530b7212b427e88b1139227540a6825d04b22e9c70881850ff505364f289950222005c12982990be602644ea84fd116227242fd817d1c56278c1c9816f0b7237c4270851b0b8205320bec2590e9105360888017028a26544f28253053217cc04c84c3137a10f4096c9671b2a277a088c99513ca13f408889bd1b0a17cc0968e2313c504b64f28111137a055401385a311aa234c0fe84471c1e15941fb8c368223044412989e4822304442fd8d5d1d7e26ba088c9e50d22113435b850f0b4630e4282844d11aa234c72c410f85322e4c237410d9a42270a081cc671b01037604c816f1af217f420f40cf82463012064c0cf004d029e12483f10205024600b89f280ef0ccc61440698f9622ac0d9883e804b0eb40124047824634f40144043824600be1ac8b96804b017c17e400780d20a0c05382a502d6011c0d580430096077c01781ff07920ddc0c084fd01ba06a40488077040606240038c011d5e389c1b5817d0d6a10d421e86270cbe08ac375819b05e6061c0a6818b033e00940878d0680ef01dc01781ff008603740d483ab07fa065a048c0a7054a010c01781ff03be060406e81a90016032416086710122065a064c18100d20a0c05382a502d6080c0c485a906d61c742eb8710814f01dc01781ff19020eac0cb407780ee00bc0ff81df099a01a414182a502d6060402180dd035204340cb8c610ce237e41608189103101de0ef802f03fe0f241bb818109fa01a41418c81032e01dc11581f50cea39ec2ac4077808e06ac0218c81032e04ac01781ff0302077c6a680070b05011e01781ff03be011c0cb8c8119b20a9203ac05f075e195c0018e48805f00bc1728196805f01d4017817c80eb077c0c084fd008631ec6968d2b099606ac03b8665181232a410d84d2805f0dd401781df00d20a0c0c0849f00ea06ac5cb86670ef638aa03ac02f00d20a0c69482a5093e077c1e68375030213f46c585d3082219bc115402f80ea06ac064802f014d032608880c90086014c63681df03020f8c0d480dd00d20a0c20e817d086e106c27e82b308e6080a088c0690506107424f817c819301d40d580a78762065a03ac18103be13f403482830086362c6fd8d2d082205f40268437079a127c0cb827306ea080c33780c9045501a602181df18e6065c1ba818109fa01a40ff83c9099a0eac6488583018206ac12385c1009608d43c188ad00ea19cc3148ccd086a1204208849702f901d602181df18e6065c0c0806903fe32440d583ab096a199c355838d071213c402283e30afa373c152406983be06040218c73032e0cfc0d5804b00da01a43578e29000e39f4053406983be0cfc0d58d8b0836010c180817d18e6065c27e837501ba06a471d80fd0455011e1818180808702e40ef8047032e320415282a702d630c42568cd507f210141f18111008603740d48181049a342435786b30d6a2dc43078b9119420d540be8c3703ba08aa023c11100d207fc02381de80d301a405c4019896e093420480190026290a034c0690556065a034c11100d20a946c580dd035234b420d817d00ea0a0c0ef83cd01fa08ac04e844119ba060207ec691089a071a03ac437093e0682034cd8b083a04440c08e8501fa01d4034817b0506139410140fd845637ec6968e8502fa068c107819101fa0a0c65b8e3e81fb37ec742820f1a5a05f464081970222127c11784b91902211409686c880d3012409580c719a203f40348cce8607089c5818db50cca015c64b81fe85ef0eac5f142eb8d3e32ca16fc2530cfd0b6e17985e4800f001c2b542a7800e0a9a16cc007151103ce00380f2858f001c48c42bf800e245215ec00712350abe003890e854b001c4fd42a3800e2692150c007134d09960038264852b001c54e4285800e2a5a141c007140d09f6003890c84ef001c4854263800e29ba12ac00714d5093e0038a6c8493001c54f423f800e2a3a11ec00714e908ee0038a768457001c4fe4229800e29f2111c00714e5080e0038a0083ff001c50241f3800e29a20f6c007153507ae0038a7e83c7001c4d041df800e28320d5c007131506a600388ea8333001c53d4197800e280a0cac00714cd063e0038a708303001c505417d800e28220b1c0071551057e0038aa4829f001c5434147800e2a620a2c007134505060038a94827f001c5504135800e2a9a099c007152104560038aaa8223001c4ff4105800e2a12081c007150104060038a9281bf001c48440dd800e23a2055c22104f5023e24f8de68107094c60f851080d70f24521406182be01141f68d7d02c617cc2fb8b710c1e11ea02cc3e507d6179a014c037011d009e1298028802f009c02c8017016e001c0308a0700d62a240aa816714f21494535406b800e16e474e84ad18622a4a030c4fd016e001c54188b1140d016601380b700a3001c551402b84420b42013c99913e213f401388b11399009e4f88017004e17ec35b8d09095a00ac63089e0805727c400b8e9b004f119c1fa80a3136227840a8805113ad005e0038017016e281c1298aa2802f27c41298998800f00ac0138083002e)) (q (ReplayFast.packedGroup 6 0x86c03780aa81830dd44ce899f079a38e205fc11100c6266c4fa89f702aa036204bc0611b720234088806302a2025c4cd89f504a63a744fb409782fe05140a8808d0222025c055c0ab13f2267c16f89b681570dd4055899d065e2632055c441032202ac27e86a9136902ae1ba8e3b1609025e0308e4e811b023404b8c8101560f6c04689a900c626cc6c285fb0be618c45b88c73018102ae0a4808d811a02ac129824d18e62642055c99d049631cc4e8408d80c602344ce89f507b619fc4e1408d87b60234031899b00c2267c27e83cd017e187c30d86b70c8218c41c980ab072231b475484ad00a6370c2658ba50a22147428c85a304ba170436785db02320592055c99f00c6266c46288c9070a116c0308997017a31cc1c88991040208c409e80ab095a37e413a84cd044a0da4288825f10da06bc2ef40bf931e018c690899a811b35742fd85f30d6e02fc030808d138902fe05f8b711c86018403189f7011b340c684406180c204340d08063011a03844fa410d811a0184201840107ee019c0548171136a2f6c61b85f30d222dc4086417180c202341ff811101c30f8c25a84a8811b0184031899d1196231c4cd899f09fa0ffc201840107ee04444c68375194e1a9c4c7406180c2044404680e1029332044c640e1811a267c1f18091133a018c4cd849f067a264c21b8007118e232c030811102d611b434e86970c620e4c340800907f2030c4cb8967002611cc204899081870f3475483e9099609742d0400980060024715408d812205bc046809100c204441f18063018613f41298347014617ec35b850b095a101c4d98c61007a07e44e740c380c2044404883e300c627d421b849f1b1e025a046c09107c6018c4fc808d13ed018604883e300c601844fc89f7133e0236129834680c30244061899d02de0184061899d07c60234263824b13a2121c5d3408d8122018c06189f5133a0f8c1a34061818626741f1808d018602444da80e109f62674263824b13a2230c03089c281c326740ba806313ea02641ba8c7d1609030e0a480d901860244031899b131a10dc18940c3829213f41f181fb0122018c061899b132210dc2d6899300c6266c1e68375093e067407040c382920f8c0fd809100c6010412980c304ae2b8c4e78e53019505260a480911ce205ac4c6414981220f8c0fd819b132205c40ac899301c314944c740c3886e0f3427e809906ea010420f8e2b077a17f433380a50a0e0e3a060ce431a4200540028624811b018c4fa834713e1022e1b081430349018e04680631332111c46388cb03ca30e4327808d00c626647078cfb03fa231c46585bb0b6e0f8461b4063811a001c6ca8997133e0f24060837700c613340008111072231b42568df900a603844c882010462093439c886d08ba290a000c3c90ab20004001808a81830f8c04680071b2a265c1bb814900c611fc4cf84fd07921334060898f013a10f40fa83bd0d0e194c2d686750d7a169431082610a32258c37886f30cb61a4c17a86f71946063400680c3082a0e82060c08d000e36544cb899f0792018c22984c30b82067c0608110833f023446388cb07f2101410c419d813a10f468d8d42825b2e8475440e1840208c4437408d80c6094c046409399020442046c06301c20a8447388e51b2a27bc72381110abe32040488e71053217ec2f9864116e2024c09684c303ba023427d86711162274a049cc81136e239c2af809111ca04c4646818503160b9c3388231012609ec0da87ea81c3018c070854b014617ec35b8e9d022217cc0a2819d0abe02420cec0630642026421e896700c613f40cf81e31b2a272a070c063064213f407081ab0bf617cc35b83930ce638a40888eb501723a44261819f033a10442e089cb099a06a20d5c2990b6a0242070c0e10347111c60780670345067e031850b1c5212b40d540e181c2018c04889d7053217ec35b8641033e277474e85b9022212b46308552833f018c1b586ff09da38c2070c06301c2024414c85fb0d6e067c6848eaf095a12d42a981ab98c204420cfc091053217ec33086b713ae018c6f489dd02221394168836b0b520c7c71889d304360a3c2568c3a81c3018c0708e0f19f6168c0a880a30bf607f435b81c281c30f8c6d0819e80c706ac1518d9513da238446e81a30ba227c426189c300c6062c07081c70221018e0d585d100c612720d5c2a31b2a27b447088dd0356062c0ce89c301c204440e381a313e1071e4ce8dc50be619cc5b88d91001a0a044fc40e1854606744e1818b133a157c64089f101c226d20d5c99d0546018c6b58e91086210b44f889c30a9604741f181ab022232044da803d0bfe35f20d5c2a31b2a27b417b899c80c710440f282a31b2a27b447088dd034627e44f884cd079206ac08883ab00c506ae4ce82a31b2a27b447088dd190219c44da89d11afa2fdc2f9825d0ce602d402b83a083530f241d088b30a45018e26683c9133a0dd404c88db08fe05bc6c08be3199217cc258867300c610ec28041a383ca111c2b28c390432396420c869a83430ffc088419f8abe04420a4c00702d605244c6419b82de02420cbc20b171905260a881590292263a0c3c16f02d614dc50b4181808200d4088417d94ae267451c86df14c905366bc8c6718d1039641682311752374c03881cb01c905164c7812d87e6051408889c51386) (q (ReplayFast.packedGroup 6 0xeec27d83d503ba192c114404b809a012c69680070d620272025c07b050a051c69680070266018c01e825304ae13340258d7d029e17cc0648259046a222a04ec2110529026e0b7800680f705d4003404d809a011403d8101002e001c028c3b11bd2014203dc07b009a026c0ca818f04c60f3427e80dd000d026e05c8079086e026c13e80df028e0a1424f816b000e0264129810f1aba0d1c2d385a50be60f9c715896706f61df433d83b281372cb4003407b809a011409f824f0282001c61f84b502690136022804d027e093c0b18007017230c42568d7d0bf61adc09a806584a63422026c04500ca013417281ec809b019405c804d000e07cc70480b880cb019403d80068123045420b823e80f70f8c022807b04aa005c66c815e80f70ddc21b849f00f6363c0c7407b99661a5c24f8437013238ac6c7826280cb335405c4045928e01ec02280070082098c1298ddf0bf61adc714818e808b01ec048807b0346011400381671af217dc335806504a63a7472682488127184c31a826480cb059c6bc85f316e204d415f82c7052a0454690819902ce35e42fb80bd01320dd42f9843f0ce617ec1c98641099a0a041d582c500ca33245f185b509620bfc26382250bbd0116022800702ce027c2f98b710bf61adc0d180930136392c09a409b834601140038167013e17ec35b85f316e2024c6c5841b06b6348404b81170332342c3618222812f019c07e4093800e04540b182531a4208a428f86908123001c0b38001011b048c0a6407b850a001c0ca81a30282059c01e814709fa0abc13b802700d6168c11d887707ee03f2037c2531cb901ae7118c9a80c705bc07980591af233242fd83ab0d6e0a5471e80a680b307ac02c814680c305540b6823c80b30c841424017802e057a019c00d02de10e42b682b107b2118c0df807b09ed008621c8379006a026403f85dd03760f5c6ec401984be087413a401384e20db42ef800982420d02000c0b900c600844cd899f079a26740378999086e01840008111072231b4256803300a626441268d090d6618bc1008018800300844cf806f1332004c0048259039a00844cf806f1332267400084b5132e01cc1d3813b0486263417982fb05c2263a009c06313360f344ce84371322337400982010fdd0086037809102de01640358253004204441ba81810132018c05285f30126273c715808d165a26aa049c0590042060412980a50bf61adc088806f1a16172c72a808d80c627dc02c80210302094c05285f90222189c2f98b710bf618c4035800913a612ec06881810222127c087808d028a05ec2628822811b064465f8137166a070400a834901360782035c02102220164004806f00c2018c0e68259012202345fc813b174e335c75484ad028a03041ba809900c6024c4f5825300d5024e27e83cd1d55023604980210222016406c809300de008408880591caa1b5a010c05900de0244010825d012602340308c6d00a62fdc4e9408d89fa097404c8061011a0e6c04b805318d9025e03189cb139e0ddc1e384cd01ad024e037819a811b04b41c8402180c200841c8408980a60222010c06f012205bc01081d709f612b402c806118da00cc04f85fb0d6e0b4a010c06f0012018403183c31bd60f145d7845905f60084122405993f201bc4f88009011a024c03189f5086e237c46d8099060a0dd40b7849f06c635e42f985f918fa10fc5c884ff196601641f586e30b55023603189f500de27c44da808d165a0442046c8e111ba0024046824b07fa2742046c9b500de066c4f8806313ea00241828061179e17cc2fc8b710c4e2e446368d21093e0d1c23780d300a605141f782fb0b6208c46d2885e801301bc0308063011a005c04b8111013a131c00489f5091a05e464089b5179e17e45c8818918da11bc02985a304b61192004c06109fa002432a84c700c2066c4d68d030d4100262638017190202ac2d484fd04ae143400486ae8157018c3fe89b2813b005c031809c812f01bc046801700c6025c04ec99d1336264c27e864d17d5025e037808d002e02642638041012e02740cd80a4813b0dd403185fb0be61adc7158eaf0195025e263806f011a005c03189f5091a127c03189f502f2010405285f9172202641ba85f318fa13fc313843f0bf6190421b88df11b63b4c23680590c2a0dac619827b038a064c093408d93f201bc0308063011a044404889f713ba267c21b8c6d0066127c154408d80de0e1404889dd133e09442d48179030202942fd86b7096a1442037c097011a0184031806f03ae11e423b81510b4602744cd89f5004e27da04ec06108ee168c23c8151022216dc04e81451d7a0ca4055899d1196231c4cf8c3708aa15644cb40ab865213ec0558329098e029401385fb0bf2237447089b5091a19843138c3706d60c7c18d80cd05b6115406a82f713d902ae4ee89f904a22f9204ec15109f604441ba8061013a04c422081830156060426380a50be638ec30588e711ca27bc0838c3681570dd44ce899f0c9a35b2037c097011a04442268145017e01bc055899d133e265c32685828157025c04681110302055426380a50be62f1c00680ab13f2030672389ee815719cc1ba8e3b09fa0a044f6406f811a025c21a844d028a02fc04e83c302223aa46ff84cb02ee091c11b825b17fa097413382691742164c06081551be2) (ReplayFast.packedGroup 6 0x1e400a8b3f0dfa37d200ec06508d2025200ac02b005a01240008c810c12089c00e84ad007a012c091817d002a00e45198b83147500e6126803904f500560158049000200b4640803d0096048c0be801d1bf218241138231095a005452c8a33049a01442f581db001e102431781d880a300ac0248001005a320401e804b024605f411882270c1200746fc8015146609340e88a58802b0da41b683670246017c5c183af1476219419b808510d209345bf81b900d6133c00a808710aa099436e8dbc8097284450b8c99143900f6016801d175e019c02480950122128c26a8113061100b60248001044e00b412c805318da0fe4033802b0092000400e84ad08e609ac47c80e3120900b603380490002089c00e802b095a00b4123826b09120ebc02c8e2f14c900b6639801d06de3204259818900a631b41fc8067097e00ac0248001005a31940fb87e70fe61f841d7809d0ce230dc68f851503ca2ff42cc87e300f601ac5d0830d0faa0cc4025402d80921f7c05180770ff61eec0dd87f680570124000822700560f6c2af83ff18e63204024801d005a02545d28ba10866023c01e8e6a805b00ac1ed8c810092000400e84ad00a2092c19d80831d0e2b3402f83af0059020e64080490002007425680171ab22b3a028c02b18e60124000801d095a014400b8d591625014602480510001011e0c5808e8057020c64082ed0092000401a801d095a00ac044805318da0f8c02385f71ace0a1c5a94047806a17b430786c1008e2b32044c089067614ac5884089959a32f455c402b9902020c0248001003a02546cd808b023a048c5688ad500560f8c0448c6c8117366c0418c8105da01240008035003a12b419a808b15722c5c58d893d1ace10dc24f85f70bf2327406785ed0c1e189c004807f16f6003402e82928117007404a84a300ce0d6c048841b032e014c3388c6d0a2a10942138ba118261ee43e487c50f8e1f0c0c4818506a2152418281310b61020e640804900021b442fb860f0bda094c00e84ad002e00d4045816702460cec03f800d00ba0c6462e8b9d01060da4144863704c9022e02480010da217ec35b801d095a005c1298d590a162b3c5ce84fb00ca02446ff825d03ae007c0454007830e001a051c0e5000d02860618006813f31d4003409d8752001a04dc445000d025675480068123370c003408f8d9e001a045c0b5000d01ee058800680e301c4003407384ce001a036c0af000d01ae059800680cb01cc0034039807218ec31e862d1b95018e2fd8e150bed018611380598cf21972028cb111472052c58f404d896e0934426404b8fd61ee40d987ce803f001c05981190926022c122401d800e0e441ff8c81009a061461880a900ce347c00f83f9080a0e5400e8b7918c2000411880510bb21094215822d1b1217442ea804b00b21454628830b068602cc3ea40598a8e1164255847f09b2081c11387f5069e15bc3f487b90fe61f8408582d711c609fc372405198c230c4118839107fe32040268185003e05ca026c007072230c464080a900ce347c20283f9186e007c1ff8395003a2de4630804d03ba115c028821504d201642e68427084a08c426c82cf00c20dc40c4817280c3176c178832b055901660038dc3177901460038d830169007e1c883ff190212cc0ae8151186202a41fc8405072a007400f8b7900ce01340038051016a314428a8143185e151a028c00701660422026c4050622347a025c39118c230c4000880d0096204c21587bd00fa08c43f2404b901a13a44084049816e001a022c5bf16c1006e27e801a80830254003403d857233ca015c03505d5006e1d78b8a802f094c1094007807a3204003801b0509001e00d801708b6010400382d91af217cc3398681017200f408a848d00560a5416882810436015c5db4041867e000400d8007002e00f46408d8102de17cc340802b052a018c1d585408057045400b803d1a5a362c2e981350822023c0cc401b800e00f400b8c81003605bc12980a30bf61adc02c814700ca3abc2568ba7029d006e05c803d0256005c6408041096a006c26282530142144c2fd83e30d6e10cc7148e611c62168c23180ed1112174412d88bb065a1714454401b84a602e430683ab008202842fd86b71c5212d42898017172a39841dd8463007a024412482590035005e00b804500920454003803d1d7e320473e8061050a06642468135008235e41b5848300d600ac2f9825d09f604145b881cd0b7a0912024c03d080602e470785d51c7d011600b8007007a3afc64080450172051c114804902aa08fc671824907723a12022c017008a012673e803c808b13f400b8007007a3afc2018c8100ce094c02285a31846383c23e83c3086a11240a8804b009204ac71f840b0cda028c2c085fb0be6303435b8b710a1603cc0e7811b1d0a01b410d8e451be202ec12e8bfb05e604e4168823c809713f400081811cba0504035823a808b001c01e8ebf1902011435c85fd1b76112a022c4fd0a19005e00b8007007a32040288100807b02e4022803d00f2005a01ec0b9007a098c0c7809b000e094c74e85b901e2065201ec04d00ce01ec0258cd507c6001c01e8d7d0be617dc2fc8b710c1e2e4404e82bd1a3e10d4229846d0c96066204ec04d000e335461884ad07c601ec6be85f70c1e17cc5b885fb0d6e00f412980650d42)))) (q (q (ReplayFast.packedGroup 6 0x17444398875182e15bc32286ed0ca2097c4574029805a00a42198033053e136c1368339025100ce2178241006609b409481e901ce00c403681d3107100ce120842f00b2008c59380f503ce01c407f81ef00860d4c3fd402981f603ac07c8129042e0162013c1bb023a00241b38585004e0bc414d829d04b609b2013c58505c60086004802d09b606c40db81bb023a0344219802700422274412884704de03a403681ad1119009e0d881b7037620ec402889500da03a413781ad10fd008627a8296803319ac00c8a57172e292200cc6770bda312432e8c54801300b400a804b0012293c007c005002a285401b81231496089c0b0800f012a02446cd801909961044526807f14a210dc1e68809001600440108e38803300142f486810bde0e4c00a8a4b1b3629345288013893e0282007c01501390026002802d044e012c1b4836b06da00540b080350012004c6b385f70bda183c62480191586254c091807f001e2d0a009c005167e35645a44009800a00b401a822700960da41b5836d002a05840048ac512ae256409186d3169217dc2f6860f00fe003e007800d17660e5c18c80ab005100260258009002a016a004c005002a00b40258161006a359c2fb860f003217e4313825300122e74009802184ba011a00cc31d123d004e00a89211b36381c24f895c801300140258253005a2e7412e808f0316089c01a8d670bee17b40048399002a0584009801900fe048c565401986d20db402e80928027094c5ce8227006a359c2fb85ed001217e431385fb0bc619042fe85f301320da41b6802709fa005c0fc80190b4e169425780130ca21a240e486d506f210e40108e2b0c52145c019404b805a012c026c005076201340178a5d0102286a026c1230162286a025c005005a0ec41138de900f2012c0a68d7917c6020401e811d0bf60f8c56685e3012a132c16a8432809700141d88de900f2023456840438a2a185a01ec1030409008e16182b500b1001601e804303aa068c0268005002a00b4113802311e223d450a8a4d006e048c0258a230b6a1a4451e836b0dfe05a431e863f0bda189c62481bd1492062c04a8ebb011d012e09180370ff234842c7836906da0dac30d85ed0c1e01fc02a8052804700b41138015006a1b4412980731ab20b442fb8b9d06d20db42f6860f04ba012c0118ac715da256c4ae812300a6375c03f80558aae352a011c253002a008c574867f1585008e0488095011e108408f81a500461352025c04b002a16d45908455012d001602681a3008600f473e804f1d7e0054016822700aa28f45268a2306d61bfc0ab863b0c3233c40e680bb000a00c403280a280ab00b41138015006a356416880cb16422b840328095178e1324183404d802a00f402d4043802a00f402d8057002a00b401e84db0086013402a86f90a6a07f427d8719044e1b442fd85f70d6e17b4307806311622ada031c02d0246059c03f800d0aa20f8c014405780aa366c016803d002a136c021804d0df2027202ac02d007a005438c84db00860134113806300de01545188ea1149a16d44058a2280ab00b401e801509b6010c026871900c601bc0688055005a00dc09182270da217dc2f6807f00be015c00780d1002a16d4191864680df005401e8a4f169a16d433f8aee809b131412d848d009a2c02031c015007a14cc01e8015005a16d473e8535142a2abc55b83bf158d010e00a830506d608e412d802d044e136c262884d04f618ec02d854d1d8900f60218151007a100c75f847d1cfa17546e880a4807b00b4031803d0086054403b863300de02d4059407780ce069c2a18096807b010c0a88067005a01dc03181a70a86029c34885b5007a3a0404a8088814f3a1c50d8153145501de75f80da808701dc04a84cb016e010c03b8067017239f42468ebf0806366c04a8065070a00b45308a2b06d6089c1d882dd014e37fc027803101760104678867d0c3e1bec5e240b980ee024420d80950996366c1ad8043005a02dc5308a1b024631a42f586191a42025c51540b79af217ec2f1802d044e0ec40a684f717c604742be8c6280ef010c03b8089005a00ec6bc85f70bda3124016808d1599022652b802d0076022203bc02d008600ec03b80af94ae02267248a6480ef39f4246836b098e31740164043805a010c73e8089076236d46f48a3f06d601da044c0890059010e01680af008602ca05ac043005902ce01680b19b6a022450b40af8dea00b2055c55719e902a600a8a4e80e7094c62e404185920b2c15b82c300e60102053c02d1c16089c26284db10cd0296016802f02b5028e00a8a491c92294204eca491d1e2942045c057160502266a2808789960252042c09d0ab22412031c2cd0576018c205408390ca22ac174805880d3047403481bb0362210a03dc20f05de016203ccde905d901de1138b9716de1bfa035c2590b91018e03c812e80ab01e402a405980f208ca026c2210099007e1e1801e80a7054c616405186b625b2025c01506b62552024ca2302b2083201fcb53091e2d2201ec4a70d7500ae6ff824280030124000802b002a292401cc6a318d100ae015802d80920002015c02d00563afc10f803f049600545748155014a17ec2f985f70c822dc42f681db001a390c5a0827b0df2153a015c21f007e092c00a802b1ad2018c01684b7168500b61d88df48057) (q (ReplayFast.packedGroup 5 0x2446cd802b08420bec17c8ab100820b3c0d2814d06e201a2006c005000200540048b49044e00345a18d9b169a35a40b7849f0bf617e460286410c4e027c0e0400d802a00240a58b508013002400a8a4f007602bc0028001001a025452e8a61093e089c432820f0105003600a83b1149d002600a8a4f0076366c0574007800a00d462485eb0bd217d43398d670089000e27e86da800300b41b5800104ba000c0038be1002a28f46da8d45010e28fa003c005000600240168227000209740338be1000e09d41238011007600bc5818db5010a35145cb81b1001a02b42658667012a2dc45298d9714490046016801514a21c6400d806b012a2922003c0150c7618e431e86690d0600645cb80951b3629442658a8b1499000e002800104ba0024016836b002a016c24683b10006332c5ce80070d162c5c01f806b0129001e0048001002a016c016836b091a000c12e8b9d048e0ec4665822700ce05bc01e814d199201440d884ad015a0c3c5d38adc800700b401d8a651c92295c04a84cb0d4a01ac51c4001800a0024016801d06d6005400880171b36000402d803b18d217ac2f485f50ce601146b380ae80030014017800114a2292c51e80a3149239dc00185731a310006002802f04a635640008b3f000e2d145908b071ca616e200bc0cb003e00845a68b4f149a0c8400b8e531615008601d8c69005e17ac1458a60803f00145a3802f16b900460028009005a00741b580150042004400f814b00462c8c02d8b3f064202540358b08804700140a6802f00722ac473f8525162d007e0028a4b005e2972008c015001200b400e836b00420d9c24f8011003e0ec40178039064e220c24682591471007e0028437002a00b401083cd147a02a403a8a49012237fc04784110316202402482fb003e3a2a008c227013200d46b3816f0be617dc0a685ed00b601fc0088e2a8043008c01a80271ace05bc01085f7029a062c2f6808f0d822d12013c005169600bc5b04021893e0082011ca51005e2992010c16f029a0a341298b50803b009c0d881b7037600240168121024a04740688067002a0d9c1b583690052102c00e80590046136c010807b00e2081c104809b03aa013c2ea85d10062031423f803304de00dc02180470c8a0a44450887f03e2137c45140478dda194413f85290b8e229a021c8bf117a229460b8d4f12c500de2b78571117d00ce44a889b04fe0a442b88b7c803b0d9c004811d037606dc0d8802706d600b40148129003a215c03e8898803b0da41b581b1037600240168121024a0474068836704e2074c432885d00da00cc219887101d203dc00e84e301de21ba019c27f0baa) (ReplayFast.packedGroup 3 0x1c6a28026802700640028007012a366c26582271a8a007c31c86810d0600340098016803300040034005800e000400380050076006400e8227096a0ec404386ac800b001c00080048033001c000800500be2c0c0034015802a0062000c00100e500ce0338040805f005434a4029802a3a82013c0150471001600280151495008e00a8a228043000413c401f800209ea00ec00514a5006e00a8a30802f00545264011802a2922006c01514a1002600a8a3c800f00240068399000d00360028001002200240068b5302de0ec46658b3319922c4456684ad0b3a3172008c001000a019c004800d0762317412384c7012a))) (q (ReplayFast.packedGroup 2 0x1c2f8804d0026002c02780c7039a022c0184013801e001c11384b5004a28ca005c00f000e002c27e8db514b1002e007803b06ea001c002822716062e5c25a80151b6a1ab400586670c7a296451280210a2e320a007c013012a132c6cd8007049a094c123801700560bec0198d451952003c5d3801a802f) (q (ReplayFast.packedGroup 1 0xbc0068de1000613f41e480610cea09740fa80291c22008a004c019000200240078019000200441d78005000e00bc00683df1bc1000600380010762) (ReplayFast.packedGroup 0 0x2d003200040078007000a00441bb83af0012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20350 : (runProg 6 (evenMask 217) (s20350,get4 s20350 0) p20350).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1075 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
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
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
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
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 61] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6017 := (m.poolC false [3, 53] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [24] 0 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [58] 0 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 53] [58] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 46] [58] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 53] [24] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 53] [58] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6683 := (m.poolC false [46, 54] [58] 0 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h8 h16 h24 h38 h52 h70 h80 h85 h88 h100 h102 h103 h104 h108 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u44 := (R u108 Z2223 108)
  have u112 := (R u128 (R u108 (R u104 Z2478 104) 108) 128)
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u120 := (R (R u104 (R (R (R Z2058 u100 100) u102 102) u103 103) 104) u112 112)
  have u72 := (R (R u104 (R (R (R Z2059 u100 100) u102 102) u103 103) 104) u112 112)
  have u56 := (R u120 Z2859 120)
  have u119 := (R u128 (R u120 (R u104 Z2893 104) 120) 128)
  have u118 := (R u128 (R u120 (R u104 Z2899 104) 120) 128)
  have good : Claims4 f s20350 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5115,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z933,(R Z6890 u70 70),Z933,Z933⟩,(R u108 Z2155 108),Z3384⟩,⟨⟨(R Z163 u8 8),(R Z5457 u112 112),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z7086,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,Z2385,Z3665⟩,⟨⟨Z508,(R (R Z6093 u70 70) u119 119),Z508,Z508⟩,⟨(R u85 Z1493 85),Z7512,(R u85 Z1493 85),(R u85 Z1493 85)⟩,(R u37 Z2714 37),Z4100⟩,⟨⟨Z716,(R Z6683 u119 119),Z716,Z716⟩,(R u101 (R u65 Z1703 65) 101),(R u128 (R u108 Z3090 108) 128),(R Z4568 u100 100)⟩⟩,⟨⟨⟨(R u65 Z22 65),Z5171,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u52 (R u24 Z1002 24) 52),(R Z6921 u70 70),(R u52 (R u24 Z1002 24) 52),(R u52 (R u24 Z1002 24) 52)⟩,(R u108 Z2205 108),Z3449⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R (R Z5610 u100 100) u112 112),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1351,Z7158,Z1351,Z1351⟩,Z2488,Z3750⟩,⟨⟨(R u16 Z570 16),Z6195,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1527,Z7688,Z1527,Z1527⟩,(R Z2831 u56 56),(R Z4216 u100 100)⟩,⟨⟨(R Z771 u80 80),Z6734,(R Z771 u80 80),(R Z771 u80 80)⟩,Z1791,Z3155,(R Z4656 u112 112)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5261 u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u85 (R Z1092 u69 69) 85),(R Z6986 u70 70),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,(R u37 Z2291 37),Z3550⟩,⟨⟨(R u1 Z417 1),Z5854,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u91 Z1385 91),(R Z7245 u118 118),(R u91 Z1385 91),(R u91 Z1385 91)⟩,(R (R Z2588 u116 116) u118 118),Z3823⟩,⟨⟨Z657,(R Z6393 u119 119),Z657,Z657⟩,⟨Z1548,Z7736,Z1548,Z1548⟩,(R u121 Z2940 121),Z4320⟩,⟨⟨(R u16 (R Z801 u8 8) 16),Z6774,(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,(R u101 Z1899 101),Z3211,(R Z4930 u112 112)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z5363 u100 100),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u24 Z1157 24),(R (R Z7028 u70 70) u118 118),(R u24 Z1157 24),(R u24 Z1157 24)⟩,Z2335,Z3603⟩,⟨⟨Z485,(R Z6020 u118 118),Z485,Z485⟩,⟨(R u91 Z1421 91),Z7343,(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R u52 Z2651 52),Z3868⟩,⟨⟨Z679,(R Z6558 u118 118),Z679,Z679⟩,⟨(R u91 Z1591 91),(R (R Z7840 u118 118) u119 119),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u121 Z2978 121),Z4452⟩,⟨⟨Z908,Z6842,Z908,Z908⟩,Z2112,Z3322,Z5075⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z5127,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u91 Z964 91),(R Z6896 u70 70),(R u91 Z964 91),(R u91 Z964 91)⟩,(R u108 Z2159 108),Z3390⟩,⟨⟨(R Z167 u8 8),(R Z5488 u112 112),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z7122,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,Z2394,Z3706⟩,⟨⟨(R u27 Z518 27),Z6129,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1503,Z7525,Z1503,Z1503⟩,(R (R Z2774 u38 38) u56 56),Z4128⟩,⟨⟨(R (R Z723 u70 70) u80 80),(R (R Z6704 u118 118) u119 119),(R (R Z723 u70 70) u80 80),(R (R Z723 u70 70) u80 80)⟩,(R Z1733 u38 38),(R u57 Z3106 57),(R Z4584 u100 100)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z5180,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1018,(R Z6927 u70 70),Z1018,Z1018⟩,(R u108 Z2259 108),Z3479⟩,⟨⟨(R Z322 u8 8),(R Z5687 u112 112),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1356,(R Z7165 u119 119),Z1356,Z1356⟩,(R u121 Z2529 121),Z3763⟩,⟨⟨Z605,(R Z6225 u119 119),Z605,Z605⟩,⟨Z1532,(R Z7695 u119 119),Z1532,Z1532⟩,(R u57 Z2925 57),Z4232⟩,⟨⟨(R Z775 u80 80),Z6748,(R Z775 u80 80),(R Z775 u80 80)⟩,(R Z1817 u103 103),Z3178,Z4684⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5317 u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u24 Z1106 24),(R Z6992 u70 70),(R u24 Z1106 24),(R u24 Z1106 24)⟩,(R u101 Z2307 101),Z3566⟩,⟨⟨(R u65 Z441 65),(R Z5955 u70 70),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u91 Z1390 91),(R Z7254 u118 118),(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R (R Z2593 u116 116) u118 118),Z3833⟩,⟨⟨(R Z666 u69 69),(R Z6522 u118 118),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u27 Z1554 27),(R Z7756 u118 118),(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R u57 Z2947 57),(R Z4343 u112 112)⟩,⟨⟨(R Z852 u21 21),Z6796,(R Z852 u21 21),(R Z852 u21 21)⟩,(R u37 Z1970 37),(R u128 Z3240 128),Z4950⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5377 u100 100),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u85 Z1188 85),Z7044,(R u85 Z1188 85),(R u85 Z1188 85)⟩,Z2348,Z3633⟩,⟨⟨Z492,(R Z6030 u70 70),Z492,Z492⟩,⟨(R u91 Z1425 91),Z7353,(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R u52 Z2661 52),Z3876⟩,⟨⟨(R u16 Z683 16),(R Z6562 u119 119),(R u16 Z683 16),(R u16 Z683 16)⟩,(R u24 (R u16 Z1614 16) 24),(R u121 Z2982 121),Z4492⟩,⟨⟨Z914,Z6850,Z914,Z914⟩,Z2126,Z3351,Z5080⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z5142,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u91 Z977 91),(R Z6903 u70 70),(R u91 Z977 91),(R u91 Z977 91)⟩,Z2170,Z3417⟩,⟨⟨(R u72 Z179 72),Z5494,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1328,Z7128,Z1328,Z1328⟩,Z2406,Z3718⟩,⟨⟨(R u91 Z544 91),Z6134,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1513,(R Z7536 u118 118),Z1513,Z1513⟩,(R (R Z2779 u38 38) u56 56),Z4145⟩,⟨⟨(R u16 Z728 16),(R Z6717 u70 70),(R u16 Z728 16),(R u16 Z728 16)⟩,(R (R Z1759 u100 100) u102 102),(R u121 Z3136 121),Z4604⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z5198 u100 100),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R (R Z1038 u88 88) u116 116),(R Z6949 u70 70),(R (R Z1038 u88 88) u116 116),(R (R Z1038 u88 88) u116 116)⟩,(R (R u108 (R Z2274 u100 100) 108) u112 112),Z3495⟩,⟨⟨(R u72 Z332 72),(R Z5776 u100 100),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u27 Z1377 27),Z7182,(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R u52 Z2544 52),Z3811⟩,⟨⟨Z618,(R Z6286 u119 119),Z618,Z618⟩,⟨Z1537,(R Z7703 u119 119),Z1537,Z1537⟩,(R u121 Z2932 121),Z4272⟩,⟨⟨(R u16 Z783 16),Z6758,(R u16 Z783 16),(R u16 Z783 16)⟩,(R u52 Z1834 52),(R Z3184 u64 64),Z4704⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5325,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u24 Z1110 24),(R (R Z6999 u70 70) u119 119),(R u24 Z1110 24),(R u24 Z1110 24)⟩,(R u101 Z2316 101),Z3572⟩,⟨⟨Z459,Z5974,Z459,Z459⟩,⟨(R u27 Z1395 27),(R Z7280 u118 118),(R u27 Z1395 27),(R u27 Z1395 27)⟩,Z2636,Z3840⟩,⟨⟨Z671,Z6534,Z671,Z671⟩,⟨(R u27 Z1564 27),(R (R Z7766 u118 118) u119 119),(R u27 Z1564 27),(R u27 Z1564 27)⟩,(R u57 Z2952 57),Z4372⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R Z6803 u118 118),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,(R u37 Z1974 37),(R u128 (R u120 Z3295 120) 128),Z5062⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5400 u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 Z1206 24),(R Z7051 u119 119),(R u24 Z1206 24),(R u24 Z1206 24)⟩,(R Z2354 u38 38),Z3641⟩,⟨⟨Z499,(R Z6061 u70 70),Z499,Z499⟩,⟨Z1446,(R Z7360 u119 119),Z1446,Z1446⟩,(R (R u52 Z2668 52) u56 56),Z3882⟩,⟨⟨(R u16 Z687 16),(R Z6594 u119 119),(R u16 Z687 16),(R u16 Z687 16)⟩,(R u128 Z1645 128),(R u57 (R u27 Z3014 27) 57),Z4532⟩,⟨⟨Z922,(R Z6871 u118 118),Z922,Z922⟩,Z2137,Z3359,Z5085⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5152 u100 100),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z985,(R Z6911 u70 70),Z985,Z985⟩,(R u108 Z2197 108),Z3443⟩,⟨⟨(R u37 (R u1 Z201 1) 37),(R (R Z5544 u100 100) u112 112),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1344,(R Z7135 u119 119),Z1344,Z1344⟩,(R (R Z2430 u103 103) u112 112),Z3743⟩,⟨⟨(R u91 Z557 91),(R Z6159 u118 118),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1521,(R Z7555 u119 119),Z1521,Z1521⟩,(R Z2827 u56 56),Z4168⟩,⟨⟨Z739,(R Z6725 u70 70),Z739,Z739⟩,Z1765,(R u121 Z3143 121),Z4628⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5228 u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u85 Z1075 85),(R (R Z6956 u70 70) u118 118),(R u85 Z1075 85),(R u85 Z1075 85)⟩,(R u37 Z2281 37),Z3545⟩,⟨⟨(R (R (R u72 (R Z400 u70 70) 72) u80 80) u88 88),(R Z5841 u112 112),(R (R (R u72 (R Z400 u70 70) 72) u80 80) u88 88),(R (R (R u72 (R Z400 u70 70) 72) u80 80) u88 88)⟩,⟨(R u91 Z1381 91),(R Z7212 u118 118),(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R u52 Z2557 52),Z3817⟩,⟨⟨Z643,Z6380,Z643,Z643⟩,⟨Z1543,(R Z7724 u118 118),Z1543,Z1543⟩,(R u121 Z2936 121),Z4293⟩,⟨⟨(R u16 Z793 16),Z6765,(R u16 Z793 16),(R u16 Z793 16)⟩,(R u37 Z1883 37),(R u128 Z3197 128),Z4905⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5334,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u85 Z1126 85),(R (R Z7007 u70 70) u119 119),(R u85 Z1126 85),(R u85 Z1126 85)⟩,Z2325,Z3589⟩,⟨⟨Z480,Z6006,Z480,Z480⟩,⟨(R u27 Z1401 27),(R (R Z7290 u118 118) u119 119),(R u27 Z1401 27),(R u27 Z1401 27)⟩,(R (R Z2645 u116 116) u119 119),Z3860⟩,⟨⟨(R u16 Z675 16),Z6547,(R u16 Z675 16),(R u16 Z675 16)⟩,⟨(R u91 Z1580 91),(R Z7789 u119 119),(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u121 Z2973 121),Z4424⟩,⟨⟨Z904,Z6834,Z904,Z904⟩,Z2086,(R u128 (R u120 Z3308 120) 128),Z5067⟩⟩,⟨⟨⟨Z141,Z5405,Z141,Z141⟩,⟨(R (R u24 (R Z1226 u8 8) 24) u56 56),Z7062,(R (R u24 (R Z1226 u8 8) 24) u56 56),(R (R u24 (R Z1226 u8 8) 24) u56 56)⟩,(R (R Z2377 u102 102) u112 112),Z3649⟩,⟨⟨Z504,(R Z6068 u70 70),Z504,Z504⟩,⟨(R u85 Z1475 85),(R Z7386 u119 119),(R u85 Z1475 85),(R u85 Z1475 85)⟩,(R (R u52 Z2673 52) u56 56),Z4060⟩,⟨⟨Z691,(R Z6665 u119 119),Z691,Z691⟩,(R u37 (R u1 Z1677 1) 37),(R u121 (R u91 Z3040 91) 121),(R Z4560 u100 100)⟩,⟨⟨Z929,(R (R Z6881 u118 118) u119 119),Z929,Z929⟩,(R u108 Z2145 108),Z3376,Z5093⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z5116,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z934,(R Z6891 u70 70),Z934,Z934⟩,(R u108 Z2156 108),Z3385⟩,⟨⟨(R Z164 u8 8),(R (R Z5466 u100 100) u112 112),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z7089,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,Z2388,Z3666⟩,⟨⟨Z509,(R (R Z6094 u70 70) u119 119),Z509,Z509⟩,⟨Z1496,Z7517,Z1496,Z1496⟩,(R u101 (R u85 Z2745 85) 101),Z4104⟩,⟨⟨(R (R Z718 u70 70) u80 80),(R Z6684 u119 119),(R (R Z718 u70 70) u80 80),(R (R Z718 u70 70) u80 80)⟩,(R u101 (R u65 Z1704 65) 101),(R u108 Z3094 108),(R Z4569 u100 100)⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z5172 u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u52 Z1005 52),(R Z6922 u70 70),(R u52 Z1005 52),(R u52 Z1005 52)⟩,Z2222,Z3469⟩,⟨⟨(R (R Z271 u8 8) u38 38),(R Z5632 u112 112),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1352,(R Z7160 u118 118),Z1352,Z1352⟩,(R u121 Z2516 121),Z3752⟩,⟨⟨(R u16 Z576 16),Z6212,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1528,Z7691,Z1528,Z1528⟩,Z2832,Z4220⟩,⟨⟨(R Z772 u80 80),Z6738,(R Z772 u80 80),(R Z772 u80 80)⟩,(R (R Z1812 u100 100) u103 103),Z3158,(R Z4664 u112 112)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5270 u100 100) u112 112),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u85 (R Z1093 u69 69) 85),(R Z6987 u70 70),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,(R u37 Z2294 37),Z3551⟩,⟨⟨(R u1 Z424 1),(R Z5946 u119 119),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u91 Z1387 91),Z7248,(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R (R Z2589 u116 116) u118 118),Z3824⟩,⟨⟨Z660,(R Z6394 u119 119),Z660,Z660⟩,⟨Z1549,(R Z7738 u118 118),Z1549,Z1549⟩,(R u121 Z2942 121),Z4324⟩,⟨⟨(R u16 (R Z802 u8 8) 16),(R Z6776 u118 118),(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,(R u101 Z1901 101),Z3231,Z4938⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z5366 u112 112),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u24 Z1158 24),(R (R Z7029 u70 70) u119 119),(R u24 Z1158 24),(R u24 Z1158 24)⟩,Z2341,Z3613⟩,⟨⟨Z488,(R Z6021 u119 119),Z488,Z488⟩,⟨(R u91 Z1422 91),Z7347,(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R u52 Z2655 52),Z3873⟩,⟨⟨Z680,(R Z6559 u118 118),Z680,Z680⟩,⟨(R u91 Z1592 91),(R (R Z7846 u118 118) u119 119),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u121 Z2979 121),Z4460⟩,⟨⟨Z909,Z6843,Z909,Z909⟩,Z2117,Z3326,Z5076⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z5136,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u91 Z967 91),(R (R Z6898 u70 70) u118 118),(R u91 Z967 91),(R u91 Z967 91)⟩,Z2161,Z3412⟩,⟨⟨(R u72 Z172 72),(R Z5489 u112 112),(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z7123,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,Z2401,Z3708⟩,⟨⟨(R u27 Z522 27),Z6130,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1504,Z7526,Z1504,Z1504⟩,(R (R Z2776 u38 38) u56 56),Z4132⟩,⟨⟨Z724,(R Z6713 u70 70),Z724,Z724⟩,(R Z1734 u38 38),(R u57 Z3110 57),(R Z4588 u100 100)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5181,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1029,(R (R Z6929 u70 70) u118 118),Z1029,Z1029⟩,(R u108 Z2265 108),Z3488⟩,⟨⟨(R Z323 u8 8),(R (R Z5710 u100 100) u112 112),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1357,(R (R Z7170 u118 118) u119 119),Z1357,Z1357⟩,Z2537,Z3793⟩,⟨⟨(R u108 Z606 108),(R Z6226 u119 119),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1533,Z7699,Z1533,Z1533⟩,(R u57 Z2929 57),Z4244⟩,⟨⟨(R u16 Z778 16),Z6750,(R u16 Z778 16),(R u16 Z778 16)⟩,(R u52 Z1821 52),(R Z3180 u64 64),Z4688⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5320 u112 112),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u24 Z1107 24),(R Z6995 u70 70),(R u24 Z1107 24),(R u24 Z1107 24)⟩,(R u101 Z2310 101),Z3568⟩,⟨⟨(R u65 Z443 65),(R Z5956 u70 70),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1391 91),(R Z7255 u119 119),(R u91 Z1391 91),(R u91 Z1391 91)⟩,Z2594,Z3835⟩,⟨⟨(R Z668 u69 69),(R Z6524 u118 118),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u27 Z1558 27),(R Z7757 u119 119),(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R u57 Z2949 57),Z4348⟩,⟨⟨(R u65 Z859 65),Z6797,(R u65 Z859 65),(R u65 Z859 65)⟩,(R u37 Z1971 37),(R u128 Z3247 128),(R Z5002 u100 100)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5379 u100 100),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1199 u88 88) u119 119),Z7047,(R (R Z1199 u88 88) u119 119),(R (R Z1199 u88 88) u119 119)⟩,(R Z2350 u38 38),Z3635⟩,⟨⟨Z495,(R Z6032 u70 70),Z495,Z495⟩,⟨(R u91 Z1426 91),Z7356,(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R u52 Z2662 52),Z3879⟩,⟨⟨(R u16 Z684 16),(R Z6590 u118 118),(R u16 Z684 16),(R u16 Z684 16)⟩,(R u24 (R u16 Z1620 16) 24),Z2998,Z4504⟩,⟨⟨Z918,Z6851,Z918,Z918⟩,Z2134,Z3352,(R Z5081 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z5145,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u91 Z979 91),(R Z6906 u70 70),(R u91 Z979 91),(R u91 Z979 91)⟩,Z2188,Z3425⟩,⟨⟨Z181,Z5496,Z181,Z181⟩,⟨Z1329,Z7131,Z1329,Z1329⟩,Z2421,Z3719⟩,⟨⟨(R u91 Z548 91),Z6150,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1515,(R Z7537 u119 119),Z1515,Z1515⟩,Z2821,(R Z4152 u100 100)⟩,⟨⟨(R u16 Z731 16),(R Z6720 u70 70),(R u16 Z731 16),(R u16 Z731 16)⟩,(R (R Z1760 u100 100) u102 102),(R u121 Z3137 121),Z4612⟩⟩,⟨⟨⟨Z35,(R Z5201 u112 112),Z35,Z35⟩,⟨(R (R Z1040 u88 88) u116 116),(R Z6950 u70 70),(R (R Z1040 u88 88) u116 116),(R (R Z1040 u88 88) u116 116)⟩,(R (R u108 (R Z2275 u100 100) 108) u112 112),Z3496⟩,⟨⟨(R u72 Z334 72),(R Z5780 u100 100),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u91 Z1378 91),(R Z7185 u118 118),(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R u52 Z2545 52),Z3813⟩,⟨⟨Z639,(R Z6288 u119 119),Z639,Z639⟩,⟨Z1538,Z7718,Z1538,Z1538⟩,(R u121 Z2933 121),(R Z4276 u100 100)⟩,⟨⟨(R u16 Z784 16),Z6759,(R u16 Z784 16),(R u16 Z784 16)⟩,(R (R Z1840 u40 40) u44 44),(R u128 Z3187 128),Z4708⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5326,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u24 Z1111 24),(R Z7003 u70 70),(R u24 Z1111 24),(R u24 Z1111 24)⟩,(R u101 Z2317 101),Z3574⟩,⟨⟨Z472,Z5990,Z472,Z472⟩,⟨(R u27 Z1397 27),(R Z7281 u119 119),(R u27 Z1397 27),(R u27 Z1397 27)⟩,(R (R Z2641 u116 116) u119 119),Z3854⟩,⟨⟨(R u16 Z672 16),Z6535,(R u16 Z672 16),(R u16 Z672 16)⟩,⟨(R u27 Z1566 27),(R Z7784 u118 118),(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R u57 Z2953 57),(R Z4384 u100 100)⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R Z6804 u119 119),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z2064,(R u128 (R u120 Z3299 120) 128),(R Z5063 u100 100)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5401 u112 112),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 Z1212 24),Z7054,(R u24 Z1212 24),(R u24 Z1212 24)⟩,(R Z2355 u38 38),Z3642⟩,⟨⟨Z500,(R Z6062 u70 70),Z500,Z500⟩,⟨Z1447,(R Z7367 u118 118),Z1447,Z1447⟩,(R (R u52 Z2669 52) u56 56),Z3883⟩,⟨⟨Z688,(R Z6596 u119 119),Z688,Z688⟩,(R (R Z1653 u80 80) u88 88),(R u57 (R u27 Z3015 27) 57),Z4536⟩,⟨⟨Z924,(R Z6872 u119 119),Z924,Z924⟩,(R Z2138 u44 44),Z3372,Z5086⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5154 u100 100),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z989,(R (R Z6914 u70 70) u118 118),Z989,Z989⟩,(R u108 Z2198 108),Z3445⟩,⟨⟨(R u37 (R u1 Z207 1) 37),(R Z5567 u112 112),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1345,Z7139,Z1345,Z1345⟩,(R (R Z2432 u103 103) u112 112),Z3746⟩,⟨⟨(R u91 Z558 91),(R Z6160 u118 118),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1524,(R Z7558 u118 118),Z1524,Z1524⟩,(R Z2828 u56 56),Z4180⟩,⟨⟨Z763,(R Z6726 u70 70),Z763,Z763⟩,Z1786,(R u121 Z3144 121),Z4632⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5240 u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u85 Z1077 85),(R (R Z6957 u70 70) u119 119),(R u85 Z1077 85),(R u85 Z1077 85)⟩,(R u37 Z2284 37),Z3546⟩,⟨⟨Z406,(R Z5842 u112 112),Z406,Z406⟩,⟨(R u91 Z1382 91),Z7238,(R u91 Z1382 91),(R u91 Z1382 91)⟩,Z2560,Z3818⟩,⟨⟨Z645,(R Z6390 u118 118),Z645,Z645⟩,⟨Z1544,(R Z7725 u119 119),Z1544,Z1544⟩,(R u121 Z2937 121),Z4296⟩,⟨⟨(R u16 Z796 16),Z6768,(R u16 Z796 16),(R u16 Z796 16)⟩,(R u37 Z1885 37),(R u128 Z3200 128),Z4906⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5335,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R (R Z1147 u70 70) u88 88) u118 118),(R Z7022 u70 70),(R (R (R Z1147 u70 70) u88 88) u118 118),(R (R (R Z1147 u70 70) u88 88) u118 118)⟩,Z2329,Z3591⟩,⟨⟨Z481,(R Z6017 u118 118),Z481,Z481⟩,⟨(R u27 Z1402 27),Z7315,(R u27 Z1402 27),(R u27 Z1402 27)⟩,(R Z2646 u119 119),Z3861⟩,⟨⟨Z676,Z6549,Z676,Z676⟩,⟨(R u91 Z1584 91),(R (R Z7794 u118 118) u119 119),(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u121 Z2974 121),(R Z4432 u100 100)⟩,⟨⟨Z905,(R Z6836 u118 118),Z905,Z905⟩,(R u121 Z2093 121),(R u128 (R Z3313 u112 112) 128),Z5070⟩⟩,⟨⟨⟨Z150,Z5409,Z150,Z150⟩,⟨(R (R u24 (R Z1227 u8 8) 24) u56 56),(R Z7065 u118 118),(R (R u24 (R Z1227 u8 8) 24) u56 56),(R (R u24 (R Z1227 u8 8) 24) u56 56)⟩,(R (R Z2379 u102 102) u112 112),Z3656⟩,⟨⟨Z505,(R Z6080 u70 70),Z505,Z505⟩,⟨(R u85 Z1481 85),(R Z7389 u118 118),(R u85 Z1481 85),(R u85 Z1481 85)⟩,Z2700,Z4072⟩,⟨⟨Z703,(R Z6666 u119 119),Z703,Z703⟩,(R u37 (R u1 Z1678 1) 37),(R u121 (R u91 Z3041 91) 121),(R (R Z4561 u100 100) u112 112)⟩,⟨⟨Z930,(R Z6884 u70 70),Z930,Z930⟩,(R u108 Z2147 108),Z3378,(R Z5095 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5120 u112 112),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z935,(R Z6892 u70 70),Z935,Z935⟩,(R u108 Z2157 108),Z3386⟩,⟨⟨Z165,(R Z5474 u112 112),Z165,Z165⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z7092 u118 118),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,Z2389,Z3668⟩,⟨⟨Z510,(R (R Z6096 u70 70) u119 119),Z510,Z510⟩,⟨Z1500,(R Z7519 u118 118),Z1500,Z1500⟩,(R u101 (R u85 Z2746 85) 101),Z4112⟩,⟨⟨(R (R Z719 u70 70) u80 80),(R (R Z6701 u118 118) u119 119),(R (R Z719 u70 70) u80 80),(R (R Z719 u70 70) u80 80)⟩,Z1712,(R u128 (R u108 Z3097 108) 128),(R Z4572 u100 100)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z5175 u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u52 (R u24 Z1007 24) 52),(R Z6923 u70 70),(R u52 (R u24 Z1007 24) 52),(R u52 (R u24 Z1007 24) 52)⟩,(R u108 Z2252 108),Z3470⟩,⟨⟨(R Z272 u38 38),(R Z5633 u112 112),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1354,(R Z7161 u119 119),Z1354,Z1354⟩,(R u121 Z2519 121),Z3756⟩,⟨⟨(R u16 Z582 16),(R Z6222 u118 118),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1529,Z7692,Z1529,Z1529⟩,(R u57 Z2915 57),Z4224⟩,⟨⟨(R Z773 u80 80),(R Z6745 u118 118),(R Z773 u80 80),(R Z773 u80 80)⟩,(R (R Z1813 u100 100) u103 103),Z3166,(R Z4672 u112 112)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5292 u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u85 (R Z1094 u69 69) 85),(R (R Z6989 u70 70) u118 118),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,(R u37 Z2296 37),Z3563⟩,⟨⟨(R u65 Z434 65),(R Z5953 u70 70),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u91 Z1388 91),Z7251,(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R (R Z2590 u116 116) u118 118),Z3825⟩,⟨⟨Z663,Z6514,Z663,Z663⟩,⟨Z1551,(R Z7739 u119 119),Z1551,Z1551⟩,(R u121 Z2943 121),(R Z4332 u100 100)⟩,⟨⟨(R u16 (R Z803 u8 8) 16),(R Z6777 u119 119),(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103),(R Z3233 u64 64),Z4940⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5375 u100 100) u112 112),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1174 u21 21),(R (R (R Z7034 u70 70) u118 118) u119 119),(R Z1174 u21 21),(R Z1174 u21 21)⟩,Z2342,Z3620⟩,⟨⟨Z489,(R Z6022 u119 119),Z489,Z489⟩,⟨(R u91 Z1423 91),Z7348,(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R u52 Z2656 52),Z3874⟩,⟨⟨Z681,(R Z6560 u118 118),Z681,Z681⟩,(R u91 Z1596 91),(R u121 Z2980 121),(R Z4476 u100 100)⟩,⟨⟨Z910,(R Z6845 u118 118),Z910,Z910⟩,Z2122,Z3339,Z5077⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z5138 u100 100),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u91 Z970 91),(R (R Z6899 u70 70) u119 119),(R u91 Z970 91),(R u91 Z970 91)⟩,Z2163,Z3413⟩,⟨⟨Z175,(R Z5491 u112 112),Z175,Z175⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z7125 u118 118),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,Z2403,Z3713⟩,⟨⟨(R u27 Z531 27),Z6131,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1507,(R Z7528 u118 118),Z1507,Z1507⟩,(R (R Z2777 u38 38) u56 56),Z4140⟩,⟨⟨(R u16 Z725 16),(R Z6714 u70 70),(R u16 Z725 16),(R u16 Z725 16)⟩,(R Z1735 u38 38),(R u57 Z3112 57),(R Z4596 u112 112)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5184,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1036 u88 88),(R (R Z6930 u70 70) u119 119),(R Z1036 u88 88),(R Z1036 u88 88)⟩,(R (R u108 (R Z2270 u100 100) 108) u112 112),Z3489⟩,⟨⟨(R Z324 u8 8),(R (R Z5769 u100 100) u112 112),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1358,Z7177,Z1358,Z1358⟩,Z2541,Z3799⟩,⟨⟨(R u108 Z607 108),(R Z6228 u119 119),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1534,Z7700,Z1534,Z1534⟩,(R u121 Z2930 121),Z4252⟩,⟨⟨(R u16 Z780 16),Z6753,(R u16 Z780 16),(R u16 Z780 16)⟩,Z1822,(R Z3181 u64 64),Z4692⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5321,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u24 Z1108 24),(R Z6996 u70 70),(R u24 Z1108 24),(R u24 Z1108 24)⟩,(R u101 Z2311 101),Z3569⟩,⟨⟨(R u65 Z450 65),Z5958,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1392 91),(R Z7262 u118 118),(R u91 Z1392 91),(R u91 Z1392 91)⟩,(R u52 Z2600 52),Z3837⟩,⟨⟨(R Z669 u69 69),(R Z6525 u119 119),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u27 Z1559 27),(R Z7760 u118 118),(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R u57 Z2950 57),Z4352⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z6800,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,(R u37 Z1972 37),(R Z3263 u119 119),(R Z5005 u112 112)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5385,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u24 Z1202 24),Z7048,(R u24 Z1202 24),(R u24 Z1202 24)⟩,(R Z2351 u38 38),Z3637⟩,⟨⟨Z497,(R Z6036 u70 70),Z497,Z497⟩,⟨(R u91 Z1428 91),Z7357,(R u91 Z1428 91),(R u91 Z1428 91)⟩,(R u52 Z2663 52),Z3880⟩,⟨⟨(R u16 Z685 16),(R Z6592 u118 118),(R u16 Z685 16),(R u16 Z685 16)⟩,(R u24 (R u16 Z1623 16) 24),(R u57 (R u27 Z3003 27) 57),(R Z4516 u100 100)⟩,⟨⟨Z920,(R Z6853 u118 118),Z920,Z920⟩,Z2135,Z3353,Z5082⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5146,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u91 Z980 91),(R Z6907 u70 70),(R u91 Z980 91),(R u91 Z980 91)⟩,(R Z2193 u44 44),Z3432⟩,⟨⟨(R u72 Z184 72),(R Z5514 u112 112),(R u72 Z184 72),(R u72 Z184 72)⟩,⟨Z1330,Z7132,Z1330,Z1330⟩,Z2427,Z3722⟩,⟨⟨(R u91 Z550 91),(R Z6157 u118 118),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1518,Z7552,Z1518,Z1518⟩,Z2824,Z4156⟩,⟨⟨(R u16 Z733 16),(R Z6721 u70 70),(R u16 Z733 16),(R u16 Z733 16)⟩,(R (R Z1761 u100 100) u102 102),(R u121 Z3138 121),Z4620⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5202,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1041 u88 88) u116 116),(R Z6953 u70 70),(R (R Z1041 u88 88) u116 116),(R (R Z1041 u88 88) u116 116)⟩,Z2276,Z3539⟩,⟨⟨(R (R Z352 u69 69) u103 103),(R Z5796 u112 112),(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨(R u91 Z1379 91),(R Z7186 u119 119),(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R u52 Z2553 52),Z3814⟩,⟨⟨Z640,Z6362,Z640,Z640⟩,⟨Z1539,(R Z7720 u118 118),Z1539,Z1539⟩,(R u121 Z2934 121),(R Z4288 u112 112)⟩,⟨⟨(R u16 Z787 16),(R Z6761 u118 118),(R u16 Z787 16),(R u16 Z787 16)⟩,(R u37 Z1879 37),Z3194,Z4724⟩⟩,⟨⟨⟨(R Z87 u70 70),(R Z5330 u100 100),(R Z87 u70 70),(R Z87 u70 70)⟩,⟨Z1114,(R Z7004 u70 70),Z1114,Z1114⟩,(R u101 Z2320 101),Z3575⟩,⟨⟨Z475,Z5992,Z475,Z475⟩,⟨(R u27 Z1398 27),(R Z7284 u118 118),(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R (R Z2642 u116 116) u119 119),Z3858⟩,⟨⟨(R u16 Z673 16),Z6536,(R u16 Z673 16),(R u16 Z673 16)⟩,⟨(R u27 Z1571 27),(R Z7785 u119 119),(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R u57 Z2955 57),Z4388⟩,⟨⟨Z883,Z6829,Z883,Z883⟩,(R u57 Z2067 57),(R u128 (R u120 Z3301 120) 128),Z5065⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5402 u112 112),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R u24 (R Z1224 u8 8) 24) u56 56),Z7057,(R (R u24 (R Z1224 u8 8) 24) u56 56),(R (R u24 (R Z1224 u8 8) 24) u56 56)⟩,Z2374,Z3644⟩,⟨⟨Z501,(R Z6063 u70 70),Z501,Z501⟩,⟨(R Z1469 u21 21),(R Z7368 u119 119),(R Z1469 u21 21),(R Z1469 u21 21)⟩,(R (R u52 Z2670 52) u56 56),Z3885⟩,⟨⟨Z689,(R Z6662 u118 118),Z689,Z689⟩,(R u37 (R u1 Z1666 1) 37),(R u121 (R u91 Z3029 91) 121),Z4544⟩,⟨⟨Z926,(R Z6875 u118 118),Z926,Z926⟩,(R Z2140 u44 44),Z3373,Z5087⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5159,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u24 Z995 24),(R (R Z6915 u70 70) u119 119),(R u24 Z995 24),(R u24 Z995 24)⟩,(R u108 Z2201 108),Z3446⟩,⟨⟨(R u37 (R u1 Z212 1) 37),(R Z5569 u112 112),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1347,(R Z7142 u118 118),Z1347,Z1347⟩,(R (R Z2433 u103 103) u112 112),Z3747⟩,⟨⟨Z565,(R Z6162 u119 119),Z565,Z565⟩,⟨Z1525,(R Z7559 u119 119),Z1525,Z1525⟩,(R Z2829 u56 56),Z4181⟩,⟨⟨Z765,(R (R Z6728 u70 70) u118 118),Z765,Z765⟩,Z1787,(R u121 Z3149 121),Z4648⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5241,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u85 (R Z1089 u69 69) 85),(R Z6982 u70 70),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,(R u37 Z2285 37),Z3547⟩,⟨⟨(R u1 Z408 1),(R Z5845 u112 112),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u91 Z1383 91),Z7242,(R u91 Z1383 91),(R u91 Z1383 91)⟩,Z2577,Z3820⟩,⟨⟨Z647,(R Z6391 u118 118),Z647,Z647⟩,⟨Z1545,(R (R Z7730 u118 118) u119 119),Z1545,Z1545⟩,(R u121 Z2938 121),Z4304⟩,⟨⟨(R u16 (R Z798 u8 8) 16),Z6769,(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,(R (R u37 Z1888 37) u38 38),Z3203,Z4910⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5345 u112 112),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1148,(R (R Z7024 u70 70) u118 118),Z1148,Z1148⟩,Z2330,Z3596⟩,⟨⟨Z482,(R Z6018 u118 118),Z482,Z482⟩,⟨(R u27 Z1403 27),(R Z7317 u118 118),(R u27 Z1403 27),(R u27 Z1403 27)⟩,(R u52 Z2649 52),Z3862⟩,⟨⟨Z677,Z6551,Z677,Z677⟩,⟨(R u91 Z1585 91),(R Z7834 u118 118),(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u121 Z2976 121),(R Z4444 u112 112)⟩,⟨⟨Z906,(R Z6837 u119 119),Z906,Z906⟩,(R u121 Z2100 121),Z3317,Z5072⟩⟩,⟨⟨⟨Z161,(R Z5424 u112 112),Z161,Z161⟩,⟨Z1254,(R Z7066 u119 119),Z1254,Z1254⟩,(R (R Z2381 u102 102) u112 112),Z3661⟩,⟨⟨Z506,(R (R Z6090 u70 70) u118 118),Z506,Z506⟩,⟨(R u85 Z1482 85),(R Z7390 u119 119),(R u85 Z1482 85),(R u85 Z1482 85)⟩,(R u37 Z2703 37),(R Z4084 u100 100)⟩,⟨⟨Z704,(R Z6668 u119 119),Z704,Z704⟩,(R u101 (R u65 Z1692 65) 101),Z3052,(R (R Z4563 u100 100) u112 112)⟩,⟨⟨Z931,(R Z6885 u70 70),Z931,Z931⟩,Z2152,Z3380,Z5100⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5125,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z936,(R Z6895 u70 70),Z936,Z936⟩,(R u108 Z2158 108),Z3388⟩,⟨⟨(R Z166 u8 8),Z5479,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z7118,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,Z2392,Z3670⟩,⟨⟨Z511,Z6114,Z511,Z511⟩,⟨Z1501,Z7522,Z1501,Z1501⟩,Z2771,Z4124⟩,⟨⟨(R (R Z721 u70 70) u80 80),(R (R Z6702 u118 118) u119 119),(R (R Z721 u70 70) u80 80),(R (R Z721 u70 70) u80 80)⟩,Z1726,Z3105,(R Z4580 u100 100)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z5177 u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u52 (R u24 Z1008 24) 52),(R Z6926 u70 70),(R u52 (R u24 Z1008 24) 52),(R u52 (R u24 Z1008 24) 52)⟩,(R u108 Z2253 108),Z3472⟩,⟨⟨Z300,(R Z5637 u112 112),Z300,Z300⟩,⟨Z1355,(R Z7164 u118 118),Z1355,Z1355⟩,(R u121 Z2525 121),Z3757⟩,⟨⟨(R Z589 u44 44),(R Z6224 u118 118),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1531,(R Z7694 u118 118),Z1531,Z1531⟩,(R u57 Z2924 57),(R Z4228 u112 112)⟩,⟨⟨(R Z774 u80 80),(R Z6746 u119 119),(R Z774 u80 80),(R Z774 u80 80)⟩,(R (R Z1814 u100 100) u103 103),Z3175,Z4676⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5295 u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1095,(R (R Z6990 u70 70) u119 119),Z1095,Z1095⟩,(R u101 Z2304 101),Z3564⟩,⟨⟨(R u65 Z437 65),(R Z5954 u70 70),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u91 Z1389 91),Z7252,(R u91 Z1389 91),(R u91 Z1389 91)⟩,(R Z2591 u116 116),Z3830⟩,⟨⟨(R Z665 u69 69),Z6516,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1552,Z7754,Z1552,Z1552⟩,(R u121 Z2945 121),Z4336⟩,⟨⟨Z830,Z6795,Z830,Z830⟩,(R u37 Z1969 37),(R Z3234 u64 64),Z4949⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5376 u100 100),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u85 Z1186 85),Z7043,(R u85 Z1186 85),(R u85 Z1186 85)⟩,Z2345,Z3632⟩,⟨⟨Z491,(R Z6024 u119 119),Z491,Z491⟩,⟨(R u91 Z1424 91),(R Z7350 u118 118),(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R u52 Z2657 52),Z3875⟩,⟨⟨(R u16 Z682 16),(R Z6561 u119 119),(R u16 Z682 16),(R u16 Z682 16)⟩,Z1606,(R u121 Z2981 121),Z4480⟩,⟨⟨Z911,(R Z6846 u119 119),Z911,Z911⟩,Z2124,Z3341,(R Z5078 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z5141 u112 112),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u91 Z971 91),(R Z6901 u70 70),(R u91 Z971 91),(R u91 Z971 91)⟩,Z2168,Z3415⟩,⟨⟨(R u72 Z178 72),(R Z5492 u112 112),(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1307,(R Z7126 u119 119),Z1307,Z1307⟩,Z2404,Z3716⟩,⟨⟨Z534,Z6132,Z534,Z534⟩,⟨Z1512,(R Z7529 u119 119),Z1512,Z1512⟩,(R Z2778 u38 38),Z4144⟩,⟨⟨(R u16 Z726 16),(R Z6715 u70 70),(R u16 Z726 16),(R u16 Z726 16)⟩,(R Z1737 u38 38),(R u57 Z3118 57),Z4600⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5190,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1037 u88 88) u116 116),(R Z6948 u70 70),(R (R Z1037 u88 88) u116 116),(R (R Z1037 u88 88) u116 116)⟩,(R (R u108 (R Z2271 u100 100) 108) u112 112),Z3491⟩,⟨⟨(R u72 Z331 72),(R Z5774 u100 100),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u27 Z1365 27),Z7178,(R u27 Z1365 27),(R u27 Z1365 27)⟩,(R u52 Z2542 52),Z3810⟩,⟨⟨(R Z612 u80 80),(R Z6285 u119 119),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1536,(R Z7702 u118 118),Z1536,Z1536⟩,(R u121 Z2931 121),Z4264⟩,⟨⟨(R u16 Z781 16),Z6754,(R u16 Z781 16),(R u16 Z781 16)⟩,(R u52 Z1828 52),(R Z3182 u64 64),Z4700⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5324,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u24 Z1109 24),(R (R Z6998 u70 70) u118 118),(R u24 Z1109 24),(R u24 Z1109 24)⟩,(R u101 Z2313 101),Z3570⟩,⟨⟨Z455,Z5962,Z455,Z455⟩,⟨(R u91 Z1393 91),(R Z7263 u119 119),(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R u52 Z2604 52),Z3839⟩,⟨⟨(R Z670 u69 69),(R Z6526 u119 119),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u27 Z1560 27),(R Z7761 u119 119),(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R u57 Z2951 57),Z4360⟩,⟨⟨(R u65 Z866 65),Z6801,(R u65 Z866 65),(R u65 Z866 65)⟩,(R u37 Z1973 37),(R u128 (R u120 Z3292 120) 128),Z5057⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5398 u112 112),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u24 Z1203 24),(R Z7050 u118 118),(R u24 Z1203 24),(R u24 Z1203 24)⟩,(R Z2353 u38 38),Z3639⟩,⟨⟨Z498,(R Z6046 u70 70),Z498,Z498⟩,⟨(R u91 Z1429 91),(R Z7359 u118 118),(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R u52 Z2667 52),Z3881⟩,⟨⟨(R u16 Z686 16),(R Z6593 u119 119),(R u16 Z686 16),(R u16 Z686 16)⟩,(R u128 Z1636 128),(R u57 (R u27 Z3012 27) 57),Z4520⟩,⟨⟨Z921,(R Z6854 u119 119),Z921,Z921⟩,Z2136,Z3357,Z5083⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5151 u100 100),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u91 Z982 91),(R Z6908 u70 70),(R u91 Z982 91),(R u91 Z982 91)⟩,(R Z2195 u44 44),Z3441⟩,⟨⟨(R Z191 u100 100),(R Z5535 u112 112),(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z1331,(R Z7134 u118 118),Z1331,Z1331⟩,(R (R Z2429 u103 103) u112 112),Z3742⟩,⟨⟨(R u91 Z554 91),(R Z6158 u118 118),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1519,(R Z7554 u118 118),Z1519,Z1519⟩,Z2825,(R Z4164 u112 112)⟩,⟨⟨(R u16 Z734 16),(R Z6722 u70 70),(R u16 Z734 16),(R u16 Z734 16)⟩,(R Z1762 u100 100),(R u121 Z3142 121),(R Z4624 u112 112)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5216,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u85 Z1070 85),(R Z6954 u70 70),(R u85 Z1070 85),(R u85 Z1070 85)⟩,(R u37 Z2278 37),Z3540⟩,⟨⟨(R u104 (R u72 Z386 72) 104),Z5805,(R u104 (R u72 Z386 72) 104),(R u104 (R u72 Z386 72) 104)⟩,⟨(R u91 Z1380 91),Z7205,(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R u52 Z2554 52),Z3816⟩,⟨⟨Z642,Z6366,Z642,Z642⟩,⟨Z1540,(R Z7721 u119 119),Z1540,Z1540⟩,(R u121 Z2935 121),Z4292⟩,⟨⟨(R u16 Z789 16),(R Z6762 u119 119),(R u16 Z789 16),(R u16 Z789 16)⟩,(R u37 Z1880 37),(R u128 Z3196 128),Z4904⟩⟩,⟨⟨⟨Z88,(R Z5333 u112 112),Z88,Z88⟩,⟨Z1115,(R (R Z7006 u70 70) u118 118),Z1115,Z1115⟩,(R u101 Z2322 101),Z3578⟩,⟨⟨Z478,Z5994,Z478,Z478⟩,⟨(R u27 Z1400 27),(R Z7285 u119 119),(R u27 Z1400 27),(R u27 Z1400 27)⟩,(R Z2644 u116 116),Z3859⟩,⟨⟨(R u16 Z674 16),Z6545,(R u16 Z674 16),(R u16 Z674 16)⟩,⟨(R u27 Z1572 27),(R Z7788 u118 118),(R u27 Z1572 27),(R u27 Z1572 27)⟩,(R u57 Z2956 57),Z4400⟩,⟨⟨Z898,Z6833,Z898,Z898⟩,(R u57 Z2074 57),(R u128 (R u120 Z3305 120) 128),(R Z5066 u112 112)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5403,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R u24 (R Z1225 u8 8) 24) u56 56),Z7058,(R (R u24 (R Z1225 u8 8) 24) u56 56),(R (R u24 (R Z1225 u8 8) 24) u56 56)⟩,(R (R Z2376 u102 102) u112 112),Z3645⟩,⟨⟨Z503,(R Z6066 u70 70),Z503,Z503⟩,⟨Z1470,(R Z7385 u118 118),Z1470,Z1470⟩,(R (R u52 Z2672 52) u56 56),Z3886⟩,⟨⟨Z690,(R Z6664 u118 118),Z690,Z690⟩,(R u37 (R u1 Z1672 1) 37),(R u121 (R u91 Z3038 91) 121),(R Z4556 u100 100)⟩,⟨⟨Z927,(R Z6876 u119 119),Z927,Z927⟩,(R u108 Z2144 108),Z3375,Z5091⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5165 u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u24 Z1001 24),(R Z6918 u70 70),(R u24 Z1001 24),(R u24 Z1001 24)⟩,(R u108 Z2203 108),Z3447⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z5602,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1350,(R Z7143 u119 119),Z1350,Z1350⟩,(R u16 Z2439 16),Z3749⟩,⟨⟨(R u16 Z566 16),Z6193,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨Z1526,(R (R Z7564 u118 118) u119 119),Z1526,Z1526⟩,(R Z2830 u56 56),Z4184⟩,⟨⟨Z766,(R (R Z6729 u70 70) u119 119),Z766,Z766⟩,Z1788,(R u121 Z3150 121),(R Z4652 u112 112)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5258 u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u85 (R Z1091 u69 69) 85),(R Z6983 u70 70),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,(R u37 Z2290 37),Z3548⟩,⟨⟨(R u1 Z411 1),(R Z5846 u112 112),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u91 Z1384 91),Z7243,(R u91 Z1384 91),(R u91 Z1384 91)⟩,Z2587,Z3821⟩,⟨⟨Z651,(R Z6392 u118 118),Z651,Z651⟩,⟨Z1547,Z7735,Z1547,Z1547⟩,(R u121 Z2939 121),Z4308⟩,⟨⟨(R u16 (R Z799 u8 8) 16),Z6773,(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,(R u101 Z1898 101),(R Z3209 u118 118),(R Z4914 u112 112)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5356 u112 112),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u24 Z1155 24),(R (R Z7025 u70 70) u119 119),(R u24 Z1155 24),(R u24 Z1155 24)⟩,Z2332,Z3602⟩,⟨⟨Z484,(R Z6019 u118 118),Z484,Z484⟩,⟨(R u27 Z1404 27),(R Z7318 u119 119),(R u27 Z1404 27),(R u27 Z1404 27)⟩,(R u52 Z2650 52),Z3866⟩,⟨⟨Z678,(R Z6557 u118 118),Z678,Z678⟩,⟨(R u91 Z1590 91),(R Z7835 u119 119),(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u121 Z2977 121),Z4448⟩,⟨⟨Z907,Z6839,Z907,Z907⟩,(R u121 Z2106 121),Z3321,Z5073⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z5436 u112 112),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z7085,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,Z2382,Z3663⟩,⟨⟨Z507,(R (R Z6092 u70 70) u118 118),Z507,Z507⟩,⟨Z1483,(R (R Z7395 u118 118) u119 119),Z1483,Z1483⟩,(R u37 Z2712 37),Z4088⟩,⟨⟨Z707,(R Z6682 u119 119),Z707,Z707⟩,(R u101 (R u65 Z1698 65) 101),(R (R Z3075 u44 44) u64 64),(R (R Z4564 u100 100) u112 112)⟩,⟨⟨Z932,(R Z6887 u70 70),Z932,Z932⟩,(R u108 Z2154 108),Z3382,(R Z5108 u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20350 ok20350)
