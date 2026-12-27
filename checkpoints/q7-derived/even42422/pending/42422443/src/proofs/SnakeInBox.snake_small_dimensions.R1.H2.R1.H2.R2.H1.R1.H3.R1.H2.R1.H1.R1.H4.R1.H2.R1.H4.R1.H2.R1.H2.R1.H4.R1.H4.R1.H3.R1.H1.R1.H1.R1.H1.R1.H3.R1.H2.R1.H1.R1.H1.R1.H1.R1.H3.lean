import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s20519 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 139654889193596) (lf 57349) (lf 57349)) (node (lf 97318121824393) (lf 87971265249306) (lf 97318121824393) (lf 97318121824393)) (lf 16376307922) (lf 70927023841393)) (node (node (lf 1171471) (lf 7822257249148155150376) (lf 1171471) (lf 1171471)) (node (lf 62126769446957) (lf 8781641061171104284708) (lf 62126769446957) (lf 62126769446957)) (lf 70925010329681) (lf 3293473)) (node (node (lf 1946378253) (lf 1135043458961997944) (lf 1946378253) (lf 1946378253)) (node (lf 68723570860061) (lf 140751448047696) (lf 68723570860061) (lf 68723570860061)) (lf 136904835915945) (lf 3162479)) (node (node (lf 10625756967207516225560) (lf 6936669403027247153164) (lf 10625756967207516225560) (lf 10625756967207516225560)) (lf 9445602264933595545760) (lf 2056403) (lf 136350046027806))) (node (node (node (lf 872488965) (lf 8265096191712208519192) (lf 872488965) (lf 872488965)) (node (lf 8560118009301034123400) (lf 129752707727386) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 6510272537) (lf 70926620958785)) (node (node (lf 3557007385) (lf 6862999537914772619308) (lf 3557007385) (lf 3557007385)) (node (lf 11363716799950966136868) (lf 1622086) (lf 11363716799950966136868) (lf 11363716799950966136868)) (lf 141302345490593) (lf 3522871)) (node (node (lf 103914654638235) (lf 9150593984532266614870) (lf 103914654638235) (lf 103914654638235)) (node (lf 139101174472877) (lf 8707863110767084290118) (lf 139101174472877) (lf 139101174472877)) (lf 13429734148749317144620) (lf 3391869)) (node (node (lf 1008911880453062808) (lf 108861046964236) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 126457260597382) (lf 16443416757) (lf 138550008840236))) (node (node (node (lf 9597689991) (lf 6862999529118679597084) (lf 9597689991) (lf 9597689991)) (node (lf 103915728511117) (lf 127554087092256) (lf 103915728511117) (lf 103915728511117)) (lf 68725987057693) (lf 3227913)) (node (node (lf 14429708439) (lf 1144008871808729132) (lf 14429708439) (lf 14429708439)) (node (lf 8120639541) (lf 140752387571806) (lf 8120639541) (lf 8120639541)) (lf 1099008066820260004) (lf 3195211)) (node (node (lf 34636831121423) (lf 76974940848136) (lf 34636831121423) (lf 34636831121423)) (lf 12953575583) (lf 110621361578709332299202606) (lf 1116978477548462108)) (node (node (lf 125906229436549) (lf 129751768203276) (lf 125906229436549) (lf 125906229436549)) (lf 12175328519692063621130) (lf 17114816699) (lf 138551351017536))) (node (node (node (lf 110512261111941) (lf 9150620974244193681436) (lf 110512261111941) (lf 110512261111941)) (node (lf 131404458762415) (lf 96768029491236) (lf 131404458762415) (lf 131404458762415)) (lf 105785658228184424395685918) (lf 3178773)) (node (node (lf 32437673631771) (lf 1116998268758130752) (lf 32437673631771) (lf 32437673631771)) (node (lf 9150449853405299277976) (lf 122058407919676) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 1908841) (lf 3293533)) (node (node (lf 122606218043535) (lf 103363220307976) (lf 122606218043535) (lf 122606218043535)) (lf 96718788228420168508112928) (lf 70926084186217) (lf 136349643374616)) (node (node (lf 15503581351) (lf 103363622961166) (lf 15503581351) (lf 15503581351)) (lf 7449731087) (lf 9445872510601273245884) (lf 136353804124246)))) (node (node (node (node (lf 90119) (lf 7895963151853741735960) (lf 90119) (lf 90119)) (node (lf 97318121808009) (lf 1261594) (lf 97318121808009) (lf 97318121808009)) (lf 6376054855) (lf 70927023808609)) (node (node (lf 81605370723245044522893318) (lf 7896161319033439420456) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 11216124835161333678124) (lf 103365904662576) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 6510321697) (lf 3359023)) (node (node (lf 51131384569883) (lf 9150548947436481200212) (lf 51131384569883) (lf 51131384569883)) (node (lf 35738221912093) (lf 130856648556636) (lf 35738221912093) (lf 35738221912093)) (lf 1117020816129196200) (lf 3309935)) (node (node (lf 123705863954589) (lf 87970325725196) (lf 123705863954589) (lf 123705863954589)) (lf 581699) (lf 8389599349) (lf 125355600674856))) (node (node (node (lf 2483134469) (lf 1008889886931681304) (lf 2483134469) (lf 2483134469)) (node (lf 26941055082509) (lf 90170691190816) (lf 26941055082509) (lf 26941055082509)) (lf 8120868889) (lf 141304359002337)) (node (node (lf 10182981059645553180690) (lf 9297996777246626889772) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 134152768102564) (lf 1900648) (lf 134152768102564) (lf 134152768102564)) (lf 1013431976714698912) (lf 3350935)) (node (node (lf 103914654638221) (lf 1135030259722092640) (lf 103914654638221) (lf 103914654638221)) (node (lf 9298023808194401697964) (lf 9445732879214366670928) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 138554371768492) (lf 3383707)) (node (node (lf 1351717) (lf 96766418878476) (lf 1351717) (lf 1351717)) (lf 128106595147913) (lf 141303956185273) (lf 11677859886))) (node (node (node (lf 10134610055) (lf 9371756723147742019612) (lf 10134610055) (lf 10134610055)) (node (lf 1062952877965025444) (lf 8191345248612301635616) (lf 1062952877965025444) (lf 1062952877965025444)) (lf 12839492374438441861148) (lf 3178765)) (node (node (lf 270361) (lf 954873085050912832) (lf 270361) (lf 270361)) (node (lf 8120639513) (lf 114361021104176) (lf 8120639513) (lf 8120639513)) (lf 57731273252903) (lf 3178833)) (node (node (lf 88521357615255) (lf 8707556831907562078216) (lf 88521357615255) (lf 88521357615255)) (lf 12819226783) (lf 17047609518) (lf 138546787516483)) (node (node (lf 8412526037914533249156) (lf 8707854071681992327180) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1941725) (lf 70926889492541) (lf 15302459492))) (node (node (node (lf 900812293645844612) (lf 9298275991627431346204) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 855780697969049742) (lf 8781442902787499622436) (lf 855780697969049742) (lf 855780697969049742)) (lf 139653010940118) (lf 3326229)) (node (node (lf 102815008792731) (lf 1026937276695609428) (lf 102815008792731) (lf 102815008792731)) (node (lf 138001394393243) (lf 8560280145480326545468) (lf 138001394393243) (lf 138001394393243)) (lf 66528037642343) (lf 3277151)) (node (node (lf 8191210140627843104918) (lf 127552476479496) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 141300197744801) (lf 70926084186161) (lf 105563585773596)) (node (node (lf 22542605918217) (lf 96766553096206) (lf 22542605918217) (lf 22542605918217)) (lf 184725470322766) (lf 14093889002893577273406) (lf 138553498501216)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8264916047727113371672) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 128104447385737) (lf 96767358402586) (lf 128104447385737) (lf 128104447385737)) (lf 122060220809414) (lf 70926889590897)) (node (node (lf 11678113926) (lf 9150548923247225389096) (lf 11678113926) (lf 11678113926)) (node (lf 106114751783081) (lf 129754184122416) (lf 106114751783081) (lf 106114751783081)) (lf 8657838161) (lf 3178801)) (node (node (lf 33537319477261) (lf 9371954912317672259668) (lf 33537319477261) (lf 33537319477261)) (node (lf 106115557187741) (lf 130856782774366) (lf 106115557187741) (lf 106115557187741)) (lf 1941613) (lf 3539315)) (node (node (lf 106113677893785) (lf 9445453618654073847820) (lf 106113677893785) (lf 106113677893785)) (lf 12027736550504854511682) (lf 8389566517) (lf 98967589650476))) (node (node (node (lf 11074117765) (lf 8412471988117571960860) (lf 11074117765) (lf 11074117765)) (node (lf 59926672416781) (lf 129753110380576) (lf 59926672416781) (lf 59926672416781)) (lf 1549304248956256280) (lf 1157564759124213952)) (node (node (lf 5838725143) (lf 954873083708735532) (lf 5838725143) (lf 5838725143)) (node (lf 1564857) (lf 120960238452816) (lf 1564857) (lf 1564857)) (lf 15504023779) (lf 3547567)) (node (node (lf 8117414157133615939724) (lf 1035953266137808996) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 8523358271) (lf 9445795942803289505896) (lf 8523358271) (lf 8523358271)) (lf 62129856897071) (lf 14362001475)) (node (node (lf 95119098552483) (lf 8117414146134136815628) (lf 95119098552483) (lf 95119098552483)) (lf 1044949476249747592) (lf 136905574121656) (lf 123157785346106))) (node (node (node (lf 1122313) (lf 8265096193911231774748) (lf 1122313) (lf 1122313)) (node (lf 1433647) (lf 1343524) (lf 1433647) (lf 1433647)) (lf 1135030266232471708) (lf 3293453)) (node (node (lf 88520954929289) (lf 954868681635692608) (lf 88520954929289) (lf 88520954929289)) (node (lf 12416622745) (lf 129754184122416) (lf 12416622745) (lf 12416622745)) (lf 131407277777095) (lf 3293521)) (node (node (lf 122606352326807) (lf 90169080578056) (lf 122606352326807) (lf 122606352326807)) (lf 35738222010401) (lf 70926084202605) (lf 92369177608216)) (node (node (lf 6912598055) (lf 84671925010446) (lf 6912598055) (lf 6912598055)) (lf 6376005711) (lf 114852675792889672658288700) (lf 123159530176596))) (node (node (node (lf 122891) (lf 900814494077648926) (lf 122891) (lf 122891)) (node (lf 8781505959783715618958) (lf 114360215797796) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 1843297) (lf 3277083)) (node (node (lf 102265185861787) (lf 1135024767264325718) (lf 102265185861787) (lf 102265185861787)) (node (lf 35738222026805) (lf 122059079008326) (lf 35738222026805) (lf 35738222026805)) (lf 62129454227497) (lf 3457383)) (node (node (lf 1318945) (lf 8560280116893024223240) (lf 1318945) (lf 1318945)) (lf 141300197728433) (lf 62129454063665) (lf 125354795368476)) (node (node (lf 31338833158153) (lf 120955809267726) (lf 31338833158153) (lf 31338833158153)) (lf 15101206729) (lf 140203773386943) (lf 136354743648356)))) (node (node (node (node (lf 1204359) (lf 1026930676404617240) (lf 1204359) (lf 1204359)) (node (lf 128105521160329) (lf 108861986488346) (lf 128105521160329) (lf 128105521160329)) (lf 6510272597) (lf 70926889525313)) (node (node (lf 221203) (lf 9150611973642008690728) (lf 221203) (lf 221203)) (node (lf 105564995961004) (lf 120958896275516) (lf 105564995961004) (lf 105564995961004)) (lf 141302345490653) (lf 3391797)) (node (node (lf 6241361933) (lf 1135023662652325972) (lf 6241361933) (lf 6241361933)) (node (lf 106115557138605) (lf 130857722298476) (lf 106115557138605) (lf 106115557138605)) (lf 68727060930661) (lf 3449251)) (node (node (lf 864779649745649816) (lf 8117306059743079727116) (lf 864779649745649816) (lf 864779649745649816)) (lf 98531217821735768159698950) (lf 16712114357) (lf 123156845821996))) (node (node (node (lf 4764803079) (lf 6862963500321660567580) (lf 4764803079) (lf 4764803079)) (node (lf 59927477723149) (lf 108862389141536) (lf 59927477723149) (lf 59927477723149)) (lf 1810525) (lf 3318163)) (node (node (lf 14429659287) (lf 8412670155297269645356) (lf 14429659287) (lf 14429659287)) (node (lf 1564823) (lf 127558113624156) (lf 1564823) (lf 1564823)) (lf 130307766132901) (lf 3260743)) (node (node (lf 18144022454287) (lf 1135043453861691504) (lf 18144022454287) (lf 18144022454287)) (lf 8523341871) (lf 69826438291503) (lf 917571)) (node (node (lf 95119098552453) (lf 114358605185036) (lf 95119098552453) (lf 95119098552453)) (lf 745551) (lf 8523833435) (lf 117660629778496))) (node (node (node (lf 92919001325703) (lf 9298167905236374257692) (lf 92919001325703) (lf 92919001325703)) (node (lf 11142328850567662002214) (lf 127554355527716) (lf 11142328850567662002214) (lf 11142328850567662002214)) (lf 69825364451359) (lf 3244303)) (node (node (lf 101165338640520) (lf 1008911877164236864) (lf 101165338640520) (lf 101165338640520)) (node (lf 16711688377) (lf 8781641067768174051376) (lf 16711688377) (lf 16711688377)) (lf 1071984270166999206) (lf 3178845)) (node (node (lf 87421577519247) (lf 120955406614536) (lf 87421577519247) (lf 87421577519247)) (lf 70922862469153) (lf 62129856913489) (lf 116558433779736)) (node (node (lf 15503532199) (lf 90169483231246) (lf 15503532199) (lf 15503532199)) (lf 7449731143) (lf 141304224522429) (lf 138552693194836))) (node (node (node (lf 1206988890263601156) (lf 7896161313535881281566) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 35737416622125) (lf 129753378816036) (lf 35737416622125) (lf 35737416622125)) (lf 53332690051105) (lf 3178785)) (node (node (lf 2214830107) (lf 126457259884646) (lf 2214830107) (lf 2214830107)) (node (lf 33539064504365) (lf 140750776959046) (lf 33539064504365) (lf 33539064504365)) (lf 13282196226605860028456) (lf 3195245)) (node (node (lf 35736342732825) (lf 8781713103371979554824) (lf 35736342732825) (lf 35736342732825)) (lf 141300197695649) (lf 2056437) (lf 139648446742556)) (node (node (lf 89464347826477860678582308) (lf 130851414065166) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 14430134419) (lf 1153061708313116862) (lf 16912449648))))) (node (node (node (node (node (lf 155653) (lf 7822122132363240767512) (lf 155653) (lf 155653)) (node (lf 128104984289447) (lf 87971265249306) (lf 128104984289447) (lf 128104984289447)) (lf 134155184283858) (lf 70927023841377)) (node (node (lf 9961593097067773902854) (lf 1026930677478359080) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 62126769446953) (lf 8707863092075386617892) (lf 62126769446953) (lf 62126769446953)) (lf 53332689952801) (lf 3326241)) (node (node (lf 4093878299) (lf 1144050658216755320) (lf 4093878299) (lf 4093878299)) (node (lf 35738221977645) (lf 122060555403356) (lf 35738221977645) (lf 35738221977645)) (lf 136904835899593) (lf 3211631)) (node (node (lf 10625756967207516209176) (lf 84671790792716) (lf 10625756967207516209176) (lf 10625756967207516209176)) (lf 9445602264933595480224) (lf 1859795) (lf 94569274638376))) (node (node (node (lf 73733) (lf 9150539907251877609496) (lf 73733) (lf 73733)) (node (lf 8560118009301034107016) (lf 130852219371546) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 8120885273) (lf 70926084087873)) (node (node (lf 5704687641) (lf 7084360466799689891884) (lf 5704687641) (lf 5704687641)) (node (lf 103916265447589) (lf 1704016) (lf 103916265447589) (lf 103916265447589)) (lf 141302345474209) (lf 3309881)) (node (node (lf 121506840682651) (lf 9150611998930776129622) (lf 121506840682651) (lf 121506840682651)) (node (lf 103915996946589) (lf 9445777909713082318918) (lf 103915996946589) (lf 103915996946589)) (lf 13429788193594314407980) (lf 3416479)) (node (node (lf 11208532131) (lf 120955675049996) (lf 11208532131) (lf 11208532131)) (lf 126458200121478) (lf 8658034793) (lf 139649520484396))) (node (node (node (lf 10134560903) (lf 7084360458003596869660) (lf 10134560903) (lf 10134560903)) (node (lf 130304812916909) (lf 129753110380576) (lf 130304812916909) (lf 130304812916909)) (lf 68725718556701) (lf 3260681)) (node (node (lf 1253401) (lf 7084387492795500675124) (lf 1253401) (lf 1253401)) (node (lf 4362543145) (lf 103365904662576) (lf 4362543145) (lf 4362543145)) (lf 1099008067021611172) (lf 3244363)) (node (node (lf 52229017165839) (lf 78074452492296) (lf 52229017165839) (lf 52229017165839)) (lf 17114341567) (lf 140203773452463) (lf 1008922871206674499)) (node (node (lf 6641602578041397330052) (lf 130851279847436) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1810641) (lf 2072701) (lf 139650862661696))) (node (node (node (lf 110512261243017) (lf 1116978477548830748) (lf 110512261243017) (lf 110512261243017)) (node (lf 131403519221903) (lf 8117360116132747804708) (lf 131403519221903) (lf 131403519221903)) (lf 140202833862871) (lf 3195157)) (node (node (lf 85232590831888008332066826) (lf 1135012667536048192) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1414197357364871227) (lf 127555966140476) (lf 1414197357364871227) (lf 1414197357364871227)) (lf 62129454243941) (lf 3342685)) (node (node (lf 122608365592719) (lf 108860778528776) (lf 122608365592719) (lf 122608365592719)) (lf 106115691421857) (lf 62129722695761) (lf 92369446043676)) (node (node (lf 15503515783) (lf 1163278) (lf 15503515783) (lf 15503515783)) (lf 1712209) (lf 2089087) (lf 125359358771296)))) (node (node (node (node (lf 155655) (lf 8264898033328603856920) (lf 155655) (lf 155655)) (node (lf 128104984289445) (lf 120956614574106) (lf 128104984289445) (lf 128104984289445)) (lf 5839052823) (lf 70927023808577)) (node (node (lf 96217938911367) (lf 8265096200508301541416) (lf 96217938911367) (lf 96217938911367)) (node (lf 11216124835161333661736) (lf 1441840) (lf 11216124835161333661736) (lf 11216124835161333661736)) (lf 70925010313297) (lf 3440943)) (node (node (lf 2214830093) (lf 8412724220483030745172) (lf 2214830093) (lf 2214830093)) (node (lf 33538661785629) (lf 140752253354076) (lf 33538661785629) (lf 33538661785629)) (lf 1117020815994978472) (lf 3342703)) (node (node (lf 106113677910169) (lf 6936696424625011425292) (lf 106113677910169) (lf 106113677910169)) (lf 680003) (lf 8121131109) (lf 126455112319016))) (node (node (node (lf 303109) (lf 9150593950447406153752) (lf 303109) (lf 303109)) (node (lf 59926672416805) (lf 96767761055776) (lf 59926672416805) (lf 59926672416805)) (lf 8120967193) (lf 141304358969537)) (node (node (lf 10182981059645553131524) (lf 864785693971841068) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 134153036538020) (lf 1933420) (lf 134153036538020) (lf 134153036538020)) (lf 1153045214564941984) (lf 3375425)) (node (node (lf 121508719763613) (lf 1144037459111051360) (lf 121508719763613) (lf 121508719763613)) (node (lf 9298023808194401697948) (lf 9445732885811436437596) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 1957999) (lf 3441023)) (node (node (lf 29140078338083) (lf 8117360102938608271372) (lf 29140078338083) (lf 29140078338083)) (lf 128107132035209) (lf 140754200461544) (lf 116560312827956))) (node (node (node (lf 11208351879) (lf 7084387479601361141788) (lf 11208351879) (lf 11208351879)) (node (lf 1062946280693858444) (lf 8707854082677108604960) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 12839492372788973043740) (lf 3195149)) (node (node (lf 204809) (lf 109964048597056) (lf 204809) (lf 204809)) (node (lf 94300641436780481642561560) (lf 120958090969136) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (lf 13208364209916567371814) (lf 3211601)) (node (node (lf 88521357615247) (lf 8781343808202534502408) (lf 88521357615247) (lf 88521357615247)) (lf 17114325167) (lf 139654017630382) (lf 1135043453861691459)) (node (node (lf 8412526040113757855876) (lf 8781641047976964751372) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 1810573) (lf 70926889361469) (lf 1638512))) (node (node (node (lf 900812294652502150) (lf 7822176178857304195102) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 1071961176731410598) (lf 103365099356196) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 123160269340830) (lf 3162395)) (node (node (lf 102814874558611) (lf 116561655234644) (lf 102814874558611) (lf 102814874558611)) (node (lf 137451705696443) (lf 8781641074365243818044) (lf 137451705696443) (lf 137451705696443)) (lf 62129454243881) (lf 3318163)) (node (node (lf 8191210140627843104910) (lf 129751499767816) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 106115557171377) (lf 62129722499121) (lf 13423050780)) (node (node (lf 57727112241161) (lf 103363622961166) (lf 57727112241161) (lf 57727112241161)) (lf 1513271053890756686) (lf 141304358887647) (lf 139653010145376)))) (node (node (node (node (lf 1106053) (lf 9150359763266782461976) (lf 1106053) (lf 1106053)) (node (lf 101716705222793) (lf 8117360110635189665818) (lf 101716705222793) (lf 101716705222793)) (lf 122060220809366) (lf 70926889590881)) (node (node (lf 11678236815) (lf 9150593959243499175976) (lf 11678236815) (lf 11678236815)) (node (lf 864788446912544936) (lf 140749300564016) (lf 864788446912544936) (lf 864788446912544936)) (lf 6510223393) (lf 3211569)) (node (node (lf 51129505521677) (lf 1026937270790029396) (lf 51129505521677) (lf 51129505521677)) (node (lf 103916399599773) (lf 140752387571806) (lf 103916399599773) (lf 103916399599773)) (lf 68727060930667) (lf 3252619)) (node (node (lf 123705863938201) (lf 90169349013516) (lf 123705863938201) (lf 123705863938201)) (lf 12027664488512300269574) (lf 16980582645) (lf 105564659515436))) (node (node (node (lf 90169349832837) (lf 8486258964412544385052) (lf 90169349832837) (lf 90169349832837)) (node (lf 33538124849165) (lf 96767761055776) (lf 33538124849165) (lf 33538124849165)) (lf 6376104027) (lf 1157564758855778496)) (node (node (lf 10268893331) (lf 1117002670294368300) (lf 10268893331) (lf 10268893331)) (node (lf 1515687) (lf 122059750096976) (lf 1515687) (lf 1515687)) (lf 15504007331) (lf 3162439)) (node (node (lf 990895282651873420) (lf 9150621013826612281444) (lf 990895282651873420) (lf 990895282651873420)) (lf 4228341791) (lf 69826572574767) (lf 15033171979)) (node (node (lf 99517145063587) (lf 8560136003903971360780) (lf 99517145063587) (lf 99517145063587)) (lf 127556839325832) (lf 140754200363192) (lf 125356808634426))) (node (node (node (lf 1188963496369373188) (lf 8265105201110486532124) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 61026184060943) (lf 114360215797796) (lf 61026184060943) (lf 61026184060943)) (lf 1826911) (lf 3326221)) (node (node (lf 101715631349897) (lf 9298113881832055013440) (lf 101715631349897) (lf 101715631349897)) (node (lf 16711622837) (lf 130853695766576) (lf 16711622837) (lf 16711622837)) (lf 131407277777063) (lf 3342673)) (node (node (lf 105014166282383) (lf 90169080578056) (lf 105014166282383) (lf 105014166282383)) (lf 35738221944865) (lf 62129856946257) (lf 94568200896536)) (node (node (lf 11342766243) (lf 8117261024846317568014) (lf 11342766243) (lf 11342766243)) (lf 7449747535) (lf 141304224768189) (lf 125358553464916))) (node (node (node (lf 221195) (lf 8486276979910565527582) (lf 221195) (lf 221195)) (node (lf 1071961176664227982) (lf 120957285662756) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 6510338141) (lf 3326235)) (node (node (lf 102265051635858) (lf 1035953272043389028) (lf 102265051635858) (lf 102265051635858)) (node (lf 35738222026797) (lf 127556637229126) (lf 35738222026797) (lf 35738222026797)) (lf 66527500738601) (lf 3539303)) (node (node (lf 18144022470681) (lf 8707863076682223829000) (lf 18144022470681) (lf 18144022470681)) (lf 141300197728417) (lf 70926083956785) (lf 10469900316)) (node (node (lf 57727112224777) (lf 122055320911886) (lf 57727112224777) (lf 57727112224777)) (lf 15034097864) (lf 1153061709118554334) (lf 138553766936676)))) (node (node (node (node (lf 1335431) (lf 109961364242456) (lf 1335431) (lf 1335431)) (node (lf 8560118009301034123428) (lf 120956614574106) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 8120885333) (lf 70926889394241)) (node (node (lf 10403111059) (lf 1035920280788975656) (lf 10403111059) (lf 10403111059)) (node (lf 105564995961000) (lf 122058407919676) (lf 105564995961000) (lf 105564995961000)) (lf 123710025212065) (lf 3359031)) (node (node (lf 6241624093) (lf 1144030862041284692) (lf 6241624093) (lf 6241624093)) (node (lf 106115557138589) (lf 140753327095916) (lf 106115557138589) (lf 106115557138589)) (lf 62129722662957) (lf 3187075)) (node (node (lf 1008894837821505688) (lf 8707601870102859120652) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 127008023060679) (lf 16980549861) (lf 125355869110316))) (node (node (node (lf 1543626759) (lf 7084324429206577840156) (lf 1543626759) (lf 1543626759)) (node (lf 103915728511141) (lf 114359947362336) (lf 103915728511141) (lf 103915728511141)) (lf 68725987057755) (lf 3547567)) (node (node (lf 10671546515) (lf 9150539918246993887276) (lf 10671546515) (lf 10671546515)) (node (lf 1368215) (lf 129757136912476) (lf 1368215) (lf 1368215)) (lf 134705812644005) (lf 3293511)) (node (node (lf 34636831121435) (lf 1144050653250650224) (lf 34636831121435) (lf 34636831121435)) (lf 8523341855) (lf 110621361578709332567834702) (lf 16643981379)) (node (node (lf 125906229469349) (lf 120955675049996) (lf 125906229469349) (lf 125906229469349)) (lf 876623) (lf 8523833403) (lf 123158187999296))) (node (node (node (lf 110511187370119) (lf 9371954881531346681884) (lf 110511187370119) (lf 110511187370119)) (node (lf 97318524477583) (lf 129753378816036) (lf 97318524477583) (lf 97318524477583)) (lf 105785658228184424664186958) (lf 3260687)) (node (node (lf 828750302635278472) (lf 9150593972437638709312) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12416524441) (lf 8781695110963702595632) (lf 12416524441) (lf 12416524441)) (lf 1044962122311188646) (lf 3195229)) (node (node (lf 122606218076311) (lf 127552476479496) (lf 122606218076311) (lf 122606218076311)) (lf 96718788228421268288241712) (lf 62129856913457) (lf 117657945423896)) (node (node (lf 11745419427) (lf 8191093037137563779086) (lf 11745419427) (lf 11745419427)) (lf 5302181903) (lf 9445872513900345131228) (lf 139652204838996))) (node (node (node (lf 1206988891270258698) (lf 8265096195010743402526) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 35737416622121) (lf 130852890460196) (lf 35737416622121) (lf 35737416622121)) (lf 6510338129) (lf 3211553)) (node (node (lf 18143888236557) (lf 1117019164847833190) (lf 18143888236557) (lf 18143888236557)) (node (lf 33539064504349) (lf 127557308317776) (lf 33539064504349) (lf 33539064504349)) (lf 136904835916005) (lf 3260781)) (node (node (lf 53328528777241) (lf 9445795890026731372552) (lf 53328528777241) (lf 53328528777241)) (lf 141300197630113) (lf 2007267) (lf 116558836432926)) (node (node (lf 97318121824421) (lf 140747018862606) (lf 97318121824421) (lf 97318121824421)) (lf 761941) (lf 1148555359906676926) (lf 17046683760))))) (node (node (node (node (node (lf 286725) (lf 900812294651707416) (lf 286725) (lf 286725)) (node (lf 128104447402121) (lf 8117288053041151606810) (lf 128104447402121) (lf 128104447402121)) (lf 16376365269) (lf 70927023841345)) (node (node (lf 9961593105863866925062) (lf 1035937876733116456) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 11215908654132681343016) (lf 8781650068370359042084) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 6510321745) (lf 3195173)) (node (node (lf 6241361947) (lf 8265105231896812109908) (lf 6241361947) (lf 6241361947)) (node (lf 35738221977629) (lf 127558113624156) (lf 35738221977629) (lf 35738221977629)) (lf 136904835670185) (lf 3260783)) (node (node (lf 88521357631641) (lf 8117261023746805940236) (lf 88521357631641) (lf 88521357631641)) (lf 9445602264933327044768) (lf 137455329886418) (lf 116559507521576))) (node (node (node (lf 2483101701) (lf 8265105198911463276568) (lf 2483101701) (lf 2483101701)) (node (lf 1417261) (lf 140747824168986) (lf 1417261) (lf 1417261)) (lf 8120967253) (lf 116061638510497148659695712)) (node (node (lf 5704687645) (lf 9297969755648862617644) (lf 5704687645) (lf 5704687645)) (node (lf 103366442524836) (lf 1802332) (lf 103366442524836) (lf 103366442524836)) (lf 141302345375905) (lf 3359035)) (node (node (lf 103914386186381) (lf 1026943867859796064) (lf 103914386186381) (lf 103914386186381)) (node (lf 139100905906333) (lf 8191345275000580702288) (lf 139100905906333) (lf 139100905906333)) (lf 13429788191944845590572) (lf 3441021)) (node (node (lf 15235063971) (lf 129751768203276) (lf 15235063971) (lf 15235063971)) (lf 128107132035271) (lf 13872528070710125199416) (lf 13423198254))) (node (node (node (lf 11208302727) (lf 900818891990007836) (lf 11208302727) (lf 11208302727)) (node (lf 103915460010125) (lf 130852622024736) (lf 103915460010125) (lf 103915460010125)) (lf 12839492374438441861204) (lf 3293449)) (node (node (lf 1677910025) (lf 8265096210403906191418) (lf 1677910025) (lf 1677910025)) (node (lf 3825541145) (lf 8707709976285125509168) (lf 3825541145) (lf 3825541145)) (lf 1892455) (lf 3260747)) (node (node (lf 52228882915343) (lf 78074452492296) (lf 52228882915343) (lf 52228882915343)) (lf 12819325103) (lf 17047609574) (lf 117655261069323)) (node (node (lf 8412526040113757855906) (lf 140746884644876) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 1941713) (lf 68727732019293) (lf 14228717652))) (node (node (node (lf 756688309476966532) (lf 1134992876326748188) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 131403384938639) (lf 8191147092427720228900) (lf 131403384938639) (lf 131403384938639)) (lf 123710025162911) (lf 3227925)) (node (node (lf 85232590957988797898440714) (lf 1144019866925006912) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 11585104751533025091610) (lf 140750105870396) (lf 11585104751533025091610) (lf 11585104751533025091610)) (lf 66527500755045) (lf 3162463)) (node (node (lf 7010483411371519295630) (lf 120955406614536) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 106115691323553) (lf 62129722695729) (lf 94568469331996)) (node (node (lf 8486285992611741450374) (lf 127552879132686) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1513271053890756686) (lf 70927023726687) (lf 15033303136)))) (node (node (node (node (lf 548871) (lf 900814493674995736) (lf 548871) (lf 548871)) (node (lf 101716168319113) (lf 127553684439066) (lf 101716168319113) (lf 101716168319113)) (lf 122609976631495) (lf 70927023743041)) (node (node (lf 95668115988614) (lf 9150539916047970631720) (lf 95668115988614) (lf 95668115988614)) (node (lf 97318524526761) (lf 114361021104176) (lf 97318524526761) (lf 97318524526761)) (lf 53332555735073) (lf 3457327)) (node (node (lf 4093911069) (lf 1008922872280514644) (lf 4093911069) (lf 4093911069)) (node (lf 106115557187765) (lf 127558247841886) (lf 106115557187765) (lf 106115557187765)) (lf 7449976939) (lf 3482023)) (node (node (lf 123705863954585) (lf 87970325725196) (lf 123705863954585) (lf 123705863954585)) (lf 811075) (lf 8121131061) (lf 11275206696))) (node (node (node (lf 9463472261) (lf 9371954879332323426328) (lf 9463472261) (lf 9463472261)) (node (lf 33538393350157) (lf 1310752) (lf 33538393350157) (lf 33538393350157)) (lf 1549291054145634328) (lf 141304224751809)) (node (node (lf 10182981059645553180676) (lf 9150449846254446313516) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 516153) (lf 1949806) (lf 516153) (lf 516153)) (lf 6913040483) (lf 3408193)) (node (node (lf 990879889489084556) (lf 9298276029010826690656) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 9298023808194401632412) (lf 9445777921807710224476) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 62129856929895) (lf 3539327)) (node (node (lf 88255274414894044227608610) (lf 8707655913298387664908) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (lf 127557309112518) (lf 1153058410180968632) (lf 12080513076))) (node (node (node (lf 13355835527) (lf 8265006121918684200988) (lf 13355835527) (lf 13355835527)) (node (lf 1062952877965025420) (lf 96768029491236) (lf 1062952877965025420) (lf 1062952877965025420)) (lf 12839492374438441811996) (lf 3244301)) (node (node (lf 2214797321) (lf 1117002671636545600) (lf 2214797321) (lf 2214797321)) (node (lf 12953526453) (lf 122057602613296) (lf 12953526453) (lf 12953526453)) (lf 13208337187768711561254) (lf 3244369)) (node (node (lf 122606352326811) (lf 8707583853505326350344) (lf 122606352326811) (lf 122606352326811)) (lf 17114325151) (lf 139654017630382) (lf 1144050653250650179)) (node (node (lf 3154452519) (lf 9445723834631716569100) (lf 3154452519) (lf 3154452519)) (lf 1941645) (lf 68727329366109) (lf 16644636792))) (node (node (node (lf 900812294652502148) (lf 8264898036627138740254) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 1071953480082833550) (lf 8707709969688055742500) (lf 1071953480082833550) (lf 1071953480082833550)) (lf 139653010940062) (lf 3195163)) (node (node (lf 837756402579759250) (lf 1117009269243183188) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 137451705688218) (lf 8560289152679581302844) (lf 137451705688218) (lf 137451705688218)) (lf 66527500754985) (lf 3342687)) (node (node (lf 8191210140627843072142) (lf 130851011411976) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 106115557171361) (lf 70926084153425) (lf 116558702215196)) (node (node (lf 26940786647049) (lf 8117414147233648443406) (lf 26940786647049) (lf 26940786647049)) (lf 1513271053890756686) (lf 141304358887615) (lf 126459138850916)))) (node (node (node (node (lf 1204357) (lf 8265006119719660945432) (lf 1204357) (lf 1204357)) (node (lf 128105521225897) (lf 103364428267546) (lf 128105521225897) (lf 128105521225897)) (lf 118211594469526) (lf 70926889590849)) (node (node (lf 95668115988614) (lf 8486529186987256873000) (lf 95668115988614) (lf 95668115988614)) (node (lf 864788446912544936) (lf 1540156) (lf 864788446912544936) (lf 864788446912544936)) (lf 8657838113) (lf 3309873)) (node (node (lf 51131384602653) (lf 9150611997831264501844) (lf 51131384602653) (lf 51131384602653)) (node (lf 139100906021037) (lf 129757942218856) (lf 139100906021037) (lf 139100906021037)) (lf 62129722712109) (lf 3408249)) (node (node (lf 123708011454621) (lf 6936714439023520940044) (lf 123708011454621) (lf 123708011454621)) (lf 12027736546106338197510) (lf 16712114405) (lf 13423181868))) (node (node (node (lf 1105927) (lf 9150341751067296202780) (lf 1105927) (lf 1105927)) (node (lf 59927477723173) (lf 103364830920736) (lf 59927477723173) (lf 59927477723173)) (lf 6241869851) (lf 1157563659344150720)) (node (node (lf 10671562903) (lf 1144024268058640428) (lf 10671562903) (lf 10671562903)) (node (lf 1515671) (lf 130855843250256) (lf 1515671) (lf 1515671)) (lf 1876069) (lf 3211591)) (node (node (lf 990895282853224588) (lf 1117018059967430756) (lf 990895282853224588) (lf 990895282853224588)) (lf 8523341883) (lf 69826438324327) (lf 15033172035)) (node (node (lf 99517413499043) (lf 8707709956493916209164) (lf 99517413499043) (lf 99517413499043)) (lf 1044949476249747592) (lf 8523849851) (lf 136351925076026))) (node (node (node (lf 1188972292462395396) (lf 1008892085954936860) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 61026049777679) (lf 120957285662756) (lf 61026049777679) (lf 61026049777679)) (lf 53332690034775) (lf 3162383)) (node (node (lf 87971199107208) (lf 9371900858127027437632) (lf 87971199107208) (lf 87971199107208)) (node (lf 12953526441) (lf 140749300564016) (lf 12953526441) (lf 12953526441)) (lf 128108608413863) (lf 3227993)) (node (node (lf 122606352326799) (lf 96766150443016) (lf 122606352326799) (lf 122606352326799)) (lf 70922862567473) (lf 62129856946225) (lf 105563317338136)) (node (node (lf 11745435815) (lf 87970459942926) (lf 11745435815) (lf 11745435815)) (lf 5436465167) (lf 141304224719037) (lf 14227996756))) (node (node (node (lf 1155085) (lf 774706004842872862) (lf 1155085) (lf 1155085)) (node (lf 1450033) (lf 122056797306916) (lf 1450033) (lf 1450033)) (lf 53332690051153) (lf 3440927)) (node (node (lf 102265185853586) (lf 125357748256868) (lf 102265185853586) (lf 102265185853586)) (node (lf 35738222026781) (lf 129755660517446) (lf 35738222026781) (lf 35738222026781)) (lf 66528037642281) (lf 3309929)) (node (node (lf 53328528793629) (lf 8781650052977196253192) (lf 53328528793629) (lf 53328528793629)) (lf 106115288670369) (lf 111225898279995991730552880) (lf 136349911810076)) (node (node (lf 57727649128457) (lf 127552879132686) (lf 57727649128457) (lf 57727649128457)) (lf 14430150867) (lf 1153061709118554302) (lf 15435956326)))) (node (node (node (node (lf 1335443) (lf 1135017067461705752) (lf 1335443) (lf 1335443)) (node (lf 8560081976655523119240) (lf 122056126218266) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 5839167513) (lf 70926621089889)) (node (node (lf 14161240211) (lf 9150620980841263448104) (lf 14161240211) (lf 14161240211)) (node (lf 105564995944616) (lf 129754989428796) (lf 105564995944616) (lf 105564995944616)) (lf 141302345490641) (lf 3424567)) (node (node (lf 51131384569869) (lf 9372081013107238862932) (lf 51131384569869) (lf 51131384569869)) (node (lf 139101174472885) (lf 140753461313646) (lf 139101174472885) (lf 139101174472885)) (lf 68727060930605) (lf 3219847)) (node (node (lf 1008911880453079196) (lf 96766418878476) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 126458200129735) (lf 16980549813) (lf 11543642156))) (node (node (node (lf 2617368583) (lf 9150359765465805717532) (lf 2617368583) (lf 2617368583)) (node (lf 97318390243469) (lf 120957017227296) (lf 97318390243469) (lf 97318390243469)) (lf 68725987057749) (lf 3178761)) (node (node (lf 14429642899) (lf 9150593961442522431532) (lf 14429642899) (lf 14429642899)) (node (lf 104465954029718) (lf 127558247841886) (lf 104465954029718) (lf 104465954029718)) (lf 1099008067021611234) (lf 3342663)) (node (node (lf 52229017165851) (lf 1144052852273938544) (lf 52229017165851) (lf 52229017165851)) (lf 12953575611) (lf 110620845065368920025317422) (lf 954848888547205148)) (node (node (lf 99517413499013) (lf 122055186694156) (lf 99517413499013) (lf 99517413499013)) (lf 745539) (lf 17114833147) (lf 12885819456))) (node (node (node (lf 92919001325701) (lf 8486529180390187106332) (lf 92919001325701) (lf 92919001325701)) (node (lf 131403519221927) (lf 130852890460196) (lf 131403519221927) (lf 131403519221927)) (lf 105784551419033653416149022) (lf 3293455)) (node (node (lf 101165808427144) (lf 9298167925027583557696) (lf 101165808427144) (lf 101165808427144)) (node (lf 16711622825) (lf 108864268189756) (lf 16711622825) (lf 16711622825)) (lf 1071984270166769830) (lf 3244381)) (node (node (lf 105014032031887) (lf 129751499767816) (lf 105014032031887) (lf 105014032031887)) (lf 96718788228421268288241696) (lf 70926084202577) (lf 123155503644696)) (node (node (lf 15503515811) (lf 8781388847497343172622) (lf 15503515811) (lf 15503515811)) (lf 7449862223) (lf 9445872513899808129212) (lf 123159664394326))) (node (node (node (lf 9887652997285959254020) (lf 9150539910550412492830) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 35737416605737) (lf 140748495257636) (lf 35737416605737) (lf 35737416605737)) (lf 8657838175) (lf 3244321)) (node (node (lf 33537319477275) (lf 136352864600176) (lf 33537319477275) (lf 33537319477275)) (node (lf 68723570860085) (lf 129756331606096) (lf 68723570860085) (lf 68723570860085)) (lf 128108608659657) (lf 3309933)) (node (node (lf 10625756950164884652056) (lf 78074720927756) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 7121298999747529801888) (lf 2007251) (lf 123155906297886)) (node (node (lf 92919941079177) (lf 8191246159524894654478) (lf 92919941079177) (lf 92919941079177)) (lf 134155184283858) (lf 2105473) (lf 138555109113976))))) (node (node (node (node (node (lf 548869) (lf 7822176175558769311768) (lf 548869) (lf 548869)) (node (lf 101716705222821) (lf 90170288537626) (lf 101716705222821) (lf 101716705222821)) (lf 1761367) (lf 70927023808625)) (node (node (lf 9961593105864873598986) (lf 1117002670025932840) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 11216124826914795126824) (lf 9445795905419894161444) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 8657838173) (lf 3375401)) (node (node (lf 51129237069837) (lf 8412679184486756958292) (lf 51129237069837) (lf 51129237069837)) (node (lf 68723839311925) (lf 129757136912476) (lf 68723839311925) (lf 68723839311925)) (lf 1117020816129425576) (lf 3285391)) (node (node (lf 106113677910173) (lf 9445426597056309575692) (lf 106113677910173) (lf 106113677910173)) (lf 9445602263833815416992) (lf 2007157) (lf 123156577386536))) (node (node (node (lf 106501) (lf 9150548914451132366872) (lf 106501) (lf 106501)) (node (lf 33538393350181) (lf 8117504225823265783834) (lf 33538393350181) (lf 33538393350181)) (lf 6510256153) (lf 141304359002361)) (node (node (lf 10182981046451145162756) (lf 7084387488397454164012) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 134153036562613) (lf 1818718) (lf 134153036562613) (lf 134153036562613)) (lf 1153045214564942032) (lf 3522875)) (node (node (lf 121508719730843) (lf 1117015860944175200) (lf 121508719730843) (lf 121508719730843)) (node (lf 7084401006900703232156) (lf 9445723872015111913552) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 13429788193594314358828) (lf 3539325)) (node (node (lf 124255955353763) (lf 130851279847436) (lf 124255955353763) (lf 124255955353763)) (lf 114912455614601) (lf 136905641238713) (lf 116559910174766))) (node (node (node (lf 13355786375) (lf 810733702350274588) (lf 13355786375) (lf 13355786375)) (node (lf 130304812884133) (lf 140748226822176) (lf 130304812884133) (lf 130304812884133)) (lf 12839366271999406669852) (lf 3326217)) (node (node (lf 2214797321) (lf 9150539925943575281722) (lf 2214797321) (lf 2214797321)) (node (lf 8120639529) (lf 108863462883376) (lf 8120639529) (lf 8120639529)) (lf 61029942616135) (lf 3342667)) (node (node (lf 86441664369572614550798358) (lf 84671522357256) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 17114325179) (lf 16040902830) (lf 123152819290179)) (node (node (lf 8412490009117514285188) (lf 8707754992490189996044) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1712269) (lf 70926889492573) (lf 15034024032))) (node (node (node (lf 900803497552822404) (lf 1144000075715706908) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 131404458745999) (lf 8707655926492527198244) (lf 131404458745999) (lf 131404458745999)) (lf 140202833862815) (lf 3277077)) (node (node (lf 87421711769747) (lf 9298276011418640646208) (lf 87421711769747) (lf 87421711769747)) (node (lf 105016045559963) (lf 8117459208518689669180) (lf 105016045559963) (lf 105016045559963)) (lf 57731273498665) (lf 3211615)) (node (node (lf 8191075032088930599054) (lf 122054918258696) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 141300197744817) (lf 70926084186193) (lf 98966515908636)) (node (node (lf 1384489) (lf 129751902421006) (lf 1384489) (lf 1384489)) (lf 184724396580942) (lf 14093889002893577404478) (lf 136354475212896)))) (node (node (node (node (lf 548883) (lf 7822194189957278826520) (lf 548883) (lf 548883)) (node (lf 128105521160357) (lf 130852219371546) (lf 128105521160357) (lf 128105521160357)) (lf 122609976533143) (lf 70927023611969)) (node (node (lf 10604372102) (lf 8265105207707556298792) (lf 10604372102) (lf 10604372102)) (node (lf 106114751783085) (lf 120958090969136) (lf 106114751783085) (lf 106114751783085)) (lf 70925010313249) (lf 3506479)) (node (node (lf 6241394717) (lf 9150593983432754987092) (lf 6241394717) (lf 6241394717)) (node (lf 106115557187757) (lf 129757271130206) (lf 106115557187757) (lf 106115557187757)) (lf 8255283307) (lf 3539313)) (node (node (lf 123708011454623) (lf 8117288045344570212364) (lf 123708011454623) (lf 123708011454623)) (lf 1630279) (lf 8389566549) (lf 136350717116456))) (node (node (node (lf 11074084997) (lf 1026904285441196056) (lf 11074084997) (lf 11074084997)) (node (lf 59927477755949) (lf 120957017227296) (lf 59927477755949) (lf 59927477755949)) (lf 1549304248956272664) (lf 1157564759124410560)) (node (node (lf 2080579607) (lf 9298023798844391161900) (lf 2080579607) (lf 2080579607)) (node (lf 1396149973103722518) (lf 2097280) (lf 1396149973103722518) (lf 1396149973103722518)) (lf 7181492323) (lf 3522881)) (node (node (lf 990895282853224602) (lf 9372081019704308629600) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 9298023808193998979228) (lf 8781713150650979549278) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 69826572574827) (lf 3211649)) (node (node (lf 88255274414894044227608580) (lf 103363488743436) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 114362699792520) (lf 140754200461496) (lf 116560715481146))) (node (node (node (lf 13355901063) (lf 954873082634993692) (lf 13355901063) (lf 13355901063)) (node (lf 1062952877763625100) (lf 103365099356196) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 15101304989) (lf 3260685)) (node (node (lf 3825410057) (lf 1144024269400817728) (lf 3825410057) (lf 3825410057)) (node (lf 12416622761) (lf 127555160834096) (lf 12416622761) (lf 12416622761)) (lf 128108608643271) (lf 3260753)) (node (node (lf 88521357582479) (lf 9445453616455050592264) (lf 88521357582479) (lf 88521357582479)) (lf 1581121) (lf 62129856946281) (lf 85772107743256)) (node (node (lf 6912548903) (lf 9445777877827245113356) (lf 6912548903) (lf 6912548903)) (lf 5436465223) (lf 68726792364093) (lf 16913072252))) (node (node (node (lf 106507) (lf 7084324430306089467934) (lf 106507) (lf 106507)) (node (lf 1071961176731410574) (lf 108862657576996) (lf 1071961176731410574) (lf 1071961176731410574)) (lf 139652943757470) (lf 3244315)) (node (node (lf 86871888846994) (lf 117661166862422) (lf 86871888846994) (lf 86871888846994)) (node (lf 1548349) (lf 120959567364166) (lf 1548349) (lf 1548349)) (lf 66528037642341) (lf 3514795)) (node (node (lf 8191210140077751713934) (lf 140746616209416) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 106115557105825) (lf 70926084153393) (lf 123155772080156)) (node (node (lf 57727649128485) (lf 108861181181966) (lf 57727649128485) (lf 57727649128485)) (lf 184725470445649) (lf 141304358756543) (lf 15301738596)))) (node (node (node (node (lf 1335429) (lf 954873082366558232) (lf 1335429) (lf 1335429)) (node (lf 128104984289417) (lf 8117414153830718210074) (lf 128104984289417) (lf 128104984289417)) (lf 122060220711062) (lf 70926889525345)) (node (node (lf 1204243) (lf 1026913081534218280) (lf 1204243) (lf 1204243)) (node (lf 97318457409704) (lf 114361826410556) (lf 97318457409704) (lf 97318457409704)) (lf 70925010214945) (lf 3326257)) (node (node (lf 4093878285) (lf 1117009263874408532) (lf 4093878285) (lf 4093878285)) (node (lf 139100906021021) (lf 140753058660456) (lf 139100906021021) (lf 139100906021021)) (lf 68726792478765) (lf 3424633)) (node (node (lf 123708011454617) (lf 90169349013516) (lf 123708011454617) (lf 123708011454617)) (lf 12027736550504384708614) (lf 16712114389) (lf 116559775957036))) (node (node (node (lf 1006706695) (lf 6641602571436743295004) (lf 1006706695) (lf 1006706695)) (node (lf 59926403915789) (lf 8117414157129253093408) (lf 59926403915789) (lf 59926403915789)) (lf 6376087579) (lf 3162371)) (node (node (lf 10268893319) (lf 8265096202707324796972) (lf 10268893319) (lf 10268893319)) (node (lf 1564839) (lf 122060555403356) (lf 1564839) (lf 1564839)) (lf 59930430971941) (lf 3227975)) (node (node (lf 1302559) (lf 1117019159479058534) (lf 1302559) (lf 1302559)) (lf 4228243487) (lf 61030076833839) (lf 917515)) (node (node (lf 125906229436579) (lf 108861046964236) (lf 125906229436579) (lf 125906229436579)) (lf 127557309112456) (lf 8389615675) (lf 116561118134336))) (node (node (node (lf 1188972293469052932) (lf 9150593952646429409308) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 61027123585039) (lf 122056797306916) (lf 61027123585039) (lf 61027123585039)) (lf 53332690001951) (lf 3211535)) (node (node (lf 101165808427158) (lf 8265105220901695832128) (lf 101165808427158) (lf 101165808427158)) (node (lf 12953526425) (lf 8191345257408394657840) (lf 12953526425) (lf 12953526425)) (lf 131407143297191) (lf 3277145)) (node (node (lf 122608365609119) (lf 1114120) (lf 122608365609119) (lf 122608365609119)) (lf 70922862567457) (lf 70926084202601) (lf 13423018008)) (node (node (lf 11342766215) (lf 90169483231246) (lf 11342766215) (lf 11342766215)) (lf 6375989319) (lf 141304224653501) (lf 136353669906516))) (node (node (node (lf 1206980094170578948) (lf 9371720695450234617886) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 26941189365801) (lf 127554355527716) (lf 26941189365801) (lf 26941189365801)) (lf 70925010329693) (lf 3490079)) (node (node (lf 1286173) (lf 1117018065336205412) (lf 1286173) (lf 1286173)) (node (lf 68723839311931) (lf 130855172161606) (lf 68723839311931) (lf 68723839311931)) (lf 13282160193960349040680) (lf 3178861)) (node (node (lf 53328528793625) (lf 9445732839631948070920) (lf 53328528793625) (lf 53328528793625)) (lf 141300197695665) (lf 1666398940121808978) (lf 138548935098396)) (node (node (lf 57728185999369) (lf 129751902421006) (lf 57728185999369) (lf 57728185999369)) (lf 14295916691) (lf 1153061709118423230) (lf 16643981424)))) (node (node (node (node (lf 89070240841860) (lf 7896161310237346398232) (lf 89070240841860) (lf 89070240841860)) (node (lf 8560118005452542083208) (lf 127553684439066) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 8120967255) (lf 70926621089857)) (node (node (lf 115459056910483) (lf 1116985074618597416) (lf 115459056910483) (lf 115459056910483)) (node (lf 4094074917) (lf 140750105870396) (lf 4094074917) (lf 4094074917)) (lf 123710025113761) (lf 3473719)) (node (node (lf 88521223397517) (lf 1008923971792142422) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115557073053) (lf 8707854103567829532742) (lf 106115557073053) (lf 106115557073053)) (lf 68726792429613) (lf 3375485)) (node (node (lf 1008911880453079192) (lf 1146892) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 117661167575174) (lf 16443547829) (lf 136350985551916))) (node (node (node (lf 4764852231) (lf 6641611578635998052380) (lf 4764852231) (lf 4764852231)) (node (lf 130304007577765) (lf 122056528871456) (lf 130304007577765) (lf 130304007577765)) (lf 53332555767837) (lf 3211529)) (node (node (lf 10671546503) (lf 1135001672419770412) (lf 10671546503) (lf 10671546503)) (node (lf 4362543157) (lf 129757271130206) (lf 4362543157) (lf 4362543157)) (lf 1062977070778040484) (lf 3162443)) (node (node (lf 18144022421519) (lf 9372081032898448162936) (lf 18144022421519) (lf 18144022421519)) (lf 12953575599) (lf 110621361578709332567638062) (lf 1008892084880957468)) (node (node (lf 125906229502117) (lf 127552744914956) (lf 125906229502117) (lf 125906229502117)) (lf 876635) (lf 16980598971) (lf 136352327729216))) (node (node (node (lf 110511187370117) (lf 9150611967044938924060) (lf 110511187370117) (lf 110511187370117)) (node (lf 105015240155279) (lf 140748495257636) (lf 105015240155279) (lf 105015240155279)) (lf 105785658228184424664121374) (lf 3326223)) (node (node (lf 17044376608787) (lf 9371954901322555981888) (lf 17044376608787) (lf 17044376608787)) (node (lf 16711622809) (lf 120958896275516) (lf 16711622809) (lf 16711622809)) (lf 1071983720075411622) (lf 3277149)) (node (node (lf 122606218076303) (lf 96766150443016) (lf 122606218076303) (lf 122606218076303)) (lf 96718788228421268288176160) (lf 62129856716849) (lf 10201464856)) (node (node (lf 11745419399) (lf 96766553096206) (lf 11745419399) (lf 11745419399)) (lf 6375989263) (lf 9335178535360133824700) (lf 14362214486))) (node (node (node (lf 94568470126724) (lf 8412724190796216795166) (lf 94568470126724) (lf 94568470126724)) (node (lf 62125695672361) (lf 8707854084876131860516) (lf 62125695672361) (lf 62125695672361)) (lf 6510338081) (lf 3277089)) (node (node (lf 51129505521691) (lf 139651399532656) (lf 51129505521691) (lf 51129505521691)) (node (lf 33539064438813) (lf 130855843250256) (lf 33539064438813) (lf 33539064438813)) (lf 136904835915977) (lf 3342701)) (node (node (lf 10625756967207516225564) (lf 84671790792716) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 9445602264933595545776) (lf 2056419) (lf 125354929586206)) (node (node (lf 128104447402149) (lf 8560280120191559106574) (lf 128104447402149) (lf 128104447402149)) (lf 14765695186) (lf 70927023841401) (lf 139654620758136))))))
set_option maxRecDepth 524288 in
private def p20519 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1fda62ec0d30426019262dc40907820e4c360871d0d69316612d8666811b052c077819d0032026c1b28375011a315e12d82bc8e131bac3844c558bca14fa629c49b1651314625b8526989f0dd4625c043189531361b28261053531060378c409897011415e4c498a1a14fa0fccbdd00a60b140fc4c47893611aa61fc023187d311620e8052988300846204c4381961b4c02986478d52191a620c0770ca7194c35486d307d130fe065805280db085c035c06b002601b261ec5cf089130ee01c8bdc97ef03342448182839700e461341c58396005c0e246df80960994048421984320af2350c2af0d621a8236dc63117ee18ca336c71d0cd91abe35786da8c87190c36f4c398a16142425884de985f057c6174c378c7e192e38e864a986b0d6454f4c3380462d7a618c2311539307e0108c1e95cb2b7c2e38ae493a7046c08189d2985f03bc616c019011d30ae2e7852297bf00845ef4c298c961c7431f8c27819a014a37dc3bb0772173c37d4c258f861eec30487be9847123c22446978d521a5a610c5a905791bee37d8522983f07d45af46ef8036071a33bc6ef0ced190e3838642983b0ffc3ea4c1b87f6111a60cc0b51779305e0668056982b04f4609c47f16a530462238c0f97de1b2a37cc6f90e3a1b2a331c71d0cc51906389864100ad3036061819e98170ae41be4c098c9e19fc0c14c078192029a332c7130cc930160ea826a8cf307d406580578046015a335c66b0e3619e2601c2df0579300636986838d521a0a5ffc03500a52ff60aa8bfb8942174a2f8c5f108d92fe601780d3041a01b25fbc5930bbd16fe2df82ea97eb11dc2244bf38d52194a5f8c041012119fe383867e97df1c7436d46fb8df62da42244bed8bd612642364beb89160fba5f4c49107dd2f9e020808e97cb1b7c38386cf07dd21ce010807890e321c41cd887297c713442a34bdf80ee1924325871b0e3a19ac31f80e3001601525e1c49117be2f0c1e883d513f62c4c5f08493148d2f860268bd497bf2f0c1e7849115f12f760108054972703ec5c94bc397ba2f0c1e783d307aa11c44f78af70bd611b40aa849314712e4e5c98bbe8ce31c1c3384bdd87aa278c026808f178605542498a2c97b712145ecc4931479174e2f5846c8b0b174c2ea858496e307bc5b84bd789a215125eac155011d2f4e5e3807897a308ec1494bcf8b9e08e408e8523168601ea5e6c52317971bf43704bc986d20de415e4bc79686148a5e2c485092629225e1c3d1154d2cae24289f08d2b1bac34a4b2982aa11aa593c6d30dc60f9c1dc8446964b2c94593847b090a2caa593cb25164e11cc5944b2588fa12442438b2497832cfc1d04bbf80de009c0858076977b01a403382db01ad2eee0a7815305792ee624683ee976f009c03e8b430a411bf637586fc976b0b6c06d4bb3817a104a5bfc34716fd2ec616882a6975f014c32ac6550e3618f25d6c037175701e45d4c64b0e3a18fc02946c78d8e0f025d3c079174b0f9c5d1c6530d521b4a5d0c7130c812e7e38e86f8973b0b7c5ae4b9b816a035a5ccc0e105c9059605a81650d5b0ac406b435b8d5a0d6a5cbc437028a038a5cac2b907092e4e324871b0cd6026407145978d661bda1fac59707e92e460718b8f968e1922282c505104d2e3635b87130cb12e2e372871b0d911a9639486a48d370d2413446878696151a0fcc1f9055e1a6c3434b898b3a0aa2449c147055e224c33a4985823626122f9c5bd0be52e1e0828a0292ff0c74166859d054d1c5e4c489a301fe25fa34cc7190e2d05ae34c871482cf059c15c816a970b05f4386c64b0d5f1c7433d463b8c761aba378c70d0de116b62ca8b81056616b25c1c59905a616b25c0c4b109b51ab635686998e461a625bfc5c10bed2df62cf82a896f72a4411b899c92bb08e454448138b6e0b8a137c23712b909b613682b704dd203e4098425101d199e0d181e48bc31c1c33343f587ea10022eec5e10af21772261c3f5082512fe157869b0d550e1e0ee84b309b1037625f857b0985035606e82b501a90e0e1c382b1070524ee47089390c0a24ea5bcc3430bed1bd61bb8367057918e631c86f496ef0b642d948938e321a72413c2dd0b65088e11182b90bf1101616a82db033d0ffe1ff857d08090ff62bc858107f91a36386868c8447104c2c085f2843b08741598222904b0b742d84823904a208c41384191055224616f85b2911b0b7c2d8441f883e224444984191119107e20f888f0836222a20fc41f084a2222412c81f104a106c410481f883e109440f4b758b2a16aa5b9c4130b0217da5b8c029045201e45b7c2870d27192c38e869296db023c048806900ce03041a482db167d2dae3278b698e0e1b7a5b3c02503e601525b2c03f16c7094c042407980de01e25b0c1ed16bf00e402a4b5d8b2616ba042c07101092d6e00d801716b3085c03446b38e361aca5abc5550a411a6e394869a96ab08240344b53818e05f25a8c03f01092d3e10880688c530d342de8628969b19245a5c71b0ca92d2606882bc968f1c6c3354b458cda1c7432b4b438dfa1bac3284b41896e1482314c4670c5217da59fc1d905792cf616b819101ad24de0f084de913f14c40e88258913b227c49b84f11139227e27184e7113d2cee27188fc9673076426c4b378172104a59ac21504060af2599c04f074506e60d881b9003d) (ReplayFast.packedGroup 6 0x1340484d8d8ad61b926c5c3d507d235740424d898b7a17da5fac43317e9361e014823700f136161e9855907d135661c48d588a9717ac2a54d838072360663c85591aff355c3724d55822635546ad4d7d869a17ea6bdc48b0aba0f92046c123011935e602486f49aef12642344cfb99f61b2a6bacd711746356a6b9cbf3164d35c60108d6f822601da6b1c0211ac535b61e781cb8926072c6b5cd4b07cd32a6654863c9ad30f045b484449acf009c080809900ee192432686b30cca0e4c6938421014d34a60d584331a5135960aa819c9ac701e46b0c64b1ac21b2c1f34d618072192432686b317423582621c0231885358602984210725357e1bd829c9abb197c3694d5b891a0f9a6a7c5631a9d356663c850d0d45354636483e49a9f009467f86e51a97191c36946eb879e35443754c278042309a671c3cf0042352c6718d4e9aaf1adc3664d55974601da6a7c0390c7e1ad46a74d53981e11326a8c03900ee192432686b31742353e1ca84eb187535362908b4300f1352e0108d498dca351e5d180789a8b10d434f4cb7813232da620c1551881350e0aa846c9a8331041318bbb06ea081c1494cf9804633e25afc02309ce2d7a348cb4b0d2134fe16880d68dcf1b9c22e4d3d8812117269dc1e7052d34e662b816182c2023a69bc03f07b6020a351c6b70d4534d62f585449a672f9c1a48bf09a63094c0434713808e1c4a5b1c3e116c534be2e3848f089934b616085a48b83029c0058052868f17041a385f49a57057c5f346c58d8a1ae232dc14308f2196a694cb690781330e3368cc2983330640334d2788320e4a337c6b70cdd34960ee84b3034d1c4e1cf87130741348e060841696af14345ab4219840a0862690ccfb0d69347e1ee869c98af023c62b80909a3b19a4371426584ca099c15e4d1b808231ca62bc34918ad3466017804116a9345e1fc84149a2b04dc38d4d139a22072a64cc1cb00720f5c2048c989a2318fc3258c709a1f06dc00f45778d4e15da663c2b102d1309e0858cc7184d31e61ec8c789a1b2db407a466b886a04e4071866b02f930a601b8c28994f10d409c8ca701c5342e00d81c8980f0fec6034d09828605f2683c14308fe196e680817d0cfe196a680c3df1a01341606a874e9a0702640534d018286020a5a6c03f07b604e407d8083169a01da67fc1f316bd33f616880da99f7192c5df4cf99742309a67bc477088917862f0864e99eb19943374cf3845201e2668c59919a133c60a2870099df16641534ced88123392675c15517cd33a620481ab19b63392673c6df17762f9a672c3d9098e0e42671c64b00f1338625088508daf026408086d699bf0e5466ec251098a151a66dc6b70db93366204839299af2fcc36346e78d3e1b9a66ac4d919a7160c2094cd185a616ba662c22903da331461d4ccf85a60a9a666c395171a2d42665cc4104c61b7c0a9814f17762cd41ba829a8b7f0d142df4c1f998a307a652c1011949332601c8ba9804204640658ba900ed331e61b8076998b30dc4394cc38dce1172632c23f18c93306324807c997f18d43198cbd8b7a17ea378c6f1055d32ee0478049057932561f08c94997319c41e04cb7886e1b1c33980e2993f16845d84c65805e082414b8c4d053a09746328b4981a62d220d5c433193d00460d58010996b2fcc03b4cb388ba32c637486b8995f00c411e807e88d317ac2344cad813204140714cab817602fc00f4ca99696020a653c6710cb6020a652c09901c5328e2e385690a4d32862c184c0873b13441ce4c9f88e6111a5a2cb450111327604f801e9937171c2b48522981b0d3c6064c998c7a1acc1c94c979896019264ac03716c5324e127829c992317ec3174c8f86f6067a646c5810829322e10b829a99130dec14d472d8d4e1cb2643c523190b0efc22444d789ae199a641c5eb0c613206262839898f72d1c21a8c7b01c531fe08c807a98fb18dc39540e5968e10d40728c7b801e1a7263cc4c7072931de38486ba98e700bc6394c75806e014a639c20900c9313e1b28c4e98e3008403b4c6f84c60242636cb35053531ae204871c98d310dc3804c67806e020a632cc4f00c9318e118887298c308c45c84c4184c6024a5dbc03701092e5e02680949727134c0f24b91804e01e25b6c5c1068e0baa59dc25316a1207e00580828e531434129853e8e4713441d047218402084c15e471d807e0e4a38dc04d011d1c6601b8649169602120fcc02103f11c4e0208b6c8e2301cc5c9470780de2eda380c02717211bae1e78c408dcb0f3c1f446d780e62e5a358c42b103d0e661c4839881cb01cc072439187120e421cbc389072d0e561c483948d53139459d40e380e6038a043c071010d02260388088810701c4041439387120e4a03bc06f00ed01ee037807a80fb01bc03e46a78d621a9a31bc7190c6d19ce35486728cd31aa4334465f8d52197a34fc71d0d3d1a1638e86848dab1c8c39046898e521a22165c6eb05951b1638386d68d871c4c36a46b78e261ada34ec71b0d39004638d80108d831c6c38046bf8e361b922bbc7110aed0f0636283c08d471b0c1e0469f8d820f0234ec6bf07810b2e35182ca855f1a7c15746378d3a0aba008c63700212ece08f80ee96a30f6c0388b508b5b0fe45d944fb89f616b2382c53f08be1c14374c7070dd12e46037810101322e4403e4c5f8b46)) (q (ReplayFast.packedGroup 6 0x38060178e009b6f0f6c6db44ad89ce12b2095c4a302552fee0a68bfa8b430b442d04e6f8ffe1f0c30a88009cdb0dbc14e4b55808e0e9c5aa4e6b8d9639a6249883a9ccf155429e4e65842201aa731c43308b9398609b80f497172e2c22f447788ee36c2343c6870a8939460178e509c9b0eac03682171c9a0fca72fc56307d13976016807e9cb70f3c6f04e59829a04840774e57801619ec33180a69c6b11fc20483d708b92d9601f83db1c6a2d925aac02f16a9395616f85ae9ca70f546da4d73892637b2622cc450725358e1e8847507cd34ee59386470cd21702681c0f91a05111e5f78b9f088e0efc2904d2d87a6154c1f44d1f879e358a66cc2511a751cb601c870e8cbf00e432486b30e1d14e62428d9b02320fec6b943c187aa356a1ccc409007e0e2428683e100e210cc23986c707821a7c32f86e90d6a116c1cc85390109179e038803f1ab116ee2198d1e8b1b158c3724335845201f218ac3150b7d0b8e19a85bb05c61cb42f3416b8b1a05ac696470f87ae33622e8c0b901ad16962db85d08b17162c27982c7858e16920b7c0c102dd16362c682a08c5b18b416c8b5c8c7718ec3874e518412071a727c5930b5539360cb829c9c970d2c2fc453f87c214fa724c34b1b11391e15d82729a23008401b8d1100a93916167859f03760aa2721c3a50e4538fe2cc8e3e9c8300ec01e86369c7f0b4c2d84cdf87b6337a71ec6370d16096271dc57f097938e60a58c2d176538de2f7815708d938d65c68c788f9b1f34719c891104e01aa718c31f070538862418e209a7b10cc69e4e2f822601ea716c02d1c090b0e14382c3051138ae08e807a99e700a467946798c9a2e8433c4bdf80de2f7a107c2a3041e070a714c11700f91a4634882869c4f12341f54e0d807238343724e25960e32b45104e2385a20a92710ccfb07d5387e064817c8a83013436885410e120efc29d453f8a7e021270ec04700d1386e1318bf09c3300fc63c4c0f981e112270bc2631b1d385667d83ee827f00ec09f8082995316645d846ef9952014a32ec0130ddd14fe32e87090a7d33fe0128cfe9c270e9c708c0470741383e1ea803707d238366a580549c171b946a58c3a99f333e43664e0996de01ea380c4350e0136766ce86569c0f04a4120807e8293026c0a480ee9c0b04a403f4e03809a1c8a700c1fd0346070a6ffcb6b00f537f6104829c8e0b023c048813704a21c126fdcda31b35150636886c90e121afc22f845b026e101c04a83a304a213142a04df983121c6a6fbc4751b9d2f0e1f48bc307dd37d61e983d1162137ce2e7850d178d133616880d8895b073c25684cc9be30c842ee4def87a6154c1f54ded8ae20fba38ec3db0e3937ae24980cd17551cae1e983e88bd31cac2f44cdf807e2d2c3598cdf010937a660c8be69bcf10d407f80e29bcb045423c84331879378e24883e68e3b1acc5a5803f0e3a020c6e0c4071b81378601c83949bbf08c403c4ddd8042044c6894ddb811e067c024804b1791100e2bd84029bb312e42944dd782961c6a65ac113089232d437145d78bae14a26eac36b040e0a726ddc1131b7601ea6e4c02700ee2e8c3724c27806e309a1f6c49107d922f62d188ec916f22f421488b6974b2e9403b4d6b806e30fa685c04d073d0e0616b8380975700dc1ea8a6d9ad6014a4d6c0131a1526761e9855f07d1265601b80211755264e3ba84250edd230e1ca8d5707d122be1e788a989260f9a453cd0b00c92296064875891470f6c38e47678e9e1d9c051876c90770f541f346418c82193241bc46706170d342fc42ff93b227dc25b89f485930b24057863685fb104c35842fb86120c2c17f88c285e30bf417a883705e220ea17ac2fd05ea0bec45148879b92221c2748884914300dc654805490730f4423d83e6860b104c1d142fd9072228418288a6844f0bf4536822685fb0bf44ae899c85fb26544d642f785ee0bf44d2823314b50bf617b82350472264a17bc2f7115e229417888a885ef0bdc45382fd11450bde17b8307114102ce05b80b3003d2ebe01b8baf01091e263c484f50fdd04ae09585d908a12b160f7889694db08c44ca4a678d920fa24dac4b7137d19c633886ce933700fc6c545a18b420aa24cac995158a08cc5334995845a08a45364227932a26d4113899a9ba702ec00f4089807e0f6c0444dd188f6373e1e883ec9b9b0f541f44995846208ac11789949a5b16346964dcb8d4a1c7a6e4c4f509d623ea490c025121f00dc02a404f809e0e82484c0371b1524160818a9690472d2c5a846b190461ac44828421083a243a482c909084e2482358c4290d62108c48244fd89fa2e026e3c5710dc936f61fd8dbc9b8b14341e9869c9b8715ac1f54461826e101c2304dc1826e11aa6dfc107086a038a6dec1191b3636ee5b584469b7310cc1e8869e9b6f00fc1ca4db5890a0f9a6d9c40908e624126d8c5e508bd1c2e5f9870a843f0b6c10f4bc7978e01f26d7c12301dd36b60a6846a995b10d465641ab87f606aa6d5c5e510b536a60a5808e9b4f052c5f34da5812a096c5a44da397460faa0fcc021006e2edc0418bdd00a60cdc0578277039a07e26d0c3e71b3f1b2c6cec64b1b37009c08c80769b3300e41c941db803e076c15e4d978672179a133c2671b2b054c0494d938752011c3914d918c6618c42c988249a9b00a425b8d4c9b1f) (q (ReplayFast.packedGroup 6 0x28b4454ccfb11513d2e37c85208403080410980411d22211a756cb6903553a6e0208d8f1d5a0252155c37b0555125e24b83e48dcf10243734d199e9604d40774c9199222f9a422c2d90d610e06422823f1a320eb46c7825b04be3a6c1c04f518202285a78dc3ab1ea1324668d8209047e167605a8f4905390b860a58f1a855716a417082ab0af216746484e9b9d36346c7ae83ac8703082474d8d1b04b60eb438d80b507013d7638d80b51baa0af229dc7090a753d6e05a81689eb315646e44f57808202540c582929eab03d4077812105d53d4e2c184d89ea32fc412d83c517ce346470d821700d60fcc05a8f31187212c4685857d1e9f11942094f4d846e14342a787069e9703d4077831106260a72426c84d10b2181442d4da39b4601e27a4c2d701ad39de2488e769e8f05347a2c49f0339379e78981c2840f081c0fd82bc903f04e440f8de69c7715e471d4f43862203d27a0c047074e0e7a422c23f1d35077e14f884483b7076c0ef82bc9d37082c25c8e9b1bb13cf61598f3c9e7f2e7431681a09e7b0ac41394f3b842e090c7364f398b962fd26b0c3cf1ac13cde12185d69e6b1b2c4544c29985201da799c3d519b11bbe1d4839e82eb05d40bd86ee99b3243c66c8bb69ddb11c47764de38d92378a6d8c3e1086e05146d84f3185be035a1c0c297053a0cfc37a83809e5f33442d7859503913cb620c88a29e4f09747934e6b8c9639aa795c49d07e50dc61b8829c9e53042c6e44f1986e23c6270ec3a71c393c9e13082bc8a632d442988db698cf042c03e4bad966a0a5a1b5c36b053505de03c864b0d9619245a583d5175a319c0bb883a9e4b3a04791c6b30c911c3607d817d0e1a01da790c37105293c7e67d8d2c82e70f5436586c90d9a192c5a58ba118e2319c0b98c749e3b178c612860b0c1e1f9a645c37b19153be677c8c8a9e3704840cc4ed79dae1b22412ccbf1b2220942bc85fa9e33082c14e4eb986f60a6265dc5c91d712e2611d8cba96e70dbc5e8468787562f9c036818d07e5013e268839d009e15143438b72864f0cb45c483269e2f171c75c446388c6151278ac6fd1de13c4e2cf8bb09e232da42254cb980de10dc65c86d69e1f16042ed453f8bca14fa786c5631b991bbe01b86ee9e172d2c5d081f89e1315442e387f89e0f0efc2224f058656093a781c5510ff13c062a8859a9dfb15442868efc9deb127c77a4eff893e0fca77ec5c917a53bee248856707c93ae62a88eb89df30a5c1b7824e994f0dbc6534ba3974601f277bc3d51a8d135e12e84d69deb05440cf80b908d53bce0a48b349de314342a985228a4314342a985209ddf12941f94eed826e0672775c3a91c393ba65a48c96994f08ec14e459b823a329a260c4b10b36142a25dc4bb0b3a0712258c50b0a1212c42604ee78226308e2e38c22988b00e46224ee5820201da5f4c56717d139d62a98e749983040476b8cc082a7010473d802f19d6054a771c0fb02f9339e0208e7b19cd3b8608c85c7178d3b7e1ac81829dbb078426e4b6f96de377a769c3d31da53b6e16682bc969f00bc5a74ed98452296a702c0311c093b5e1ee8e7e9dab032c08280a68be3126c2f84ed38a1a14f2768c5811d9f10542374d518aa60f4c6a84ecd9aae1c3a765c6f907c93b265a4821900c938161228e049d1708647454ec78b9e04242244daf829636ba762c6cd1ba13b0e64f82a70b3a11420a9cd8f0e36054c5dd81db03c216b41d14e7b805e034c73d46af8b9e1aba760c50d07b21a7275fc50d07b21a7a750c35301923a8275ec4211b313aee24283ee9d7314342914eb7845e173c643c115190d32de0398cb69d6b160c25e4eb38bd612643194eb18006379a757c2bb0566035a756c3ad18313aae10681fd05793aa605a82bc95b7158c2a98ada9d4f0d141354ea5845e30aa616c15f185a03d2357c1830d5e1132751c09b01e93a8608681828ccf134c3334bcd9bca173c5e646e7886611e43734e7f80e639fa74fc041009a0eca74ec25f01260d0414c4a058202042c08c8a049a1f07046874e9b838a25fc14e4937926e0e9426c47ed8fda1fbc27487f096d72dac03e41618092058274cc435020e112274bc04b18ad3a5612f80929d27013438d814f18ad28de08c8117146d0fb61e9855d07d93a4612f815301293a3e6e9806a9d1b363c12f825b1ba60ea4745cb4900d53a261b7837b153d3a1e1ba82150539351e6a383e89ba7363c12f871b0082084c6e9806107420e7c0608b3e9ba7084c10b8d8f04be096c38d8e1b00821c4c41f83a3070e374a742c3ad00d13a0e1e9855907c93a061ec8d989cff10dc34e4d39807231e265dc20719752ade0208d38890712342418ab69cfb057c0474e7b841a01926e7c4831b9d39e63658df69cef168c2184e7580f20f4c3294d8582aa024a65dc2a30389212667d8d84908f2eec65d40bf84c639cc6378549052e0a6404980bf069a0b5459f483f81820af2299c849108e14cc41f4df38d821b2262ac3dd18a9374e020872100c2374a6bdc36b0539179e1ec85e6994f08e46f94c7b81fe329a335c0ff0cd5039603980e485f701cc63d42f585f60bd2678c43719e11bae01086ea9a9b08dc6a64bcf87a635ea394c5550e512d660378bce85830eac5ac416b858205aa71bc4a11c6d31ae1ed8c6a92bb08c44ae4e7384c6151a738c3ab16b5) (ReplayFast.packedGroup 6 0x33b611f820b09720712672c1ef050d1e2e27484f50f15336602e8059003d334e2b58e0c997715c40fa8e0c82e70f54010817319760f9c0ba8c709987330c36483c08a272fbc1ea8071091a03fc21a8e270d3e144c2244cc396962d1c40f4cc19cd62efa65dc02107aa19243268b4b174233620e5c3cf03952e960138ba4993b0f3c01c8cf91ab522961fd88a4801300240068dc4870304541c04b598a9e2d622c2c585192718d431885a90bde0af2648c239197531f668a817c98cf2a8c78f899e98af043c4dd4c4980523522088c1111e6a01ea611c2371ce91aee07d8a1a8a77179429d86ba980336e473c4bcf8d9634b25e6c2d11d852e8e4bf82949603057c23541cb8042072a570c23b1e312ade5e786f91e2d2a5e61f8d4b1a5929c64e285e51379294e35c86e908b526e60af80ee915f0d3c14e4849886a03fc611482f80720f646ac47039e2e2c4a376c38908661a8e351872c8dcf046c1c0c5cf089908064ab80b984020e0405c8d1b01a2010473d8c56870302e410483811a3601044cf8caf047a023c05a8b3d053919c61e3899e870319c41f180b90dce3d941c08a428dcf28b478f86718ce202e45518b5515410d461a88c7c8ce31b9c51680b91a362f9c05a8bf104a201041048c5719220b5c55584c707b214342a7853d0e06192c338822505391b9e55480b9005e01041608aa28ce3009c633466f980205f22cec43719863292232cbbf0c961b2c45740b981720802155c11918fe090e756864e8403386c55641df896e1fba05cc04101723a440ef802d0402167403241df808202e474881df17e22f9c12d814f16921c8403583a71542267c05c8be7026e369c67586e7154e282467684370cde32920efc6e703be2a8c4cf85590172090c38d8aa0848733ac09b814b154e28246e884370ce232920efc24303be1b9c05c8ceb08ca29d2121ca5303bf0aac05c838f075a1b9c67580410dda20bc12181df0129090e263838f1c36096c26e88f90ab22a8a0efc04101723a440a7872100d62d240c5818504b62aac14982431c46077a417c9bd08ca26e20efca95022e077a376c5110a9e12dc06e88f48a5b0e442968dd0885f31a450f40b981720f1c42480b9079a296c54b854f109202e401682ab008229c43768e9b14520f4c128849301920f9436886cd0e121b0c76984c50746101c21784e5105d2a5e42482ab14b1212642480b914ef0f345554849855602e455484b70a9e20be1e680dd0fdd0e1e1c381a719a60e8a376c02d00820eb46f440b98dda02e4385c3c515551bb6385899e8ce719cc376470b8dce2a8c4248a2c8dcf0aac55444658ab2119467645219e6a01e2232c6b71d8902e605c83ed94a208dc4cf40b98a220aac06e80410172084c6e98ab708ca0fb45f88be704a2315c38580b50dcd02e67b182ab01720fb41e98553155229dc25b85210dfe2fcc03c899e88cb154c1e98f6308ca20bc29084b714ef351c4cb482f8aa60f4c37b86ff0dfa1acc5f986d1105e373c4c68a3900de0e246e28e83098e11541c8482f937a2efc51f4465937e29047108b0c81730aac70d8bf117ce096c41783a71c26342c74784d90172160c209846507e520be1558bf104a21c2c28880dd14ee1b9e70d8bf104b613745f38137105e1b9c69583c3160120be25b854f126220bc26380c914711b9e1e186e694ef2f9c5cd82df05562fc4128870b1c36096c26e81370a2203745708a968e173d8c2868a77132e28a4537854f02160f64263807d0e1614f254bc3c3152e2c064df8b0515f71c0450f4ae185562f9c70d8bf104b613747b18d2b15c229dc4cb8a2914ea29bc085840900fa3c8c6724ae197360b7c09b851101ba0f0c3738a97896e153c44b893109da24d2373c50d0dcd28ee25b8aa88dcf26fc5798a41161a2c14037838907b21b9a343c4b71e990fb657d89b9147629c425b810b1e990aae0208217055600b403283ed1d2216765a4825b17e10fb610b82ab008200b403283ed044a16745f343ed85560f34555821705560104016806507da09045f38d7b17350fb610b8041055600b403282c11c362a8c34381611cfa2adc5f882b305ae0b7c1288217005a3bac1f68b9f0a4212d428384df0b0612cc64e43ed8aa60f4c365870307ca0fb462484710926178c3198a468d0f010401682c1042e3bac0328aa30a662a9c2a9850d042e00b477583cb09521a1c51c8add179a2bba343c47b0812247a299c0b9082d0aae4cf82ab0a660aac78d850d1ec61a1c54b8e8d19d62a9c5048cc107122a8254bc36f00823a440a58da505c11a1e78d80411d220aac2888f63042e324c3438b4904b6093c7ab468780821a1c54b8e8d19d6085c03280150aa614345808efd1dc22b8456e8adf071236bc6608a1496032a7c58981171746374254bca971dfa2c02649c21706f6324a78dc99f1e363d8c1558e750a6708dc52842ab9ec22aac4cf86871546010479d8e1b19d63a447b182170a66096c5a48f6905563d9c54a811700fa192c36583ed155d3da60208e9104b6211a299c21705360dd42994f67952a08cc52845339e760a940208e9119d6085c70d8095052e0a6c6458137029608940c385f91ece045c03e85330c960a7c36583ed14f93d9e5708c6914293d867b08f1b9e362a8a7b2c3d311513cd63258f349ec7009c01589969ec3267c7afc3d31ebb)))) (q (q (ReplayFast.packedGroup 6 0x26ec134849f160610241ff8445094a2c2c12882310ad21f7c2998417082201ac15a857d03ce08441548345014a1eb2222c4a51616127c2228acb0ad21f52222cb0300da02e410b8193031a14cc4f882f101de21e40a28a1a854b09a4044849f094a11c40a983c707f60a9408c84451626171c22686e317e631fc11282311c9a2b32222c2ab044a08c47268a8a854b27144de85c708660f5c20484450db21acc35f8e6308b604dc2f18a7117ce270c7108c810a8909a604483f1093e12940a983c507860f1c4db8aef15ea2bc413482ab044a08c47268ac684d32be47198af30b46158447e408982a62a842ce8671078602246758da717ce02e409b826915962c0c1528a1a84d30ffc09b80b919d60fec08c887104d2387c63f82ab0c9228745a3886684d302e40208e7b04d121c60c2876c811302244f1486f8b46245a411c3fb0fa9022612888230b3a19c41e186490112009c4378adf047238a2437cb91044a08c411b8acb14e60dbc6fe40898c92167433883f307560f0c438808900c621bc63f82251cda387a437c649194e31fc1188a8a81130944437819f034204dc07b81210112195c336887518fe08941188dfd195a284243ac02700fa08dc4338a0690df0ffc128837316ee21bc3584871952a08e4715486f880e2d445c688a28b3b0f0c1e28b0702a62bd4338886f13ee33ac6d38be7161e288409b847307ae10242ce486f960e09446ce8b50907b1c743244723882a160c26d451b9c3231dc28d469b81123704451426982de00bc64b81d5108e09a228dc54f098e14341ec853c873f159470443459c1226ea197c3fb15950cb61fd8b0a864f265c4da88e885f326d44cb42f583c20af2178c015003201a200bc01b002e01a2176c1190d0d0a961188c68852308a41188a7e851b3694135422387f626ea0b7c33f0692067a0a9c3a707e605bc0a98e1303c20e9c023839f078a0f0c252849f051a019c0178223032a0cfc14842239c260e9c023839f094a127c11183c707860f140f0816f051a019c017806b02a60a9417680dd1c660bdc17a82f9064e0ffc178432787fe13bc474842910310be61ff88fd11ee23b428d8d7e85ef0bdc48188fd0c1a233217bc2f70c16187c47f42f7919e181c46542f594b2273c11b8b3085e323ac214881a854b011c1d38067005e05bc11282b905620d241a282a503310a3611280d303260be45a48b3706960d142be85810b5e176c19682a705e22a7c0d9c1b31cdd089e17b8326836706cc49d82f71b9d06ce303860d0c02239a0b7c3a7008e0e7c1e283c302de2d3c0178bf900ce01a40688bc1067e0d2c1a283f3094a064c24f8e330b5a2cdc0dc801f0afa16040d985db065e0bc445a8a9f05ea089a109c583166d05be0b783c7078a0e9c109828c8523063c148428d80d60a3412543278c3224fa17bc61f0c16185449e421382de384c0f083a7008e0e7c1e283c3078e034c17b83f3094a127c17c8b49166e0d142be85810552176c782416f874e05bc10982b905620cfc1a48345054a0bde0c983f2854b0e9c023839f078a0f0c1e38067033e0054252849f01ea104c099857d0b020aa468d421382a60f0c1ff83a71c26084c03583f3094a0bb471982a48447150c11142ed83c2085c2688270854b22cc45884291019084e70981e1169105be0a98e1303c20e9c023839f042605bc09b82a516920a46023806b03320a4416a82710e46086a152c3c3078a0ac419f834b068a0bb4152819d03320bc4252849f166e2a7c2ee857d0b5e089c45a82f58c0e18344564227915622fc30288c08427084c1a4834501e1084e0a481531c2607841d382bd169201ac109826882df054c70984c5074e011c1cf822707e6127c0b782ed85620d8c1a28326844f054c70984c5074e011c1cf82271c9a0bb413083f3093e05be0b7887085db078413984d905720cfc1a485831e8a104a113ce13074e078413682690d36150c158833f068a21d44378eef10ee0a94178860d153d054e70981e1074e011c1cf83c507860f1c6758da717ce02e46d2814f0826054c2be8581057a2d24035821905aa0b741678eef07e6176c6fc824b05da0bdc1958a9f044e20f417a8de90556285a17ac3ff15da0bd445e483d9ba626cc41e4de99bd21d92710c9b7007e25f270fc2370462298270dc22b132d1a4634880848d7b11fc70f465b821e196a121cd9b0232090a323c0390e5a1af43238c3e9b7f10cc6de4d6b82022e92652cecd07cd2e3e0138ca5171e3b92658c70f196238d269dcba11ad532ce23d83e71937355c6354c858002043c0058c0699070fec69d481f8cda2d2c40f4867813236fa42ace7d02be30b40258ea70125212e2508c82908712342b58e270d962fbc5cf8eb6908308c471786510c9e1bf45b48c9b077e3b9a304c2d701b11746010807c8967077425984da8a4b3214292430387be102465988a285f3065c16b85d085eb0fec56f42f390ce218c304885485e30bc417a82f910820bcc42142f986060be44254de98202374a05bc0b5016e023a6e9c2f5130326c408289809b9f17fc3e04daf9e3a1faa4d9c5a3136536960488349011d35fe1fd8b0682ef041c03b4173804205cc11281769aeb0f3c6ba448f891e3b7a6bdc3f9017a027a6accd7f1cb5346e2ed83289a2b158c01482371a9a0eec6a34cf9809a0e825dbc3d5176d) (ReplayFast.packedGroup 6 0x33bc07082a7067a1ed416881b502060adc1be8197067a10943d842a781c20b440da8103056e0df40cb84ed06fe17f40c582c70886163c18085b70a121c9438f86990d4a0a9c2cf82e506661094436858b10fd0cce0da82d102060adc1be818b0f010b961998b98858f0b440da8103056e0df40cb87e90fda038664f87d905a206d408182b706fa065c64f87d109da0b440da8103056e0dfc2fe837d03160cf464f8441058e21f4463833301c20c042db82e50d4e1c9c15385870a110b1e276844105a206d408182b706fe17f41be818b067a327c2c484f1058e13cc27a82a70b3e244a163c5fd0882162416387150daa1ebc284c3010b4913c643588810666038418085b7139e1692276cca9036a040c16882b706fa06440cb8c9f09e21dba272c4e5106a217a272c4ed1062139441944ed89da13cc42e44f18a121db2081c103036a327c2788383032e06443b68cd113251426212877489e30b445e480d689df13bc430410385a21424081410988f62f1207ec4f1021228f407e8a1a89e32b7c50a80ff1469042608a81091405040e69f80f71db60d043c581bd067a327c1b4897f087e03c407b8bcd037e0f1c0498102887f03dc278843e82071fd408189d313d91fd64828a268207282c2368103153e2a6c45e84810ef91fb621287fc8f170cfc76d46a985a214220ddc61310c906d616880d90d520b44153857d013e167c0dd8e2300be016c06b8365112e06d400f46a985a21aa406b4789817227d2354c33d031606440784509832e035a14bc1a3038d06fe44181bf02323d420dfc883130106ee71181bb17621664554820b0a1614240df86a9052d172e2e58ae51539172e2e585c9160d0bce17987890c2e180442d478990d2187442c436184722aaa0ddc4e11c7e06ea0dec3431db506ee3c58e2303760a5c0de81bf0f120d823c5c36103761aa43c584f509da1fd23c5c78b0f191aa619f81e11db50d860de8bb10b3e1fc20ddce23041233f471181bb037a0b441b28b3f0fd906f671181bd03f61aa41b283608d5306f444a8e2289df1aa447d84ef11f122561048cfc837b06f469f488584722a520dec4b5067a0d940c5819101e206f444a4883822e040c4c241bd9c460b440da81bd11063b6c0f18885003d225625a88951c45225e16880d91692068c728489586ca0b4476d81a31ca20362442c2a70afa027a430c8f711e613a447a483590c2139c41a4883912a227449a8897126513c622184410fa1138e27184f109d623ca278c88309c7138c2788884975b012c04740958096096c04a433d85a20cf4153857905d52b2621f876f087a1db221fc7770fb210fc3f441d783ae2b4c2a98ac883af15ac2aa8afe83a7075c0e94bab80460fec76a4b7b82321baa5b8c6e51aae228a386c0210e190c0e0a1847908660c0a5b0c4870b8e3a6259bc5c717e92cc60a18d071cae1af2590cd671ad529c601f8c790ab229c2469c03f07b6234a58fcd7102263022289c3d5027231ec041800f0cae2d2c3648512945334dc451845707cd074e0e9801e882f12346a98d5a835f17bc1a4846c835b1c6c0478049082d00160d78005035924c625b8b04827b10dc09e8cb0913728a4520452597de2e7c29246ed87ae1bb244ccd910535225e2758898912b2254498889709ca226a498c4f309da24c244ac4f509d213bc44a4a29948612dc5144aed87aa330a56dcdc51aa12b560108c9894e3355c6e6491d99b606aa2e0c099086a008c48e40c79ae219343328ba1018e042c1fd85c094db3d2c6f74a17821e1672304c0390c11273e6e582e486c30b3c15e435f869632f2156c361055a0d7a497c60d125d26d65bd8a4c936700945b0493f83da07d452c493b83f63162333c56b15b507fe0ff8666926f08ec6ea490983c224da394c563121117c61f0872882af055c2f84921847e376205ec0bd1a2d1c161ee87048a830f742a045c18046170241bc8371c96024a48ec3fb1236347476a491b890a306a481c023090a032c5d548ff8c7a30fa476c0211ac231c2474c6b31e59235601f85eb11a715242a28251098a3332468c3d51965233e1eb803908f63292466c3a507e5232e1ef807116961a740068d0091831b7c1338846917f154c76948bd826e05142368a9a916b14341ee8e6691670e2476048b1820e0f8409c82fb0c9235bc000800318f522b63658eba91570944645481f8d96207c36448938042358243cc675028d21de0f6892090eb0fa46a58c7490e331bc02482631d3a2eb2433c6cb087637ba3d6cc6f0dbe35e23cdc1ed19a518261e78a6c8b3b008c24280cb1905156e2ad825316e1100e2c184028adf00fc5d4453387c234c20cdc19b0c120672222c337112510461d58eee868b171c2e78a9e865b2c841558b1e854b0a9419688d50c322472196c6010c1a234a152c91911a2181448d426984623b62052c79d0f4214643cd408981120fc425280a51c660f141e1826915520ffc55785610b4635fc4764269894a38cc1ff88eb065a0fec1348b0482a7054c58a8b1b0ade2b420a9c153159e158456a42698b4623f20a9c5690aca2c5a052c089093e11c41e283c3078e02944e08b071b7e2c3a052c2690786022424f82a5160610241e389bb07e2054c1ff8445014a0cbc03680b9042e39340c9818d13e20bc411280ef19e2286a052c3c302a602241f882a5078e)) (q (ReplayFast.packedGroup 6 0x1cb451f43db823a30f2183c56717d50a462e785230df63b2a0f4c03707aa0094707829107d2362c0f481f10d922d2c04180af0fe106ee2938005060e0a2a056c563037502a621a8710800702b400180a883c700fc1ed8c7b00062d320eec1dd03c6007a40fc34b03b5203e1e788c28ffb0e242198c5a8feb158c2cf8b71133602c43f8c3371c791fb62ac8b1486e70dcc31a45a181722b1a117c5a114c208bc53545a1846a16823f0c3cf0e3a299a3ecc269117d1ed615a8c0a8f6715cc6e445c1935e173c4dd42278c1a089a082c1050b811dd6013877483170b5c0c5434385b20d0a3d8c04b12751ebe1ed88d48f17009c7704781821e301a3bfc02918451dd611c8efc8e4f0e2475f45bd86262db22c9c5930b7a176a392c7250ace154457f472595fa157458c46c78d061b1a1f6c3ed15551c7e4cf836186c22a521abc4ed15550cce2f4833284d3278c1348a8a86ab0d54561835914690d561aa835714650a8615f82a08e332dac22446538ad6194a38bc435116514c65a586b30a611c560108bae8d33123434c46ff99be1b2237cc1e7018601922c5c1f50b151bbe15a8b948d8b011c377442d8d8a10b236acc9b1ba11b3e21a810512351b060a680f08d772c4c354c24316151a96354810d0d490b1e2aa8231058e094c0008b6e8d2f0b6c34b427f8aaa09fc77846a9946e1a9408d898e8857203c213842b11751a9e08789aa8d4b1a94085810f13611a9651b898a867f0d0419f80928d3b03047a740b385b602cc66c80d88ca7194c03d4319820203e64c680f913050b36166831906fd07862a281e10a911a661ea881f07d5122e583893114e509a61298aac8207040c13489a4820709a408140e189160384651469783aa0d22348c3d51b4519ae49389290c2a2362315c56b0462351a29dcb4b0a1a1a740068b62898f00e438783d7098e14ea2ffc2291a8d04060808a088bd3040408c8a0a82db0ad4158816c83930b3416a81c88bc310cc2e38cf683db07b4012858a8b7300946b644eb807201542758e5a85cb082417280171bce01aa2dbc207053514be286852e8b6b08c45ab86f70dfe2d2c5f98b630002377a2d2c4751bf516861158a888b3f34dc6ae858c8b332fbc48d41699b4a05a22c8cc1107c9163e01782111dd511761e7840908f611722c5c037121e19545b14589890a2e9a2c3c037152d14d611b88728a5f153c6a6452d8ec614a63b982830ed1062e0c58b9a86930d2475442a18b220c1c15045098b32333a154c59905a60aa227ac5cf1de113ce5d189208777085c775439188120efc1dd847b09e61ba422d852f0a6a37446ab839089e710241dd86b90d9e14b2102c205008a010c745420580ce01a41028b4889e30dec42544cd813219aa22cc90708462452228c4351b79110e04c8baa887700dc5d4441f8e8e1a7a200c3ab1dfd0cc62a88bd2863b094418dc71910e50c3621d88b285a321cc5a18b56858f094c1f08690856f0c940d0427f87a61bdc36086ff0d2e2d2c12985f116c6021c14482c30662002422c8e410b7217a20e0c3d31696094c2f88b63010e0a2416185b50662002422c8e410bd106ee0658290836f009c6a440e18df2370a02fc7e70fd217fc3f5405b899a1aa402f80e106360c741688d3f06c62df472281c1036e06ec02d84f2837711442cf840107ee343a0dbc3ff05a20384186831b1a7e062c1b1805f16fa06dc0e082c70d520dbc1b983191c5a110c18e841f04fe2a4c15b89ab09ea06ec27844f5820203c450944f190a2214c20d8856883f0b44070830d063634fc0c5836300be2df40db81c1058e1aa42218e45083d110e625844284ff038418c86a9058e09fc070805f058e1aa469f82d116fa06dc0e08e4506c6062c18d830d09e213ce625806889e3016c3ea87e5083210943f08443803e03c46bd427f84fe110a276ca8b0462267a220c5c7125106ee0dd88690c2e218a0ddc61d03750c0618089ba86870d0c3158384887f0bbc62b898c867b281438b4333930604144dd405f899a038418c805f0b420b4421f8297805e11020cbc10f170d017e16880d701c20c6c18e8197056e017a081ce1b1369017e070836f02060a5c199805f1346381419e405f81c2017c18c879482070ccc08180e11a7e065c18d831d056e2aea19eca8f04562952177c119021628f20dac02703690a5e35482c701c20c6422180e106360c7415b829685cb082419e4297858e017c199810301c20c6c18e87c70ed61f3c172818b05de147c14b87f085df0ccc081810b14950b9618682ef05ca147c55d42e58fe21ecc3bf86130b1216dc1728dcb0a110b1e2cc80e105a20b1a02fc0e105a2017c2cc82c789e216ba148c3d510e9017e02f86a905220ccc54782d1058d0a5e21287d28523038418d831d056d017e16880d901c234fc1b1831900c6017c14882971db50a4607083191a7e38b40cb833302060c6c18e8443056e0a4427644f186e6035a276c9c904562662221c7990f3e10943cb43338d520cca134c26913690cce26680e106360c7422885a1063200bc199844183fa0a5a199c0e1066634fa21fc33301ad0df61ef8cb8867b00bc32e806886670d8c5a443018d7628f2163c0e106de035a15bc43f15910a9e0828101139906d608c8d9b0bc202b2081c0e1063a0c6429440e185a2040c0708e2303fa0362070c97f05a2) (q (ReplayFast.packedGroup 6 0x7945288029004a0f3c1d8862b07922c621d8c1e514a208a40148025079e1624584435d8abe35220e1c0290dc900960128a8a8207000c0818d1e804b00941e7835d14a200a411481c3076211743158ba7092628b467583c9161d0ec61e783c90c560ec20e1c02514a208a4662802906ba0f3c24b845d174e12140e18bda892f0f3c2c4896486bb00941ae83cf13b200a4114862b174e27dc2428465879227c222ec3cf0d4100961ae8003079e144c4be8997135211944dd83c9138200942b5894107d2369c6758be70d92260c4de81370d7e10dc22e446580060f3c24283e70d921b3435f8ba1136625046758be7137a04dc69e44478ace125a1d8ca79198a25aa1b5c3cf004218aa1aec04303ca0d741b583c915a10dae1b58a2d1cd21b2c3258cf3079229e21b5c36b09361f8438e85730c9233cc273436b91a229d401482291a9215cc32e435d83ca387c468835d14c22b34014867486bb05ac0f241e988ca28b20dbc56b046206da0f2c003133d010e0218aa48377047479c40438a72010a0b5c2310ad631245284043800614dc4d140318462194a012c003132e00944d440038796000a002c11f195d000e552816b0376001465780751062047c51680030172278c1e78d5b0d921acc270848d006208f465780f7071e38640218aac837729dc0b58005037628b44188a8b079e210c54a8245106506ee0028e05106238e44f18a8b03ca2a520b5c16b0fea28b20b5c8311c72278c4818956803b10cc23a8c0f1bed0016552800510ae0f3c00e81e9037613840b58a2d091a356c36586cd174233fc1008945079a20d417f89f70a4a27aa0b5c00502d50c1e1ff82e787f61db20b5c16b10ad07a600e800510ae0b9c51689d9017207a2173ce3913b100760028857037629440b58a2d14ee007454541e9993a254a0ddc00510ae01d4001816b9c72278a00ec4b7091a163436585630456043c00e400594ee01d40028003007e158c40784c51b1609446c08547155902c625b801d87f6111a002c03f000a007453b83cd09c203742b1880f0162215c08f83cd09c20374552885714a212dc3b8895702360382058c58d0d9a2e8427083e3071e01441d88b5f0f91007653b8aa501620014481801d10ae2ab469686cb173e13d44ab80e1906a2a5200ec00510ae240c00e40b190ae001452880b10a6e215c08f8965106a23444698b0316da1b02058c0b10a5609d40f4856716162fec3238b02816314ac0b88055060e358c5578bfb154d007608f8953106a0ffc52783fb02361db2002ca8b003a29dc552803f0ac6203c2648b710b1a1b4434a86cb0d0a2e7c6c5859f066e02c40b883cf14a208ac0f784b703760a2c00280e1057e12fc1ae401d85ce007453b816b1206161c56c416b90ae0b9c00e8a770a56240c53181e90ace2a4c5fd816a85cf007453b8d8d007e310a00eca8b003a29da0f2c3cf0ad60fa43658b9f06d500761e7856b07d21b243598db7098a2d2c69b8137007e362c12888570a22047c4ab8aa9005a01fc5d98249029203c400c801d05ce08640f28ec890af0f2c4188aa489cf1ebc53e405789ce015a429c48d145920c650483cf0897112c6da436b8236173c75283bf06d516661df85988fe3112c1f4479b93fe02e44b846f9957629546a789588cbb2a9c3d78aae8a9b173c7838ea4838733ac58141bd8b962c2a021c2090d921b4c5a5868316a20944149834f0306030c639801b0086011432e81c3170206f42a644318da61a0c36886950df1000e289899f145a2a9453b81a907f6000a0b5c64715ad000e24983cf07ce1b2c5f783810d9a1b0c08780c91a5e000c0b584308a27144c4cf45b98cd225aa012c0250f35144e1e587f10a26267a292c2350b9e04542924513955628b455285b910a6215c528851310b220c454a485b8b9e123471386cb17de2e7c6434859906a2a2a289ca2d0a26214a42bca2d091a0f3c4218dc30d961b243318b4b1a6e04dc5288857152a0494077809700561e0242bca2d0a2700fc2898a0890a7214c4f180b91515214e528822b13c612341e78dc30da61a0c36886950ad6043c37c484b954e34ac4f146f9805a01045f88be704a204dc14386f902f920c60878830906b0904419c1251cb920c614f80028cd327dc05c8ad0800712341fd80c9164e19a400145b9945a16e43facc9d12ad13d611a84f48b73295451685b912b11fc61e6899e8e530d4c61a46ff80e635121b8c23b06e11bce6cf8e528dcb0f3c2c446a188f62e9a33ac3cf00f22e9c32484710e3914de37f8e5289f314342a9806f005208dc6c38bd30c92192c43388b2861b2f4c186864889d7312c5c944cb846228aa257cf4301dd12662b18b4088971b2c5f786ce86d71b9436586c917de112c4748448837712dc0f781ba859310cc23a844884af08541b542558dba199400141f180722fb424c8469026e101c0418b8d1b3107460388025079e0e2436586c916961acc2988b511a6e396c6cc8e0d04aa14dc12b80b103e21a7c2dd82c880ab01c40128039079e0e2436586c90d9a2d2c3598ba116a234dc72d8d9900aa074419b80b103e218dc35086750de6132c257869f1b7210d40a342c98c6e10d443c41f78d921b343598ba109d5015e394859f066e356426480391b021b943668ba10da218e43fa825903ee1a2c02b82c909f11c4623a8da08a4f) (ReplayFast.packedGroup 6 0x10e021852b00a20794008838f00aa05440ab80271b9201dc32485310a721e6a0abc23f0172082401784b919da24840e38297097625fc0d2829509be09cc28382b10a123cdc2d7415183ca009c03b864b0d962a2c4ce804280ab3d640f240438086015455541038a72079202ac3c900aa040c0f281191611040e00881e518ca080a02ac3c90206004411f80b9041207944fc8b091b3619243258b4b0d962d44128805509e633b202ac055078228b2081c3c90205044605c89e28207040c0088c6503ca28b45df8cdf0c91040e0088c65145a02e44f881e5079e12345d240c5851a0242021caab07922aac0218ad31596031408189e8818b00440f283cf19ce055c5164043955a031402181e5079e04444fc8b0902a228b46758711162105460f283cf02d605ca088c011022228b467389e2822307941e7816b02e605440888ade82e7356c365864b1c5e08b454a416b82e2004425c81e5079e091c2eb82ef02ae1ecc5854157804e35520a8c22d1531031655583c90189033e5d2807708e21924325871d02d62b32062c0c51552033c565810383ca0f3c08c8d9b174a192423884750e3a2b32067c1e51b8e1b2c3258d9b154903160628a2d155a00440678ce713e9033e0f2801119ce27c40b989e8818b2aa455681e5079e03142b8856d09262b2c54983e71aaa1b2400086b3072a1c3c2628d351599031679481e4817f055c1bd8d7717da3acc0a885a91e4e20fc269854a812b10d4763405782420ba4078405580220f8c1c7802f04123a146278dfc804b16cc62f401183ca009402a809500221bac0838d7500420f3c46784851b6a182436481f7019e03145a58e0b133634dc0f584448023025402a80390022337c47f401180aa00940088d8300ae0f245404057812a009402a80211976004405f81cb119e28b408181c314fe158c70580571ab1070e04a8055002200941e781f109361f842b1856d150d040e0568a82817f009402a8d83002229ea04ac02500aa2dec02a8021004a32ec37580f71b06004404a81cb145a02fc08181c30792298a081c055020602fc02a80250022008465d86eb1b0603dc04a81cb145a070e62089d6817f0154012801119c6008465d86eb1b0603dc04a88cf044a299405f89da812b2a0453489dd0396233c5168a85093605546b2809506ca0dd44234055838601540f98011079e295c3d78cdf1bc6297a0f9c011004a29c452e41c391a201520b5c3cf0cae1ad43658a2880ab05ac008805482d714e40b541739b3e371a0b5c01102d60f2452a416b80222934008816b14b5051e36580df8c963182008c025079e070c67f8ba10d9a36d401281c303e6382c1e78cff0c7a1acc6f084e909922e8436683e71b3215b401c806f00520e245a586450dd6338c11981730396233c205842106ba22845a88337113e1a2c34786890c6e19dc3558147055a037c00882ca86bb0e3c0e180251a2a0f3c0f98cff0c7a382c5d086cd07ce0f8c02884e1076a1acc6cc8de1098a0d740e58a2d119e101c1c884571ce6119222bcd8315590e4601286f913ce314c55f435d89c2087444384e30b2a22342108804838714e40e14203821628b2100cd911abd070e0128201040615642b6835d0216040451681c307922c244b28b0b01722fec4f888d116050d760128201079e05cc1ae802900ee192435983cf174a13841f1838f075a0f244b283ff01721f14693803f13e10d761e48aca8407009427083e3071e0eb43e54201804a345455541c3804a0f3c5458173805215c42ff408d87fe088c3e24025804a079202ac9510172275a012ca51011a015401286f3157100960148025157205cc3c4895b157a070c03b817701ee27946178a0c838700a46b041738f12233c4ad40558402023401283cf154a070c0b980551b69070e0468201154a00a40e18e6b1add070e012808d038628b41018f671e76255a101c08d0402070c11b852512d5070e0e18aa483a30d741c88a2c80ab074402a4201811a00a401283cf0402124c1f386cb0c9635bc5524201945a115c100845d0406347c11280bf1559080e1f1838f00a20ebc51687cb0aba347c11282331d0e3a24101445d8a7227c2100c3cf040200a44f88945090a3cec22e8ba688af12fc0148275079e16e422b823701722cac5d3445792ca25144b584f9092d02360f48aa9079202321c8c3cf00f22e9c3248b4b0d662d4469b88a304a2115c1c88c8b092219d45894391879e2e9c2738078811b023400185250722144a292c525046e2aaa292c025042e00a400180790c922d2c5a882511df1144e01483cf12d608dc6c38ba709cf19245a586b30cea34dc451845712cd02361e4808c88bb08cc4f0408d804a11740468d1f044a08dc1198e87153a0dbc101c29d0532080c12f8846897f000c1c8c3ed1a3d023625f8ccb01720f3c27389790aba25ec251808d12920e444b98155011e00d45904391879e0e2423d83911dae0f9a273c0b900520f3c11b877f174e11c423d808d12ea252c0aa808f006a359a25fc0b900520f3c1378d46892f332c4b6445d804a117425f8d1e88bb250c10b84e704ea00a43348497046e159c626845d13f627cc1bd8c8b1aee3acc5f6825d0b5220fa273c029079e351c25fc23713cd125e4fc877f13ed0d761e78520804b2a2c0f28a51004a00a4114835c876327dc6758b0e804b))))) (q (q (q (ReplayFast.packedGroup 6 0x27a4240c3d5004e040403b864b0d96397c56744799546051c23c89c10006114c57a83b1004e073c1ea83571a8d11e64cf8aa308eb3184232c64b0d9615ac5e144618ad60fec242890c86c70db41b182bc86d312143f2420587523bac1028e110bde0da4280863286a3047c0a6835101dd117e0a68457824206721a8c0bd08d505d62428174866b00a419a433980062a820f9c43703e5051e0f28086827f046408b8ade810f051c545403d87be11e42198de5007a1b6428688ca807b050c2198de5022a1b643718b4b0d7e232c3418d01027e021c22f850f02fe00f46cb833906a1111648189de86d738e40828a10843b08dc155417587f605d20f5c54f0b35051e0a38aaa839f157c2b88b191b262c5201dc6950e122d2c01d4147839e0f2c5518aa708f6051c4cf41e9845608c44cb41d187ae1a8a0e7caab154a2a8c0e781d1154e2a8c0f481ea812b025450441e98ad637dc3658b9f17de11d47028457152907465538433154611d42b581eb00060744222821d1542278c38d87390e6e04dc56d81e9155a178c5eb421d843a03741b5893f0f191116001843308ea1ce439b8adb03be2a841fcc27f1b2627e20efc0dd0fde28ec52841d195462a9c0ef8a5103a2255a1b5c953088a25a20efc56b1bee1b2421983d106d6000c5288aa1155a364c06e81df1551001e32b80070d3d03ce1fc80f283d7267c5518aa7154a15ac0f5445d819603244a6445787f6153222ac0031341111e69181ac87b7108c477414787a2051c6e140438086110a08ec11d1bfe0f6a1b9c4a30bb20dca222c4b71589037e06f86b488570fec4864417888634740d5440b8aaa143439c85ba87fb008465a416d82da2e6a19dcb0d096e29d20e0c6d103821b22161c253117d09fe01683a90e25070613f86950e1207020e7c56b095204243f2403b84621554286825307c216d41638b630be22cec29982c30a7a073c256803b06761bc21dac67918c5091e123892f11b90ebe085810f1395074e02685e507a2120436481d30a821afc12884c5172e11841d141d3809a157424083dd0bca1b4436485410e121afc2628c5507460efc0e9426d84da1ea219bc42b066d0e560018ac68723000c57c438f80062b7202dc05b192d07165ba81c4848f186412341b7879e06da0e0c55503810dae038853a85cb00bc17243678bfa172a15dc2bb1d2d0d860c9806a86bb105c516434d82aa3b3a19bc8b710210bbe2c083fd05f9016e068805b1c022d22174cb0504862c320e2cb83104e071213bc61704ed0b2e6128f1d1b5e18843ff42a7854e04044c342af925624a430288d8847f08fc157861f0c1a1ffa162c7530f3e10a43cb42af8fee182c3fd42978f6a3d22146c6310c6a17b460142778c3a188c47342598cd60964496861f11b9096630c86170c22236a123c6010c2e237a11fc7bd0f7e181c3e1421b8042086a119c5eb094218ca10dc03707be243c32a808483cb0f340f241f9869a36220f2c1e5154507de3268ba1121d07ce09b8b8e83e3032c4ca41e5879207920f5c3d10b4907a61e88b8b07cd07965528539133d0776083843517bd074e203845a83a30f546da8d4b10ed073601b8b6682d305a404741cb943231a457841c7945a12a424187c683870f540138520836f0f441ea89fc835309842f68367113106961308365053105d6219811b0b2105ce0e9821a82d7085c5ad806d189a03440698b491e4e13aa0abc67f0d79040e0148b4c81db247463540af8bc6234a021ccf5195900c600c80ec80230ffc111876c80070794001810302ae14440b988730e3e0e3c1f180310086040c0f2815706d605cc439823902d602bc78683cf07d2159c28e802118e20f9c0ba8a2d034a00441b781a90c7a2d2c5a88aa904a2082c5e841a9871e0f8c0188043020607940ab836b02e621cc11c816b015e0f3c1f485670a3a00841f381a5044a00e45ee805303ce0a541288b510cb21adc75e41a595122a4c2ec83af0f9d05ce0f28893020505ae0f2810302ae010c037801100060f3c1c48873044a05cc31f863d17421acc3668d991bc20fa469683e7080e131428a869f08aa13b40e58a2d02d627e46298b1082e707940ab810310e61444001871f02e6000c0f2810302ae31c443980390042014c06184ed13c60dbc170810082e707a40f2416b93c61ec46a040af83ca21cc0108039002206a41e786c90d9a2d2c5d08b511a6e2f740298277039a02bc19b81f9058a0abc6c1868d04b1055e55583c9008504463258bce820700c44ab4043954a079408181190085040e018810312c9033e0ce81a10d2e0a62021c8ed03c900c60888157019e079402180310a220144013836103a1055e0088031047608240ab8111002200c411d81e5008608241e78bbf0c92192c5a586cb16a2111c1288f21155d055e7368a2c82a308245b940cf83ca05440678157022e2a52067c0cf02a1055e01880110412329a0a8caa903ca010c2b18dc882230444018405583ba137a018c1e5071e00c40a880550232040408b810b15962a2451688d1159a39640a680bd188d054601880430a2200440f28003079e0f8c02a89e9004e042c5168ce706ae075c6a340cf8406079202ac043036e0792018c04300aa07941e78031004e033a02ac011008607941e783e3006227a46e481d719ce3d72021caab0792010c0f281191549) (ReplayFast.packedGroup 6 0x264511825d14490816004899f005a04441dd81ff040904464cf81ff01ba2a941f48009073604445718a4114b220d41e68a1e822312140048a95048220d41ff819702220fd63658bef07f61e5c226851f0fa50e6e24283f5073629021fac0850d960442042c5630b9e2e7c0428a5087d300240168e07154a03741f48ae3149e121425b87e30942177454f85c70fe50fa6554856307b722b45f78485079f0fec37343cd8056020a1e4c3cf07aa27ba05fc56b07aa0fa452886cb173e02fa1dfc009000626dc6c989bf135215ac4cb81e905f207bc09d428f808e00bc1048e7b09ae3ba20ffc3cb133d068e0d18e511e26380202dc05b041200bc1ba8c4f051e07fc774405b841200bc6fe8e8700b50ede15c8e4684bb085c626837b191608cc12e85a91dd10ec62b18e1481070fec06480830d9d08061b784f1046608042ea888c856f04e4771420184020dbc27884a1056d0e6e52c801587f60a7c064801484030dec2f584a10401070655b81c086e733ec6f740098012255a072c0ff01c904ee27b8cdd050d03961e9850d00e6039409d82fa817f08ac24c400980120e6c1e58aa51206278c552833917c20dca004c00904ea0ec405f439b8736267a1d8c51107190e6e05f800908ca318a1c8c39b08d10e2e59a8d5e84e700cc00f416f84e60ae406c816e86d7097c6ca400980122a2a1a8c0d50ea500260048956815b02640a280e30ce636c2004c0ad00120f2c55242958272283a0f9c8fd07b6206a056c003015a2a82088c56307dd02b60888e1706a2000c55089e3001204444cf8aa5015a02fe1f181e5155502b601080bf015a2aa205fc3d5017e0e2c55340bf817e07cc5a586c917d22aba0f9cbb704a22f8a0e9c3911b0d04460048295133e07cc0888339155a0f240e9800307c60f341db83be8223267c0f9800302220dac7af8af686d7267c0f9811106d629141d88df511510ec638d80cd092604dc0af870d14450dae4cf81f30792267c0f9811103a70f4c0e988a91485074e1f18c6714590446556833907c60ec40f28003079a0f8c0888b0f163620e439281d28223375c088836a879b2f8455041f396120f4c0f988a9147907ce0018aef17c2375c38d8b0303e6286a1dfce9319f2342c15a82b319a90ec6251837b009a2f847498e910b5232fa14ac29506a3278c4cf802106a10a5655683b1133e0efc4f183cd0e561b245a5802107a6351c1128e0f03ce2edc12883f506de0a521fac3d3079a1c7c6a343cd8aa61fb21d8caad07620efe1f181e48763278c4cf83b109c22aac1e980211cea34b43648f0b0d990ec63bf8aaa872b102421643919a7619321c5c021107211ec5d382250d9a2e843648b4b00423cca1b5c10118e10026004836b12a9095672c825486d700241c5839106d6285c5194391801214e44d4438d87c6021a1c5c00908890d762e783fb06b90e1e325866d1d6235ba1c0c15f0e3508d65f286ce810b08d4628400b801602121b4c0d501921d3a12dc04d1b1e1c6c12d8159070d0d3669c82918dfe1ad212ac155011e00640b08c2d1eaa2db42c0834c834b079c5b9411d8b9e046c11a8128820b08e408e40839a3a340a00ac10f04aa0e02004c957034a0a441b980091c720414504400986d20f340048aab023e00141e989e314a22a5401b84f5046a1bdc37e8ab716961b4455780831bde0dec7764009823e0f3470380151cb203bc09b8aab0aa60f4c55384331bee1b245a580090106278a072c50d086a0f4c6f78adb0d961b241c6838b17de039422488130b9a17142bb4373942e28b21a8cdeb145906961a8895681e3047c0a680ef01e206945b6846f0a8a134405e41a5823e0dbc120829d034a3bca1b4c903020a27421a8c3511206278a1a8c0031542385c556429188720a440b8843f0a7216744a0434593ea2b844fd4291800614e44a089b7131a0a446eb890312f90a460828982807700ec630426d805e3aac032422d845a30c2102c00315dd077e11880790077194401d8648804b079401241cf84a6146a095c89119a2209c5ba88a682530a4437d83bf181e0f92012ca8b1556073c095812915460f2c2fe8e050bba15cc3fc8345040a1724023858f15d239ec0124129954604ac2b981cf079617f40ef8369008e0dcc5f0827f164a129c06e8da504da24940948e2d09160d44220437383be278a1b4c573079617f44f1804119d62c94253826d025238b46d28be71a46247c1a889290b8e2bbc2048b0286a317f479f8df11b120b2a136c5fd06ce177449441df8ae6020419c826d1b26077a136c26904d90d1600185730bfa177410287f90b922b9a0e7c4791515051e08c85c718fe1e2c32783bf1e2104ae0a38a9302560f2c551839107fe2c2c1fd87d50ad607940e742058ad60d143fc414783ca051c250812b07962a8c6758453040a0ffc4f483b108c227c2102c147094204ac0168351040a04ac1e5814707fe12845518369065e2b445658acf090a158c4864369828e04ac1a883cb154612841b9836915490dce2b581ce86a32a8c09583cb028e12841a883d5000628642258aee8257079423c8a9108f22a8c0a389a9152633ac4f48483072a128409583a90d8a3844207840d09aa133c5e48c930b0a170c4ae8b910ca23c54569412b804e128433384811dee14e46d6895d159604ac1fa837289070e546758bfb1b26)) (q (ReplayFast.packedGroup 6 0xfec2ab890c82531544094411194fa29e41fd811082eb2aac1768b16829b0f141bd8ef51c6e00ac0a68167887625a4176896a829b10ec4a9402b811200aa0a4c3c502922c2c5398b070aa2143449882370e0e03dc080813f06de3d1a0a4c3c506f629cc5828b070d0e03dc7a38100828f18cc1af863482770fec09d826f055504ee4b98977046e15440a3412f8fee393c3fc41298a1a08dc3c54125823203b2091c0cb0e29047e32b86b50d35047639683fb019611cc1ca41118aa2121c4864109829a117c6d6846d017a343207fc95f03be25aa07eca6103be29e2078c1df162903961e281e481c30f1c01640cf9556146c55040bf841600bc5aa8e7107560b0473283f3008a127461c8f2f0b4e395204ac9a9138226f404a89c48163084c59c40ab83da259204ac2530a1a14fa001c0030ae9021e0018a8c810b000c559408380062ad203fc49b024605240a6819a80f32a9402dc3c3005900f60018ab0805b000c551401d9382073c4be401587fe0cbc3e84009834e007a002c37b019e357a001c3e303ca2aac00284750012000c00283e3002a02e40128a33092600746c9837315a5007600480b907c60094519849307622b3a00ac01513c5000e00a8003001216844f74015802a00b400e40158012001400a83e3004a33045194015802a00b66608004802b005419c802d155a28b40048209189a0a3a016c0051a5a1b2c3258b91001200541048005145a329c442401587c6002400a8025067200145198a611c3e00a40168d9303ae124c348402d9a2a2b3a00ac005002a070c00a83390012011c00283d5005a364c1d483a1098a28b401380790ca2192c38486cb1df62ab400488bf11562aba016c005004e01e432586cb07aa397c5544015800a01d41f64005800a0e344cf80150006002401683bb154100ae390829a802b00141f1801504ea021a00ec00907c609d404a4015800a00544cf8a8b0796002402383e30172016c015810909521ccc39a803d195e08f463980f70f32030c1f386cb0da62fbc341807f0106007428e82c8803b300428b801c8107002405c8a3f13e62bb450e883502222a6a03fc9f11606342451e403d87c612a400481090172016c06e87e30916226c17f833b02861df40b3807f106a158c2b3803d15c501fe1f586cb0d92198c5a58c851a0100ae00483cb008e00ac657823d18e606446fe402b9552002405c805b0ac600aa02dc3d107aa27ca015c02b001200b470383e50d962a940428a948057121423d8b02802b001400a83cb07c60eb40e38009071a02e40db83cb005a381c0018af115e62bbc56e856302e9005600489a9137e26dc4de80b90ac61b544be4005800a07fc00a83e300120094015848500b60104545856b145a000c4cf802d04fe34cc6958be71432058409b80ff043201945dc80c30cdd016e1f18009004a1214229805b00fe28b419c80471b260ea41d084c501060fe41e988431bde1b24004884b01ca2742041c3d51b861b4438482c3155901fe004897d08aa163c1ea8d9303d2370c0e089c280b700242428003158e011c6c983a907422b4c2628def0da21c243ec402b87c6002401289bb15962f640018aef008e364c1d4827f07422c244f884c51bde37cc1614015802a00140ff805b151602ac00480410ad60f8c0128aa5090a0fbc3698683133e34cc6958be702c204dc13680c302fa03dc01580fc80b707fc002801501562a2c552899f0012016c12288330ad6121403f823513a101fe2b586991411016e242856b07de1b2c5f78b9f1d6e2a52015c2451cb9005600281ff002a016c1ff80ab016201fc52c802b021e0fec041876d024a287a03fc0ab0012121401680dd017e01fc07b812501e203841fa8dec81e32bb45088a0707f608ac25b88b8817f158c2428225017e03846f689e307c6002401284851a56065c21840e1801229844f4802b1a56020c50840bf87822a2c365810f0b3202fa058c22f00b602ac1f18009004a121401680f10ac6092403f812f1a5602c407089ea81e32b3c52c8ae30ad60472070c5cf022a04a2058c56307aa0f0442d86cb14d6043c05840ab87c6002404ac0251459016e1f18009004a29cc5828a3d1596122c11581ef0ac62f646b98a6d0da22c2434a8639027500561f18009000a00940ff89a9131a26fc17c89bb03d2123453689c31ae61b4434a8639077d00164cf81ff002a002405c80ab0b1e0f242708aa5000a28b402d838f106a2b8404a834513a2159c3f8409581c2000c2b38af880b70024055858f154a001405c83c9195e03dc1ae4005801202e42c783c9047a0014242805b012a03c202dc0090aa637f4556836500b502561f286cb17de0252070c69900062862055caa5001202ac08f80e1090a002410480b90346090410289d513ea274406483fb0d9e1b7436183711cee27ea120c0090412158c2b38371162d08161ea83eb0d962fbc3678a08834728d44f58aed1429047e5528485001202e44f1811190761b2c5f783ce8157002411e8caf041200b41f18e0705ca0eb40238c7318ba064c0c8818503463ba4149834b08d900564cf81ff02220814004802d0776000c53780ab145a214c00a8add106a0f3450c40ab815603c6004802d1c0e2a52055c3db0ace154c242811b07f60f3c1ff86dd0cca02ac078811f19c22c72055c009005a294414f802b0156) (q (ReplayFast.packedGroup 6 0xafc150814106b5020e09c83870cf60ada023c781012e10e4244813502fa0c4c7304015800a020a005c535186e0732002c047005a0f1c01683c3154a0054002852b0102002c12980c9017d002e00a83e10a5602044d48d9b004e19243268b4b0cca1e04134800a817f10e41fd83ff0f4e02543ac400187f6043c064865b0002032459840959d5e09c415c86ac802b005404a89568163042c5df814302ae193a055c0d507fe229204ac03b184e011a036c0cd09122c7a014c07502260c0200ac051002a00b4017803b008e14ac03c8113005202fc1d582c11cca00d40618d07154d00a601d8047005a2d545548aa11a42386200ac06d00b600b44ab803b008e0014040852b154a044c2448aa9042e0eac03580c3012a00a46b7864f0cfe060c1a78014812b2a945548095078a29e204ac3ab042e01ac06182f10076011c002850d116212240898075004e35bc327867f02fa04dc68c8a0680db039401d8aab0a5e2942023c0051459011624e89c4807719c4016401585363cf41db80d6800b0394002400d92be191c563400581c2001455540078c8e2bd2002c007000a00341f089571516094c118831a800f0014286800d005a00541f0807100f226f44a089a9086611cc01b8c950aaa025432b84a5083d0016002806d001a00b400a83e10416329c003803b0872011401080470bba02ac2198473020a3c2454f40ab95363c045894045802a259c02284a5073223344b1403b800e00b403680050416329c286800d07c200ec010804707862b7c58581bd04720cc2023c37b1abe0a6c112831c80770f0c4b24007805a01b4002820b194e1434006801500e201e44de8941135e10e437685cf136e0e9477789c50bba3c0a002c50d001a005403c8005000e255c0558a8a800f0f8403889bd128226a44df8433192a001c2c5400580f20204036800d005a005429580050076011c1218b0d1626153c2e385a3025d011e11d84a5021100ee0028079002a00ec2198473020a2a52022c96f12c206ec5e58c90807714345868b591535001603c850d00da00b400a83e100e214ac4de89bf086611cc2a7803b047600144e281c50b8e17942d186250e5e1a7c3a585f30e9900162398439094a00143a380f7044634a201dc54f002a26f423984330872143401683e100e217044d7803b138a17742f285a30c4a1cbc3a4869e807710cc28684a506f623643a385bb0dee1b642918309089100761e18eb91abe259412881e70435005e1e1896501fe2b7a006c0e1002a01e400689c104862c3a006c06d005e00b4295800d042210441d5858f169e005c022400d80da00bc01680150a5600341d380471e82384c70e80b100cd003603c800d0102005400e8aa7086600ec0a2401d936e26fc00e89a8801b01b4016852b01e2003455540f184122d54017841107560532006c02d00f2059c286806d16aa10e400a83e100e203f40a8825107fe0fec08c816f001a06ac07886d902421cf42dd416f95e2146c58640fd805a01e40b3806d16aa005407e843302de2b742f38ae282df08e415540fd95362bc45868e190b2e03f20b3c50d010201b45aa801500e226f44db8e21023d05361608e71008b2fe40228f2f1871051656785e7158d03c650c851b143d00360a2837d0dae00345a2402587f6110c68e844c802b038401683c5133e00941298275002a0f844ab8357063502ae010858b01e100960b88081133e02ac0128015805a05c41e3801482930e0412a412b87120742094c02f0255048e15982ba823f0f5c3fe40cf8a1a269a012c02500ff10ec4ab4025805a00944af83e10a5609a409140258e162a941f0807f12ae048c0f8810104a222140d28d10802b267c055801504ea094c012811f005e033c13a80251c3a079c163870a819f09d4012803b078a2c545b28af4802b02ac0678129087214ac016849f017e10445498487002904a6295802d017e0f0c56540cf8156267c03c802d019e04a45678ac71c321ad43258c7f078a0d5a067c02d078a1c2c5548b55019e009c12881eb02a22a5209dc3c31549042675c837103f60422094c3a71dfd042679e816e81ff032c11c899481fb14342a78239185500162528004815728b4036c06d005a016c07e81090252267c12983e1015604ec014822906360f1407f413b92a6367464a40ab815629ca094c253023f0eac04487a481fb01b40168109133e03f42ad8aa881fb009c1e280fc821301b454540ad959610ec4af406d805a016c4cf80ad02122a941e2806d07fe090c4b3856f02320fec0658af10eda1d640c988cc80db0eac7268411042e01b4178802707e608941b0818d01de17a403e86510dfa0aac3818b0e821302b41e2849f08022334088813b02122bd40e98962821310041e281090ade25ac094896e8213127c4668401078a0f84038837b1c6e3bd459a838b0536089412881090636047c4a3896b086a1c9a09dc9530ade29ba088ca7312ca2bbc583883d0a6902b608883c5154a0ffc0a480ad029a059c0ba83ff0aae168c1fd8917087638cc09d40ad87c201c453e8a7514f2121c2e387750866143408c83fb1ad229ac056873d0242281a0a4c4a51dde05240a6c14d02cf2c5410e8b0c829b05341d38166829b04641fd8687161e33a457a414994ea296453c84730a9e10aa088c3ff078a127c0a4814d022205d42438129162a) (ReplayFast.packedGroup 6 0x600089e281071e3c13e879e81031edc3df841b0f7101fe03f87d708461d6203fc41d08361d8201bcd710c9e19fc01b407b809a369438d8123074a342c0608413107e1bd459a857d0b0216a414e862f096208ec2ef4071819201ea030c5a90a150166286805880bb10cc23b40598aa23152027c50d0a9e131a023c5b109c9011621b812a807f12246b880cd0c9e19fc63e403789122d4a00ecd8517aa097c00c8148802f0c4c616812c802b1dcc19287f8801b10f460e4001808a039407080008017121c22840058afa3c3a001c02102ee318c5084001933e002c000835703e2255a000c00b005a267c1e180ed000200b4001800b133e0014027807f093e0f0c4b28aef0222337c00a86490e3e21ca002c001005a000c006849f0786002c4cf8017087625a4002896e802f026c582400d893e0fcc1bd8081040202a4055400b9556000401680030802017424f805b154a2abc24385c7010e2aa2002c4870009000e4cf8003002e002c5538aab154231ac35a864b001a318c4ab400b801600b41d580010822005c00e8b0f159a2c4c015c5690f950076005802d000202242a485e307560fcc23883c300060f7c00e8af5160e31ac204843314a5007601683c3002e000c4cf82430039005e000802d001601641e18003133e005c4b38b030ade2bc200bc3df005631ac20486b90dd200dc2198473002d00de32389648057258c21d8aee80172aac0058003133e00b41e1801d07fe090c5668b0d0aca208a00ecacb15de2c0c06f8c6a8017000c01683c300162c3c5838af507be10cc2398409007e0e4c35c86e9002f02bc22d400b8006267c01683c30016020c1d983f2801700041e1813b0016005c57981251619005e1ff8017003a2c4a00bc3ff002e00762d185610161005e0928af880171294777837b035202240158c8901a20184252837b191e06a4044802b0a8e12cc6554003933e00b402d80031c8600d46c9801717522a92001caa91556000c04a800b002f259c12189648017011c0564003812a000c04d8036800b171c2d1809680070254041800104ea05c400285fd06f6002c58a8b0d160a10cc23981050fca1eec156863b0005002e04a808301da005c005896708e6259200bc0710017002c21d800114e62c0c00e823b002d01c61ff807112ce25941ef83fb02320aac48687430a2a34a2041c001094a03c401bc969162a2c345828b17006e020a078c001094a026e04d80ed92d610ec583409b8136168c2b080ed00161fdc0978b750b66171c0de8b8914e503b61ff89650163171c1fd89191c9e245a04dcb0b087625ba04ac3a705d20fcc00084a50f9a168c35d40878b461fa472787e681070fec61f86430bc102061bd8d3509fe08ca00ac36f04763bd400a40638afa328202ec4110105013e1d280871dde013a02cc3ab02d5011e0108c6303ea07da01ecb61140100060008a2c8053032c4a7401585320a7413082068003039400a83c700b200f4002800100b61a9409a80c900c5000602e84890872016400a803d005209d414b810f026a00043b78769093a1ca2000c00500022a6c0238b2e80bb016401e802904ea001414b80b115d604d435283530ed10166002803d0162032402e80b100b200f40408165000a0ffc07482950ef5018e1ff80e91005016600a83c7000a00f405880c900b201761ff80e90eb101660028029007a02c40408275012a026c1d780ed07fe03a406a87b70f4e09e413d87970f0a0c4c02e806300b230647518bbc8137062c7a4809b095d03b61ff876d01d30fec58440bf8216088a058c3c30029011e08a848901920fec0234015807a0052055c3c30bd61274234846d0db6030464640a9893a0fcc2f5849d07221512043c3a509a20e7423183f2807b00b41e3803c810b016c55d403d805a021401e805b00522aec24480c9099a0fec087800507fe27045108d9b0c9e19fc2478ea1010e2c6a042c02d078e0212043c49d0bd62144236891101d20b8c46240858052016c01e802d087e2a9424480c904ea0d5c4cf884100f62abc09b849d0ba500f602d8087078e020404280a90079021e02d8aa7000202c44dd404786a61aba022c005155900a602283cb0052267a022c045010e0f1c0228029135101165528aab008e00a4022802c8153050c254848907fe03241fd882102da21ea04bc561124e393c4944045878e0112041c5eb093a11b41f981e108d20e9c2a280c10e450116244843f07fe088c0418045137a03b44db8b55074e0374193404584460ffc21f80450412025c24e8371026a214204bc9bf138a04a42b0886e808b26fc06e82f91226242c2b080448107032411183ff087e00144e183ab042e364c40b83f3109e23ac17889b7026a04b41818d19137a056c5cd818b08ce3cac7988937119227142608226808f02ac5524029955600b41e1802d012e00a4023813901522b2a023c3c3008e08245aa8aa5027203ec24481e3086a0e1c082867b15ba05fc11d88ae808f04e402380a914e6040c5774047874e0fcc23880c9027203ec041807b046e29ca014c02d008e0f0c03a8029143604b41834097808e28244ab80fb004230a2023c02d07862a940138d6f0c9e19fc326866508720ffc08980750192025c1fd82370eda011c3cb407b970a01ea04bc113091203245df83fb036a193c33f8b69030605f41e78d2f089a)))) (q (q (ReplayFast.packedGroup 6 0x11cc21980fe806b0004024801302461bd41e28095004a0e946c783c30206104c2c0809707e2209436d8631053a0c9418a80f2804b00041e181231a1633e420980251ea5006e1e3899f0002004c00c80950092006c05c803502e2036c1bb810305be32fc2388bb5053a089422383c3078a255c0438af100fe05c4577807b086636ec398841b0e75021e00080350786025405c895715aa377458140358002006400983c3012a01241e28103024600d46d4814b094a0dec0498029016101fe00080b912ae2b5457b407b95aa01bc1ee80d515de14342198cd71ae100d65228a3f1472000405c8957007203544c68a3d0a1a01bc08f401b800202e44ab80cb003500a661081468037000404a8013078602e400d83b3088e0124081812307fe1d6c610807e80371d5c00080b901c5006600080130786025402483c50206048c05c895718de385c1318035088e024c37a8087057a31b400d829901ba02c41d981e7043e0b7411283c703e60ffc07e8549098a18a4014801900f6146419689c680f701ec40c401987fe30cc31e86b300fe0e5a009c001012a006413180930296027470b8049078a040c09182bd10e22cd412b83c3078e12ac009824e813b000463783c3095602c2014c81d1202108c4784019812a040c2fc8029155e000404a804901720f0c00c84ab01b60b7c16b82ca803300046d4814b003203bc06c8b3d03260b7c165402987860004557809d078a025408185f9005202e44ab83c7014a02b425588cd01ab290c5878af515aa2702056c001078a0dd417083ff0bba35fc15240a580020254557809d078a040c2fc8029015a02941ba82e107fe177407482a4814b000405c8957095629140668495014a20b4303860d10560b6440a40ad800202542a880ad095623343f2875f088e10843ef40ad8002154428683c7078a02e44ab814b1d0e0dd40cc822505c20ffc07b85dd054a088c0108367178d02960b880cd092a12ac414409d8002040c024812305790126000804902b2023a014c3c30002029401481230e36137408180950bf2000404a808f016212ac04980190e36040c1f880f501de3d5405681950af216ac27781b3013902960008029011e02c400c8095078a040c1e184ab1c763d5204ec001012a2b0405c8957165a047459140298786000404e83c7014a052c0ac8103012a17e41e28123057a24dc2ee81350d4a00a425582f316ee0a944268495017902c60008e9f07e5027600080a5029605641e180010172035404a84ab078e0fcc74f83b30122041404e85ad074624242bd85ab05f90296000814b02b2025409180b909860422014c0010172255c54f80b100520292084c001078612ac20183f309b20ecc74f83a2820b000405c825b04e5040e000825f02ba024a07fc0210e31006e00082630535004e000812304c631bc07e829b0026006c1f984fd039103f6739800081f70f1c06440f188322022076c75f0eaa0a0c3a840c98016018c096833d00220324075c00b14590326005807500c604b40648113060d032603180c881bf0a0414186410ba1032600080750016281409680c9014a037c5f381610e9e2e6c7a482db0a5a2b2a06fc00b140a01d40968368814b000405c8d0480c7018c04a80a4803b26ec06a801d131902f61fd8a3c814b21540004063812a039401683c706ae000401683c70786039404a800b00c6093400b8c2e80c700040058d2b014a018c1a880cd12ad02961c0800080c70004005809501ca03b403a80eb01e202f44dc802d078604d406f815f01ea0c4c69580d5015a03ec1d981611cfa099420a80130036083c0318753014a117207dc0d512ae032c40640f1800201d401680e5012a057c0058b0108de0fc46168c2f0b7a037c3ca40ed805a002c1e3898c81d700040af809281c7032c4ab40df9462132c4c440ad862e16fa04ac02d0002038c06f80490032057c00580ad078e025459a8d18812b00040af809304c6037c00c80f50092013474f8f2b068e3b4400080df009201340af809304c6025420a85831d3e0f142be84bd003226e407a80ad05d60c4418b8edd0bea16ac27781b3162d0256000815f160211bc24e809481c700046168c2f01d600044dc812702be03d45b6844f08d9037e73e800081a308c416840b3874e255a03dc4590852107449140558296115a012c3f31c2e1c6c685807b0d3a160404b401d8872122406482231041002e000802d02c2127c5f0801d00160554236846b191a025200ec02d094236140d784a102aa05846ed8d8517aa004c00c81db05be00945ea801b0032004c059816117c200740058ceb082a160c02a83c51dde0ecc0318506803b0554250802d07862f545d681611b0a00640098bc9033a350c71b881f01a210141e38ca7003a04ca068cd8502aa2eb4005826a80a73c94631402589422ca2005c02d1b0a127c5ea801904ce05240aa83c704a22ff4072805b006a3104675895706ae267c5578053004a15a4583800b144100965688acb1422171c08384870049014e545802110e61944326869517420a2460680528163043408b8990805301440668028815f11f438240ad82c63a5204ac5f502c60252055c06f105d02a611885550a1a01bc010830d18c5026e02880d4812f35f42fd80958696024a044c57d1d69021e1318c6f01261eb4024815d0b6d003e00783bd01c5) (q (ReplayFast.packedGroup 6 0x22a000c0550001001600280c5000103d62238000802f005c0004003800a000a079c00502e503c6460800081df05a400040e9800a0d5a071c00506a903760028c0481b7001435340d5800a1bba067c0050599032619f8000818300141a140b99b52000205bc1ad000102c65d68000815f00140a940ad96020002055c005065d029e05b8000814b33e400040999b4a000204bc2e10001024e68580008123211c000408f972e0002046cd8f0001022e7018000810f0014718407784ce0002036c6df00010176617800080b32eec000404b80960002026c005070501160028384808300141bf403f800a093201ec005151500e60028220806f0104000403381260002014c08f0001009604880008047052c000401d829e000200dc04d0001006600c801b003a222a00fc01f083210743ae401f8fba109c3ad401d883a223a00cc0191015006e213842111110066078880680270b7c1a440118002012c0ea80908013092c002c02d078a00b4555801300520064004801b003a001421983c3143500160008013000a288c286801b02460044005884705be0dd403780b912ae04ac50c871b010e063465f8a24803b000455580290032002400d81230022211c16f801f003a2ab200fcaab0052006400d8aad0a1a0004002806f0172255c0228aa0803b00041ee850d013200140098101018602e44ab80210e3604dc0c2818d196e003c39f87410cc21094053401b80162a9a004c02900162a9c00080290246004400288470172255c010801300123a1c1e182250bd201f4324801b003a286420b8aee803b0e9401b876a8037000435980b90e5a255a004c3c3000200a4091801100160064002884706ea0ad403a8013017200e400e81a1033e04dc00d88251abe24dc0588325006618c400480968037000455580050052004c2f480190172255c00d8d8f04a2007c01184171449008e59b86e10e120164556401f80262c2c5848a1b086e021a00dc001155600a400c800b002602e44ab801b0db21acc00f850d00460094585402387ba1afc02e82fb1449007e00080b912ae1cb457b401b955600140148019001601d400f8023166e006a00ec001155600a400c800b094a00f46fc800500ea2a9400e8aa8807b0fc400280130bd21daa01cc001000a00a400985e902460044423837500ea04cc0d083f10ed500de0008df9119900a61e18aa5145a0004009800500520f0c50280b912ae00e401f80010172255c0028d710c9e19fc0918013143210d460a803700da12245788137069e0ff40b0808f093a170c64980b08073000405c89571bba0012014c001000a2aac00980b912ae0f0c5028029007a00e457c8ddd148d00f60008013000a281405c8957004228f46898aee8073000400280b912ae00e46b88a2c8073000405c8957000a008400986490c9a193c3598ba116d200e477388491a5e0ee46228a1880730014009803c8053000400980050786281438d8137145a000400280b912ae008403b864f0cfe033401b817d092a2c2a007cb47001e39fa00fcb0d162a2c5c59b8b04800b038400280e51349001601c800500230dac0004005800200e40918847000a00b41e3802d0786004c0df813300210016000803906ea0ad401683c7078600640058123002602e449b80330116002404b8005003e34940d385830af6100c0468305005102361e383c30a22129411185db01490016000808b005a004c09182b5126e00e428883c301720f1c01980090032002c04b8375013e0fdc04684a504460014052c2a51389023600082b5007200b4009809f0b0635ec045809100320fcc0148909074500262c0857f013e0022014c03906ea00b41e38019001600a414e82dd197e0292014c001005a0f1c0458091000200b41f9803902460f0c1ba82b50032002c05c83ff04460ecc0148e4b138a0b2c15283251e7d022e0008039005a0f0c1ba82b5078e006400580130172033c0558e6d0536023404582df07fe088c056819b197e0c9403f89c4815b00041e383c3001612940c9883707e2213c17b82a6811b000401683c707860a6c045819f07e20232055c001009a00e401683c3078e006410a80aa814b17e416589c48033000463782671996385c005812301fa029426d857f003217da055c001002602e44ab89c3136e260c4df89bb07120f641a640a58156000201cc039012b016c0524039807203844de4039805a0f0c000801308a600b401c871b012a01340b480c11a160e940918e17166613642bd85b11b1e0d2420183f10d6102ae1318548807303844d080e11312000405c8957007204f407080131305029607080c8813b0f0c07d4095856a331a043c0010a1a01342f28551015d01fe12c827700fe186c30988e080ff09dc4718621127101ee12382ae809f04dc01ac71b0001004e009802c8047000405c89571616008c577402595de2c14011cb03009e2c2200ec0010172255c00d8aa1154e013c556401b800202e44ab8ac10866271457c80ab1639006625280b08027000400d83c5009202540098019004a0e9408181230dea00741f88824803b000400d804d0e36363c1e28049012a004c00c8025006a0e8c6eb813702461bd4484857f0786100c14e83f10002089404b83c30172255c1e386310b86008c4ab843f003a01f4327867f00f628fc01b8b0280f701ec6098a3c80f7) (ReplayFast.packedGroup 6 0x1e5c051875280273abc009401180b60ffc0008171013a041400a8049005e036407480050022007c062817900321d643ea80d705060b6c3c2401980b602fa008c05b00220ffc0248037005202640008171069e04d407380210f2e1e74055828300321e0a010c06d005e00dc19281b900ca01a41f8828c800b00dc04c800501ba3abc032401f80b60ffc3b680ab006e02641a7852d00330434088401580b600bc01b8029025a0cf407780b501d21d92008c00700220f1c4e2401180b6001c00880fb1581004602d80070d5100360038aae8003001c557805b005601d4516802d007a002c1a783c5094a000401b8029017204dc006818501d20ffc008802503ce0194035802f0166040c07a8033003e07bc3e88a7308e629d2008c05b006e02e409983ff00520614252800b002a004402c82dd066e0c9431a401580d6006405980f4801b016c516802d000200dc01480b901b212940158075069e0684199800d0d2e1d8a006c05b145a000401b80b9005601d41a783330a5200f2000c05b145a00b4252802b069e00340118001033e04fc010400d80b628b401684a5078a00ac03a834f066631c43248b470042067c09b8e2500b60d3c516802d094a00ac03a83330042067c09b803d001608c4022805b145a00b401e802b046201d41a784a5066600840cf813718e2194434a800b001a0054019856501fe0a1c128808d0395005602d8075066631c43268ba11dde0e9461d81dd1431003602d8a2d005a00f40158231094a01d4199803105061e743f2800d002900ce01e8231085e2c32010ca2d005631c43268ba10042030c019818517fe00a2019c0a700661d8c16d8050806700f41a785288063016c016802b00ea0ccc01e83c5045a04cc01f876480570384003805b145a00b44dd89c50056006c01a80b9026e260c7778043016500ae003805b005a28b44db89c5094a002c4de89bb01ea0ffc1118db2802f03940744007805a001c1e280e8800f016c04185fd002e002c00380c907fe00ac18f81870322065402080b7108900ae070805b07fe001c00b802b04461db402d89bb0666046c05c8049135e012c1b1402b80b6005c00583ff000e020c0158b0308fa00cc2f4813f061e00c2019c5fd0192033c01982d70ecd00ce02d800b160603242fe809101e202c40458b09031e36aa015c05b07fe04641734007805a001c1f88017078e0f1401e800b0056009602d89c1161e0aac58340078106005c0128033005a0f1c1e2800b0bfa017c0458b7f01e201dc15a85f7007e00242c082a30656104c05d854301b601340038b0e809b016c00b802d0bfa002c01e802500be022c1e38083078a01dc2fb803f00ae0ccc2b4811c806700b41e2800b00ba00b42fe83f3009a00ca02ec02d006e00a41e383c507e2063408b8066809b040c0574045960631a450d4033805a00dc04c85fd00fe0fcc03d81030bee15e42d54025805a005c04185fd004a2e745ae82dd078e0f1402d803d0bba0c9404b83330a59009600b85fd001600cc11f401781c2016c02285fd002e0094255804d01c61eea026c48700b6125423e8a48804b016c031813100b9005e022808300b601340508017025a012404380250079021e06b809b0562030406c402580b600b402685fd0142005c1e2800909560c8c043802500fe14141f9402580b600b42fe84ab00fe02f44d68025013203b406580c0817b2dd428183f28143016c043804d0bfa01742558b7f0656334403f405d80b60172043c05b009a17f4192803300bb017419e8086806739240fc8032810f016c1ff87690eda02ac1ac80bc809b016c01685fd009a0c94089805b0bfa021c05580bd06b20b2c3b487bb173a05ec3aa408780b60ffc3ed87b70c1e1f42026c05b0bfa0134255805f80be1f0c3e086030f75017e02f88010c361faa02fc6050c1e1fa2026c05b002e017419e87790ed218143bb4045810600b42fe80870192013402280cf06420b6416b80d5012a016c1ff85fd09560bcc02f8495017a028206ac05b01f6016c02282d705b2035425582ef16f1030602d802d0bfa12ac72485f70af20fcc03f81030b55020e041811f0f45020e3ce805b005a0f1404187930c3e18643cf80fd0f41020e041802d01821e7c3ca861d07e21e62041c05b005a17f4005803d023e1e8c5bf808b00ee03c41e28d890f420d9c1b683290f260b3c16986150105047e3ce86010c0e18343d0879f0c5a1e4a018c023006202e200bc05b0016005a08ec7bd002a186c3f240bb8a8e009405d807f031200ca05dc01b017613ec4d6407b823a01ec30d860f1279047603d88e50c06238a08bc02f00110116064804481431eac0508758822b03241bc80908073004401c40d3805e034c079411381f612aa079c10d00c903a607080e8817714040ec82dd007102d615a80bb016a32ac03281b101e50446024806d0579043e16b852d07fe02ac3b64105805e0414081806881b300dc012405180a2036201cc0510071019e033895680d301a44ab406580ca255a035c06b12ad034e0698956821b08344ab410983fa255a082c21112ad040e1d58956805f00bc4ab4037806e255a00bc0170269040607b8c1681ff307c01e40fd8c4e164a033c03700cd01a601b806880cb00dc03240578046015a07bc1f50079036e00d83a2818b042c06d408b8616392c0194055874a))) (q (ReplayFast.packedGroup 5 0x11a00dc0190076005c57d8056803304dc007401384a2001a008c0030131003e0018028800f000406c4003806e0006000803b000601e4664805c800702540018001007a004401d83b518c62bcc32f8b0c8007000c036800701c2000403c80eb01ea003c4c489b7137a004c08a8473081201d2007c0010006001c07580f5002200f463186490d66003c03680f1022a01fc2d48080801f00042938a38800f01e4063803a8007000c0708007000200f40088079137a26dc4e1843308121554286812b01ea1d12003c001007a01e4008806f18c619240038af708162bc2003c079018e00f40088c630c921acc3968b11147e155405480130fc9000e00580e10032000c0568007000200f40088c630c9201bc0058079018e291450087171471001e000801100f226244c189b701f2270c039843507120f64041850d0d8d000e20380030002004403c803100c626dc4e1898307123a041ec850d0521000e0058001007a0044522898900a628e2000c03d002200fc003805501c2000c4c48231148a00040334003800e0384011800b012e000a003c0e1000e00fc520804f000e006c008800b017200cc4df4007807e001c03c801101ee0ed407089890016004c4de84730f0e01ec16a8038800f004402283b501c2007a001c055007e006c0088079000e019c05c8035009a007c001804b026e14341ee8649020e003a01fc011007e19ec3258c630cfa2e8402080e1020226fa020c011007e19ec3258c630d021c24011805501c2029400f808d098a022c12889c3116a26f201fc0790912033402780508063031c03c40018022155401180a509aa024c63180d10ca212d434a80310082079c1288061011e20fc1a08000805b1a4c01f4021804200b2000c0010f79016e02d810e813b0414016409b820600b204bceef0059001e0038ac081030004040409180b6281202ac0550059022e795802c810f016c199408380022fda03fc05b07fd01ee00087ba80ef00043c940758002235a034c05b0269019e0038a4680bf016c581405d800e2be202bc05b160901460008180809b001c58e404b800e2892022c007162d010e02d8a2e80830004144403f80020a12018c001051500ae02d8a7280470e94016401f800e271200cc49d0059004e252802c80231c2c0164001800200b2004c03701320444002400180b600040b8800901c200f4066809b002210fc06f875e80230004070800900b626ec0b883ff01362292004c0e1078a03a402d83ff002200dc01480d900261a5c00487970f0602ac141879c8027016c00983ff002200241624013802200dc01480d9000205c4009805b05520ffc07480090f22) (q (ReplayFast.packedGroup 3 0x1c2008c0490015000e00580030171002e008800f001a0004072801301c200ec005809b012e022c7ad806b03ce02740138319007a0fb4016807c80170384043801d002a007c07280e107da002c012401f81ca006401d80e1002a00741f6800b003e29d46348a06803f039401d80e1002a0fb401e83350ca21a5455480130aca339200ec0e101ca00ec0098015007a0fb4048801d010a00ac02b81ef073d007607080e5003200ec048801507da006c3808a00803700ec00c848900e1005607280e10002006c04a80148037001c008800101c2003c072801b005e0074069805903b60bd40848065013e021c0c2857d0112) (ReplayFast.packedGroup 2 0x1c070800b001e000c0068011000200ec009802f002e0024079810d05ae0014101805b00d2039c01080768013001c005800100060022009c03b0026046400180130086042c01d4013802603840728095000600ec1f6801b055628fa009c0e101ca000c04a803b00320fb4021805f08fe))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20519 : (runProg 6 (evenMask 217) (s20519,get4 s20519 0) p20519).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z888 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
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
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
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
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z4019 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4021 := (m.poolC true [7, 47] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4633 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6409 := (m.poolC false [20, 33] [24] 0 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6411 := (m.poolC false [20, 33] [58] 0 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h8 h10 h21 h34 h36 h38 h44 h72 h74 h85 h98 h102 h103 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u97 := (R u102 (R u101 Z1890 101) 102)
  have u109 := (R u102 (R u101 Z1891 101) 102)
  have u117 := (R u102 (R u101 Z1892 101) 102)
  have u69 := (R u102 (R u101 Z1893 101) 102)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6409 u21 21) u34 34) u85 85) u98 98)
  have u89 := (R (R (R (R Z6410 u21 21) u34 34) u85 85) u98 98)
  have u59 := (R (R (R (R Z6411 u21 21) u34 34) u85 85) u98 98)
  have u123 := (R (R (R (R Z6412 u21 21) u34 34) u85 85) u98 98)
  have good : Claims4 f s20519 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4903 u8 8) u72 72),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1021,(R (R Z7294 u21 21) u85 85),Z1021,Z1021⟩,(R (R (R Z2167 u74 74) u98 98) u108 108),Z3266⟩,⟨⟨Z300,Z5354,Z300,Z300⟩,⟨Z1216,Z7555,Z1216,Z1216⟩,Z2443,Z3473⟩,⟨⟨(R u10 Z676 10),(R Z5786 u36 36),(R u10 Z676 10),(R u10 Z676 10)⟩,⟨Z1510,(R (R Z7747 u34 34) u98 98),Z1510,Z1510⟩,Z2682,Z3818⟩,⟨⟨(R Z802 u8 8),Z6921,(R Z802 u8 8),(R Z802 u8 8)⟩,Z1655,(R u121 Z2940 121),(R (R Z4781 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5022,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1040,(R (R Z7359 u34 34) u98 98),Z1040,Z1040⟩,(R u44 Z2230 44),Z3283⟩,⟨⟨(R u10 Z471 10),Z5431,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R Z1329 u25 25),(R (R (R (R Z7588 u21 21) u34 34) u85 85) u98 98),(R Z1329 u25 25),(R Z1329 u25 25)⟩,Z2471,Z3579⟩,⟨⟨Z700,Z5820,Z700,Z700⟩,⟨Z1541,Z7788,Z1541,Z1541⟩,(R Z2776 u38 38),Z3874⟩,⟨⟨(R Z829 u72 72),(R (R Z6962 u21 21) u85 85),(R Z829 u72 72),(R Z829 u72 72)⟩,(R (R Z1814 u97 97) u103 103),(R u121 Z2982 121),(R (R Z4811 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5115,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1135,(R (R Z7449 u34 34) u98 98),Z1135,Z1135⟩,Z2345,Z3353⟩,⟨⟨(R u91 Z557 91),(R Z5505 u120 120),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1398 27),(R (R Z7626 u21 21) u85 85),(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R Z2592 u98 98),Z3663⟩,⟨⟨Z732,(R (R Z6721 u34 34) u98 98),Z732,Z732⟩,(R u91 Z1585 91),Z2831,Z4179⟩,⟨⟨Z929,(R (R Z6998 u34 34) u98 98),Z929,Z929⟩,(R (R u37 Z1888 37) u38 38),(R u121 Z3144 121),(R (R Z4857 u8 8) u72 72)⟩⟩,⟨⟨⟨Z183,Z5184,Z183,Z183⟩,⟨Z1183,(R (R Z7502 u34 34) u98 98),Z1183,Z1183⟩,Z2407,Z3412⟩,⟨⟨Z621,(R Z5747 u120 120),Z621,Z621⟩,⟨Z1446,(R (R Z7692 u34 34) u98 98),Z1446,Z1446⟩,Z2647,Z3747⟩,⟨⟨Z768,(R (R Z6829 u34 34) u98 98),Z768,Z768⟩,Z1632,Z2870,(R (R Z4748 u8 8) u72 72)⟩,⟨⟨(R u91 Z980 91),(R (R Z7096 u21 21) u85 85),(R u91 Z980 91),(R u91 Z980 91)⟩,(R u37 Z1974 37),Z3210,(R (R Z4880 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z4944,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1027,(R (R (R (R Z7322 u21 21) u34 34) u85 85) u98 98),Z1027,Z1027⟩,(R u44 Z2175 44),Z3270⟩,⟨⟨Z326,Z5382,Z326,Z326⟩,⟨(R Z1225 u8 8),(R (R Z7567 u21 21) u85 85),(R Z1225 u8 8),(R Z1225 u8 8)⟩,(R u44 Z2448 44),Z3536⟩,⟨⟨Z681,Z5793,Z681,Z681⟩,⟨Z1514,(R (R Z7757 u34 34) u98 98),Z1514,Z1514⟩,(R Z2698 u120 120),Z3824⟩,⟨⟨Z807,(R (R Z6933 u21 21) u85 85),Z807,Z807⟩,(R u37 (R u1 Z1672 1) 37),(R u57 Z2947 57),(R (R Z4793 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5038 u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1107,(R (R Z7401 u34 34) u98 98),Z1107,Z1107⟩,(R u44 Z2239 44),Z3293⟩,⟨⟨(R u10 Z482 10),Z5452,(R u10 Z482 10),(R u10 Z482 10)⟩,⟨(R (R Z1357 u74 74) u89 89),(R (R (R (R Z7593 u21 21) u34 34) u85 85) u98 98),(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,(R Z2483 u108 108),Z3613⟩,⟨⟨Z711,(R Z5848 u120 120),Z711,Z711⟩,⟨Z1548,Z7811,Z1548,Z1548⟩,(R (R Z2801 u117 117) u120 120),Z3881⟩,⟨⟨Z883,(R (R Z6972 u34 34) u98 98),Z883,Z883⟩,Z1854,Z3096,(R (R (R Z4822 u8 8) u72 72) u120 120)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5126,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1143 u85 85),Z7474,(R Z1143 u85 85),(R Z1143 u85 85)⟩,(R Z2353 u38 38),Z3372⟩,⟨⟨(R u44 (R u10 Z578 10) 44),(R Z5708 u36 36),(R u44 (R u10 Z578 10) 44),(R u44 (R u10 Z578 10) 44)⟩,⟨(R u27 Z1404 27),(R (R Z7644 u34 34) u98 98),(R u27 Z1404 27),(R u27 Z1404 27)⟩,Z2604,Z3689⟩,⟨⟨Z751,Z6776,Z751,Z751⟩,(R u91 Z1596 91),(R (R (R Z2856 u103 103) u117 117) u120 120),(R Z4715 u120 120)⟩,⟨⟨Z933,Z7024,Z933,Z933⟩,(R u102 (R u101 Z1939 101) 102),Z3173,(R (R (R Z4862 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R Z190 u72 72),Z5190,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R Z1195 u85 85),Z7510,(R Z1195 u85 85),(R Z1195 u85 85)⟩,(R (R Z2429 u103 103) u109 109),Z3420⟩,⟨⟨Z647,(R Z5755 u36 36),Z647,Z647⟩,⟨Z1483,Z7719,Z1483,Z1483⟩,Z2652,Z3754⟩,⟨⟨Z773,(R (R Z6844 u34 34) u98 98),Z773,Z773⟩,Z1642,Z2874,(R (R Z4757 u8 8) u72 72)⟩,⟨⟨Z992,(R (R Z7108 u34 34) u98 98),Z992,Z992⟩,(R (R (R Z2034 u8 8) u36 36) u38 38),(R Z3234 u59 59),(R (R Z4887 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4959,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1031,(R (R Z7333 u34 34) u98 98),Z1031,Z1031⟩,(R (R Z2217 u108 108) u123 123),Z3275⟩,⟨⟨(R (R (R Z349 u69 69) u72 72) u103 103),Z5394,(R (R (R Z349 u69 69) u72 72) u103 103),(R (R (R Z349 u69 69) u72 72) u103 103)⟩,⟨Z1232,(R (R Z7575 u21 21) u85 85),Z1232,Z1232⟩,(R u44 Z2452 44),Z3545⟩,⟨⟨Z685,Z5801,Z685,Z685⟩,⟨Z1529,(R (R Z7761 u34 34) u98 98),Z1529,Z1529⟩,Z2753,Z3841⟩,⟨⟨Z815,Z6945,Z815,Z815⟩,(R Z1786 u36 36),(R u57 Z2953 57),(R (R Z4800 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5082,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1111,(R (R Z7420 u21 21) u85 85),Z1111,Z1111⟩,(R u44 (R Z2249 u36 36) 44),(R Z3314 u120 120)⟩,⟨⟨(R u27 Z531 27),(R Z5464 u36 36),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1379 91),(R (R Z7606 u21 21) u85 85),(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R u121 Z2516 121),Z3620⟩,⟨⟨Z721,(R Z5853 u120 120),Z721,Z721⟩,⟨(R u27 Z1560 27),Z7850,(R u27 Z1560 27),(R u27 Z1560 27)⟩,Z2813,(R (R Z4019 u8 8) u72 72)⟩,⟨⟨Z910,Z6986,Z910,Z910⟩,(R Z1867 u98 98),(R (R Z3102 u108 108) u123 123),(R (R Z4842 u8 8) u72 72)⟩⟩,⟨⟨⟨Z141,Z5158,Z141,Z141⟩,⟨Z1148,(R (R (R (R Z7491 u21 21) u34 34) u85 85) u98 98),Z1148,Z1148⟩,(R Z2378 u109 109),Z3378⟩,⟨⟨Z596,(R Z5721 u120 120),Z596,Z596⟩,⟨(R u91 Z1423 91),(R (R Z7649 u34 34) u98 98),(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2626,Z3694⟩,⟨⟨Z757,(R (R Z6793 u21 21) u85 85),Z757,Z757⟩,Z1618,Z2861,(R (R Z4735 u8 8) u72 72)⟩,⟨⟨(R u27 Z954 27),(R (R Z7058 u34 34) u98 98),(R u27 Z954 27),(R u27 Z954 27)⟩,(R u37 Z1960 37),Z3181,(R (R Z4869 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R Z5212 u36 36),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1199,(R (R Z7523 u34 34) u98 98),Z1199,Z1199⟩,Z2435,Z3446⟩,⟨⟨(R (R Z668 u69 69) u109 109),(R Z5766 u36 36),(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,⟨Z1501,(R (R Z7736 u34 34) u98 98),Z1501,Z1501⟩,Z2660,Z3789⟩,⟨⟨Z777,Z6870,Z777,Z777⟩,Z1647,Z2878,(R (R Z4762 u8 8) u72 72)⟩,⟨⟨Z1003,(R (R Z7131 u34 34) u98 98),Z1003,Z1003⟩,(R u102 Z2048 102),Z3257,(R (R Z4891 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5015 u36 36),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1035,(R (R Z7353 u34 34) u98 98),Z1035,Z1035⟩,(R u44 Z2224 44),Z3279⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z5405,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨(R (R Z1251 u72 72) u120 120),(R (R Z7582 u21 21) u85 85),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,Z2464,Z3564⟩,⟨⟨(R u10 Z689 10),(R Z5812 u120 120),(R u10 Z689 10),(R u10 Z689 10)⟩,⟨Z1537,(R (R Z7766 u34 34) u98 98),Z1537,Z1537⟩,Z2764,Z3861⟩,⟨⟨(R Z824 u72 72),Z6953,(R Z824 u72 72),(R Z824 u72 72)⟩,Z1791,(R u121 Z2976 121),(R (R Z4806 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5090,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1115,(R (R Z7444 u34 34) u98 98),Z1115,Z1115⟩,Z2329,Z3326⟩,⟨⟨(R u91 Z548 91),Z5475,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1388 91),(R (R Z7619 u21 21) u85 85),(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2580,Z3647⟩,⟨⟨Z726,(R Z5869 u120 120),Z726,Z726⟩,(R u27 Z1571 27),Z2824,(R (R (R Z4035 u8 8) u72 72) u120 120)⟩,⟨⟨Z921,(R (R Z6993 u34 34) u98 98),Z921,Z921⟩,(R u37 Z1879 37),(R u57 Z3117 57),(R (R Z4851 u8 8) u72 72)⟩⟩,⟨⟨⟨Z175,Z5176,Z175,Z175⟩,⟨(R Z1170 u21 21),(R (R Z7497 u21 21) u85 85),(R Z1170 u21 21),(R Z1170 u21 21)⟩,Z2398,Z3385⟩,⟨⟨(R (R Z615 u74 74) u108 108),(R Z5734 u120 120),(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨(R u91 Z1427 91),Z7676,(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R Z2642 u123 123),Z3742⟩,⟨⟨Z761,(R (R Z6812 u21 21) u85 85),Z761,Z761⟩,Z1626,Z2865,(R (R Z4742 u8 8) u72 72)⟩,⟨⟨(R u91 Z971 91),(R (R Z7085 u34 34) u98 98),(R u91 Z971 91),(R u91 Z971 91)⟩,(R u37 Z1970 37),Z3200,(R (R Z4874 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),Z5277,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1203,(R (R Z7528 u34 34) u98 98),Z1203,Z1203⟩,Z2439,Z3469⟩,⟨⟨(R u10 Z672 10),(R (R Z5779 u36 36) u120 120),(R u10 Z672 10),(R u10 Z672 10)⟩,⟨Z1505,(R (R Z7740 u34 34) u98 98),Z1505,Z1505⟩,(R Z2673 u36 36),Z3811⟩,⟨⟨Z789,Z6881,Z789,Z789⟩,Z1651,(R u121 Z2931 121),(R (R Z4767 u8 8) u72 72)⟩,⟨⟨Z1011,(R (R Z7135 u34 34) u98 98),Z1011,Z1011⟩,(R u121 Z2106 121),(R Z3262 u123 123),(R (R (R Z4899 u8 8) u72 72) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4912,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1022,(R (R Z7297 u34 34) u98 98),Z1022,Z1022⟩,(R (R Z2168 u74 74) u98 98),Z3267⟩,⟨⟨(R Z322 u8 8),(R Z5376 u36 36),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1219,Z7558,Z1219,Z1219⟩,Z2444,Z3475⟩,⟨⟨(R u10 Z677 10),(R Z5787 u36 36),(R u10 Z677 10),(R u10 Z677 10)⟩,⟨Z1511,(R (R Z7754 u34 34) u98 98),Z1511,Z1511⟩,Z2687,Z3820⟩,⟨⟨(R Z803 u8 8),(R (R Z6922 u34 34) u98 98),(R Z803 u8 8),(R Z803 u8 8)⟩,Z1656,(R u121 Z2942 121),(R (R Z4784 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z5026,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨Z1041,(R (R Z7360 u34 34) u98 98),Z1041,Z1041⟩,(R u44 Z2233 44),Z3284⟩,⟨⟨(R u10 Z475 10),Z5432,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨Z1344,(R (R (R (R Z7589 u21 21) u34 34) u85 85) u98 98),Z1344,Z1344⟩,Z2477,Z3586⟩,⟨⟨Z701,Z5825,Z701,Z701⟩,⟨Z1543,Z7793,Z1543,Z1543⟩,(R Z2777 u38 38),Z3875⟩,⟨⟨(R u65 Z859 65),(R (R Z6965 u21 21) u85 85),(R u65 Z859 65),(R u65 Z859 65)⟩,(R (R Z1817 u97 97) u103 103),(R u44 Z3069 44),(R (R Z4812 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5116,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1136,(R (R Z7450 u34 34) u98 98),Z1136,Z1136⟩,Z2348,Z3355⟩,⟨⟨Z565,Z5587,Z565,Z565⟩,⟨(R u27 Z1399 27),(R (R Z7633 u34 34) u98 98),(R u27 Z1399 27),(R u27 Z1399 27)⟩,(R Z2593 u98 98),Z3665⟩,⟨⟨Z733,(R (R Z6735 u21 21) u85 85),Z733,Z733⟩,(R u91 Z1586 91),Z2850,Z4595⟩,⟨⟨Z930,(R (R Z6999 u34 34) u98 98),Z930,Z930⟩,(R u102 (R u101 Z1933 101) 102),Z3158,(R (R Z4858 u8 8) u72 72)⟩⟩,⟨⟨⟨Z187,(R Z5187 u120 120),Z187,Z187⟩,⟨Z1184,Z7506,Z1184,Z1184⟩,Z2414,Z3413⟩,⟨⟨Z640,(R Z5748 u120 120),Z640,Z640⟩,⟨(R (R Z1469 u21 21) u25 25),(R (R Z7693 u34 34) u98 98),(R (R Z1469 u21 21) u25 25),(R (R Z1469 u21 21) u25 25)⟩,Z2648,Z3749⟩,⟨⟨Z770,(R (R Z6839 u34 34) u98 98),Z770,Z770⟩,Z1635,Z2871,(R (R Z4752 u8 8) u72 72)⟩,⟨⟨(R u91 Z982 91),(R (R (R (R Z7097 u21 21) u34 34) u85 85) u98 98),(R u91 Z982 91),(R u91 Z982 91)⟩,Z2011,Z3211,(R (R Z4883 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4945,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1028,(R (R Z7326 u21 21) u85 85),Z1028,Z1028⟩,(R u44 Z2179 44),Z3271⟩,⟨⟨Z343,Z5383,Z343,Z343⟩,⟨(R Z1227 u8 8),(R (R (R (R Z7568 u21 21) u34 34) u85 85) u98 98),(R Z1227 u8 8),(R Z1227 u8 8)⟩,Z2449,Z3539⟩,⟨⟨(R u10 Z682 10),Z5796,(R u10 Z682 10),(R u10 Z682 10)⟩,⟨Z1517,(R (R Z7758 u34 34) u98 98),Z1517,Z1517⟩,(R Z2699 u120 120),Z3825⟩,⟨⟨Z809,Z6935,Z809,Z809⟩,(R u37 (R u1 Z1677 1) 37),(R u57 Z2948 57),(R (R Z4794 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z5039,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨Z1108,(R (R Z7411 u21 21) u85 85),Z1108,Z1108⟩,(R u44 Z2242 44),Z3297⟩,⟨⟨(R u10 Z484 10),(R Z5460 u120 120),(R u10 Z484 10),(R u10 Z484 10)⟩,⟨(R (R Z1358 u74 74) u89 89),(R (R (R (R Z7594 u21 21) u34 34) u85 85) u98 98),(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,(R Z2484 u108 108),Z3614⟩,⟨⟨Z713,(R Z5849 u120 120),Z713,Z713⟩,⟨Z1549,Z7836,Z1549,Z1549⟩,Z2806,Z3883⟩,⟨⟨Z888,Z6976,Z888,Z888⟩,Z1863,(R (R Z3099 u108 108) u123 123),(R (R Z4829 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5127,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1144 u85 85),Z7476,(R Z1144 u85 85),(R Z1144 u85 85)⟩,(R Z2354 u38 38),Z3373⟩,⟨⟨(R u44 (R u10 Z580 10) 44),(R (R Z5713 u36 36) u120 120),(R u44 (R u10 Z580 10) 44),(R u44 (R u10 Z580 10) 44)⟩,⟨Z1420,(R (R Z7646 u34 34) u98 98),Z1420,Z1420⟩,(R Z2616 u59 59),Z3690⟩,⟨⟨Z752,Z6777,Z752,Z752⟩,(R u91 Z1597 91),(R (R Z2857 u103 103) u120 120),Z4723⟩,⟨⟨Z935,Z7025,Z935,Z935⟩,(R u102 (R u101 Z1940 101) 102),Z3174,(R (R (R (R Z4864 u8 8) u36 36) u72 72) u120 120)⟩⟩,⟨⟨⟨(R Z192 u72 72),Z5199,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R Z1196 u85 85),(R (R Z7512 u34 34) u98 98),(R Z1196 u85 85),(R Z1196 u85 85)⟩,(R (R Z2430 u103 103) u109 109),Z3441⟩,⟨⟨Z650,(R (R Z5757 u36 36) u120 120),Z650,Z650⟩,⟨(R (R Z1495 u85 85) u89 89),Z7721,(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,Z2654,Z3756⟩,⟨⟨Z774,(R (R Z6845 u34 34) u98 98),Z774,Z774⟩,Z1643,Z2875,(R (R (R Z4758 u8 8) u36 36) u72 72)⟩,⟨⟨Z999,(R (R Z7118 u34 34) u98 98),Z999,Z999⟩,(R (R Z2035 u8 8) u38 38),Z3245,(R (R Z4888 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4963,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1032,Z7337,Z1032,Z1032⟩,(R (R Z2219 u108 108) u123 123),Z3276⟩,⟨⟨(R (R (R Z350 u69 69) u72 72) u103 103),Z5400,(R (R (R Z350 u69 69) u72 72) u103 103),(R (R (R Z350 u69 69) u72 72) u103 103)⟩,⟨(R Z1248 u72 72),(R (R Z7577 u21 21) u85 85),(R Z1248 u72 72),(R Z1248 u72 72)⟩,(R u44 Z2453 44),Z3546⟩,⟨⟨Z686,(R Z5803 u120 120),Z686,Z686⟩,⟨Z1534,(R (R Z7762 u34 34) u98 98),Z1534,Z1534⟩,Z2755,Z3854⟩,⟨⟨Z816,(R (R Z6946 u21 21) u85 85),Z816,Z816⟩,(R Z1787 u36 36),(R u121 Z2973 121),(R (R Z4802 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u98 98),Z5083,(R (R Z87 u74 74) u98 98),(R (R Z87 u74 74) u98 98)⟩,⟨Z1112,(R (R Z7424 u34 34) u98 98),Z1112,Z1112⟩,(R u37 Z2278 37),(R Z3315 u120 120)⟩,⟨⟨(R u91 Z541 91),(R Z5470 u36 36),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1380 91),(R (R Z7607 u21 21) u85 85),(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R u121 Z2529 121),Z3642⟩,⟨⟨(R Z722 u74 74),Z5854,(R Z722 u74 74),(R Z722 u74 74)⟩,(R u27 Z1565 27),Z2815,(R (R Z4021 u8 8) u72 72)⟩,⟨⟨Z911,Z6988,Z911,Z911⟩,(R (R Z1868 u98 98) u108 108),(R (R Z3103 u108 108) u123 123),(R (R Z4843 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z5165,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1158,(R (R Z7493 u21 21) u85 85),Z1158,Z1158⟩,Z2382,Z3380⟩,⟨⟨Z608,Z5723,Z608,Z608⟩,⟨(R u91 Z1424 91),(R (R Z7650 u34 34) u98 98),(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2627,Z3696⟩,⟨⟨Z758,(R (R Z6796 u34 34) u98 98),Z758,Z758⟩,Z1620,Z2862,(R (R Z4736 u8 8) u72 72)⟩,⟨⟨(R u91 Z964 91),Z7062,(R u91 Z964 91),(R u91 Z964 91)⟩,(R u37 Z1961 37),Z3188,(R (R Z4870 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z5217,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R Z1200 u85 85),(R (R Z7525 u34 34) u98 98),(R Z1200 u85 85),(R Z1200 u85 85)⟩,(R u44 Z2436 44),Z3449⟩,⟨⟨(R (R Z669 u69 69) u109 109),(R Z5774 u36 36),(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,⟨Z1502,(R (R Z7737 u34 34) u98 98),Z1502,Z1502⟩,Z2662,Z3792⟩,⟨⟨Z778,Z6875,Z778,Z778⟩,Z1648,Z2879,(R (R (R Z4764 u8 8) u72 72) u120 120)⟩,⟨⟨Z1005,(R (R Z7132 u34 34) u98 98),Z1005,Z1005⟩,(R (R (R Z2062 u72 72) u103 103) u120 120),(R Z3258 u123 123),(R (R Z4892 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5017 u36 36) u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1037,(R (R Z7356 u34 34) u98 98),Z1037,Z1037⟩,(R u44 Z2226 44),Z3280⟩,⟨⟨(R u65 Z443 65),(R Z5408 u120 120),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R (R Z1252 u72 72) u120 120),(R (R Z7583 u21 21) u85 85),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,Z2465,Z3572⟩,⟨⟨(R u10 Z690 10),(R Z5813 u120 120),(R u10 Z690 10),(R u10 Z690 10)⟩,⟨Z1538,(R (R Z7767 u34 34) u98 98),Z1538,Z1538⟩,Z2766,Z3866⟩,⟨⟨(R Z825 u72 72),Z6956,(R Z825 u72 72),(R Z825 u72 72)⟩,Z1799,(R u121 Z2977 121),(R (R Z4807 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5091,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1132,(R (R Z7445 u34 34) u98 98),Z1132,Z1132⟩,Z2332,Z3339⟩,⟨⟨(R u91 Z550 91),Z5478,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1390 91),(R (R Z7620 u21 21) u85 85),(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2582,Z3649⟩,⟨⟨Z727,(R Z5870 u120 120),Z727,Z727⟩,(R u27 Z1572 27),Z2827,(R (R Z4039 u8 8) u72 72)⟩,⟨⟨Z924,(R (R Z6995 u34 34) u98 98),Z924,Z924⟩,(R u37 Z1880 37),(R u57 Z3118 57),(R (R Z4852 u8 8) u72 72)⟩⟩,⟨⟨⟨Z176,Z5177,Z176,Z176⟩,⟨Z1180,(R (R Z7498 u21 21) u85 85),Z1180,Z1180⟩,Z2403,Z3386⟩,⟨⟨(R Z616 u108 108),Z5735,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u91 Z1428 91),Z7683,(R u91 Z1428 91),(R u91 Z1428 91)⟩,(R Z2644 u123 123),Z3743⟩,⟨⟨Z763,(R (R Z6814 u21 21) u85 85),Z763,Z763⟩,Z1628,Z2866,(R (R Z4743 u8 8) u72 72)⟩,⟨⟨(R u91 Z973 91),Z7090,(R u91 Z973 91),(R u91 Z973 91)⟩,(R u37 Z1971 37),Z3205,(R (R Z4875 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),Z5278,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1206,(R (R Z7529 u34 34) u98 98),Z1206,Z1206⟩,(R u44 Z2440 44),Z3470⟩,⟨⟨Z673,(R Z5780 u36 36),Z673,Z673⟩,⟨Z1506,(R (R Z7744 u34 34) u98 98),Z1506,Z1506⟩,Z2675,Z3814⟩,⟨⟨Z790,Z6882,Z790,Z790⟩,Z1652,(R u121 Z2932 121),(R (R Z4775 u8 8) u72 72)⟩,⟨⟨Z1016,(R (R Z7136 u34 34) u98 98),Z1016,Z1016⟩,(R u44 (R u10 Z2130 10) 44),(R Z3263 u123 123),(R (R (R Z4900 u8 8) u72 72) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4942 u36 36),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1025,Z7301,Z1025,Z1025⟩,(R (R (R Z2169 u74 74) u98 98) u108 108),Z3268⟩,⟨⟨(R Z323 u8 8),(R Z5377 u36 36),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R Z1222 u8 8),Z7559,(R Z1222 u8 8),(R Z1222 u8 8)⟩,(R u44 Z2446 44),Z3489⟩,⟨⟨(R u10 Z678 10),Z5789,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨Z1512,(R (R Z7755 u34 34) u98 98),Z1512,Z1512⟩,Z2693,Z3822⟩,⟨⟨Z804,Z6926,Z804,Z804⟩,Z1657,(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R Z4790 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5029,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1095,(R (R Z7361 u34 34) u98 98),Z1095,Z1095⟩,(R u44 Z2235 44),Z3285⟩,⟨⟨(R u10 Z478 10),Z5441,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R (R Z1354 u74 74) u89 89),(R (R (R (R Z7591 u21 21) u34 34) u85 85) u98 98),(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,Z2481,Z3589⟩,⟨⟨Z705,(R Z5839 u120 120),Z705,Z705⟩,⟨Z1546,Z7803,Z1546,Z1546⟩,(R Z2778 u38 38),Z3876⟩,⟨⟨(R u65 Z866 65),(R (R Z6968 u21 21) u85 85),(R u65 Z866 65),(R u65 Z866 65)⟩,Z1850,(R Z3074 u59 59),(R (R (R Z4816 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5117 u36 36),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1138,(R (R Z7451 u34 34) u98 98),Z1138,Z1138⟩,(R Z2350 u38 38),Z3357⟩,⟨⟨(R u44 Z574 44),Z5673,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u27 Z1402 27),Z7640,(R u27 Z1402 27),(R u27 Z1402 27)⟩,Z2594,Z3666⟩,⟨⟨Z739,(R (R Z6738 u34 34) u98 98),Z739,Z739⟩,(R u91 Z1590 91),(R (R (R Z2853 u103 103) u117 117) u120 120),(R Z4633 u120 120)⟩,⟨⟨Z931,(R (R Z7000 u34 34) u98 98),Z931,Z931⟩,(R u102 (R u101 Z1934 101) 102),Z3166,(R (R (R Z4859 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R Z188 u72 72),(R Z5188 u120 120),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1193,Z7507,Z1193,Z1193⟩,Z2415,Z3415⟩,⟨⟨Z643,(R Z5749 u120 120),Z643,Z643⟩,⟨(R Z1470 u25 25),(R (R Z7696 u34 34) u98 98),(R Z1470 u25 25),(R Z1470 u25 25)⟩,Z2649,Z3750⟩,⟨⟨Z771,(R (R Z6842 u34 34) u98 98),Z771,Z771⟩,Z1640,Z2872,(R (R Z4753 u8 8) u72 72)⟩,⟨⟨Z985,(R (R Z7103 u21 21) u85 85),Z985,Z985⟩,(R (R Z2032 u36 36) u38 38),Z3219,(R (R (R Z4885 u8 8) u72 72) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4956 u36 36),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1029,(R (R Z7328 u21 21) u85 85),Z1029,Z1029⟩,Z2207,Z3273⟩,⟨⟨(R (R Z347 u69 69) u72 72),Z5387,(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨Z1228,(R (R Z7570 u21 21) u85 85),Z1228,Z1228⟩,Z2450,Z3540⟩,⟨⟨(R u10 Z683 10),(R Z5798 u120 120),(R u10 Z683 10),(R u10 Z683 10)⟩,⟨Z1527,(R (R Z7759 u34 34) u98 98),Z1527,Z1527⟩,(R u37 Z2703 37),Z3830⟩,⟨⟨Z810,(R (R Z6936 u34 34) u98 98),Z810,Z810⟩,(R u37 (R u1 Z1678 1) 37),(R u57 Z2950 57),(R (R (R Z4795 u8 8) u72 72) u120 120)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5041,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1109,(R (R (R (R Z7413 u21 21) u34 34) u85 85) u98 98),Z1109,Z1109⟩,(R u44 (R Z2245 u36 36) 44),Z3303⟩,⟨⟨(R u10 Z485 10),Z5461,(R u10 Z485 10),(R u10 Z485 10)⟩,⟨(R u27 Z1363 27),(R (R (R (R Z7595 u21 21) u34 34) u85 85) u98 98),(R u27 Z1363 27),(R u27 Z1363 27)⟩,(R u57 Z2490 57),Z3615⟩,⟨⟨(R Z719 u74 74),Z5850,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1550,Z7839,Z1550,Z1550⟩,Z2807,Z3886⟩,⟨⟨Z905,Z6979,Z905,Z905⟩,(R (R Z1865 u98 98) u108 108),(R Z3100 u123 123),(R (R (R Z4834 u8 8) u72 72) u120 120)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5141,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1145 u85 85),(R (R Z7489 u21 21) u85 85),(R Z1145 u85 85),(R Z1145 u85 85)⟩,(R Z2355 u38 38),Z3375⟩,⟨⟨(R u44 Z583 44),(R Z5714 u36 36),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u91 Z1421 91),(R (R Z7647 u34 34) u98 98),(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R Z2618 u59 59),Z3691⟩,⟨⟨Z754,Z6790,Z754,Z754⟩,(R u91 Z1598 91),(R (R Z2858 u103 103) u117 117),Z4727⟩,⟨⟨(R u27 Z941 27),Z7026,(R u27 Z941 27),(R u27 Z941 27)⟩,(R u102 (R u101 Z1941 101) 102),Z3175,(R (R (R Z4865 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R Z193 u72 72),Z5201,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R Z1197 u85 85),Z7519,(R Z1197 u85 85),(R Z1197 u85 85)⟩,(R (R Z2432 u103 103) u109 109),Z3443⟩,⟨⟨(R Z665 u69 69),(R Z5758 u36 36),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R (R Z1499 u85 85) u89 89),Z7723,(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,Z2656,Z3757⟩,⟨⟨Z775,(R (R Z6846 u34 34) u98 98),Z775,Z775⟩,Z1644,Z2876,(R (R Z4759 u8 8) u72 72)⟩,⟨⟨Z1001,Z7122,Z1001,Z1001⟩,(R (R Z2036 u8 8) u36 36),Z3246,(R (R Z4889 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5005,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1033,(R (R Z7343 u34 34) u98 98),Z1033,Z1033⟩,(R (R Z2220 u108 108) u123 123),Z3277⟩,⟨⟨(R (R Z352 u69 69) u103 103),Z5403,(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨(R Z1249 u120 120),(R (R (R (R Z7578 u21 21) u34 34) u85 85) u98 98),(R Z1249 u120 120),(R Z1249 u120 120)⟩,(R u44 Z2454 44),Z3550⟩,⟨⟨Z687,Z5804,Z687,Z687⟩,⟨Z1535,(R (R Z7763 u34 34) u98 98),Z1535,Z1535⟩,Z2757,Z3859⟩,⟨⟨Z819,Z6948,Z819,Z819⟩,(R Z1788 u36 36),(R u121 Z2974 121),(R (R (R Z4803 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨Z88,Z5085,Z88,Z88⟩,⟨Z1113,(R (R Z7434 u34 34) u98 98),Z1113,Z1113⟩,(R u37 Z2285 37),(R Z3316 u120 120)⟩,⟨⟨(R u91 Z544 91),(R Z5472 u36 36),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1381 91),(R (R Z7610 u21 21) u85 85),(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2541,Z3644⟩,⟨⟨(R Z723 u74 74),(R Z5857 u120 120),(R Z723 u74 74),(R Z723 u74 74)⟩,(R u27 Z1566 27),Z2817,(R (R Z4023 u8 8) u72 72)⟩,⟨⟨Z914,Z6989,Z914,Z914⟩,(R Z1869 u108 108),(R u57 Z3106 57),(R (R Z4846 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R Z5174 u120 120),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1167,(R (R Z7495 u21 21) u85 85),Z1167,Z1167⟩,Z2383,Z3382⟩,⟨⟨(R (R Z613 u74 74) u108 108),Z5724,(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨(R u91 Z1425 91),(R (R Z7651 u34 34) u98 98),(R u91 Z1425 91),(R u91 Z1425 91)⟩,Z2630,Z3727⟩,⟨⟨Z759,(R (R Z6806 u21 21) u85 85),Z759,Z759⟩,Z1621,Z2863,(R (R Z4740 u8 8) u72 72)⟩,⟨⟨(R u91 Z967 91),(R (R Z7072 u34 34) u98 98),(R u91 Z967 91),(R u91 Z967 91)⟩,(R u37 Z1962 37),Z3197,(R (R (R Z4872 u8 8) u72 72) u120 120)⟩⟩,⟨⟨⟨Z247,(R Z5218 u120 120),Z247,Z247⟩,⟨Z1201,(R (R Z7526 u34 34) u98 98),Z1201,Z1201⟩,Z2437,Z3463⟩,⟨⟨(R (R Z670 u69 69) u109 109),(R (R Z5775 u36 36) u120 120),(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,⟨Z1503,(R (R Z7738 u34 34) u98 98),Z1503,Z1503⟩,Z2665,Z3799⟩,⟨⟨Z781,Z6876,Z781,Z781⟩,Z1649,Z2884,(R (R Z4765 u8 8) u72 72)⟩,⟨⟨Z1008,(R (R Z7133 u34 34) u98 98),Z1008,Z1008⟩,(R u121 Z2093 121),(R Z3259 u123 123),(R (R (R Z4894 u8 8) u72 72) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5019 u36 36),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1038,(R (R Z7357 u34 34) u98 98),Z1038,Z1038⟩,(R u44 Z2227 44),Z3281⟩,⟨⟨(R u65 Z450 65),Z5409,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1253 u72 72) u120 120),(R (R Z7585 u21 21) u85 85),(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,Z2469,Z3575⟩,⟨⟨Z691,Z5816,Z691,Z691⟩,⟨Z1539,(R (R Z7768 u34 34) u98 98),Z1539,Z1539⟩,Z2768,Z3868⟩,⟨⟨(R Z827 u72 72),(R (R Z6959 u21 21) u85 85),(R Z827 u72 72),(R Z827 u72 72)⟩,(R (R Z1812 u97 97) u103 103),(R u121 Z2979 121),(R (R (R Z4809 u8 8) u72 72) u120 120)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5099,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1133,(R (R Z7447 u34 34) u98 98),Z1133,Z1133⟩,Z2341,Z3351⟩,⟨⟨(R u91 Z554 91),Z5491,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R Z7623 u21 21) u85 85),(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,(R Z2588 u98 98),Z3651⟩,⟨⟨Z728,(R Z5871 u120 120),Z728,Z728⟩,(R u91 Z1580 91),Z2829,Z4155⟩,⟨⟨Z926,(R (R Z6996 u34 34) u98 98),Z926,Z926⟩,(R u37 Z1882 37),(R u121 Z3132 121),(R (R (R Z4855 u8 8) u72 72) u120 120)⟩⟩,⟨⟨⟨Z181,Z5178,Z181,Z181⟩,⟨Z1181,(R (R Z7499 u21 21) u85 85),Z1181,Z1181⟩,Z2404,Z3388⟩,⟨⟨(R (R Z617 u74 74) u108 108),Z5736,(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨(R u91 Z1429 91),(R (R Z7688 u34 34) u98 98),(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R Z2645 u123 123),Z3745⟩,⟨⟨Z764,(R (R Z6815 u21 21) u85 85),Z764,Z764⟩,Z1629,Z2867,(R (R Z4744 u8 8) u72 72)⟩,⟨⟨(R u91 Z977 91),Z7093,(R u91 Z977 91),(R u91 Z977 91)⟩,(R u37 Z1972 37),Z3208,(R (R Z4876 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z272 u38 38),Z5282,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1212,(R (R Z7530 u34 34) u98 98),Z1212,Z1212⟩,(R u44 Z2441 44),Z3471⟩,⟨⟨Z674,(R (R Z5783 u36 36) u120 120),Z674,Z674⟩,⟨Z1507,(R (R Z7745 u34 34) u98 98),Z1507,Z1507⟩,Z2676,Z3816⟩,⟨⟨(R Z799 u8 8),(R (R Z6891 u34 34) u98 98),(R Z799 u8 8),(R Z799 u8 8)⟩,Z1653,(R u121 Z2933 121),(R (R Z4777 u8 8) u72 72)⟩,⟨⟨Z1018,Z7140,Z1018,Z1018⟩,(R (R Z2164 u98 98) u108 108),Z3264,(R (R Z4901 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4943,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1026,(R (R Z7310 u34 34) u98 98),Z1026,Z1026⟩,Z2170,Z3269⟩,⟨⟨(R Z324 u8 8),(R Z5379 u36 36),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R Z1224 u8 8),Z7565,(R Z1224 u8 8),(R Z1224 u8 8)⟩,(R u44 Z2447 44),Z3508⟩,⟨⟨Z680,Z5790,Z680,Z680⟩,⟨Z1513,(R (R Z7756 u34 34) u98 98),Z1513,Z1513⟩,(R Z2695 u120 120),Z3823⟩,⟨⟨Z806,Z6931,Z806,Z806⟩,Z1658,Z2946,(R (R Z4792 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z5033,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨Z1106,Z7371,Z1106,Z1106⟩,(R u44 Z2236 44),Z3291⟩,⟨⟨(R u10 Z481 10),Z5443,(R u10 Z481 10),(R u10 Z481 10)⟩,⟨(R (R Z1356 u74 74) u89 89),(R (R (R (R Z7592 u21 21) u34 34) u85 85) u98 98),(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,(R Z2482 u108 108),Z3596⟩,⟨⟨Z707,(R Z5847 u120 120),Z707,Z707⟩,⟨Z1547,Z7807,Z1547,Z1547⟩,(R Z2779 u38 38),Z3879⟩,⟨⟨(R (R Z878 u85 85) u89 89),(R (R Z6969 u21 21) u85 85),(R (R Z878 u85 85) u89 89),(R (R Z878 u85 85) u89 89)⟩,Z1851,Z3093,(R (R Z4817 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5123 u120 120),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1139,(R (R Z7452 u34 34) u98 98),Z1139,Z1139⟩,(R Z2351 u38 38),Z3359⟩,⟨⟨(R u10 Z576 10),Z5677,(R u10 Z576 10),(R u10 Z576 10)⟩,⟨(R u27 Z1403 27),(R (R Z7643 u34 34) u98 98),(R u27 Z1403 27),(R u27 Z1403 27)⟩,Z2600,Z3670⟩,⟨⟨Z747,(R (R Z6769 u34 34) u98 98),Z747,Z747⟩,(R u91 Z1592 91),(R (R (R Z2855 u103 103) u117 117) u120 120),(R Z4659 u120 120)⟩,⟨⟨Z932,Z7006,Z932,Z932⟩,(R u102 (R u101 Z1935 101) 102),Z3172,(R (R (R Z4861 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R Z189 u72 72),(R Z5189 u120 120),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1194,Z7509,Z1194,Z1194⟩,Z2418,Z3417⟩,⟨⟨Z645,Z5750,Z645,Z645⟩,⟨Z1476,Z7699,Z1476,Z1476⟩,Z2651,Z3752⟩,⟨⟨Z772,(R (R Z6843 u34 34) u98 98),Z772,Z772⟩,Z1641,Z2873,(R (R Z4755 u8 8) u72 72)⟩,⟨⟨Z989,(R (R Z7104 u21 21) u85 85),Z989,Z989⟩,(R (R (R Z2033 u8 8) u36 36) u38 38),(R Z3233 u59 59),(R (R Z4886 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4957,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1030,(R (R Z7330 u21 21) u85 85),Z1030,Z1030⟩,Z2214,Z3274⟩,⟨⟨(R (R (R Z348 u69 69) u72 72) u103 103),Z5390,(R (R (R Z348 u69 69) u72 72) u103 103),(R (R (R Z348 u69 69) u72 72) u103 103)⟩,⟨Z1229,(R (R Z7572 u21 21) u85 85),Z1229,Z1229⟩,Z2451,Z3542⟩,⟨⟨(R u10 Z684 10),Z5799,(R u10 Z684 10),(R u10 Z684 10)⟩,⟨Z1528,(R (R Z7760 u34 34) u98 98),Z1528,Z1528⟩,(R u37 Z2708 37),Z3832⟩,⟨⟨Z813,Z6940,Z813,Z813⟩,Z1765,(R u57 Z2952 57),(R (R Z4796 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5043 u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1110,(R (R Z7417 u21 21) u85 85),Z1110,Z1110⟩,(R u44 (R Z2248 u36 36) 44),(R Z3312 u120 120)⟩,⟨⟨(R u27 Z518 27),Z5462,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R (R (R Z7596 u21 21) u34 34) u85 85) u98 98),(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,(R u57 Z2499 57),Z3619⟩,⟨⟨(R Z720 u74 74),Z5852,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1552,Z7846,Z1552,Z1552⟩,Z2808,Z3888⟩,⟨⟨Z909,(R (R Z6982 u34 34) u98 98),Z909,Z909⟩,(R (R Z1866 u98 98) u108 108),(R (R Z3101 u108 108) u123 123),(R (R Z4840 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5148 u36 36),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1146 u85 85),(R (R Z7490 u21 21) u85 85),(R Z1146 u85 85),(R Z1146 u85 85)⟩,(R u102 Z2370 102),Z3376⟩,⟨⟨(R u44 Z585 44),(R Z5716 u36 36),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u91 Z1422 91),(R (R Z7648 u34 34) u98 98),(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z2623,Z3692⟩,⟨⟨Z755,Z6792,Z755,Z755⟩,Z1606,Z2860,(R (R Z4733 u8 8) u72 72)⟩,⟨⟨(R u27 Z945 27),Z7033,(R u27 Z945 27),(R u27 Z945 27)⟩,(R u37 Z1959 37),Z3178,(R (R (R Z4866 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z5211,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R Z1198 u85 85),(R (R Z7522 u34 34) u98 98),(R Z1198 u85 85),(R Z1198 u85 85)⟩,(R (R Z2434 u103 103) u109 109),Z3445⟩,⟨⟨(R (R Z666 u69 69) u109 109),(R (R Z5764 u36 36) u120 120),(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,⟨Z1500,(R (R Z7735 u34 34) u98 98),Z1500,Z1500⟩,Z2658,Z3763⟩,⟨⟨Z776,(R (R Z6847 u34 34) u98 98),Z776,Z776⟩,Z1646,Z2877,(R (R Z4761 u8 8) u72 72)⟩,⟨⟨Z1002,(R (R Z7128 u34 34) u98 98),Z1002,Z1002⟩,(R (R (R Z2037 u8 8) u36 36) u38 38),Z3247,(R (R (R Z4890 u8 8) u72 72) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5012 u36 36),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1034,Z7347,Z1034,Z1034⟩,(R (R Z2221 u108 108) u123 123),Z3278⟩,⟨⟨Z406,(R Z5404 u120 120),Z406,Z406⟩,⟨(R (R Z1250 u72 72) u120 120),(R (R Z7580 u21 21) u85 85),(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,Z2455,Z3551⟩,⟨⟨(R u10 Z688 10),(R Z5811 u120 120),(R u10 Z688 10),(R u10 Z688 10)⟩,⟨Z1536,(R (R Z7765 u34 34) u98 98),Z1536,Z1536⟩,Z2762,Z3860⟩,⟨⟨Z822,(R (R Z6949 u34 34) u98 98),Z822,Z822⟩,(R Z1789 u36 36),(R u121 Z2975 121),(R (R Z4804 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5089,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1114,Z7438,Z1114,Z1114⟩,(R u37 Z2291 37),Z3317⟩,⟨⟨(R u91 Z546 91),Z5474,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1387 91),(R (R Z7618 u21 21) u85 85),(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2554,Z3645⟩,⟨⟨Z724,(R Z5863 u120 120),Z724,Z724⟩,(R u27 Z1570 27),Z2819,(R (R (R Z4033 u8 8) u72 72) u120 120)⟩,⟨⟨Z918,(R (R Z6992 u34 34) u98 98),Z918,Z918⟩,(R (R Z1870 u98 98) u108 108),(R u57 Z3112 57),(R (R Z4850 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z5175,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨Z1168,(R (R Z7496 u21 21) u85 85),Z1168,Z1168⟩,Z2389,Z3384⟩,⟨⟨(R (R Z614 u74 74) u108 108),Z5725,(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨(R u91 Z1426 91),Z7673,(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2639,Z3729⟩,⟨⟨Z760,(R (R (R (R Z6808 u21 21) u34 34) u85 85) u98 98),Z760,Z760⟩,Z1622,Z2864,(R (R (R Z4741 u8 8) u36 36) u72 72)⟩,⟨⟨(R u91 Z970 91),(R (R Z7082 u21 21) u85 85),(R u91 Z970 91),(R u91 Z970 91)⟩,(R u37 Z1969 37),Z3199,(R (R Z4873 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),Z5221,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1202,(R (R Z7527 u34 34) u98 98),Z1202,Z1202⟩,Z2438,Z3465⟩,⟨⟨Z671,(R Z5776 u36 36),Z671,Z671⟩,⟨Z1504,(R (R Z7739 u34 34) u98 98),Z1504,Z1504⟩,(R Z2670 u36 36),Z3810⟩,⟨⟨Z784,Z6877,Z784,Z784⟩,Z1650,(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R Z4766 u8 8) u72 72)⟩,⟨⟨Z1009,(R (R Z7134 u34 34) u98 98),Z1009,Z1009⟩,(R u121 Z2100 121),(R Z3260 u123 123),(R (R (R Z4898 u8 8) u72 72) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z5021,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z1039,(R (R Z7358 u34 34) u98 98),Z1039,Z1039⟩,(R u44 Z2229 44),Z3282⟩,⟨⟨(R (R Z455 u74 74) u89 89),(R Z5412 u120 120),(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R u10 Z1324 10),(R (R Z7587 u21 21) u85 85),(R u10 Z1324 10),(R u10 Z1324 10)⟩,Z2470,Z3577⟩,⟨⟨Z699,(R Z5819 u120 120),Z699,Z699⟩,⟨Z1540,Z7784,Z1540,Z1540⟩,Z2771,Z3873⟩,⟨⟨(R Z828 u72 72),(R (R (R (R Z6961 u21 21) u34 34) u85 85) u98 98),(R Z828 u72 72),(R Z828 u72 72)⟩,(R (R Z1813 u97 97) u103 103),(R u121 Z2981 121),(R (R Z4810 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5102,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1134,(R (R Z7448 u34 34) u98 98),Z1134,Z1134⟩,Z2342,Z3352⟩,⟨⟨(R u91 Z555 91),(R Z5504 u120 120),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u27 Z1395 27),(R (R Z7624 u21 21) u85 85),(R u27 Z1395 27),(R u27 Z1395 27)⟩,(R Z2590 u98 98),Z3661⟩,⟨⟨Z729,Z5872,Z729,Z729⟩,(R u91 Z1584 91),Z2830,Z4163⟩,⟨⟨Z927,(R (R Z6997 u34 34) u98 98),Z927,Z927⟩,(R u37 Z1885 37),(R u121 Z3138 121),(R (R Z4856 u8 8) u72 72)⟩⟩,⟨⟨⟨Z182,Z5180,Z182,Z182⟩,⟨Z1182,(R (R Z7500 u21 21) u85 85),Z1182,Z1182⟩,Z2406,Z3390⟩,⟨⟨Z619,Z5737,Z619,Z619⟩,⟨(R u91 Z1430 91),(R (R Z7691 u34 34) u98 98),(R u91 Z1430 91),(R u91 Z1430 91)⟩,(R Z2646 u123 123),Z3746⟩,⟨⟨Z765,(R (R Z6819 u34 34) u98 98),Z765,Z765⟩,Z1630,Z2869,(R (R (R Z4747 u8 8) u72 72) u120 120)⟩,⟨⟨(R u91 Z979 91),(R (R Z7095 u21 21) u85 85),(R u91 Z979 91),(R u91 Z979 91)⟩,(R u37 Z1973 37),Z3209,(R (R (R Z4879 u8 8) u72 72) u120 120)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z5292,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1214,Z7554,Z1214,Z1214⟩,(R u44 Z2442 44),Z3472⟩,⟨⟨Z675,(R (R Z5785 u36 36) u120 120),Z675,Z675⟩,⟨Z1508,(R (R Z7746 u34 34) u98 98),Z1508,Z1508⟩,Z2681,Z3817⟩,⟨⟨(R Z801 u8 8),(R (R Z6919 u21 21) u85 85),(R Z801 u8 8),(R Z801 u8 8)⟩,Z1654,(R u121 Z2939 121),(R (R Z4778 u8 8) u72 72)⟩,⟨⟨Z1019,Z7159,Z1019,Z1019⟩,(R (R (R Z2165 u74 74) u98 98) u108 108),Z3265,(R (R Z4902 u8 8) u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20519 ok20519)
