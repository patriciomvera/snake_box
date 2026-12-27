import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s41776 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 70926889590849) (lf 8781541979780278698016) (lf 57349)) (node (lf 11745435815) (lf 878300894926897196) (lf 11745435815) (lf 11745435815)) (node (lf 70922862567457) (lf 7896161313535881281566) (lf 70922862567457) (lf 70922862567457)) (node (lf 108203214782563847118798886) (lf 999906877402497092) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 7379454317793297612932) (lf 3522857) (lf 8191237171017337569328) (lf 7379454317793297612932)) (node (lf 11142328850567662002214) (lf 1026943873429831776) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 1044945627757707400) (lf 1026930677881012270) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 59930565189677) (lf 720650712538939400) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 10671562903) (lf 3162463) (lf 8781713137456840015942) (lf 10671562903)) (node (lf 516153) (lf 954868683783176256) (lf 516153) (lf 516153)) (node (lf 1108003719927611542) (lf 1117024664016584800) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1153054011597586608) (lf 8560009903114404757516) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 1302559) (lf 107214867136570) (lf 1302559) (lf 1302559)) (node (lf 68723839311925) (lf 8412679151501408124952) (lf 68723839311925) (lf 68723839311925)) (node (lf 123710025162911) (lf 12013797408) (lf 123710025162911) (lf 123710025162911)) (node (lf 8523833451) (lf 7231916395095520575514) (lf 8523833451) (lf 8523833451)))) (node (node (node (lf 1335443) (lf 141304224751857) (lf 103365904662576) (lf 1335443)) (node (lf 10920940896786378440712) (lf 1135014320159031342) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 141300197728417) (lf 131954818482216) (lf 141300197728417) (lf 141300197728417)) (node (lf 57731273498665) (lf 1062958371697426502) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 918828892453707908) (lf 3506485) (lf 8781695110963702595632) (lf 918828892453707908)) (node (lf 16040583343) (lf 138554572824700) (lf 16040583343) (lf 16040583343)) (node (lf 1679557) (lf 8486529196882861523002) (lf 1679557) (lf 1679557)) (node (lf 139104127590605) (lf 7231916385199915925512) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 88520954929289) (lf 3195245) (lf 9445795942803289505896) (lf 88520954929289)) (node (lf 9076653869361316282518) (lf 1008923973939626070) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1794139) (lf 806221308240166920) (lf 1794139) (lf 1794139)) (node (lf 1859763) (lf 7305703363693911605260) (lf 1859763) (lf 1859763))) (node (node (lf 8191210140627843104918) (lf 878287699444989976) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 103916399665309) (lf 7084261378811794538524) (lf 103916399665309) (lf 103916399665309)) (node (lf 70925010329633) (lf 1153019921635999776) (lf 70925010329633) (lf 70925010329633)) (node (lf 14020102025499227619436) (lf 9445615755937240875034) (lf 14020102025499227619436) (lf 14020102025499227619436)))) (node (node (node (lf 2617319431) (lf 3162371) (lf 140750105870396) (lf 2617319431)) (node (lf 12550774947) (lf 1144021520219095098) (lf 12550774947) (lf 12550774947)) (node (lf 1728707) (lf 6862999537914772619308) (lf 1728707) (lf 1728707)) (node (lf 136905372803301) (lf 140746078945331) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 88520417976457) (lf 3375425) (lf 8781713131959281877052) (lf 88520417976457)) (node (lf 106114751783057) (lf 131951865495580) (lf 106114751783057) (lf 106114751783057)) (node (lf 184724396580942) (lf 1080990367291850816) (lf 184724396580942) (lf 184724396580942)) (node (lf 13503516619794991923246) (lf 891787498379329544) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 102815008776339) (lf 3375481) (lf 102815008776339) (lf 102815008776339)) (node (lf 12953526441) (lf 7895918115857467949080) (lf 12953526441) (lf 12953526441)) (node (lf 16980386011) (lf 806229005090111500) (lf 16980386011) (lf 16980386011)) (node (lf 16712114389) (lf 891789697402585100) (lf 16712114389) (lf 16712114389))) (node (node (lf 123705863954589) (lf 878307490923020316) (lf 123705863954589) (lf 123705863954589)) (node (lf 9298023808194401697964) (lf 9297933718055750565916) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 15504007331) (lf 16577708126) (lf 15504007331) (lf 15504007331)) (node (lf 16980549869) (lf 96767761055776) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 1188972292462395396) (lf 3162395) (lf 15838576720) (lf 1188972292462395396)) (node (lf 12685025453) (lf 16107765955) (lf 12685025453) (lf 12685025453)) (node (lf 12027664488512300269574) (lf 7896161321232462676012) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1925227) (lf 7305541231908302716936) (lf 1925227) (lf 1925227))) (node (node (lf 12147957893) (lf 3293511) (lf 8781695121958818873412) (lf 12147957893)) (node (lf 8855301943827497320592) (lf 783720902826508332) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1745093) (lf 1117019164847833190) (lf 1745093) (lf 1745093)) (node (lf 1144046262788341934) (lf 9445804897225986129928) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 10537361549) (lf 3408255) (lf 10537361549) (lf 10537361549)) (node (lf 12819325083) (lf 8264952076524132401176) (lf 12819325083) (lf 12819325083)) (node (lf 1135026967093543068) (lf 1112511163147206668) (lf 1135026967093543068) (lf 1135026967093543068)) (node (lf 2023655) (lf 87971265249306) (lf 2023655) (lf 2023655))) (node (node (lf 123708011454609) (lf 1116999920575774750) (lf 123708011454609) (lf 123708011454609)) (node (lf 12953575611) (lf 963880281889751068) (lf 12953575611) (lf 12953575611)) (node (lf 130307766132933) (lf 1112497971423395888) (lf 130307766132933) (lf 130307766132933)) (node (lf 141304358887615) (lf 7231970441589584003104) (lf 141304358887615) (lf 141304358887615))))) (node (node (node (node (lf 90119) (lf 14167680482238421270592) (lf 1062937480238071840) (lf 90119)) (node (lf 15503515811) (lf 1035935128222482476) (lf 15503515811) (lf 15503515811)) (node (lf 96718788228421268288241696) (lf 9371954882630858309662) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 131407277777095) (lf 1062957276212330564) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 221195) (lf 3440943) (lf 891809488611885104) (lf 221195)) (node (lf 1450159) (lf 1135030264486920288) (lf 1450159) (lf 1450159)) (node (lf 745551) (lf 9297996781644673400884) (lf 745551) (lf 745551)) (node (lf 1639378441399517228) (lf 8781370829800298774536) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 14429642899) (lf 3318163) (lf 1062971565098647632) (lf 14429642899)) (node (lf 1515687) (lf 1035933477075992640) (lf 1515687) (lf 1515687)) (node (lf 8120885333) (lf 9372063005305799114848) (lf 8120885333) (lf 8120885333)) (node (lf 2023669) (lf 96766418878476) (lf 2023669) (lf 2023669))) (node (node (lf 10551960982613844549654) (lf 13423370384) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 33538661785629) (lf 9371909843336049639448) (lf 33538661785629) (lf 33538661785629)) (node (lf 140202699579551) (lf 882793492458659872) (lf 140202699579551) (lf 140202699579551)) (node (lf 16980599003) (lf 8707655920994969059354) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 1089541) (lf 141304224686273) (lf 122057602613296) (lf 1089541)) (node (lf 101716705222793) (lf 1035935128759353396) (lf 101716705222793) (lf 101716705222793)) (node (lf 141300197630113) (lf 9150539916047970631720) (lf 141300197630113) (lf 141300197630113)) (node (lf 1621353597059760168) (lf 1153057307581481030) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 11745353863) (lf 3424567) (lf 8560172059089269456956) (lf 11745353863)) (node (lf 35737416622121) (lf 1144050657881211000) (lf 35737416622121) (lf 35737416622121)) (node (lf 1679501) (lf 131954818678848) (lf 1679501) (lf 1679501)) (node (lf 9298240007368016167084) (lf 7231970428395444469768) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 101715631349897) (lf 3342701) (lf 101715631349897) (lf 101715631349897)) (node (lf 3825639449) (lf 1144037460319125600) (lf 3825639449) (lf 3825639449)) (node (lf 8255135771) (lf 12013600776) (lf 8255135771) (lf 8255135771)) (node (lf 8389599349) (lf 8781442889593360089100) (lf 8389599349) (lf 8389599349))) (node (node (lf 53328528793629) (lf 109964250251288) (lf 53328528793629) (lf 53328528793629)) (node (lf 139100906021021) (lf 900812294920142876) (lf 139100906021021) (lf 139100906021021)) (node (lf 70925010214945) (lf 16577429564) (lf 70925010214945) (lf 70925010214945)) (node (lf 141304224768237) (lf 8707755000186771390490) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 1122439) (lf 3383707) (lf 127556503011396) (lf 1122439)) (node (lf 15772115107) (lf 1008913531800387648) (lf 15772115107) (lf 15772115107)) (node (lf 1459212463387459588) (lf 7084387488397454164012) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 136904835899561) (lf 1153043562411065438) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1204243) (lf 3522881) (lf 8707755023276515573828) (lf 1204243)) (node (lf 97318390276241) (lf 963857191340261406) (lf 97318390276241) (lf 97318390276241)) (node (lf 6107619411) (lf 131955624050772) (lf 6107619411) (lf 6107619411)) (node (lf 140203907735787) (lf 9445624753240890982408) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 981886983818403986) (lf 3473785) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 16711622825) (lf 7895963151853741735960) (lf 16711622825) (lf 16711622825)) (node (lf 16980386005) (lf 12013633548) (lf 16980386005) (lf 16980386005)) (node (lf 16980549813) (lf 8781541968785162420236) (lf 16980549813) (lf 16980549813))) (node (node (lf 106113677910161) (lf 1008913529384468508) (lf 106113677910161) (lf 106113677910161)) (node (lf 9298023808193998979228) (lf 1080962877084827676) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 64328745951333) (lf 16577790056) (lf 64328745951333) (lf 64328745951333)) (node (lf 9445872513900345131196) (lf 10738073632) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 92919001325703) (lf 3440927) (lf 129757271130206) (lf 92919001325703)) (node (lf 15906349229) (lf 963886881576763476) (lf 15906349229) (lf 15906349229)) (node (lf 127008023044231) (lf 9150548925446248644652) (lf 127008023044231) (lf 127008023044231)) (node (lf 8255299691) (lf 8707493781512778776584) (lf 8255299691) (lf 8255299691))) (node (node (lf 810733705035399300) (lf 3244363) (lf 999907975236288582) (lf 810733705035399300)) (node (lf 417827) (lf 109962706681900) (lf 417827) (lf 417827)) (node (lf 6376054867) (lf 8265105231896812109908) (lf 6376054867) (lf 6376054867)) (node (lf 132507192107185) (lf 7305604284502109274124) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10537361549) (lf 3211649) (lf 10537361549) (lf 10537361549)) (node (lf 35738222026805) (lf 9371810764144247308312) (lf 35738222026805) (lf 35738222026805)) (node (lf 53332690034719) (lf 1153019920293822476) (lf 53332690034719) (lf 53332690034719)) (node (lf 113643749955258445950943288) (lf 8560009910810986151962) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 8265006124671624773776) (lf 878300894658461736) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 12819325103) (lf 1117002669220626460) (lf 12819325103) (lf 12819325103)) (node (lf 1099008067021611234) (lf 882808893070671932) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 9445881521099734106302) (lf 8781496943784004911136) (lf 9445881521099734106302) (lf 9445881521099734106302))))) (node (node (node (node (lf 77978150488493595035746308) (lf 141304359002337) (lf 8707863089876363362336) (lf 77978150488493595035746308)) (node (lf 8486285992611741450374) (lf 1144021519279570988) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 141300197744829) (lf 1080958479843557416) (lf 141300197744829) (lf 141300197744829)) (node (lf 131407143297191) (lf 1153057307447263300) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1206988891270258698) (lf 3244337) (lf 8781541988576371720240) (lf 1206988891270258698)) (node (lf 131404458762415) (lf 1117018065000661092) (lf 131404458762415) (lf 131404458762415)) (node (lf 12175328519692063621130) (lf 1008916279774150708) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 139104396091627) (lf 107761266884616) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 7895918115861830975622) (lf 3457381) (lf 1071984262045827152) (lf 7895918115861830975622)) (node (lf 1466535) (lf 1144019868133081152) (lf 1466535) (lf 1466535)) (node (lf 8120885273) (lf 9298194966416557129828) (lf 8120885273) (lf 8120885273)) (node (lf 2007219) (lf 9395896332) (lf 2007219) (lf 2007219))) (node (node (lf 12819112095) (lf 125357412974692) (lf 12819112095) (lf 12819112095)) (node (lf 95509714830349899919687724) (lf 9150593950447406153752) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 1144037465621446814) (lf 87966299349024) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 17114816699) (lf 8560136011600552755226) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 9463472261) (lf 141303956119745) (lf 140749300564016) (lf 9463472261)) (node (lf 828759099802173576) (lf 1144021519816441908) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 9445602264933595480224) (lf 1080987067146305576) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 136904835916005) (lf 135804584968272) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 11678236816) (lf 3391803) (lf 8191246184813662093372) (lf 11678236816)) (node (lf 1369129474381430828) (lf 1008889889079164952) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 7449747535) (lf 8265105220901695832128) (lf 7449747535) (lf 7449747535)) (node (lf 9298240007367613317292) (lf 8707709954294892953608) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 50029859676187) (lf 3309935) (lf 50029859676187) (lf 50029859676187)) (node (lf 8120705081) (lf 1117019161089736806) (lf 8120705081) (lf 8120705081)) (node (lf 2056411) (lf 98415418146824) (lf 2056411) (lf 2056411)) (node (lf 8389566565) (lf 8560136003903971360780) (lf 8389566565) (lf 8389566565))) (node (node (lf 53330676293657) (lf 1008889885857701912) (lf 53330676293657) (lf 53330676293657)) (node (lf 106115557073053) (lf 9297915703657241051164) (lf 106115557073053) (lf 106115557073053)) (node (lf 17248821409) (lf 13288128563) (lf 17248821409) (lf 17248821409)) (node (lf 139105067180221) (lf 1044919782925271066) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 1237127) (lf 3293449) (lf 13288210502) (lf 1237127)) (node (lf 128655344107682) (lf 1116999922857476160) (lf 128655344107682) (lf 128655344107682)) (node (lf 8412670172896167502018) (lf 900825490133614636) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 132506789159081) (lf 1153057309863182440) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 1728659) (lf 3227973) (lf 1044942872669454404) (lf 1728659)) (node (lf 132503030833297) (lf 1144001176435408926) (lf 132503030833297) (lf 132503030833297)) (node (lf 8043744303020015894674) (lf 1026943873765376096) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 140203907735727) (lf 1152996279988125704) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 33537319477275) (lf 3375485) (lf 33537319477275) (lf 33537319477275)) (node (lf 67624059232283) (lf 7822194189957278826520) (lf 67624059232283) (lf 67624059232283)) (node (lf 16980385949) (lf 1112492471449255948) (lf 16980385949) (lf 16980385949)) (node (lf 9298276040562678857908) (lf 1062926485121794060) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 106113677893785) (lf 1135014318951071772) (lf 106113677893785) (lf 106113677893785)) (node (lf 4362592287) (lf 9150422815860589019164) (lf 4362592287) (lf 4362592287)) (node (lf 13134604257418583777378) (lf 16577822828) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 115457138711704186634747966) (lf 130852622024736) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 110512261111941) (lf 3244321) (lf 130857453863016) (lf 110512261111941)) (node (lf 130304007577741) (lf 1117009268907638868) (lf 130304007577741) (lf 130304007577741)) (node (lf 1035945575395639430) (lf 1080989266438029356) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1941739) (lf 6936669400828223897608) (lf 1941739) (lf 1941739))) (node (node (lf 954862087519223940) (lf 3211601) (lf 1153030364848586822) (lf 954862087519223940)) (node (lf 1466515) (lf 864790094165835828) (lf 1466515) (lf 1466515)) (node (lf 52232641470535) (lf 1117024663211278420) (lf 52232641470535) (lf 52232641470535)) (node (lf 141303419347177) (lf 8707556834106585333772) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1319069) (lf 16107724811) (lf 1319069) (lf 1319069)) (node (lf 33539064504365) (lf 1117002668952191000) (lf 33539064504365) (lf 33539064504365)) (node (lf 69825364451415) (lf 891811142845382682) (lf 69825364451415) (lf 69825364451415)) (node (lf 9445854497302812360888) (lf 107762474844186) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 15235080355) (lf 963877533915988008) (lf 15235080355) (lf 15235080355)) (node (lf 17114325167) (lf 9150611967044938924060) (lf 17114325167) (lf 17114325167)) (node (lf 1099008067021611204) (lf 135802303152188) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 2105473) (lf 8560172043696106668064) (lf 2105473) (lf 2105473))))) (node (node (node (node (lf 1597573) (lf 141304358969537) (lf 9445777888822361391136) (lf 1597573)) (node (lf 57727112241161) (lf 1008913530592428078) (lf 57727112241161) (lf 57727112241161)) (node (lf 106115557171377) (lf 963880282695057448) (lf 106115557171377) (lf 106115557171377)) (node (lf 9076870068535266164902) (lf 135802974240838) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 774704907479523460) (lf 3375413) (lf 1062946276331094064) (lf 774704907479523460)) (node (lf 1564847) (lf 1117019164512288870) (lf 1564847) (lf 1564847)) (node (lf 1794243) (lf 8265006138411358617658) (lf 1794243) (lf 1794243)) (node (lf 132507057823917) (lf 127552476479496) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 31338296188937) (lf 3457383) (lf 1153052355081388112) (lf 31338296188937)) (node (lf 2023615) (lf 126457260146790) (lf 2023615) (lf 2023615)) (node (lf 8120967193) (lf 1135043461646352504) (lf 8120967193) (lf 8120967193)) (node (lf 2056419) (lf 130851279847436) (lf 2056419) (lf 2056419))) (node (node (lf 12819095707) (lf 16107724944) (lf 12819095707) (lf 12819095707)) (node (lf 106115557187757) (lf 1117024659184746520) (lf 106115557187757) (lf 106115557187757)) (node (lf 8657838175) (lf 999897534305124384) (lf 8657838175) (lf 8657838175)) (node (lf 70926889607277) (lf 8191237158922709663770) (lf 70926889607277) (lf 70926889607277)))) (node (node (node (lf 13221601413) (lf 9482770506747171569856) (lf 122058407919676) (lf 13221601413)) (node (lf 8560118009301034123400) (lf 1035935129162006586) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 565315) (lf 9298194933431208296488) (lf 565315) (lf 565315)) (node (lf 132506789404873) (lf 129750358917200) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 11879456909) (lf 3195197) (lf 9445624781828193304636) (lf 11879456909)) (node (lf 132503030849709) (lf 864776900026302492) (lf 132503030849709) (lf 132503030849709)) (node (lf 184724396580942) (lf 1080987068756918336) (lf 184724396580942) (lf 184724396580942)) (node (lf 69826438291503) (lf 8191237149027105013768) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 85232590957989897477251082) (lf 3391859) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12953526453) (lf 7084252369413516525592) (lf 12953526453) (lf 12953526453)) (node (lf 14967070875) (lf 1071955126732570632) (lf 14967070875) (lf 14967070875)) (node (lf 7852564533) (lf 8560172032700990390284) (lf 7852564533) (lf 7852564533))) (node (node (lf 10625756967207516225560) (lf 1116999920173121560) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 139100905971885) (lf 900814493943431196) (lf 139100905971885) (lf 139100905971885)) (node (lf 15504023779) (lf 1466448) (lf 15504023779) (lf 15504023779)) (node (lf 141304224719037) (lf 8707863086577828479002) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 13356032135) (lf 3244301) (lf 130855172161606) (lf 13356032135)) (node (lf 59927477755949) (lf 117661167542358) (lf 59927477755949) (lf 59927477755949)) (node (lf 8412670172895966150788) (lf 9371810775139363586092) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8855486620552901755048) (lf 5682227753418909384712) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 14295441555) (lf 3162439) (lf 8560289157077627813956) (lf 14295441555)) (node (lf 132504104607889) (lf 1026913083681701928) (lf 132504104607889) (lf 132504104607889)) (node (lf 14295916741) (lf 1035953272043389028) (lf 14295916741) (lf 14295916741)) (node (lf 140203773452463) (lf 8707908112678497615880) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10478020867438799962124) (lf 3473789) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 12819341499) (lf 7822203197156533583896) (lf 12819341499) (lf 12819341499)) (node (lf 1135030266031145164) (lf 1112497969007476748) (lf 1135030266031145164) (lf 1135030266031145164)) (node (lf 974951) (lf 8781650055176219508748) (lf 974951) (lf 974951))) (node (node (lf 123708011454621) (lf 109964250300446) (lf 123708011454621) (lf 123708011454621)) (node (lf 8523341883) (lf 1080969474154692636) (lf 8523341883) (lf 8523341883)) (node (lf 130307766132963) (lf 17181892736) (lf 130307766132963) (lf 130307766132963)) (node (lf 141304358985967) (lf 792721500716531744) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 110512261243017) (lf 3457315) (lf 140753461313646) (lf 110512261243017)) (node (lf 61026184060967) (lf 131955758227542) (lf 61026184060967) (lf 61026184060967)) (node (lf 128106595131529) (lf 9298276000423524368428) (lf 128106595131529) (lf 128106595131529)) (node (lf 1925347) (lf 87970057289736) (lf 1925347) (lf 1925347))) (node (node (lf 5838675991) (lf 3342673) (lf 9445732873716808532038) (lf 5838675991)) (node (lf 12685090997) (lf 131953878761530) (lf 12685090997) (lf 12685090997)) (node (lf 118211661586583) (lf 1080990368768245846) (lf 118211661586583) (lf 118211661586583)) (node (lf 1153054011731837160) (lf 7231844329804901122060) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 12684861581) (lf 107213659177000) (lf 12684861581) (lf 12684861581)) (node (lf 68723570860077) (lf 9150539907251877609496) (lf 68723570860077) (lf 68723570860077)) (node (lf 105784551419033653416149022) (lf 1062947928685772826) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 2056315) (lf 127553684439066) (lf 2056315) (lf 2056315))) (node (node (lf 3154452519) (lf 131954482937896) (lf 3154452519) (lf 3154452519)) (node (lf 35738356260897) (lf 1144046257217454108) (lf 35738356260897) (lf 35738356260897)) (node (lf 61029942616103) (lf 107764152664132) (lf 61029942616103) (lf 61029942616103)) (node (lf 70927023808609) (lf 891800692518862880) (lf 70927023808609) (lf 70927023808609)))))) (node (node (node (node (node (lf 90117) (lf 70926889394241) (lf 9445624766435030515744) (lf 90117)) (node (lf 11342766215) (lf 878307491996762156) (lf 11342766215) (lf 11342766215)) (node (lf 35737953509409) (lf 9150539910550412492830) (lf 35737953509409) (lf 35737953509409)) (node (lf 108203214755541699262988326) (lf 1112511166905303108) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 7379454317793767399558) (lf 3391789) (lf 8560172052492199690288) (lf 7379454317793767399558)) (node (lf 1360147564766552102) (lf 1035951072684589152) (lf 1360147564766552102) (lf 1360147564766552102)) (node (lf 127556839325832) (lf 7084387492795500675124) (lf 127556839325832) (lf 127556839325832)) (node (lf 68726792429613) (lf 8191075019440519381000) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 10268893319) (lf 3211615) (lf 9445795924111591833670) (lf 10268893319)) (node (lf 93696104730989123072213014) (lf 963875883037933632) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1108007568553853078) (lf 1135039062526099552) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 974965) (lf 8707583855704349605900) (lf 974965) (lf 974965))) (node (node (lf 52229017165851) (lf 105562780467211) (lf 52229017165851) (lf 52229017165851)) (node (lf 35738221912093) (lf 1080981568514342936) (lf 35738221912093) (lf 35738221912093)) (node (lf 140202833862815) (lf 10738393120) (lf 140202833862815) (lf 140202833862815)) (node (lf 8523833435) (lf 7305703371390492999706) (lf 8523833435) (lf 8523833435)))) (node (node (node (lf 1597587) (lf 141304224751841) (lf 107763951239216) (lf 1597587)) (node (lf 97318121824393) (lf 878307492533633076) (lf 97318121824393) (lf 97318121824393)) (node (lf 106115288670369) (lf 1117002670025932840) (lf 106115288670369) (lf 106115288670369)) (node (lf 66527500754985) (lf 1112518863621029958) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 10671497351) (lf 3522869) (lf 7305793462074738245692) (lf 10671497351)) (node (lf 1450033) (lf 139654083887171) (lf 1450033) (lf 1450033)) (node (lf 15906480325) (lf 9298194943326812946490) (lf 15906480325) (lf 15906480325)) (node (lf 139104127590573) (lf 7305703361494888349704) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10805780617) (lf 3244397) (lf 9445804950002544263272) (lf 10805780617)) (node (lf 1515577) (lf 131955757809750) (lf 1515577) (lf 1515577)) (node (lf 6376087635) (lf 1112466082901360648) (lf 6376087635) (lf 6376087635)) (node (lf 1728691) (lf 792710505600253964) (lf 1728691) (lf 1728691))) (node (node (lf 1318945) (lf 878294296514854936) (lf 1318945) (lf 1318945)) (node (lf 139100906021045) (lf 8412426952121298173980) (lf 139100906021045) (lf 139100906021045)) (node (lf 8657838161) (lf 12013928496) (lf 8657838161) (lf 8657838161)) (node (lf 114852675792889672658419772) (lf 891797393983979546) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 4764803079) (lf 3252619) (lf 108864805060676) (lf 4764803079)) (node (lf 15772115117) (lf 109964250579008) (lf 15772115117) (lf 15772115117)) (node (lf 1859779) (lf 7084360466799689891884) (lf 1859779) (lf 1859779)) (node (lf 132506789388489) (lf 140749501890640) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 97317584773261) (lf 3408193) (lf 891820483728162884) (lf 97317584773261)) (node (lf 132504104607919) (lf 1116978479159509020) (lf 132504104607919) (lf 132504104607919)) (node (lf 22549364817) (lf 1117024661869101120) (lf 22549364817) (lf 22549364817)) (node (lf 13503584176538449985582) (lf 8191246156226359771144) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 120409073901723) (lf 3408249) (lf 120409073901723) (lf 120409073901723)) (node (lf 12953526425) (lf 8264852997332330070040) (lf 12953526425) (lf 12953526425)) (node (lf 15101288605) (lf 806232303625043980) (lf 15101288605) (lf 15101288605)) (node (lf 16712114357) (lf 8191246158425383026700) (lf 16712114357) (lf 16712114357))) (node (node (lf 88521357598865) (lf 109964250284060) (lf 88521357598865) (lf 88521357598865)) (node (lf 9298023808194401697948) (lf 1080959578549895196) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 8634112179769926238370) (lf 15570108467) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 139104664527037) (lf 103364830920736) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1188972293469052934) (lf 3195163) (lf 15972810832) (lf 1188972293469052934)) (node (lf 11879686285) (lf 136352865214584) (lf 11879686285) (lf 11879686285)) (node (lf 12027736546106338197510) (lf 8265096202707324796972) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7449976939) (lf 630578719991365640) (lf 7449976939) (lf 7449976939))) (node (node (lf 14295441541) (lf 3342663) (lf 8781713136357328388164) (lf 14295441541)) (node (lf 8855301943827497287824) (lf 810742500590780460) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 2007253) (lf 136355549610104) (lf 2007253) (lf 2007253)) (node (lf 1144045712696983726) (lf 84671790792716) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 12684861595) (lf 3441023) (lf 12684861595) (lf 12684861595)) (node (lf 16845856923) (lf 8264979098121896673304) (lf 16845856923) (lf 16845856923)) (node (lf 1135030265628426396) (lf 1062947927746248716) (lf 1135030265628426396) (lf 1135030265628426396)) (node (lf 2023639) (lf 7231844337501482516506) (lf 2023639) (lf 2023639))) (node (node (lf 7084274890716363292816) (lf 1135014319085289502) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 12953575599) (lf 1008916278163537948) (lf 12953575599) (lf 12953575599)) (node (lf 134705812644037) (lf 135801497845808) (lf 134705812644037) (lf 134705812644037)) (node (lf 141304358756543) (lf 7305757417884556427296) (lf 141304358756543) (lf 141304358756543))))) (node (node (node (node (lf 155655) (lf 14167680481138641207360) (lf 1071944679627030560) (lf 155655)) (node (lf 11745419399) (lf 131954482970668) (lf 11745419399) (lf 11745419399)) (node (lf 96718788228421268019740704) (lf 1144046257351671838) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 131407277777063) (lf 1071964475467087940) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1155085) (lf 3457327) (lf 8191246178216592326704) (lf 1155085)) (node (lf 16040468655) (lf 1144037463741677664) (lf 16040468655) (lf 16040468655)) (node (lf 876623) (lf 8265006135112823734324) (lf 876623) (lf 876623)) (node (lf 13429788191944845590572) (lf 9445453616455050592264) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 10671546503) (lf 3514795) (lf 1071978764487606352) (lf 10671546503)) (node (lf 1515671) (lf 131954281414720) (lf 1515671) (lf 1515671)) (node (lf 5839167513) (lf 9372081019704308629600) (lf 5839167513) (lf 5839167513)) (node (lf 2056437) (lf 103363488743436) (lf 2056437) (lf 2056437))) (node (node (lf 10805829787) (lf 116561319952468) (lf 10805829787) (lf 10805829787)) (node (lf 68723570810925) (lf 8412724187497681911832) (lf 68723570810925) (lf 68723570810925)) (node (lf 1144037465621479638) (lf 882803943993278496) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 16980598971) (lf 8781442897289941483546) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 872488965) (lf 141304224555201) (lf 127555160834096) (lf 872488965)) (node (lf 128105521225897) (lf 131954483036212) (lf 128105521225897) (lf 128105521225897)) (node (lf 7121298999747529801888) (lf 8486466136592473571368) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1621361843598311464) (lf 122052099571763) (lf 1621361843598311464) (lf 1621361843598311464))) (node (node (lf 95668115996806) (lf 3473719) (lf 8707746011679214305340) (lf 95668115996806)) (node (lf 35737416605737) (lf 1144052856904466556) (lf 35737416605737) (lf 35737416605737)) (node (lf 15906480269) (lf 8265096213702441074752) (lf 15906480269) (lf 15906480269)) (node (lf 8855504637150434525356) (lf 7305757404690416893960) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 828750302635278472) (lf 3162479) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 8120639541) (lf 131956697333860) (lf 8120639541) (lf 8120639541)) (node (lf 12765696389844703002650) (lf 16577003528) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 8121131109) (lf 7231970430594467725324) (lf 8121131109) (lf 8121131109))) (node (node (lf 35736342749209) (lf 954870333587488792) (lf 35736342749209) (lf 35736342749209)) (node (lf 106115557138605) (lf 8412471988117571960860) (lf 106115557138605) (lf 106115557138605)) (node (lf 17248821471) (lf 13153894451) (lf 17248821471) (lf 17248821471)) (node (lf 17249050875) (lf 8781541976481743814682) (lf 17249050875) (lf 17249050875)))) (node (node (node (lf 10134560903) (lf 3178761) (lf 129755526299716) (lf 10134560903)) (node (lf 102266259734690) (lf 1026927930309902400) (lf 102266259734690) (lf 102266259734690)) (node (lf 1459221259480481796) (lf 1080966176693501996) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 128108474212521) (lf 1153057309192093790) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 1812127763) (lf 3547567) (lf 8781541999571487998020) (lf 1812127763)) (node (lf 132503030833321) (lf 1008893187614048286) (lf 132503030833321) (lf 132503030833321)) (node (lf 14430150867) (lf 1008923977697722454) (lf 14430150867) (lf 14430150867)) (node (lf 132507192090799) (lf 999873890375827464) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 981886983952621714) (lf 3539321) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 16711622809) (lf 8264898033328603856920) (lf 16711622809) (lf 16711622809)) (node (lf 15101239453) (lf 9396215820) (lf 15101239453) (lf 15101239453)) (node (lf 16443547861) (lf 9445624755439914237964) (lf 16443547861) (lf 16443547861))) (node (node (lf 123705863954577) (lf 1035935127148740636) (lf 123705863954577) (lf 123705863954577)) (node (lf 1564735) (lf 7084387479601361141788) (lf 1564735) (lf 1564735)) (node (lf 59930430971973) (lf 15838576691) (lf 59930430971973) (lf 59930430971973)) (node (lf 2089087) (lf 122056528871456) (lf 2089087) (lf 2089087)))) (node (node (node (lf 110511187370119) (lf 3490079) (lf 130856782774366) (lf 110511187370119)) (node (lf 15906218125) (lf 1008922877850550356) (lf 15906218125) (lf 15906218125)) (node (lf 1035945575462789314) (lf 1080987067414741036) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16040960235) (lf 8781280757807751200776) (lf 16040960235) (lf 16040960235))) (node (node (lf 954848893111255172) (lf 3293515) (lf 1044943972181082182) (lf 954848893111255172)) (node (lf 1482931) (lf 131952939237420) (lf 1482931) (lf 1482931)) (node (lf 5839151175) (lf 1080981572540874836) (lf 5839151175) (lf 5839151175)) (node (lf 141303419363561) (lf 693631313797922828) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 12684861595) (lf 3309953) (lf 12684861595) (lf 12684861595)) (node (lf 35738222026797) (lf 963880281621315608) (lf 35738222026797) (lf 35738222026797)) (node (lf 69825498701911) (lf 806232304564568090) (lf 69825498701911) (lf 69825498701911)) (node (lf 141303956283625) (lf 8707583863400931000346) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 8265006124671490523280) (lf 878304193193394216) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 12819325087) (lf 8412670146501176623132) (lf 12819325087) (lf 12819325087)) (node (lf 1062977070778040516) (lf 1112496872717058108) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 9445881521099733975230) (lf 7305793446681575456800) (lf 9445881521099733975230) (lf 9445881521099733975230))))) (node (node (node (node (lf 1106053) (lf 141304359002305) (lf 8781650066171335786528) (lf 1106053)) (node (lf 1384489) (lf 878300895061114926) (lf 1384489) (lf 1384489)) (node (lf 106115691323553) (lf 9297996775047603634216) (lf 106115691323553) (lf 106115691323553)) (node (lf 9076870068535266394310) (lf 108857020432435) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 9887652997285959254020) (lf 3260721) (lf 9445624775231123537968) (lf 9887652997285959254020)) (node (lf 16040468655) (lf 1135032463510175844) (lf 16040468655) (lf 16040468655)) (node (lf 1679555) (lf 1026930678283665460) (lf 1679555) (lf 1679555)) (node (lf 139104127639781) (lf 108860778528776) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 1253401) (lf 3539301) (lf 1153049056546455632) (lf 1253401)) (node (lf 1466519) (lf 116561655496788) (lf 1466519) (lf 1466519)) (node (lf 8120967253) (lf 9371981942711529554020) (lf 8120967253) (lf 8120967253)) (node (lf 2056439) (lf 122055186694156) (lf 2056439) (lf 2056439))) (node (node (lf 14966595743) (lf 126456924602470) (lf 14966595743) (lf 14966595743)) (node (lf 95509714830349899919622172) (lf 9298167903037351002136) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 1144036915530088606) (lf 98417028759584) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 16846119099) (lf 8707709964190497603610) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 1122437) (lf 141303419248833) (lf 107764756545596) (lf 1122437)) (node (lf 1044936280432255142) (lf 878307492936286266) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 9445602264933327044768) (lf 9298167911833444024360) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 128108608659657) (lf 135805256138832) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 11678236806) (lf 3440955) (lf 8560181066288524214332) (lf 11678236806)) (node (lf 1369129474381414440) (lf 756690508969213980) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 6375989319) (lf 8486466149786613104704) (lf 6375989319) (lf 6375989319)) (node (lf 1957999) (lf 8781496930589865377800) (lf 1957999) (lf 1957999))) (node (node (lf 50029725442067) (lf 3342703) (lf 50029725442067) (lf 50029725442067)) (node (lf 3825541145) (lf 136355549151352) (lf 3825541145) (lf 3825541145)) (node (lf 1794203) (lf 135798813491208) (lf 1794203) (lf 1794203)) (node (lf 8389566549) (lf 7305793435686459179020) (lf 8389566549) (lf 8389566549))) (node (node (lf 10625612834976808796184) (lf 1008913529116033048) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 139101174472877) (lf 6641602571436743295004) (lf 139101174472877) (lf 139101174472877)) (node (lf 140752589668512) (lf 13289021510) (lf 140752589668512) (lf 140752589668512)) (node (lf 16980598973) (lf 1062934181703188506) (lf 16980598973) (lf 16980598973)))) (node (node (node (lf 1368199) (lf 3326217) (lf 122059079008326) (lf 1368199)) (node (lf 128655344124066) (lf 1135014321366990912) (lf 128655344124066) (lf 128655344124066)) (node (lf 7822338331541218279556) (lf 8265006130714777223212) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 136904835670185) (lf 1071986465699643500) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 14161207443) (lf 3260741) (lf 1062957271447371844) (lf 14161207443)) (node (lf 106114751733905) (lf 774711504548495400) (lf 106114751733905) (lf 106114751733905)) (node (lf 1744981) (lf 131956429357152) (lf 1744981) (lf 1744981)) (node (lf 140203773485287) (lf 8560289124092278980616) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 33537051025421) (lf 3391869) (lf 33537051025421) (lf 33537051025421)) (node (lf 11585104751533025091634) (lf 7895981166252251250712) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 16980287693) (lf 882803942651101196) (lf 16980287693) (lf 16980287693)) (node (lf 2023543) (lf 1071933684510752780) (lf 2023543) (lf 2023543))) (node (node (lf 123705863938201) (lf 1144021518205829148) (lf 123705863938201) (lf 123705863938201)) (node (lf 8523358271) (lf 900825489059872796) (lf 8523358271) (lf 8523358271)) (node (lf 13134568226422340206660) (lf 15973376110) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 115457138711704186634616894) (lf 140748226822176) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 92919001391241) (lf 3277089) (lf 140753058660456) (lf 92919001391241)) (node (lf 130304812884109) (lf 1135023667417153620) (lf 130304812884109) (lf 130304812884109)) (node (lf 128106595147973) (lf 9150611975841031946284) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040943843) (lf 7305604282303086018568) (lf 16040943843) (lf 16040943843))) (node (node (lf 954862087519273092) (lf 3244369) (lf 8560289158177139441734) (lf 954862087519273092)) (node (lf 1482805) (lf 131953476108340) (lf 1482805) (lf 1482805)) (node (lf 52232641372183) (lf 1144046260975550548) (lf 52232641372183) (lf 52232641372183)) (node (lf 132507057856689) (lf 8781343810401557757964) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 103914654638221) (lf 107212585435160) (lf 103914654638221) (lf 103914654638221)) (node (lf 33539064504349) (lf 7896161310237346398232) (lf 33539064504349) (lf 33539064504349)) (node (lf 69825364451359) (lf 98416626106394) (lf 69825364451359) (lf 69825364451359)) (node (lf 1153058410315284664) (lf 108861986488346) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1859747) (lf 1008913530189774888) (lf 1859747) (lf 1859747)) (node (lf 17114325151) (lf 9371972895929856196636) (lf 17114325151) (lf 17114325151)) (node (lf 1892455) (lf 1112518862949941308) (lf 1892455) (lf 1892455)) (node (lf 70927023841401) (lf 8707745996286051516448) (lf 70927023841401) (lf 70927023841401))))) (node (node (node (node (lf 1204359) (lf 141304358904033) (lf 8781713116566119088160) (lf 1204359)) (node (lf 31339370061833) (lf 1035935128356700206) (lf 31339370061833) (lf 31339370061833)) (node (lf 141300197728441) (lf 1008916278968844328) (lf 141300197728441) (lf 141300197728441)) (node (lf 9076870067985174806694) (lf 999907980940656710) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 918820095555379332) (lf 3391797) (lf 1071953475720052784) (lf 918820095555379332)) (node (lf 16040583343) (lf 1135033563021803622) (lf 16040583343) (lf 16040583343)) (node (lf 1925315) (lf 1080969476167958586) (lf 1925315) (lf 1925315)) (node (lf 139104396091597) (lf 129751499767816) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 2214797321) (lf 3539303) (lf 8781695136252470034526) (lf 2214797321)) (node (lf 1368215) (lf 16107765904) (lf 1368215) (lf 1368215)) (node (lf 1549291054145634328) (lf 1144050660901109880) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 2056403) (lf 140746884644876) (lf 2056403) (lf 2056403))) (node (node (lf 14966579355) (lf 136352529252472) (lf 14966579355) (lf 14966579355)) (node (lf 106115557187741) (lf 1144046256949018648) (lf 106115557187741) (lf 106115557187741)) (node (lf 6510338081) (lf 1062947929088426016) (lf 6510338081) (lf 6510338081)) (node (lf 68727732019261) (lf 8560172040397571784730) (lf 68727732019261) (lf 68727732019261)))) (node (node (node (lf 1613957) (lf 9482770506746634698944) (lf 127555966140476) (lf 1613957)) (node (lf 1044936280432255112) (lf 131954483085370) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 581699) (lf 9371981909726180720680) (lf 581699) (lf 581699)) (node (lf 132506789404841) (lf 135805524607056) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 10805715081) (lf 3277117) (lf 999902477678149692) (lf 10805715081)) (node (lf 106114751783081) (lf 954848892573876252) (lf 106114751783081) (lf 106114751783081)) (node (lf 184724396580942) (lf 9150593972437638709312) (lf 184724396580942) (lf 184724396580942)) (node (lf 69826438094895) (lf 8560172030501967134728) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 85232590957988797898440714) (lf 3473779) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 12416622761) (lf 7822122132363240767512) (lf 12416622761) (lf 12416622761)) (node (lf 14698569883) (lf 1112519958971924488) (lf 14698569883) (lf 14698569883)) (node (lf 7852433461) (lf 8707745985290935238668) (lf 7852433461) (lf 7852433461))) (node (node (lf 10625756967207516209176) (lf 1135014318682636312) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 139100905971869) (lf 8486276978811053899804) (lf 139100905971869) (lf 139100905971869)) (node (lf 15772459235) (lf 974928) (lf 15772459235) (lf 15772459235)) (node (lf 17249050861) (lf 8781650062872800903194) (lf 17249050861) (lf 17249050861)))) (node (node (node (lf 1122313) (lf 3260685) (lf 140750776959046) (lf 1122313)) (node (lf 59926672416781) (lf 123158725681248) (lf 59926672416781) (lf 59926672416781)) (node (lf 1630279) (lf 1026930677746794540) (lf 1630279) (lf 1630279)) (node (lf 9150634525732254580904) (lf 5903588682303826657288) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 14295670931) (lf 3211591) (lf 8707863109667572662340) (lf 14295670931)) (node (lf 7084346957107568115856) (lf 131952670801960) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 1745107) (lf 131956697792612) (lf 1745107) (lf 1745107)) (node (lf 1144046262788374758) (lf 8781695088973470040072) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 10805813403) (lf 3539325) (lf 10805813403) (lf 10805813403)) (node (lf 12685107355) (lf 7895990173451506008088) (lf 12685107355) (lf 12685107355)) (node (lf 1008926177527169180) (lf 98415686582284) (lf 1008926177527169180) (lf 1008926177527169180)) (node (lf 974935) (lf 9445732841830971326476) (lf 974935) (lf 974935))) (node (node (lf 106113677861009) (lf 963877533244899358) (lf 106113677861009) (lf 106113677861009)) (node (lf 4228243487) (lf 9150449837458353291292) (lf 4228243487) (lf 4228243487)) (node (lf 128108474425541) (lf 1112492473865175088) (lf 128108474425541) (lf 128108474425541)) (node (lf 141304358985951) (lf 8191147090228696973344) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 6198790635083801870468) (lf 3375401) (lf 7231970450385677025328) (lf 6198790635083801870468)) (node (lf 61027123601455) (lf 1117010368419266646) (lf 61027123601455) (lf 61027123601455)) (node (lf 127556839325892) (lf 9372062976718496792620) (lf 127556839325892) (lf 127556839325892)) (node (lf 2056427) (lf 6493974564656153624584) (lf 2056427) (lf 2056427))) (node (node (lf 2080563219) (lf 3211609) (lf 8707908146763358076998) (lf 2080563219)) (node (lf 16443187381) (lf 1116994971833925690) (lf 16443187381) (lf 16443187381)) (node (lf 122609976533143) (lf 9150621006130030886998) (lf 122609976533143) (lf 122609976533143)) (node (lf 1085498367919587504) (lf 7305631306099873546252) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1286285) (lf 107213927612460) (lf 1286285) (lf 1286285)) (node (lf 68723570860061) (lf 9298113859841822457880) (lf 68723570860061) (lf 68723570860061)) (node (lf 105785658228184424664121374) (lf 1071955127940530202) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 8523849851) (lf 129752707727386) (lf 8523849851) (lf 8523849851))) (node (node (lf 6912548903) (lf 1116999921246863400) (lf 6912548903) (lf 6912548903)) (node (lf 35738222010417) (lf 9298275991627431346204) (lf 35738222010417) (lf 35738222010417)) (node (lf 57731273252903) (lf 107760126132292) (lf 57731273252903) (lf 57731273252903)) (node (lf 70927023808577) (lf 8191246169420499304480) (lf 70927023808577) (lf 70927023808577)))))) (node (node (node (node (node (lf 155653) (lf 70926620958785) (lf 999887084515360800) (lf 155653)) (node (lf 15503532199) (lf 109964250415148) (lf 15503532199) (lf 15503532199)) (node (lf 70922862469153) (lf 9150548917749667250206) (lf 70922862469153) (lf 70922862469153)) (node (lf 131407277777123) (lf 1044942877702815812) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 7379454317793767399556) (lf 3359023) (lf 8707746005082144538672) (lf 7379454317793767399556)) (node (lf 11879702695) (lf 131956429316192) (lf 11879702695) (lf 11879702695)) (node (lf 127556839309448) (lf 8264979113515059462196) (lf 127556839309448) (lf 127556839309448)) (node (lf 1639378441399517284) (lf 8560009900915381501960) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 14429659287) (lf 3244383) (lf 9445804931310846591046) (lf 14429659287)) (node (lf 1515699) (lf 1008911879311720512) (lf 1515699) (lf 1515699)) (node (lf 9076798001593970114710) (lf 1144046261780856928) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 958563) (lf 8781370831999322030092) (lf 958563) (lf 958563))) (node (node (lf 52228882915351) (lf 107215269789760) (lf 52228882915351) (lf 52228882915351)) (node (lf 68723839311917) (lf 9150548914451132366872) (lf 68723839311917) (lf 68723839311917)) (node (lf 122610245099679) (lf 16577200160) (lf 122610245099679) (lf 122610245099679)) (node (lf 17114833147) (lf 792718202181648410) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 1597603) (lf 141304224751809) (lf 108863462883376) (lf 1597603)) (node (lf 128104984289447) (lf 109964250480692) (lf 128104984289447) (lf 128104984289447)) (node (lf 141300197695665) (lf 7896161319033439420456) (lf 141300197695665) (lf 141300197695665)) (node (lf 66527500738601) (lf 1112519963132674118) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 11745239175) (lf 3359031) (lf 882808886426894396) (lf 11745239175)) (node (lf 26941189365801) (lf 139654084452478) (lf 26941189365801) (lf 26941189365801)) (node (lf 13758931085) (lf 1008916280579457088) (lf 13758931085) (lf 13758931085)) (node (lf 139104127393965) (lf 8191147077034557440008) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 12416458905) (lf 3260781) (lf 9445804952201567518828) (lf 12416458905)) (node (lf 4362543157) (lf 1144031962760986710) (lf 4362543157) (lf 4362543157)) (node (lf 8255168603) (lf 806229004821676040) (lf 8255168603) (lf 8255168603)) (node (lf 9224480056518695862450) (lf 8191147079233580695564) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 18144022470681) (lf 878296495538143256) (lf 18144022470681) (lf 18144022470681)) (node (lf 103916399599773) (lf 1080950782456741916) (lf 103916399599773) (lf 103916399599773)) (node (lf 6510223393) (lf 16577331248) (lf 6510223393) (lf 6510223393)) (node (lf 14020102025499227619388) (lf 8191246166121964421146) (lf 14020102025499227619388) (lf 14020102025499227619388)))) (node (node (node (lf 4764917767) (lf 3318163) (lf 13153992772) (lf 4764917767)) (node (lf 15772016803) (lf 954870336271843392) (lf 15772016803) (lf 15772016803)) (node (lf 1613893) (lf 1080962878158569516) (lf 1613893) (lf 1613893)) (node (lf 132506789388457) (lf 140746079264848) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 97317584773257) (lf 3440961) (lf 8191246189211708604484) (lf 97317584773257)) (node (lf 132503030849681) (lf 1134992877669023772) (lf 132503030849681) (lf 132503030849681)) (node (lf 5839167571) (lf 1135039060378615872) (lf 5839167571) (lf 5839167571)) (node (lf 13503584176538181550126) (lf 8707754990291166740488) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 837756402579759250) (lf 3424633) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 16711688377) (lf 9150296712871999160344) (lf 16711688377) (lf 16711688377)) (node (lf 14698586269) (lf 1112477078286237708) (lf 14698586269) (lf 14698586269)) (node (lf 16980549861) (lf 8560181039900245147660) (lf 16980549861) (lf 16980549861))) (node (node (lf 106113677910169) (lf 954870333855924252) (lf 106113677910169) (lf 106113677910169)) (node (lf 9298023808194401632412) (lf 6862999529118679597084) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1876069) (lf 15570722920) (lf 1876069) (lf 1876069)) (node (lf 16980549821) (lf 107762877497376) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 1188972293469052932) (lf 3490077) (lf 17180917840) (lf 1188972293469052932)) (node (lf 15906250925) (lf 138551888470140) (lf 15906250925) (lf 15906250925)) (node (lf 12027736550504384708614) (lf 9150539918246993887276) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 8255283307) (lf 8190984947447971807240) (lf 8255283307) (lf 8255283307))) (node (node (lf 14295670937) (lf 3162443) (lf 9445795923012080205892) (lf 14295670937)) (node (lf 434227) (lf 837764098355052588) (lf 434227) (lf 434227)) (node (lf 16443416773) (lf 138554572865660) (lf 16443416773) (lf 16443416773)) (node (lf 132507192107241) (lf 6493947545257412608012) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1286299) (lf 3473791) (lf 1286299) (lf 1286299)) (node (lf 9224227824150620029082) (lf 8265006119719660945432) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1826911) (lf 1071955127001006092) (lf 1826911) (lf 1826911)) (node (lf 2039929) (lf 7305631313796454940698) (lf 2039929) (lf 2039929))) (node (node (lf 8264866511433774596240) (lf 1144021518340046878) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 12953575583) (lf 1026930676673052700) (lf 12953575583) (lf 12953575583)) (node (lf 134706081079493) (lf 1112516663121346608) (lf 134706081079493) (lf 134706081079493)) (node (lf 140204578824415) (lf 8560136014899087638560) (lf 140204578824415) (lf 140204578824415))))) (node (node (node (node (lf 548871) (lf 141304359002361) (lf 1153009474127659040) (lf 548871)) (node (lf 15503581351) (lf 1116999921515298860) (lf 15503581351) (lf 15503581351)) (node (lf 106115691421873) (lf 8412490009113151242280) (lf 106115691421873) (lf 106115691421873)) (node (lf 128108608413863) (lf 1112519962998456388) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1206980094170578948) (lf 3178801) (lf 8560181059691454447664) (lf 1206980094170578948)) (node (lf 11879702695) (lf 1035953271707844708) (lf 11879702695) (lf 11879702695)) (node (lf 647179) (lf 1080969475765305396) (lf 647179) (lf 647179)) (node (lf 1639378441399468076) (lf 96766150443016) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 14429708439) (lf 3375461) (lf 1153043558988234832) (lf 14429708439)) (node (lf 2023609) (lf 1116998270368809024) (lf 2023609) (lf 2023609)) (node (lf 8120967255) (lf 1080990369707769956) (lf 8120967255) (lf 8120967255)) (node (lf 2007267) (lf 107761535320076) (lf 2007267) (lf 2007267))) (node (node (lf 122606352326811) (lf 117660831580246) (lf 122606352326811) (lf 122606352326811)) (node (lf 68723570810909) (lf 8486511163792654336024) (lf 68723570810909) (lf 68723570810909)) (node (lf 1008928926708973726) (lf 891811143248035872) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 17114816747) (lf 7231970438291049119770) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 4630585349) (lf 141303956250849) (lf 129754184122416) (lf 4630585349)) (node (lf 128104984289417) (lf 1116999922052169780) (lf 128104984289417) (lf 128104984289417)) (node (lf 9445602264933595545776) (lf 1080981569588084776) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1621361843598295080) (lf 122057803939920) (lf 1621361843598295080) (lf 1621361843598295080))) (node (node (lf 10604380294) (lf 3522871) (lf 8781532987974186729532) (lf 10604380294)) (node (lf 11215908654132681343016) (lf 702645114417414168) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 5436465223) (lf 8486457142587358347328) (lf 5436465223) (lf 5436465223)) (node (lf 9298240007368015970476) (lf 846751502105542664) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1269787) (lf 3211631) (lf 1269787) (lf 1269787)) (node (lf 4362543145) (lf 1117018061578109028) (lf 4362543145) (lf 4362543145)) (node (lf 1827035) (lf 882803942382665736) (lf 1827035) (lf 1827035)) (node (lf 8121131093) (lf 7305757406889440149516) (lf 8121131093) (lf 8121131093))) (node (node (lf 35736342732825) (lf 963877532842246168) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115557138589) (lf 8486258964412544385052) (lf 106115557138589) (lf 106115557138589)) (node (lf 15101321377) (lf 13154803780) (lf 15101321377) (lf 15101321377)) (node (lf 141304224768189) (lf 9445624763136495632410) (lf 141304224768189) (lf 141304224768189)))) (node (node (node (lf 11208302727) (lf 3211529) (lf 130855037943876) (lf 11208302727)) (node (lf 128654538801314) (lf 1035935129564659776) (lf 128654538801314) (lf 128654538801314)) (node (lf 11953940565910645915652) (lf 9150422824656682041388) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 136905372803273) (lf 1112518865902731368) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1237139) (lf 3178821) (lf 9445624786226239815748) (lf 1237139)) (node (lf 106114751766673) (lf 1116979578671136798) (lf 106114751766673) (lf 106114751766673)) (node (lf 14698602707) (lf 131955758268502) (lf 14698602707) (lf 14698602707)) (node (lf 140203907735783) (lf 1062924286098538504) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1286173) (lf 3187075) (lf 1286173) (lf 1286173)) (node (lf 1531963) (lf 1080956279746527256) (lf 1531963) (lf 1531963)) (node (lf 16980385997) (lf 16577036300) (lf 16980385997) (lf 16980385997)) (node (lf 16443547829) (lf 999876089399083020) (lf 16443547829) (lf 16443547829))) (node (node (lf 123708011454623) (lf 131954482839580) (lf 123708011454623) (lf 123708011454623)) (node (lf 4362592315) (lf 8412553052910864777244) (lf 4362592315) (lf 4362592315)) (node (lf 64328745918533) (lf 15839158380) (lf 64328745918533) (lf 64328745918533)) (node (lf 70927023726687) (lf 127554087092256) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 84122371432581) (lf 3178785) (lf 140752387571806) (lf 84122371432581)) (node (lf 103915728511117) (lf 1035944475614822484) (lf 103915728511117) (lf 103915728511117)) (node (lf 963880284776317062) (lf 9150593961442522431532) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15906726115) (lf 9445363544462503018504) (lf 15906726115) (lf 15906726115))) (node (node (lf 954862087519273106) (lf 3342667) (lf 1062958370958999622) (lf 954862087519273106)) (node (lf 1532083) (lf 864786795630952494) (lf 1532083) (lf 1532083)) (node (lf 6376054855) (lf 9150548947436481200212) (lf 6376054855) (lf 6376054855)) (node (lf 132507192074417) (lf 8191048000041778364428) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10805813389) (lf 13423370251) (lf 10805813389) (lf 10805813389)) (node (lf 35738222026781) (lf 1008916277895102488) (lf 35738222026781) (lf 35738222026781)) (node (lf 53332690001951) (lf 12013748250) (lf 53332690001951) (lf 53332690001951)) (node (lf 141303956185273) (lf 96767358402586) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1306097771362959395) (lf 878307491728326696) (lf 1306097771362959395) (lf 1306097771362959395)) (node (lf 17114325179) (lf 1080987066340999196) (lf 17114325179) (lf 17114325179)) (node (lf 1099005867797004484) (lf 1112497972228702268) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 9445881518900173848766) (lf 882793493264105504) (lf 9445881518900173848766) (lf 9445881518900173848766))))) (node (node (node (node (lf 1204357) (lf 141304358969585) (lf 8707908125872637149216) (lf 1204357)) (node (lf 26940786663433) (lf 878307492130979886) (lf 26940786663433) (lf 26940786663433)) (node (lf 141300197744817) (lf 8265006128515753967656) (lf 141300197744817) (lf 141300197744817)) (node (lf 9076870068535266394278) (lf 108863664291910) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 95118293082253) (lf 3309873) (lf 999895880608383024) (lf 95118293082253)) (node (lf 1433767) (lf 1144039662764933220) (lf 1433767) (lf 1433767)) (node (lf 1794253) (lf 1080987067951611956) (lf 1794253) (lf 1794253)) (node (lf 139104127639725) (lf 9127460872) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 18143619768329) (lf 3359079) (lf 1071986461069115472) (lf 18143619768329)) (node (lf 1564839) (lf 117661167124566) (lf 1564839) (lf 1564839)) (node (lf 6510256153) (lf 1117024664285020260) (lf 6510256153) (lf 6510256153)) (node (lf 2023651) (lf 127552744914956) (lf 2023651) (lf 2023651))) (node (node (lf 122608365609119) (lf 16107307019) (lf 122608365609119) (lf 122608365609119)) (node (lf 95509714830349899516968988) (lf 9371954879332323426328) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 1843297) (lf 87968916832288) (lf 1843297) (lf 1843297)) (node (lf 9372081034554964132026) (lf 7305793443383040573466) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 13221568645) (lf 9482770506747171700960) (lf 108864268189756) (lf 13221568645)) (node (lf 1044931881915957384) (lf 109964250529850) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 9445602263833815416992) (lf 1080989266169593896) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 128108608659625) (lf 129749620490291) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 9731940489) (lf 3473723) (lf 8707755018878469062716) (lf 9731940489)) (node (lf 106114751783085) (lf 810733704497758236) (lf 106114751783085) (lf 106114751783085)) (node (lf 7449731143) (lf 1080981571198697536) (lf 7449731143) (lf 7449731143)) (node (lf 69826438324327) (lf 7305793433487435923464) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 50031738740763) (lf 3482023) (lf 50031738740763) (lf 50031738740763)) (node (lf 8120639529) (lf 138554572406908) (lf 8120639529) (lf 8120639529)) (node (lf 14967070931) (lf 1044933528968298504) (lf 14967070931) (lf 14967070931)) (node (lf 8389566517) (lf 882782498147827724) (lf 8389566517) (lf 8389566517))) (node (node (lf 10625756950164884652056) (lf 1035935126880305176) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 139101174472861) (lf 6862963500321660567580) (lf 139101174472861) (lf 139101174472861)) (node (lf 6913040483) (lf 16577511494) (lf 6913040483) (lf 6913040483)) (node (lf 141304224719085) (lf 1071941381092147226) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 1630343) (lf 3178765) (lf 127556637229126) (lf 1630343)) (node (lf 1417261) (lf 1144021520621748288) (lf 1417261) (lf 1417261)) (node (lf 8412634141899923931268) (lf 1080969475228434476) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9150666052579048063176) (lf 1112519965682810988) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 14161240211) (lf 3293509) (lf 1071964470836330564) (lf 14161240211)) (node (lf 132504104607913) (lf 864783497096069160) (lf 132504104607913) (lf 132504104607913)) (node (lf 5704933445) (lf 1117015866312949856) (lf 5704933445) (lf 5704933445)) (node (lf 131407411994799) (lf 8707863076682223829000) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 33537319477261) (lf 3416479) (lf 33537319477261) (lf 33537319477261)) (node (lf 94905178124558541550665754) (lf 8264916047727113371672) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14295867549) (lf 1112496869495832588) (lf 14295867549) (lf 14295867549)) (node (lf 991351) (lf 1152998479011381260) (lf 991351) (lf 991351))) (node (node (lf 106113677893777) (lf 878294296917508126) (lf 106113677893777) (lf 106113677893777)) (node (lf 4228341807) (lf 7896071240443822080028) (lf 4228341807) (lf 4228341807)) (node (lf 13134604255219359170628) (lf 16577839214) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 115457138711701987074490430) (lf 7231916398394055458848) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 110511187435657) (lf 3293473) (lf 130857722298476) (lf 110511187435657)) (node (lf 1062952877965025420) (lf 1008923977362178134) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 110514274869385) (lf 1117024660526923820) (lf 110514274869385) (lf 110514274869385)) (node (lf 16846282987) (lf 693629114774667272) (lf 16846282987) (lf 16846282987))) (node (node (lf 1237015) (lf 3260753) (lf 8707863110767084290118) (lf 1237015)) (node (lf 11363716799950966136882) (lf 864793392700719162) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 122609976631495) (lf 1080987070233313366) (lf 122609976631495) (lf 122609976631495)) (node (lf 141303419347121) (lf 9445426597056309575692) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 10805813389) (lf 107212853870620) (lf 10805813389) (lf 10805813389)) (node (lf 68723570860085) (lf 8265096191712208519192) (lf 68723570860085) (lf 68723570860085)) (node (lf 69825364418591) (lf 135800021450778) (lf 69825364418591) (lf 69825364418591)) (node (lf 1121531563521933496) (lf 10335420442) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1368103) (lf 1026927928699289640) (lf 1368103) (lf 1368103)) (node (lf 1581121) (lf 1117024659453181980) (lf 1581121) (lf 1581121)) (node (lf 61029942616163) (lf 1112497972765573188) (lf 61029942616163) (lf 61029942616163)) (node (lf 70927023841377) (lf 8781532972581023940640) (lf 70927023841377) (lf 70927023841377))))) (node (node (node (node (lf 1335431) (lf 141304358904001) (lf 9445795903220870905888) (lf 1335431)) (node (lf 57727649128457) (lf 131954482987054) (lf 57727649128457) (lf 57727649128457)) (node (lf 106115557105825) (lf 1026930677478359080) (lf 106115557105825) (lf 106115557105825)) (node (lf 1908841) (lf 1062958370958917683) (lf 1908841) (lf 1908841))) (node (node (lf 918828891648401540) (lf 3424565) (lf 8560289146082511536176) (lf 918828891648401540)) (node (lf 1958063) (lf 1144040762276560998) (lf 1958063) (lf 1958063)) (node (lf 1925339) (lf 9298023806540972556346) (lf 1925339) (lf 1925339)) (node (lf 139104396091565) (lf 130851011411976) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10805780631) (lf 3309929) (lf 8781713150650979549278) (lf 10805780631)) (node (lf 2023591) (lf 136352864796792) (lf 2023591) (lf 2023591)) (node (lf 1549304248956272664) (lf 1144052859924365436) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 2056371) (lf 6936768482219049484300) (lf 2056371) (lf 2056371))) (node (node (lf 14966579351) (lf 138551552508028) (lf 14966579351) (lf 14966579351)) (node (lf 139101174472891) (lf 9298275989428408090648) (lf 139101174472891) (lf 139101174472891)) (node (lf 70925010329681) (lf 1112518861070893088) (lf 70925010329681) (lf 70925010329681)) (node (lf 70926889558125) (lf 8707745992987516633114) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 1105927) (lf 9482770504547611443392) (lf 129754989428796) (lf 1105927)) (node (lf 12550791341) (lf 1116999922454822970) (lf 12550791341) (lf 12550791341)) (node (lf 1614019) (lf 1117024660258488360) (lf 1614019) (lf 1614019)) (node (lf 136904835915977) (lf 130853897093200) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 11879456905) (lf 3309885) (lf 1062952873400860732) (lf 11879456905)) (node (lf 97318524493969) (lf 1008892088102420508) (lf 97318524493969) (lf 97318524493969)) (node (lf 22549241934) (lf 9298167925027583557696) (lf 22549241934) (lf 22549241934)) (node (lf 13503584176538450182222) (lf 8781532959386884407304) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 85232590957989897410068490) (lf 3539315) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12416622745) (lf 8264843990133075312664) (lf 12416622745) (lf 12416622745)) (node (lf 16846119067) (lf 1153019920025387016) (lf 16846119067) (lf 16846119067)) (node (lf 16980582645) (lf 8781532961585907662860) (lf 16980582645) (lf 16980582645))) (node (node (lf 88521357631641) (lf 1144021517937393688) (lf 88521357631641) (lf 88521357631641)) (node (lf 139100905906333) (lf 1080958479038251036) (lf 139100905906333) (lf 139100905906333)) (node (lf 15369789603) (lf 2023504) (lf 15369789603) (lf 15369789603)) (node (lf 141304224653501) (lf 8781713113267584204826) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 9740061028098481635332) (lf 3293453) (lf 14898937936) (lf 9740061028098481635332)) (node (lf 59927477723149) (lf 125357748936804) (lf 59927477723149) (lf 59927477723149)) (node (lf 56630687948871) (lf 131954818514988) (lf 56630687948871) (lf 56630687948871)) (node (lf 9150666052579047833768) (lf 76974940848136) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 12147990681) (lf 3227975) (lf 8781650085962545086532) (lf 12147990681)) (node (lf 8855301943827497320616) (lf 1116985076229275688) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 14295916741) (lf 1117018065336205412) (lf 14295916741) (lf 14295916741)) (node (lf 1080995317913796782) (lf 8781713103371979554824) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 88521223397517) (lf 3359103) (lf 88521223397517) (lf 88521223397517)) (node (lf 16845873339) (lf 8264925054926368129048) (lf 16845873339) (lf 16845873339)) (node (lf 1135030266031145116) (lf 76973800554508) (lf 1135030266031145116) (lf 1135030266031145116)) (node (lf 2040055) (lf 9445777877827245113356) (lf 2040055) (lf 2040055))) (node (node (lf 123705863905425) (lf 1008913529518686238) (lf 123705863905425) (lf 123705863905425)) (node (lf 8523341871) (lf 9298023790048298139676) (lf 8523341871) (lf 8523341871)) (node (lf 130307497681093) (lf 882803945067020336) (lf 130307497681093) (lf 130307497681093)) (node (lf 141304358985919) (lf 8707655924293503942688) (lf 141304358985919) (lf 141304358985919)))) (node (node (node (lf 7379382255801213173892) (lf 3408169) (lf 7305793455477668479024) (lf 7379382255801213173892)) (node (lf 1360121175547961382) (lf 1135024766928781398) (lf 1360121175547961382) (lf 1360121175547961382)) (node (lf 110514207752328) (lf 9150422825756193669166) (lf 110514207752328) (lf 110514207752328)) (node (lf 1941613) (lf 6936696422425988169736) (lf 1941613) (lf 1941613))) (node (node (lf 5838725143) (lf 3227993) (lf 8781695123058330501190) (lf 5838725143)) (node (lf 16443220149) (lf 1135009370343440442) (lf 16443220149) (lf 16443220149)) (node (lf 1108007568553951430) (lf 1117024663345496150) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1153054011731837104) (lf 720652911562194956) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 1548445) (lf 107214061830190) (lf 1548445) (lf 1548445)) (node (lf 35738221977645) (lf 9371900836136794882072) (lf 35738221977645) (lf 35738221977645)) (node (lf 105785658228184424395685918) (lf 1112519960179884058) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 8389615707) (lf 130852219371546) (lf 8389615707) (lf 8389615707))) (node (node (lf 6912598055) (lf 1135014319756378152) (lf 6912598055) (lf 6912598055)) (node (lf 35738221944865) (lf 7896071241543333707806) (lf 35738221944865) (lf 35738221944865)) (node (lf 61029808365639) (lf 135802840023108) (lf 61029808365639) (lf 61029808365639)) (node (lf 70927023611969) (lf 8560181050895361425440) (lf 70927023611969) (lf 70927023611969)))))) (node (node (node (node (node (lf 548869) (lf 14167680482238421467200) (lf 1044923081460154400) (lf 548869)) (node (lf 11745419427) (lf 1008913530458210348) (lf 11745419427) (lf 11745419427)) (node (lf 96718788228421268288241712) (lf 1080987066475216926) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 128108608643271) (lf 1112516664463523908) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 106507) (lf 3408175) (lf 8781532981377116962864) (lf 106507)) (node (lf 12819243183) (lf 1117015865977405536) (lf 12819243183) (lf 12819243183)) (node (lf 647235) (lf 1080966177230372916) (lf 647235) (lf 647235)) (node (lf 1639370194860933164) (lf 8707583853505326350344) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 10671546515) (lf 3277151) (lf 1044957166320730192) (lf 10671546515)) (node (lf 1564857) (lf 1026926277821235264) (lf 1564857) (lf 1564857)) (node (lf 6510272597) (lf 9298276029010826690656) (lf 6510272597) (lf 6510272597)) (node (lf 111830139851395718072385586) (lf 9445453618654073847820) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 86441664369572614550798358) (lf 13422952515) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 68723839311901) (lf 9298122867041077215256) (lf 68723839311901) (lf 68723839311901)) (node (lf 140202699612319) (lf 846775146974248992) (lf 140202699612319) (lf 140202699612319)) (node (lf 16980599019) (lf 8191147086930162090010) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 873787397950718084) (lf 141304224686305) (lf 11811815472) (lf 873787397950718084)) (node (lf 128104447402121) (lf 1008913530995081268) (lf 128104447402121) (lf 128104447402121)) (node (lf 141300197695649) (lf 1080980470076440616) (lf 141300197695649) (lf 141300197695649)) (node (lf 1621361843598311524) (lf 1153030368271532102) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 11745353873) (lf 3408183) (lf 8191237177614407335996) (lf 11745353873)) (node (lf 35737416622125) (lf 1135043458626453624) (lf 35737416622125) (lf 35737416622125)) (node (lf 1941709) (lf 1026930679088971840) (lf 1941709) (lf 1941709)) (node (lf 9298240007368016167116) (lf 8707655911099364409352) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 12416393353) (lf 3309933) (lf 12416393353) (lf 12416393353)) (node (lf 3825639465) (lf 131956428898400) (lf 3825639465) (lf 3825639465)) (node (lf 6376087579) (lf 9127223304) (lf 6376087579) (lf 6376087579)) (node (lf 2007157) (lf 8707655913298387664908) (lf 2007157) (lf 2007157))) (node (node (lf 35736342749213) (lf 878307490654584856) (lf 35736342749213) (lf 35736342749213)) (node (lf 139100906021037) (lf 6862945485923151052828) (lf 139100906021037) (lf 139100906021037)) (node (lf 8657838113) (lf 12617932860) (lf 8657838113) (lf 8657838113)) (node (lf 14020088513050675347516) (lf 8560181047596826542106) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 4765048839) (lf 3547567) (lf 122058944790596) (lf 4765048839)) (node (lf 15772115119) (lf 963877535526600768) (lf 15772115119) (lf 15772115119)) (node (lf 1459221260487139394) (lf 9297969755648862617644) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 136904835899593) (lf 140754065293392) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 792721505079361672) (lf 3473729) (lf 8560181070686570725444) (lf 792721505079361672)) (node (lf 106114751766697) (lf 774706006990356510) (lf 106114751766697) (lf 106114751766697)) (node (lf 6107603027) (lf 1144046259633373248) (lf 6107603027) (lf 6107603027)) (node (lf 132507192090855) (lf 8781541966586139164680) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 981871590655615122) (lf 3449251) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12416524441) (lf 7822176175558769311768) (lf 12416524441) (lf 12416524441)) (node (lf 16980336797) (lf 9395658764) (lf 16980336797) (lf 16980336797)) (node (lf 16980549845) (lf 8707754992490189996044) (lf 16980549845) (lf 16980549845))) (node (node (lf 123705863954585) (lf 963877533110681628) (lf 123705863954585) (lf 123705863954585)) (node (lf 9298010295745849426076) (lf 7084360458003596869660) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 59930162520133) (lf 15570231400) (lf 59930162520133) (lf 59930162520133)) (node (lf 16980484285) (lf 108862389141536) (lf 16980484285) (lf 16980484285)))) (node (node (node (lf 84122371432583) (lf 3359007) (lf 127558247841886) (lf 84122371432583)) (node (lf 12684992653) (lf 139651400097918) (lf 12684992653) (lf 12684992653)) (node (lf 127008023060679) (lf 1080981569856520236) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449960547) (lf 8559919828922833928200) (lf 7449960547) (lf 7449960547))) (node (node (lf 14295670941) (lf 3195211) (lf 9445804930211334963268) (lf 14295670941)) (node (lf 483379) (lf 864785696119324716) (lf 483379) (lf 483379)) (node (lf 1761367) (lf 139654084493438) (lf 1761367) (lf 1761367)) (node (lf 141303419363565) (lf 7231817308207136849932) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 103914386186381) (lf 3539327) (lf 103914386186381) (lf 103914386186381)) (node (lf 1548349) (lf 1080969473886257176) (lf 1548349) (lf 1548349)) (node (lf 69825498701915) (lf 1112519959240359948) (lf 69825498701915) (lf 69825498701915)) (node (lf 8658034793) (lf 720660608143589402) (lf 8658034793) (lf 8658034793))) (node (node (lf 8265006124671624773784) (lf 878296496611885096) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 17114341567) (lf 131954818383900) (lf 17114341567) (lf 17114341567)) (node (lf 9003074085041039229124) (lf 882808885621522483) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 9445881521099734106334) (lf 8707709967489032486944) (lf 9445881521099734106334) (lf 9445881521099734106334))))) (node (node (node (node (lf 548883) (lf 141304359002353) (lf 8560289137286418513952) (lf 548883)) (node (lf 15503515783) (lf 1135014320024813612) (lf 15503515783) (lf 15503515783)) (node (lf 106115691421857) (lf 8486276985408123666472) (lf 106115691421857) (lf 106115691421857)) (node (lf 131407143526599) (lf 1153029268759904324) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1206988890263601156) (lf 3211569) (lf 8707755012281399296048) (lf 1206988890263601156)) (node (lf 12819243183) (lf 131956697751652) (lf 12819243183) (lf 12819243183)) (node (lf 876635) (lf 9298023803242437673012) (lf 876635) (lf 876635)) (node (lf 132507057873125) (lf 103363220307976) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 14429642887) (lf 3391845) (lf 1062977062656868432) (lf 14429642887)) (node (lf 1564851) (lf 1135012668878323776) (lf 1564851) (lf 1564851)) (node (lf 6510272537) (lf 9150621013826612281444) (lf 6510272537) (lf 6510272537)) (node (lf 2007251) (lf 108861046964236) (lf 2007251) (lf 2007251))) (node (node (lf 10805829783) (lf 123158389719136) (lf 10805829783) (lf 10805829783)) (node (lf 68723570745373) (lf 1080987066072563736) (lf 68723570745373) (lf 68723570745373)) (node (lf 1144037465621479582) (lf 1112497970349654048) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 17114816731) (lf 7305757414586021543962) (lf 17114816731) (lf 17114816731)))) (node (node (node (lf 4630618117) (lf 141303956250817) (lf 130853695766576) (lf 4630618117)) (node (lf 128105521160329) (lf 1135014320561684532) (lf 128105521160329) (lf 128105521160329)) (node (lf 9445602264933595545760) (lf 9150548923247225389096) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 132506789404901) (lf 122053777408080) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 11678122118) (lf 3359035) (lf 891816085681651772) (lf 11678122118)) (node (lf 1369121227842879528) (lf 109961364504600) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 6376005711) (lf 1080980471687053376) (lf 6376005711) (lf 6376005711)) (node (lf 9298226494919463764140) (lf 8191201120230085984264) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 32437673631771) (lf 3285391) (lf 32437673631771) (lf 32437673631771)) (node (lf 4362543129) (lf 131956831551590) (lf 4362543129) (lf 4362543129)) (node (lf 1794259) (lf 891811141637423112) (lf 1794259) (lf 1794259)) (node (lf 8121131061) (lf 846753701128798220) (lf 8121131061) (lf 8121131061))) (node (node (lf 53330676293661) (lf 1008889885857349643) (lf 53330676293661) (lf 53330676293661)) (node (lf 139101174472885) (lf 1080956280014962716) (lf 139101174472885) (lf 139101174472885)) (node (lf 141302345490593) (lf 16577495108) (lf 141302345490593) (lf 141302345490593)) (node (lf 16980599021) (lf 999883785980477466) (lf 16980599021) (lf 16980599021)))) (node (node (node (lf 13355786375) (lf 3227913) (lf 140750642741316) (lf 13355786375)) (node (lf 128655344124076) (lf 131954483134528) (lf 128655344124076) (lf 128655344124076)) (node (lf 125908377215173) (lf 9297996777246626889772) (lf 125908377215173) (lf 125908377215173)) (node (lf 136905372803241) (lf 1153049059969204328) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1269907) (lf 3195205) (lf 999906875724660804) (lf 1269907)) (node (lf 132504104607917) (lf 1134993977180651550) (lf 132504104607917) (lf 132504104607917)) (node (lf 14430134419) (lf 1117010368754810966) (lf 14430134419) (lf 14430134419)) (node (lf 132507192058031) (lf 1071931485487497224) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 18143888236557) (lf 3219847) (lf 18143888236557) (lf 18143888236557)) (node (lf 34638710399003) (lf 9150341748868272947224) (lf 34638710399003) (lf 34638710399003)) (node (lf 15101173917) (lf 1112485874379390988) (lf 15101173917) (lf 15101173917)) (node (lf 16443416757) (lf 1044912086343876620) (lf 16443416757) (lf 16443416757))) (node (node (lf 88521223381137) (lf 1116999920441557020) (lf 88521223381137) (lf 88521223381137)) (node (lf 4362592303) (lf 1080966175619760156) (lf 4362592303) (lf 4362592303)) (node (lf 107598678076773038304280644) (lf 15838666860) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 70927023726655) (lf 129753110380576) (lf 70927023726655) (lf 70927023726655)))) (node (node (node (lf 92919001325701) (lf 3211553) (lf 129757942218856) (lf 92919001325701)) (node (lf 130304812916909) (lf 131955624009812) (lf 130304812916909) (lf 130304812916909)) (node (lf 1035937878814244998) (lf 8486529189186280128556) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16846266603) (lf 84671522357256) (lf 16846266603) (lf 16846266603))) (node (node (lf 954862087250788484) (lf 3178833) (lf 1071965570347958342) (lf 954862087250788484)) (node (lf 1466531) (lf 837768496401563700) (lf 1466531) (lf 1466531)) (node (lf 6376054807) (lf 9150593983432754987092) (lf 6376054807) (lf 6376054807)) (node (lf 141303419363505) (lf 8559982881516640485388) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 12684894365) (lf 123158389325835) (lf 12684894365) (lf 12684894365)) (node (lf 68723839311931) (lf 131954818351128) (lf 68723839311931) (lf 68723839311931)) (node (lf 69825498701855) (lf 882803943590625306) (lf 69825498701855) (lf 69825498701855)) (node (lf 1153058410315284712) (lf 103364428267546) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1368227) (lf 109964250382376) (lf 1368227) (lf 1368227)) (node (lf 12819226783) (lf 8486529180390187106332) (lf 12819226783) (lf 12819226783)) (node (lf 1099008066820260036) (lf 103366106153020) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 9408965512754617893054) (lf 8191237162221244547104) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 1335429) (lf 141304358969569) (lf 8781695102167609573408) (lf 1335429)) (node (lf 57727649128487) (lf 109964250431534) (lf 57727649128487) (lf 57727649128487)) (node (lf 141300197744801) (lf 1080969474959999016) (lf 141300197744801) (lf 141300197744801)) (node (lf 9076843046387410583718) (lf 108859637760070) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 112711552868493) (lf 3326257) (lf 1044931877553176624) (lf 112711552868493)) (node (lf 16040452263) (lf 131956831969382) (lf 16040452263) (lf 16040452263)) (node (lf 1925325) (lf 9298167918430513791028) (lf 1925325) (lf 1925325)) (node (lf 139104396091621) (lf 122054918258696) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 2214797335) (lf 3408231) (lf 1153051255569743952) (lf 2214797335)) (node (lf 1564823) (lf 123158725263456) (lf 1564823) (lf 1564823)) (node (lf 8120868889) (lf 1117024664419237990) (lf 8120868889) (lf 8120868889)) (node (lf 2023603) (lf 129751768203276) (lf 2023603) (lf 2023603))) (node (node (lf 10671579287) (lf 16107307075) (lf 10671579287) (lf 10671579287)) (node (lf 106115557187765) (lf 1080989265095852056) (lf 106115557187765) (lf 106115557187765)) (node (lf 6510338129) (lf 135800424103968) (lf 6510338129) (lf 6510338129)) (node (lf 2072701) (lf 882790194729222170) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1155205) (lf 9482770506747171700928) (lf 12617121852) (lf 1155205)) (node (lf 1044936279962468488) (lf 1008913531397734458) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1597507) (lf 1080990365681238056) (lf 1597507) (lf 1597507)) (node (lf 136905372803303) (lf 129754385449040) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 10805715085) (lf 3506491) (lf 8781541995173441486908) (lf 10805715085)) (node (lf 97318524526737) (lf 837755302262030364) (lf 97318524526737) (lf 97318524526737)) (node (lf 7449862223) (lf 8486511185782886891584) (lf 7449862223) (lf 7449862223)) (node (lf 69826438324271) (lf 882780299124572168) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 85232590831888008332066826) (lf 3359091) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 8120639513) (lf 139654084034686) (lf 8120639513) (lf 8120639513)) (node (lf 16846151899) (lf 1062947927477813256) (lf 16846151899) (lf 16846151899)) (node (lf 7852564565) (lf 8191237151226128269324) (lf 7852564565) (lf 7852564565))) (node (node (lf 10625756967207516225564) (lf 131954482806808) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 103915996946589) (lf 7084324429206577840156) (lf 103915996946589) (lf 103915996946589)) (node (lf 7181475939) (lf 655411) (lf 7181475939) (lf 7181475939)) (node (lf 17249050869) (lf 1153006175592775706) (lf 17249050869) (lf 17249050869)))) (node (node (node (lf 13355901063) (lf 3195149) (lf 129755660517446) (lf 13355901063)) (node (lf 33538393350157) (lf 116561655914580) (lf 33538393350157) (lf 33538393350157)) (node (lf 8412670170696942895236) (lf 9298023798844391161900) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9150666052579048063144) (lf 1153057310131617900) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 12147957907) (lf 3342661) (lf 1153029265336959044) (lf 12147957907)) (node (lf 132503030800529) (lf 109962438246440) (lf 132503030800529) (lf 132503030800529)) (node (lf 7852433477) (lf 1144037464077221984) (lf 7852433477) (lf 7852433477)) (node (lf 140203773485231) (lf 8781650052977196253192) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1279055281669775386) (lf 3441021) (lf 1279055281669775386) (lf 1279055281669775386)) (node (lf 11585104751532957909018) (lf 9150359763266782461976) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 16980287645) (lf 891811141905858572) (lf 16980287645) (lf 16980287645)) (node (lf 1040503) (lf 8560289126291302236172) (lf 1040503) (lf 1040503))) (node (node (lf 123705863938193) (lf 878307491057238046) (lf 123705863938193) (lf 123705863938193)) (node (lf 4228341791) (lf 8486367050803601473564) (lf 4228341791) (lf 4228341791)) (node (lf 13134604257418583777348) (lf 17181335680) (lf 13134604257418583777348) (lf 13134604257418583777348)) (node (lf 115457101795695841518534718) (lf 7305703374689027883040) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 110512261177481) (lf 3326241) (lf 140753327095916) (lf 110512261177481)) (node (lf 1433647) (lf 1035945575126450262) (lf 1433647) (lf 1433647)) (node (lf 128106595147913) (lf 1144046258291195948) (lf 128106595147913) (lf 128106595147913)) (node (lf 1958123) (lf 8707556831907562078216) (lf 1958123) (lf 1958123))) (node (node (lf 2080579607) (lf 3293521) (lf 8781650087062056714310) (lf 2080579607)) (node (lf 1387172460663054386) (lf 1008908580776837178) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 122609976631447) (lf 9150593984532266614870) (lf 122609976631447) (lf 122609976631447)) (node (lf 141303419314353) (lf 87970325725196) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 12684894365) (lf 107212988088350) (lf 12684894365) (lf 12684894365)) (node (lf 33539064438813) (lf 1080980469002698776) (lf 33539064438813) (lf 33539064438813)) (node (lf 105785658228184424664186958) (lf 1112511164086730778) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 1153058410315186360) (lf 122056126218266) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 2751782947) (lf 1035935127954047016) (lf 2751782947) (lf 2751782947)) (node (lf 35738356260913) (lf 1135039057962696732) (lf 35738356260913) (lf 35738356260913)) (node (lf 61029942616135) (lf 107757508788275) (lf 61029942616135) (lf 61029942616135)) (node (lf 70927023841345) (lf 9445615759235775758368) (lf 70927023841345) (lf 70927023841345))))) (node (node (node (node (lf 1597575) (lf 141304358772929) (lf 9445804910420125663264) (lf 1597575)) (node (lf 10920940896786848227366) (lf 1116999921649516590) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 141300197728433) (lf 1035937876733116456) (lf 141300197728433) (lf 141300197728433)) (node (lf 66527500755045) (lf 1062958375723958342) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 918828892453732493) (lf 3473717) (lf 8781650074967428808752) (lf 918828892453732493)) (node (lf 16040452263) (lf 136355549569144) (lf 16040452263) (lf 16040452263)) (node (lf 128657491853506) (lf 9298167921729048674362) (lf 128657491853506) (lf 128657491853506)) (node (lf 132507057627309) (lf 140746616209416) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 10268893321) (lf 3178861) (lf 9445804944504986124382) (lf 10268893321)) (node (lf 2023575) (lf 139651399680126) (lf 2023575) (lf 2023575)) (node (lf 1549304248956256280) (lf 135805524607027) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 1859795) (lf 7231916387398939181068) (lf 1859795) (lf 1859795))) (node (node (lf 14966841503) (lf 139651064135806) (lf 14966841503) (lf 14966841503)) (node (lf 103916399665325) (lf 9372062965723380514840) (lf 103916399665325) (lf 103916399665325)) (node (lf 53332689952801) (lf 1071955128343183392) (lf 53332689952801) (lf 53332689952801)) (node (lf 70926889492541) (lf 8781532969282489057306) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 1543577607) (lf 9482761497348356702400) (lf 130854501072956) (lf 1543577607)) (node (lf 15772016813) (lf 1135014320964337722) (lf 15772016813) (lf 15772016813)) (node (lf 1630403) (lf 1144046258022760488) (lf 1630403) (lf 1630403)) (node (lf 128108608430249) (lf 135805658841168) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 11879587985) (lf 3350935) (lf 1071960072789819452) (lf 11879587985)) (node (lf 132503030849705) (lf 1026906486611935260) (lf 132503030849705) (lf 132503030849705)) (node (lf 184724396580942) (lf 9371954901322555981888) (lf 184724396580942) (lf 184724396580942)) (node (lf 13503584176538450182190) (lf 9445615746041636225032) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 120407194837147) (lf 3252619) (lf 120407194837147) (lf 120407194837147)) (node (lf 16711622837) (lf 7822131139562495524888) (lf 16711622837) (lf 16711622837)) (node (lf 15101288661) (lf 1153057303420731400) (lf 15101288661) (lf 15101288661)) (node (lf 16712114405) (lf 9445615748240659480588) (lf 16712114405) (lf 16712114405))) (node (node (lf 88521357631633) (lf 878294296783290396) (lf 88521357631633) (lf 88521357631633)) (node (lf 7084401006900703232156) (lf 9150359765465805717532) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 15772475619) (lf 14899634270) (lf 15772475619) (lf 15772475619)) (node (lf 17249050813) (lf 9445804907121590779930) (lf 17249050813) (lf 17249050813)))) (node (node (node (lf 1188963496369373188) (lf 3326221) (lf 15570108496) (lf 1188963496369373188)) (node (lf 1351139265865973805) (lf 126457260564582) (lf 1351139265865973805) (lf 1351139265865973805)) (node (lf 12027736550504854511682) (lf 1144024268058640428) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 9150666052578913616040) (lf 6936606350433440595976) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 14295474329) (lf 3260743) (lf 9445732872617296904260) (lf 14295474329)) (node (lf 8855234388183685070992) (lf 1144006673993547816) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 16443416773) (lf 1144039663100477540) (lf 16443416773) (lf 16443416773)) (node (lf 1144046262788374702) (lf 9445795890026731372552) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 10805813403) (lf 3383707) (lf 10805813403) (lf 10805813403)) (node (lf 138001394393243) (lf 9150368770466037219352) (lf 138001394393243) (lf 138001394393243)) (node (lf 1135030266031079580) (lf 135799081926668) (lf 1135030266031079580) (lf 1135030266031079580)) (node (lf 2089207) (lf 9445804899425009385484) (lf 2089207) (lf 2089207))) (node (node (lf 123708011454617) (lf 1035935127282958366) (lf 123708011454617) (lf 123708011454617)) (node (lf 8523341855) (lf 954873082634993692) (lf 8523341855) (lf 8523341855)) (node (lf 134706081112293) (lf 1112496871911751728) (lf 134706081112293) (lf 134706081112293)) (node (lf 141304358887647) (lf 8781442900588476366880) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 7379454313395251101828) (lf 3457321) (lf 882802289357127728) (lf 7379454313395251101828)) (node (lf 11142328850567662002214) (lf 1144031966183538774) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 1044945627757707400) (lf 1008916279371497518) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 68726792478821) (lf 7305631303900850290696) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 10268893331) (lf 3359067) (lf 9445777909713082318918) (lf 10268893331)) (node (lf 1098981675520925874) (lf 109964048859200) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 1108007568553951382) (lf 1080989269927690336) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1153054011731804336) (lf 8191075021639542636556) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 12684861581) (lf 107214464483380) (lf 12684861581) (lf 12684861581)) (node (lf 35738221977629) (lf 8265105198911463276568) (lf 35738221977629) (lf 35738221977629)) (node (lf 140202833862871) (lf 10737836064) (lf 140202833862871) (lf 140202833862871)) (node (lf 8389615675) (lf 140747824168986) (lf 8389615675) (lf 8389615675))) (node (node (lf 11342766243) (lf 1144021519011135528) (lf 11342766243) (lf 11342766243)) (node (lf 70922862567473) (lf 1080969474288910366) (lf 70922862567473) (lf 70922862567473)) (node (lf 61029808136231) (lf 999906875724562483) (lf 61029808136231) (lf 61029808136231)) (node (lf 70926889590881) (lf 8707755003485306273824) (lf 70926889590881) (lf 70926889590881)))))))
set_option maxRecDepth 524288 in
private def p41776 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x49d624590f524ea42c293dc4a9016e49e60ba809aa4ef122c7ff8fe324eb096434452738b1e32e4938d2150df949be42b892109161a247628f4724db00ac047526b8b52499c4a789210d12415a934d22711ed499e47884c2a4cb122c91f52638ec61d7c2c95261891a121c2ca855f0aba04ec2698b7ea4bf125492ec7630ebe162a92dc19f07e202ca92cc3110e42185248ec91d0895495e046885510ae25344a78861109a04dc0058060827712842d1813aa4ab02fc927c293015d04ee927813b095e12c487390df24a616947fb525380aa49460c9922ca49f04ec25684a10b464332926c02b00c1492e0c9819b1ec9492607583ad01dd332679990c9092e0d9c12e809110aa25344308139069a0a7412788698dbe1bbc13a413b894233242588595092a49242c787df209903ee09c813b01f621a40c452499992064c2d28fc4a48f169477c47b98fbe163a3d6c7ad0f721c92922c04f08ea11ba921c35d0f29490624b86eb0c121b6a8f2c91f124e2534484886110ba479291fd237011d33262508cc8a47b1a248a18090a477105c2138320a4730bc41778026a46f450c344523584b645c2919d21d016545c6015821d22e148c6304847308dd332625684af096243748628055199248b614e80b2999312bc25690c500aa12c486e922d015e332437786eb210212bc25390db09523cdc12d84ad218a0154701848b0b2a125424985a51fde063c05d81bf1d721214015808f08da217427f89090996249c2ae922f8f2e1a22664c4af095a431402a922d015e380c25890dd092e124c36e86090b4a3fbc0c780bb038612145b7846d0a2a13fc2658cc8a45b12bc258829d21b948ae41f86d1107148a614e80aea44f242444a522583261632911d221044e0c82910c22f024e020290fc03b094213842295165894e459290ec18f03220c8290dc1fb224d48664848926a42f129405052158d92127a909c10909fd46ce3af83ed23651fae3af87ea874f0e9c3c587c8a42316b42af48ed91da1242907c439005e12ec224920da3c623c2905c02f2413023c903c4bb240b217c45f88f8a4070cfc074520187ce10b28ffc3ab01d1194e3ae8652a3fb023c42c806123f724fc42747778eba0d143268776a38f1d743bb495da38e25728fcc94f124145663ae9158a36b46d417a51f7869645628f7c64f23dd47d61f3881d08650d56173812f06a947ce1738354a3e3257c4ae51ef8eba0d243b851ed862e10ca8f5c1d9086147a60ea8430a3cf476c04751e5811a001409b51e3929e233a8f0d14510a9477621c8b7f805e477404646538ca62dfa8efc4cb0a01477622491db90be22fc46b51d99202253447751d7928e2272457c95f115d475631d91d3840a185a8e8c5d90e49473e3ae86490ee146c63ae91b091470b9c1eb812f0eaa0cdc07b88a2a39b1d741a4873d0c9e1dc28e5c3f10db945f61a083e705aa10b28a4c21f0606452443d48a3830e21a6181917d10d1211e42388a285eb0b9417a51c98ebe1e143f351c792be250243fc93510fd25164a38944a38b40ac81d82571e29470e3218700a3831e143e451bf9136250a8dec2d10e0146ee42b894f10dd232642388c8923324d448c51b98eba1cfc8db83090ee124de3ae8743067e1dc2424c849126e1c1a8dbc5b90c2d46d6461889b92aa226a8d9c7910fd5229642488a506052306460891592be24528d8c73d0ee146be176875f0f221c9217fc2eb05fd46b61ea91ab8efe0d4e1738352a35324544af887aa34f1e143f451a596ae144c5a851a38a66051a8d0c763020a132c27f519f8e3217a25cfc3cf08160c0c8a488c08be31d745cf45eb8ec208242e08614886b17ac38685f0886310d418384309a33330c68c87f71a3546760b884e10ab5466e0c69199819e051a8cbc175232b00e404d51938e96179a1a3c81f07ce1faa11cc347047146460b6918f806e026a212c343038a04aa20ac425082a0c8248ec8d50c522116422891ca31b459c8b48923231724fc4685189862a10b28c3c4a9006e46160bd809aa3070d143bb48fb919e253c47d513b807244ea8c0c281060645fe444917d928e22a2237c43f08dd45ee3ae8b7e970b00e4252809c96ff0d243bb4b69879e0f745b447d58eae0f743ea828112ca222e49a888a847704140954235846a0c2411d4b7996fe2de45c28507172145e61a58776973f0d2c3ba4b7f97122dfc2848b74971314342898b7296fb2e7c5c4850916f945de10685b90c2945d639f876ea2e704342c483f309fe1c6c3f55171811e0abc8b7c857129e223a8b6c0ad015e01fc03e810d07de0d1c89f516b85161b728b4c4390b9600b42254843811e216442188d10895459e2e58686a2cb19c424f51638cd6127a8b0c26b0d55457e09180e8a2bb14d4392408f810e023a8adc04300c1456639e8772a2af0a240575155803a005c8a9c22d00fd45461a38232a29f0d0c219514d92aa24e246cc94d11b1452e18188992293257c452481187e61e14408514782420c828a2c94d10c1450e493890910b9450639987a490231d7c2c188110fd544fe3b08205064144f61f6879106c944ee2528454a2730d0c0ed812aa26f1d7c36c9135841a186a899cd170c4230f2898c2050c2944be04a8274a25b041427f512b845608941904cfb8eb21d6c67d4c7d879a0f3c63e512980ae11c2893c5b50c01) (ReplayFast.packedGroup 6 0x215c484894f112a21bc15881b704ee4bbe0c080b29f4f12c41518f65018e0124250849723ca04543cf8fa720b133268f2814d199249de15180c7009212349748f411ff243a404883fd10ba215c484894f112a21bc15882770166060493b52e9809212342578ffb25d23d0a976d2eb21de12dc87452eb896212bc87b4cc9829a0a8c063804923ca123466490ed1ffe3d1c974c3fd01224a4e42e88571212253c44a886f056209dc943c8bd016533260a682a3018e12848f281150f3e4b9c82c928721e24a8c0c080a703363e8c9498cc8a50f04543cf814d0092128424b91e505463e9e245922d0302029c0cd92931ffa0ff494387df19921b7c7ca86eb22ce3e9a943c48d250e3d2a664c48b092e123424487df19921b7c8b386eb20a93ff62458feb2006459c3ef8ffd0dd61b7a973c4b120a14b9629692a32382163a971c21d00c14b86011849ea5bf044c07552dd83e6094a3dcc5af0f714b6e2d6919d8942467296cc4430e494b5e29692aea5ab008407452d38b364b4608d81baa56f057495b809aa59f294c24f52cd868610aa963c34108594b162468489123e249c4a6890910c2217409b800501254ade24a8146a557048c03e52999e86054c7d25293891a249c96189091dd221740485285802648a2941c015029149de2cd81b6a4eb4a5c7d14115822a4142935c19b252d3d96935819b258e3d940a98efaa4d705349358efb25064b1a935c14d02aa054c94b8f64a3cb096412b8f469f5722fc42f4ec9805a1122710c4d301d6044c02f4e1d891a054c04848bd830249aa44ec48d250904567648181095e123424481150326062c85892751f4a22e444e8f42917302dc8c341159d92060494f84af0916045485890b51fc6066c0ce86891f1e24844a7886f117a3aac6f68f2d006202d445c814d0952026a6f6c48d0912053c8f248bd89161a24490894f11e237b425890b7095e42c49478f2d10ea4a7485c48b99bda12c485b84af216221d485c85a9080a06da43ac7df0a5a12a40bd85ab0ab621ce8ef858a822b0454381c4af20a50d4637587d90dbd086e08d81b2822b3b240c0929f0916066c45e81151f56086c0a88fa91f5a4a64344421b87fa122c10d8fa91f5a1a242d48925036e0d3e497887284370ff4245821b0d1224844a7886f036e16a482d421b87fa12bc258848d0912440c7108e1d0b5206dc4378875129e242443188b9112a25ac09c8137072a0ac41598809069e0d4406581f904361f5c95b87029f5722f408a9003252649da45ed29f1d9206040cd8fab117a0ff496292cd02a24aaa966c48b1f5239cc3448049016a2484057894f04ee4b2e44782b0a557122c95586891d8a4b2602480b524514aae1fe92aaa58b0ff47648181253e0a8c96292c782aa054477452c5891a122c9628ee9247a3ea2962c48d09164b0c3448f47250f02449438856a5871234244891f258325344308139053a0d3495fc67721f709d412748bda53e3b240c0819b1f56123424492771cfe492c024829d015e02d477d889d82a6479208acec9033622f4258929f03023eac3ef848d0916122408a868924ee3ea41fe8151113a223c449894f125e218c45c8873026e0e540d980c905e6044c0bd803701d1227615882b304ee087487d86eb111319dc36f411589521f7c29685ab0b161d8c0ce8181123e2484492894d129e24bc437888f11764a341fe82b1056607e410d92bf03660e4c1ca811505ce0f54381894711120a0a381c8a9113a0c0c38182f6a51b21843b1852d033a0604246848924960a749468139257f05348ef855aa51b0d34937c67704a6009424f48bd80b64a7c76481811f560a8c246926f018e253c44792bf1ffe3d1c1fe81550562024413b885d015e242400e88bd25194afe2458689251e249477d8ee9125e0ff40a888bb053a02bc95ec01d25193eae258848b220240047d5868907fa0544955c921250f253c437926b8b4a06da764c4b1253e49ac2578ec9216242e495190b69d9312c494f926b095e4a1c94a92ab1d914aee05b92b9853a02c295bc94712c54aae25884af253e49ac943929125564adc95190f5251e3d0a95bd103251e3d2a955d101251e3d22943c4af25564a1c93a8921129e4ad647892b38b4a130a956c921129e499a943d2ab07fa12c494f926b250e122c254852d255a441488186891242253c44782b104ee4ac6059801f255f19dc24f52ada5421f7c82c52aba53e49ac95252a98a5a163a943c2a3254a0ff4943894f111e0ac413b92a7816202cc02480c6a50f122c4908689250d3b267618ec725463b22952c4af0962400c7fd900125471f7c950c52d0b56163a94fd03504b2415a94cc921129e4a6294ec5a909854a6e02480b501594a662d49266a52f033c8d15295809202ec056526b891649ac34492939242253c4789288a51f00ac932526b8962440485a83ff251e49ac948c0b7015a004c93d526b8962440485a83ff251e49ac25790f50fe20a8c2188fff0b522c145248c53012e14b4939528fa16a3d1c943894f111e0ac413b80b3003600740248ec50056023c42e8909117a4a340a6815323463ea2946c393069a4a2e33b8252a513168c26152879e8e123442b926f012201240aa80ad01763ffa935c4af21ea16b49358ffea50b05540485283819e4a0629c8146a4ff217c93ec8bf11f2130a935c48b24d5)) (q (ReplayFast.packedGroup 6 0x314c467843d0072127c90a86cb24be3aac944811b11e223cc47c894f127e22fc49088fd10ee1a1c0dc85c5030211642c984d309ce146a467c4a9215e12bc858852d090e428c26188f111ee253c48488cf112a0ac413b925f1d5611f40168aff18a2112404a84d30ac1314e2548c55161602d404a85611952138423e4b059fc612a429682a30abe3cb485c8431080a16a4629809516093cb6951819d2465213e10d90af095e42c429684b1216e4a7c796884f0b2a4bc485192f3887a128495752f1805e4a3693f808e912309d462a484f843642bc79684af216212c485b929f216a04543cb82a3109e42e44488193252a3aac015808f10be22fc47c9288a16712849494891a17242bc1518fe3086210142d4827518a5213e296848b19921f7c9518fe30302067c0cd819d1f1e48cc6f684a12146459c85986eb2519019610e83fd02360acc448893f109e018e032800100c54ba6015808f043a45c442b8277129e02bc426803d00c14b9e18b842aa5a7213c49f8890a52710f49498558a587137c26c9000a573122c49386870b8a4ac62709299887a4a62952c3f30fd510960808424a53300ec22c529389be1364925528d907620d41a2842aa50f110c33c849ea50b19ec33c87248437086c828527d895214b470b5261803a092a92fc049016a02ba70ec29d1111086e10d81150f2e12a470e81751f4e4bb4908d27b016e4a127d3c52d2421387610d84a9095e04543cb8e1d1ff60ff492f81811f4e3e940b485330abe165493081b902363b0c93bc0b5230d49d60248031016a01fa7d3c4a902a205ec8c380b51f4e16542aa9261a4fa21da92fc4af1ff6497c7d28169252d497e257929b1d860ff4254879702a205ec7d385950236130c0dd88f91f5b22fc43b4fa78ac6138423e85a517c53876258821b022a1e5c7d3819b033a38743cf90569c3b14b425482a31c3a48cc21890031c4e38a47d683fd02a205ec2b089c109c6136c925d001093d48ce29685ab0fbe15642c591e58ec6477a800c6750ce61c927d3c1150f2e086c2588fa70f3e440429690009f4f14b47d3900189520a749584fa78962387629684a9220a16ac70bc17b0abd33260c987b88aab0ff40db421ba3ca045410d85551c3a4bb47d390ed1e821e7c87885b10f2e332424e8e17218605c47fec4e10ac53e9e3cb848d090e12bc7a190f50f3e43e42d88cc90a664a640b8856309a613845bf90c49ecb094c77dc01d016533263cb8cc89c3b1e5c29685ad199305c42af45558436479408a8495092e12842aa92ed199243b47a090c30f3e43c42d88e178f3e43c40178e151c321e5c245808f10ba2424493916721d61bac14e86df0dba1f843058e13061601449194e13a4760c843b6883e9993479408a8797095e3d0c87a90c50f3e00bc04790f910be22fc46b85b1090e1124439c4d302e215722aac21b23ca04542aa90ed1e821e7c8788cc90942430c0178e150b5a497c2b28193252a02b40588ec100a6014413b808f2476217442a81e9121225340a6889510c221ca664c4a1218600bc047885d10aa24244a6889510c216b42b28495032602ec2c78ec119920ac41c388729993385424b849504ee02cc00d801d04a644f40af814690e7385c70981a3091a122415882af07f60dbc1fb821501f63e8c0af92748aab415c25881150f3e064c82c92a320b5153e89e8252843747942a7821b1e823fe4874889d02aa0ff442e88571212253c44a886f056209dc93b80af00924b4c760421ba3ca12bc7fd8f4307fa22740aa885d10ae24244a7889510de0ac413b8555015e02c4024818104363b0a381c339085515562578ffb24c23d0a2a7c54f23ca04543cb82a30a5a15548768f411ff21e7c44e815507fa43c442e885f10aa215c2d58909117e25344a78559112a235c430886f056209dc3818ff9015e02c4024818104363b02381c4d3091a122424380c7009202cc0c0819b1f4604dc27080050892430a2aac54f23ca0a8c2588f650e063ffc7a3910107fa227442b894f10de21cc0638555257216a445ec181036d21ce7ff83fd23ca3d1c44e885d12122254158827710ae253c4378f6500924a1a381c54f022a1e7c38185559eca12c48f281150f2e155443983fd113a217442b8909129e225443782b104ee22f40584703822a1e7c258854f23ca1e5c15180c70092155438188738a5a35647a58f490b564a8c3ef8559033a21ca381c3fd1eca4a4c44e4555896214b49528efb200640049258e1d0b561f7c42a858b129a4a322a7c54f0e0641422a7ccc920a23d9424b91e5091a1224258854f1e8e440404892b910aa06040cd894d1f52218414e8139015e0d3400e82528a9f04543cf84a1092e4794151854f15823e9c15183fd157210c441985a51579153e2a7925f0aaa04543cf84b10942125c8f282a3091a3e9c1fe9059257206040cf819d053a02bc00d801300a63ff40778113036621bc4a7885701223c3a7fec2eb06420ce413a8ae69f4f12c4952900124960604961829d1ff933268f282a3018e33247d392779e823fe4930c15524ed3e9e8f284af1ff63d0c0aa92e89993128424b91e5022a12342458f65199243b47a090c30f3e4b9c82c809121e221743ef92a31212029c49386df22ce1bac8754cc985463d9466480c7009212548f281150f2e12347d38fff1e8e0ff4048926110ba) (q (ReplayFast.packedGroup 6 0x45425a84ad0916498c22e86c70f3e1a244908925129e24bc4478969117620243e585930952213c179828307211b1e94b8fb688bb4a5c7da4395822a01942a786d3054610c41c983fd0a5a12a425a84ad100e0e542c0817b13822f645ea849f08ba1b1c5eb439587fa14b415184310952498c0bd89c117b2127c93886cb0cea164c05980510a021c3c26587c90ac10e4e29684a90b2a12d4256848d09161224804900d201609643cf83ff0d12247c4908925129a253c4978861111e25a445d88090f960e541c98391029a0bcc448818103363d9c09e80c9006e03c433b8549259d2246179814d1b2e14b42c9884f806e0ac413b80b3003601448ef80f0872b14b41ca46d3822a019425984ad0b5641722a7c5950da616ac25682a321720ff44278f5104ae05542a7889c909f12b425a85950da616ac85c83fd0546122c12c884f0302066c8b3879f0d122484493894f121221bc42e889d0aaa21d60a88eea909f10c4953884f029a05540a892971dd5213e14e8807a2321bf43cf8bd90aa23312369c4b3095a0a8c7a69109200a096c0aa83fd109e153e42e88571212253c44a886f056206dc13b80cb83024a9a032c11500ca12cc25680cb20b90e561a684a91bd9032e25680cb20c10a0e1a68dec819714b414184a9054610c4256848b090e096406583fd072a1a244908923129e24fc44788d10da6066c2a7814d02a2156c8c384d309c202d47cb8ec91ce9153e1fe84a90546153c37e817b17ba27042ad849f0e8e19d43e4454f8a9e2c2a369c2a30436163c05880b3003e49cc9388bfe8a9f153c62a439589521e5c70b40cb84b214b414182a3086212d4256848b201a402c3cf83ff0d12247c4908923124a25344a7893f125e2184447896911a222ec1ca818103363d9c2568d950952121c15982b104ee032c92f814d1d02156c26984e11d923fb21cac52d09524a6c2c78e810f96201c3b2852d0b1e0acc1588213043a09dc80380b3003e127c90a86d3198a195c3a292e485070a0c25984ad09163d34886910904b61e7c91b884e850712d425682a30a5a42e41fe82831c6a38e47a88257113a21744848895056209dc9538181033621d47d9428387fa12d4256848b04b222440c0819b22ce1e7c344891f12422494493894d129e24bc4848861111e22ec42e889d05660ac46ae8eeb02a2032e0fc84b5091a12241c9839505ce0c9c1ea813701960a0a8b3cf551c8a390443a8fb6912309641fe82a3096a12b424592a70b1e09dc448879f0d1224844a792ca912310c488c86d1112142e62459009201a3bf412c879f0d12249c484885d217205340a9926b1ecd42e62468090a16b10f423c921e80cb045425a84b3095a019471a8e37221238e488a90090a5a4a8c0c0819f03363ecc43a8f5109523cb43d583651bd921d60a883fd091a122412b889d10ba215442b8909129a253c44a886110de0ac41598137027206cc0fc83d501960ccc141c30322fe0a0a032c11500ca12cc256887520b93ff6943872490eb12d4256852d20c61f7c951858b033a1d8c43a4ded853a49ba5ffcbff18aa06a42a7c09517b10196245825900ca1a24493890910ba04542a7884f896612b47a6889d2009153e08a8259091601943448927121221744278921129e223c25682a30a9e4a8c3d58181033e066c6f683fd113a0ac46ad827706ca4afa6f6cefd1ece054c962484f896a12b4805889d1ea5153e12c8115096a12b442790b880cb37b43cb811524fa12b425984a900ca433c0bd8ffc80cb12b4259900500ca12a491983fd096a442c12c82a3091642d424e8533053a497c765918d02f6441c37586df0fc20684185842b17b1019625684b3095238c471684b52216096494d8ecb22ce433c949849d0a660a74059801d0a9e1bac0329106a53f1714343454f9c5a153c36f5167896612b494d8ecb096a442c12c848b22ce46343759106a46705340a8855f0a663eba8b3c4b3095a38b425a910b216a1274299829d01661b7c00e854ea16b12a470b4ded822a42d43cb8259096a12cc25682a321723d3480283fd02aa227442e88571212253c44a886f056209dc9538181036606dc25984ad1e9a37b495c90ce9bdb12342438deca17314b42af85591e5a3d4c269814d05461234244848720160ff444e885d10be215448488bf129a225446b8861056209dc953818103363ed409b84e1000a112486a50b589421e5c12c84b3095a0a8c2468487109e3d348679005005e0ff40aa808f10ba215c484894f112a21bc1588277254e06040d981b71bdb14545bf484f8942096425a84ad054612342458489090e37b477e8f531e6a4a8c427818103361bac7758f4f02a2172c8b3891f1246253449f886111a204dc002844a9bdb128424a84b5095a0a8c83187df2546213c2c5818103361bac2738259095a12342458489090e42d47f68f9721a20ff40aa889d1bda217442f88550d0e242445f894d112a238c43082b3026e18840058464a16b0964245802f011e2174484892722ce417a427c7df109d42c601785cb108542be2d381b69fc70874629c11b00c531460c18b058b36233e08d81b490ef24844a788f0909f20ec41a83450856067c150858f093a1b7a10dc2770561045610d90af095e42c425890b7253e42d408a87970546122c296884f095248447f18b050b2a16ac85c8431080a) (ReplayFast.packedGroup 6 0x4f209cc0890271117e21d845e88cb10ec23244638876118a488c61f19c504de044813685ef0b9417b446188761182046c0870119024604380908127021c049490f82b62482485ce17119712b497548819196220243cc94710f122ae4a788aa90cb242c43241ed926a07b2484c93512210e564aa8394920325544a948ff92aa243a458c9551161220e4aa88828a57257c295488592be2212433c95f10cd23f6484896a91d724fc47e48dd927e2372453c94d114d00464a6801091d3253449548e7929a2402383c93d0e0d239649d87068a5723fc295449191d21242455c8e7092122a64758490914f2394248430391560c0a43cc8a906052106453830283db21e40f640119082004292cc03508a947de3ae91f68eef20bc3bb51d38ec2474a8eac76123a9484e2679212a34f1d7c8d351cf8692473a8dcc631237146de3b091b6a2fb20748be43478ebe0d1a8b9c75f22e545e63ae9178a2eb1d748ba51838eba460a8bbc76122ed11c621f847088d710fc2355129887e44a23f3c75f0fcd1fbe3af87ee8fd31d7c3f444d1888213423bac75d0ee91dc63ae87708edf1d743b74453887a114a3f6c75f0fd91dce3ae87728c2f1d8430b51358ec244d230dc7610c35184e3b08612a2631d8489846158ec2185230cc7610c3111b621f846c8b87110c2e14451887a114222cc43d08b1115e21e845688ab10f422a512d8ec644b227ec76309f914163b1850489ff1d8c27f45038ec6140a38bc71724b1473641091cc99f71d5467d513b887a44ea938c4d30ab5495e05f892f80aa455a483c92f120d09060108241029138ae2988e2aa47b1d9c599523b8b7a009a919c7970ab94896146832092632424498521f8bb6178c3925211887a120c22a51df8f9a1b0a8a6c43d229946a629685ad2449465e0b8812303d545fe13b86c0a2cf1e2c12850bf809642fa8a6c483243d44f606184a902ea098c04f4f65810e3d927dbc0c11f6d42fe0268320a17b12a493c50bb8cc61b0a85cc7970b8a1a32852d1a9043d3ede25481751f6700c404d4f678a16017a766c02f1d993d960158ecc917f10f490f4853917e214a797c4a1232d3b36046885f90be22fc47c84bc9d97057c8d140858b3a12fa041c08300260212764c7450f913ab633b828b0499398e021924c9c8b010c07d4e4186061c1c8a688a69c73014c14f80ae9c6b0d0c0744e2f832e0c82715c52f0e49210e01788429c2f4bb425984b52215384e117832088bb08bc22e48759c26055443a4e139dfa054c7b348ad8606232c4564863929e218a6f8c67925b937be1908053052a02ca6f6c25b1e15357610e806297ff213442bc94f10ad2f76220849e97af00ac2a7486b808621aa4b4c25312730bb489e4927949229543fc8a509243062c94b48d18f1e1faa45dc02b043a023c8b782b2913b00ac92b4897a2de0ac244ac29906412246024803300f521ce3f082a10dbd0d9617683eb06c921ae01580fa90c31c6433a86170dc5201e04a89848a030bb41b2448d8ec61402243c3fd0561045642b894f109a03ee08d805e80cb19ec392405d822a12d425984ad00ca017485d90bd217e064c07d848d029a12b425990bb03264a54756825b00564a3c047879710be22fc46b84ad096642ec25a90bf1be237bc24385ad0a5a42cc2ae90a509a6112207dc115095a017403284b32176064c25a90bf217a03ec246d2bb1e5d03ee25684b32176064c94a8ead04b64a3c2468797095a12cc85d84b5217e37c46f784870b5a14b485990a510e62dfa02ec06500ba045425a84b3095a03ec0c99211221503ee032929100bb019408a84b3095a201c02e81810326062c7d780fb1e9a054c151848d0912024496088548d8f19dc127405d822a019440384b3095a4a5402e814d0d8e398c0a992971ce91b1e0a686c71e9a054c94b8fae8d8f21ac95188610d8d21ae0a68f5102a64a5c7d9486181f61e7c9478f10909f22fc44b46c7829a3d540a986c680bb019494a8115095a201c07d84b300ba398c7658ecd252a123424592a31da21e7c91e405d80ba045403284ad100e03ec259848d109e3d347168e3122124a3c04887970f3e217488689090b62225415882b304ee0874059910700a60144375923b10761f84709484f895a201c9519061095a03ec245884f0d122484492894f125e223c45d82b104ee4af4059484f895a1e7c832405d80ca4a5408a84ad100e03ec1ff84b3095a017476592a31da103ee12c906080bb0fdc1fd83ff07ea12cc256848d01f63d34884910d251e00ac2d8809106de215442b894d129e2184426805d1f5e057c94b405d895a12cc7178e2b0086068c246848900b903ee02183f707f60ffc0d184b3095a123424484870b5a14b49519263222e3d547228e411c864a3c01580910f2e0dbc42f885510ae42cc45f894d129e435c46b8861109a112403084d3042a157407d815f1f6d201e25684b520c51b4e265872480bb03ec10a805d022605c40f3445d824e01ea032c11500ca11722a7c21d22b511762569036872b24e43834393806e058406780f087230a7433b8f648507242c435406580ca1b4c2d98115050612b483042f38a222f52141c259022a01942a786d3054610c41c983fd0b2a12b4245839502a20a0c0c0819b1f6e461c3cf80b50d1239d4490811b129e21bc0dc428382a2053412c83fd0a5a)))) (q (q (ReplayFast.packedGroup 6 0x1fb2611c3d10811307e66c8c23183e187c60e4cd999c218943118cd899c333843108cdca31b45a48c6918b091623cc25e54358cd61ab29c5c7850fd5220e42c885723164e2c225425f843e097c441887ca86714b424f54318dd21b72a17c4b1097923862fb88e0a8530a2433b92552436127c00e818b285150b6021942ba84e4a4aa14c79325152386314884511c1509e9fc894ca84b0fcc3f754238ab6158c29087972843229c48f8688a717010c42688db00be018423183332715507e43f889ea79b4f348cc5417843e505c2e8532b8dda4caaa0ec52d0b19506e0af94198a66156aa0bc8ff10f9505624e855aa827014420a54118b564c02a07c03702f60282a06d1fb1c89502e9fe84baa33714cc0a4415b82b6466aa04c75d0cad4d3635886ab0f0e4d32a03c193015950163dd85b10abe1274353540190ae5004a01c8f109754b16337866d09be4b12a00c04310aa216446c91fb08c2143c02f53ff91de12e29fec85311f1456e8ad8462a7f71eec2ac53f991ba23ca9fbd20501194fd6343887712994fce9919000a7e323dc25e53ef80564fb64a693eba40a023a9f4c1932435456e310915aa7cf16e423753e58b56157a925c43f24954f8e30683208483033c12053e18cd61b7a9efc74d05fd4f7633b933ea64312ac99053d98172098c9ec53db833a02b29ecc289013a02bc24b801d04994f0e29b93c2a7af14dc29a93c491534864454449191ba1242710c02d1c4211229b5c47926d54ed601b88bf09c205ec9da9186848309040134955809e11bc4aa846ca7ab0cac3b453d38abe156c3a387870e494f4642382f4a79f1e441f687e8a79b0fac0a453cb92021e8a9e4d3c506c61e529e3c0590c2a11aa9e2c5dd0bca1c929e1c67b093d4f0613180a0a77f12dc36053bd88ea22fa9ddc03309c249f407580f10e9a049c17f53b9894e1aaa9dbc19f254d4ed603a80eaa767043428153a180924e8247dc44911f6146a709c2271c254ec63a285e8a75f14b48b253ad896e229a9d5c14f0a4e060c2bc8903120a218c46e813700161182912c0ad244a02ba9d4d35101254e9e26d934e912b0a5444a53a581664e8e0ce819f064148961f79224899f133c24653a1817a455a9cfc165019e05229cec02b27334e6472252ed9c8a010c25992eca73703c40cb9376a733213442b928e89ef13dc268539781a24e5627a84d0a5bf032496f53938306149c09b539180a2014c1905293896a4a4a717c1991c5d4e3e21f9164a71b4d3c24f538b83f6429449a53898d0e198424f5387824e42fa9c2c1ef06414e0e21f9162a24f0594893538180b20c829bfc6630d0d4df625387c109c615829bdd3230e494de623a803b09c203ac078810126ef0cf40955375805e172c9b9d35101191a2e2e2868aa6df12ac9b75371806e02829b7c26b01414db60f985c2a66b1d0c99a536b8946178492c536989da4d529b3c34104654d96074874f01d54d8e0c99294a6c302ec71c921d25294d7e05d804924514d7623885f30c514d6e5bf847aa6b316c42af53578be611c29aac4b50bee117a9a9c08f26a3476c225534f8cde4d363368724a677129c99d534b81d24ac407553498f761ab29a3c12300f523b67d588eca68b0a6405953439c561c94337849ea683178493e533f853a094a99ec43d0946127a99dc6ab0d5e1eec37f53398c2a1c7c27f533784ca1aaa99ac33f0ee54c8e06884d081e74c8c73140ed81e600540765333a4da2ffc92653318ce20994126532f831602ca996c4a30bba17942278e2b0ac21a4c24f532b817e486c1498e390322063c90e912b08460b8a994c5b503f6180439b9327922e23fc2e85325894e1a9c5eec7c10f5e38ac5ee8724a6472ffc93653038ce20994981532184d6027260cc4ed18314c7e253931d8f761a9a98dc0af037e02ca98cc3ed0f221fba8e8c5df23a14c5e2dc8614a62b174448488e4a62709dc1575311815a0144190530f899613fa8a3c66b0dca1aaa094c129228d4c3642a808ca617118422488d911994c261f48500a60f241c46f530589461794357874708b14c0e25186f30bc21aaa975c03701e1248e34389232316112a3dcc6eb0f721f7c97553018fbe162a3c9c79306c91a2e3cb868aa5ff182423552fd88a64bee3a585e8a5f3013c01352f78e9a4bd619e82fea5db13b442588d908c1030e06192eca32b12948ca52ed84c62e12975c49d0db54b761ca8916a5ab1c6c24652cf851202c2965c05504ee02ca962c4dd0e494b0621486ef05c54af60ad9126a577005c12646318e7e18c42dc85e8a5731f7c41d52b18e9e0bfa949c5f708c54a3e015808ca4fb12849585279805e1122939c473117d488e12d926ca44304740928320a43702fc14980b0a3bb0154914516d80aa02ca893c0cf01d542c630582109ecb13b42304e17a5aa4a2a6f6c60908dd2e2602a92308447088c114832096ff0154056496b894249624afc0332445247621c891c92ab01248b648618e2621824a9c08716fd253e2568f64929b12b425e494784b237b249fc4392161228e0d288a2927b021c8ee43518cea0d4249dc033244124d63ac921a925714645c449218eb2449a301c7590c0518063ac8600889310e4224444d88721132223c439088d112e21c844a86af0b9c1ab47698eaa1da23e9c7570fa51f5e3ab87d68fa31d5c3e8413d8112) (q (ReplayFast.packedGroup 6 0x138c2774239884221a2081c29b02061c4408e849d0472108441f88390dce1bac3af86cd09c638ac21a936c84730a6c08e94950e220e442988533292e52c420b82390dce5204a3e874b296a33a211cc391023a52542998531292e52c420b8711257e0a5c11c947d244108e6375811d0a6614c4a4b9495257e2de41c894b103b6105c1fa829b02061c4409192bf052e08e42428c190a5a4684242846b257e0a5c13b84e3244237946a88e4c90d3099c1e4410389c2040c14dc55d02ea52ca081d4ab0e220e4424a87bb0f6e5274434803908b217a438a85b9053614cc24e8ce912721b8a07fc499020603fc013429b853652d614b922090d31c443db949d0f7652ac2988533093a125443494b508b1527624e86eb294a51f471548698f6e1eec2988533093a005ca4e8761296e33a4126893910d152de145829b04ea140412854b58bd207cc2dc949da96a1b6c36e8939293952d6377880f04ea1b8c128829b0a0152cea55811d072214c4299855d292a525c0e894b1907e48ac37392bea95f05c4270803b01e152b6225920d0975528e016805ea5d700bc047471185da1c4414e84ee90e70bac17892ea823b0e443ae834b294604743ba86eb295a127414e887319d20bb419054ad893a182c14b86dca95705dca54c7bf0ab9529e0bb84210f7e0f0aa52c5db294952063dd9480a94b18149b654a38f6e1d04a50c1710ab9527e2e58f14a93b09441458274872305c41c8549990be023aa4bc939288220e2a4ac4290dde20faa44c5cb089550a63739434a6e717146484cef8bb238aa648c02f26e531fe084802698332c6456b862316392e7e27f847096d70bbc0f98e2a89df525467443918a6214cc14e949509de50a41c887bb29021e4ca448ce889df524c0d184210f7e07ac0f3855d0176028c0c784e30f7e0984133829d292a0954297852d0fe233a4176839f1c5613fca4d949d046a120c60c8f111e262dac2cb8cef0eea31fc60d8c91194a1d6c277832305ca2e7a60cc55d0a5e14b427f949b293a134c60c949d090622fca4b4c198a5e14b42ae84ff2936134c60c9498a93b127437586050db9526624188bf2931526e3078470983314b429785050c3a08d42ae84d3090651fc45f949b20fe430c867821d1831526e9f79042a93300ac047885711e251fc863894d21a1525ea3f8e90a92b12743b0875f0dc5524e14e852f0a661274126824f003a0bbc0f980af016607243c987bf079215743a78e2b235e1d7441c549184ba4082a47d02d291b095c81e548b820e009aa44c7b70e961572667c3ef07d64a2a5b8c77b287a1e94480896096d72dac6678b6d0a1a2dc2667c5110a1e33525b5cccb16d614646674b9f855207e45cf4c1f8c2e307aa43c597095e1302a42d20d0979520e10e8e9aa903127424a86e70d4d4f5639793d4a8ff00bc8f38448a8fb1274719c7610ebe1b6a6f2ce3319ee3792a3dc49d092a028400b82509bb7054c0484d51893a095412881f31c56354412c825d1e1135466ed825b1aa14fc602b846e99ef0ac402e922727e133be2cb8cca99db172c66d4ce9a51637c41778e2a96f31b64367883492572de44958ce90a1e142c6774ce999da145467b492b8a2e24ac2888ce8a8f3308466d862519c550a62988533092a126414e942907221e4c95f928b002e49ea1c8c1e728820e42340c68109424122a3bc6630962229aa2fc18109ce15f2a2ec8f5097d1a06340905e97c7096c34446818d022f8c478817125663f325f1c14d10ae51542548f148d03125425384a90942417c8378f152092021c017843917c612f491988f104ba51e442b91e320763de4a2a844b28be1a047e688ab28ba149c8334be3a0be12b482a8055096241c4253906f17c641cc250904909523c5424a923304b60974815903b24aa3f342d4945f2603130c664d20528a92f8e2548f1520be125c24a9477095e12c4256906720e2415466485ab25464c043ef8fcd03363de40a785a5157a2f8c05384670dc551de250904909523c54253906f20be51dc3df903b04ba48caa3bc4a1209212a478a802f094e41bc82f849528f612f4919945511e20974a3b903b20ce517ca2e8fcca8f7216442b918b11e2112425d84d30b2a1572a3cc25504ba519481d456391e2165c25d455d8aba12542b15477805e021c21c885723c65154047844b0892053412a825d0d02134c81d88ab0a42149c2b094651ef151d60a7825b01210d861b083630fd151ce1a781b4a46f48dc049547185121074170546f806a11d44aa546d84d651ae3388250a8d312cc27693aaa8cf049c17c80e8a46700bc047885711e221648c584950892130c25e84d30b2a48cc9325465892e12541ad9463829251860108250a8bf05340a794531ef151762548f15094e41bc24b849528864124017808f04ba40ec12d902b011a05342d6841d28b7064c05f81e8a8b3010c2305457a41a1122a2ac02f0119514e067835b029151460fd86210441513e3f687e7060e1ac638587728d531aa424b86b0a89b1b3c10686148f131e142bf8346840f009c91c820706411e1e3c38789093d512e1ee87d0a893187c490544785420644058544588ee013c6f65443887a128424f48438872210aa20c3e10a0150fe02a80aea87b1dec3e8543b901e0fc436891a6a8731d243c58501060e0bfaa1bc7f719c30f4c2044cd98d9a) (ReplayFast.packedGroup 6 0x9746ed549184b65242a33c03328cd523612d948c820716c408142e9852650c20f6c2e903d956b613495acaaaf0f94aab54ed806653b2aa4c3d32a91539631094e4a94b19e4a5254ab8b6252aaa1cc3a3287124d63108934a81f12a4a075555875e5552a5cc039297152c625294b0a6db19e49b655dd820a4792909c7632425473e39f91ceabb716542af55d9abaa12f2a98c4a72a61575e2999480abab483422555d3887e4ebaae8c7bb094e157aae7c53302be157aae6c4050561572e3e395b0ab93112c906942eab8f129c3e395c58ce21ab2ae1c74d0bcd570612a8eacab7f0a2ca7051cba3961b6aadec46d006610fc067853323460524013810d07d653ec104893b064118d62dc8635226156ee29685ad0ab549c693c927128a9485e01c9216a52f059494b55b988ea49628fbc82323ed56de29893c4ab6b010ca5155b3895a533aad8c53302d61582ad7c26106b20a1c12555ad8ce20d6412755ab8b3613b42598578a55700cc95555a986961dcaad3c5f71239454e01a847922a5569600d80eaab4712c462355a1804a0932acfc0d7004d56762a0849ea77319c49dc559b89a651faab8c4af2ae15666273851cab2f148cacac84912a21e92ac9c25b127d564624f92d988824b62a85d50b10b1563e254817b006e033c299839301d61584ac6c74925e9562e05c924eab1305849355587846a2b6aac2c7410edd560e33b86ed22d55606478894c97ff00ac5eb8bff299555fe36e86e107e619d4abec5830fd5484601d921082b714e40ad557b80863d92abcc04310aa55de46c8f64aaeb02fca6055738ce20932a0cc03508ea114a3c9c4a92831050e0a18792aae3167c25d556f819e052aab6c4d324f155ae26584fcaad3012405e924eaacf171493e486190c21402aabc1c5245546feaab91bf27a9559606781449ecb12cc7b255638fda46cc1f383c4aac31dfc3d2555f8e561894aaec3350ed1556e45791aaaab31cd417a517b8c9e45eaaabc72f05e9555619c95538e920bfaaa8c825068a4562aa7c1772a75475e8eb82f4aa9b1dfc8f9554b87e21fb2aa4c7f72a8f1dec3e955458e7e17c2aa1c77b108e256c3d255418b5a079aa9fc5612a7b1714269844caa771efc2af433f8e860cfc3ba553987721582a9bc7bd0d5954d68f8887aaa671c6c3f455318f8e1ab2a97c595097d54b621f8441244154ae4c78026aa5320348ac5527856645bc04847e38e8217c20cac7e3032a163aa92c3b1086152dea5b8090aa4749a415855218b2a163aa8fc2af065a0ac2855d0ab04ae3ceaa8ec267118d546e03e865100f5546679d951780565456047885711e250ba3e2c7c50e49514e0b19452aa270154013551182fe12a401b950f84ce0282a86c49b0dc5542e8fd8c52a7fb010c9fe894c95bb187c56e48c1918250daa84c85710c602340029392aa0f19dc37146c580aa23dc3628931091e1af2a82c6430869540e0a68090aa03126c01352bb852650fa131c263257509b613692baa9ff152407854fd8f9a2c7aa7dc01d0bd611baa7cc4b5299d53de027846ea9eb16e430953fda7fa0182a79c94d27fa398aa78c4a902d23ecaa77c16324d553b6066811f01dd1b1647b88ef1262239c2bd85770302139c059847104ee17cc36254eb8166072c05754e9897a04ec26154e7896212bc86e4457806a115aa72c1fb0c0716d4301515b805a23c447788f323c623648fd915b0895538e25884bea9c30d6c1274de58a7a0d7c6f254df8cc619a498a54dd8cd6129ca1988d1093d5216a429488a57702e414492bb013a004c05752bb8512125c95d93d8a9b712ac139809ea9b30ff415954d782aa024aa6ac02d0891534e23c9258a9a3129c24e86910ac1533e0218462a99b1e5c34254cb84b6023aa64c5dd0bca38ac2ac5271829a49c2a63c25b24c9531608684fe81ab03542684e4d8b4a046c72654c3816e53060c98b7ea3c3478404654bfa3c204e2a5ec41905b94fee29685ab27f54e062c08b6c80af015c9c054bb8e860cfc17f54b9894a114aa5bd205129950660b49418a96b070c2c644c18b461302a59c52d0b154b1e16992c6a96300e422c54a78086017a636c4b508c1318e636851718c52f4e2d3859920212ee65e98c4f17714fae25d825527d552761a7945ca60316a4980549785820932a4ac3e503420c2c2175493a40e0232a40c43f093d39062da8e40a8fb053ca2a52e180aa11b2915c343085d4886082848ca3430c5c183812a9c9b018c8fd88f30985379697081489aa3128422c4ce988c6315e9fc84bc989f0b342184c49895a311e2d284ba98870dac5784c41894200d422c4c198f821edc83b4bc1894211425dbc4a902ea027a5dac7c70f8a179a5d9c17d01d92de62c183f30fd9231e254817f0141038e3aa833701ee21e206cc0e301b2009a434c0790ca2120a388c38307120ddc64145458a8a13bc5d98369176d13be2a2836d06e6310a1c8c2eb072213bc623837b176515165da8c4106fe3122277c39106ea0dcc5e0439185da0bac6278c41071a2ed214dc2ed05d6529a11cc23918ae311c1b48c4e847308e46248375188508e61b783811881040e08187bf0f6e08e445c85470f7609d4a4942398a66127414586ef09de24e436f411d9116231a081c391092a040c08e81db232104761c8811d0536151408185330a62039411c94972456))) (q (ReplayFast.packedGroup 6 0x4a4e25e9269055d33fe23d8b1a8bf305e404c411182223c5a08fc033023e0334075445d809248b2201d5ab09da14940234141824e0be45d9404788be1184000804708961124490873709aa4b72088cf091dee4a4c2568cff0bf2012421c84bd11e223dc47791e3244e24c446c8d49028209dc2438f0b053a0a5478c86630d861f2c2018111112a519c06780d11dc61234044960b28ee3c4c2908592822300cc256811f019a0444273846100021124269817d01d5100e0198049014e1174b2a4141a52633fc0a08f1908064a9a420d2971dc5100e2d28663095a12f447891e31a8e352c47c8fad11de236447b8931009210e40c094892caa07d40f78227042217cc231845f0d821af40008009008a13ac13d844b089251dc2e685c70a161e0c1ca81b908062102a44c4ad097a23c48f18d4911f23eb447b92270c3a016c191893b024e58cca4482f928ce00840688bb309a6138c22385c526da1c9433d835d04a552262d28d471a963c2c4a383fd090e53640dc827b04f25922a33c17d28cd050694984ad097a33fc4778049087202cc2d28141291207bcb2b4141809202cc0c086771a921114185893b024e5964b1980210282034437186dd0fca16242c195050c9a24ac9b684e30e4952260c08d4911ce595424795ab29123c4ab2cc8f91f5a23dc47e893b024e58cc37186dd0f961bac78d8405101206dc3cf814d28ce3c2ab2acd492caa38bc0448ee2acaf089c85856559a9238bc771960d27463c4a0b1c1630291594e2769282ac9f198cb055649822e229443d8220ac6723bc46c88f123c617cc31e863908c6117c00084490a1614245cc5489833a4eda949c5f91e1d121e12c848699ff17e478a8cff1e1e12b44a6829d290a23bc78c800111b24a4a67fcf151e1e12b44a6948511de000446c846108c64a4c2f98f190cee1b7437187010fbe13b47894b97823e03340884107820e58ca5c0c1832c8917e693b85f91e2d1f3e71792968bf33c2421f80491dee00cc91c85f9288a11dc49d846d08de139c2f9860d0b4a4acc47b88ef1262239c78c84b10cc61b0413b916d021a38bc9db8ee325063c4a2fccef70092111421c84351e2a172cb24964f1a96351c2d292b311e223dc47788f923f2478c49888451f5a5224223800309ae13545c08277053a1bec78c8cff165612c433194770d8616ac03a80770d821a143be8f1b172e30d42fc85f5072a1f3c08b833310812e062698049087e00cc91c943f22da01d40c0819b17023b8c238964509ea16242c08f0b19fe2ecc17e86fb20021b8ab27c445086a11b42378cdb0df61b3c8b685a50b023342b24cf150b96111421a8049087e3bdc01992392c9223c447b88ef23c6211447384471e261694257964f2ca601d408f8127112a50fab29c4d31e262e0423884e724264a0c075965182ca3b8a5c0c5f308ce189c28485171701593e2378cdb19a217cc37d8701106618a414e8ca705523202b26c10d0341592e2698446a7c711dc49d93e308dd592626184bd095e169477f517f8962198c8bf916cac8f0ac4965c18125952c8e5918075170559160a88554ab1f0a848b65539a426009aa10c7df0dd638728d1c66328410e4e1c98161095214cca0795392b1d05a600d84a902d2468c051809aac8707bc8585641880a16840db563f802e4a2ab1ed47711dd548633188f1125a538c36187cb2a4158ee0b4947b8a661582a32d60b11dd4a0e0c185270af1223605982771119059e133835b02ce5194a3d928301414ede1908895276d582e044960aaadf14e4ab75639a7a6127ab1bc895254d58d60b5855c82830a7494592a70282333c0d0563387d605040d055d7880a0aca474c4a92bad223615886c111d22232b18c7b71c5558be0aa81b6abcf19acaf3539f8a664e7ab16c401036d4f6e02893daac5710fc23f8988ac5310741e45627892a1274356522580a64892b12c0bf00aa2dfc0c79224ac471d843b1805508e1588625386a929a21abab0fc4b10981476e04991db0891587605f828f032202aab0dc4b1095a3b1ab0cc41d08524102af4c1231121522e25684af1d85042e05f82932622511c33586e90dbe042c170871d08521faa99bc26f0f8e1aa2114c02f293102f6338933680e302f4a1f828f16fe55a4024822d0452522c038846f08da1c5c086913ea91708a411680bd287e0a3c1468b7f087e55a4024923912aa57a423887610bd6522ab0bc47b00fd58561379530a687129c9a15613894e1a9c24e8558ac2312d4a2c560f895a010c8ad55d5abaa55c2b06c4af2c17149c45356098ce20a2412756078ce20a24a70560585d60bb41e35603895e0212b00c6710d4d57fe0c59294abfb06043e5857aabf71714aec54f98bee53e2afcc17d0ac157de2999452abeb0124955c0bb25554c261289309049957ce24484bcabe3066c94b55ef8892483690684c2abdb125424e86ae8a3f1d9c28f5311832602c2174d21d2621042e149866b05d2493c36f82df05c202c408583f3068244faaf5c5b30abd57a63b1810d064150263b09408abcf182417455e5894e1f1c0bb8fa6abc723a447751df896e477aa45c049044601c4a4555e18e8a17b2ab1c02f2baa2532aa1c7f52a854eae25993aaa6f34de445f4711a392558a277c71109dd50162539404abbf00b407d51bf865646fa0cac5af0329535e01594d69bb7) (q (ReplayFast.packedGroup 6 0x7ae0018171088a31c423d943f16fe080490e82f9068203b40f58549079208f41e14c71a93e111421a8275128e31c491486faa14b165c5934111840208ca023c3e30859000e0888003214a011c81348fb801603ea023c0471f9122361ff900c808f011c74a802d20c2417408d92ed20a2015482e859b088a10e4a0788fb04aa11c4b2f85f320c6198c25b8267206e0ff44468181037221bc43691e32c161124b428f7491f700dc273968309a623ea405c183101524960c0929691a7218c9c940479f92011cac48f74808f3a54830811b005a12a4296940f008e234c46b834f10a63914828843f093e08fc133916d206e06041fe880b82a206ca023d40f04aa05ec29684a9023636ec6db802d22d2112422584d30b8e36a42ad87970b2a16ac8328405124a4144722884d10a2212c8fc88fd11b21a24405848b0cca198c2848046924b05ec254855b0b2a503c12a843f093e1984917892512520d3c427964703715a3e3198470ad1b198c25a88a6ad17198c25a88aaad1320cc218567f89da2962b39c4fd14b151961f387eca14b000c7884d1f805a017c01e92288007044468f8003214a5194258902ea8cb000cb3990a51d1a59fc7e08439097a23c48f194652d0f5354b42c4d3072559fe7e08c470a5a3a3447891f923c6535481784d30cc648bab38c4e728b142960018fc1000659ccb3f9671214a015401684452cbe139c08d85a511f6134c01b968382f608ea852cfc129121acc623802d290a409401688f123c6112c47991fb11de236402194cf2b6a018449a81fb02324292b38d67f000659c47e0968189924092b3fc0031d1959f60c185270af559ee9b68724ace7000c8165671887e12a496b565f88da11c43048484ac1f502c72253298c2211c25dcc043095a00b447888ef11e6583c8f188d923f6535422594cf26520182001c0032ce62ee421c96711fa212c4331942f11e247e48f194d509a60e4c917852d2cbd59c625496771f8e10fc02a967111e2521c96b8fcaace310fc25491f923c653548b484d31f9a182401b817b2ce211c2b3cc4af290959de4a68983895a23c447788f323c623648fd898329a959d6242846eace359c411d567397723f3ab37c0cf034159ae0bd855aa2e71b7437186eb22e557f614e8e1d2bfa02caad2c89504992ee695980032b4a10e447888f711de23e48fc91e3244e3eb4a6a916909a62ee402a811b0b4a59bcb39966b006e503c0bd8393047611c43048267207240fc7b7964f895e593a11dd21301e203ac19e823aace710fc25496718a5a127c330922eacdf0ff4243966da59606e2917d40f1b520954917566ba0ce503c1c9859f04ce3de45c0903a9773000c47891e329aa134c47c8fad11e647ec0168bb91c8a414ca0783930b3e099c7b98b8120692ee647891e329aa134c47991fb095200b4222852d1c8a11f4a07918702f649ac12a82670ab63dcc81a85ab07fa05445dc55a580064acc47888f923c63eb4a6a84d3281e0e4c1338f7b207a05441fe85a525a1503612c94d8a7cb11c42739282a5df06b45d74447807a4bba001cd2b000639e21a8d40d0b1d090629693e480073a6c01b92b311de236447891e323f210e4254940f02f609541a88e9d0cc61a243cb82671d1e1e7c74f844709a61124000800328ee14842af85ab1d2e3d94b068e931cde10fc02a8240888f0e4cb3580891cdd0d4695988ef11f23eb42d2940f04aa05ec8c384a911b223c48f18d29088a0a7433b82671d1e0ff4ad284d309c6112422380010b8a172c74c83511d2e3d9474994810c124db471543519d1e34a4296926b2866520473792d908fa05441a88bb8ab4b0ff40bd8037072639bc0a896450376060408995a5016559ae1c98da91cde14b4b068e96acab10143e68808ac6f182423856338cc61a22a06c7cb04ee1b0a993c5ab0ab136a6254817b0ac118062da93270c01347e0888d1f2c46348c6a284c91ab1347e7848ef71e2e044472e8d1f1e3250bc47888f323f6478ca6a84d311de198c6a480c7087236a400d8013007a014402994a3022603bca0696552c6d503617c833904ea251c78583fd15cd36a678c942f11e223dc49888f323f612c401691e3089623e47d688eb0cc602bc056827703021b042f98da91e1e11c4273811b0b4a018cb19851d29ca3956aaf8df3923225226d4c02d1c89347e0888e5d018e0a74a1f84c91e1d2c1e2c085b295ab50bc47891e329aa23cc8fd88ef11b212c44c1d4590a1656d23c1c0892c191d4e2428b1a8bf30e5448b8934899300b44a6940d11e504460888dbd022259ac6d28d85099259a42fc84b11ba917e601884bd11ee489c92f8277090e54746d444c9806202d4b1184391c4612b4b348e55285e23bc26482670bf1132672a8d1f1b3a1d7c3ae875306320c343b087631be610ac1fe8b0313062c2c5868b1115fe2c2437d86430ca21bf435a85fd160e2b543f888a70e56557c264878310922502b35cd4d022159a63af8761053a541a088d27702223c42b33c7cb0dc559961fe81512c8a14540d94111a4ee0442b31c4ed14f159862888a78acbf3f2c7e88f610cc65976b0588ef290d596e2e58fccacb31f7c2d5883cacaf0e048df564991de239c9415633880a16a40dc5465a05240bc7b695710cc65192a44c4ad095e422aa33c5cb20554b7617882eb01dd440625884ad2201) (ReplayFast.packedGroup 6 0x239c46c8dbb1b7a36dc6dc85c70d8217342e5804909a6032c3599445053a48a482880b30302100c82e895f0336067c0ce80751eea599481b8bb305f201dc6e540cb89aa134c01794cb10b60d3c42e9227243221546de8db90092016c045843920c6198c5f180cb206e05f408f866920a211dc237893b2b7a18349db95968cd300bca65885d2432198c5f18797206e05f42ae859510b60d3c42a8dbb1b6e022c04384390cd25a3413b85210efa514caca8f75080a053c45e92a6819736ec6db825b011605541fe84870f360acc13b82790e0e22041108333019606ca7dec25b1085373e0a781b4880712cc201495f809224ec14e80b3033e06744af8dcbac860c8268fc7bf2c692ee668f8003005e3ffc5dc80031a3e3fec30e802f010e10e47de948f20ea372c6e784b1285e23c442b91e3011a112c93c873709a61354a558667121e1bf483b88ab1ef6168c293813120d2064c2d68c069f7b00bca3f901b29324bc426984b10b2a168c2898fbc9773000c68f802f17723ffe12d947f29324bc426994c70b2a1e5ca5047b983261ee25dcc6b30006347c2228fff04aa523c14e867702ee0934010801d002e5a6c91480b30176063c0e18bb92cbe4306b4a84fe9fff00bc80d93ed25e2168c83481932d223ffa7ded11d220244940c9815b02e21574a5592a122da3ef4860943b101a054c5fa4fff86a2440a7fdc003005e3fec7ff825b127e526425890709fff3fec37d84451ffe08d42428c212483520c8374fff9ff61bec68f8003005e11149b180bb2d4a2c6c478847b10ae478cb118b7f287e023c0469279031e3734a47814d09a6225409181ea9ff7347c001802f1ff6096c49f949925e212bc2d1906706a241ca7fdcd1f088a3fec7ff8055245202ec11a84851d3641bc834829d043a165ca758c1a9fff1acc68f935f17713fee3598d1f26c6064cb488bb89a3f000c0178fff2996215c478942f098616947e880031ffe096ca3f802f2996215c47884c30a2a168c2d29499298e1e5c2ca84d3095e4fb442c91fb2d72022c2228ffb00aa5114063965f16fe50fc08683ef1a3e0684745c1650ab9347e5bf85890b0a51142ac92411a3e3a2a7fdcffb2842400a7ffd6b9000600bc7ff948f1f9e5adc83a96bb285d5ade7e7948f04aa022c14e867729c209347bd801d029e48a404680c710ae5114b5b56c1a95209d2b5fc17d0ab9406e257859724153ffe001947f005e5ae404788592d7a215c478942f203647ec04584c31ffe1454a2280c71a3e3a1ab5ec003256b00bc047885725695ae600196b9005e532c42b88f104b6210c26185a52cb55ae6001802f2d72523c7e785a509865aee4788857011a053cafb8f7aad73000c017808f10ae23c49598fce9fcf054c0a78fe6a95305f4a5456b791e23ffab58c5a5095a482a7ffd2b3129a3ffaad3c5cb005e569ab37c87f043d565ea9a905c95c3057cab24ac7819a59ba334c25b005e532c42e921926fe171c2e6866317c610e442a80872d1a1df491395cd0cd2121cacb40a980a200f4009801b000600bca658859231647ec71c825b011651fc926805f1c42134c6dc8dbd022603bcb588ae101520a84563832103560ce45734ae195c20aa45758ae70dd60eb421856b58d82210ab59c4b32c155a7e717916caa6b418cb4f8f74a3c3053c8f096ae8d83172c82f4669805e532c42e8931244e486412d8663096a1b0c5f1951f05621b0415795490bfe54d411045258cd2149445356b1876e09d2b57c14f27255ab63a285eead3312c4b4c56ab896208a2b54c02f2909220e2568882a913215c478802f29125aa44418fd72ae2422ab54ce7b2ae23a92a6fc1770ab92ee674d8bb920ad199e33394dead4f0ce419056a5a85e12f4b51c4af22395a862e2884283d70be4076400383d600dc001927b03d55a7e331969d896e582a0f5c1eb1e215a6e0c980b2ad33198c3605697895e597621c965cad2b132c07541e3815a006c074833903c52ee65dc894c83d7000c45c81eaa7ff12c49ff5693a90e5a169fc8f649c2704a4709807a965710d459545918ec61d7c2c854a388de2dfc3068191031e4d8670981290105494e117936083d707ac784435183264a8a0f5c35109623c6400181eb06a212bc25884ad24a6016c2228f431e92064cb4292a329464a247a543519e2e07ac00183512d2a5a4c02a84bd087223bc47b89310aca5a5c13b8f190cc6582c36085f308e2484ca4f8ee2ad2f12f44778439265e3c64331960b1dc55a4e00181eb1e2e0d44b4a84bd11de10e4b498f490cc6582c4878ee8ad275a4c0f55695897a528c25e88ef00b61114b498f0f2cbe165c14e85652426527c27388e7016606042bc85271dc55a4e4c184bc86a33c5c0f584bd11ee24c4001898329465a4c1a88f13032616b4296916d0b1e09dc3e590bb1e310d467a18f49032616b4296866306a202caa51c8f123c6535426988f323f6006c009803d2946044c0b880eaad27000c0f584bd1306016c222968524a73c4c9298002ad230a748b6568588fa3d0c0c985ad0a5a02cc951858f1e961b442d18cd283d707ac72e568389ce46a2b23d42f2bc7578c361549f83163b2a638c8f3290d07ae0018171024600cc6a681eb05e20bac07441eb8006048c02492ab017657a40b88f1726c607ac117822708ee487405581e307c6384c5cb956b023d))))) (q (q (q (ReplayFast.packedGroup 6 0x95466b807104ba40dc20e82550e221fc405f867d0df20a2417040718e221fc433e844519da01c4ab486f924ae11ec21a936d19b501c605f871100e22ba4676802f15fe0a4ca1f93112916526257fc445090a1fc433e86f91db6172c3b38cdb22ea338a574c02f088a016c1149533090a49940478ae9059e215c57f88f11006130a038c71119da1fc433e825504ba508402d95690df201c2a10c7f12842335c05f86f928e23acaa10c7f1017e1114a998cd70df133fe10982da99db111405f87110fe219f435986f92a6600bca8a8071888a02fca108ced00e233fa676c67d088a10d474c848519d954ce02d8752a9fb5a64a60c931291323dca175425a0a6417474b94252907084ca79547b9b7e3704174542184aa02fc14482de925b02fc1499311288e38cc49686de8e231c4492a801d052659a49958c7b85da4a2a570c41d084607149a5492da6561c743f54711817e1c4411695e88e231c444968ae1088a495c23e8c7b121608a474a890f284131ee05f931105722c6a496c92d15c3495c5704c5f9d9e55ec8774c59817e0a24988492d8e2202fc222892d08fa2ba2496c6630fe202fca608b7f287e064413b87ed28ce1f348ef8c5f18ee24b4161864d23f2316463d88012c65519eb55905c8e231c44a2bc25519af495400e8eac8e23097412a87f10e2201249b1822d2c3a1fb4a129457017e335c81f545784aa02fc3e6945705120b6c0e680aaa8af16645945425817e40e466bc41d05120b6a388d2570e222b868318e9d20b2260c9444711888a495c23e825d04aa1fc405f87110b5a2b8474794671d2d2b8666b87cd2842062c5709319163d508666b80870872509456a957b1eea236c293968a99af417456a90528e23111492b847d04ba09543f8942128ae3a5c74a8e8f0b3a1f340bb871119ad519e0bb871129f9515e12e82550fe210e40b8890f284a2b5481b905d0e221f342cc8cd6a84b414c8288f730a4e48caa10c0bf280e46a40c9852d26220144246858f051e54ca9dbc5cb20e54eb62e58680a6db172c8384d7d8c124bfc9f886db239613fc38d87ea9af735ec6be8320a6a7183c9b652ab8516098416e52a584c23ab2938c60726d9494e3318684a46f1d7c3705233810e4816b1e942e83ef008400b80f083db23940fb81eca2e74a5c7da512584c20b6a88ed4531cdd44063cf8153246d43062d192f0a12717149a9465d8eba1d7c41e42918dee182432e93f1052244aa32ec6f70cb942362698deda8ae12f23f0d42503cd19763048ded0cba4fc402c876d06420a4614887e10dc13fee32f865d0b7217ba441c02f11053d9e30495829be3215c8f192709b9710fca4086df286614c49524cd5829e060cb204bb9805e15642af84d3029a476a45ec7570eb21af21a8c53302d6157a054c16528f501961298df100c9000e00180a92059032e902928e8007032c0548003088a3d9c02d88bd04aa52445dc816f06a2409402a8cd5053a19dcb2f922922da5a6c126810d0386484c00b90c099ab000c05480cb1ece22f4a488bb9010e10e481784b10cc650bc478885723c622ac487928f24f23db42699697026252ac81486fd2062064c2d685a3180d0d462568983098250bc25d9031205e165c1a890289773016c017808b0872031c7e096810b4a01547fd9229205d22f60658003015251fc80d84d3205214b445e81710b5a372a45ecf6700b6000c04580c7211a477400180cb1ece00bc0479515231a016c0548cd52912168c45e8bb8a11b000c065802f2a2a02a4b5e8fde9ecf032c0548003010e10e47b38e8d00924d8c05d9229205240bc331948711de58347dec90f1ed93d9e01784391d1a3d9c12a94911f8216947de90251ff640bca22829d0cee519ca708c911fff053c7b64ffb810e12c433194e311e2215c455808d0a42053ca298f6c9f7b169401784ad097623c442b808d029e57dc7b64f67805e24fca8a8f67205651148174f679f825ac48124dcba466156a66ac00325e2032a5f1c14f27ed2ee6054908d2122508484948bd8196000c3cdc02f27d9032e81380a99772418406580a91772000c12d844508721e6c02a8e9524da51fc49f905f10ba21542699219121e05c445e965f0c12494414e80b329d6063c27f84cd0ab6125c8b948bda0c654d4331905d17c61e5c45e479b84b600bc222847d1d2a49b4a3f905110aa2164269804311b247ec7b2805f0f3605c482e81130a2e145483180ed06a216b499a8cd4917b16b4a5040cb9772032c830422f8176012495595e908ee08bc113921d015622545cb840389fa1c3c265811f29da05bc17f40cb8152000c5dc825b108600bca65885501764d8c21c86c11b7236f482e890f2bd2494ca9a40a997724184001825b10862ee406584030b96000c45e808b018e417c74a80a92451100e2e385cd000600bc5dc80cb299621648fd885d244e486442a825b117a022c0638087087236dc6dd8e9520c63914a3f866320a2134c26a8be3080650fc3cb903704ee05f4ae6855d20ca56542d5877d275a4172201d4cb10b60d3c42c91fb10ba489c0aa8487080609dc0c0943f01563b044afc03d01f522f65dc8fc88f3758440218f6681972ee400180cb1f7a4182065cbb901964182334c59b2ca5032e0018bb901963f22201c3fd036614542aa40cb84b651fc01794cb10b60d3c42c918b10aa) (q (ReplayFast.packedGroup 6 0x940f7834d0692112c64895d52316053c4798f77253a4e8c7bf84190dde1efc2d592b88693172c9d68f79255e053c29094bf251d04ce0178133089632448c5814f11e650bc7be41338b964db456a813284570e6c074422584ba0954038802f2cb63f346c08d851f86112c64894852b9223540a69563091612bc7e892191f8e3f2c1498ead0d0a45b40f787972746106417c83c88023004474a8349005e19ec047885923f6004414483f9042608941158e63123a45b482843f980220d2433d8289005e023c42c91fb07f245b4722905087f306041a480111b7636dc017867b011e216c1a7885923f61874151860b206e055408d95df18a606cc01f8041065a0fe48a4460b80220d2433d82891b7a36e413082e120ca1db437695830cee3874955860b049e10649d191b28edb00bc047885d243251fc269843920c658cc3b6879728ce220ca7084972b6119ee1a48011005e095412e90370cf6084c112822b051224748b690511cc6213442b8885124702340a78f74923b36f46dc8087030238bc9d18f7520ba053c293889c8cf700441a4825d206e09546dc8dbd05120b8433d86ed2b0619dc7568e1d2556182c127801d08324e948d9467ba0ca0a2412e903704aa00bc831891d0eda45b40599051003a56bc126824b093a19ec1ad87e91eea164c0a784e7011a584446c88548edb00bc3b6491d84ba40dc12a802f08724174442888285c31bdc1704885a8a61274a7048839eea54d40a7930c8edb06040cd8f750236169c360c14f036a0dfe8dd808c869300440304139851245b2030c0711f910046008837f02720184017808f10ae23c46248e92823b0474756406180c20d2412e8255010e3a3c7498677095a56fc737814f1d990d261a480608beb1714ab1437f802204e47b3802f0692545474e4349805e10e416dc25d010e3a3c74e866309620b6c25e4139802201860388e7880230044017951505461874047888300c204e442b88f1253a55c482c90530512416c37687df0dc2182c95186ed1b6636d40cf819d064210543b69658827301840178011011e0a8c30e9515110601c47e34061805e0044047885711e20184ab880552c46216c1a7885911d6545442185c5088a0a248b681390dda1824b2f86e109ce04341f985891b7e046c2d2912b0a3a1d9432b4139830241ac0cd811b0b4a373c7be4061802200bca8a807100aa11147e882930dda1824059965f0dc2406c2c48fca80230a2412e861d0546018400881ed0992416481a82550cee3ab4adf824f003a3dcc1a680b3029e0604947885510ae451447895f3027107b6264942f11e2215c947814f026624947b9401184ba095430e807105463f1c7e180430022220c7e8928f2b063ab40a685f30042005cad988db11c6478c4298e208023010c0178087087248cca17894f2ac623c447788f30b9a171c8f191fb00221122030c25d0c3a0a8c22d916d0302018409981ed1ece40fa0f6cf6703d90b8620f82dc83db0a8c30e845b22da060403081332c4609546e981ed10ae23c494e957120f241ac37b841f033a067c89582dc83db4a3c0a795f71ef904ce017942f11e223dc47988f923c624c48fd8fad089603ec020811b18a616940dc832d043e21ec48a88850c065a641e7827c80c3116c12e861d00e20a8c0178087087235fc6c18fc31ece3f442589233285e23c447b88ef11e6215c8f1893123f64a3c22584490b9a171c2638011008201841ca85290a4a3d84a778fca80c312c43318917110e180cb4c86bd07ba09f2008c4c70a42360c6bf806128a63d84099852903da004216dc8f110ae22ac0468521029e4472165d47f0a2a482a140c5a51d1101c69d0828124aa007490d818b017e0a4c03884290dde0b8408ec29325163874130879106c901c6038828128ae0b6c05f8293287e111423f92550026006c71c921b0d66068c151867d005e10d49db844b18b6320446b8fab0126047416582e3194e08dc19d8349079e0c8c6498cdd08161cbc1bf91b485970534570411d85460b2c1678c1d023a329a16dc2810dda495400e80bf052650fc71c921b0cfa111416d92c1045631ec36042db85021bb4a2b80bf05264c44a238071125a19d43f586e10ec24cac721901b1c910a062fa80bf123a0a24a1f931105024444767910b22d2233446c8c5e850302fc1449311287e242c16d8228823b0f3c0fc832d05020474205491d817e0a24222867d287e01c42fa90791ba610a437b82e3044a08ac36080ab007a084c16d802f23fa3a72360c47d15fd17d62fa82db005e198c36089228e235a7447745f5851201c416d891d017e1c4421482e30456089417082610be92bfe0c8818f243a44fc38487150eba17bc32a4ae985da0bbc12945f5a62202bc058801b00262ba40c8865d243a17d4a3d4ae9838e07049a5471180e21c4248ec6f70e211b0601795150d811c46b5590648beb406c6dc42db80e202fc12a825d05b60a24a1f8711017e4c44a1f802f20b241ac83884b3290a418a16dc0bf051250fc988890b00e2095412e8711088a11fc331867d005e021c21c843515d2172c225942519b6235446686f9243224c44228525114e10a492988bd0a460b6c109891d2b4e18b42fa8db10e525652574d03b20be3a6482a9073084233fc9fe4711ac320b8416d86f704263a7c83294f320b501c638880712d6a) (ReplayFast.packedGroup 6 0x6e4472832d2cdd147645388bd0a4a239448c887f0c06087c35e83350ae214720ddc1bb036a0cb41e89148910b0a2413088848beb098c008d3a100be39e402f801118b617d2008c01100be10ec6a285f527de0954270927d094217142f082891c7605f49198d9b1b3a391271dcfcf04ba3f0a6c1c0cf252e05949cd91269a8b017c77b425f8b8a097a008c05f0bea004462dd42d1f990046008805f18b63f146c2802b1b0251747e74c5b9a8635147818ef9005a5172008c05f27423bdc0088fc48beb3f2402fc2630bea017c9ce94cf096a24fe9d0927d0b8a178472e8c4711e2215c8fc893f1d3609549d0825d1d1e34a46958e3a927f02449bf8c5a923b1714b2545f580be4e849ce85f51d2212d472e8087123a0fe401782551d36558c76685c5029a055449f8e8e923b12d4114936d1d7517d69d0805f273a573425386f32b7a360c48e8ea9094e17d405e4d8382aa360c74855db82aa335c0484cef8bbe33baae6d5692b7f4e8474d5569a74255a2aded3a11cb955a672e94cd87f23a429ced5a700bf098c02f425f8cc64fd202fc4b504be54d402f52338cc650bc91988f10a4247e4a6685609c770a24722405f80be097c71d9303285a3c52926d303229938ee02f94cf00be097c45f927d0c86192c2e28e3b1a9a352414482611c8938ee2d2811b1e2e3c2c331942f05124fd447888f904aa47e47d682dd0d0a0fd41c781ba80bf017c12f95691e19097e02f93a104be411498192ab0946116c9088dbd0bca10f45b5916484bf4e84788924d273a097c212c45b2299097e9d088bf09c249f425086430c960a2413082dd05c2103412f8e371c76391212fc17d010e10ec359825f11b25a34b08852109ce15842ad9555234e16cc5d984250b25533e22d93a122994e76788903702aa4e72926c05f2089391601d817d117e138493e84a10c86176c2f1864b1c560b742b083af0f8a0344078495382fa1f1cb02811884bf00ac4258e44823310f40be88bf265a49f202fc2630992254c78893a1002241841378367005a010c25a82a302fa1f1c88e9167109a236c46b924d00be53e4a678fab023217fc12f808e92a713240168043096a10ec9d082a3206e3c44008815512a65154648885510b21cdc46c91fb29f2533c926805f0bfe17f408c9416ab6f00b40be84a70f8e459c466918b114e23cc29095db097556be9bf9489a4325222ad3d3a11d29565e0cd80b2ab071bd4a45556f8f8e4472ab4c4b52a6b00aca3855338f76584a1a8c4a706a153ce2e294cca9c31e1c39254bf8a5e56da46ec8dd2af5522e3dd86a8a64f14b4993547b8ce24cf2a39c5e108a151c62d2960ea8d312d4276957b0f9a519e46f89070aed517637984a72556099433880bd004207cc35685c50bbe1ebc2258b6b0e4a233426d84d111b2139cb085457833655baa12c26f2c0d1246248957aa8430cd410f5401851222129dbc14f01214eb649790ca91eb23d4a4353a590b61694a395387887a00d491c457d896a1f342cc84ed0af94dee1329608a6eb215c4789570a6e715e4483945ca6d300047b24be397c655c2638d36911bb2374638536d89624d2ea4c800128554c3638d87c8a613041428152c18b66341283cc25d206521de43b937e920b13b40c192830a4e0544481890510c6237483c8136a5731c542f652ab85124cc2798c4430926126c35695e10d5531ce25884af1eb131be79881511e0130366378c0d0c4631ca892c59b28d12e7e14491248e2f1c8c38b8b9ea547151c357511d805e215c8f1808d089611240a6911ca43b14b425385ab243949ae086847087531e2ca1c8501075203a21a8c7c706a148763dd8bb88f8b1ecc3e2520d84c20932857c4db01a203aa7f3c4d30ed93e4e20090ae9ed73f9c7c981551ed547f61db80ee8a3f168c28f51b58be60d228b3c44b089244762e284d32c4141e60058f649eff1eec2d896129b77129c35496271b76157a77dd16726113b3e137876c9d6352ec07742df85ba078416f4e63894e4df42b087af26f5392613286ac9c5f12b4a004e21893a158262dc15518b63ac26e7c021002e03a26ddc14d26e536de0a780609b63171405e4d83a6e602f267fc0f12b1a03aa676c3a301e1337623b846c99af215c4788c46994f053c7bd4287850e56b2649d20d089531ee2ca84d32bdd317e2e2892c98b7053cafb8e7698a71ea43924aff87f240f2570c4a7017924fe3e384a7125a1db424e84d32bb657ba496c7c7094e1aba48ec6f30ce2585246ac7cd187d222633880ed28720944441c021002e03aa3b6c7c72c41020e019807f270e020a33dc3e70dbd182e2d2920a87f34e8400843498cee45aa16dd1590ee61d042b0422585d65a9a099c85923f6577a08ac28b2515018608a808c802300440999375127e01840a7825d206e57dc7ba40118266004482f4133802204cc112893f1d31089612e825500e200bc21c8e791d323a3c16d93750cee053cadf8e6e82670044099802f011e215c47896ab127e210c03890712cb64a74ab8907320ce07b637787df03530a2c444413380220a24112825d005e04cc81d85cb26ea57540a6814f207249ac7b74133844a09541518885069245b40998efb1d5904ce017813303da112c648918b029e06a447994e31ef907b62e581ed26d90d261128255054600bc0c081330cee3ab4b348ae9049e))) (q (ReplayFast.packedGroup 6 0x3502008cda3019600441318d42802300446c582ef07f24aac6cd471789764fe4abd401184c60bbc176871700aa004238bc43d022b0bbc1788d648023363400881151b3d032e6d182ef05e21c5c62d80cb087a1fbc02a8d658076009a697c4a308e651ca3f7c7ef181634ba3f7cd711ad20bbc02f87ef1ac935c621e803b247200f41768d571c3600aca2b8db71ae135a625695349a831f1cb0240cb98b6368c0658d530b4a0bbc9d08d2d05da4e7c6b7814f251e215c47884bb0962045470540cb85da0bbc6a083f9022a032a6b1c4a72705032e17780cb2556394a065cd6309620bb49cf8d25019635e2583c5a5160d358e17793a11dcd350617782ed1a4a358c0078d829a4b0bbc9554c5b84c6368a09ac13511551c5e6d18c5b04c60c3c1898565034212bc9d082ef05e2349438b8c0b1a5e429c21f80550052009a605c2ef0fdf0bb408a471783060bbc17680611ce2159438e830f0e460c4c02a8b7f1c7645b414982b705821fbc6b2800f1ac6302c6b487bb09fe1c5c35488370c8e4b82605c7cd1815018601591e1029e002c0304d25a74234946a0802b06220c3c182831321be35ec149916d28e235c286fc2ef001e4aac6bc50a797c63482697d3a11a72017c6974ee7a55634da757c2930cd650c2738cd5700be360e08a8d6498b70bb49cf4b07a40e4a3a55cc2ef05e210fc97c4ab782f621ca28ec43f009e147255ac0b5231d2abe0249386927f187437d492385da0bac55b8ab506d22ae22e3c12b01d114760199238837703ac19e80f08263129c9a687c10d5103662ef9342801f17d4491800f01b23c3c0dd813109624e8449f914c826304c40dd435fa2864dfa0ddd3a1037612c41fc95f101963e5206cc00f124617d478793a101b23a4a0ddc3f91d69036606c81318962198c270927d0942171425e88f110ae47e49478685029e1e5c0548f7281b30fe401590c52ae22f8c4788f9510ae4a3c047815504aa5004851400f86be56f421f8055124606ec007835f01b200ec91c96230962198c33e86b309c249f4250852d1d764e5c2e29443097a16ec478925323f21be4342937f0f2e09542ac813108e22c1c09c4131a2ee18d498b82dd06120c5421740d980aa10fc258867d0d664e84af8848525c211bca7d85f3097a23c447b91e312625a6413b916d0b02147409885a50236316c6698aaf02a21be406c94a91e5504c68b481308a3b3b9c8b48eee86bf003c491939d087e015401d92392c4612c433193a109c249f4250852d1d76171425e88f110ae47e49bf868504ba1e5c2b0814d251e3a3a065c4bd029e032a007c1bb124612c433193a10a3a39c42d285c7097223bc73286b3007613841af8d831cbe39640a8800e8b8f06ec491851d1ce24e842e345cd80aa10fc2e645c78b4a538c47991fb11de00ec2708d831dc63c4c25886630a4e171cb054e71a74239742588f0d005a521478a451da742147485386b32b4623c48fc88ef0076198c270927d06be360c2e2937f04ba3abc738814f001d429e28e802b0962138493e84a10b8a12f447888f310ae47ec947814d259648ca28ed3a10a3a53322e6d2e129f654e228ec05509624e8428e84db090a12f4970846f11ee13fc2f98931021a45fa28ec3f90a3a1734a6794e28b9b16542d4859f21be52a4853825d2a2d14761fc802b208e55c44788857011e221483c41bba4e6248c9cd851d037656f22e3d4e1000e03ea0ddc61d1e1a04c6af884b10cc60a8c01684bd11e223dc47788f311f2478c49891fb1f5a535422588bd0b8e17342d2811b01f613540318041007e53846a38ee3026206ea28ed56912464e6c2fa851ca9c3002400694768a3b50bc47991fb11de198c28e8f3729c23b9c044960d000e4b2aa70d42f0236169447c8fad11e247e494b8181036a06e4a7088851e5553861c183872c6514762d288f311d647ec47b893111e2478c477861d0962198c151802d29aa112c2e385cd08723c4c6a3811b2bbe13540318009008214729ced39d274253329ced39d29de0fe4a1794cf91e2215c947945d829e3dc29cec3f92be250bc4788857251e05540a78f8ca7374e6ca2e93a1273a00bc748539dab4623c442b808d029e0fe49ce545da736568c4788857274251740aa83f91d515176a2a809104ba3aa29cdc4b107f24e6c25e88f110ae4a3c0a7939d910a3dc29cdc3f9005612c425e88f110ae41e404749238bea248c8285127869e2c12491c9232b4d3aee270927d094205f42969397288615842dd87c486bf00ec02a843f09c249f40be823b08e217ac75d400fa28a5a74007939282c7033c1af816292473c440158923224d4e0615b916ca597003407d48cfa2da06044674923887e015401d92392c46198c9d084e124fa12846c185c5124614b4a2185bb272e4b2c4948fab011a05340aa85610f8a40da965c6870d0a09743cb95f9206d494e29685ab0ab21edca704923a4a624a47d58922a4a749f42e288bf08e61284270803b0cc61acc92986870f2e097481b817d04761584238849d0bd645dc9065149833604e2893c3f9208944063df90369c7738ec5bf4ebba62e45dc0138315158e45b25b7c25d22012abe5b78aaf1b3a38ee162916c9b3b4e049704d458be6188cacc847098b7538c47b88f91f5a24c40da92cb2d31239698785608b7f16fc30a45298e9a1c92098c1310a52) (q (ReplayFast.packedGroup 6 0x13060ad8ee709823a6482f80bb1f9a335c2608e9902b602ec7e6824120de51d4af88f7889830904837825b24a649b2120d05f0482215c4788ee70976090442b88f11dce1a0426085a520e63f343dd8d56848309040ad8dc91b8a14b47d3825522fe41241358f1500563a6427088bf24fa4ef403a85dd2a06386a8bfc02f04d63c527d3c2411f4e4124017940f1e293e9e296824102b637246e2940f1e2a00ac74c84e1117e49f49de80750bba386c0a6817d2585350e29692da8483056c7d38f15016e090263dc273118d090682f824102fe31ea120d17f02f609043dd8d4284831a041208d43a81e40ec7e690730802056c3408271189e27046a186ff17b145fe0a6915b806e4dba63dc52d0d0209cc3e392170abe158463d90489f4f14b43408dc91b8a02340a68fa71f9a05540a7903b1ef24df43e3816325b202a426d938c9f4f0534340915b1f4e1f1c81d50df84e64dc20b6c03702da4dba5b7d2c52885056e8c38f1521be41c4340815b209200bc82f95f11ef22dbca2a808f029a054c0a7825520763f3490e8fa707f21f1c8374b6fa0be215c478923282b7417c8c38f1522fe3de40ad8fcd0a72514c81d815516de3a6477385a5097623c442b92c381224e848e2517fa2fe494e42b88f1231f463c82f517fa30e3c5421e86810a5a138493e9443275e45fc83787451bb615840be903a96df461c78a802b007610f434084e108b214b424f917f0e1e1d145b780a91ef12dbe340849f0ce241bc3309287230e3c546e48dc524a61584839817d16de40ea919d0df285e41c290ed02b1e2a3b9ca17949911e2471412d956f20dd463e77384bca2ff19c433cc6790bd145a60bc918e9d970634765515b82a6456a8afc6771b19456e0ad8f78a28710fc21e847b1311437e29690df22861a0433b948108f5437e21e90dea28714b43408989255d3cbe9618d8c9dcf3b9c79748cf8526233a773d05f096241c4773843f21bf1a0496b50a7ab724beca0c4ee79dce4152797d067095e417a773c4ad20bd3b362cd8b809ce3129c9fd4e53809202ca70fc2090b82185a676c17d019e33b49cf4e1b806603ac08f84cf1cc5382e0b680c12329100e201850291430bd40ab8865114136de41786410ee136861a2873f10621dca6cfc8012cad308e0d58c229b370bd4a0f822097970ca417b4bc78c8245d22fcc7590b6a17e25e2d02304ae40ca2a2cb3d16c60dcc5b044ef8a8a13bc5e58bc506d62f1a5e5c37d06e22f2a6ccc043095a456c25e4d8d887a1284a194d87815e0fbc0564d83894e1eeca14409382a6095c0494d818e821dca6bdc0111bf135e6a1395b2955b0154237413f955a04fc6d64d6b8066457a6abc1710481350e33594329a6f1f1ca6f4aad955a3734694802d1af235245d0949909622cbe44b8dd295f305cca6d4af385de0bc421f9512955b00cc5564af18cd6129ca194aad80220bac178812302e203a2491d3a100051a9600885c785d60bc4a5740a38946028a09fc03b1b9a04fc21e82ef05e2009c02a85c717424fbc6d945c7955e34a209fcd791a9104d605b8f2e822b34946e640a38bc211cc22a402984aa0a24125401180220a8c09a80030052382421e8115026a00a400882a3000638245578d371b36248c02a8d691c3d00a600882a3026a000c0148aaf1b5900a6008892304b60c1418982eb05e2028c47888570122023c0a680290b8d028e05180110546031c4918135000650bc261894d097a53a4257813f2566363209fc48b04b60c3c3918313087e0154a1f8b7f247209dc014808f298e217490c92270d0e547c15882af0e62374c352847115e21b2c24f85851b32068489681b1035e04fc5564af185da0bac57c8af3165e0da417a89351232227a352c2ed05d61b3c36c8af915e62cdc1b486a49247028c6a4489785de0bb49ee46a5aa860bd209acb85026901be0378069004d086e25185e10d4d04d66d38135095a004410d83fd05de19c4176825304ee2e842a3d523097904d609a801104360ff4177867105da094c13b8ba10146355c0aa851d912e024209ac01104360ff4588867105460c3c182842b014604d428e80c6826b10fc17682eb026a2bc457a86a506e6127c2a3892297430954588421b84362e161348b1185de0bb4a35421b8436362c5888305062622fc27092dd025601ac9c3421b8146350c0088d8704ae086c1ff8da1203648746cc4b11970a004c0518d430022361c12b8b110122215c4789229285e367a5c2c0a300220a8c01980c68437028c6a180111b0e095c588809110ba489c17782ed0ce2086c1294b1185da054c9cf8d6a961f12b47664b0994560da451d4aed8546000a051cd79014502961fe8a028147004415180a3000636b2051c0a304ce0292390c21d27f904d617682eb15e22bd41ba8b0e814735e40088d8105460c3c182842b1af6369c33b849d0cc2029411f8dd300220ff46b282a30e420c4417682eb00aa186c0518aed15e22bd45858b0906ea1bf435c8b0f101e2c42051c3fd1aca01546d9843b09620bb417880a3012a052c6b6894d011205444788bcb026a2e82052cd6505de0bb45c280a5049535ee6bc80111b02369c17782ed04a609dc6b28dcd090e489c47b894d00aa36ca6bcc2ef05da51b26b8c4e1156d359621e803924713506015949898b734946d147ef8076138496e40cb82fa) (ReplayFast.packedGroup 6 0x51369439274a8632b1c9bc542789c259aaa0ad1cb2715504e016935124d9502e3b791750e7a1a9aa01c031016a0272a00d1b30dc14ffe14586c683ff07fc01353cb8f1a1f9a9d9c17d0ed924f6253852d0f7639c42af84d31279176637885d8a33f16c43dd855ca02b125ca0a4d0d868a0b6a629c72f27aa2c169e589428bb317649a787b50bbe1aa22ecc6ab0d5a177c2ec8c52920b12cc48248d38b36149c0c184b32ca62c14481800b11a5120621e8480997b4ffc7f84cb78e16467a64bcc9706d232f25cec58127652e1e222965b27fe40525bdcb9d16f614245c34cb38202160c0d04cad996e32b42838cb2986f343461a861f186d343631286231a194ffe7e785cb1f8911a6909802708d2043c28150df82f2437a9fdc315060e08c29ebc26b281d4e3621e93d7271913a60bc84e8a7e312c4a0146918f5e1a443e09590927b053449e53e389465062893d12710b5028e01d80a2a7a700bc5f153cda8ee4ffa9dfc02b25d921de43b94e2a7770a8405950df8956437a9cec6251b3d4e6e0fc82a5043d4e5e19d9552a2ef1b648bb53878c6e513268cc633262d320e1c58379190532263fd8c3c8f030dac1c2837d19111c8e3c08d190e46331a9c1c309063604aa78ed03d128e370c78e537180aa50fc9acd69b018d4d3601a8475009e0202996c21d00191e063e587808e2f1fec38b4ccd8942333270dc4a71c35308e1978c2280bf068c02f4f31887a3cc2983c43b2d654be6b11962492ab2bcc4aa4db7868a36da96ec0cf27992f2e39d8bcaa5b714d49cb52d7955e51ba5cbc04b172d05a600981689dcf02ecaf444cf821a3b9a084c109099d364e0088d929c6f04fc71b52cb8cfa33da961c43d26592276044889c8d8b12dc3625275893a4f4a929c78d093d48ce8dd9454a2a7062c05f8b7e818b03148a9521d8a6600ec2709297233a071c95e51c58ada40e28c7c04f27c545fe33193bea14f49d43228b1a81b3176406c50738dea41c63dd96271c3541be05c8002852311cc1485067a49e38e4a09505f843a3932454c66311524dfa82ac71f0bd1412636d91cb11a140ee2029040a05745d4ac292989f9b48a433b829d003a007c24f80b11f4f050c9454f798d2e4ec278ad3f1261d3b9e2c0930e9d334cd40744e63876237261cd82509b8f1b441f887e89b8b0c9c6cd4dc3a922523a68ec66720951e0668c87810e471fec39147818fe63312391c8011a391c5e3f987f919791b56189872309fd1a0615d8341008d16de2db8f148ccf096c81145b78b963c5a088c2bf02210e4e2708392801b003482f453d8daa08342df44e984ce485a0b1c53d02c5056eadc8475009e4f9c853400d82b6419c2cb8ee71b86371c0068f790112149c3409049087212ec47888ef10ae478c45588d911ce199c7b2905500aa1c5c2bd85790f02139c27492e1090a248c33e85b7005e49dc78a45b78892112c26b85b726291c5e0ad90670302060c0568fcd017e02dc0b8929500063c5474c926d005e09548e287c722cd199e34090490872056c833800d1ef2149c0448ee70b2e12ec47888ab23c6370c6e3803d0002112422584d709aa199c8388717162b060491647179b861a04824815b20ce165c77384bb11e2478c000844909aa112c21c800d1ef2149c04488ab1b8e135c33390710b6e00f447788e70af615e43c084e709da212482a890d2cbe174433e89228d031c5c0058001001a3de40ad90670b2e3b9c6e488bf0d023c548f084bb1f9a23c442b808d011e054c12a903b162a254c241906f2742532c8154681917e461c34080b509051a060bd9187162a02e43408fcc99af38ac73147178e2e3f340ad90670b2e3b9c58a90552d0a12ea58ac8bf08ea3a6421e815b20ce165c7738dc91b8a00ec93e817124f64cb478a906f005612ec47888572996495c815471782b6419c0068f790a4e060c5829055277a3a64030871702f63c52582cf65260e56aa38bc00d1ef2056c83380611e2a465405c8681a056485c0068f7902b6419c0c185971dce12fc47c82671f5a591481d400d82b6419c2cb8b151d321c5c26188f311f247ec7d692970302062c7e68b05029a0034aef904902cf033c9bc400d82b6419c2cb8b151d32130c47c8fad252e06040c58fcd160a053408d81b9001a3c543409049232a02e481583fd02cd1a060ad90670b2e2c5474c84c311e2478cb43400d801a0024000815b20ce165c58a8e99098623e47d692970302062c7e68b050d021c5c21f8533093e198447888571dce37246e2808f19ae055412a906f20760464adb9048962b1a0458a8ccd209133b605a94f0999b00d4067816509c24eec665cced2b612c560ad90670b2e3b9c3408445097e23bc94b88d91f4e415423d93b309da3d9458a8ccb199a000405d85b3104e57bc26980a89f4f14cc21f916512451c5e74c815b20ce165c773871720a9386e3dd93589aaf4f7c3534cd78056023c12e95f72075059e0b3903a898352c490b86a30ac10906b13855e82b73b9c0ad84c1205602fc05c93a120be3f3478a8e9900560904467c5a5281603ea120c4c120560904837815b017e02e47e6800f20e20a4c9d08e9920be3c5401e8043016641540cd8f79029e169494791bb119d1306120906f0a5a130478a82a3000641248c7944311e219848fc84e1245d139627294b08fbf1b8c36e87df0e01)))) (q (q (ReplayFast.packedGroup 6 0xe5c1d7833d05d62af40728b29159e01b404184990a5e14c4296912d068e038406b82fd1762081c4198411050a01e459686572812009c2e08ac2850b197c89f8654840f2af40ef80830a5a16ca041c099075e2af40ef80e5075a15842498acf16520eac1cb833d050a16ac07080d70106498c18e8069040d0c7619e8abd03be2b3c14285ab063a020e1f28082863b026419e8abd050a035c07085ab266a0ebc07283ad0ac2124c03683ab16520e5c931831d0cb62cb4103c24f07c6081a18ec09907560e5c56e824e850b02641d78abd03be03941d6806d159e2ca42d9881f1066104441882230ec2502403c86548447026417e80d701c20e5c1d7833d05d607c48c7930909a101b604c83ab01ca0ebc1d68b29072e51840364083a74210ca036c33d01320ebc1d68abd03be039403687632a5a03841cb83ab159e2ca40418223261216cc02784111565088e0ef85ab15f9020e19e809900da1d8c0708397159e0bac2068225217e0a12036cacf00da4e8419e8abd0eba0c7418c87610ade08cc58b800c80db02641cb8abd03be2bec1f38acf067a207c21982eb044642fc58c80e5188201b419e82eb217e020c23d843f181e11c257dc09905fa2bea57ecaf7086501b6036828495f702641d783ad01ca2b3c59483ab072e0cf41758ac301c207c457bc3e3049d07c622182eb044a42fc0f88026959f2af4566c1df26ed2b0e71584d0957b02641d683af164915b62c8856c80cf019c059456d8eba1d8c2b68d771c962af45614acb85864cc2562c31d24492af65658acd025e2af43ff8ac4959b2bf43ff8af695972b2c3ff8ace95872b0c57d812f15992b06249849b0d5d2ace103824e9387128c22c405380a602b22b7c1df106610ca04cc33d2aa6026220ac47d16350516289899a81330cf404c8145062a10ac0e881df16490d561eb8354830b15bc1ef9546828b061430e833f030a02640a2861d067a08ca1abc9c3004d05160c2835701ba105404c92f7028a2acc488c07503b6031a396c04901550616ac680e501ba06142ae43cb905e4cd20c2c0dd082a24441f28bd11632026458981df15a210c43f8883117860cf407283cb27be2fdc5608bcd17462fcc5f58bf10e5a06145d593fb00f22f92560c3cb17ee1cc45fa8bcf174a2fe40c28baf27f601cc56041858efe0b9c0c24b2581ca1572396c72d0e662fea55fc33527350d5e1ab81db230d0d5e19e8bd124be04aa0c2c1f90eae0cd4aae8941115e47c44528357030a551a559cabf158618945594b218c3a307a568c1df2d1105160a28be4959312ac3534415867a0394589809917a210540ef8431106620ac564883112220cf49ef814d095246847d9807500e6197ca3c800c9593053459490fb27be4c7a11bc237207915b6590856d15a215ac5644415829a10522b6c56d0ade2c92488c33d12212f4619e83e312232f9c112441581ca0cf45e84099867a0bfc38480d701c2026458982eb122210a420a812b00d60a1614281ef2a02094a02cc0592651244604c8911067a0bfc3848bef044a104c9d091a097df555c1464be982aa054c7b14be78e120bfa11bcf6b046d2f46aa9855c81330cf417f80e50e92026416182cf162603745ddc24f1653125c710409981322c4c072833d25ea1d243a1874d01ba4e7c5948be70aba077c5d6865f045a04aa43ac875206d2ca68c382cd281d2c865948b210aea2b2a5d8c7732aa220c42ae4bad975a31bc7774bad975a3e440aa8f68975b054c0a78fe4974f3e6c85481531e712cc63ae875f10692cb60358ad889a313443ca872496331d7c1f3822495bb0f8c3b0820d04492b660ef812a922301d489c4615986e2a7a11bcef102a23c0a0a2cba90c4a2fa204cc33d05fe1c3438480dd2aaa52ec9ef861d16260bac5d88225082a0f9c04c8255028a08dc9ff8614846f2c5c16c8237122232845f78d0f1a22344c1bb87f32081244656c8b2c846f2e9c82082370c422b7211bcb310c4a30e43f98c3a828b0cf417f870d29764f7c30e82d505a608dc0a2807919b6244458c4099867a187404c82d5058e08dc03c8c5c828b06a4898409981ba035c1f2814507ce0cf417f870d01c25554a5d93df0c3a026430a81a9059e4ffa04cc413162e0b641678099181a2eb45dd8fc31e162efe0a78f6e97772efc30f8bba97630cf406b80e129764f7c589919903fe303c58b82cf0586498419e93df29762c4c8cc81ef04052eb65d8861f0c4a2eb25d8cc79177e0dec6264ba797620de41c78ba70c4a2f425d8cc1306ee2ec43128bfa9827328c3108c1295b3188c56c4c0f8412303a8ccc0250936466415d8252a333009400f919904220b0c58b5199841a44ce24d8d15804a094a61bc62513f12c5e61b91331a292c4e1f0833d05fe1c24112870b03de51b4a2080dd01ae0384aaa94bb27be0394a35842b085a077c0ed81c502464adc8cc8499092a127410192990416093413a86a70de211fc58b8b130a262c72a36c33d05d610fc02b8202a8d70394aaa946b03be5282a35c33d274204aa607c20f04052eb65d68c0f071e30e2146c053051a02aa858c5071319184610890b10c22585a855d0ab04b2096c795420381c2567a0ffc20303fd221e4588886a8af02d496b46c180561b02a29c5310a5e3b269e2927c898314b421e84a902f649f427084c10ab636a42d587871d91) (q (ReplayFast.packedGroup 6 0x388625184529c2b387c30b8443004d382633586e50db5373605a91688e0b1bc4a4545d787fa0554a9345d38ba61c142eb4dbf8b9600326d9c28b2419218633b928b241a24e44304da798de458a32ac7c70ca9363e29887870ac11956a988ba30ca9362e88e95809aef064c0f34d6f9a02340c4008cb89adb16c4a9d4d299c361bc46944ab98942506426c84df2b72013c23a80350a6211ac55c93e70e4935ae12d94989aa745d4ac28d509a5b481ca654d2999de501268bc67104d254c2689ce2b2c7111ae3b1876108d53446a5f95ec9a1f09a4338916518de24b2685c4a10a5e14c490f845109be127471586070b8600742374d0991e2095488e4cdb9a12342c4008cbe99971ba4a1a4ca39c561a8626c900128851a4e34986a1093d32863e3865498ff47f40754c79807612842708cca98df14bc06c4c5d8f7a09a4a144c5b88b617dca7a8d16989b37240504c3b887a541261cc49b004a0f8461bc3e304a5307e3d886ac9827191403f4c0f805a5762606c47f14c10e861d082508f871ea43da92d88f631ec43e192d8852b07bc14a957297f709ac338829d2ae6093c00e80250166050c5dd4bf7805e1f1ca9886a704aa424a5f9c585298918ee31d913097e311cc26c8bc097df07f435c8920830f0f5c8f9818705070a0c45b4beb83f20aa410f40ab817e527c0c5801b01552f9e296954e97cb12940ad4bd19df61ab25e6c16122b52f0e05d92d6977719c4255849e976320643f44bab8efe0d52597c16b2335254e12d8fcf04ae09545978bab1f8636144a94bab8b8a3f140178fc92ac6112c7e3918b087e23cc25e84af275e3f2a5d2d6231b1d2cbe12a8257165d2e8e24e937d274d2cbe338892d1f8524f62d5893c965b361c0d04b25846a3082589d42f0c0256ca588c4ad09da165c2bc4afd8de24d2257bc4ab04d6500a138c271281d270e24292e089bb00ec33893050946178422a89c30d561abc26e86390f6259ea55ec02b251915362a6959c95670d143b848f5868a20c46c0406780ce031a35ad2ef16991a3e39a838105e909063a095a8821f043c63f4227a7964724356412984e605fc3e38240809b13b4247848b0b2e23d448385770d6a521c9fc845e809704a4026804b26c104a603e807f044e04a233ac59928d10bbe01480c3022a362c176814f273e35ba08ac0290186368c62d8e0905de2af46a940c3818604546d140c3818636e2177d13d1b45030e6d182631b4619d400840299b464e846d182ef05da00a46d180c315ee1a3c0088ab32a2a35b46e98afb8316486a56ec5f32d312ace008808f10aa02fc17782ed0512094c92b93110cc236cc9838dbe8d1f030c04582ef05da34c40158d2518160a241258e371c7a0954047868f1566215456e8d7305de0bb4144925704a64c4470a8661260e38b257bc02b1a512b760c592ce818736e4061801087230734056417395ba368c1c8825516222bdc56e839104aa38dc12c8d491b4e000c6dc8dad002205cc90b4af78722096c5d08dcc95bb349456e8af71b712b761c88e3715ba36e400882ed04aa0bac20e816f077d2bde89e801095bb352412e8da6957b01c46d646a580aa59d21c8c391022a2af43528db895b316b40c992a8957b0e449d08b2f15b236cc56e826315792b762fa807104c6352256cc391165e2acc4974acf80aa2b36970863908e12af655e8df895875224b194abd9aa6545c6964ab3817202fc347c00f1b2519e6310800c8187030c6a4467580e235222dec7f314a90d7e1af926c892b1a743f98a52889b1b54970440d8b6a245c47f85d4872336e400881710022225c09f867d0dfa0a6c45c8897027e19f437e82ed05d609d46d384ef10520e421d6c2eb05e235aa18ec4af2931089609f8db8840f05cc8ca4203895e16749b941ff8daa11c2070c58907e604343f5871b0a09035e918801308e64bfc24b867508a61154265921e81330f6c07b88a4810717949c640698132108420781c500d20eac1d68397075e038406b95650106081a0f8c43d0886126c2f685ef0de2197a095c02f23ce1132037c68f0cf101b63ca92d880d702641d683af164a01a6036874d01320eac1d68397075e0cf40ef80e5025601ac0f880e101ae080c0378acd00e601a42b0849715ee124c01384330b7a45542f4406f840601b403580d701c20cf40f880e50e9a026424c849503fe114c2f787150b7a0894037840d27f5080e04c83af075a0eac0ef80e5067a01b4095806b0caa0b543228433062a08ca035c33d03be04ac035841101ca02641d583ad072e0ebc5dd406b8256077c072806d0e9a02641d583ad075e0cf418e8ad900d62acc2d98b290a5a510c2f784430b7a080a559d627094e158218ec099075a0ebc1d5806d0e9a0c740728b29117e54c47fd84348cbf10f424986ad0bdd195659495308b830f8c160843288230f8c161843284470f541a941f180f22b62095c099103e20cc20881df01ca01b43a683ab075a0ebc19e8b290b5604aca9881f10e2a17a485a85ee83e302641d783ad1652035c070806d0e9a0cf417581f11c56088c2f4431d8132035c070875d07560e5c18e93348adf0f9c3f5456d87ce2064219431d88220c72268c8330e010d1e49180c6863b020c112428580064212105c5a71925020e04181ef0416092a103cb190ada0892041c1ef2a020942036c099075a) (ReplayFast.packedGroup 6 0x498469f8d3d0f610de6165848106f1312688b8edf09924072240cc4909022982624c481134a210c0348c4922421ba42fa9122989310fc16589a51086110c62486e90c26297c2fb91191b323b82624d1171b323b7a240c43f059612024d2c43d209e383c1fc81611e3640c412d85550596058403480c712f50b2e21f82cb20b5029693090310aaa01a40529040859741947079397005e15540348011095a4e8481882cb12a6096c9308c490b4a23c4907885723c6134ca2a844b029a17142aa84990926110c22085610eda395a165ca0512f60b2c03a89a4814b10c405250e794c6400e2868a589f4326a428c8a629d7f110421f899b0a3214344b992211319389e0128019003e008ca954e0f82c23c6a2aac1610aaa3c6a63fc493088611043e295b08aab09549cb92eb10b2462cab69397005e0954975885923f6389c00c80230aaa31fc08994a70932124c22184411c1e34fc69e8ebe9c1f15547138e0f04aa4e5c975885711e2126424989231892391c72187b12bf1389e21f8e291c4e09549cb85550932124c221844128fe134c75fc7c52bf1384624c92ce9c1f01a49cb8e110aaa383c0014e1184d21552707c26f07f240726f2c6231335276e27e89da962710f40b08f3f1c2201a47fb8e0f0926053c5898fa125b24dcc27195b0962710f40b08f3f00d23fdc24d8493029a053c6f28fa08aab01a48328255087a10fc589855520061e6c7fb4555a0ca2c4c820825502aa3afc818904107fa0554048885b069e2174913801f056209dc05981810b4a155275fc2550122215446c849b087a10fc9d091c32206433475f805f2b66439c2f9916aa207024442c918b005e112c1fc9102a387007c15c82d1015d440e2e280690022440c2648d3f2385440e24d8443087e38a49929102a387126c22193251dbd2c4e034816120ca10f421f8f3f1e0e3d2c58993a1099239b2589c16120ca01a478390410032008c818843107fa261452180c700ea269c2d28a490b6657c477a81511382152c52280ef0a2e4cd4528416182c241921bcc43d086a40c411a800d16260de44fa4b13843a3a7a1bccdbf20ed05860b08b1320610dae1bc836b06de283a1bcca0306f2294a500ca0114060dc45114a0186d60da4500518589364b5a589c493003202e48c2416180d23f4c0b0939682f314445234161854605e40b086fd0d661c0400c8b132a3a410272ac493003202741d8809a96270a8c034836707fa10c452191c30ca218e43268a4b13da2934528822d9caa24d20b0c01926de210c2568179097a23bc46c80690546437c218904107fa290c4c2849b09260254501816114a61abc1c585c50c86288caec893701ba000452889a70a2211820b0c985012a126c01281611df505e60348fd3045a05e424980192a1d08b61518069208210c41fe8a4e80d308b478d806901823a7c42193972cee4192421c43f20b508b621f905b108640c49cb802f00d202ec001867d20ca37646eb8e9f095a08b412a92610f6257ec5604843817e01a2116cd9925d6210ca3f80f310aa215c39b821511b223c45894069845a01a481893a12719464624d849304de307a116c0692062006400f8079045a4d1a034c493232201a478d41218426044c03d406980d201e621e843f08fa2622034d143131201a44cd864d133101a64c49143272e4e6c03c8979088210fc910898d024218749fc8257055646fc4c2806912fd4fe6284947ea737006400f951b13314e5e21e904ea72310fc21e847aa71b10f4b15537794b254b44d44e579cae1f129b9c443087a11047078e110f894d86287850d137129c65358a712693110421f85190a1a26ac9108a68a6531d142f34145828a54aa986c9c114660dec52940838946020a8f6c30b23d933760278cdca5ff14cc6b152f78a5a10f426f84d91c954bbe387930c90c30a2c43052d7804a0942967c023028e0e940a5435b86b609a4a3149058b36241295bc0e70abd4a3610691b70db54a064128ab2a4df3cfc75f894f219949868208257206148ee221923a81570a24055522588e64bfa90bce5d07f23a6a90ac7850e7a20343e451fd86820b548fa51f38fe61dec8a04abf8c4a2afa1d7c3af10520ce41618046a3cf076c96651a5a34a145428c8c64a3af28844008a1ea39f203c8d3519b8c6653d28ccc10107e6160c0d09195a3664e7a8c7c1050202164a8b4c73505ea507c9cd515ba52e50e28aac82f23dd44feaad8940a263475c45950bf87724e5a849c1d1259940061e784069ffb0ce41d5842a9ff7473c3544db78e7e36da42fc85f01213e46aa68f6b82ae385e43288b680af015c2384187825e061a6e7d39101650ca619495588a7304bc29c40979b9e0f9c40e82d91de2025c1cc83b10d921b44b1f8e169b371ce46cd4dcf87ce0b6440e86c9012e0ec477887e90d3e1e343c782d9103a373a7b4c2690df93d8e1a287729e070d146c046c983b6453a34fc023003203a229cc0f7030d025e16c83e7103a1b243c7878523d2313c0e4853903c2025c34f855e812f1e3c368809724dd373e24f869f8d3e1bf2364c2d9103a0f9c8f48c4f03b6371c3f481c90a721b241f3881d1de2373c1294097812e1a7c95f45398f2246cc49c87e9250214e40119215012e1a7c13a4ef186720eac21648a18e6a0e344504eef8c8611ea106c6db041a1b7a725d3c31ff9))) (q (ReplayFast.packedGroup 6 0xd0c28889a2937f0f9c8fa842d034607641b38187137d2566937816113f227f4088867d0936124c31b8641068a27dc35789f50b6a1cc42e7890912b248341b3839913d61dfc3d353518a1229129a3c7ff14914cc64008803150d4b5e4dc8801134d4b3e2e793d1122549be088800ca4c71424523520d893600948e1c047052e10b28c8c2690859379600f8dd7815e0724059461189360094134824c852f0f84129411182c2110c21f861d052e375c6f286110d3a470c8c881110c4a297c8e989eea387110c21e843f1532283430991d30d9e27ec50f82a5204504466eb86110d3a05cc14b861d02c2110c21f91910c4a04443af87b12386475e3668612a387124c21e801913ee282411a836b00ee0272088c17300d2475c3fd91c3241a27dc088950d0dfd04461a08110a41b110c21f87610c2e1ec48c4c3092311475e221843f153a474c4ff51c3888610fc52691d313d9464634b817300d2110c21f8a8d0ec2184c30b86cd0f620c2418a8a95085a1fec52546119bca375c14b861d02c201a4221843d087e464410991c30c26185c36786cd23ae0e2c23f86110c4a2a4c3f98a948c230c541848069087a009400c801f154e2aa43fb87f514a22a1c21981e10c21475e24d8025087e187422182971bae37948c891c30c261b3c34c824ca38710f421f8a990c4a2a347778a5ea32337946eb82970c3a058403491911532312454d89f70fe61ffc1a08a9d150647d40f08992a323110c21f8613088610fc8e986cd13f627f43f989fe9bcb1874221843f1bca185c18491c6a2fb27f43fb89fe9bcb187449b875d1bae05cc14b843d145245f434e873d0f6228249408de5149945f630e829700d22a6c8be8a9d0fee460c526517d852e2a6c6eb861d0936124c8be8a4d1b6e1abc04b8992a2fb01a4220843f10062a0c8bc9585136a29b42858a7722a315fc27e512383be03a26ebc61d052e110c21f8a970c2e0c246eb91229bb3376454f4297852e187424d8493281645428b5c62113f1454614b9123953e1d9c03451038ebe1e1496c501d94a2187c525468f864a1a3a72bc68122fa5432727c49b09261ec413486ae852f058430e8e4f046a0a5c72b8e5100ee264430f899aa033126c8fe834108221b8a728ce5114b9395e8bd8e4f852e187421e843f1cad37961be9032852f187414b8ff71bca0a5c30e8ff7088610f400c8023087e17b43a6874b1c9e34fc23f8ee180ea03ba727c0690ece27ea69fc62314c52b2e21e843f00ee11fa1b5cbc51e190a5e0b0836b0c3a10f422185ed0e961d3434c849b004a0064011824d052e4544077438b94c629943f98a6686d718740b086fe859710f421f8df50bee383215fd1d7142905860128e4f057e40647278ee10d2e1a6421f8161088634fc30982cb00d210f47fb8acb1a7a4074854836b22060e2c5018801141d0e2e2218441071628fc529837d0ff628bc8918aaa8717110c220838b070a1fcc5118a3314aa448e3a691aea207440c506501d9af6407431191029a7b34f44fe5103954e0e145284de59bca25e2565c0251595407621e843f214617dc85650199c9e3b8434b843f02c2110c69f8613004a40649984ff7888610f47fb501980d2110c21e82c318923fde39f85ec9dc310fc0b084431a7e184c21e800d1dc211ec52f42bf857e4cc2770c49b09263b8413286ae9dc30584727849b087a009421f869d049a0afc72bce5708f6297272bc43d087e188423d89ee9ca3187c5314e4f82c209947984e0f953e2a5c6ecc62313f1375e24d849323621dc439f86a69a7f0584374843d087e11ec53042cb82c201a424d843d0596381c69f8e0d0dd238ca69fc43d087e37d43af875d0ec217dc54c8a9d0ff6293420e85f48597058424d8025059634fc15f920c9893312454d4d3f84de126c24982cb02e61ec4357843d088617b439f843f0dd2184c23d8d3e9af72834504862313cd34fe4f78a6314be188c0064d3d93da20044fd4c49953220045264c1f9486298c4008a6485970a8c21e83792321058603486f302c20b2c5c291908597126c249826f0d5a1d743af82cb154a2a7c3fd8a4e85970e7416541618de601a424d8499087a058418683190eba1d7c7198e0d154a2a7c3e687f90ff6380c5428a4f24c607342174b13859a26624d2caa1153e2004527484390862a120b0c6f30936124c0b08e4890872a843ff8a9e8aab16549044161887a0a8c1bc81608a9f2a943fd8a9e8903289c3fe8a3086f304546bd416182c20b2e24d802504ca09420b0c6f3092611043c591d10179029655287f7154101a621e8161014a3cfc16580691fee10fc240904102aa0de2240c43d014a0b2c0b0843f16260de693790d6814b0b2c4d280a5108601a462440a59c1e00bc1bc82cb0aaa0584034849b09021bcc06380a51312190c49644819c1e00bc2aa849b09261aac2e293511c1e120424d855509261ab4017808f1bae37643d89260890300949554379859605841bc8e6d1eba210c6cc8f5486f300bc240903106f20034052854f0e010296034884324c202949f6900c8a9f0b2c0b9802f108615542a78ac11d3e1ec43908e468a9f00bc2e2844b11ae214c2a78e9e86f312044d2855500d2126c24983792032393c7289121183e02921bcc2cb090240c401788430aaa126c24983790d561ab42e2844b11ae3eac42992eb0a9e) (q (ReplayFast.packedGroup 6 0x174c39cc49b004a1a8e13482508d231a443518a8b0fe62a22351c7f90ffe2aaa348caa715521fd45434391803e07841c8465b872e094229cc9dd139228dc29c89b28ba70d840b0849b004a174c19c91c28ba7174c2ef82f70c861a642e785bd00d2126c221802508824cc22e9c2f70dca110c21f816106c2462430d85bd0a9e084c32d849b086205cc0128019003e008c2e9825307c210b4185830d0686192470991e901d1192621e843f08f9174e2e7849b09261abc12a93f9114609dc21e843f2086411415892691299173e17b81730932124c21e8daf0d2116f617b817315d20d841a2802502c2126c8e182f706c236dc24d84930d5e12641d88d0c864719344c442f786c2126c24982f70d4e177c7b1849b09260bdc35385df0d5a0d840b084410b7a174c19191d106324642191c0691086173c21882ff03be0c8a2e9c67d087a27522e7c49b09261ab41cc83b1075601a442184990032008c3ca83e7224610ca2dec49b09261ab41b081610032008c1a1833906460ec4074432380d2210c00c802323d603a217bc36102c2124c21e801905ee0c8c18683050f62282c218836b092b02840ea809c86470d849fc854f02c210f450582a5143a36b46d787b1008d0bde1b08161093600941d982f7068a470a17bc16106c20ecc8c4854f04261a8c088867d088610fc32b84950c364f841f180471de20c8c51582f7151d12562a782130d4650241b083b302c2126c249844307ce1924216436186c209a41b093f91146153c088816100d210f450182a5142a293c0b984951c0e1ec45608a531fee29443f990bf14a912565278173093610f40128251092a36bc727436189260d8421e81611146280c937836b149e01a424d802504a212543578bcd1df5125622184410c821a5c2ef8a5114a646bc2de43618ba61ce4a5d8361114601a45298a510ffe2924394854f066a1d544ac8a4b092a2694088867d047a45f41f886d1146629343f6937305ce07ec2da857f13ae173c52383d7121203f41814361914601a439c8a530ba652ec52887ff1492125424d8025003e094c49c91b306c2160c916517d888610fc36791348e73228c8be45d39146153c088867d14460c9ca1a86a314960bde39c85d31226211c17b54359146288c4518a530a9e0c9c13593f9022219f424d8493087a10fc4ac8a4b0d4e003482190331e1a174c3728375071a244c82690451466253c440823d044209e450a4959914601a4221843d0d32269439f89590bd94fee0978f8ca7f310f40b09022a6634fe41c549599486256432389a49bbf25649984ddd887a408a451c43d02c2228c81149598c86190460f48a380d210f42028fc51bbe153c155895900d2228c0528ddd272e19349fd541fa83e2aac3fe8a88a83f200c3fb8a8aa7f729943fb8a669147377c4ac83f500d2126c24988a30d4e4cc64d2864714c1228e4ac8ddf0a9e1b944518641158201a41ff843d04d240ca451c069080a0ffc15483f5088610fc15f91371b8e552c62487790f2215940fd938b11464cc4400938d0afe266c51e89e114f6075c07e8187139d228e553899d147e2a240eb81cb03ba27444f188a313754e2e4018805154d377e034854f055225641fa81611bbe4e2c15f90bf13494e6e9988aa7100a2a229c5d179126e5614967c019004603ba85fc6d10dfd377e034854f0556256400c80231bba4e5c49b958522f203ba6eec7fb273628424acc959087a36b46d787b092b30584034843d12b240cc0b080690936124c221843d07fe377c5ee4c398a1229d24accddd07fe37a22a7cc390a9e1d7424d849308864564324c30517b9153e4ac8c390c9249bc088867d00d2126c2498443087e153c9fd943b226e0fc43558657271608f485f92cf100a2a142bf8a790a12152453752cf95222a6451e8a2d0b6a0c941b48739259d4fee034926f12b2153c9fd941f13f6194453154298616554aa0fc7fb13fe194453353fb8936124c355939b153d153e4ac8c3900d21a5c2a78c390d4649bc2ef849b0886009422093f9a35e09424acc95924de27b45278651148545f634e8a4e98732564937806922fa30e44d28651183d4e5e55487f7154d45f64ac926f00d234f44fc864d13dd19264ac926f0c9227b424d8025049a094c308917d0d3a27e28bec06922fa24e44fc86e506c12ba63ae849b0926110c5ee4649a4de126c2218ae9272e1d74327864926494e5e308849b004a094c126895924de01a49cb849512720d843728a4e892b294452a8495149d4e5e937849b004a0934034939727362aa454f87f70d3a2a9a9cdc8010ff62aac34e8aa4a72f184424d802504a624e41b086e50dba18fc530538d80d24cc440087f716f22aa29b9c06914a629443f987ff14aa2de45244c398936124c32786490d4d27c64f5907b080a3f824f5c3ff08023f524acc161093600944ac8341238649bc4ac89eb04d2126c24986ad0c8a2b024f5c9590682058424d80251872279e21689a3873a0ecc128495982c210f44ac89a313f205cc6d787b12419275609f8df893472564937816100d20c341828307068a1ec44fd8431134627e24dfc07b08f9268e249843d00321b9434e91cf13ce27fc1b587f9013a07844f94959a4de058403489fd13f21b944ac89fb0fe61ffc4ff89f307ce1fa43f68b790ef21e442b2857f13aa27ac4f880fd137e) (ReplayFast.packedGroup 6 0x46bc51f836915d227141e04b1389020edc16d80690aa22c4c606ca85179b201454f4b1380d20edc24082db0aa225a43af8557088611040b987c5162620145168969092610f4819840106d23f1451e941b12712c4e5358a870a2e14244d9952d14e925a64b48a8b0ff62a1a4b4c8050ffa2aa24accaa50ffa2a12240c95905b615441db811100d210f46d6873d0eba110c21e84410f8a4b6490a878b090240cc1b48a370ffa29024accb1314ca28045504807876e0b6c0888069100e110c21e855112b25ab454088051521256622184410eba25a454087fd151e256454a4807876e01a44038a9310022a3c5488a1d94ba280621e843f0c9a11ea403c069087a044421a809d1bbd0ede04e8b1314a610f450e8173088611041db8daf0f890ede04e82db1626294c2ab8a450aa229241db843d013a2c4c52982db0aa229245e69033143a044424d80250e7a1f243c58a331402094c15c880704e92f3604e811100d21d24a5d87c914a21e143fc8a54974f1e7c0be90329627044421e904b00d21e7c16d817d15d310f481943b78a2629421d0c3b70741287604e8a4e9423110421f915093d727ac1264a0f8e9a17ba4f5c49b004a371c3c8825093a30ae445049c7803e02b405786d116f10e9624d802507492716034809d134a044424d8025133a0e9604a82d104ea1bf41d2933e93434e2c54489a5076e26844e281d7133926862028401134240824e2c43d1fc227ac4d0c2d1133925a6221843d0e7e17ba408c43d20950b6e04e89c100d2007c45182db139e20143fd89c913a62734a1d881101650b6e04e89c111460444034844308821d7416d89c90ffa27344e9895982e61f1490a42db813a270445191f7134215244e284990926110421f82db0616123428589c6914701a424c84930032008c4e885611002273c1208e988cf7142c53c4163953e2a943f98aa0813b058c0b8809d133219ec0b180190046076c07493650f630ce417f467b82c6027433d849b004a37243d881630032007c01180e903b6071405647b18936009432d467b87560ec41d985c180d2006401180e901e2077c120884282c7126c01285c1049a02740b182c1133117060b1809d1625125624d802513450a5e24d83e30cf5099e0128eac82c70064011843102c654941d5839904ce38d421942678936009461b4163893600940b1843307c609320b1c43106720d0c24d80250032008c1158250813b126c24980250032058c14b809d05b210c46268163052e027416c826708610a5e0b180190046173c24a841106860ce414b952501d10a5e0b1849508220ce41a18111052e173c21880690f6228342e08a0f0fe62844450c6d10df9170600c8023114112560b18111052e173c2188019003e008c05780b307ca10cc3648339092a1ec450685c1141e22861da80e88b8301a43ff87f3140e28442c185b2892b126c012839904a50e4616785c0852f058c24d8025068a104414b82cf04990a5e0b183450822126c01282970865027624980191caa0274167843082c7058c1c88345059e48341cc849b004a094c088829d0df9058e24d80250b8204440b183910c9a125401283450936011c1264495892a107450287b1887a153a340c74701e10e463408495022201a421e8de507220b0c1f1854f141a281c3fc87b10da228423d8c7f90ffe28448e78a0e8e73126cad044958926006424a46818e720064011868103aa076caaa80e88d030b3c0888681003242f413a47398d020b3c12a8163022201a424d8493004a006437e87390d22025c3688275013605744b44739887a412c2498019003e10fc0f08ad103b2026ca8d899d0f3e428c795903727de3aa2340c2cf0346044403483ab07620e641d986fd0d0207840e6899b12ea26744c0897f12ee0cac09788a08d030e641d9849b004a1a4430ac6d104a51846074834323e9174e2c191b28a9f3474786416382c6153c2e7c2cf093600942e0c2c3049916f6221843f23ad153e088870102c72664088843d087e058c2a78c4f0b7a17040608c0c8b83110c21f81630a9e0b348c48617022210f42de8a9723d227340118499189e07240a3849b004a2e9c2e08681052e4b1a2e0d16b1bb22a3c39f8ab28b7b0b34380454f8222153c16c87008a9f126c012949702c60444249843d003247a450580a121563c7c842825d20f5058e24d80251cc6058a169ca8f0d062a820b1c00d02220064011816305b20b4c17b839d126e2acc3a080f0873b185454742f7887a10d20b1c2f702c6003424d8025073a153c2de85c1049916f6221843f06120d0430b8e0e8a9f0444380439d926e0d148d883c707c210ca1b0c0690936009412682510b821b441ce83450d210bde08882cd00460ecc1d58019237a2a84074806922f21b2454f83e70fe62a920b1c019004607540ed91ff0032126c01280230cb603a20b0c43d1fe23814703814f1f36058c63f84e325b104460b0811106c20bdc2de83e30a9e1b242e785d308660ce434f839b0e71174e21e8e051c0e1ec424c849303aa07842af45cf82c20d842de83e30a9e1b2400c8023008e47a419c80e88a9f0bdc2a782130b9d16f61b081610b7a37941b045cf887a006400f843f2c2e58aa2dec61108610bde2e985cf0b7a0bdc0b9836102c201a4221844111460e641f08ac10bbe46bc348839108660c341ae91d09147)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x47544f7406780d220041fa801f139e26944e281c100ce28f43c88dc70165019e0e0806907ea20043bf836f05064b5c033832501ba28b2033c06904fe4e6c173834d07ea27141d189e107a22694033954b0afe29ec07e827d141a0ae41a988b310f206242028f69204109f624d802504aa0942033c27f2736074c4f083d107ea2694221843f057e266c0338a0d054e088c45a888b04fa07d40fe861b189109fe9cd81d313c20f444e283f5134a1acc36686d118920afc0fe899b00ce28341538223110e09fa033c2d1012a019a141c36f0efe0b9c1fa806910024e6c4e283a3038227841e889a5065e06ac07b839510f2062436686d1189207f415f418983ea01a4221843f0c3631240fe82bf2a9615940c4828306a50e8e03489a5088610fc3ac875b189229ec366861b0afe0c543f6439580d220040e089e106de0f4445991aa838301a44e2939b07ea26941f9938d0b0633643688c49057e0fcc2c180691002174c51e938d0da231f421f80e119b233ec53d81c1233201a440081fd06de0b9c4dc832f01f20e5216dc06910020fd400c8023029a0e1c1d289a52736271458982db01d226e40758ba7035a28f41e683b713c20fcc2c18cd907450b6e0a68069074a4e6c4e28b13070e200421f816113c2069c1dd83d101ca577451682db14f60c94aac8a3d01fa22648d988670aca06221ddc1a7070e053400c802301e22e9c51e83cd076f04bc7c843a5829a006401183a504824cd407843a5829a00640118e98874731243ac814d00d24e6c4e28b1307ea26941c388010886110427191af147a0b9c1e682db01ca26e419781ad1f2204bc4f0938d099e1b4453d82bf01f207f41cac879116646b216dc387029a00640118a2d01d20c94aac8899115e2eac4f0816187e6071c659415787e655f2088c50b14b102764ac8a4e8137027404d82db029a006401180f1048203a2050caa110062a1204ed33501370b6c04e811100d210f430a83a30142055c04d83b7134a2a9c8258161074a2a443418a0d237a266a0b0d39b147a0db4011814d0932052421e843f078626848518b9d0b0629ec276903881370f040ab80691002028430a809d087a10fc4d285bd1892026c30f8a931dde307a04dc15705b60e8c51f836d0c2a01a404e89a52736026c011814d0932052421e8f9b1e7242a4097816113c6072c4ce41578142008c16d814d09320e8c0a48615013a04440348443087a10fc5288a330eaa0b9c1dd89a514a64c3482585bd0e521e643ff8c491492055c4eb937307e603842c186b30da2291c3f582bf0e1607f42f38a4b203a16d449090c721b2245c2788394877702741e08a508143027424080a114a201a452a87f314a60fb416d814d0032008ca7f40a180d202742408a5114aa1fcc1dd8a5281370b6c0a681110926006405091bd0135120603482db0746185421e89c509021fec5208aa506da05cc340876721511a06221843d08821f145da87611c0e2a5430f8a9c890301a44e2809d07da0b6c0a68019004612021d1c2db029a027408880690032008c1d183ed100e1a044e2480780d202741d183ed05b6053408880190046294452a87f314a61a0640394fe87db25a449343a3813a01a42218441235e0e8c1f6939b14a24d1c52943ed85b6053408880190046201c34043a385b6053400c8023162624e41f683a329fd0fb616d814d162624e424d80250f220fb43f48db30c2a027408880690e02269230ac09d00d2007c1db89d114a2294c3f987ff14aa29244f882db029a02744e88069076e294c52887ff14921fcc52a8b13022210f44d2904b0f321e7c24d802502ae275c30a937282af28cc0a68499092610f409783551f1a22dc1e1856110ca055c0d280e5134d274603483b72736271400f89d113e30fb43c885d3245a1fa24e8c9d1076e0b6c0a6809d078627c24e8c2db029a01a41db939b138a2c4c04e89a502222e9c4f883c513a227145d3913293e30b6c0a68069076e4e6c4e28b13013a269421e801f13422de437686d129d627c24d0c43d179a200451e89a113c12f3621e8a3f1342278a5d3c443088224e417e91ae9627126401181490ba6051a4e2d39710021fec55543b7876e0f064e283bb8222201c16d809d00d20bac3a491030046053424d802500320f0452a87f91492152407583bb25e92ba60ee898487830bac3a491030046053400c89690a9203ac19e83c0938b0b6c0a6809d00d20064011843f01e203a43a395dd0a9227144028969150a27ae3af878502e64b624e2ca470a1a29224d0c36d27f50ede16d814d013a01a400c802314a20edc240c54901e201a416d809d14a20edc2a48111100e053400c8023090203aa403c7490f160e8c3e44481867a1d241e0c2ff093600941ddc3b904a10ede0a68019004625a4543875f0f0a2f340b992d90e8e1d2407843a5888610f4ae143a18c82179a16dc2db07820e840be94ba87430f041db82db013a0444034849b004a0e8440087fb074a26944d089eb15550e960348551077612021d0c3c1076e0b6c088806907420e942a884818e9247044b443a1893600941d043a580d2044421e809d134a0edc9cd82db093600944cd81d7074a27c4162824c87830b6c0888069087a1204589904b07822e9c55343c18902201c2e28b1305b601a41db939b0a961d4404e8443088220043fd8a2f1556) (ReplayFast.packedGroup 6 0x1ac3ff80671492011c52a80e30346126c01281c703a62c4c0b189391b664f3a071c06900d61ffc023806701c6295452481f9236615fc523851115d2269a0fcc06900d61ffc03380e3149207e40e5898483f3019c071806900d61ffc52481c58346058c0eb898482c7019c4eb8a330efe27049868355025e3daa071c06900d61ffc0d180470932009400c801f0046058c0a681870d22210ca9583e7012e07243648a0713ba051c4d9838f013228dc173877f07ae2eac29c88b30aca038ca328cd90da22a0c0fe8a18830f01a43ff8163029a068c24c8023039a07840ef8147133225dc4cf8973030e02644c0418781ee0f9c4cc82e70efe0dec1eb8355030e22cc2b280e328ca3364368899303fa25f20b1c16303b207844ba4163804a006400f802313920754a954099813224e20a4c3e106720e5c216406b808e019c24d802514a22aa41f3806b06720524778865b085905260338a5100d20a9c0a4884280d7019c528806b038a0a9c03385c114a101ae516806714a201ac1c681f880d7019c5288a2d029201ac0b18329137107e64e781c583aa266a0b1c0691086019c528804715520f9c0d18343038a074421689e1139e026451e83d7076d026624d8025013101ae034806714a2011c554814910860f9c24d8025113222bc03589b9068607140e8842d13c2273c5d58a3d01331e441cc8dc7049901ae089806714a20064011899b03aa03a2023c06700d21f2c023869102c601ac3f98a5104fa02640a4c1e11335026603487f3054e02641f08019004610c4219839b1c69026603487f3145a1dec3ab849b093200940118a3d07b20a9c21891850762273c0a4809913f60d042088252813347b41ba8735064e0ae450f81f9013210cc1f289e101f344c41aa409985ca0c1c1a189b92ab2226404c80f911490ae6193837505ca0f8c8be841115320d0c0fd89b92ab2226445788a506aa03e607c89e114f616040d0427d808e019c034806b0fe629443e581630d22126c012833904fa104413f8252854f0b644cd427f86720f841cb842e84fb0ce403487f3093600940d181cd03be07644f089b9139e03dc13e8a3d07c20e5c1c8842c84fb1dec220843f06f6061c2b2857509fa29ea035c069008e1f2c348806714a62a9c13e827f14e601ac28b89ba80d712640ef806b231e16ca13fc04700ce294c03487cb02c609fc16c899c84ff1f2c034804702c605cc0338a5304fa1d3c0368691067209fc219406d8936126418c83e100d909fe0f0899c84fb011c03487cb02c609f413f8651071509fe03480470f9609fa13ec04700d21f2c13e827fa7220e2a13ec9fd008e2a9c517872f0656019c52980690f96058c21e843f0c3a09f4549838b0c722a6c23e85b500b6514443d887d122a23fc5f789350ba22884359867d05861bf213ec04700d21f2c0b186430715087e18a830905b207060f08432808f01a4050804703820904537933504fa28bc39d91831b42187410f8a6484fb01a402381c1048229bc39980a12306368430e8a61043f194c31e806915421d5c3bd8a2b151e27e454b82e5064e16d410f952d14f213144248899121a0bd43cf85d0843f134c96741c195421fd4542404781421ddc532827d143a02843bb80690fea011c052ca5b0482295a023c0690fea02841a28757088210fc52d91830c3a18dc3278a5f13de07ec99a8a2505ca0c9c0238a59091a54b45ce80f5135227645e583df2295011e19381fb00d21fd452d87310ef6131402388471102142c17a821f13520d9c1518ad0808f16d43ab891b0e0e2fbc17282e7142e289451a82c3072e011a050c067149e2804521406780d2019c3e587f7138a02945008a6480cf0fd40348067155607044d28aa704fe2a4c050861d0c3e16f462440a180ce2aac03481c107ea2a9c198827f1526307c4d2843d087e028436882a7057e246c440847b0ca22fac69e40a180ce2aac03481c127360fd4553833104fe2a4c60f8a1114fa269421e843f279e28fc288850908fa11ec4dd8a7300b618e432880e5189234f40508a2e854f269435986d10d9a0afc62481fd124109fe03483f5038209fc60f42838c5e16f213fc1c100d20fd44d2843d087e3bba0e0c0670382299432393908383019c0e08aa08483006401182411b02152c90141c180ce07043268a648383019c55581c1153629943298a930cf227f20e0c6370b79055e3269584814318840fd83691b35019e034880305b6019c0ab81c1283e02846e3870b23de0a0a0e0c15705b6019c13f81c1054e28048be8a671422371c38587790f2256a48f789ef14ae29744d48a59146a297c19681fb0e6603e43ad84c505ce0f3472042a7838201a4221843f014a29bc5478a11226e1ccc5308a79152e194c3ad84c522d616d499a8a2b05ca1a3c44c889f109224243cc85d0838301a439f95a904fa029453789b7142219ea0abc2db00ce01a40e082a704fe0ae40ab80a51402299a0abc49b087e28442e98b7902ae1de41ca8353237209f436e4395a722280431e957e86a71acc53089ef14ae297452c8a350d9a1ccc26282e70bf2297a15cc65314ce055c38591ef14c10a9e034880305710a0e15382828573507c050917b05720a0e141827d15010ae603480a1054f193452d428393e616f433c8a8284ff152c451427d8c823fda0e0c01f01650626221843f14be)) (q (ReplayFast.packedGroup 6 0x27d21ebd201008d0f5624d84931aad0f0615389788777077c8a743a587620e921dbc02f27510e9624d84930d5a0bda1d1caa114560e04527439b8e7e006400f807f00f6191c2f8420d8936006400f8023087e083470a86da86b701ac3f88443087e28ac54f91bf0c3a474c1ad4395888610f450743918886110417585288717370c78b43858eba1d7c41b4379828e29e21b0ca9f06b72a5c30f8a8e854f0a9c4cc4205840a18fc30b435394c6144452c422b94e208ac28b8515150d08ae4d9822b13710b1e1a989ad058e26aa1a9c353058e143c535435394ea1454534434b905e207419bc32905b70cdc16d8a750a3229ea19bc9b3137214344d643298932110421f84fd091a04342c742e5888210fc086850485b714442878a86858f142c28389b2854f0a9c8a142bf9ca2297a15cc6b928950ad60128019003e008c14142a78ca22622141cebf2a55019e033806b14a5011e0358047155509fe464840684fb0b4c5054267879a0dbc2034241810e2c3a036c3e700d908ae2899348843f19c41ad421182ee35b20fcc5ab17cd078e16c891083b30e1464141d3896619a20e8c833043d071e017844a830b1fd40c241c581860de20d2c73d2501061e2668bf280d71e5c0354179802e4c820b1c12503c5058629795ea81fb125c93a40f5894e41ca070c4a720e1003e0d1800e814312dc292409988765a2a040c99d00d7028403480e10102210c03582d901e901ae04c806901c202044218691014201ac24d8025086203f41b093cf04a103f603480e1010203d60128019003e008c4cd87ff2a550266050806901c2020434883e7108601ac00c8023059e54947788610810303f4050806b01320d0c2088081087e21a400f8025087a11ec31c821108fa01d42d98441244205cc023899f0ebe0f9c2c18b970641026607e80a100d6011c00c802301ea058c218809904fe08aa04cc04700d6028404c80f5137a03f40b1918508620604a9283991c22274c0b08a4081eb02640c0808101fa02840358179086203d4a928097073238444b9898102c225d207ac0a101fa03d439c4179a3fa10f400c801f087e069204cc08101fa0284035843d0032007c21f809902f247f40c381a585b226fa0c3cb13086203d41cd913282f30264035804713ca066c2d9409981fa0384050806b008e026455489bd13ca0f940b191ed034216042888a7e82c70b644cf409981fa028404c80f5226505860d2812f1ec103f6040843d087e11f407e89b7010201d44cc40fd81fa011c5528a112cc1051e28889b681fb038454f40f989360094071c2cd0499020653080e1014201ac034808123fa0e2a040c0e1014201ac04080e313de0a0c5318a5f066a34fc4c482d9012e47d421880f5140a0ce41b38a1722d2289207ac49b004a371c3c88251012e271a071c0e1071601a2040c04714ce03d400c801f014201ac07183430102026c4c48097018e2b0483740f58b9e0282070c0a100d6011c1a280e11402299c071d1f505b22622070c0a1068a01ac02380e1085e0f9c55240e181420d140358047093600943b9870b154a0f9c2b68db317610286050806900ce01ac52887ff149216cc033806914a21ffc52480e114460cac172804714aa15fc2c18a4713ae03d4519877f06ea038c28889a681eb03f40338a510eaa01a44d2804714aa110c2208791235e4f3c6e386b30d9a0afc62483db03fa0c0c48c94490a12292c3a58a4481c7019c0238a5500d229443ff8a490afe291c2c180e301be4d42071c06713ae29440708a2306561cd407c89c081c3011c0338a5500d2110c220933514a21ffc52480e31382051c8d780e1148e03d42c189d702c606944d380e526a103d603384410886011c52a8147235e28cc173806b266a294439480690ffe2924071930d0ebe0bac96c877916261d544d2809b02f2275c9b983f302c21acc36886cd0342269c15f8c4901ea0cdc1ea81fd115a46044ad82a30f4e19f400141798882110c023806714aa051c8d7933514a201a43ff8a4901c6270424c84930302058c0d289a701ca1582070c4410886011c0338a55028e46bc99a8a5100d21ffc52480e3138210fc2bf80e1225a275c0b181a5134d051e033933514a201a43ff8a4901c61264249874f0ac1038e033804714aa039c5228a511422498a035c06700d6038c0a38a49149e05e41a58a430c9a471a0bcca4f134e05e428a8a4482f3055c521414781c6019c0358241008e29545088a4715d2291428589a681c701ac07181d90482008c00c81df01d5038e03580470932110421f80e3062e0c3c1f383e507c201b42078a8b148227942c787430a0a28c453f83752389038e071806b068a10b40a3817900d60e6407180470936009412982690eee2284533417989361264249802504a20e6c2af414781c601ac1a2842d093600940a382510736126c012865b0b81051e071806b068a10b41d88ef10b81038e02385cf154a104c035834501c61ac45d840e38936099c15a8d15008e173c552841d00d6126421e80250032007c011843f127246cc9e7818d06923ab40a382cd058e074403d8a610c7a11fa035c06901c605e40e2806b0ffe011c0c38e26838b0b640f0884282f3038c034806b0ffe019c00f8a4902f24dcc0e5924e82f3019c03580690ffe29240e389a7038a011c0338a55236615fc0bc41c780d2) (q (ReplayFast.packedGroup 6 0x29400c802307be14a43ae80e901021eac99a45298a1e02941ef833781ba0cda292c43d087e11fc37b80028a0b141403c450f8046154405283df0032152407545058ca22b2a15ac443087a0ad2278c30d27bd133e52882ab13f5125603c843d087e11ec23e80770cad12063ae873d25b110be221843d2d5910b651189e90552284a1dec079077a44ba203c01900460d5e1ef80e881bb029421f835701ba0c4c18291e507be54a42a482da87bf01e41d9c43d087e0e6a1abc0a500f210f421f8357073701d423e435780461d7c3c28081003203ba1a0c4990fb6162a15bc2b704a50c8e419834a859f0c6418787c280db0c3c03642c1864620f403442bd864e366a15dc4990652162a0e0c0790382019a040c44308820202153c2bd04990a5e3948331160a1da20a4c079012e207416c849b004a052412840e782e60a9a052ca6102e6039c0528185052e0a9e40a82bb00cd0a5e052820d841a296a0c2ca4314b6299c0c2820d94c63e8452d843f0a26295caee900283633e8452d41858ffa01a44108a65030a0d9c1c094bb144906163fe8069104229940c2896711922584480877b004a006400f80232282295c1069437035e06c41ab80df13510836196832f13de26a432787e2830b55240c285650ad627641728a5881cf029403c80e701f208341f388130d9229840b982cf2205083607380a514b6299c530882900d21fe4aa88a6281f303e403c40e38582038a07cc2c101f1039e532806b01ce207453040f981f201e2073ca6500d6029452d832921ce20bc53040a594c202944f78189054e298c07387f11066209c40d8a4314ca299c3bd82970c8a069608882b9041a285a073c0a513de0a9c531817300d201ac53280e714861fec53391030e8e0692153c82d22f5044603587f10e52110c21e89611202044452b91930cfa1e82106c079088210fc1069548852f0cc403587f10eca01e4220843f14ba39441618941122a47c45f79549142e08362b284fd014e29642ba89d881cf209c221843f23aa01e416b81e1086240643e386fc814b01e40528a6301ce0a8c106829714ca209c03482a71486078421887c700050a9e3fd82a914ce50ec50b4297814a298c52e8441087e01ac3f888331036557c5218a6712820aa448a91f1142e55248be856514be13f4b3f94e4841b0834532806b1066290c15482ab142e28148be869914be0e543118d9f1449039e0528a63066a009400c801f0046039c1068a6500d620cc40d8a4314ce0a5c1ab854b03490a5e1e9877b00d61fc43948443087a0e1c20388c511862514480876923e61e8c30e8a570cfa464a106c7450419039e0528a6314ba0a5c073854914c9039e19a80250032007c011806b0fe220cc40d955f1486299c4a5939d07a62324512840701ce0e1c1ab4297814a298c0d2ca570223142428b9376814b1654220843f105a02940358a6523ee45644d4830b091a044203cc999034a01e414b898880f30a9c03c4297933210f421f847b0032007c23e951b2a5a0a5a15ac6970c86179a102c443087e0812040c2eb0e921c9203cc999010201a403c882105690a5e4cd898b0a122632106c443087a1a5c2f7408181020a5c4c2820d131d0c8e6068a4e852f01e439e8297131d0b561158a712a5a144c61c42cf8e8e1cf411542c38e56187c3b442978102261403c87fd133227ac4cf420d900a266a0a2c0031e69020614b80790102262c0a28019004a007c01185492a56083416183072419083601280230032007c106807885870a5c03c808113161d1c0a28069085a0c141a2910313361fe44cf4297892a01e2141c30d063210aa0a2c079028a20a44cc4145854601e404d80c305061d1c881899f028a0a5c4c742bb8e7a440a153c54900f10a5e03c8549050702044c540dd8e8e440a040c0250032007c011808101ba54ac4cc80790f0a1d7c221844102e61c9439e8ebe81bb01e40408789131a26640d28509133502064cf899900f2110c21e80810e8a1a5c2f386431311020606e8145131e06944cd8081087a10fc4c889890c4a0a0c4be829717de0f7c4c94297850625f40d2899b0102264403c891b11022afc28b897b12e60b3c1d98ad0850703740d2899b05860f8c1dd851712e506965008988828b01a403c87f91336266419181a481bb01e40128019003e008c4158825028902064bc808101ba2662106c82b104a0a0a06ec07905aa20a44c486510dfd02064bc80790936110c012843f0102475441489a31cad02064bc849b01ba083404086da81bb0a5c06e834100f2126c012881313cd037624d8443087e0b5415d86dd23a6020631f898880ff2a443118a8c80f3267404082a70032007c03c807b00fe016c4cc952d085e0374416882f0736193419f85f10e4e133c85889f31502289c52481fb0c421202267c2a70032007c03c807b00fe266406e864d0fc6262a240c3811b89037606e899a885f26641538019003e01e403f8993081f10f421f83df8c7211ea1e0c43d087e1bc423d40dd81ba0a9c03c80250046006400f952b00f654b4286898c81bb0a9c00c801f00f201eca96808100fe266421e843f10663bbc23d861d07822614040899d066a0a9c00c801f00f201ec4cc898d13220f7c9ce897501ba25fa1efc3870fe21ca43b489431202206c4cf91f30a22262c4b991bf01ca25fa1edc9fb0c3e) (ReplayFast.packedGroup 6 0x1ef421e8de91bd61f0a0c2c0a5008e0f0404d414b84aa0294023809b01ce0f04088c61d1e61039e30e82f6814b2984023809b05760294417814a814b2984221843f01ce4754052861d057e044434b82508223039c5308213014a1874221843f23aa0afc53182bb14ce0624023809b0fe229943bd820d1066069452140e781ce029430e8a61008e026c3f8843f13de298c69f862514be29748be85bd29ea285c53386b30dce0f741288a650ef60444a1e40e794c2011c04d882f01ce052e41681848293055412e8090814b06c40a580a5008e10f4220843f09fa05240ed8441087e13f452c8a61008e026c21e86f70dd6242c25e88ef038213b483e4149814a2984023809b0b4a296c413882d103605220e0c047087a298404d86f1209625b43f884370382209c416881b106629945318a6714861ca42b883d307fa51dc5b8414b8362011c21e814a85830aa452841499066011c04d87f102910aee53080470576026a0d8ca61008e026c0d882bb902a206c10641b18aca2984023809b0fe20aec413882d106605265338a6514c6290c033c72900cd02960528149008e026c2d78a6100f21264220843f057620540d892212969052e8678441087e13f40a541dbacfe431a0a5c047087a10fcb3f90c2829302945308047013601e40a484e7029620b40ee83531351052e0a581488383165c52d414b89ce2984023809b14b6439c41780e70309052621f84412ce5051e023809b087a1bdc37790e081f3011c04d843d21061bac84340a5808e10f421f8feb1fe2029407c8fef05ca59fa07cc047013616ac052804714c2026c21f849908820674246858b14b6205487340a5808e10f4530809b0de2412c3758ff50cc610fc7f584b51fda126400f80b304ee029407c858f0f96591a07cc0470b56026a052c43714c2011c04d843d0dd63fd47f686f12096198c4b6843f1fd612d407c88ab003e02cc13b80a5028e578c26140f9803e298421e804701361bac7fa8fed0de2412c0598277087e3fac25a849911e2548425f859501f1051e21e80471fde110421f85710ae6276a07cc43d008e3fbc00f8a6101361bac7fa8fed0de2412c33180b304ee10fc7f584b5086e03e44b784c313ba23c447b88ab126215cc85d40f9887a011c7f785971fd9029621e80471fde126401185670a4e15a44f28f612632052a04ec7ab25b101b60a38a9e80d70c9419389ec80d31f6c246831325b1011e0348493093601ac02386a7014a248c3244047887a10fc052804708f5019e198876912ba5522023c069008e019c37b86f1000501ae035806d0c860292036c06b00da0274034804700ce029441f8a9f07be28441bc406d80d601a40238067013a20da035c43d087e11ec052404780da011c03580a503820f7c1a540e38936110c1d5865e80db01a40e080a501f2006401181db06ae124c24d806901f2038c3a586a70382011c035806d106a0f9c03c80250292525c012814900f2075424d8dc900f210fc8f382bd85aa479416d414980f20b341d8912e81c701a407c81c1008e01ac036883507ce1d7c03c84990926110421f855f02fa075406f830525b21f6c27e82da80db070407c806900f2126c24c8493004a1d041a2806d0abe05f40ea80e30855011e03482bd154e2a8403480f90e8201b41a2875d00f205cc16c882f25b2011c21983d70f22025c0ea8149078d0af603481c11512110421f82c114fa488415e42c1838201a42868a88857b14644dd422b888210fc2c484fc83b7126424992b6838303e40348441087e23d405283df03822a9c4dd851114fa284427e85ab008d070607c88f5014a01a421e843f00f211ec23e805b00ee070454f80a5088210fc03585ab09fa01a421e807908f611f402d807703820f7c1bc41c18c3a01e40f082d91066074431c864323da10c4035804715362a4c58c836713fa07ec15e8a2e81f301a416083e7038203e40ed881f077628440358a7d154e14444dd41db838208ac07c82c107ce01e424d80250032008c0ed91e7072e0ecc32d80f0876701e40ed80f909360b041f391e7072e00946e443978032008c7fe83b101e10706160806900f2126c01280e3103201ac539834507ce01e40e086c913761454544433780f2126c24982d9059a1ab2160c43d087e029423d82c1014a01e40f080f907be0cdc1f182cf8032008c07782cf0e050cde0348047058201e419b81e101f20d1c1cb88330e7202544e64397814a0f7c00c8023029a03aa19bc2c100f201a402380a507be20cc0f0849b0926006401186a70d5a177c166806d1ffa03ba160c0a500f20ecc160822a85ab0c2c97342c180d2006401180ef0eba126c24c82eb0e864b643ca839705810b3e00c802324910b0600c80231d610ade220843f05aa29c41158a870a0e488453d4251888610f499440dd949a0db451c409d8c8e0292034c079087a0064011843f014a037428782cf04a201a41f6809d0c9a055c23f89371dc109463dd850f01ba0b3c19b82c1076a14a424d802504a201e424d8025056e0ef21dac2ed0f16120219bc0a507820cdc292407f80fe18943108a98856b1d1415a4337814a143c03c807510420cda167c529076a01e40ea856d054610c4141857f059e0c143e1457f95da15b629483b500f2075406180f908620a0c3e18002860b0c1406182a3085514e608995b48a53)))) (q (q (ReplayFast.packedGroup 6 0x114256845f26c212ea033c0a500f201d4033869e81bf18cc54b406780ce01fe023843d2089019e1ca80a5087a10fc24a847d0ec2019c023843d087e410a033c4ad014a01e403a804500ce165425d88ef11b201b6036845e80cf0bac24c8493056e027495b40458222037c03380a50936124c221843d008a052c35686430e9a17b2022c07f008e026c02286f10019011603f80df00ce011c04d849b0926110c22086a70e9a038c1c8877901ce0f5419c8837235e2a845278a3b06de0112073c0670926126c06f86a701c60e443bc807f06ce0eac022c0df008a011c04d87f1153e2a8414b8a4e81c7124c24d86a70e9a011c04d830d070a038c1ea40df80ce0bac023809b02221ef43e1830d2aa5019e0888067008e1eec04d406781f205340738047013601e421e843f01de0254088807f00ce1bc486890c7296e3ce2033c0f901de044405280190046019c06f854b00f2011c04d843f107e0cdc0ea83b10579044602281c081df0114023843d20960294023809b00f2126c249843d0032008c21f814b0d5a190c23f807503e21d2c077407f80fe039c2f980a50222141434c8d7a82231874052807902223764164814780ee08d207cc4070149020624d84930e8e1d2c353406b887a10fc23d80a4808b029421e843f008a3bbc022867d01ce011c04d87f1153e282c1ca8a2b00d6376421791bf154228ac03c836707460e34166912f139901ae052843d0c9610d2033c3df01dd01160d8843d014a10fc23e8047013601ac37580f900f2011403f843d00ce4084109820d11e2215c0408fd5029202d478f4081817601e2033c0a500f201d4023809b0102011433e80e7087e01740a3866303fa061403382510d861f2c41c822b14a62b0c1fe823084a3011c03c843d126624c442788f7090e50bc05d8fec845719f41154231808e026c21e85b11fd908ae21f80a500f2017403a80b5017608ac5288a03134e285428b823d148a152c986422b808e10f41fe83871fda217c77c4067808e026c03586eb014a01e403a814701ce01140fe81850cc610fc33e805d00fe1d6421e90a31bce40dc2ff820d15864b2c47b88ef244e24c446c951f0d8602d405d8f2b1fc24fb49b48066830b02942828081008e026c35c8185103609dc023809b003e20e416d822b016507f602383230135051e052807900ea01ac023809b0dd61414022843d215a435410688f7244e051c19181fc828f10f40238079090e02ec7fa406b81f202942828079008a01fc33e80e70be6011c21e843f2152420c03590d108fe1bec35981fd19ee0ff405d8ff081f3029421e843f01f24e8423f408180fe039c3cb8081054606c41098ac3028d03e607385f3008e026c03c86f714160b2432b4081808a01fc2f980470136126c21e8231010237a485490ad0dd61b6c3db9102810308c43cb804500fe19f407385f3014a011c04d87f1087e02040d88505101e20a407c81fd00ba4b2c25e83fb07ee23c447b91f9244e1a2434682af0cca24d448a89191282259416187d115510206023809b093610f48688dfd21aa1bac36d87d90dba282c409823d01022c2452742318f2e039c023843d158641120d8c5f3036108b60528acb00f10276023809b0e8e0272022c045008e1efc04d41fd80fe07f416089fa83fb011c04d87f103fa292c11689ec83fb07f4023809b0fe20aa419889f5058637cc490406787a61dec023809b0fe21f4c03389631372045c43c4213808e026c21e90d10dee41fa106c047087a10fca1784bd095a432a035c0470136207403c82d907ea19f424d843d087e431c37d90d121061b8c25682770a8d01161b3807f0be6029403c849b004a011413e800d0cae0b2403b806b06760e7c118820104a501ae023809b0fe20d6c55391bf145d011603f80470136011437b800c808b0294282836700fe039c023809b093610f4012843f008a0034821904520461bac25684bd209a23c42fe91f926fe58cc12682530e620e641cf85d5085a244c03593d0830b27fc1548a54808b01fc07382770eb2011c04d87f1087a10fc00690431b56411481186eb095a413425e85fd0bfe23c447b88ef23f2489c49888d926fe58cc158951f21761cc43bd83d30baa24348f888a50fa60114279846081cf011c03c849b087a009400c825501ce052c0c281c105a60934162854f118e076e023843d2046096481941c1808e20420d8c49501490616073807f04aa052c2f98047087a00340c28657209606c403c82550936009415381c083630964023809b088610f42208dad206636bc3d6418581ce01fc00680a5008e026c28288290dee06c40e084cf0556061452541c1808e37720c2c04701361fc4395955f0b6a06120d8c0e700fe011c04d87f113ea27ec4f6872b0b6a0cc43b48185929224242ea407f8be602941b0807f0a0a0f6a0a5c0470136126c249843d0cfa1abc35589d50dce1bc43e182cb1c0d039e12a80a5008e026c24d849301ce052c073804701361ea405282b504aa10f42208f31174236bc8e8414b87821ab2073c1a501ce052c0fd804701361fc4221843d0bde0e543938a9f2aba252443f8185284209648254185808e026c3f88a9f237e28aa0a5c14b030a069661d80a4830b029403c89f90c962b2a0a5c14b04aa0294023809b0936124c21e81850d5a27e43258e051c0e1f0a0c4c0470136) (q (ReplayFast.packedGroup 6 0x24d44608b9481cf0d144178d8081bf2d941a2882f082102760408097858a2ac2040c71b0e261c6438e80fd167a14c45ae8b8f0102037c5c9855d0abe129c25080dd17161cc40718097013a0a8c3bc87190fe2205441786ef0f4a2e545b48b6512b62dc446486b920022e34196863b1695038e1c6838716c20f2c5b240978e622d7438580971696455432791ef16ca1bec3f88815079e1acc5b88b94812f1cc45ae87790e16025c07187f1102a20bc3d28b6516d2256c196827e81c72d743bc86fd0e021acc31b8b8d0dc624d43c8891716c622c4111409796ba0aa41528b6516aa2ac41a2882f012e1dc437e86370dc5037e0408b8f0f56027406f864d16d9037e49b80ec81bb1c6438583a0813b055c5b64081971e1c6c38987190e3a03f459e8779172203743c2878b0f661ebc3d58b9516c6026c82087fb16ca037c5b18431034643ec0458081013a2d0a06fc2d9156103765c88b8f16ba1c6c38987190e3a03f459e8531172615742af84a70942037c06e88010fe62d945ca8791049e025c55840df97261c2c1b3838d070e2d843d88b6481bb1ca43bc87190f4a255c4a8894523e203745ca944b05721acc5c6863b16965574aaf861d23262e2a06ec951115e1de43c8822316c502963c88b6312b623244ab89450e5220743ec8b650662099c3b482a3127d02760e48ab081370d3459e836d06f615145b295551725020609781591c2e0d5203fc0190412083c0134079901a469a035c01911a2494c3f5406989424bda033c4ad19d1011e9b69026808b0154a1f827715ba11c2012c47525c1008e996909d003f0874814401980320294023809b0936124c21e8441087e007c011882d08f6191c35380450aca13f4012966321910096022804701360064011882d0936205c052843d087e11ec31e86db0b2a10dc01284ed2196430c4b88aa50ae24f32022c04701360064011882d014a10f441883df136e01142a585ab0b623fbc52781ad13990116012804701360064011882d014a0f7c4db850b14dd0096023809b0032008c40b843f088200945ce92a109f9009600c8023008e026c4168a78804700640528047013601ac326876b008a008c012404580321d74023809b088210fc27e80690651009600c875d008e026c21e843f0ed64b641a090432cc6411a011c047087a36b200fc047087a36b400c80a5008e026c411880d06521d7403c843d087e02741cd82c68033029424d8493087a10fc012801f0032008c353863308f5008e00c8025008e026c221843f0dce1bc43094019803e006401280a5008e026c01183c1107d008e01280a5008e026c1e08045014a0f7c4da8a990032007c023809b106e28442888a76803f006401280450312007c526802305d60bb451483691471008e022801f00462a0c012804701361ed424c843d0f86440c3b1925d153a29dc2b58e028047011400f8a99004a011c04d867d087a15244ea8a6d0f861d8c2848a76803f0094023809b0cfa10f43b089d50f850066012804701361eec01280a5008e026c03c849b09260cdc033881d0d4e01fc06e80df0032051c707401980ce124c24d8025008e026c40e86a700fe03741f3875f066e110c00c801f004610fc3098e150fb20c4496c808101f2038c03c40df80ce124c24d8025008e026c40e86a700fe037440f875f0932110c21e843f1c0a037c30987d925b202042ac40e383aa0e9484982ce81bf0094023809b00ce207403f83e7066e011403c844308822a6c51480df06ce0e341ba91e7139628e40ea91af01020b3a06fc0451532011c04d87f1004a019c40e807f14524f544a1889b06562a6c39482f481bb009433e8045014a011c04d87f10886110430e85df0c6646bc54c8a9b145228e43bf837518a5019e05283df004a011c04d806700fe1bc4035407f8672126c24986ad07560f52033c025008e026c00c8023259e01ac37888350a9603a2012c0a500ce103c023843d00ce01e4022843f004a2824168807f20fa41fc2568d79097a3a8447788d908c6000405a93ed1e3d01fe022807f00ce011c04d849909260374419855f008e026c4198079004a2824052809503c60d2a06ec045153201fc54d872900f2019c0128a0905a2029428289f7008e026c3f88a4d0552286c06e823d0da228e437d836f079a187489f955c81bb01145268a9b1532029428289f7066a011c04d87f1087a10fc54e883907a60f7c4da80dd035a0e1c20488c51dde2514aaf8a8c81bb02941ef89b500f22824023843d087e272c04a81d7014e277c0d58fed1fd652dc77c407f80f2019c022802514120b4454c80a50a0a27dc19a804701361fc415a880f1052209c5468a9d1506557c4a588c900fe0ef44e5407f949a0f4c023809b0fe206bc670840b01ba0aa411e8a1a804b011c21e904b02e6026c03c849b088600942208255034a2a34341824d1b5e2a6c16287ad03b5019e02280a500ce081454b406780fe011405280df00fe019c221843f0cae1ce414e913480ff08b417b839d001901b6210883e80cf029421e843f08fa01fc12a804700f210f421f8067012a038c79984ad18ae01fc03c8067012a10fc023843d04aa02940718f33095a01d4022806c81c70534052807900ea011c21e843f0122215442b88d911e250bc07190cb0986011c04d8079087a10fc2d285971fd643140ea965881c7) (ReplayFast.packedGroup 6 0x3c646a58d4705723c4c95984ed2d2623bc00080090086236472e845f26d617f478695d91bda028426b84d526290226044825f0132079c0068335216a169425684bb11de236419880111a5603ba198c01100b655ec6e08330866b12b482385a5097623bc46c88e72af6074c7488ced1ee10cc61018039095205ec270927d04760b242ed921f1c564c8a196c2eb1d210cae330817b281e138493e8b2904aa1a2a04cc0990cfa0ca61318002813302640f342d38cd64c7204cc011001a026422282db09923a6a0b4c1692b15097e25481db8cee0a5a04cc66b0dca38cc0ed408985a60cac0f38329001a097c196839309c242d4737808901310cb693b8e9084bf0cb4a07927d04aa097a196c94d11e247e40218663002236bc17b852d05ea48bc26d84e325090cae0f38329095a079c82685a5097623bc46c832b24ee3a72195d57b060a41aa194c3290cfa0c4a194c67d088a0b8c2648e9c8133503c12a817b0cc612a4256843b2846165425f88f123f20264290922e864f00e49ec4325801a41349b58e9c864705445ec43138bea000a169d3d703ce41d42fa85a50006412c26182d311de3a6c46c957b20d20c1627484c0860322fc9a0848284cf099c818840120410bdeb49904685eb12a414b42ed8b52167c83642eba742408a090c031016a012492f929b04ee0604157812103690b9e491904685cb248c7b842e392464132169c4a5001a11e416994d285b7248c82542d58b4a21da169c0b5214d0b4601e8b14841f0a9410741eb8b8a07aa167c26909b907ae255867122c1049e08f8321024e07aa133c3fd2075083e719915d04f9079e7e3820f03cd08b61328d82840b4c1411641e79f82099c0f3820512a64fb4000969322be3f2a00cc0191a1d0b2e00c8692859300646c742c78032392a162c0191a250b0e00c854c821f006408742c180322eea15fc01922c50af600c846881b3006406c42bb80324d0a15cc019275d0ade00c94dc856b006495742a7803248e2152c0190f0d0a5e00c943284ff00649e1427d8032127a013c019004d099e7e0826703ce08144a9827d285e23c48fc956726fd09f600c894d27da1284478800123f25a4c809927d0a5a17149c441118222081485a8e7884cf079c10281111cf23f047e7936b12a612b47e8934b001909463b38c5a84630d6414c824e845b00641348c5d0cd6458c14e95ad0d8e55cc1ae81f31c3e1c94371853500d508ae00c866b0092458c14e922d02864a2c70f86dd0dc61b9c1f9858700d5088e3e382139b1609543cd40fd80321b9433584a722c603f4637870d0c0a2dac2e14205840a083e08893a11cf1083600c8af0841357ec9dc41e783ce3bda102c1e71f823bdc1028fc4840f008406695a4840b254c3cd420389be178ca5841fda78a48420f3c1e7230d07c6378931e83cf02d40888e78823b0a4c058924f003a333c33b825300a21bb489581a9023a0b8c3c8819b20ce15ba0f1c67117a1076e00c866b0956458c3728af101fa31bc3028ac9263e505470441c18ec248da0d8c4a9284d06be33586f31d5e38cc30280fc82af008477d41119f8e07040068043035e3bdca158fd127de09540ab811105264ffc33b8ead0362387c37786e31b1a46ca0e0c1111f8e03a47e886ed036346d46bc41af84c604420d2d3a31b9d055e0ab8fc6831312b4aec8ded129a36646bc93fd0b6a1cdc47981fb23f6505c19995b4822304447e0412f8a5a5042088cfc7025e3bdc7e3894d11de23640888157003212847e7957b281e49f47e582550b8a50cc33093f482970ffc159411182223f020a3c2550aa904460c4814b1f8e06240888721028e4d047804111822225340a389831df106267e3801102ae36140c2c8bf02f64b0c93e4159abb237b439b860082af59dc7e2414b80563bda0a3c95327d904be4a993ee822300ac0168ef881fb006433584a71b4e4c9207ccdb12bb103be00c84a5294a4abc298852f1c56487c27240e98bea3f1a073c0bb0e59038e00c916481bf4bf492c40dd92a64baa053c74b0da5029605b8206813b152c2a483c881370ee45d94097a7ee4a72040cb8f0102025c0408b3d01361eac5c9809d06f60e3c0538b62813b1c6c38987190e3a03f404e809b0a621eac2af84a7095203745c88b930e521fc404087790f4a02943ca8f1d014d03765c887ab17261ca43f885310ef20d9c3d280a52485026e04e8b91010214c43bc809b06ce1ecc5c9855f0e52129c37e87010d661b4430e8b950fe61e945b88957060225143b4409b813a2e44040871b0e261c6438e80fd167a14c404d8b930abe129c37e86d1172a1e543f99041071e029e11e8b548137006404e8b9101021c6c38987190e3a1c2c3c2878b172a2d8c04d90411a261fec2a98b65075e03b204ec019014e1ecc3d5878b16c6026c82087af013a1e145ca83d905ce47345a580810e324e1c5c6871b0e261c7459e87790e1640dc37e87010d6619046898b8b0aa624d45ba891712321cdc45889650bf20d543eb84c7098a080a053c0810aba2ac407380df010214c438c809d0aba157c25384a109522ac45c98b3d01c603745c580e7014e2d0c1a3904b0cfe4e1c5c685b50e621d643bc870b136226bc0d383d11b123fb407487f1102a4a84aca8b951fde148c5b884b711564fc2073c0e7014e079a074d1ef0dfa2d2c35986d1065a))) (q (ReplayFast.packedGroup 6 0x51d40f340f98bca177466b40c58b8a071a044c28b27fe083ca00404d817e0132029c3f32775013690d9255288e38e40c5801d10c100260d6804d0112116c00480c51a9a0a8c08a80bf03264c44a038053051e004c174817102c503160d6804d1e2623740d6804d2b7a0222061c4a701f10136026808905460fe4061802f0311030e0068089009a0fe49d082a301863a6c06285f5035e3a72062c00d011201349d083f91d361bcc222845b017e1052026c04d1ad2022402680c5075600349d083a087570134044800d018a169425684bb11e2215c0a481a3002242d4747805f1d3a0a4c6958e4518f209549db8e6e87474e8474b40c5854635a4196404d8746022422d81e7001a116c250804d216a031401593ef1c5e4a3c0a6839b017e0eac9a0906887370534250845b04ba02fc1cd83ab8a5a16b48d493db23ca156a062cd431d2d0136062969311ba00f492a8e9d009a02ac73740c5818a00f4b4943a381120a8c22d81e7065a4fbc1cc82cf20950e6605f839920f10e6e81c80bf07331074a418b9e866f59a499542cf817e4aac144801d015d090619b93b884271384a55404d895a10ec2cb804d0e2212ea044c1ad01123c241cd8089059e116c1119021048205540a98fbd03cd022616781ad04260e6c33e83991cba02240d6839915aa39721ccc00d035a116c00483a307323c621d1c1ad095a12f4477936301763c4c0d683a31e361bc41d2c5b121490e8e47381ad0afa01340c0930710810e6e00182ce872f35847ad839582e234a21c8c04d0f050c963788f7e8427084c19282cf0f36095c12a84ad005e35ac1209563011237b40a685c51d1e3f9c74d4213864a0b3c0068391094e084c3e3879b2ac6095412b85c5228e40fa1c8c4ad005e35ac22282da864b12b4167802f097a526412a8257064a000c256802f1bda134cab185c5048205343b689831d1d0c96167800d095a00bc6b5844529320b6c25e88f711fa37b426995630b8a09040a6825704aa1acc22d82130e0a1db43cb926105724ee481c91c90b3a1f34b2a880903ce0aac05d8adf0ca22c7a167c1ad059e3c2419282cf08b60e441ca90291d1a35a46a181e6872b0e4416788dd1d190e461cd8325859e408a17bc7a9106d0b3e1cb839508b60b3c826942f11e223bc42b88d9064a3a4410f82b926c6412c0f3947502923dc4afb9032843f4134a1788f110ae23bc04381ad095a10ec82382f7009a0004455878329964fb404685211ee2412c1b5814d043d0c96256845b008635a4a2c82f72d06079a167c00d072e0e54167832507220e6c1d0d3411d350e4622d8d6911ba079c9a08d4320d10c96a1788ef11b223dc49888f123f2215c0068087095a10ec12d83910cc635ac902937f2c6622f4000877d0e625a4c636846309d617f42ea890d0a562124a3a8d27074235fa167c00d1ba637541d19075064a4fbc12b82cf207d0e8e1c890b51d39039e14c819101cd0e5e22d8009072a06b478c800d1e1a0e841cb8e5c874300d40248479017625ac6098b1a872f50bc47788d9035a55ec6a18f12872b0e541cb9022873b24b481043979b4600346d2838d1d1a00d423c83a0871b23741c64395872e0e74256845b001a0e541cc904b0cce35ac42f80012d26411c9b195f103ce053c17243a18942114c22a84df0bb6328a1cec00d073242d4250839d073e076c834439f89420e440ed8e96873b12b446e85972d263a6c0008d2c873742d4006439788b600240d6935f072d0e6633e813f01f90e5e2568e5d129a23744778f1311b259c48d443959d2236b41c880fd20950e46256838f805635aa1c6c6771b1a40a21c2c25b10bd0dee365827c86f30964747436d820608421b0c0b7176d0d7633592a3057d078e338953103c50ca62908b10814b129405b80a51f9906b60bd84a9006e4f0422d835d1172079c1c981ad02f612a425683290b4a12ec47788d9156a5624750957b21010d760bd84a9006e4f040d6835d06c222e41b6845b03ce010c254808b095a00244a68d79285623c447785f31eda408c81791f911ce0cac13e82f50a4240a42cf81830af60a74b33436182f612a401b93c106ba22e41b693d7035a421445f845b00b60d821b6c08b08b6366400443618116002430e8482835b05ec045940f04aa0d744a688f7244e23cc8fd88b908b6079c02d82a30012187410e823500c60acc0d6848317510d7645c927708b6022c004861d0652116c8a68e9086534f5c194435b82f600dc63d9187117e138493e818500ea13c407643578f762cc4694417984d619c40bc8bd086ab087447094f886a731c4814433b956a500c0a68255024107ee29b827c811302246bc412191f23eb447b92270241056601695d4811300b425693fd03f60562004c00d03ce16942568089001212ec47788e711b20cec008834b1e1a12846a68f132af6074c72e8ee3006a11e4a69853308a6178c350434b8a5a4bcc7864347a8a60afa19dc00d0992004472e892301fb19ac3728e3301f90c4e10689228013003400481e701120c4c008833a8683559c43b433b9e1a0cec85a8e5c867712846a684ad0b4a12ec47788d911ba516478984e709c249f429685e326460b1a189c67d06263c6219bccef01c50026044800903cd02662998098866b14cc07143318b8a02863388269125902660b5821e801312b421d8f17001a) (q (ReplayFast.packedGroup 6 0x524c16983c1177d0f2e1de8fca80b319f409f935f1ac614bc106815d2c4601247718f13095e3bdcab881830b3e23bc1e588e71e164a0c0be84e725c20164a4d82bb09c60bf40938bb307bb01d46c343db82ba358c1068ab91e1a3dc482384af26be3f140a795710b3e524c478800507b3218cb57422b8cfa04fc11580fd001908ae30e822a87af4e848128f0902ba3db41e99023041a40a49af93d31f810f5659680ac87a719ac55c933c879b3d3c3b38f54845b3dd40a78f10835308b40d443cba93a59121e0c02f2932576412a8c5e877b254c80d43b980660b421dbc5a90b3e43e21dac3312bb10ece08180e283531ba413293ff236606a21d8c5f30c550eae812825720690e8e9a68233061613fa1a5c0471b06171412a83b686271c2495c4301aad613f42978560838b350c07c41798ff62fe20aec4a70389027e255826b02f2057404f4179895605e20e2c533057d06be2d0962c81e703cc151802908b602240d780f2805300a40e241af981606ba079c0f327ae0d2a115c4a70cd608ac14e826918ba0284ad68295056e46dc37141e382ea129c135936f002e078a102c25504ae0c02079c0f326be129c15f85310a5e0c4c00082051b2e364c7648fec840b03cc18983a30756129c15f85330002116c276859b27563e5c6b982048757129c33582970002116c8678e2d04090e8e33e936b13aa03f2189c0f3094e000415f83130a663f2482e91251ee903e601a812302e242bc270927d09fa03e2180d531206d03ce1d180011d2a129c000866b060203cc021800d17ae0a5c425957720b903ce02184a7000219ac33e86b30c3a1b945fb903704ae4bac079941328fe215442c82150e6e23648fd86012b6a142c232430188b60c041d543af890638821d5c00120890e8e00090268743120c5924205806a128c102439f899a09f21cdc3531cb90e6681b8267111a3f621c6ce95265a409a1a9d32d1e110d2e0008f10865b12aca014329aae23b52177d0ad110a3e7a174c4a70cd6360c82482be85cf097442f42e384aa17149dc42d384ae576a168c0cf004d0a3625395ca84a3138c9d3421f89c238ac9f9944283f71fc42d941ad966601d45cc412f8a5a04bc2d587bf0ec642ca0c4c483018e2c6a023c4a70dce0b4a004c66f03f500060d68047000239740048d991e1a18742124001800206b4023821f1e260624491834a843f000410f81ad008e06244a688ef11ce248c78684a103a60ad405ec5331dc5000610f81a3001206b402381891e2e253447788d911ee24c46a68d490c3a12b478c85f70cc602f4a1593550d7a3c4c00094e109ce1f2ca4285210bea162c78686fb006a12842d5806908b2354c1288f1a843f06b4023894d11de2364256845b03ce087c72e945909ce0a348d48f12851b06b4023821f11ba397210fc1ad008e0a349af8f1883fb0afc298852f03f9062602381ad043e0834789821f008e06b422d818903ce129c2cf84c311de239c15f853303a63b8a10fc047035a087c15c8f128313011c0d681891cba010c1688f19041a5a4c7894189835a011c1688f19094e0afc1068f130a424a540c0818885a3002402381ad051a50b472e428d801206b4023936318e23c4a111c4cd09f9087e0d680471e3231c40044205acd20814115420f8b62040c8ce4205894619ac13482048313165c58891d90985042e9d08e6a817b253447788d911ee24c425685f70cc650ac9aa86bd0ae25382023c04700560024390894f05de0534a1680bd02160834004804727de00ac390894f05de50b40a680bd031240b4001838d0ccd0626085845b008e00240158721129e0bbca16814d017a35a49f481e68217116c02384ad00124fbc0158721129e0bbca16814d017a35a40f388dd04aa40a408590692d520e6c1cc40bd88b640bc6ea8d6911ba079c83585ad017e064ca2d828d0826108c1744089894e19ac374828b04ca02f4ab98ccb1b061d1470f81f30111011e02381890746083c10f820d02c5087e00484ad0bee50bc47788d908be139c8d485f4841f011c0c483a30a5a0a8c0d6820f02c64e8490b867728860cb2107c189008e002425685f7285e23bc46c845f09ce17d48d483a28313011c00494872d2631c447888ef007a000442b88e7011a058c22d925503ce074c0aa93a11cde57dc7474163a7423a7208ace9d26c641aa033c1532071011e0238067094e19f409f80090c3a116c4a688ef11ce0afc1068521022a370474b822b044609a43e38d11208d0456b4982d11621019e023800900ce40bc15c835280cf002433e813f095a0ae408a906b1b8250ac000949904ae019c81c4115801219f409f84ad18e25a4c6ea80012932095c81f80678446046410f4047808e019c746892308ba19dc4a69023030223bc6c6944311ce0ca48144067808e253447788e700ce3a6c16d867708ba3634a218181065241a2033c009129a23c442b861d095a116cb548d6b0002019cb4985f3022a0e7c74841158cee4d7c14e81e70fbe51d41738ccd1eed011e004845b022a3a34817942f2856011c63888f10002370c8148857011a4d8ca778fff03cd0456256845b129a23c442b816320ea3a741718d6b00025a4c666906b1efa4d8c08a41638012253447888570c3a12b4a158c71000235ac046813f1d363744834814d05b614b403484a10ac24a1c9d88c40822b) (ReplayFast.packedGroup 6 0x40dc221903707fe1f346638b3703c2166468241ffa3920c1c6ab81fe88bf345c81b44438fda4c64a3287e723920c1c38582ff03fd11060c882cf204d10fe938932483231fc4011843f0fda51948e4954b086e06448b6944f08fa338c6728801195110fe216859d0f9a3414221843f0881110e2ce805529d609dc261822d80aa167425b87cd11ee23bc362893111ce17cc8ef8471091e08b2220c47d19cd10de05d8436887f02ec59b443d844e31da21bc7ed2a960644396442f884634141fa91c9289e35ba216c411085e008c68b904d0b3a12bc21b842d1e3110de25f88f110ae4bac12b903e885f008c167902e885b02dc04f4425804641320f5c02d03d65762211cd0528ca32e220ec25504ae571c81f441584ca089a120c2650481104e3f887c72c2a05dc137841d2c524f2c99a87228823008c831440fa3923412205d0390f9a40fa204cc17191230fa1bbc235071a2b6a18ed1a506390dce6828c070aea33d21b8c371177a31141b98c4a86e30dc41c48377190d0dc65e783711791101e63a87fb18a90fee04983fb100a1ff468d43fb8126331c3fc8cc287ef0e0c1bb8c9a82f32fd40bc8bd887db1fb43f383070e161dc21f3cb2716661fe459b43d7ac465a7a1d8d32d1d390476b34811c8197032c1d8409f95f2027a026d25700990dbe2538afc814f1d8c053431186220dba1e9c5352729044622d811081a714d406943cb894e2f721d9c6b318b50ec60be86548703095c2eb437d80464cea00ccb8500310dd62398d0a86df0c6c5624369970e32f2069c0d309ed0d760f38ff886a742242ce908a83ff0ffc0ff434b8b2e420218ecc6316a9089668082251a050bce1f5958e85d32ccc59b87f316690afe6828d030fee32e215bc4ef206d08e63ba8836844b1fcc68241bf96162ccc3fd8b3681fb03f40df41ff993632341ba8cc483fb2ce41798bda83b300bc8ed41a999b61c5c68387f71975052e1ff8cb881fb03f41b88c4281fb2bbc1be8af481e703cc64b8c9e81e703cc1c08375193103ce642836f1915024e6828d010ff632e202cc059047207646478371193901661fa87810471008e01190df00b101ae6b8818480b32fec011c0231e2201640799051094e36f433e82250cd603f415f806b0232411424292e1155a0f5c5fb406b804601640d480f320a203f41c68f111d2a409c97f8f75005640dc049815304ae21740359227208a052c1a540fd8c12015407e820d03fd06fe5718ae506d22b9a035c4a71f9a01640df84a7057e14bc2989623018e01ac0b98ec880d70ecc10684a7053a01aa0dfc2a300520ec2035d16d27c20644035415d80aa50fc99780c68113121456b404780aa4952011c67d027e03f4079802300b236d4253867d027e011c0fe9042808f03cc02c80231d263c3c015866b088a11fc0449025046a4cb461086e7041a416c829859d2c0612bca498c1b11e208a40a682c323c609548b340238cfa04fc33582b70046016472e800d035208d41a980471e1a353418e40479e124bfc253867d027e19ac01682bf041a148478984af097a57646f688f711de23cc2e29227108a239c8fd804707a6018c78d81130b3a06fc785892d04aa0abcaeb827702ba3bda0dfc0471e36134c253866b02960954357835d1111008e33e813f0cd60adc02c866b00460f9c74681bf05d23a44695867d027e0d1e93e85dd0bca38ac071431d894e19f409f8346837f12bc0df42e9805e08a4aec825504ae17144968e8e837f083474b402380b20f9c11a8023001a00ac97f84a70cfa04fcb1182bf041a1484298852f037e1b9c1748255063a1f1c68890231ee2411c827932d00c212bcb01859d1f8a23dc477829d108a239c0ae431d8cfa04fc764836a85d300ac936949910ae12bc47883ca837f129c15f852f0a620834b11867d027e0f4c9e281bf04aa571c5e241bf863a411a011c3e70056129c33e813f0cd60154b1182bf041a14bc17486e700461f1c0df8255125a44742e288f12bb212bc1e5d28920d906fe015926d28fe526442b84d3095e23c4814906d053a130c94e943f22da16541e581bf0ab9008e106802b094e19f409f866b0046095493083ed095e580c2ce95d91bda23c4a4985c509a644740a68bdd0c1e170ca4d912d11050fb681482572071008e015926d2932217425792272052008c81c814b20d90ba61069623094e19ac1e985c5038e235c7d592eb04aa1ab4174860f17b90f9e02c867d027e0ec21efc0c707a90f6e3e38d10811319f409f8088856f1b943048e09239619ac3728e33094e09f415b8cef008d0f5e367818722d90f4eb11866b26a64c920d4c20d03510ec633586e91c664bfc25380551d5e0a4caf383b1057e4954307916d27c214bc15d932507e617940d0810d13850f0611a932d18410ec63748293057e45b42c393e085db1624238422d89ce15da0aec6e700aa19aca1f916d29d605740c081c90d3615ec60a87f7186508ae9ac80ae82bb159405780b329d606040c881c90af601ac60a86e30ff60ec202ccaf700b20bb40ae820d078208ac1e98f75045a4174a3e885b069e33541a5c34b20c90f4e02c93a1204d0f0602c8f10845708ac02c83d320890bb602c935f1f9108ae02c80f320a1016657b80f30cd60f5c11583db02ba08349af805907960f047bb814f28fa0d2c42b82ed24cd0f0601784af0b3e))))) (q (q (q (ReplayFast.packedGroup 6 0x1fc468180b902521fcc8c18d0082c319c410d409380ce4c0c04987f102c216cc2ce81791a021d9c00641798f821fc43b741618046019c049859d0fe216cc3f880b902521f2c112834502f207ea049c0672606024c3e6859d02c1075e03384a30fe2008cac291752816471c3b78d531882114418583090e1e004c24184ff0b7e11c205cc7f11a0a51948e480b882c31fc4011816103ae47240eecb3703ba2e6c3e085490ede33cc28b8d1a83af008c0b0806709461fc40eb841503c5075e1f6958528162cdc0eb8b2883c72cdc0f0872282c31fc40ff840f02f104a63f88160812704a4132809282f31fc459382cd02c30afc05cc3ed1add024e03380b90b3a128c3f8802302c208243e080930aa21dbc91e81cb0fe2089c0f081e302f240fc1fb83830712456c646409389461fc411382090f8231ac6828b27012655540ea8c9517da0e2420540938fe21dbc0494209894657120b0c0672606003205cc0b900ce128c3f8802304de089c2ce85b302c107ee55991b10bca1aa20f1c7f1080e10f2094d30300cd02e6011841280cf02e482e81e300ce1fc40c8810b0b5204a20f1c0b903223f2a085c067017206443f8802303c6433c88590051e9a425421c8087005e101425386711a2e081481c8431011e217442a810b244e0ac435b86bb114e148407141e3817207ec00082710a66345c81c81e304124e3c7a142718172019c0fd85a903221fc468b90390862099c116904704123bb40a88bd90a86038a104c155260107ee0c880670172008c77f90131fb63fbc4a996aa81871a54992406784e202e40338f4d219e06448028d1720720554a2a885b069e008c8858f93030217d409c90e880cf02e40c887f10046019c06185a906a240e420081e303f608240aa8ae10b8a12c460793a11cc9082605c80c300ce1fc40c88351207216a4200929d11f23eb449281b683f740e47ac802f02aa0234216885a83c710042d48f37253a23e47d68462818702e40c880231dfe404c7f7802f0962030a033c0b90322008c03385a91a2e40e420081e303f608240aa81511dd908262589039080216a498093a11cca12ec47c8fad25a107ee7ac8fbb28fa000442d90f7069e58bc0c0813883c73cdc5f4809700564e8475c416184de1f1cb1384a70fe215641128f03057d019e77f90131fde3d8425885a3005e0824033949281734f5c05c410b8fe2078a05cc0b90322042c0fd827302c2345c3f882670f9a168401185b30845058601181611ea510b61a7846282c3008c84d842d1f6a101471f8e3d0b421fc40b0825525d6216c1a78351206e118e492962e82c310143f88161206e10c412b8c5482c3129c3e3828d02d654c435481610e964d3a216ccd5237651f20fdc271032202e4085842d066a09940fd4461a7022dfa0fdcd17004640dc23085f50f9a100425385a10fe207ec0118227197e5254604818302723e8a230c4010b423d4c0aa945510b60d3cb178181030645ca216c7f1032216cc05c810b0fe2168401190d50f9a10b481b8401084510b66fe844086a316cc1a84273817241120ffc7f1084634141fa91c92a9635bc7fd82dc821702e40c887f10046402c3e684a702163f6468b903708620e640f1ccc70fda4c649e581fe8217064405c87f10046402c3e6859904ca129c13940b98172042c0f182a30b3a06443f881298b6604a20f5d6231c4904a6094822c821716740c881e7021607aa20ed3cb0fce1e3c13e41eb8322078c05c82a3095e1fc40118ff5085a10c47f483ff161602d40f58e888297052c7f441e3817216740c8802303c60004230957111e223dc42b91e311fa107422196550f2e3c3c253802f25d6515412a814d0d52589ca9f441daae223c442b82a3080a16743f88023083a16cc3f88423045a32e43e587c706a208947798345030610cc1f28c06883b10749754461832202e401181e3209a0004ab88443208510be5d1827c83c712bc2ce81e703c610bc0858f04885f481c06e41e383ce16747fa810b8886130a05cc1e301724f5c085442d8b6604a2085c0231e5212bc2ce8001097e110c79040b984c606440f180b9085e042c3f880230f9a16cc216442f804611a4782442d8b3a1fc42174273804610b205cc1e303221fc401185b30171042e2538023021636c40ac4129894e04a2116c43104ce32e205cc59d0fe202e478f8fd5210e12ac3e68d050846089c1398266817316743f8822d01723cf2116c7cd085d02e605c8b2683c708b42ce81e2888701543e684af0b3a11920f1c4af005e078c905422d895e1674011822d210e1f3400084bf20fa23bc02a8462845b12bc2ce81910fe2008c9d084430f9a17d423484bf11e223bc42b88e70902124c02a822d08c21b12249d0a31d6a05549474481894e008c137842c88d31f34257859d03ce015425f846591de118e11686c511ce118613b85f322da517c23844439fea383475e802b29260554856844184de032a216c22725810826137802f097e524c478814d23c64cdca9e8ca083c709541044191832241744878191085a078c789442d8322008c68b9039085a0ffc12b8001208e00bc975885d244e0ac413b95151f7643dc0a980551bae4c6c5ec442da07210b42208443274240a2221c2cf1d491106b0f88f10882215c0a9928e88830b3c7c3442d859e427a0c8c42d088206443f880231a2e) (q (ReplayFast.packedGroup 6 0x15415e85c5296207246358b27012a0d0215ec4af097e23bc47388f123f221dc34382bd07610d06270829ba96242e42ae41898072547411a8adb18623044157809504ee588c8b681c903120d045a64213803e037c02580390296165c11a8011095e4cb425f8c3111e223dc47991f9244e21148fd962300c654740e4818904b2003482f8fc28313044c56d8c110566025435a8189175d072625284d909be14fc0e44189a962309c2e2868d070e145c3168fe4829704d4025413b8b6230c2025c0df0096052c03f404b809604ec06f801f095e00040a581e70b3e55c469688f1000a218cb57815b999a3dca0a5c0df0096004409d84a103ba056a03fc0011e1d012e00f80df02762f0c03f803500922abc05d922901ce052c23c8d4d0095052e2cb8f0f09da06246388f5d0b62052a0c4c1890297052c67a41898b623d7a03fc25b000201fc2cb905b0b621384b608c6a80ff49cc03f413b81be0624000813b1e1e031c939823507362b6a09dc0df0312031c12d8aeb003e12bc09d8597097e34b4478800510c609d473c95f72d5e39ba0fdc167252d06260c48f1b01be062400f84af071e3a7a0f0c0d71af9062606f801f0312000478781e108e6165ca4388f71636334c49881cb17122ab48b685f304ee45fc78c41e1846a0e6c2d88597186106262cb85b104b631ac1098274827712bc1c740dfa0c2062409a829b03f604ec1c682350312037c608827507420e8c7888055071a08d4911917110ba0ddc13b884522da53ac0e1818f07ee2d3428a8519184e078461e43a384263b421d0c21322250a6e0fd813b071a0e820a5d56b09fa0e24620413b83f604ec03fc475009e00d42369245242601fc0a584cb0712115a0a5d12d074504ee0c48e0b031207ec00f80df080204ec0a5827520ca10842508c410b620a6c036821109be19743ba849d1c56040c5b583090c32170a036c5b10f7e01b2200c8bf031207ec227838909fa037c00f814b04ea52ac832414b8296319a1dfc4ed170633f428b8cea831313840c494b103f60efc8a6803900aa08d41c68c2702f608ec2388c2d0c62142461e43f7846a0e3461843bfa4ee06260fd8189018e0dda0c4d3bd03110e0e41b917722d906260fd838303110e26387905487073c4400f83830b363f221c1c01f1f92414427693ab199a3dd215ec48f2bf90ade1df82b683f707ec15e837388e644ec2f194b9007212941a8c4d92c462bcc1ba81c88587046c2cd851a857b07ec09a81fb216a007c15e905102963f24259957b0b36237c483839325063dd215eced11a663b046988e81040649f427083930bb639d47158905220236a20fdd273216a007c74a90511e2255e491141c9a50a09f203ec049017601f20a5c4ed20a104ee281830b0805037e12d8f10803f40a409d81fb0276037c0e4800d003e0b0a09dd0690276037c0a581c9001a02dc1a841e180aa1d94315930f26ad04ee06f905d02961114789825b1d2e00ac13895171ad604ec0f0906a81bf052c0e480df06e641a406082bd208d0dce83481c901be09ce00682731e250afe250815a829741a40e482bf02960dcc0e480031d720874161c435046a0b0c61a4373800643620a5d27702950b0e2e59046857f41740a581c905860afa1a8c235003e2b6a162d13b29722ab42dc92fa85873f2c1618001058a08d400f85a50072130c47b9227281a40e4463817f04aa0abc15982770d6a45b41a0d1a12861007e00f8e96858b417c76142c3894a056c0b042bf8296417400081c921e62f94769900f045b4cb4726414ba0d2052c82e81c904590af66df8b2a845b3c4c12d822d04e7564c823422da01e4ad486c414ba0ba072406f814b018e08b412d82bd04e63a0c76b85a506810af688d95171da5052e06f81c9029509ce12d92e884e349fc911422d9dfe3d5c82f8e648297031c8ee818881bf41740e480df02c2009623a8035004a052c55640df82c2013c23a846f0c1e00d425080de8437138c26d82c48393072481441fb8006436a0f0c0b920d907260f0905d000207ec0e481350435089e250829b0422108432e8374843741740e490b5000249cc7a190f91d8600ac6b5821300b9082623986091e2a48920e4c1c920ba000c823801104060584b11847306ea52e4a2181ff89b24a12018c03108ee02d44aa41c9a052072483441fba4e643d20e4c1c903c3000c82341c9a0ba00440e481e1018e00040fd9623287e0dd4a21823f15d6096c78941fba1ee3d0c76181e384b6545a0f0c01102c207762508479006a114c26c94d30bc62ae4b1181d7a50a510a0e4cb8902c30004829414ba9f60af205cc1030569024e0339341012610443e68599004602e2049c0672682024a094c37516de34ba049c14b0fe216cc0a580230fe204a48e480930f9a0772049c14b0002008c3f8812900ce058404987c10a921dbc9f1923d21f9024e0b080230fe204a404987c10ede48f411a90a107622b6a0b0c0bb0296072c0f0800100461fc409491c901261f042a0876f046a4164204916d07620b0c16590a10a7a2c5a0a5c0230b3a02e43e687f10252024c0b087c7045a10c40a58fde82c3008c2ce8b270fe204a48e480670f821dbc1fd81c92aaa0dcc90994ae8253019c0b0812882f3000481241298b3a1fc401181290b66008c033859d0252128c3f881d7083a1c8c0f082e88253) (ReplayFast.packedGroup 6 0x1b49b1814b009e09cc257859d017612fc2219229209903868138fb701c2418204fc5ad013d03860a2825b010e01b4073816f075a248caff8f9726c6433c29385992bea1fc405d81231122194c02480e124521e5c21b8723044a07340ab935a81cf051412d808700da40dc3cf892326c657fc8678f970a4e03869b190cf009202ec3f8922901ce1fb486a87cd096e2a8c8d140c1862a4c5a036d36300d9027e296818d1d9604242c6406d804a01b4060809e80db0384012813b0cfa04fc000927d024613849de817101f203b4186875d1c5201b49ef413b804a038493e812309c24ef43f781710bca0714076830d0eba391c03682fe81c304ec0708025004619f40b3813f03123cfc6aa8394831319f409f8397087219f409f817103ca521c47888ef23c6062408a890f1e960e4477a41e59ace34a47af413b81c2009401181e502763cfa0f2c0e102ce00940118c731e363c4c2cb84bb11e2478c0c4c7bb0b6205c4a50891d2809059e0708f10822b012405d84772c46528a070c0e1022a413c82380bb0749045607080250046016c0b384b1095e04520b3c025005e0384aec82e32931055e6fe822e827716c43dd8b31009202ec01981232bea22440b89197054e11ec70d940503ca105c21381870c6a015a070c02520ca04ec83f85b1094e1eecae78f8502e2528407084d304aa07640a9845e82774114338931f040a5a8206fccc9285d01968b782ac804b012c032902c803f007c0258065213212bc79380df1fba000484780251d4e031c01580611f120a14467803d015a05940b34025a13200048478029004a0a1207fd2832a12240a06fc065009640c400f80df2132165c79384af01fe3a9c0159209050a08441c540ff9e4e03fc9de908481ff165c2d884af241e406c269825502e200cc09194ab29424af480a815701d5037e84c8001211d0196032813b00721294025902702f20624025806501be04ec818902702f20154a2b8039230e05ec270927d047611c431885b90bd24ec43a68da901da07dc07891a101fe2b1c89c83828277007c025806501be40c409d8fc10b2e12bc113800300aa49dc750811b097623bc47c88e71f5a090c7c08183250659f462881b909ce1f2c0a883f525c211c481084850c7a1efc41b424380aa12a4299827d006e4e7c12482d0844f05e409dc00320fd037e45c80658096019406f82270276090c06380011e42000c1b48f1e848700a40008f210006009478f413b844e007c06f80650096090c063833f02760da6a1f8b7f07de0d2e0be9430867f00040f38ea300c23e0c0018c792045090e02580df027605e40148024844f012c784833f0486007c06f84af00ca012c8188003069608463df84210b6220ec03694ab02ee128411382110fc614c41b687e086973a841a5802b0cce482219fc0df009605e2121c04b20620cfc03241dd80023c8209dc003204501960259031003e0194813836902763c248109491095e350442f81551cf504ee810802900020e3c01282431e41009609d81dd0049090e00082431fad0e3e78f82431fa90da68138f090b62165ca48827518d5090e9ba814880cb012c00f80df00ca3c2206fc04b204d0196a48901a8097012c001904b00ca54441b4804b0006037c00f82431f8a167cab888f91f5a40cc5c08f708487090c0324379a0660ff4243811b2cd9090e29984a904fa503c121939e86ef0154304916d08e21b841f9964c86d322e4032c00300960194786412183ce055485140658096000c06f801f0242019219ccf952c9e432a109d6231be905fe0488351029e2fa47c6412181be000c025801f042602d42548fb719da3ecca01814d02fe09547e680b5132a265c19c859f024255c219cc4af03ce3d847fa80310a4e0da4454421381be000c025801f04260ce47e2957111e2215c78694751ee10ce610995f706710d4677c8be91fc10ce62578597097e23c442b8fc51e1a052481942138176084c19c904e8683096c786433f81760ce62d88421232d037e00180de857b3064392429b80024162109c275128e2baa0e4c4b30921052e000904281bf012c8224065895e165c696802b1d21012e032804b01be044e000905680cb4ef40328039094a0624032804b01be007c0a585971c6e00e402a81131db23a1c95988f7108a05ec93e84e10b8a08ec920935c82270154b118039098623cc8fd924100c6044c0bd927d09c242bc0768cb704761d3439285b908e1052e2cb814b1dbe16c40e4414b898623cc8fd88f7108a138411a92410392018c2d8814b2241072611a92411861052ea588c270b8a145c3164065a77a019209dc4a12832136423a92590e962ae4235924a80cb49cc09d804b018e019209dd27301be012c00f8597046a490409d907680cb08d49208ada8097052c85a80df003e07240a5804b1f6e079cab888ef11ce23dc91388f123f200042cf8011095e13a48c3940f02f64ed41c9927d117e138412a802101a2171465b807501da0a6c346833f0e9a0bfc2d98797061a0c1c19c8501106e01943e582772cfa121c7c741c9a77a052e02580df003e052c09a81e72ae223e47d680010b3e00e4a8e903517020e4c7b9414b809600e4252814b031311cc10183512971052e0a5804b0072037c00f82132a3a0de42cb8011095e12fc47888f723f2489c4228189095e12fc47891f92c46))) (q (ReplayFast.packedGroup 6 0x3cc6a084bd04aa09744788857251e055c0a7829322da4ffc0a38f6e82af097412a829322da4ffc7e1814785e60d2a090c14f0b4a04ea05dc0971e1a02ec03f40c185260ad49528fa6817700a48af8293008e03d402a8b892c4645b405d8ef70b4a030426140f5894203ce29982b4818323e47d688f311d647ec47b884524fa1714270803b0302046c0318d45037206d4771862707ea05340a8876726f208ec7858f1b020e526c10f87bf05fa0f0a05dc4e1007606041128f571e02046cab888f91f5a06d40a6937904762b1c067949b043e46845d682fd01d9025e01480c1028e025c05d80012196431ca1788f110ae4a3c0a688f311d600ac258949904aa11fc10980f32192129c07a81e70242092c0a7811b0f8e1bd47ca90cd0152134c28f40f5a18e432c05f8c5901ea431486687670f9a2c741f68b1e81e70004865800f02ae079a05dc0f3000202ec7fa8485048253ec95590e2849f015409c92ab284a0a1c2f5926b0341050e09c937b0286038a079c48529f64aac079424d894e14b413e866d0a7a45b4128821081e703cc25884bd11e2215c9478fc5001e053c0aa8f9d0493221481e40f398b212141244097828e000410980f3012e432c0f384b1001e4324379824b800200ac2d28c47241223c412a88570196124a04bc14701e6025c7fa80010426090411790e2848300ac2d281390482539c86e920900c209741774241823616940c0819b0d823e7a04bc0970002084c117c6f30481036602a80d909ea5a3c9704097828e03cc04b802b027206041258ff321b62f8c7ce8885207a0554893928e812f0004109802b051204e40cf819d033644ac117826105c2092c7f98f9d21ca053c04b424b801e3f12117c4b1045e3fcc11b8b06845f12c40078fe106a20b9a079c00118b2084c92b90c502ae4324379822f0b2e042c85180f32199055e0008c59218a02fc23e9487130e23bc0558338828f3cf40ab8ef90bea003c7998f3b094e051c1258f370b3e130c2218f3f02df1eec37a816e8497129c29686a504fa14f42df916d1df2491c2429383023636720a3cf3d02ae3be40078f3b0bea051c7994249a5f22ab4970830b06124ce2117c6f3088103ce3dd80f282af02fc144892f26223ccc46e8f36828f1bccae982650ce2042c1b78f3e818300a4060807f028e49340f380010536003c82b4147a49a000482c8c59121645340158001117e49f42ed85e30c96190c0ab86631b6a051a0abcc590002388c87a8e2b0b2e4674904825505120b7a0a3d27d028e176c2f192191c5623dca97919c828f49f40b885db0bc638ac10240c18052055c9398147045e059c92b824303ca12ec4788857251e053402a81390076138411d9379018211c2121c4b12d4508be0148f1702cf588c071816704ca0f6a112c5971ead084629684f50b020aec3e08558828f14b493984a12c460154ae98289027201a413f92870336089c23885eb1e2e41d401584b1028d08069d2928e828f574c29684a124fa3aec9d883650ab2051c12541e18962524a0abc02924e6055c1124045a98201120abc15724ae07847e8802b20d612bc2cf8061241208044428f7c83c3003c92b867d0076138493e9517285e09747e584431f863f4c0be823b03c1055e29694432aea19f4250962300aa0a24497813900d209fc943819f0336089c23885bf06124e0c11785eb030214b4015867d094200ec93e82111d76009c31893b1091208041b2815701921564936824b029a16ac37c858310aa0b348a28723026e3efa117d5752c46003ca8b825d1d763f0a113c52d094216042ac93b124f9030693e80c1158d089692b8f19001e3bda00ac20f0a5a1284943827f2ba616b492e80692b7615640a693b1251e116442b801511e20f4cb0f82bc8423128429692870cfa138493e85e927621c242ac8ebb0b2a080490441bd8b5a14b4250806904fe0b1cadd855909ea05dc3e4858d296606540de80791255083e239846b08e61284034827f08a62f0400a83d3243d081625084e124fa53cc2b0420184ba40fa079c4290b6220ec41f9319297603ca0f2c5970b4a40420f0c2610f7e107c1e283c906b20bf417c85e90e2a16e402b41df89c25afa0e6c4432539025633b824f27ba02540fb41c59e52110c79241bf80023b1a0c8c0011d2506367b0800f1ced0626734800f1cb5059e0b3813882df19c47244167a6f6050ca3d415781da4f7c17f92990e16125c2808252828b07cc126413b823606d4091c86f10e2218c8fd88fb026d03ee42c91fb10b60d3c08d80fb088e06d208ac3370099035e06b847308d6045206bc6ed08e64894304846b09f613d406b86db23961f94895921f0cb1045637684730522078207cc6ed0c120bb437040bb817e4eb203ec7f10dd60092027c07d216a01f402780bb0df601ec3dd85b109c2528205dc04f00f6083c03ec04f02e601f408a807b02e6045405d943f1dce08042d89367232d01f605d804f0066048c024951b08f601f2073c2572a2901ee38080230dfd01b612b851c809f013c073936b006a01b43f88d53004602ec0249363086e0f9c17481bf0f8e46240ef936700f5039e036804f26c60642027c06d009e00d43f888bf08f200346a9876701762cca027cfb7009d03862e58c92809f013c4919022809f0b6c49180e1009e052c23b9363089a0452027c0e11246) (q (ReplayFast.packedGroup 6 0x118434a821125c211c431e860d0ea20bec9d140fb80e203e4023801f0572048407d945510ae23c407c804700e2048400f83f91dba568c74341799d0a3d9c0f34159831a003c9e98ed480e303e489e807081f7054c737407181f2011c00f8071008e03e416795be80e301c472e40f99d1a011e023801f00064f5c023802305720134000801f01f23c8484580fb03ce55c42cf88f12416215c12a9455223a042e0aa87c7204103ee0118001212201340168171121e3e0c07d903106a607840ac920a81f700b42d887bb211a157207cc0470572007c07c80c701f62dfc02a8023088a40c408586ff159e043419a83d481f72dfc02a96230572007c22280290f76059c07d83d482cf129c2998165085e02a207dc02306360434894867125c2121468c81f081f3011c15c802301f6427c794804d003e00b40b8890f01f23e2c818859d2416524c0accded181e09540a984d30b8a1db481040fb808e008c15c804d003e00b42228171121e03e4818810b2c3e37b4607844311e2071426985c51f0e215ca2a92eb29a2054c12a839c81f316c43dd908d2941013625884af213d011e131801f005a00a40238023057203e4000804d1216058c1db84bb11e2215c8f184490896134c2e2807f28aa05340aa8ecf206903e602682cf03cd038625884af223d013602680608183110c783406180460302026d623045d011e00f8029008e013400080e1031243d47a380612ae23ea4478885728aa055412440e18052007c023804d01c23c5c834957111e2215ca2a8155207a01844428f7a81c306e47b380e11b7e0562070c3f901c23d5a026c0f9022603e40f380fb07f2243c01685b70896233446c8f13095e059c026957b1e9103ee19b890b07f2243c07d8f1902cf059c46e8ee882cf198cb2e40fb87f23c4a07cc0f924ae3f3a07cc3f9005a24bc05f80f907f203ec8a9816681f7015407d817905264954376837682f3495c78240fb887250bc33188ef1e261e0c771404782f2007c02395f100020a240c48f4701f63ea20c4c3f900fd011eaf881790346007c09c81810312095413081a9005a0fe4007918d1e32011c0f685b704163d720c4c139033e588caf88179003e00a40c481d70372079409c8181194e051a0f2d6230272067c0eb81b91e2d075e0be82890a5a4a9415a8021002e07bc0d282f9083206ec2a983c88373003c1fc8f18831304e40c08179034606240d4c237028e3c5a0c4c92f051205e42b2801f005a11141fc800f1e32011c9ff85b7086a24e42258e1d2316121416b88f319be3074640929d001a08643ea4179803e0a240c481791f9d062605f931082f30fe403f95751ded05be7e7816787f23bda0b1c4a702dd03862d2802d01c103e678096791dfd011e149805501f245b200fc0471d1a007c0239022803f011c00f816302f200e4a8e802302ce00a404ac0391712588c02a927b094a461c0bd84e124fa0e4c164823b0712526c14e922d0e4a0d943a6809482cf2e240119623005214b417a8f2f0ce652c49d88da882c7007c023800102c642446f0806b0176423a0b1c0292c46058c0c2902c82071bec01287f11aa610742d983fb2a3a10c200fc047003e05e42508b890107015433b829d24520ad491680c7020601ec6e5401f808e007c041802900023c846f09091211e00ac258949902320eaa041c0832c46015400f8029117e138493e902d0bca17749618e2b057605940b8932309f20f7a041d2730052059c02a93710a5a510c29e847109ea588c25092c501064d3c73887c10dfe580200fc001204a0624939867d0df6007c817942f088640a20abc4730942115422985e309b2055a0c4c67d0052083c0b3c0550a5a510c9b8853d08e2138493e8d430b76031c1138b7e82c702ec817415788e611ac1ba81d6827723c48fc832a81af1284918922508e6004c3b184531e5e082204bc1772b75011e02380971d21030692b80c081a31a94242824d25c103060a195d3049d011e04b8191064e025c09d80290182008c74d8029052645b40239623022a39e473785a5029e130c47888570292024474782551d7605f406840c181ae011c95d829322da588c02a8e5b0942169426188ef11ce19dc15a80c1052e1484299801703e62dac7328e5909be12bcb3e95fd1aa21f2c3778bc71ef20b6473685b3035104ee01480970276059c74d413ba4ae39e4007816282430624735411582ca07ea05dd27d281e171412a95ae812f098c08a80012086025c05d8115008e04ec7e285a51ece011c7e28121090a4b8455e829322da043427f84cb008e059411d80172b8104861498157095e167c09041579f3203ee0a780fa8277025c05d8115008e0a4c8b6819b1f8a517407d4121a99e12ea08ac097017600a408a8121027503ee2d2802b01f504ee149915f01ea079c000802b0b4a055c24484af1f4a053c09d928f0302216405991fb12bd055e0f38001188e23c442b928f029e3dca07dc0fb251d0486014809701760454149802322da0604090915f02ae12bc808814702aa053c81e8c791f71055e011829322da457c0f2802b241212ec12a88f110ae4a3c07a814d046e0346b118055007613841a5937904760bcc1f280d129361f141e2414782360802090c097052645b401480bb022a457c250814701e612bc244818102ae00ac0908f7682af12bc7e541478942) (ReplayFast.packedGroup 6 0x165c0428025209e2b3c27382c32506134c7b88793104e58ea0b5c01506e60632038c16b035201c4239805d008e007c151937117122ab413b85f3002a53f478c41a982d606a429684a903720ad406f41b9aa2212c402384bd11f23eb447b922729863f142d294c3008e007c00a83791f8906a6939816a831b02ec14d416b80ba0004787804700020c14821405d80ba011c00f801504b600ac047885711e2022c0c282a30cfa130c2d1802502d61bac46584bc82d70004a4390f880bb022c0948185002a011c00f922310ae23c4038816b002a011c00f915f2446215c47880010cfa4a2402e94e903f244120c2d27300e105ae95981e682b3085420686028253005402381e3003d01c602380012086011c00f801502520d0403892b31f8904a60948047003e0054786904d2446182442b88f1290e4a2482387b9209d04a600a8047003e0d04a8b8f0c810b12c42218084802b000409480151d25017602e816a8253005408993d70046000400a9059002a04a409f8159000205e66da811882b30054023801f00023c3c258800105460eac6a0414b808e052a0abc0b7280d04a60238001002a410a090c53d04f9005600a813f1d3604a40238e9081f708d460840e79c9a405a06bcd4122e2539c13b9370802b011c00f80d701f6039c00a8135045a3f3a07dc0d7002a04fc023904b0072055a073c0e701af00541358023008e007c09f82a32c460a5416080fb030a33bc09040698942011c00f82a326e201a4296827f0b5a2b640de82990ab21edc3f44015802a035c78b40d185464cb4ac3401582b2034400a804b808e007c15184a1010500560ac80d701a2011c00f82a30df6128400a804b0fe210740bc4015808e007c06b80d105461bec0ac813f265a08d483a8015018e2b6a0bcc2a3265a08d483488d520e9056607380d7827e035c094c6712c46514c99e40d781a203e4ae980470046539c023801f00460a8c06b848502b1035e5e28d4081a349cc06880d701cf011c82540d7ac460062068c047027e034401180d720950346023801f01ce0344121817881a3039c09f8047003e0a8cb11812929ce0342073c13f008e007c10795d301cd05e678b816b80565234a4c40f9808e3c32073d0ab2a32438a06fc047209903461b584bd00e323c442b926d1e19011e03880f901a209b4023407181be2bb2023c001008e01c4749404781be2bb402340df8046037c07381bf02d6437c00080e701be39840bc816b81ce000406f816b27ae39820b5c0df0002039c06880e11d55039e9eb80e682434c5c35240e781be008c073816b1cd63a240c68eb30f8e574c76b84af0b3e00bc06f93eb0241063601180df02d639ac038825701ce008c06f816b1cd64bac42b88f103134acc744416b80e20a8c07380c701be008c25884a70312348c72d942f11de06344738e5f0f8e574c732859f00aa2dfc0a384710302139c086857907aa14840b588e4831b01c447c8fad2ba639942cf8b81066a3962073c02301be3a74a1780df01ce57940c48e651a4605dc33e813f004611142218e6d1a52051c352418981ce05e63e3814282b3588c556814784d2028400c8295262d050e017942f1a125452073c0df1cba01c406f8e8f01c300bc07340dfa7ae038406f807e81c34f5c06f81430962303c2e280a1008e038433e813f054612c460785c501f7588c253867104d603ea070d623008e12c460785c5094e0a8c33e813f01c2095433880fb86fa1abc93883ca81c30154023942f11ee489c01684b11bda134c60785c501be3c2c15c80fb1e26110c78d85b10f760c942ae932d01c24c6a0a1c0231e3103ee15180c7287e09dc15883fd1ded038613b929281bf037c0238001005a008c070825701f642dc05082b90b8a242caec40fb84aa0004151942f11e244743e383aa81c3037c01182b9121608a206fc04701c2095c12a80df00460ae483584af097a23c488e87c7207d038602380df01160a8c07080c724da215c47894130b8a521c0508b7f0302008cae99039202605540a340e1808e49b442b88f110b247eca3f84d32826171406f8023057208a426184af0b4614540708d5d064a446a06fc047054600b4a17951511e2095412b911d0f8e1eec93084432ba640e2038c07101a203e4023801f01be485c07d8e651cb6008c7358d2304de073473686f5019503ee3e3826f01f60486011911d11e255c4a178ed681f71f1c1378e83095e44742b140df81f2011c00f95d3242d0366667886081a303e4131800101f2011c00f80df0046056406f802301a201c407c8047003e036414580552b2e03ec72e802302aa515442b88f107f20ca207dc0231cb63a0c7438179095e5aa206fc00100e2011c00f80fb1d56000473081e701be06fa07dc0471d1e007c023818901f201c40c68143024203ec0aa945510ae23c4007832881bf055406f418d9cb60fe40a18e86831303448a480f881a303e413180d0826315643db82c681a303e4023801f026203420acce6107f23b12098c023242d036657f8e5e81a301c407c8047003e034400080d903ce39cc73093d31d85036621c8143024203640ac80fb87f23b7206cc0871d1239f47b08e871d0612c4331852711da376a068c00100e203e4023801f088a00a407d8e7d1d563acc007903d00aa588c29684a701a209f406c86f30cda094496d81310576)))) (q (q (ReplayFast.packedGroup 6 0x542d2860b010652b2047c01f1e1100e600f8038811300540118007009e3f7a042c0152b925264041c5c504aa19c41be407f802a008c82c407d834600542d295d90b8a07c421882670b663292038c02f002a008c2d2860b2bde5764a49825509a617140a681550eda40fa034c7c72069012e00a8023203624f48094047800a109400ac007002a001416d40158096018c023801500c6001400392b311e2215c0a49475206657dc1724063800a0bac0034015802a017693b80068097248c0034047800e0106151803c807f2f7c03a8b3a807b013c0028fc4802b007c001800b9e1a00160058023000e00540008005007a002a01cc0070023013c7e04005800e002c01c8007003e013c0f385a5007e011c000801102c212bcab88d2d11e200141ec80408023011c01f825b003e0004003804f03ce004400592b311e247e46da804a808f011c03f8007003e013c0f384a50b4a001c19d92b28097128414b8f2f0cc24a7c6204047800e002c9648045803e0772020c15b000d00fe000801f204900f601190568073511401182be802b511415f400b802a0a6c00084b1000e002c33e813f002a007c1ad80390cfa04fc0bc4039800e013c0f390251e1e0b4c81a400b802a415c00f8015001600f4ab38038807b001c01a951c807300e48128259206900e6003804f05aa079a005c01f002a00e437d8113000e013c331927d0b8a56bca1788f123f21a143cb800b29223c3a005c17d03be0814296800a807342d4003400b801616ca00fd3a1000d00569de800680171fc40124007800e011c0058e90800f00040058e93000e00e40458b890095001e01c808b0016005433e8007096212bcb0d8d3b1a72010401f400780c6001c000800b008a007c2cb8d431d85007e0038063008e007c15180150cfa00f46a180458b2a0004005805d008a169473f4045802200e40458047003e0a8c06380152c462dfc022858509ea01a40a684a1289a510a034c047003e0e1400a4063800e00e4000808b0016005433e8d3b1d8e34e401f8597008301a476b403f8082001e023801f0072005412d84c311e2215c8fc809100c6002c00a8047003e130c12d808711e2215c0478007007d018e0a6848f0a42081201fd3cd1d3900e601c800b032100f62d1802524e61bea01cc03d007e00e40058e5c807304d401c805d8016165c2d28e82807300e409a805d0016011c00f84c311f23eb402a8e790cee48b4a8e88e903023a3cb228e6e80bb129401c861d002a011c00f82a30cfa04d4081403f8016397425281db00aa055c00a82f5027600fa020c00b050100fe005942f031100f600580150cfa00f42398d351cce00e401f80412a3a0252020c4a503b500fe0058047003e0a8c00a867d1db61beca1788f123f200fc06f8ed2807f005419582f4807b002c00a867d007a2e241628e66807b2ab4b11800b002a011c00f82a30cfa00f401f8e671cd634847328085004a18bc250837517e22f0413e84df250900fe01c83730b9900f6005803d1cce3484107403da5c201542528d65227652e49f3827f014d002e00a8047003e0a8c000805d00e201f40058f33218e096c10e8d4122e24ccc2578277007a08ac862400b802a011c00f8083244621648fd8855228a217490c802b04b601f403882a30112087445d8d4104e245c49718063065e122424584af24ca09dc1e7800b007e0104343880322da4dc40ae85c9030237fc7008f99113a04f4456838712b65582044c015008e007c041922310ae23c403e805d0112521c86c40898112011c00f80150106096c03e807100ba0a8c05280d721c102960948082811301f4038805d008e007c15193710d4a1b3c36c8ad9018e1d4a041c07101f201f603e8071008e007c00a82a301060874044825b1a8245c499984af04ee00f405780b3018e064c0b0408980fa01c403f408380e20174023801f000200547a2825b0056488c42b94992a2a23c4257926521fa53a494490f30f2e3cb487f407d894201c402e8047003e0a8c041807d09420294023801f00ba0054151867d0df600943f8841d002a19f4023801f0546017437d802500aa0874038823501a2031c0448277246a005433e8047003e0a8c02e86fb004a01c478980851e31022661f8dd729d6305c3fe8c3080fb1284052807100ba011c00f80150546020c29694430942087433e82a30df64dc411a80d1018e0a6413f823f15b230443f481f9128d01c603e8047000201c4821407d826a01c4000807d06b901c603880a5008e007c10e805d054602ec05b8235011102ee038804700fa3f12038c0150cfa01c427480551aca130404a407d80fa029602e800c80e301c400a867d00ba011c00f82a30df60292038c01501760174023801f265a04d403880e681bf021401240a5890a0a8c1e0407d808e417c00f4071a0be3f4202ec05d00e20004787818500e302940a58047003e0a8c00a867d00e2037c052807d00aa58dc0b584a9002a0d84948817504aa063c0c384ff11ca520426587970cc240543448595255905ae2d984e7008e3f1402392b30b4a046c47788f311ce23ac823851b095e134c94187931ee1029606f80a5002259a407740df82d6052c0b584a9002a037c0c680b706c24a44a1f8045047e061c13e418d808e01c40b594e7003e005425e88f311d623bc47380df09520a8c33e90471f8a) (q (ReplayFast.packedGroup 6 0xc40528011029e096201fc0350942114c9d0804f0b661efc3f8836708f25064620803f105a0924012403f80ee4e84027803f034e03dc6028517180103de19783d10356308c07b81bd03720d7404788c510f207d410b85fb236e30aa0d3c07700ea099c5bd821316922dcc39983d105522d6c1358b22807f01dc03a82672742013c136826f04e2084c5a381a7055200fc5ac8b770a861a641bd86fa84e314440d58c0284df0d74276813484db099c285850916f6084c5a7873307a20aa45af8b9904d71a6437d86d10d662dc45be426784ce09ac2858509169e0aac5ab426b84d6144463282ab185109ae5a382ab16a1099e133826b0a2e30941558c6084d730bc1558c6884cf2d241558b5284c30124056425d96022c342848b0284b34e8405280d10022234c0384253806210140c64089801e0222127c135001e0372126c4ed28ce3d92125c5370f1a09f2124c67104d254da0a2d285028a1c92121d3c50fba0bda120d3c708d9078e37d80248393013c0ee81c928aa01720e4c85b069e002c766804c8273149c0e4410d83c617d40b041018352073400781d681d303a40e2405f826a037402f808480af588c132937b255604e414a8107002e0fac0d0830b020204341d492e100ae34642f586f30d5108fe12b94d6846f0254060890500fd08c60b8927d258622fa117c259056508b60ee8259009508ae68f81dc84531f14b1a42279b7e0172112c53304f9086694687eb04120c548db421589fa4c2485740a9894200ec2708165019e31e467f80a8807f00fc55d4213968a2cfc2848b40842313a40ee409983ba026405b420f925a09449d941c988760722105cd25045d08162d88204812715940494209893a412208ec8970239045690e8114840f0c2418840d58a760352102c6f106ad0806178820683f737c446d406b807a01aa000c001056d07e6000838c83d700041cc41e780020f320f2c00110e9078e000911483c3000488841df800235d20eec001206d076e0008d5a83af00047a941cd80023d420e2c001201506fe0008e42837b00046c841b9800236520d4c0011df906460008eea831b00047aa41898002391a0c2c0011c7d05fe0008e3082f300046cb41758002443a0b5c00120c1058600090ec82bb0004884415b8002445a0abc0012011052e000907e8293000484d41438002378a09fc0011e9904ee000910c826b0004802412980023ada089c0011bed04460008dfa8217000486941038002433a07fc00121ad03e60008fec81cf00046fc40e1800237f206fc00121a90376000910a81af000488c40d180024252060c0011f6102f6000900c817700047cb40b780023dd2057c0011f5d029e0008fa2814b00047c240a18002425a04ac001220d023e0009006811300048774085800243a2041c00120a101fe00090ea80fb00047a0407180024222034c0011c31018e00090f080bb0004822404d80024172025c001204d011e0009064808b00048314041800236e201ec0011b7900e60008f3480630004791401f80023d3a00ac0011abd002e0008fc8800f000474a40059e22000600f80310b4a002c01e800708ee2ab43038005002a008c01c800103d6129c33e813f0ce2038c1e58cef0d5e0954978403d800200c403f4005800e002c0028015004600c401c8001219611dc97084e7155a18340f58049003e19f409f85a50082539c86e893b0f9e3e7c0a780fe803f007c01c80070546013c0188015004600144a98ff50096430480f40398062017200fc063002a00c401c801f01120ae4026403980620054011800727420212018c0450082001c0058477006200e401e802f274212c400a8671076a01f2022c0450062000401e801501c201a40a14045807200f400393a1006212c404740398072011401e8031000e4e8402783bc808b001c9d0804f006200f40178015008a254ca8a404585723f6a01ec0450aca00c401e800100160014003904308ee020c5564045802a001415c9046807b001c9d0803c8063001c00a8af7006212c402080450b4a12fc47c8fad00020284005801500320252022c007274200c402085a5009212c400580150cfa04fc6a78f25008a11dc66e8aad09ce183449d87cf097659247724031800e4e84027800b002a19f409f811103ce2e9401886710572038c77f8cef290e07c4060400b801602940388046809b0054011804d011d01c600393a10082029c00a802320d612bc03840a7800e013c00a80231fbe254c06e822928fe215c25784d311e2404c9448e71203d011e0058046814b002c02ec0150046017478c408595ee3ca2041c0050002084c00393a1009e022c00a8023208e55c4071814711e214cc5e2885702fd010615c8014801712c4041800b008200bc15180848143588c6ac40418082002c00384b1002a19f409f80050ce2169425c88f123c602940be8269014208c414a85c50626592c09340a5896200540038af70106010415c85a5097223e47d680959e263c2c5c080bd01c5010604182a3000e013c00a8af71ded002e00280830016000410980070092010425880150cfa04fc0119043012a4acc2d287c711de059c4738f710572051c9f29046812b001416990328083001c02080828017001c00a8af70015023e01780150b4a182c25d825511e2215c88e810b0119020e031801f007212c402e808f005e) (ReplayFast.packedGroup 6 0xee406781bb0a664b74037892301c24e12037c53303ee0a349be82fe807f4e840254035a742013c0054011806a1284620941908a611e4008803f06164e840278317086600d46a9807b063646dc18f84a1155e01bc050852d034a510c122819d021e01da050d3a100f6013c3f685b307f6011a037c4a1155e117418f831b06164e8c10482b4807f1284a0c803508a611e46208011063646dc18f831706162abc024803f24520a7415a867700ea069411186e30dba206c40a892a807f1fc4008831f006a1284229847918822abc9d0803f0b56078c3dd85dd0bca38ac2b0830b188205f49ef94ec80a7095c002403f8fe2004418f80350942114c23c8c41155e4e8401f81e30a5a034c098403f8942029a008c0350942114c23c941918822abc9d08049007e0c640378503002202843f8805303c6029e3dd94c880a71284a0c803508a611e46208315236e0c6455780490542014c371849d0b7615643db821e814300d4250845308f2354c0089419009200fc037850307ba24aa008c049007e01bc9d0804f002216ca037c19f268900462508011283200d42298479188200fc18a91b7155e4e843f885ab00de0fbc1f980a12a0e078a050c319023101be25085ab002200fc3f88319006a114c23c8aaf274201249dd811903c5004601f8307062a00d4250845308f2506462093a10092077405080ad0b56140c05a93bb03c61794119877500de0fd405380f70d320fa4396807504ce00440688070814f128418c8aaf188217742f28e2b060e00d422984790eea4c8c121406f806a12842298479188202b402480b527760c54a0c91b700de029c1f180b2814f16ac053808280df00d4250845308f2028405685ab016a4e8402493bb00de078a05ac0ad0b5602840ee84a1006a114c23c8c41060e4e841f283ef07e60fac05a80f703c6497c95f40f7904e4f7c09340b5804a1eec2f28238815b02840ee93a1009e07ac2d9819f0169028601a84a108a611e462093a1009e01243f8843103d601ec6a98caf198603dc056403f806a1284229847918824e840278049007e02843f8843103d601ec6a98caf19860424056c0ad00ea145c5b34109a742013c3f8843103d6330c65780f70a2632e207bd3a1009e1fc421885b30b0614b439182a50e8a0b2c3e440a1a742013c05080f7021233340d041278d3220cc02c4109806a128422984790212310207bc0a1006a12842298479188203dc084c52d0b5639c4a2185590b761edc2f440f781ee1284a0c808281ef1284a0c8503014200fc9d0804f01ee002c068c1dd27420ff40688905199a029207bd3a1009e002c0ee80350942114c23c941918822abc9d0804f01ee049c01187bb0bba17948cd806f014e0a0c9668831103e38ac0c4810919f217dc1df80dc8313179411b80d5269e4f22053c0a709da32d2053c09501ba17dc660406f9882179401a84a108a611e434c8833105a01bc19680a6821313b402640a7806a12842298049014e12849d0804f044a0424a21412788f212849d0804f0092078c01280b32536134441686cb015a0894a218075021307942a181fc81ef4e84027810901ee166c04a81270e7e1dd418491b7195a17dc22e80dc824f24ac03a825c82134b342158345125503de6558cb10a12142c65d954516c9028601f81dd2742013c0f580a1016b4e84818804f017a01240568e53016a09dc0c6815500d902869d080350942114c23c94191aa601ec027803f03d610c46578cc30a12144c65a8b9d197100fe01a84a108a611e49d0804f007e028407b807b0212066c1468024821300fc05084a12742013c07b8c4128322abc0d0852d04fa16ec0848b9d2bf2062499187c4821331049d0804f007e068429684a104fa16ec01a845308f215643e393b081ef1efcad89327034102862508dcd006a114c23c941927421fc46a98109024e03dc3b380a081ef4e8401a84a108a611e43f8807b18821714a0c804f01ee1d9c0f0808f00fe069c68b8174834f060412d937f123e24a44738fab0afa51d404a819b018103de9d087f100f6128407b41278942506401a845308f21fc46a993a100f631046788127006a354c9d0807b0942013c1ae808f0766071407bc02301ed049e9d087f100f6169c6808b9d19fa142c0d64109a7421fc403d804f03ce06a42d382531a02330c6788b9d077633f42858b9881ef0ad433b8cb70a5a086201fc03509425064024803f0a5a394c13e80770212091401340778a5a09f4a0e85930b561b5c12587e8807f00d4250845308f250640248503007e01dc49580a780ea02b203bd4a91aa500fe25094190a06098405a84a12742013c2d987bf2b621fc401a845308f250646208aaf009201dc01f80a702f209bc07b814d024e02ca07bd3a1009e05e40d340a78942506401a845308f24e8402785b30f7e56c405a8077007e01d43f88595155e03dc05381ab03c6009495384d1105a1b2c0fe8543288506ae0d58183036e21b447381d3010506ae0bf8118814f077c05780a709da069e9d0804f0b661fc4557817d02322f54419802481ef12849d0804f0b661efcad887f1006a114c23c8c41155e01240a680b301ee077c093d2c303c60a7c09340f7a742013c2d987bf029a1284a0c803508a656c405a8077007e1fc46208aaf029e005403e813f258613b40c18127004a07445fe4077a742))) (q (ReplayFast.packedGroup 6 0x11cc31986070c1a18f402e80910fda023c04e816702020fe40b284db09c61f3c0ad81570e4a1c8c5e9811b0686020204ec051054600a42ab85530435023eaf8806d0fda16cc1318051054600a449580d504522b840ee922b00ea023c1fd859b0179016603695f100b21bcc71d819709fe4c3c387871b014222143e44059851257c4909809700a20a8c014805922da13fc98781992256027c30683d70152027405040a9812e029e028820a813b1c6c387806d0f920274a5e409f812e0144151802900b245b40cc912b0e3e1c3c2998aad08e6027c05082cb0bdd028603695f10b663a2a04fc70f00da57c42d9809700a20a8c01486570ee60d1416e8e8b0e3e030c04ec71b0e1e1f241d38b2e812f57c414986ed00da03cc24b91950dbd018e2fa806281230a8c0148307051e0f5a03cc00f02b501c6074806d00c6024c03e406d80e201b42ca8079015201740b1888503ba023e94b8181011e098c080408fa742001c1fc815702360554047408982aa324404785c503021184ac1407d8112043203cc53325e605a4002805d00460fe40b5406d80e2098c036802300f201740b7807900ba0a8c014806d0dde0a4c0e08059004657c49d0800700fa0fe40ae811b0b364efc0b0929700aa0604b2f808f261e0554115407da742001c03c805d005a098c0368023054600a4377829303820164af8812d027e166c976807d00aa597c27f930f0e3e59442ae83491ece4ca42db846719a101e607a806d84c614cc03882a300520594ae8810100da05e40ab83f900ba1284a21855f0ab61edc0ff406dabe201c4131853302ca574403a81012742001c08d859b01524a5c9cf805d0302065c98c808f00da055403c81dc811f48cc0da4079abe24e8420f87bf1a3e20ec98786f7138501d6127815c80e302fc0c5842902be16c40f4406d87f2043202cc30b062e065c6e7405180d217d40c2402f84b60d7a00dc21d1aba4b4c11740138f7601b2004c02d2615000656c800100a24d8c004852d0b5a46a4a2184a10f1a1fa418b925b0026015424691e508a611642ac809709061784977400980362b640c99291235200e4004802f00f1002656c800100a20154aba925b00061fa4253800880372b643af87cb0036000402893630326016422d80552aea45b492d82770fd21c6c38587190576000c07f80df0296042c094866304b6488c015923f22e221743ce9219244e24c49bf82af02b21afa02cc075011e2b64028852d0b5a46a4273802f029201c402c814a805f0004028802e811f4d8c003402f817e4f6c96a802e80eb4d8c03a800680f30ae400140758546014429685ad2352139c02e8083008a016600184a703f6584200dc00100a20c3c38e87e915b1000602081930b5e164403a852d032a0164000801b02e235da00dc105067a37ba000c059032601449488c59011e0ae403b82750006077429681950b5e4aa40008939293e006cb4d824728860172000c00101f901660c9929118b2023c15c807704ea077429681950b5e4aa403a8591084e206440e8def27b613ec08281d5013e0c7449c92b106e100060008059039e01e42ab831c811f064c03a81770f7e1084a55954101ca57741e483c3047a45b203bc22d071501d62d78193283901ce03d81f901f501469f4820d000601748d485ad041a14b4928805100aa064c250848d23ca1c3c04b92e50ab101be3f8807b182101b66dd825525d62ee442c849d23160314353402f8fd2067c017404fa742013a024c4b3049900be1f880b0802b001c01781dd034601b4024803300224e84270927700ba0054491826900dd01b60038011005e07740d1806d09c200cc02493a1002201744918255007a01be25384db09c60a9c9a7820f01960a5c03785b31066176404e85ed01b648ea037c4a709b6138c153934f052e032c10787c702fa157c7158cef247601ec06d80cd078e0f241f08107083637ba036c0070022134c01781dd09c201744918331025500be017800680d3588c034402fa742012c00884d324ee00140aa825709c200ba01fc4a700920a9cb1194f7052e0aec30385cc805f076402e401d8512081c4979157023a02c400e80d8804f05440c18527111e224c431834f026e4b7c4054021802245b4a1f80c70396537a008c0110046248c03b4011804200440b280b6802349dc002802727420084008803f005e05340e4402f804e0774010814d007e49dc00893a1009e0ae449180f900720ff403682771ca6060401f92770022248c01c802703ba4e8402780f9070200840a683fd2156024442d834f03660ccc06f806d04f609e4088811300b6045c181887f005e1874110402f8022248c06f803f021649dc01390ab007200840a6809110ba4864113937e804f05f4010c01100ba248c013806f007e49dc00893a1009e0ae4010817903523d8403a81e50391008649193a1009e49dc037802701920ae4010802f002a04fc0c88073228a21b403a81dd1d9a00fa03ac67104d2050410040738306149c3389393027a07941a686a2805f01bc01380c9005e01cc8f080b680e7248c15c804c804f00f403b8923006603ac15c86710092009c0f781f3094e4e8407881bb00de0a9c08f804f112a0c84ad681dd27be33fca5d855d0ac2361c05985b3030e01cc03a81f104822c8411b808e80ef004402e406f809200cc153811f0022) (q (ReplayFast.packedGroup 6 0x1c00a805b001e453400380150012003c03f821d001a068c02d807908fe016456b400f801a001c0d1801500b601e400784a7003a0024034803b15e60d1a007c00f001a001c0d1801500b601e4a1f827700aa361c5bf800900d2000c02e8017003e07741fe802100360732010c3fd291a019411f401f80762bcc75d834a802f005400f81752a16488a007c007265a0052003c035001601f4003400b8012020a003c00d001201a4003800b009e003c2e384a109c208c400b8059295601dc8158c3d03ce096c0b5400f801a001c005804f090a003c01c80250005003e00680070016013c242825b004a0082005c9530351001e013803b15e600340048069001608c40b58005277a001c01d8af324462174913800e804f0034013804f002206a4acd805c804f12140428025955a003400480690046129c02f833500f205c400280b700b22ea40a9814703b9003e02c800d001201a4250800f15a601bc03c8001046201cc05c8080801f0024034834709c20184989943f22da003c03c81c30135003645c800b11724f5c001805d09c22adc93e85c5281e095493b800702f600dc004802500fa0034025808300aa3f8c4289227108a575c3148047004e17cc097823b08e1009ea07825529b20772012d3d70006017493b8059072605ec0388027018201f40124027a7ae01c4001805d24ee01641c9800702f6012c10e80b7004b2ebc0a882108037046c00d40098012002c00a805b0056009c01893d70006017422d914d005a07740158027006200249eb800300ba002c012807b00c649f445f839302f6190c191806c804b1fc4015802700624f5c001805d094a01d4014927d117e13840bd85db0c86015c2d58024805b00ac01395110061009e0158005004e05ec01684e110e60e4c45f927d0b8a1284004800b002a13a401e80b703ba0ff40a88355001a080c2ed86431c562f640d885611056018a013c17b005a1384439839300d600ec004800b002a016c274803d008a05ac05b81dd04be0ff4077804d004e01f4117402d80ba000c9eb800900ba000c005802b002a00b415c92ed027d00ae004800b009600ac02e8015007a0104017884d10ae08fc91181dd023205aa017c009001621ac00a402b802a010c0998003002a08fca3e80988013013c0038171005e0174015957b09da238c42980490012134c29c80ec8013000422d80030046242c027800700860022024c02f00ba000c22d802b09da013c00080231216001c021804909a60022024c02f00ba000c2538023009e001c0b88043233e01443e38d370ac21654290802b009201143e6804680a3116c017805d0006129c0b8800100a2140ca14830080a3077422d802f00ba000c0b8919f009e11f425388b9121e00040288521008e158403395530d3a049444440518006008c028802b09da02dc0a98be080a3013c0038001027e01440eb402f810e49f42e2803b117205c402780070002116c025803d008200145ff802f001a01142ed85e3042a087a043c03d008208c40b5408580060172010c0030215003e007802080df003c0374073801e01ca040c00f03c50096007802480fb003c0fc407b801e07aa001c00f000501e600780c680ef003c03d4075801e050a038c00f0df501b600780a480c7003c2184061801e09d202cc00f0469012e007804a8063003c01840578aba58c42ad401780ee003e00782b9001e0b3c00780170046029a00bc00f00c2005a00ec48500bd005e00e80170a4e003c01193a1000e0114041867502c6011a00bc057002e4e8405d914d00c2003a02bc07527421114242801d001e129c151802900b2017c05f805680b3003c00e82cf00b1017e9708aad287e2dfc0c3812080b3003c011806d01d10076007801d002e02bc02c810300c60b3c09a405982fe003c1518029068d0076007802301ba4e84003885511b2007404a94f900c2021200ec859231605fc007802300b24e8400386f3003a040c0339279038e04ec26985c51efe54cc220805f026a16540ee811b01110076981800f803a003c015c0010099003e005802b00b205ac045800e805701640b583f900ba01c400e802b22be0212015c0592742001c0158075029e023442d834f02360a4c8b68181036a169c00e804d03da011a038c017016e01c4005401d80f201f4041801d00ea01640b580872742001c09c8663008901f692b807980ea01b40054075802e02da00ec0bf003901c69d0800700b200ac0a7939880db01640a793a1000e00ac2938c510306048a02bc5650046005c02b4063a8fa016200ec01700390166131800480a319d40c6401784c6001400b8263110a077403693a1000e00ac028802315f601740b78155011a216c1a792970302066c1fc815b035e0572028c263252e062c028833500f1014600b9297031601740cd81812742001c0158263110a077419a807502de05541bf81ae802f243c08a853309420ad413180e9002e0434007c00f0089005e29984a1056a01441448059054600a49d092ab26f60994338801706c64c140a284d9075d0166055809700b2018c37980e92742001caf8805f04c6020403e4063812e016403180e900da4e8400395f10b66017c131809300e202069df810080c701b403180d680f301b405e807901ad016602a809700a201b415180292742001caf885b304c6016456792e108e2) (ReplayFast.packedGroup 3 0x16003402e800300824f5c006805d0006001c00480690ce2038c0008cef159e10fa000c001001a017400182b901c61b540c3801100f22dfa000c00724e602140b888b9000e49cc0008055001e05cc566804b0026063c8b6827700ba001400a4013894e4c3c27f94d1073d0016003800900d200640ee805307fe0ac4447885725d60012007c00724e600040078067002500460118007001201a4008803308ee138c26d8251007d004e0b684a7002a06fc0ed85b1002500560b88007001201a46948046801f001c051800100ce039c07f81710409003693980078096)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41776 : (runProg 6 (evenMask 217) (s41776,get4 s41776 0) p41776).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1081 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1086 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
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
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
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
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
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
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3934 := (m.poolC true [35] [4, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [47] [4, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [4, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4093 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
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
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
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
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5942 := (m.poolC false [53] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 29] [58] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 51] [58] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 53] [58] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 46] [58] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 53] [58] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h18 h36 h38 h44 h56 h71 h74 h82 h85 h103 h104 h108 h110
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have good : Claims4 f s41776 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3277,Z7459,(R u1 Z3 1)⟩,⟨(R u91 Z967 91),Z4320,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1622,Z5277,Z1622,Z1622⟩,⟨Z2616,Z6551,Z2616,Z2616⟩⟩,⟨⟨Z191,Z3515,Z7647,Z191⟩,⟨(R Z1173 u7 7),Z4652,(R Z1173 u7 7),(R Z1173 u7 7)⟩,⟨(R Z1868 u108 108),(R Z5545 u36 36),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2760,(R Z6785 u104 104),Z2760,Z2760⟩⟩,⟨⟨(R u91 Z544 91),Z3750,Z7794,(R u91 Z544 91)⟩,⟨(R u27 Z1363 27),(R Z4850 u8 8),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R Z2220 u108 108),(R Z5847 u56 56),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R Z2911 u104 104),Z6942,(R Z2911 u104 104),(R Z2911 u104 104)⟩⟩,⟨⟨Z724,(R Z4004 u8 8),Z724,Z724⟩,⟨Z1513,Z5030,Z1513,Z1513⟩,⟨Z2415,(R (R Z6294 u18 18) u82 82),Z2415,Z2415⟩,⟨(R u57 Z3116 57),Z7333,(R u57 Z3116 57),(R u57 Z3116 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3301,(R (R Z7501 u18 18) u82 82),(R u65 Z31 65)⟩,⟨(R Z1013 u18 18),Z4416,(R Z1013 u18 18),(R Z1013 u18 18)⟩,⟨Z1648,(R (R Z5378 u36 36) u56 56),Z1648,Z1648⟩,⟨Z2651,Z6591,Z2651,Z2651⟩⟩,⟨⟨(R Z298 u69 69),Z3569,Z7683,(R Z298 u69 69)⟩,⟨(R u71 Z1194 71),(R Z4716 u56 56),(R u71 Z1194 71),(R u71 Z1194 71)⟩,⟨(R u110 (R u101 Z1936 101) 110),Z5693,(R u110 (R u101 Z1936 101) 110),(R u110 (R u101 Z1936 101) 110)⟩,⟨Z2796,Z6819,Z2796,Z2796⟩⟩,⟨⟨Z596,Z3811,Z7850,Z596⟩,⟨(R u91 Z1393 91),(R Z4876 u8 8),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2276,Z5954,Z2276,Z2276⟩,⟨(R u121 Z2943 121),Z6973,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z773,Z4052,Z773,Z773⟩,⟨Z1532,Z5062,Z1532,Z1532⟩,⟨Z2445,Z6346,Z2445,Z2445⟩,⟨(R Z3179 u46 46),Z7361,(R Z3179 u46 46),(R Z3179 u46 46)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3317,(R (R Z7521 u18 18) u82 82),(R u1 Z91 1)⟩,⟨(R u85 Z1073 85),Z4512,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5431,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2684,(R Z6625 u104 104),Z2684,Z2684⟩⟩,⟨⟨Z390,Z3614,Z7730,Z390⟩,⟨Z1235,(R (R Z4764 u8 8) u56 56),Z1235,Z1235⟩,⟨(R (R (R Z2036 u8 8) u36 36) u56 56),(R Z5743 u56 56),(R (R (R Z2036 u8 8) u36 36) u56 56),(R (R (R Z2036 u8 8) u36 36) u56 56)⟩,⟨(R Z2829 u56 56),(R Z6848 u104 104),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨Z656,Z3858,Z656,Z656⟩,⟨(R u91 Z1425 91),Z4929,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u110 Z2358 110),Z6038,(R u110 Z2358 110),(R u110 Z2358 110)⟩,⟨(R u121 Z2975 121),(R Z7001 u104 104),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z807,Z4148,Z807,Z807⟩,⟨Z1548,Z5100,Z1548,Z1548⟩,⟨(R u121 Z2529 121),(R (R Z6384 u18 18) u82 82),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨(R u110 Z3201 110),(R (R Z7399 u18 18) u82 82),(R u110 Z3201 110),(R u110 Z3201 110)⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3441,(R (R (R Z7543 u18 18) u82 82) u104 104),(R (R Z164 u8 8) u36 36)⟩,⟨(R u85 Z1123 85),(R (R Z4576 u36 36) u56 56),(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R Z1787 u36 36),Z5473,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2700,Z6722,Z2700,Z2700⟩⟩,⟨⟨(R u74 Z499 74),Z3649,Z7764,(R u74 Z499 74)⟩,⟨Z1251,(R Z4799 u8 8),Z1251,Z1251⟩,⟨(R u110 (R u74 Z2161 74) 110),(R Z5780 u36 36),(R u110 (R u74 Z2161 74) 110),(R u110 (R u74 Z2161 74) 110)⟩,⟨(R Z2857 u103 103),Z6883,(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨(R u74 Z702 74),Z3882,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u85 Z1487 85),Z4984,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R u110 Z2380 110),Z6084,(R u110 Z2380 110),(R u110 Z2380 110)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7293 u18 18) u82 82),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z823,Z4244,Z823,Z823⟩,⟨(R u91 Z1580 91),(R Z5149 u36 36),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2579,Z6460,Z2579,Z2579⟩,⟨Z3246,Z7434,Z3246,Z3246⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z3288 u56 56),(R Z7465 u104 104),(R u1 Z8 1)⟩,⟨(R u91 Z977 91),Z4352,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1629,Z5297,Z1629,Z1629⟩,⟨Z2626,Z6558,Z2626,Z2626⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3539,(R Z7652 u104 104),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u85 (R u71 Z1177 71) 85),Z4668,(R u85 (R u71 Z1177 71) 85),(R u85 (R u71 Z1177 71) 85)⟩,⟨(R u37 Z1879 37),Z5596,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R (R Z2777 u38 38) u56 56),Z6791,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨(R u91 Z554 91),Z3756,(R Z7809 u104 104),(R u91 Z554 91)⟩,⟨(R u91 Z1380 91),(R Z4854 u8 8),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u44 Z2226 44),Z5851,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u121 Z2930 121),(R (R Z6947 u18 18) u82 82),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z749 u7 7),(R (R Z4012 u8 8) u36 36),(R Z749 u7 7),(R Z749 u7 7)⟩,⟨Z1517,Z5035,Z1517,Z1517⟩,⟨Z2427,Z6309,Z2427,Z2427⟩,⟨(R u121 Z3137 121),Z7340,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩⟩,⟨⟨⟨Z35,Z3305,(R (R Z7507 u18 18) u82 82),Z35⟩,⟨Z1032,Z4452,Z1032,Z1032⟩,⟨Z1652,Z5387,Z1652,Z1652⟩,⟨(R (R Z2670 u36 36) u56 56),Z6600,(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩⟩,⟨⟨(R u71 Z343 71),Z3575,Z7693,(R u71 Z343 71)⟩,⟨Z1206,Z4728,Z1206,Z1206⟩,⟨(R u110 (R u101 Z1940 101) 110),(R (R Z5713 u36 36) u56 56),(R u110 (R u101 Z1940 101) 110),(R u110 (R u101 Z1940 101) 110)⟩,⟨Z2801,Z6829,Z2801,Z2801⟩⟩,⟨⟨Z608,Z3817,Z608,Z608⟩,⟨(R u27 Z1397 27),(R Z4888 u8 8),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u37 Z2296 37),(R (R Z5974 u18 18) u82 82),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u57 Z2947 57),Z6980,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z781,(R Z4084 u36 36),Z781,Z781⟩,⟨Z1536,(R Z5078 u36 36),Z1536,Z1536⟩,⟨Z2455,(R (R Z6360 u18 18) u82 82),Z2455,Z2455⟩,⟨Z3186,Z7367,Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3341,(R (R Z7527 u18 18) u82 82),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u85 Z1086 85),Z4528,(R u85 Z1086 85),(R u85 Z1086 85)⟩,⟨(R (R Z1734 u36 36) u38 38),Z5443,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2688,Z6686,Z2688,Z2688⟩⟩,⟨⟨Z406,Z3619,Z7738,Z406⟩,⟨Z1239,(R Z4776 u8 8),Z1239,Z1239⟩,⟨(R u57 Z2076 57),(R (R Z5757 u36 36) u56 56),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨Z2834,Z6855,Z2834,Z2834⟩⟩,⟨⟨(R Z669 u69 69),Z3862,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1429 91),Z4944,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u110 Z2367 110),(R (R Z6046 u18 18) u82 82),(R u110 Z2367 110),(R u110 Z2367 110)⟩,⟨(R u121 Z2979 121),Z7007,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z811,Z4164,Z811,Z811⟩,⟨Z1552,(R Z5123 u56 56),Z1552,Z1552⟩,⟨Z2552,(R (R Z6388 u18 18) u82 82),Z2552,Z2552⟩,⟨Z3206,(R (R (R Z7403 u18 18) u82 82) u104 104),Z3206,Z3206⟩⟩⟩,⟨⟨⟨Z175,Z3463,(R (R Z7558 u18 18) u82 82),Z175⟩,⟨(R u85 Z1130 85),Z4592,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨Z1811,Z5485,Z1811,Z1811⟩,⟨(R u37 Z2714 37),Z6728,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R u74 Z506 74),Z3665,(R Z7771 u104 104),(R u74 Z506 74)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z4803 u8 8) u36 36),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u44 Z2171 44),Z5789,(R u44 Z2171 44),(R u44 Z2171 44)⟩,⟨Z2889,Z6923,Z2889,Z2889⟩⟩,⟨⟨(R u110 Z706 110),Z3888,(R u110 Z706 110),(R u110 Z706 110)⟩,⟨Z1501,Z5011,Z1501,Z1501⟩,⟨Z2386,Z6098,Z2386,Z2386⟩,⟨Z3074,Z7303,Z3074,Z3074⟩⟩,⟨⟨Z827,Z4264,Z827,Z827⟩,⟨(R u91 Z1590 91),(R Z5154 u36 36),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2589 u82 82),Z6494,(R Z2589 u82 82),(R Z2589 u82 82)⟩,⟨Z3259,Z7442,Z3259,Z3259⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3293,Z7480,(R u1 Z18 1)⟩,⟨Z985,Z4368,Z985,Z985⟩,⟨Z1636,(R Z5323 u56 56),Z1636,Z1636⟩,⟨Z2639,Z6568,Z2639,Z2639⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3547,Z7658,(R (R Z271 u8 8) u38 38)⟩,⟨Z1183,Z4684,Z1183,Z1183⟩,⟨(R (R u37 Z1888 37) u38 38),(R Z5610 u36 36),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2781,(R (R Z6796 u18 18) u82 82),Z2781,Z2781⟩⟩,⟨⟨Z560,Z3780,(R Z7813 u104 104),Z560⟩,⟨(R u91 Z1384 91),(R Z4858 u8 8),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u44 Z2233 44),Z5855,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z2934 121),(R (R (R Z6951 u18 18) u82 82) u104 104),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u71 Z758 71),(R Z4028 u8 8),(R u71 Z758 71),(R u71 Z758 71)⟩,⟨Z1522,Z5039,Z1522,Z1522⟩,⟨(R Z2433 u103 103),(R Z6317 u104 104),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨(R u121 Z3144 121),Z7349,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3309,(R (R Z7511 u18 18) u82 82),(R u65 Z62 65)⟩,⟨(R Z1036 u82 82),Z4468,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨Z1656,(R Z5399 u56 56),Z1656,Z1656⟩,⟨Z2675,(R Z6612 u104 104),Z2675,Z2675⟩⟩,⟨⟨(R (R u71 (R Z350 u69 69) 71) u103 103),Z3591,Z7700,(R (R u71 (R Z350 u69 69) 71) u103 103)⟩,⟨(R (R Z1225 u8 8) u56 56),(R Z4744 u8 8),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u37 Z1961 37),Z5725,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2805,Z6836,Z2805,Z2805⟩⟩,⟨⟨Z622,Z3824,Z622,Z622⟩,⟨(R u27 Z1401 27),(R Z4895 u8 8),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u110 (R u101 Z2310 101) 110),(R Z5998 u104 104),(R u110 (R u101 Z2310 101) 110),(R u110 (R u101 Z2310 101) 110)⟩,⟨(R u57 Z2951 57),Z6988,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z796,Z4095,Z796,Z796⟩,⟨Z1540,Z5086,Z1540,Z1540⟩,⟨(R u110 Z2477 110),(R (R Z6365 u18 18) u82 82),(R u110 Z2477 110),(R u110 Z2477 110)⟩,⟨Z3193,(R Z7373 u104 104),Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3357,(R (R (R Z7531 u18 18) u82 82) u104 104),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z4544,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨Z1759,(R Z5454 u36 36),Z1759,Z1759⟩,⟨Z2692,Z6700,Z2692,Z2692⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3635,(R Z7744 u104 104),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1243,(R Z4783 u8 8),Z1243,Z1243⟩,⟨Z2112,(R Z5768 u36 36),Z2112,Z2112⟩,⟨Z2841,(R Z6862 u104 104),Z2841,Z2841⟩⟩,⟨⟨Z674,Z3873,Z674,Z674⟩,⟨Z1457,Z4957,Z1457,Z1457⟩,⟨(R u110 Z2371 110),Z6060,(R u110 Z2371 110),(R u110 Z2371 110)⟩,⟨Z2998,(R Z7013 u104 104),Z2998,Z2998⟩⟩,⟨⟨Z815,Z4184,Z815,Z815⟩,⟨(R u27 Z1559 27),Z5135,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R Z2563 u18 18),(R (R Z6392 u18 18) u82 82),(R Z2563 u18 18),(R Z2563 u18 18)⟩,⟨Z3233,(R (R Z7409 u18 18) u82 82),Z3233,Z3233⟩⟩⟩,⟨⟨⟨Z183,Z3471,(R (R Z7562 u18 18) u82 82),Z183⟩,⟨Z1137,Z4612,Z1137,Z1137⟩,⟨(R Z1817 u103 103),(R Z5495 u56 56),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u101 (R u85 Z2736 85) 101),Z6768,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨(R u74 Z510 74),Z3690,(R Z7775 u104 104),(R u74 Z510 74)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z4827 u8 8),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2181,(R Z5811 u56 56),Z2181,Z2181⟩,⟨Z2896,Z6929,Z2896,Z2896⟩⟩,⟨⟨(R u110 (R u74 Z710 74) 110),(R Z3958 u56 56),(R u110 (R u74 Z710 74) 110),(R u110 (R u74 Z710 74) 110)⟩,⟨Z1505,(R Z5018 u36 36),Z1505,Z1505⟩,⟨Z2394,Z6258,Z2394,Z2394⟩,⟨Z3100,(R (R Z7310 u18 18) u82 82),Z3100,Z3100⟩⟩,⟨⟨(R u65 Z872 65),Z4284,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u91 Z1597 91),Z5180,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2593 u82 82),(R Z6504 u104 104),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3264,Z7449,Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3297,Z7485,(R u65 Z23 65)⟩,⟨Z999,Z4396,Z999,Z999⟩,⟨Z1643,(R Z5374 u36 36),Z1643,Z1643⟩,⟨Z2645,(R Z6572 u104 104),Z2645,Z2645⟩⟩,⟨⟨(R Z294 u69 69),Z3563,(R Z7664 u104 104),(R Z294 u69 69)⟩,⟨(R u85 (R u71 Z1188 71) 85),Z4700,(R u85 (R u71 Z1188 71) 85),(R u85 (R u71 Z1188 71) 85)⟩,⟨(R u101 Z1898 101),Z5656,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2792,(R (R Z6802 u18 18) u82 82),Z2792,Z2792⟩⟩,⟨⟨Z582,Z3789,(R Z7817 u104 104),Z582⟩,⟨(R u91 Z1389 91),(R (R Z4863 u8 8) u36 36),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u44 Z2242 44),(R Z5869 u56 56),(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 Z2939 121),(R (R Z6957 u18 18) u82 82),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u71 Z764 71),(R (R Z4036 u8 8) u56 56),(R u71 Z764 71),(R u71 Z764 71)⟩,⟨Z1528,(R Z5051 u56 56),Z1528,Z1528⟩,⟨(R u44 Z2441 44),Z6330,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3160,Z7357,Z3160,Z3160⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3313,(R (R Z7517 u18 18) u82 82),(R u65 Z68 65)⟩,⟨Z1040,Z4496,Z1040,Z1040⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5410,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2679,(R Z6619 u104 104),Z2679,Z2679⟩⟩,⟨⟨(R u71 Z382 71),Z3599,Z7704,(R u71 Z382 71)⟩,⟨Z1231,(R Z4757 u8 8),Z1231,Z1231⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),(R Z5734 u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,⟨Z2824,Z6843,Z2824,Z2824⟩⟩,⟨⟨Z642,Z3835,Z642,Z642⟩,⟨(R u91 Z1421 91),Z4910,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u101 Z2317 101),Z6022,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u57 Z2955 57),Z6997,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z802 u8 8),Z4112,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1544,(R Z5092 u36 36),Z1544,Z1544⟩,⟨(R u121 Z2516 121),(R (R (R Z6370 u18 18) u82 82) u104 104),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3197,Z7389,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3375,(R (R Z7537 u18 18) u82 82),(R u65 Z130 65)⟩,⟨Z1110,(R Z4560 u36 36),Z1110,Z1110⟩,⟨Z1763,Z5463,Z1763,Z1763⟩,⟨Z2696,Z6715,Z2696,Z2696⟩⟩,⟨⟨(R u74 Z489 74),Z3642,Z7759,(R u74 Z489 74)⟩,⟨Z1247,(R Z4793 u8 8),Z1247,Z1247⟩,⟨(R u110 Z2148 110),(R Z5774 u36 36),(R u110 Z2148 110),(R u110 Z2148 110)⟩,⟨Z2850,Z6878,Z2850,Z2850⟩⟩,⟨⟨(R Z695 u46 46),Z3877,(R Z695 u46 46),(R Z695 u46 46)⟩,⟨(R u85 Z1475 85),Z4970,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R u110 Z2376 110),Z6068,(R u110 Z2376 110),(R u110 Z2376 110)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7029,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z819,(R Z4216 u36 36),Z819,Z819⟩,⟨(R u27 Z1566 27),(R Z5144 u56 56),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2568,(R (R Z6400 u18 18) u82 82),Z2568,Z2568⟩,⟨Z3239,(R Z7426 u104 104),Z3239,Z3239⟩⟩⟩,⟨⟨⟨Z187,Z3483,(R (R Z7566 u18 18) u82 82),Z187⟩,⟨Z1155,(R Z4636 u56 56),Z1155,Z1155⟩,⟨Z1860,Z5506,Z1860,Z1860⟩,⟨(R u101 (R u85 Z2745 85) 101),(R (R Z6779 u18 18) u82 82),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨(R u27 Z522 27),Z3696,Z7790,(R u27 Z522 27)⟩,⟨(R u74 Z1345 74),(R (R Z4845 u8 8) u56 56),(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨Z2211,(R Z5828 u56 56),Z2211,Z2211⟩,⟨(R Z2906 u104 104),Z6936,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u74 Z714 74),(R Z3988 u8 8),(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1509,Z5026,Z1509,Z1509⟩,⟨Z2404,Z6282,Z2404,Z2404⟩,⟨Z3105,(R (R Z7316 u18 18) u82 82),Z3105,Z3105⟩⟩,⟨⟨(R u27 Z941 27),(R Z4300 u56 56),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1609,(R Z5189 u56 56),Z1609,Z1609⟩,⟨Z2601,(R Z6538 u104 104),Z2601,Z2601⟩,⟨Z3270,(R Z7453 u104 104),Z3270,Z3270⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3280,Z7460,(R u1 Z4 1)⟩,⟨(R u91 Z970 91),Z4328,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1623,Z5282,Z1623,Z1623⟩,⟨Z2618,Z6552,Z2618,Z2618⟩⟩,⟨⟨Z192,Z3528,Z7648,Z192⟩,⟨(R (R Z1174 u7 7) u21 21),Z4656,(R (R Z1174 u7 7) u21 21),(R (R Z1174 u7 7) u21 21)⟩,⟨(R (R Z1869 u104 104) u108 108),Z5587,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨Z2771,Z6788,Z2771,Z2771⟩⟩,⟨⟨(R u91 Z546 91),Z3752,Z7795,(R u91 Z546 91)⟩,⟨(R u27 Z1377 27),(R Z4851 u8 8),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2221 u108 108),(R Z5848 u56 56),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u57 Z2914 57),Z6943,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z728,(R Z4005 u8 8),Z728,Z728⟩,⟨Z1514,(R Z5032 u56 56),Z1514,Z1514⟩,⟨Z2418,(R (R Z6295 u18 18) u82 82),Z2418,Z2418⟩,⟨(R u57 Z3117 57),Z7334,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3302,(R (R Z7502 u18 18) u82 82),(R u65 Z32 65)⟩,⟨Z1021,Z4428,Z1021,Z1021⟩,⟨Z1649,(R Z5379 u36 36),Z1649,Z1649⟩,⟨Z2656,Z6592,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z331 71),Z3570,Z7688,(R u71 Z331 71)⟩,⟨Z1201,(R Z4719 u56 56),Z1201,Z1201⟩,⟨(R u101 Z1937 101),Z5700,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2797,Z6820,Z2797,Z2797⟩⟩,⟨⟨(R u74 Z602 74),Z3813,Z7851,(R u74 Z602 74)⟩,⟨Z1394,(R (R Z4879 u8 8) u56 56),Z1394,Z1394⟩,⟨(R u37 Z2287 37),Z5956,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u121 Z2944 121),(R Z6974 u104 104),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z777,Z4060,Z777,Z777⟩,⟨Z1533,Z5067,Z1533,Z1533⟩,⟨(R u44 Z2452 44),(R (R Z6354 u18 18) u82 82),(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3180,(R Z7362 u104 104),Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3322,(R (R Z7522 u18 18) u82 82),(R u1 Z92 1)⟩,⟨(R u85 Z1077 85),(R Z4516 u36 36),(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5432,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2685,(R Z6626 u104 104),Z2685,Z2685⟩⟩,⟨⟨Z393,Z3615,(R Z7733 u104 104),Z393⟩,⟨Z1236,(R Z4765 u8 8),Z1236,Z1236⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R Z5747 u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R Z2830 u56 56),Z6851,(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨Z660,Z3859,Z660,Z660⟩,⟨(R u91 Z1426 91),Z4930,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u110 Z2359 110),Z6042,(R u110 Z2359 110),(R u110 Z2359 110)⟩,⟨(R u121 Z2976 121),Z7004,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z808,(R Z4152 u36 36),Z808,Z808⟩,⟨Z1549,(R Z5111 u56 56),Z1549,Z1549⟩,⟨Z2537,(R (R Z6385 u18 18) u82 82),Z2537,Z2537⟩,⟨Z3202,(R (R Z7400 u18 18) u82 82),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3443,(R (R (R Z7544 u18 18) u82 82) u104 104),(R (R Z166 u8 8) u36 36)⟩,⟨(R u85 Z1124 85),(R Z4580 u36 36),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R Z1788 u36 36),Z5474,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u37 Z2703 37),(R Z6723 u104 104),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u74 Z500 74),Z3651,Z7766,(R u74 Z500 74)⟩,⟨Z1252,(R Z4800 u8 8),Z1252,Z1252⟩,⟨(R u110 (R u74 Z2162 74) 110),(R (R Z5783 u36 36) u56 56),(R u110 (R u74 Z2162 74) 110),(R u110 (R u74 Z2162 74) 110)⟩,⟨(R Z2858 u103 103),(R (R Z6918 u18 18) u82 82),(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨(R u74 Z703 74),Z3883,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u85 Z1493 85),Z4995,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R u110 Z2381 110),Z6090,(R u110 Z2381 110),(R u110 Z2381 110)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7297,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z824,Z4248,Z824,Z824⟩,⟨(R u91 Z1584 91),(R Z5150 u36 36),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2581,(R Z6464 u104 104),Z2581,Z2581⟩,⟨Z3247,Z7435,Z3247,Z3247⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z3290 u56 56),(R Z7466 u104 104),(R u1 Z9 1)⟩,⟨(R u91 Z979 91),(R Z4356 u56 56),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1631,(R Z5309 u56 56),Z1631,Z1631⟩,⟨Z2627,Z6562,Z2627,Z2627⟩⟩,⟨⟨Z247,Z3540,Z7655,Z247⟩,⟨(R u85 Z1178 85),Z4672,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u37 Z1880 37),Z5601,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R Z2778 u38 38),Z6792,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u91 Z555 91),Z3763,(R Z7810 u104 104),(R u91 Z555 91)⟩,⟨(R u91 Z1381 91),(R (R Z4855 u8 8) u56 56),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u44 Z2227 44),Z5852,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u121 Z2931 121),(R (R Z6948 u18 18) u82 82),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u71 Z752 71),(R Z4016 u8 8),(R u71 Z752 71),(R u71 Z752 71)⟩,⟨Z1518,Z5036,Z1518,Z1518⟩,⟨(R Z2429 u103 103),Z6310,(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨(R u121 Z3138 121),Z7341,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3306,(R (R Z7508 u18 18) u82 82),(R u1 Z36 1)⟩,⟨Z1033,(R Z4456 u56 56),Z1033,Z1033⟩,⟨Z1653,Z5392,Z1653,Z1653⟩,⟨(R (R Z2672 u36 36) u56 56),(R Z6609 u104 104),(R (R Z2672 u36 36) u56 56),(R (R Z2672 u36 36) u56 56)⟩⟩,⟨⟨(R u71 (R Z347 u69 69) 71),Z3577,Z7694,(R u71 (R Z347 u69 69) 71)⟩,⟨Z1212,Z4732,Z1212,Z1212⟩,⟨(R u101 Z1941 101),Z5718,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2802,Z6830,Z2802,Z2802⟩⟩,⟨⟨(R Z616 u108 108),Z3818,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u27 Z1398 27),(R (R Z4890 u8 8) u56 56),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2299 u46 46),(R (R Z5976 u18 18) u82 82),(R Z2299 u46 46),(R Z2299 u46 46)⟩,⟨(R u57 Z2948 57),Z6982,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z783,Z4088,Z783,Z783⟩,⟨Z1537,Z5082,Z1537,Z1537⟩,⟨(R u110 Z2464 110),(R (R Z6361 u18 18) u82 82),(R u110 Z2464 110),(R u110 Z2464 110)⟩,⟨(R u110 Z3187 110),Z7368,(R u110 Z3187 110),(R u110 Z3187 110)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3351,(R (R Z7528 u18 18) u82 82),(R u65 Z116 65)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z4532,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5450 u56 56),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2689,Z6688,Z2689,Z2689⟩⟩,⟨⟨(R u1 Z417 1),Z3620,Z7739,(R u1 Z417 1)⟩,⟨Z1240,(R Z4777 u8 8),Z1240,Z1240⟩,⟨(R u121 Z2093 121),(R Z5761 u36 36),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2836,(R Z6858 u104 104),Z2836,Z2836⟩⟩,⟨⟨(R Z670 u69 69),Z3864,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1430 91),Z4945,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u110 Z2368 110),(R (R Z6047 u18 18) u82 82),(R u110 Z2368 110),(R u110 Z2368 110)⟩,⟨(R u121 Z2980 121),Z7008,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z812,Z4172,Z812,Z812⟩,⟨Z1553,Z5127,Z1553,Z1553⟩,⟨Z2553,(R (R Z6389 u18 18) u82 82),Z2553,Z2553⟩,⟨Z3211,(R (R Z7406 u18 18) u82 82),Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z176,Z3465,(R (R Z7559 u18 18) u82 82),Z176⟩,⟨(R u85 Z1131 85),Z4596,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R Z1812 u103 103),(R Z5490 u56 56),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u101 Z2729 101),Z6729,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u74 Z507 74),Z3668,(R Z7772 u104 104),(R u74 Z507 74)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z4809 u8 8) u56 56),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u44 Z2172 44),(R Z5792 u56 56),(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨Z2890,(R Z6924 u104 104),Z2890,Z2890⟩⟩,⟨⟨(R u110 Z707 110),Z3891,(R u110 Z707 110),(R u110 Z707 110)⟩,⟨Z1502,(R Z5013 u36 36),Z1502,Z1502⟩,⟨Z2388,Z6234,Z2388,Z2388⟩,⟨Z3089,Z7304,Z3089,Z3089⟩⟩,⟨⟨Z829,Z4268,Z829,Z829⟩,⟨(R u91 Z1591 91),Z5159,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2590 u82 82),Z6496,(R Z2590 u82 82),(R Z2590 u82 82)⟩,⟨Z3260,Z7444,Z3260,Z3260⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3294,Z7481,(R u65 Z19 65)⟩,⟨Z989,Z4372,Z989,Z989⟩,⟨Z1640,Z5361,Z1640,Z1640⟩,⟨Z2641,(R Z6569 u104 104),Z2641,Z2641⟩⟩,⟨⟨(R Z272 u38 38),Z3548,Z7659,(R Z272 u38 38)⟩,⟨(R u71 Z1184 71),Z4688,(R u71 Z1184 71),(R u71 Z1184 71)⟩,⟨(R u101 Z1890 101),(R Z5611 u36 36),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2784,(R (R Z6797 u18 18) u82 82),Z2784,Z2784⟩⟩,⟨⟨Z565,Z3783,(R Z7814 u104 104),Z565⟩,⟨(R u91 Z1385 91),(R (R Z4859 u8 8) u36 36),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u44 Z2235 44),Z5856,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u121 Z2935 121),(R (R Z6954 u18 18) u82 82),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u71 Z759 71),(R Z4032 u8 8),(R u71 Z759 71),(R u71 Z759 71)⟩,⟨Z1524,Z5040,Z1524,Z1524⟩,⟨(R Z2434 u103 103),(R Z6318 u104 104),(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨(R u121 Z3150 121),Z7350,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3310,(R (R Z7512 u18 18) u82 82),(R u74 (R u65 Z63 65) 74)⟩,⟨(R Z1037 u82 82),Z4472,(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨Z1657,Z5401,Z1657,Z1657⟩,⟨Z2676,(R Z6616 u104 104),Z2676,Z2676⟩⟩,⟨⟨(R (R u71 (R Z352 u69 69) 71) u103 103),Z3593,Z7701,(R (R u71 (R Z352 u69 69) 71) u103 103)⟩,⟨(R (R Z1227 u8 8) u56 56),(R Z4752 u8 8),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u37 Z1969 37),Z5727,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2806,Z6837,Z2806,Z2806⟩⟩,⟨⟨Z625,Z3825,Z625,Z625⟩,⟨(R u27 Z1402 27),(R (R Z4898 u8 8) u56 56),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u110 (R u101 Z2311 101) 110),(R Z6000 u104 104),(R u110 (R u101 Z2311 101) 110),(R u110 (R u101 Z2311 101) 110)⟩,⟨(R u57 Z2952 57),Z6992,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z798 u8 8),Z4096,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1541,Z5089,Z1541,Z1541⟩,⟨(R (R Z2486 u104 104) u108 108),(R (R Z6366 u18 18) u82 82),(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,⟨(R u110 Z3194 110),(R Z7374 u104 104),(R u110 Z3194 110),(R u110 Z3194 110)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3359,(R (R Z7534 u18 18) u82 82),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z4548,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨Z1760,Z5457,Z1760,Z1760⟩,⟨Z2693,Z6702,Z2693,Z2693⟩⟩,⟨⟨(R u65 Z447 65),Z3637,(R Z7745 u104 104),(R u65 Z447 65)⟩,⟨Z1244,(R Z4784 u8 8),Z1244,Z1244⟩,⟨Z2117,(R (R Z5770 u36 36) u56 56),Z2117,Z2117⟩,⟨Z2843,Z6874,Z2843,Z2843⟩⟩,⟨⟨Z679,Z3874,Z679,Z679⟩,⟨(R Z1469 u21 21),Z4958,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R u110 Z2372 110),Z6062,(R u110 Z2372 110),(R u110 Z2372 110)⟩,⟨Z2999,(R Z7014 u104 104),Z2999,Z2999⟩⟩,⟨⟨Z816,Z4188,Z816,Z816⟩,⟨(R u27 Z1560 27),(R Z5138 u36 36),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2564 u18 18),(R (R Z6394 u18 18) u82 82),(R Z2564 u18 18),(R Z2564 u18 18)⟩,⟨Z3234,(R (R Z7410 u18 18) u82 82),Z3234,Z3234⟩⟩⟩,⟨⟨⟨Z184,Z3472,(R (R Z7563 u18 18) u82 82),Z184⟩,⟨Z1141,Z4616,Z1141,Z1141⟩,⟨Z1847,Z5496,Z1847,Z1847⟩,⟨(R u101 Z2738 101),Z6770,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u74 Z511 74),Z3691,Z7787,(R u74 Z511 74)⟩,⟨Z1307,(R (R Z4834 u8 8) u56 56),Z1307,Z1307⟩,⟨Z2188,(R Z5813 u56 56),Z2188,Z2188⟩,⟨Z2898,Z6930,Z2898,Z2898⟩⟩,⟨⟨Z711,(R Z3976 u8 8),Z711,Z711⟩,⟨Z1506,Z5021,Z1506,Z1506⟩,⟨Z2398,(R Z6262 u104 104),Z2398,Z2398⟩,⟨(R Z3101 u108 108),(R (R Z7311 u18 18) u82 82),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4288,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u91 Z1598 91),Z5182,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2594,Z6524,Z2594,Z2594⟩,⟨Z3265,Z7450,Z3265,Z3265⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3298,Z7486,(R u65 Z25 65)⟩,⟨Z1006,Z4404,Z1006,Z1006⟩,⟨Z1645,(R Z5375 u36 36),Z1645,Z1645⟩,⟨Z2646,Z6582,Z2646,Z2646⟩⟩,⟨⟨(R Z295 u69 69),Z3564,(R Z7665 u104 104),(R Z295 u69 69)⟩,⟨(R u85 Z1189 85),Z4704,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u101 Z1899 101),(R Z5659 u56 56),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2793,(R (R Z6803 u18 18) u82 82),Z2793,Z2793⟩⟩,⟨⟨(R u44 Z583 44),Z3792,Z7844,(R u44 Z583 44)⟩,⟨(R u91 Z1390 91),(R (R (R Z4864 u8 8) u36 36) u56 56),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u44 (R Z2245 u36 36) 44),(R Z5870 u56 56),(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨(R u121 Z2940 121),(R (R Z6958 u18 18) u82 82),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u71 Z765 71),(R Z4040 u8 8),(R u71 Z765 71),(R u71 Z765 71)⟩,⟨Z1529,(R Z5053 u56 56),Z1529,Z1529⟩,⟨(R u44 Z2442 44),Z6338,(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3167,Z7358,Z3167,Z3167⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3314,(R (R Z7518 u18 18) u82 82),(R u74 (R u65 Z70 65) 74)⟩,⟨(R Z1041 u82 82),(R Z4500 u56 56),(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5411,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2680,(R Z6620 u104 104),Z2680,Z2680⟩⟩,⟨⟨(R u71 Z384 71),Z3602,(R Z7707 u104 104),(R u71 Z384 71)⟩,⟨Z1232,(R Z4759 u8 8),Z1232,Z1232⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z5735,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨Z2826,Z6844,Z2826,Z2826⟩⟩,⟨⟨Z643,Z3839,Z643,Z643⟩,⟨(R u91 Z1422 91),Z4912,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u101 Z2320 101),Z6024,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u57 Z2956 57),Z6998,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R Z803 u8 8),Z4116,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1545,Z5097,Z1545,Z1545⟩,⟨(R u121 Z2519 121),(R (R (R Z6371 u18 18) u82 82) u104 104),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨(R u110 Z3198 110),Z7390,(R u110 Z3198 110),(R u110 Z3198 110)⟩⟩⟩,⟨⟨⟨Z141,Z3376,(R (R Z7538 u18 18) u82 82),Z141⟩,⟨Z1111,(R Z4564 u36 36),Z1111,Z1111⟩,⟨Z1765,(R Z5467 u36 36),Z1765,Z1765⟩,⟨Z2697,Z6716,Z2697,Z2697⟩⟩,⟨⟨(R u74 Z495 74),Z3644,Z7760,(R u74 Z495 74)⟩,⟨Z1248,(R (R Z4795 u8 8) u56 56),Z1248,Z1248⟩,⟨(R u110 (R u74 Z2150 74) 110),(R (R Z5775 u36 36) u56 56),(R u110 (R u74 Z2150 74) 110),(R u110 (R u74 Z2150 74) 110)⟩,⟨(R Z2853 u103 103),Z6879,(R Z2853 u103 103),(R Z2853 u103 103)⟩⟩,⟨⟨(R u74 Z698 74),Z3879,(R u74 Z698 74),(R u74 Z698 74)⟩,⟨(R u85 Z1481 85),Z4971,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R u110 Z2377 110),(R Z6070 u104 104),(R u110 Z2377 110),(R u110 Z2377 110)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7030,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z820,Z4224,Z820,Z820⟩,⟨(R u27 Z1570 27),Z5145,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2570,Z6452,Z2570,Z2570⟩,⟨Z3240,Z7429,Z3240,Z3240⟩⟩⟩,⟨⟨⟨Z188,Z3508,Z7633,Z188⟩,⟨Z1157,Z4640,Z1157,Z1157⟩,⟨(R (R Z1865 u104 104) u108 108),Z5507,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R u101 (R u85 Z2746 85) 101),Z6781,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨(R u27 Z524 27),Z3726,Z7791,(R u27 Z524 27)⟩,⟨(R u74 Z1349 74),(R Z4846 u8 8),(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨Z2214,Z5829,Z2214,Z2214⟩,⟨(R Z2908 u104 104),Z6937,(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨(R u110 (R u74 Z715 74) 110),(R Z3992 u8 8),(R u110 (R u74 Z715 74) 110),(R u110 (R u74 Z715 74) 110)⟩,⟨Z1510,Z5027,Z1510,Z1510⟩,⟨Z2406,Z6286,Z2406,Z2406⟩,⟨(R u57 Z3106 57),(R (R Z7317 u18 18) u82 82),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u27 Z945 27),Z4304,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1617,Z5190,Z1617,Z1617⟩,⟨Z2604,(R Z6539 u104 104),Z2604,Z2604⟩,⟨Z3271,Z7456,Z3271,Z3271⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3283,(R Z7463 u104 104),(R u1 Z5 1)⟩,⟨(R u91 Z971 91),(R Z4332 u36 36),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1626,Z5289,Z1626,Z1626⟩,⟨Z2621,Z6554,Z2621,Z2621⟩⟩,⟨⟨Z193,Z3536,Z7649,Z193⟩,⟨(R u85 Z1175 85),(R Z4660 u56 56),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R (R Z1870 u104 104) u108 108),Z5591,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R (R Z2774 u38 38) u56 56),Z6789,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨(R u91 Z548 91),Z3753,Z7796,(R u91 Z548 91)⟩,⟨(R u91 Z1378 91),(R Z4852 u8 8),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2222,(R Z5849 u56 56),Z2222,Z2222⟩,⟨(R u57 Z2916 57),Z6944,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z737,(R Z4008 u8 8),Z737,Z737⟩,⟨Z1515,Z5033,Z1515,Z1515⟩,⟨Z2421,(R (R Z6296 u18 18) u82 82),Z2421,Z2421⟩,⟨(R u121 Z3132 121),(R Z7335 u104 104),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3303,(R (R Z7503 u18 18) u82 82),(R u65 Z33 65)⟩,⟨Z1022,(R Z4432 u36 36),Z1022,Z1022⟩,⟨Z1650,Z5382,Z1650,Z1650⟩,⟨Z2662,Z6596,Z2662,Z2662⟩⟩,⟨⟨(R u71 Z332 71),Z3572,(R Z7689 u104 104),(R u71 Z332 71)⟩,⟨Z1202,(R Z4720 u56 56),Z1202,Z1202⟩,⟨(R u101 Z1938 101),(R Z5710 u36 36),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z2799,Z6824,Z2799,Z2799⟩⟩,⟨⟨(R u74 Z603 74),Z3814,Z7852,(R u74 Z603 74)⟩,⟨(R u27 Z1395 27),(R Z4882 u8 8),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u37 Z2290 37),Z5966,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 Z2945 121),Z6977,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z778,Z4064,Z778,Z778⟩,⟨Z1534,(R Z5069 u56 56),Z1534,Z1534⟩,⟨(R u44 Z2453 44),(R (R Z6356 u18 18) u82 82),(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨(R Z3181 u46 46),Z7365,(R Z3181 u46 46),(R Z3181 u46 46)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3326,(R (R (R Z7523 u18 18) u82 82) u104 104),(R u1 Z103 1)⟩,⟨(R u85 Z1081 85),Z4520,(R u85 Z1081 85),(R u85 Z1081 85)⟩,⟨Z1712,(R Z5439 u56 56),Z1712,Z1712⟩,⟨Z2686,(R Z6627 u104 104),Z2686,Z2686⟩⟩,⟨⟨Z396,Z3616,Z7736,Z396⟩,⟨Z1237,(R Z4766 u8 8),Z1237,Z1237⟩,⟨(R u57 Z2067 57),(R Z5748 u56 56),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R Z2831 u56 56),Z6853,(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R Z665 u69 69),Z3860,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1427 91),Z4934,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u110 Z2362 110),Z6044,(R u110 Z2362 110),(R u110 Z2362 110)⟩,⟨(R u121 Z2977 121),Z7005,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z809,Z4156,Z809,Z809⟩,⟨Z1550,Z5115,Z1550,Z1550⟩,⟨Z2541,(R (R Z6386 u18 18) u82 82),Z2541,Z2541⟩,⟨(R u110 Z3203 110),(R (R Z7401 u18 18) u82 82),(R u110 Z3203 110),(R u110 Z3203 110)⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3456,(R (R (R Z7545 u18 18) u82 82) u104 104),(R (R Z167 u8 8) u36 36)⟩,⟨(R u85 Z1125 85),(R Z4584 u36 36),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R Z1789 u36 36),Z5478,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u37 Z2708 37),Z6726,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R u74 Z501 74),Z3661,Z7767,(R u74 Z501 74)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z4801 u8 8),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u74 Z2163 74),(R (R Z5784 u36 36) u56 56),(R u74 Z2163 74),(R u74 Z2163 74)⟩,⟨Z2886,Z6920,Z2886,Z2886⟩⟩,⟨⟨(R u110 (R u74 Z704 74) 110),Z3884,(R u110 (R u74 Z704 74) 110),(R u110 (R u74 Z704 74) 110)⟩,⟨Z1496,Z5005,Z1496,Z1496⟩,⟨Z2382,Z6094,Z2382,Z2382⟩,⟨Z3052,Z7298,Z3052,Z3052⟩⟩,⟨⟨Z825,Z4252,Z825,Z825⟩,⟨(R u91 Z1585 91),(R Z5151 u36 36),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2584,Z6480,Z2584,Z2584⟩,⟨Z3251,Z7440,Z3251,Z3251⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3291,(R Z7467 u104 104),(R u1 Z11 1)⟩,⟨(R u91 Z980 91),Z4360,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1634,Z5321,Z1634,Z1634⟩,⟨Z2630,Z6564,Z2630,Z2630⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3545,Z7656,(R (R Z269 u8 8) u38 38)⟩,⟨(R u71 Z1180 71),Z4676,(R u71 Z1180 71),(R u71 Z1180 71)⟩,⟨(R u37 Z1881 37),(R Z5604 u56 56),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R (R Z2779 u38 38) u56 56),(R (R Z6794 u18 18) u82 82),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨(R u91 Z557 91),Z3775,(R Z7811 u104 104),(R u91 Z557 91)⟩,⟨(R u91 Z1382 91),(R Z4856 u8 8),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u44 Z2229 44),(R Z5853 u56 56),(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 Z2932 121),(R (R Z6949 u18 18) u82 82),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z754,(R Z4020 u8 8),Z754,Z754⟩,⟨Z1519,Z5037,Z1519,Z1519⟩,⟨(R Z2430 u103 103),Z6314,(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨(R u121 Z3142 121),Z7343,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3307,(R (R Z7509 u18 18) u82 82),(R u1 Z39 1)⟩,⟨Z1034,Z4460,Z1034,Z1034⟩,⟨Z1654,(R Z5393 u56 56),Z1654,Z1654⟩,⟨(R (R Z2673 u36 36) u56 56),(R Z6610 u104 104),(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩⟩,⟨⟨(R (R u71 (R Z348 u69 69) 71) u103 103),Z3579,Z7695,(R (R u71 (R Z348 u69 69) 71) u103 103)⟩,⟨(R Z1222 u8 8),(R Z4733 u8 8),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u37 Z1959 37),Z5720,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2803,(R Z6831 u104 104),Z2803,Z2803⟩⟩,⟨⟨Z618,Z3820,Z618,Z618⟩,⟨(R u27 Z1399 27),(R Z4891 u8 8),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u110 (R u101 Z2304 101) 110),Z5990,(R u110 (R u101 Z2304 101) 110),(R u110 (R u101 Z2304 101) 110)⟩,⟨(R u57 Z2949 57),Z6983,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z789,Z4092,Z789,Z789⟩,⟨Z1538,Z5083,Z1538,Z1538⟩,⟨(R u110 Z2465 110),(R (R Z6362 u18 18) u82 82),(R u110 Z2465 110),(R u110 Z2465 110)⟩,⟨Z3188,Z7369,Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3352,(R (R Z7529 u18 18) u82 82),(R u65 Z117 65)⟩,⟨(R u85 (R Z1091 u69 69) 85),Z4536,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R Z1737 u38 38),Z5451,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2690,Z6692,Z2690,Z2690⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3632,Z7740,(R u74 (R u65 Z434 65) 74)⟩,⟨Z1241,(R Z4781 u8 8),Z1241,Z1241⟩,⟨(R u121 Z2102 121),(R (R Z5764 u36 36) u56 56),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2837,(R Z6860 u104 104),Z2837,Z2837⟩⟩,⟨⟨Z671,Z3866,Z671,Z671⟩,⟨Z1447,(R Z4948 u56 56),Z1447,Z1447⟩,⟨(R u110 Z2369 110),(R (R Z6048 u18 18) u82 82),(R u110 Z2369 110),(R u110 Z2369 110)⟩,⟨(R u121 Z2981 121),(R Z7011 u104 104),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z813,(R Z4176 u56 56),Z813,Z813⟩,⟨(R u27 Z1554 27),Z5132,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2558,(R (R Z6390 u18 18) u82 82),Z2558,Z2558⟩,⟨Z3219,(R (R Z7407 u18 18) u82 82),Z3219,Z3219⟩⟩⟩,⟨⟨⟨Z178,Z3469,(R (R Z7560 u18 18) u82 82),Z178⟩,⟨Z1135,Z4604,Z1135,Z1135⟩,⟨(R Z1813 u103 103),Z5491,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u101 Z2732 101),Z6730,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u74 Z508 74),Z3670,(R Z7773 u104 104),(R u74 Z508 74)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z4815 u8 8),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u44 Z2175 44),Z5793,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨Z2892,Z6927,Z2892,Z2892⟩⟩,⟨⟨(R u74 Z708 74),(R Z3934 u36 36),(R u74 Z708 74),(R u74 Z708 74)⟩,⟨Z1503,(R Z5014 u36 36),Z1503,Z1503⟩,⟨Z2389,(R (R Z6238 u18 18) u82 82),Z2389,Z2389⟩,⟨Z3096,(R (R Z7308 u18 18) u82 82),Z3096,Z3096⟩⟩,⟨⟨(R (R Z852 u18 18) u21 21),Z4272,(R (R Z852 u18 18) u21 21),(R (R Z852 u18 18) u21 21)⟩,⟨(R u91 Z1592 91),(R Z5174 u56 56),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2591 u82 82),Z6500,(R Z2591 u82 82),(R Z2591 u82 82)⟩,⟨Z3262,(R Z7445 u104 104),Z3262,Z3262⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3295,Z7483,(R u65 Z21 65)⟩,⟨Z995,Z4380,Z995,Z995⟩,⟨Z1641,Z5366,Z1641,Z1641⟩,⟨Z2642,(R Z6570 u104 104),Z2642,Z2642⟩⟩,⟨⟨Z287,Z3550,(R Z7662 u104 104),Z287⟩,⟨(R u85 (R u71 Z1186 71) 85),Z4692,(R u85 (R u71 Z1186 71) 85),(R u85 (R u71 Z1186 71) 85)⟩,⟨(R u101 Z1891 101),(R Z5634 u56 56),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2788,(R (R (R Z6798 u18 18) u82 82) u104 104),Z2788,Z2788⟩⟩,⟨⟨Z570,Z3784,(R Z7815 u104 104),Z570⟩,⟨(R u91 Z1387 91),(R (R Z4860 u8 8) u36 36),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u44 Z2236 44),(R Z5857 u56 56),(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u121 Z2936 121),(R (R Z6955 u18 18) u82 82),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z760,(R (R Z4033 u8 8) u56 56),Z760,Z760⟩,⟨Z1526,Z5041,Z1526,Z1526⟩,⟨Z2435,(R Z6319 u104 104),Z2435,Z2435⟩,⟨Z3155,Z7353,Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3311,(R (R Z7513 u18 18) u82 82),(R u65 Z65 65)⟩,⟨(R Z1038 u82 82),(R Z4476 u36 36),(R Z1038 u82 82),(R Z1038 u82 82)⟩,⟨Z1658,(R Z5404 u56 56),Z1658,Z1658⟩,⟨Z2677,(R Z6617 u104 104),Z2677,Z2677⟩⟩,⟨⟨(R u71 Z380 71),Z3594,Z7702,(R u71 Z380 71)⟩,⟨Z1229,(R Z4755 u8 8),Z1229,Z1229⟩,⟨(R u37 Z1970 37),(R Z5728 u56 56),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2817,Z6839,Z2817,Z2817⟩⟩,⟨⟨Z634,Z3830,Z634,Z634⟩,⟨(R u27 Z1403 27),(R (R Z4899 u8 8) u56 56),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u101 Z2313 101),Z6014,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 Z2953 57),(R Z6993 u104 104),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z799 u8 8),Z4104,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1542,Z5090,Z1542,Z1542⟩,⟨(R u57 Z2490 57),(R (R Z6368 u18 18) u82 82),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3195,(R Z7375 u104 104),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3372,(R (R Z7535 u18 18) u82 82),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1095,Z4552,Z1095,Z1095⟩,⟨Z1761,(R Z5460 u56 56),Z1761,Z1761⟩,⟨Z2694,Z6704,Z2694,Z2694⟩⟩,⟨⟨(R u65 Z450 65),Z3639,(R Z7746 u104 104),(R u65 Z450 65)⟩,⟨Z1245,(R Z4788 u8 8),Z1245,Z1245⟩,⟨(R u44 Z2119 44),(R Z5771 u36 36),(R u44 Z2119 44),(R u44 Z2119 44)⟩,⟨Z2845,Z6875,Z2845,Z2845⟩⟩,⟨⟨Z685,Z3875,Z685,Z685⟩,⟨Z1470,Z4959,Z1470,Z1470⟩,⟨(R u110 Z2373 110),Z6064,(R u110 Z2373 110),(R u110 Z2373 110)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7015 u104 104),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z817,Z4192,Z817,Z817⟩,⟨(R u27 Z1564 27),Z5140,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R Z2565 u18 18),(R (R Z6396 u18 18) u82 82),(R Z2565 u18 18),(R Z2565 u18 18)⟩,⟨Z3236,Z7424,Z3236,Z3236⟩⟩⟩,⟨⟨⟨Z185,Z3473,(R (R Z7564 u18 18) u82 82),Z185⟩,⟨(R Z1147 u82 82),Z4624,(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨Z1848,(R Z5503 u56 56),Z1848,Z1848⟩,⟨(R u101 Z2740 101),(R Z6771 u104 104),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z512,Z3692,Z7788,Z512⟩,⟨(R Z1330 u10 10),(R Z4838 u8 8),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2207,(R Z5819 u56 56),Z2207,Z2207⟩,⟨Z2900,Z6931,Z2900,Z2900⟩⟩,⟨⟨(R u110 Z712 110),(R Z3980 u8 8),(R u110 Z712 110),(R u110 Z712 110)⟩,⟨Z1507,Z5022,Z1507,Z1507⟩,⟨Z2401,(R Z6264 u104 104),Z2401,Z2401⟩,⟨(R Z3102 u108 108),(R (R (R Z7312 u18 18) u82 82) u104 104),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z936,Z4292,Z936,Z936⟩,⟨Z1606,(R Z5187 u56 56),Z1606,Z1606⟩,⟨Z2595,Z6536,Z2595,Z2595⟩,⟨Z3267,Z7451,Z3267,Z3267⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3299,Z7487,(R u65 Z26 65)⟩,⟨Z1008,(R Z4408 u56 56),Z1008,Z1008⟩,⟨Z1646,(R Z5376 u36 36),Z1646,Z1646⟩,⟨Z2647,Z6589,Z2647,Z2647⟩⟩,⟨⟨(R Z296 u69 69),Z3566,Z7678,(R Z296 u69 69)⟩,⟨(R u85 (R u71 Z1190 71) 85),Z4708,(R u85 (R u71 Z1190 71) 85),(R u85 (R u71 Z1190 71) 85)⟩,⟨(R u101 Z1901 101),Z5661,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2794,(R (R Z6804 u18 18) u82 82),Z2794,Z2794⟩⟩,⟨⟨(R u74 Z592 74),Z3799,Z7846,(R u74 Z592 74)⟩,⟨(R u91 Z1391 91),(R (R Z4865 u8 8) u36 36),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u44 (R Z2248 u36 36) 44),(R Z5871 u56 56),(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,⟨(R u121 Z2941 121),Z6971,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u71 Z768 71),(R Z4044 u8 8),(R u71 Z768 71),(R u71 Z768 71)⟩,⟨Z1530,Z5054,Z1530,Z1530⟩,⟨Z2443,Z6340,Z2443,Z2443⟩,⟨Z3169,Z7359,Z3169,Z3169⟩⟩⟩,⟨⟨⟨Z88,Z3315,(R (R Z7519 u18 18) u82 82),Z88⟩,⟨(R u85 Z1070 85),Z4504,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z5412 u56 56),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2681,(R Z6622 u104 104),Z2681,Z2681⟩⟩,⟨⟨(R u71 Z385 71),Z3603,(R Z7709 u104 104),(R u71 Z385 71)⟩,⟨Z1233,(R Z4761 u8 8),Z1233,Z1233⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),Z5736,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R Z2827 u56 56),Z6846,(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨Z644,Z3841,Z644,Z644⟩,⟨(R u91 Z1423 91),Z4914,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u101 Z2322 101),Z6026,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z2973 121),Z6999,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z804,Z4120,Z804,Z804⟩,⟨Z1546,(R Z5098 u56 56),Z1546,Z1546⟩,⟨(R u121 Z2523 121),(R (R (R Z6372 u18 18) u82 82) u104 104),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3199,Z7395,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3378,(R (R (R Z7541 u18 18) u82 82) u104 104),(R Z162 u8 8)⟩,⟨Z1115,(R Z4568 u36 36),Z1115,Z1115⟩,⟨Z1782,(R (R Z5469 u36 36) u56 56),Z1782,Z1782⟩,⟨Z2698,(R (R Z6717 u18 18) u82 82),Z2698,Z2698⟩⟩,⟨⟨(R u74 Z497 74),Z3645,Z7761,(R u74 Z497 74)⟩,⟨Z1249,(R Z4796 u8 8),Z1249,Z1249⟩,⟨(R u74 Z2152 74),(R Z5776 u36 36),(R u74 Z2152 74),(R u74 Z2152 74)⟩,⟨(R Z2855 u103 103),Z6881,(R Z2855 u103 103),(R Z2855 u103 103)⟩⟩,⟨⟨Z699,Z3880,Z699,Z699⟩,⟨(R u85 Z1482 85),Z4972,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨(R u110 Z2378 110),(R Z6071 u104 104),(R u110 Z2378 110),(R u110 Z2378 110)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7033,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z821,Z4228,Z821,Z821⟩,⟨(R u27 Z1571 27),Z5146,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2573,Z6454,Z2573,Z2573⟩,⟨Z3241,Z7431,Z3241,Z3241⟩⟩⟩,⟨⟨⟨Z189,Z3509,Z7643,Z189⟩,⟨(R (R Z1169 u7 7) u21 21),Z4644,(R (R Z1169 u7 7) u21 21),(R (R Z1169 u7 7) u21 21)⟩,⟨(R (R Z1866 u104 104) u108 108),Z5529,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨Z2753,Z6782,Z2753,Z2753⟩⟩,⟨⟨(R u27 Z531 27),Z3727,Z7792,(R u27 Z531 27)⟩,⟨(R u74 Z1352 74),(R Z4847 u8 8),(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R Z2217 u108 108),(R Z5832 u56 56),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R Z2909 u104 104),(R Z6938 u104 104),(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨(R u110 (R u74 Z716 74) 110),(R Z3996 u8 8),(R u110 (R u74 Z716 74) 110),(R u110 (R u74 Z716 74) 110)⟩,⟨Z1511,Z5028,Z1511,Z1511⟩,⟨Z2407,Z6288,Z2407,Z2407⟩,⟨(R u57 Z3111 57),(R (R Z7318 u18 18) u82 82),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R u27 Z954 27),Z4308,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1620,Z5260,Z1620,Z1620⟩,⟨Z2606,(R Z6540 u104 104),Z2606,Z2606⟩,⟨Z3274,Z7457,Z3274,Z3274⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z3286 u56 56),(R Z7464 u104 104),(R u1 Z7 1)⟩,⟨(R u91 Z973 91),Z4344,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1628,(R Z5294 u56 56),Z1628,Z1628⟩,⟨Z2623,Z6556,Z2623,Z2623⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3538,Z7650,(R u37 (R u1 Z201 1) 37)⟩,⟨(R u85 Z1176 85),Z4664,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u37 Z1878 37),(R Z5594 u56 56),(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R (R Z2776 u38 38) u56 56),Z6790,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨(R u91 Z550 91),Z3754,(R Z7808 u104 104),(R u91 Z550 91)⟩,⟨(R u91 Z1379 91),(R Z4853 u8 8),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u44 Z2224 44),Z5850,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u57 Z2929 57),Z6945,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z747,(R (R Z4011 u8 8) u36 36),Z747,Z747⟩,⟨Z1516,Z5034,Z1516,Z1516⟩,⟨Z2424,Z6306,Z2424,Z2424⟩,⟨(R u121 Z3136 121),Z7338,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3304,(R (R (R Z7504 u18 18) u82 82) u104 104),(R (R u65 Z34 65) u69 69)⟩,⟨Z1025,Z4444,Z1025,Z1025⟩,⟨Z1651,(R Z5386 u56 56),Z1651,Z1651⟩,⟨(R (R Z2668 u36 36) u56 56),Z6598,(R (R Z2668 u36 36) u56 56),(R (R Z2668 u36 36) u56 56)⟩⟩,⟨⟨(R u71 Z334 71),Z3574,Z7692,(R u71 Z334 71)⟩,⟨Z1203,Z4724,Z1203,Z1203⟩,⟨(R u110 (R u101 Z1939 101) 110),(R Z5711 u36 36),(R u110 (R u101 Z1939 101) 110),(R u110 (R u101 Z1939 101) 110)⟩,⟨Z2800,Z6826,Z2800,Z2800⟩⟩,⟨⟨(R u74 Z605 74),Z3816,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u27 Z1396 27),(R (R Z4885 u8 8) u56 56),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u37 Z2291 37),(R (R Z5973 u18 18) u82 82),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z2946,Z6979,Z2946,Z2946⟩⟩,⟨⟨Z780,Z4080,Z780,Z780⟩,⟨Z1535,Z5076,Z1535,Z1535⟩,⟨(R u44 Z2454 44),(R (R Z6358 u18 18) u82 82),(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨(R Z3183 u46 46),Z7366,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3339,(R (R Z7526 u18 18) u82 82),(R u1 Z104 1)⟩,⟨(R u85 Z1083 85),Z4524,(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨(R (R Z1733 u36 36) u38 38),Z5441,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2687,(R Z6628 u104 104),Z2687,Z2687⟩⟩,⟨⟨(R Z405 u104 104),Z3617,Z7737,(R Z405 u104 104)⟩,⟨Z1238,(R Z4769 u8 8),Z1238,Z1238⟩,⟨(R u57 Z2070 57),(R Z5749 u56 56),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨Z2833,Z6854,Z2833,Z2833⟩⟩,⟨⟨(R Z666 u69 69),Z3861,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1428 91),Z4943,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u110 Z2365 110),(R (R Z6045 u18 18) u82 82),(R u110 Z2365 110),(R u110 Z2365 110)⟩,⟨(R u121 Z2978 121),Z7006,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z810,Z4160,Z810,Z810⟩,⟨Z1551,Z5116,Z1551,Z1551⟩,⟨Z2547,(R (R Z6387 u18 18) u82 82),Z2547,Z2547⟩,⟨(R u110 Z3204 110),(R (R Z7402 u18 18) u82 82),(R u110 Z3204 110),(R u110 Z3204 110)⟩⟩⟩,⟨⟨⟨Z172,Z3460,(R (R Z7557 u18 18) u82 82),Z172⟩,⟨(R u85 Z1129 85),(R Z4588 u36 36),(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z1799,(R Z5484 u56 56),Z1799,Z1799⟩,⟨(R u37 Z2712 37),Z6727,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R u74 Z504 74),Z3663,Z7768,(R u74 Z504 74)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z4802 u8 8),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2170,(R (R Z5785 u36 36) u56 56),Z2170,Z2170⟩,⟨Z2887,Z6922,Z2887,Z2887⟩⟩,⟨⟨Z705,Z3886,Z705,Z705⟩,⟨Z1500,(R Z5008 u56 56),Z1500,Z1500⟩,⟨Z2385,Z6096,Z2385,Z2385⟩,⟨(R u44 Z3069 44),(R Z7299 u104 104),(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨Z826,Z4256,Z826,Z826⟩,⟨(R u91 Z1586 91),(R (R Z5153 u36 36) u56 56),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2588,Z6493,Z2588,Z2588⟩,⟨Z3258,Z7441,Z3258,Z3258⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3292,Z7479,(R u1 Z16 1)⟩,⟨(R u91 Z982 91),Z4364,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1635,Z5322,Z1635,Z1635⟩,⟨Z2632,Z6566,Z2632,Z2632⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3546,Z7657,(R (R Z270 u8 8) u38 38)⟩,⟨(R u71 Z1182 71),(R Z4680 u56 56),(R u71 Z1182 71),(R u71 Z1182 71)⟩,⟨(R u37 Z1885 37),Z5606,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2780,(R (R Z6795 u18 18) u82 82),Z2780,Z2780⟩⟩,⟨⟨(R u91 Z558 91),Z3776,(R Z7812 u104 104),(R u91 Z558 91)⟩,⟨(R u91 Z1383 91),(R Z4857 u8 8),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u44 Z2230 44),Z5854,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u121 Z2933 121),(R (R Z6950 u18 18) u82 82),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u71 Z755 71),(R Z4024 u8 8),(R u71 Z755 71),(R u71 Z755 71)⟩,⟨Z1520,(R Z5038 u56 56),Z1520,Z1520⟩,⟨(R Z2432 u103 103),Z6316,(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨(R u121 Z3143 121),Z7344,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3308,(R (R Z7510 u18 18) u82 82),(R u1 Z42 1)⟩,⟨Z1035,Z4464,Z1035,Z1035⟩,⟨Z1655,Z5394,Z1655,Z1655⟩,⟨Z2674,(R Z6611 u104 104),Z2674,Z2674⟩⟩,⟨⟨(R (R u71 (R Z349 u69 69) 71) u103 103),Z3589,(R Z7697 u104 104),(R (R u71 (R Z349 u69 69) 71) u103 103)⟩,⟨(R (R Z1224 u8 8) u56 56),(R (R Z4741 u8 8) u36 36),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u37 Z1960 37),(R Z5721 u56 56),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2804,Z6834,Z2804,Z2804⟩⟩,⟨⟨Z621,Z3823,Z621,Z621⟩,⟨(R u27 Z1400 27),(R (R Z4894 u8 8) u56 56),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u110 (R u101 Z2307 101) 110),Z5994,(R u110 (R u101 Z2307 101) 110),(R u110 (R u101 Z2307 101) 110)⟩,⟨(R u57 Z2950 57),(R Z6984 u104 104),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z793,Z4093,Z793,Z793⟩,⟨Z1539,(R Z5084 u56 56),Z1539,Z1539⟩,⟨Z2471,(R (R Z6364 u18 18) u82 82),Z2471,Z2471⟩,⟨(R u110 Z3192 110),(R Z7372 u104 104),(R u110 Z3192 110),(R u110 Z3192 110)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3353,(R (R Z7530 u18 18) u82 82),(R u65 Z118 65)⟩,⟨(R u85 (R Z1092 u69 69) 85),(R Z4540 u56 56),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨Z1752,Z5452,Z1752,Z1752⟩,⟨Z2691,Z6698,Z2691,Z2691⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3633,(R Z7743 u104 104),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1242,(R Z4782 u8 8),Z1242,Z1242⟩,⟨(R u121 Z2106 121),(R Z5765 u36 36),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2839,(R Z6861 u104 104),Z2839,Z2839⟩⟩,⟨⟨Z673,Z3868,Z673,Z673⟩,⟨Z1450,Z4949,Z1450,Z1450⟩,⟨(R u110 Z2370 110),Z6056,(R u110 Z2370 110),(R u110 Z2370 110)⟩,⟨(R u121 Z2982 121),(R Z7012 u104 104),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z814,Z4180,Z814,Z814⟩,⟨(R u27 Z1558 27),(R Z5134 u56 56),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2562,(R (R Z6391 u18 18) u82 82),Z2562,Z2562⟩,⟨Z3220,(R (R Z7408 u18 18) u82 82),Z3220,Z3220⟩⟩⟩,⟨⟨⟨Z181,Z3470,(R (R Z7561 u18 18) u82 82),Z181⟩,⟨Z1136,(R Z4608 u56 56),Z1136,Z1136⟩,⟨(R Z1814 u103 103),Z5494,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u101 Z2734 101),(R (R Z6765 u18 18) u82 82),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u74 Z509 74),Z3689,(R Z7774 u104 104),(R u74 Z509 74)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z4826 u8 8),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u44 Z2177 44),Z5799,(R u44 Z2177 44),(R u44 Z2177 44)⟩,⟨Z2894,Z6928,Z2894,Z2894⟩⟩,⟨⟨(R u74 Z709 74),Z3946,(R u74 Z709 74),(R u74 Z709 74)⟩,⟨Z1504,(R (R Z5017 u36 36) u56 56),Z1504,Z1504⟩,⟨Z2392,Z6254,Z2392,Z2392⟩,⟨(R Z3099 u108 108),(R (R Z7309 u18 18) u82 82),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R Z4276 u36 36),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u91 Z1596 91),Z5178,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2592 u82 82),(R Z6502 u104 104),(R Z2592 u82 82),(R Z2592 u82 82)⟩,⟨Z3263,Z7448,Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3296,Z7484,(R u65 Z22 65)⟩,⟨Z996,(R Z4384 u36 36),Z996,Z996⟩,⟨Z1642,(R Z5369 u56 56),Z1642,Z1642⟩,⟨Z2644,(R Z6571 u104 104),Z2644,Z2644⟩⟩,⟨⟨Z289,Z3551,(R Z7663 u104 104),Z289⟩,⟨(R u85 Z1187 85),(R Z4696 u56 56),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u101 Z1892 101),Z5636,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2790,(R (R Z6801 u18 18) u82 82),Z2790,Z2790⟩⟩,⟨⟨(R u44 Z572 44),Z3786,(R Z7816 u104 104),(R u44 Z572 44)⟩,⟨(R u91 Z1388 91),(R (R Z4861 u8 8) u36 36),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u44 Z2239 44),(R Z5863 u56 56),(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u121 Z2938 121),(R (R Z6956 u18 18) u82 82),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u71 Z761 71),(R (R Z4035 u8 8) u56 56),(R u71 Z761 71),(R u71 Z761 71)⟩,⟨Z1527,(R Z5043 u56 56),Z1527,Z1527⟩,⟨(R u44 Z2440 44),(R Z6320 u104 104),(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3158,(R Z7354 u104 104),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3312,(R (R (R Z7514 u18 18) u82 82) u104 104),(R u74 (R u65 Z66 65) 74)⟩,⟨(R Z1039 u82 82),Z4488,(R Z1039 u82 82),(R Z1039 u82 82)⟩,⟨Z1659,(R Z5408 u56 56),Z1659,Z1659⟩,⟨Z2678,(R Z6618 u104 104),Z2678,Z2678⟩⟩,⟨⟨(R u71 Z381 71),Z3595,Z7703,(R u71 Z381 71)⟩,⟨Z1230,(R Z4756 u8 8),Z1230,Z1230⟩,⟨(R u37 Z1972 37),Z5733,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2821,(R Z6840 u104 104),Z2821,Z2821⟩⟩,⟨⟨Z640,Z3833,Z640,Z640⟩,⟨(R u27 Z1404 27),(R (R Z4900 u8 8) u56 56),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u101 Z2316 101),Z6018,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 Z2954 57),Z6996,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R Z801 u8 8),(R Z4108 u56 56),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1543,Z5091,Z1543,Z1543⟩,⟨(R u57 Z2493 57),(R (R (R Z6369 u18 18) u82 82) u104 104),(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨(R u110 Z3196 110),(R Z7376 u104 104),(R u110 Z3196 110),(R u110 Z3196 110)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3373,(R (R Z7536 u18 18) u82 82),(R u65 Z129 65)⟩,⟨Z1109,(R Z4556 u36 36),Z1109,Z1109⟩,⟨Z1762,Z5462,Z1762,Z1762⟩,⟨Z2695,Z6708,Z2695,Z2695⟩⟩,⟨⟨(R u74 Z488 74),Z3641,(R Z7747 u104 104),(R u74 Z488 74)⟩,⟨Z1246,(R (R Z4789 u8 8) u36 36),Z1246,Z1246⟩,⟨(R u44 Z2131 44),(R Z5773 u36 36),(R u44 Z2131 44),(R u44 Z2131 44)⟩,⟨Z2847,Z6876,Z2847,Z2847⟩⟩,⟨⟨(R (R Z694 u10 10) u46 46),Z3876,(R (R Z694 u10 10) u46 46),(R (R Z694 u10 10) u46 46)⟩,⟨(R Z1473 u21 21),Z4963,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨(R u110 Z2374 110),Z6066,(R u110 Z2374 110),(R u110 Z2374 110)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7027,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z818,Z4212,Z818,Z818⟩,⟨(R u27 Z1565 27),Z5143,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2567 u18 18),(R (R Z6398 u18 18) u82 82),(R Z2567 u18 18),(R Z2567 u18 18)⟩,⟨Z3237,Z7425,Z3237,Z3237⟩⟩⟩,⟨⟨⟨Z186,Z3475,(R (R Z7565 u18 18) u82 82),Z186⟩,⟨Z1148,Z4632,Z1148,Z1148⟩,⟨Z1854,(R Z5505 u56 56),Z1854,Z1854⟩,⟨(R u101 (R u85 Z2742 85) 101),Z6776,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨(R u27 Z518 27),Z3694,Z7789,(R u27 Z518 27)⟩,⟨(R (R Z1331 u10 10) u18 18),(R Z4842 u8 8),(R (R Z1331 u10 10) u18 18),(R (R Z1331 u10 10) u18 18)⟩,⟨Z2209,Z5820,Z2209,Z2209⟩,⟨Z2903,(R (R Z6932 u18 18) u82 82),Z2903,Z2903⟩⟩,⟨⟨(R u110 Z713 110),(R Z3984 u8 8),(R u110 Z713 110),(R u110 Z713 110)⟩,⟨Z1508,(R Z5025 u56 56),Z1508,Z1508⟩,⟨Z2403,Z6276,Z2403,Z2403⟩,⟨(R Z3103 u108 108),(R (R Z7315 u18 18) u82 82),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R u27 Z938 27),Z4296,(R u27 Z938 27),(R u27 Z938 27)⟩,⟨Z1608,(R Z5188 u56 56),Z1608,Z1608⟩,⟨Z2600,(R Z6537 u104 104),Z2600,Z2600⟩,⟨Z3268,Z7452,Z3268,Z3268⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3300,Z7488,(R u65 Z27 65)⟩,⟨(R Z1011 u18 18),Z4412,(R Z1011 u18 18),(R Z1011 u18 18)⟩,⟨Z1647,(R Z5377 u36 36),Z1647,Z1647⟩,⟨Z2649,Z6590,Z2649,Z2649⟩⟩,⟨⟨(R Z297 u69 69),Z3568,Z7680,(R Z297 u69 69)⟩,⟨(R u71 Z1193 71),(R Z4712 u56 56),(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨(R (R u101 (R Z1904 u69 69) 101) u103 103),Z5691,(R (R u101 (R Z1904 u69 69) 101) u103 103),(R (R u101 (R Z1904 u69 69) 101) u103 103)⟩,⟨Z2795,(R (R Z6805 u18 18) u82 82),Z2795,Z2795⟩⟩,⟨⟨(R u74 Z593 74),Z3810,Z7848,(R u74 Z593 74)⟩,⟨(R u91 Z1392 91),(R (R Z4867 u8 8) u36 36),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u44 (R Z2249 u36 36) 44),Z5942,(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,⟨(R u121 Z2942 121),Z6972,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u71 Z770 71),(R Z4048 u8 8),(R u71 Z770 71),(R u71 Z770 71)⟩,⟨Z1531,Z5055,Z1531,Z1531⟩,⟨Z2444,Z6342,Z2444,Z2444⟩,⟨Z3173,Z7360,Z3173,Z3173⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3316,(R (R Z7520 u18 18) u82 82),(R u1 Z90 1)⟩,⟨(R u85 Z1072 85),Z4508,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5414 u56 56),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2683,(R Z6624 u104 104),Z2683,Z2683⟩⟩,⟨⟨(R u71 Z387 71),Z3613,(R Z7710 u104 104),(R u71 Z387 71)⟩,⟨Z1234,(R Z4762 u8 8),Z1234,Z1234⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z5737,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R Z2828 u56 56),Z6847,(R Z2828 u56 56),(R Z2828 u56 56)⟩⟩,⟨⟨Z648,Z3854,Z648,Z648⟩,⟨(R u91 Z1424 91),Z4928,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u110 Z2356 110),Z6028,(R u110 Z2356 110),(R u110 Z2356 110)⟩,⟨(R u121 Z2974 121),Z7000,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z805,Z4128,Z805,Z805⟩,⟨Z1547,Z5099,Z1547,Z1547⟩,⟨(R u121 Z2525 121),(R (R Z6382 u18 18) u82 82),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨(R u110 Z3200 110),Z7397,(R u110 Z3200 110),(R u110 Z3200 110)⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3380,(R (R (R Z7542 u18 18) u82 82) u104 104),(R (R Z163 u8 8) u36 36)⟩,⟨(R (R Z1117 u18 18) u21 21),(R Z4572 u36 36),(R (R Z1117 u18 18) u21 21),(R (R Z1117 u18 18) u21 21)⟩,⟨(R Z1786 u36 36),(R Z5472 u36 36),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2699,Z6720,Z2699,Z2699⟩⟩,⟨⟨(R u74 Z498 74),Z3647,Z7762,(R u74 Z498 74)⟩,⟨Z1250,(R Z4798 u8 8),Z1250,Z1250⟩,⟨(R u110 Z2160 110),(R Z5778 u36 36),(R u110 Z2160 110),(R u110 Z2160 110)⟩,⟨(R Z2856 u103 103),Z6882,(R Z2856 u103 103),(R Z2856 u103 103)⟩⟩,⟨⟨(R u110 Z701 110),Z3881,(R u110 Z701 110),(R u110 Z701 110)⟩,⟨Z1483,Z4976,Z1483,Z1483⟩,⟨(R u110 Z2379 110),(R Z6072 u104 104),(R u110 Z2379 110),(R u110 Z2379 110)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7036,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z822,Z4236,Z822,Z822⟩,⟨(R u27 Z1572 27),(R Z5148 u36 36),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2578,Z6456,Z2578,Z2578⟩,⟨Z3245,Z7432,Z3245,Z3245⟩⟩⟩,⟨⟨⟨Z190,Z3512,(R Z7644 u104 104),Z190⟩,⟨(R Z1170 u21 21),Z4648,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R Z1867 u104 104),(R Z5544 u36 36),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2758,Z6784,Z2758,Z2758⟩⟩,⟨⟨(R u91 Z541 91),Z3733,Z7793,(R u91 Z541 91)⟩,⟨(R Z1355 u82 82),(R (R Z4849 u8 8) u36 36),(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨(R Z2219 u108 108),(R Z5839 u56 56),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R Z2910 u104 104),Z6941,(R Z2910 u104 104),(R Z2910 u104 104)⟩⟩,⟨⟨(R u110 Z717 110),(R Z4000 u8 8),(R u110 Z717 110),(R u110 Z717 110)⟩,⟨Z1512,Z5029,Z1512,Z1512⟩,⟨Z2414,(R (R Z6293 u18 18) u82 82),Z2414,Z2414⟩,⟨(R u57 Z3112 57),(R (R Z7319 u18 18) u82 82),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u91 Z964 91),Z4312,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1621,(R Z5264 u56 56),Z1621,Z1621⟩,⟨Z2613,Z6549,Z2613,Z2613⟩,⟨Z3276,Z7458,Z3276,Z3276⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41776 ok41776)
