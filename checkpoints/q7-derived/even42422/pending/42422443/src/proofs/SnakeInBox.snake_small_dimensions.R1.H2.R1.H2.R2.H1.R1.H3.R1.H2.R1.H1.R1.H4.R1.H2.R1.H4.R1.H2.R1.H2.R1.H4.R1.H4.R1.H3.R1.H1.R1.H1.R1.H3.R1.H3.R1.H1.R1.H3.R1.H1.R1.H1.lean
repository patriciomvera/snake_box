import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s29492 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539315) (lf 57349) (lf 57349)) (node (lf 59926672416805) (lf 9150539922645040398388) (lf 59926672416805) (lf 59926672416805)) (node (lf 1630345) (lf 999887087334047776) (lf 1630345) (lf 1630345)) (node (lf 2023651) (lf 140753058660456) (lf 2023651) (lf 2023651))) (node (node (lf 1171471) (lf 1116999921246863400) (lf 1171471) (lf 1171471)) (node (lf 106114751783085) (lf 127555362422888) (lf 106114751783085) (lf 106114751783085)) (node (lf 14967070875) (lf 84671790792716) (lf 14967070875) (lf 14967070875)) (node (lf 70926889607277) (lf 8191246169420499304480) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 51129505521677) (lf 10604118046) (lf 51129505521677) (lf 51129505521677)) (node (lf 16711622809) (lf 1112516661644951578) (lf 16711622809) (lf 16711622809)) (node (lf 130307766132901) (lf 9445624755439914237964) (lf 130307766132901) (lf 130307766132901)) (node (lf 17249050817) (lf 8781695110963702595632) (lf 17249050817) (lf 17249050817))) (node (node (lf 55528894341157) (lf 711654510547943452) (lf 55528894341157) (lf 55528894341157)) (node (lf 8523341855) (lf 1112518865231642718) (lf 8523341855) (lf 8523341855)) (node (lf 1958123) (lf 130852219371546) (lf 1958123) (lf 1958123)) (lf 3293509))) (node (node (node (lf 1335431) (lf 3473791) (lf 1335431) (lf 1335431)) (node (lf 15906349229) (lf 1117009263874408532) (lf 15906349229) (lf 15906349229)) (node (lf 7449862223) (lf 990888684172312624) (lf 7449862223) (lf 7449862223)) (node (lf 7852564565) (lf 8707655920994969059354) (lf 7852564565) (lf 7852564565))) (node (node (lf 2080579607) (lf 107214866874426) (lf 2080579607) (lf 2080579607)) (node (lf 1466515) (lf 1112496869495832588) (lf 1466515) (lf 1466515)) (node (lf 16980353237) (lf 7305604284502109274124) (lf 16980353237) (lf 16980353237)) (node (lf 141304224719085) (lf 8117360116132747804708) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 8117414157133615939724) (lf 125355869110316) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 33539064504349) (lf 1112510064977739808) (lf 33539064504349) (lf 33539064504349)) (node (lf 108203214782563847118798886) (lf 90169483231246) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3211535) (lf 8781641078763290329156) (lf 3211535) (lf 3211535))) (node (node (lf 8412526040113556504708) (lf 7084360458003596869660) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 35737953509409) (lf 990868892963012620) (lf 35737953509409) (lf 35737953509409)) (node (lf 139104127590573) (lf 108862657576996) (lf 139104127590573) (lf 139104127590573)) (lf 3178841))) (node (node (node (lf 1105927) (lf 14228676692) (lf 1105927) (lf 1105927)) (node (lf 12819243183) (lf 1144050653250650224) (lf 12819243183) (lf 12819243183)) (node (lf 1098999269653364932) (lf 1153029265874223172) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 974951) (lf 8707908122574102265882) (lf 974951) (lf 974951))) (node (node (lf 101165808427158) (lf 1135032463510175844) (lf 101165808427158) (lf 101165808427158)) (node (lf 1515671) (lf 806229005224329230) (lf 1515671) (lf 1515671)) (node (lf 17114587295) (lf 7231862344203410636812) (lf 17114587295) (lf 17114587295)) (node (lf 115457138711704186634616894) (lf 8191246171619522560036) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 105014032031887) (lf 117661971955796) (lf 105014032031887) (lf 105014032031887)) (node (lf 106115557187765) (lf 1153057305299779620) (lf 106115557187765) (lf 106115557187765)) (node (lf 62129454243881) (lf 8707583856803861233678) (lf 62129454243881) (lf 62129454243881)) (node (lf 3408169) (lf 8707863110767084290118) (lf 3408169) (lf 3408169))) (node (node (lf 10920940896786378440740) (lf 7084387480700872769566) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 7121298999747529801888) (lf 1071934785767456782) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 110621361578709332299202606) (lf 107764756545596) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 3514795))) (node (node (node (lf 92919001325701) (lf 963877533110681628) (lf 92919001325701) (lf 92919001325701)) (node (lf 1450033) (lf 87970057445408) (lf 1450033) (lf 1450033)) (node (lf 8120885273) (lf 1062977064535949416) (lf 8120885273) (lf 8120885273)) (node (lf 2056315) (lf 8191147090228696973344) (lf 2056315) (lf 2056315))) (node (node (lf 102815008776339) (lf 126454038577176) (lf 102815008776339) (lf 102815008776339)) (node (lf 8120639541) (lf 14764703795) (lf 8120639541) (lf 8120639541)) (node (lf 15504007331) (lf 7231970430594467725324) (lf 15504007331) (lf 15504007331)) (node (lf 70926889590897) (lf 8117450194722365145136) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 106113677910169) (lf 139654620758136) (lf 106113677910169) (lf 106113677910169)) (node (lf 139100905971885) (lf 1044942877702815812) (lf 139100905971885) (lf 139100905971885)) (node (lf 136904835899561) (lf 8560280120191559106574) (lf 136904835899561) (lf 136904835899561)) (lf 3359035)) (node (node (lf 8560118009301034123400) (lf 1116985074618597416) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1459221259480481796) (lf 738675010411200538) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 70926084186217) (lf 122059079008326) (lf 70926084186217) (lf 70926084186217)) (lf 3309933)))) (node (node (node (node (lf 90119) (lf 3424633) (lf 90119) (lf 90119)) (node (lf 33538124849165) (lf 963875880890449984) (lf 33538124849165) (lf 33538124849165)) (node (lf 1908873) (lf 792723703497883684) (lf 1908873) (lf 1908873)) (node (lf 2056371) (lf 6936696432321592819738) (lf 2056371) (lf 2056371))) (node (node (lf 9961593105864873598986) (lf 107213927350316) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 97318457409704) (lf 130851011412019) (lf 97318457409704) (lf 97318457409704)) (node (lf 1810525) (lf 103363488743436) (lf 1810525) (lf 1810525)) (node (lf 70926889361469) (lf 8191345248612301635616) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 103914654638235) (lf 95668786282536) (lf 103914654638235) (lf 103914654638235)) (node (lf 12819341499) (lf 792721498770374688) (lf 12819341499) (lf 12819341499)) (node (lf 130307497435301) (lf 8781641047976964751372) (lf 130307497435301) (lf 130307497435301)) (node (lf 3227907) (lf 8117459208518689669180) (lf 3227907) (lf 3227907))) (node (node (lf 125905424130211) (lf 7084306414808068325404) (lf 125905424130211) (lf 125905424130211)) (node (lf 17114341567) (lf 1153057309863182440) (lf 17114341567) (lf 17114341567)) (node (lf 68726792478821) (lf 103364830920736) (lf 68726792478821) (lf 68726792478821)) (lf 3227975))) (node (node (node (lf 1597603) (lf 3277185) (lf 1597603) (lf 1597603)) (node (lf 130304007577765) (lf 1117010363386036310) (lf 130304007577765) (lf 130304007577765)) (node (lf 102157552558725185994768402) (lf 1071953477465129008) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16712114389) (lf 8191237158922709663770) (lf 16712114389) (lf 16712114389))) (node (node (lf 10268893319) (lf 107215269527616) (lf 10268893319) (lf 10268893319)) (node (lf 103916265447589) (lf 1044912086343639052) (lf 103916265447589) (lf 103916265447589)) (node (lf 1135028616763703452) (lf 6493974566855176880140) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 139104664527069) (lf 7231970443788607258660) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 18144022454287) (lf 138550008840236) (lf 18144022454287) (lf 18144022454287)) (node (lf 35738221977645) (lf 1112518861070893088) (lf 35738221977645) (lf 35738221977645)) (node (lf 131407277777063) (lf 108861181181966) (lf 131407277777063) (lf 131407277777063)) (node (lf 3326223) (lf 8707908145663846449220) (lf 3326223) (lf 3326223))) (node (node (lf 6912548903) (lf 9298023790048298139676) (lf 6912548903) (lf 6912548903)) (node (lf 106115691421857) (lf 1071933686255829004) (lf 106115691421857) (lf 106115691421857)) (node (lf 1135037413930598572) (lf 129753378816036) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3178845))) (node (node (node (lf 4764917767) (lf 1597552) (lf 4764917767) (lf 4764917767)) (node (lf 131403519221927) (lf 135802302988339) (lf 131403519221927) (lf 131403519221927)) (node (lf 134155184283844) (lf 1062958372838277190) (lf 134155184283844) (lf 134155184283844)) (node (lf 2023655) (lf 6936714450018637217824) (lf 2023655) (lf 2023655))) (node (node (lf 1269787) (lf 1135033563021803622) (lf 1269787) (lf 1269787)) (node (lf 1466519) (lf 16577200160) (lf 1466519) (lf 1466519)) (node (lf 2105567) (lf 8560027917512914272268) (lf 2105567) (lf 2105567)) (node (lf 9445881521099734106334) (lf 8191345250811324891172) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 8191210140627843104918) (lf 136353669906516) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 103916399665325) (lf 1112511165563125808) (lf 103916399665325) (lf 103916399665325)) (node (lf 66527500738601) (lf 8117306060842591354894) (lf 66527500738601) (lf 66527500738601)) (node (lf 3211569) (lf 9445804931310846591046) (lf 3211569) (lf 3211569))) (node (node (lf 128104984289447) (lf 774711502401011752) (lf 128104984289447) (lf 128104984289447)) (node (lf 9445602264933327044768) (lf 11006967844) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 140203773452463) (lf 127555966140476) (lf 140203773452463) (lf 140203773452463)) (lf 3359079))) (node (node (node (lf 106507) (lf 1116999920441557020) (lf 106507) (lf 106507)) (node (lf 62125695688745) (lf 90169081258020) (lf 62125695688745) (lf 62125695688745)) (node (lf 189124053745688) (lf 1153051256106778732) (lf 189124053745688) (lf 189124053745688)) (node (lf 8523833403) (lf 7305757417884556427296) (lf 8523833403) (lf 8523833403))) (node (node (lf 981871590655615122) (lf 98966515908636) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 3825541145) (lf 15838576691) (lf 3825541145) (lf 3825541145)) (node (lf 59930430971973) (lf 8707709956493916209164) (lf 59930430971973) (lf 59930430971973)) (node (lf 14167680482238421467248) (lf 9445615768031868780592) (lf 14167680482238421467248) (lf 14167680482238421467248))) (node (node (lf 10805813401) (lf 7895981166252251250712) (lf 10805813401) (lf 10805813401)) (node (lf 9298023808194401697964) (lf 990900777659367494) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 1925227) (lf 8560289127390813863950) (lf 1925227) (lf 1925227)) (lf 3277117)) (node (node (lf 15772016813) (lf 7084387488397454164012) (lf 15772016813) (lf 15772016813)) (node (lf 1026937276495052932) (lf 891797397742075930) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 13577380161132323242088) (lf 140750776959046) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3260783)))) (node (node (node (node (lf 286739) (lf 3219847) (lf 286739) (lf 286739)) (node (lf 11879686309) (lf 9150620994035402981440) (lf 11879686309) (lf 11879686309)) (node (lf 12175328519692063621130) (lf 990882087102545956) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 2007157) (lf 7305649328194964455450) (lf 2007157) (lf 2007157))) (node (node (lf 11678113926) (lf 954870335466537012) (lf 11678113926) (lf 11678113926)) (node (lf 1466419) (lf 140749501956224) (lf 1466419) (lf 1466419)) (node (lf 1567320846287716436) (lf 122055186694156) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 114852675792889672658419772) (lf 9445723845626832846880) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 121508719730843) (lf 126455112319016) (lf 121508719730843) (lf 121508719730843)) (node (lf 16845856923) (lf 1112492472791433248) (lf 16845856923) (lf 16845856923)) (node (lf 8707908163813707907236) (lf 9445732841830971326476) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3383707) (lf 8781695117560772362300) (lf 3383707) (lf 3383707))) (node (node (lf 125906229469349) (lf 9150341751067296202780) (lf 125906229469349) (lf 125906229469349)) (node (lf 12819226783) (lf 9396355084) (lf 12819226783) (lf 12819226783)) (node (lf 68727060930605) (lf 122056528871456) (lf 68727060930605) (lf 68727060930605)) (lf 3162443))) (node (node (node (lf 4630618117) (lf 13087522846) (lf 4630618117) (lf 4630618117)) (node (lf 103915460010125) (lf 1035953266137808996) (lf 103915460010125) (lf 103915460010125)) (node (lf 14698569875) (lf 999902480496836668) (lf 14698569875) (lf 14698569875)) (node (lf 16980549813) (lf 8560181047596826542106) (lf 16980549813) (lf 16980549813))) (node (node (lf 10671546503) (lf 116561319690324) (lf 10671546503) (lf 10671546503)) (node (lf 1098981675520925874) (lf 1062947927746248716) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 12913148743045081579550) (lf 8117288045344570212364) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 9445872513900345131228) (lf 8781496945983028166692) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 52228882915343) (lf 116560312827956) (lf 52228882915343) (lf 52228882915343)) (node (lf 68723839311901) (lf 882803944261713956) (lf 68723839311901) (lf 68723839311901)) (node (lf 9076843046387410583718) (lf 129751902421006) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3326235) (lf 9445795923012080205892) (lf 3326235) (lf 3326235))) (node (node (lf 15503515811) (lf 1026906484464451612) (lf 15503515811) (lf 15503515811)) (node (lf 106115557171361) (lf 792711608869978126) (lf 106115557171361) (lf 106115557171361)) (node (lf 69826572574823) (lf 107763951239216) (lf 69826572574823) (lf 69826572574823)) (lf 3293533))) (node (node (node (lf 11208302727) (lf 878287699444989976) (lf 11208302727) (lf 11208302727)) (node (lf 11745419407) (lf 76974941724684) (lf 11745419407) (lf 11745419407)) (node (lf 6376054855) (lf 1044956068956667996) (lf 6376054855) (lf 6376054855)) (node (lf 8121032761) (lf 8191093047033168429088) (lf 8121032761) (lf 8121032761))) (node (node (lf 85232590957989897477251082) (lf 138551552344176) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1368215) (lf 12616958003) (lf 1368215) (lf 1368215)) (node (lf 2105505) (lf 7231916387398939181068) (lf 2105505) (lf 2105505)) (node (lf 9408965512754617893054) (lf 8707863092075386617892) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1318945) (lf 15301738596) (lf 1318945) (lf 1318945)) (node (lf 139100906021021) (lf 990895278289027123) (lf 139100906021021) (lf 139100906021021)) (node (lf 13282196226605860044840) (lf 7231916388498450808846) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3375413) (lf 8781695135152958406748) (lf 3375413) (lf 3375413))) (node (node (lf 101716168319113) (lf 954855487496159272) (lf 101716168319113) (lf 101716168319113)) (node (lf 680003) (lf 13288669254) (lf 680003) (lf 680003)) (node (lf 139654017630382) (lf 108864805060676) (lf 139654017630382) (lf 139654017630382)) (lf 3178857))) (node (node (node (lf 1206980094170578948) (lf 954870333990141982) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 62126769446957) (lf 135802840481860) (lf 62126769446957) (lf 62126769446957)) (node (lf 6376087579) (lf 6493893502061884063756) (lf 6376087579) (lf 6376087579)) (node (lf 16980598971) (lf 7305793446681575456800) (lf 16980598971) (lf 16980598971))) (node (node (lf 1286173) (lf 117658213859356) (lf 1286173) (lf 1286173)) (node (lf 12416622761) (lf 720660606197432346) (lf 12416622761) (lf 12416622761)) (node (lf 59930162274341) (lf 8560172032700990390284) (lf 59930162274341) (lf 59930162274341)) (node (lf 141304359002361) (lf 8707755012281399296048) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 11208532131) (lf 1026904285441196056) (lf 11208532131) (lf 11208532131)) (node (lf 9298023808193998979228) (lf 1112516664597741638) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 7449960547) (lf 96767358402586) (lf 7449960547) (lf 7449960547)) (lf 3408193)) (node (node (lf 102266259734690) (lf 7896161321232462676012) (lf 102266259734690) (lf 102266259734690)) (node (lf 12027736546106338197510) (lf 1062934183582466074) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1007715) (lf 130856648556636) (lf 1007715) (lf 1007715)) (lf 3441009)))) (node (node (node (node (lf 1204357) (lf 3539325) (lf 1204357) (lf 1204357)) (node (lf 12684992677) (lf 9298276011418640646208) (lf 12684992677) (lf 12684992677)) (node (lf 15705260226) (lf 1071946880395362340) (lf 15705260226) (lf 15705260226)) (node (lf 8121131061) (lf 7305703371390492999706) (lf 8121131061) (lf 8121131061))) (node (node (lf 10403111059) (lf 1116999922052169780) (lf 10403111059) (lf 10403111059)) (node (lf 417811) (lf 720652914179440652) (lf 417811) (lf 417811)) (node (lf 1567320846287667228) (lf 140746884644876) (lf 1567320846287667228) (lf 1567320846287667228)) (node (lf 141304224768189) (lf 9445777888822361391136) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 121508719730829) (lf 95669054717996) (lf 121508719730829) (lf 121508719730829)) (node (lf 35738222026797) (lf 1112497970349654048) (lf 35738222026797) (lf 35738222026797)) (node (lf 1892455) (lf 9445795892225754628108) (lf 1892455) (lf 1892455)) (node (lf 3260685) (lf 9445624786226239815748) (lf 3260685) (lf 3260685))) (node (node (lf 6641602578041397330052) (lf 7822194192156302082076) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 70922862583857) (lf 792710509358350348) (lf 70922862583857) (lf 70922862583857)) (node (lf 13429788193594314407980) (lf 140748226822176) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3293515))) (node (node (node (lf 11074117765) (lf 13087653934) (lf 11074117765) (lf 11074117765)) (node (lf 8707709976289488437388) (lf 1117019159479058534) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6241820741) (lf 990899679288590404) (lf 6241820741) (lf 6241820741)) (node (lf 9298276040562678857908) (lf 8560280126788628873242) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1253401) (lf 117660831318102) (lf 1253401) (lf 1253401)) (node (lf 93696104730989123072213014) (lf 9529876494) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 17114587355) (lf 8781370831999322030092) (lf 17114587355) (lf 17114587355)) (node (lf 9445872510601273245884) (lf 8707745998485074772004) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 88521357582479) (lf 12885819456) (lf 88521357582479) (lf 88521357582479)) (node (lf 95509714830349899919687724) (lf 1112511164757819428) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 62129454243941) (lf 8117261024846317568014) (lf 62129454243941) (lf 62129454243941)) (node (lf 3195173) (lf 8707854103567829532742) (lf 3195173) (lf 3195173))) (node (node (lf 26940786663461) (lf 1116978477548830748) (lf 26940786663461) (lf 26940786663461)) (node (lf 141300197728417) (lf 990869992474640398) (lf 141300197728417) (lf 141300197728417)) (node (lf 69826438324271) (lf 127555160834096) (lf 69826438324271) (lf 69826438324271)) (lf 3244383))) (node (node (node (lf 13355901063) (lf 107212585173016) (lf 13355901063) (lf 13355901063)) (node (lf 16040452239) (lf 1114163) (lf 16040452239) (lf 16040452239)) (node (lf 1108003719927611542) (lf 1044957168468295774) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 9445854497302812360888) (lf 9445471644047699640352) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 102815008792731) (lf 85772107743256) (lf 102815008792731) (lf 102815008792731)) (node (lf 1515577) (lf 13154803780) (lf 1515577) (lf 1515577)) (node (lf 7181492323) (lf 8560081960708442816524) (lf 7181492323) (lf 7181492323)) (node (lf 70927023841345) (lf 9445795905419894161444) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 1297054836638056472) (lf 16643981424) (lf 1297054836638056472) (lf 1297054836638056472)) (node (lf 106115557073053) (lf 891820483057057843) (lf 106115557073053) (lf 106115557073053)) (node (lf 128108608659625) (lf 8560172033800502018062) (lf 128108608659625) (lf 128108608659625)) (node (lf 3359031) (lf 8781695136252470034526) (lf 3359031) (lf 3359031))) (node (node (lf 6789194545579406164104) (lf 9150611973642008690728) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1859779) (lf 15838806124) (lf 1859779) (lf 1859779)) (node (lf 62129856946225) (lf 129755526299716) (lf 62129856946225) (lf 62129856946225)) (lf 3178861))) (node (node (node (lf 10470137988) (lf 878307491728326696) (lf 10470137988) (lf 10470137988)) (node (lf 11216124835161333678124) (lf 120955406835804) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 16846135515) (lf 8190993956846249820172) (lf 16846135515) (lf 16846135515)) (node (lf 16846250171) (lf 8707745996286051516448) (lf 16846250171) (lf 16846250171))) (node (node (lf 33537051025421) (lf 136349911810076) (lf 33537051025421) (lf 33537051025421)) (node (lf 12953526425) (lf 990876586591281178) (lf 12953526425) (lf 12953526425)) (node (lf 130307497681061) (lf 8117459182130410602508) (lf 130307497681061) (lf 130307497681061)) (node (lf 141304358969537) (lf 8781641067768174051376) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 1859747) (lf 1116976278525575192) (lf 1859747) (lf 1859747)) (node (lf 8523358271) (lf 1112516666074136668) (lf 8523358271) (lf 8523358271)) (node (lf 16846266603) (lf 120956614574106) (lf 16846266603) (lf 16846266603)) (lf 3178821)) (node (node (lf 128655344124066) (lf 1135001672419770412) (lf 128655344124066) (lf 128655344124066)) (node (lf 1035945575395639430) (lf 846764700003172384) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 2007267) (lf 130856782774366) (lf 2007267) (lf 2007267)) (lf 3391859))))) (node (node (node (node (node (lf 90117) (lf 3252619) (lf 90117) (lf 90117)) (node (lf 33538393350157) (lf 1035926877858742324) (lf 33538393350157) (lf 33538393350157)) (node (lf 15637995657) (lf 1044923083607834656) (lf 15637995657) (lf 15637995657)) (node (lf 2023635) (lf 130857722298476) (lf 2023635) (lf 2023635))) (node (node (lf 9961448981879698046982) (lf 1135014319756378152) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 106114751783081) (lf 135805256401000) (lf 106114751783081) (lf 106114751783081)) (node (lf 14698569883) (lf 87970325725196) (lf 14698569883) (lf 14698569883)) (node (lf 68727732019261) (lf 8560181050895361425440) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 51131384602653) (lf 136350046027806) (lf 51131384602653) (lf 51131384602653)) (node (lf 1531963) (lf 1112518860668239898) (lf 1531963) (lf 1531963)) (node (lf 134705812644005) (lf 8191345237617185357836) (lf 134705812644005) (lf 134705812644005)) (node (lf 17249018049) (lf 8117450201319434911804) (lf 17249018049) (lf 17249018049))) (node (node (lf 88255274378863047984037892) (lf 9150296715071022415900) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12953575611) (lf 1071984266676387944) (lf 12953575611) (lf 12953575611)) (node (lf 1925347) (lf 140747824168986) (lf 1925347) (lf 1925347)) (lf 3342661))) (node (node (node (lf 1597575) (lf 3539327) (lf 1597575) (lf 1597575)) (node (lf 15906218125) (lf 1144030862041284692) (lf 15906218125) (lf 15906218125)) (node (lf 6375989263) (lf 999895883427070000) (lf 6375989263) (lf 6375989263)) (node (lf 7852433461) (lf 7231970438291049119770) (lf 7852433461) (lf 7852433461))) (node (node (lf 5838725143) (lf 1144021520219095098) (lf 5838725143) (lf 5838725143)) (node (lf 93091568025198314593337380) (lf 1112497969007476748) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14832803997) (lf 8117261023746805940236) (lf 14832803997) (lf 14832803997)) (node (lf 141304224719037) (lf 8191147092427720228900) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 990895282651873420) (lf 126455380754476) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 68723570860085) (lf 1044923081459916832) (lf 68723570860085) (lf 68723570860085)) (node (lf 108203214755541699262988326) (lf 96766553096206) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3244303) (lf 9445723865418042146884) (lf 3244303) (lf 3244303))) (node (node (lf 8412526040113757855876) (lf 7084387479601361141788) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 70922862469153) (lf 999876092217769996) (lf 70922862469153) (lf 70922862469153)) (node (lf 138554371817700) (lf 120957285662756) (lf 138554371817700) (lf 138554371817700)) (lf 3227993))) (node (node (node (lf 1543626759) (lf 14362894422) (lf 1543626759) (lf 1543626759)) (node (lf 11879702671) (lf 1144052852273938544) (lf 11879702671) (lf 11879702671)) (node (lf 120960574963908) (lf 990900778800218182) (lf 120960574963908) (lf 120960574963908)) (node (lf 974935) (lf 8781695098869074690074) (lf 974935) (lf 974935))) (node (node (lf 101165338640520) (lf 1144039662764933220) (lf 101165338640520) (lf 101165338640520)) (node (lf 2023609) (lf 990890333842407438) (lf 2023609) (lf 2023609)) (node (lf 122610245099679) (lf 7305649320498383061004) (lf 122610245099679) (lf 122610245099679)) (node (lf 141304358887647) (lf 8707755005684329529380) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 122606218076303) (lf 125358553464916) (lf 122606218076303) (lf 122606218076303)) (node (lf 106115557187757) (lf 846773490995847216) (lf 106115557187757) (lf 106115557187757)) (node (lf 66527500754985) (lf 9445453619753585475598) (lf 66527500754985) (lf 66527500754985)) (node (lf 3424553) (lf 8707908146763358076998) (lf 3424553) (lf 3424553))) (node (node (lf 10920940896786848227366) (lf 9298023791147809767454) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 9445602264933595545776) (lf 1152999579060273166) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 110621361574202983892762670) (lf 108864268189756) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 3375461))) (node (node (node (lf 11342520453) (lf 1026927927893983260) (lf 11342520453) (lf 11342520453)) (node (lf 26941189365801) (lf 135800424562720) (lf 26941189365801) (lf 26941189365801)) (node (lf 8120868889) (lf 1071984263790706792) (lf 8120868889) (lf 8120868889)) (node (lf 8523849851) (lf 8560081971703559094304) (lf 8523849851) (lf 8523849851))) (node (node (lf 120407194820755) (lf 86871887822876) (lf 120407194820755) (lf 120407194820755)) (node (lf 4362543145) (lf 16577691740) (lf 4362543145) (lf 4362543145)) (node (lf 8634112179769926238370) (lf 7305757406889440149516) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 70926889590849) (lf 8191237171017337569328) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 10805829785) (lf 139654889193596) (lf 10805829785) (lf 10805829785)) (node (lf 139100905971869) (lf 1112518863486812228) (lf 139100905971869) (lf 139100905971869)) (node (lf 15638241449) (lf 8707854072781503954958) (lf 15638241449) (lf 15638241449)) (lf 3391803)) (node (node (lf 8560118009301034107016) (lf 1134999473396514856) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 11953940565910645915652) (lf 792718205939744794) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 62129722695729) (lf 127556637229126) (lf 62129722695729) (lf 62129722695729)) (lf 3342701)))) (node (node (node (node (lf 155655) (lf 3449251) (lf 155655) (lf 155655)) (node (lf 59927477723173) (lf 9150548936441364922432) (lf 59927477723173) (lf 59927477723173)) (node (lf 127556637982856) (lf 846766899026427940) (lf 127556637982856) (lf 127556637982856)) (node (lf 1859795) (lf 8117288053041151606810) (lf 1859795) (lf 1859795))) (node (node (lf 81605370723245044522893318) (lf 1135014320024813612) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 105564995961004) (lf 130853897306222) (lf 105564995961004) (lf 105564995961004)) (node (lf 51133398294557) (lf 107761535320076) (lf 51133398294557) (lf 51133398294557)) (node (lf 68727329366109) (lf 8560280130087163756576) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 121506840682651) (lf 105564391079976) (lf 121506840682651) (lf 121506840682651)) (node (lf 12685107355) (lf 1112485875721568288) (lf 12685107355) (lf 12685107355)) (node (lf 134705543946405) (lf 9445723834631716569100) (lf 134705543946405) (lf 134705543946405)) (node (lf 3252619) (lf 8560280145480326545468) (lf 3252619) (lf 3252619))) (node (node (lf 125906229436579) (lf 8412471988117571960860) (lf 125906229436579) (lf 125906229436579)) (node (lf 12819325103) (lf 1153052358504087662) (lf 12819325103) (lf 12819325103)) (node (lf 68726792478765) (lf 107762877497376) (lf 68726792478765) (lf 68726792478765)) (lf 3260743))) (node (node (node (lf 873787397950718084) (lf 3309953) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 103915728511117) (lf 1144031961552912470) (lf 103915728511117) (lf 103915728511117)) (node (lf 14698586323) (lf 882808890184990780) (lf 14698586323) (lf 14698586323)) (node (lf 16712114357) (lf 8560172040397571784730) (lf 16712114357) (lf 16712114357))) (node (node (lf 14429659287) (lf 1116999922857476160) (lf 14429659287) (lf 14429659287)) (node (lf 134702591025317) (lf 1044933529236733964) (lf 134702591025317) (lf 134702591025317)) (node (lf 1826911) (lf 6936696424625011425292) (lf 1826911) (lf 1826911)) (node (lf 139104664527037) (lf 8117414159328276348964) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 52229017165851) (lf 139649520484396) (lf 52229017165851) (lf 52229017165851)) (node (lf 35738221977629) (lf 1112519960582537248) (lf 35738221977629) (lf 35738221977629)) (node (lf 131407143526599) (lf 120955809267726) (lf 131407143526599) (lf 131407143526599)) (node (lf 3162395) (lf 8781695121958818873412) (lf 3162395) (lf 3162395))) (node (node (lf 6912598055) (lf 9371810766343270563868) (lf 6912598055) (lf 6912598055)) (node (lf 106115691323553) (lf 1152998479548645388) (lf 106115691323553) (lf 106115691323553)) (node (lf 138554371768492) (lf 130852890460196) (lf 138554371768492) (lf 138554371768492)) (lf 3195229))) (node (node (node (lf 4765048839) (lf 16644595832) (lf 4765048839) (lf 4765048839)) (node (lf 105015240155279) (lf 135805524607027) (lf 105015240155279) (lf 105015240155279)) (node (lf 1761367) (lf 1071965572093034566) (lf 1761367) (lf 1761367)) (node (lf 2023639) (lf 7231862355198526914592) (lf 2023639) (lf 2023639))) (node (node (lf 32437673631771) (lf 1144040762276560998) (lf 32437673631771) (lf 32437673631771)) (node (lf 1564839) (lf 11006271524) (lf 1564839) (lf 1564839)) (node (lf 1826977) (lf 8707601870102859120652) (lf 1826977) (lf 1826977)) (node (lf 9445881521099734106302) (lf 8707854084876131860516) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 8191210140627843104910) (lf 138552693194836) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 139100906021045) (lf 1044931877552939056) (lf 139100906021045) (lf 139100906021045)) (node (lf 66528037642281) (lf 8560027918612425900046) (lf 66528037642281) (lf 66528037642281)) (node (lf 3244337) (lf 8560289170271767347292) (lf 3244337) (lf 3244337))) (node (node (lf 101716705222821) (lf 9371720700947792756776) (lf 101716705222821) (lf 101716705222821)) (node (lf 9445602263833815416992) (lf 11812274224) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 139654017663206) (lf 129754989428796) (lf 139654017663206) (lf 139654017663206)) (lf 3408231))) (node (node (node (lf 122891) (lf 1135014318951071772) (lf 122891) (lf 122891)) (node (lf 62126769446959) (lf 135800692998180) (lf 62126769446959) (lf 62126769446959)) (node (lf 1794139) (lf 1153052355618406510) (lf 1794139) (lf 1794139)) (node (lf 17114833147) (lf 8117414157129253093408) (lf 17114833147) (lf 17114833147))) (node (node (lf 981886983952629915) (lf 102265050841116) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 8120639529) (lf 15973376110) (lf 8120639529) (lf 8120639529)) (node (lf 59930430971941) (lf 7305793435686459179020) (lf 59930430971941) (lf 59930430971941)) (node (lf 14167680482238421401664) (lf 8117459201921619902512) (lf 14167680482238421401664) (lf 14167680482238421401664))) (node (node (lf 12953329821) (lf 9150359763266782461976) (lf 12953329821) (lf 12953329821)) (node (lf 9298023808194401697948) (lf 1112510067527876678) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 7449976939) (lf 8707908115977032499214) (lf 7449976939) (lf 7449976939)) (lf 3309885)) (node (node (lf 15772115117) (lf 864785693971841068) (lf 15772115117) (lf 15772115117)) (node (lf 1630279) (lf 990876589544407066) (lf 1630279) (lf 1630279)) (node (lf 13577380161132323209264) (lf 122060555403356) (lf 13577380161132323209264) (lf 13577380161132323209264)) (lf 3285391)))) (node (node (node (node (lf 548883) (lf 3391869) (lf 548883) (lf 548883)) (node (lf 12685025453) (lf 1116998268758130752) (lf 12685025453) (lf 12685025453)) (node (lf 1794243) (lf 999889286357303332) (lf 1794243) (lf 1794243)) (node (lf 8389599349) (lf 8707601877799440515098) (lf 8389599349) (lf 8389599349))) (node (node (lf 11678236815) (lf 1026927929504596020) (lf 11678236815) (lf 11678236815)) (node (lf 434227) (lf 140754065358976) (lf 434227) (lf 434227)) (node (lf 1567303803656110108) (lf 127552744914956) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 114852675792889672658288700) (lf 8560289137286418513952) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 103914654638221) (lf 11275206696) (lf 103914654638221) (lf 103914654638221)) (node (lf 9224227824150620029082) (lf 882793492458659872) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9003056068993060733092) (lf 8707908114877520871436) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3178765) (lf 8117459212916736180292) (lf 3178765) (lf 3178765))) (node (node (lf 125905424130181) (lf 6641602571436743295004) (lf 125905424130181) (lf 125905424130181)) (node (lf 17114325167) (lf 693631317556019212) (lf 17114325167) (lf 17114325167)) (node (lf 68726792429613) (lf 127554087092256) (lf 68726792429613) (lf 68726792429613)) (lf 3195211))) (node (node (node (lf 4630814725) (lf 13087604776) (lf 4630814725) (lf 4630814725)) (node (lf 130304812884133) (lf 9150621013826612281444) (lf 130304812884133) (lf 130304812884133)) (node (lf 8043744303020015894674) (lf 1044938476770623548) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16443547861) (lf 8707755000186771390490) (lf 16443547861) (lf 16443547861))) (node (node (lf 14429708439) (lf 1135023667417153620) (lf 14429708439) (lf 14429708439)) (node (lf 1098979476296319140) (lf 1112519959240359948) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 12913288357382577569822) (lf 8191075021639542636556) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 9445872513900345000124) (lf 7305793448880598712356) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 52228882882575) (lf 116560715481146) (lf 52228882882575) (lf 52228882882575)) (node (lf 33538661785629) (lf 990882084149420068) (lf 33538661785629) (lf 33538661785629)) (node (lf 9076870068535266164902) (lf 130851414065166) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3178785) (lf 9445804930211334963268) (lf 3178785) (lf 3178785))) (node (node (lf 11745419399) (lf 9150611967044938924060) (lf 11745419399) (lf 11745419399)) (node (lf 141300197728441) (lf 846754804398522382) (lf 141300197728441) (lf 141300197728441)) (node (lf 62129856897071) (lf 108863462883376) (lf 62129856897071) (lf 62129856897071)) (lf 3342685))) (node (node (node (lf 10134610055) (lf 954870333587488792) (lf 10134610055) (lf 10134610055)) (node (lf 16040452263) (lf 135799082385420) (lf 16040452263) (lf 16040452263)) (node (lf 118211661586583) (lf 1062970467466182748) (lf 118211661586583) (lf 118211661586583)) (node (lf 113643749955258445950943288) (lf 8560027928508030550048) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 85232590957988797898440714) (lf 139651063988336) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 2023591) (lf 12617932860) (lf 2023591) (lf 2023591)) (node (lf 140752388325536) (lf 7305703363693911605260) (lf 140752388325536) (lf 140752388325536)) (node (lf 2105473) (lf 8781650068370359042084) (lf 2105473) (lf 2105473))) (node (node (lf 35736342749213) (lf 136354743648356) (lf 35736342749213) (lf 35736342749213)) (node (lf 106115557138605) (lf 990895284127760444) (lf 106115557138605) (lf 106115557138605)) (node (lf 13282196226605860028456) (lf 8560081961807954444302) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3391797) (lf 9445777921807710224476) (lf 3391797) (lf 3391797))) (node (node (lf 128105521160357) (lf 9150539916047970631720) (lf 128105521160357) (lf 128105521160357)) (node (lf 1614019) (lf 14765064284) (lf 1614019) (lf 1614019)) (node (lf 1144045712696983726) (lf 120959433146436) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3211625))) (node (node (node (lf 1206988890263601156) (lf 107212987826206) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 62126769446953) (lf 135802974699590) (lf 62126769446953) (lf 62126769446953)) (node (lf 104576584825608357357961242) (lf 7231763265011608305676) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 17114816747) (lf 8117450185926272122912) (lf 17114816747) (lf 17114816747))) (node (node (lf 18143888236557) (lf 125354795368476) (lf 18143888236557) (lf 18143888236557)) (node (lf 12416622745) (lf 738675004706947098) (lf 12416622745) (lf 12416622745)) (node (lf 107598678076773038304280612) (lf 8707745985290935238668) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 17249067261) (lf 8191345257408394657840) (lf 17249067261) (lf 17249067261))) (node (node (lf 1351843) (lf 9150611964845915668504) (lf 1351843) (lf 1351843)) (node (lf 4362592315) (lf 1112518863621029958) (lf 4362592315) (lf 4362592315)) (node (lf 8255299691) (lf 103364428267546) (lf 8255299691) (lf 8255299691)) (lf 3440961)) (node (node (lf 128654538801314) (lf 9150539918246993887276) (lf 128654538801314) (lf 128654538801314)) (node (lf 15503909063) (lf 1153006176130039834) (lf 15503909063) (lf 15503909063)) (node (lf 111830139851395718072385586) (lf 140752253354076) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 3457393)))) (node (node (node (node (lf 1335429) (lf 3359103) (lf 1335429) (lf 1335429)) (node (lf 11611185293) (lf 1026937270790029396) (lf 11611185293) (lf 11611185293)) (node (lf 6375989319) (lf 1153011673688178724) (lf 6375989319) (lf 6375989319)) (node (lf 8389566565) (lf 8117360110635189665818) (lf 8389566565) (lf 8389566565))) (node (node (lf 14161207443) (lf 1135014320561684532) (lf 14161207443) (lf 14161207443)) (node (lf 1482931) (lf 1112477078286237708) (lf 1482931) (lf 1482931)) (node (lf 14832853205) (lf 5903651734897633214476) (lf 14832853205) (lf 14832853205)) (node (lf 139105067180253) (lf 6936768495413189017636) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 846764701413228684) (lf 105564659515436) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 35738222026781) (lf 990879885126164512) (lf 35738222026781) (lf 35738222026781)) (node (lf 61029942616135) (lf 9445804899425009385484) (lf 61029942616135) (lf 61029942616135)) (node (lf 3293453) (lf 8191345268403510935620) (lf 3293453) (lf 3293453))) (node (node (lf 8412526040113757855906) (lf 774704905331245084) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 35738221944865) (lf 846753704886894604) (lf 35738221944865) (lf 35738221944865)) (node (lf 13429788191944845590572) (lf 96768029491236) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3342667))) (node (node (node (lf 13221601413) (lf 13087703092) (lf 13221601413) (lf 13221601413)) (node (lf 1433647) (lf 1135033558256975974) (lf 1433647) (lf 1433647)) (node (lf 7852499029) (lf 999906878543347780) (lf 7852499029) (lf 7852499029)) (node (lf 2023543) (lf 8707854079378573721626) (lf 2023543) (lf 2023543))) (node (node (lf 88520954929289) (lf 1035953271707844708) (lf 88520954929289) (lf 88520954929289)) (node (lf 1515699) (lf 12013649934) (lf 1515699) (lf 1515699)) (node (lf 14967070879) (lf 9445453618654073847820) (lf 14967070879) (lf 14967070879)) (node (lf 2089087) (lf 8781532974780047196196) (lf 2089087) (lf 2089087))) (node (node (lf 105014166282383) (lf 136352327729216) (lf 105014166282383) (lf 105014166282383)) (node (lf 95509714830349899919622172) (lf 1071955128611618852) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 66527500755045) (lf 6051252710184853962766) (lf 66527500755045) (lf 66527500755045)) (node (lf 3227941) (lf 8781641079862801956934) (lf 3227941) (lf 3227941))) (node (node (lf 31339370061861) (lf 1134992876326748188) (lf 31339370061861) (lf 31339370061861)) (node (lf 106115288670369) (lf 999877191729397774) (lf 106115288670369) (lf 106115288670369)) (node (lf 69826438094895) (lf 129754184122416) (lf 69826438094895) (lf 69826438094895)) (lf 3277151))) (node (node (node (lf 13356032135) (lf 878288799225069596) (lf 13356032135) (lf 13356032135)) (node (lf 131403384938639) (lf 1466504) (lf 131403384938639) (lf 131403384938639)) (node (lf 1108007568553853078) (lf 1062971566977810526) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1153058410315284664) (lf 7231916398394055458848) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 120407194837147) (lf 94568200896536) (lf 120407194837147) (lf 120407194837147)) (node (lf 4362543157) (lf 13154312260) (lf 4362543157) (lf 4362543157)) (node (lf 15504023779) (lf 8707655913298387664908) (lf 15504023779) (lf 15504023779)) (node (lf 70927023808625) (lf 7231970450385677025328) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 1297071879269629980) (lf 16912449648) (lf 1297071879269629980) (lf 1297071879269629980)) (node (lf 139101174472877) (lf 1112497972765573188) (lf 139101174472877) (lf 139101174472877)) (node (lf 16712016103) (lf 8707745986390446866446) (lf 16712016103) (lf 16712016103)) (node (lf 3408183) (lf 9445804944504986124382) (lf 3408183) (lf 3408183))) (node (node (lf 8560118009301034123428) (lf 9298185926231953539112) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1613893) (lf 15973023854) (lf 1613893) (lf 1613893)) (node (lf 70926084202601) (lf 130855037943876) (lf 70926084202601) (lf 70926084202601)) (lf 3195245))) (node (node (node (lf 11543879812) (lf 1026927928699289640) (lf 11543879812) (lf 11543879812)) (node (lf 11216124835161333678120) (lf 135804451094620) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 14832853147) (lf 8559928838321111941132) (lf 14832853147) (lf 14832853147)) (node (lf 16846119099) (lf 8781532972581023940640) (lf 16846119099) (lf 16846119099))) (node (node (lf 51129237069837) (lf 138548935098396) (lf 51129237069837) (lf 51129237069837)) (node (lf 16711688377) (lf 1112510064575086618) (lf 16711688377) (lf 16711688377)) (node (lf 125909316706469) (lf 8191246158425383026700) (lf 125909316706469) (lf 125909316706469)) (node (lf 17249067201) (lf 8560289146082511536176) (lf 17249067201) (lf 17249067201))) (node (node (lf 1351717) (lf 1134990677303492632) (lf 1351717) (lf 1351717)) (node (lf 4228341791) (lf 1112518865097424988) (lf 4228341791) (lf 4228341791)) (node (lf 1941739) (lf 122056126218266) (lf 1941739) (lf 1941739)) (lf 3195205)) (node (node (lf 1417261) (lf 1144008871808729132) (lf 1417261) (lf 1417261)) (node (lf 1630405) (lf 882793497022201888) (lf 1630405) (lf 1630405)) (node (lf 2007251) (lf 140752387571806) (lf 2007251) (lf 2007251)) (lf 3424627))))) (node (node (node (node (node (lf 155653) (lf 3375481) (lf 155653) (lf 155653)) (node (lf 59927477755949) (lf 9150539925943575281722) (lf 59927477755949) (lf 59927477755949)) (node (lf 1908933) (lf 1062937482117349408) (lf 1908933) (lf 1908933)) (node (lf 2056419) (lf 140753327095916) (lf 2056419) (lf 2056419))) (node (node (lf 9961593097067773902854) (lf 1144021519011135528) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 864788446912544936) (lf 129754385678444) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 16846119067) (lf 90169349013516) (lf 16846119067) (lf 16846119067)) (node (lf 70926889492573) (lf 8707755003485306273824) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 51131384569869) (lf 138549069316126) (lf 51131384569869) (lf 51131384569869)) (node (lf 11584834534455804051482) (lf 738678303241830432) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 134706081079493) (lf 8560280119092047478796) (lf 134706081079493) (lf 134706081079493)) (node (lf 1157564759124410560) (lf 8560172059089269456956) (lf 1157564759124410560) (lf 1157564759124410560))) (node (node (lf 88255274414891845003001860) (lf 9297870667660967264284) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12953575599) (lf 1112519965414375528) (lf 12953575599) (lf 12953575599)) (node (lf 2056427) (lf 90170691190816) (lf 2056427) (lf 2056427)) (lf 3162439))) (node (node (node (lf 1335443) (lf 3178881) (lf 1335443) (lf 1335443)) (node (lf 103915728511141) (lf 9298276022413756923988) (lf 103915728511141) (lf 103915728511141)) (node (lf 7449731087) (lf 1044931879700856880) (lf 7449731087) (lf 7449731087)) (node (lf 16980582645) (lf 8117414153830718210074) (lf 16980582645) (lf 16980582645))) (node (node (lf 10268893331) (lf 1026927930309902400) (lf 10268893331) (lf 10268893331)) (node (lf 11363716799950966136882) (lf 990890333708189708) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 16980353181) (lf 8191048000041778364428) (lf 16980353181) (lf 16980353181)) (node (lf 141304224653533) (lf 8707655926492527198244) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 990895282853224588) (lf 11543642156) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 33539064438813) (lf 1044923082466983968) (lf 33539064438813) (lf 33539064438813)) (node (lf 131407277777123) (lf 103363622961166) (lf 131407277777123) (lf 131407277777123)) (node (lf 3260687) (lf 8560289157077627813956) (lf 3260687) (lf 3260687))) (node (node (lf 1368103) (lf 9297996768450533867548) (lf 1368103) (lf 1368103)) (node (lf 96716463925156082222497824) (lf 1044912088491556876) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 130307833233580) (lf 122056797306916) (lf 130307833233580) (lf 130307833233580)) (lf 3277145))) (node (node (node (lf 2617368583) (lf 15302418532) (lf 2617368583) (lf 2617368583)) (node (lf 16040468655) (lf 135800021213210) (lf 16040468655) (lf 16040468655)) (node (lf 134155184283858) (lf 999907978054975558) (lf 134155184283858) (lf 134155184283858)) (node (lf 2040055) (lf 9445804907121590779930) (lf 2040055) (lf 2040055))) (node (node (lf 828750302635278472) (lf 126456924340326) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1564851) (lf 999897533097164814) (lf 1564851) (lf 1564851)) (node (lf 140202699612319) (lf 8117306059743079727116) (lf 140202699612319) (lf 140202699612319)) (node (lf 141304358887615) (lf 8781541981979301953572) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 122608365592719) (lf 126458065109076) (lf 122608365592719) (lf 122608365592719)) (node (lf 106115557187741) (lf 1112497971423395888) (lf 106115557187741) (lf 106115557187741)) (node (lf 66528037642341) (lf 7231862345302922264590) (lf 66528037642341) (lf 66528037642341)) (node (lf 3457321) (lf 8781695123058330501190) (lf 3457321) (lf 3457321))) (node (node (lf 97318121824421) (lf 9371810767442782191646) (lf 97318121824421) (lf 97318121824421)) (node (lf 9445602264933595545760) (lf 10335879194) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 131407411994799) (lf 120958896275516) (lf 131407411994799) (lf 131407411994799)) (lf 3391845))) (node (node (node (lf 11342651529) (lf 1035935127148740636) (lf 11342651529) (lf 11342651529)) (node (lf 62125695688749) (lf 90169080700964) (lf 62125695688749) (lf 62125695688749)) (node (lf 189124053745748) (lf 1153049057083523176) (lf 189124053745748) (lf 189124053745748)) (node (lf 8389615723) (lf 8707655924293503942688) (lf 8389615723) (lf 8389615723))) (node (node (lf 120409073901723) (lf 92369446043676) (lf 120409073901723) (lf 120409073901723)) (node (lf 4362543129) (lf 15570722920) (lf 4362543129) (lf 4362543129)) (node (lf 1876069) (lf 8117414146134136815628) (lf 1876069) (lf 1876069)) (node (lf 70926889525313) (lf 8560172052492199690288) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 12953329823) (lf 5829873772398985314328) (lf 12953329823) (lf 12953329823)) (node (lf 139100905906333) (lf 1112519962998456388) (lf 139100905906333) (lf 139100905906333)) (node (lf 16712016041) (lf 8781641049076476379150) (lf 16712016041) (lf 16712016041)) (lf 3440955)) (node (node (lf 11745468579) (lf 6862999537914772619308) (lf 11745468579) (lf 11745468579)) (node (lf 15369674949) (lf 846761401468289050) (lf 15369674949) (lf 15369674949)) (node (lf 70926084186161) (lf 129755660517446) (lf 70926084186161) (lf 70926084186161)) (lf 3162479)))) (node (node (node (node (lf 286727) (lf 3473785) (lf 286727) (lf 286727)) (node (lf 59926403915789) (lf 9371972915721065496640) (lf 59926403915789) (lf 59926403915789)) (node (lf 745551) (lf 882795696045457444) (lf 745551) (lf 745551)) (node (lf 1859763) (lf 8707583863400931000346) (lf 1859763) (lf 1859763))) (node (node (lf 96217938911367) (lf 107214061568046) (lf 96217938911367) (lf 96217938911367)) (node (lf 105564995961000) (lf 130851011485806) (lf 105564995961000) (lf 105564995961000)) (node (lf 68725718605853) (lf 108861046964236) (lf 68725718605853) (lf 68725718605853)) (node (lf 68727329366077) (lf 8707854082677108604960) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 103914386186381) (lf 116559507521576) (lf 103914386186381) (lf 103914386186381)) (node (lf 16845873339) (lf 846764694902824992) (lf 16845873339) (lf 16845873339)) (node (lf 9003074085041039229124) (lf 8560289126291302236172) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3318163) (lf 8781641074365243818044) (lf 3318163) (lf 3318163))) (node (node (lf 99517413531813) (lf 8486258964412544385052) (lf 99517413531813) (lf 99517413531813)) (node (lf 12819325087) (lf 1153057310265835630) (lf 12819325087) (lf 12819325087)) (node (lf 68727060930661) (lf 108862389141536) (lf 68727060930661) (lf 68727060930661)) (lf 3293511))) (node (node (node (lf 1089541) (lf 13087473688) (lf 1089541) (lf 1089541)) (node (lf 130304812916909) (lf 9298276023513268551766) (lf 130304812916909) (lf 130304812916909)) (node (lf 14698602707) (lf 891816089439748156) (lf 14698602707) (lf 14698602707)) (node (lf 16980549861) (lf 8117459189826991996954) (lf 16980549861) (lf 16980549861))) (node (node (lf 10671546515) (lf 1135014321366990912) (lf 10671546515) (lf 10671546515)) (node (lf 134702859460773) (lf 1044912087350706188) (lf 134702859460773) (lf 134702859460773)) (node (lf 69825364451359) (lf 7231844329804901122060) (lf 69825364451359) (lf 69825364451359)) (node (lf 139104664395965) (lf 8560136017098110894116) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 34636831121423) (lf 105564793733166) (lf 34636831121423) (lf 34636831121423)) (node (lf 68723839311925) (lf 792723697793630244) (lf 68723839311925) (lf 68723839311925)) (node (lf 9076870068535266394310) (lf 122055320911886) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3195163) (lf 9445777908613570691140) (lf 3195163) (lf 3195163))) (node (node (lf 11745435815) (lf 954848890426392604) (lf 11745435815) (lf 11745435815)) (node (lf 141300197744817) (lf 9530572814) (lf 141300197744817) (lf 141300197744817)) (node (lf 1957999) (lf 140748495257636) (lf 1957999) (lf 1957999)) (lf 3244381))) (node (node (node (lf 9597689991) (lf 16913031292) (lf 9597689991) (lf 9597689991)) (node (lf 131404458762415) (lf 76974941167628) (lf 131404458762415) (lf 131404458762415)) (node (lf 6376054867) (lf 1153030365385850950) (lf 6376054867) (lf 6376054867)) (node (lf 8121131113) (lf 7305649331493499338784) (lf 8121131113) (lf 8121131113))) (node (node (lf 85231410240267290920763402) (lf 136347495825475) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1564823) (lf 11811577904) (lf 1564823) (lf 1564823)) (node (lf 2105565) (lf 8781388846397831544844) (lf 2105565) (lf 2105565)) (node (lf 9445881521099733975230) (lf 8781641061171104284708) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 8191210140627843072142) (lf 139652204838996) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 103916399599773) (lf 1044931878560006192) (lf 103916399599773) (lf 103916399599773)) (node (lf 13282196226605860044900) (lf 8707601871202370748430) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3309873) (lf 8707863122861712195676) (lf 3309873) (lf 3309873))) (node (node (lf 97318121808009) (lf 8412580081105698816040) (lf 97318121808009) (lf 97318121808009)) (node (lf 565315) (lf 12617580604) (lf 565315) (lf 565315)) (node (lf 131407344877742) (lf 130854501072956) (lf 131407344877742) (lf 131407344877742)) (lf 3424615))) (node (node (node (lf 221195) (lf 878294296917508126) (lf 221195) (lf 221195)) (node (lf 35737416605737) (lf 135801498304560) (lf 35737416605737) (lf 35737416605737)) (node (lf 6376104027) (lf 78074720927756) (lf 6376104027) (lf 6376104027)) (node (lf 16980599019) (lf 8560136014899087638560) (lf 16980599019) (lf 16980599019))) (node (node (lf 981886983818403986) (lf 105563585773596) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 8120639513) (lf 17180917811) (lf 8120639513) (lf 8120639513)) (node (lf 57731139018789) (lf 8117450174931155845132) (lf 57731139018789) (lf 57731139018789)) (node (lf 14167680482238152966208) (lf 8191246178216592326704) (lf 14167680482238152966208) (lf 14167680482238152966208))) (node (node (lf 12953329817) (lf 9150395792063801491480) (lf 12953329817) (lf 12953329817)) (node (lf 9298023808194401632412) (lf 1044943972181000243) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 7315742819) (lf 87971265249306) (lf 7315742819) (lf 7315742819)) (lf 3350935)) (node (node (lf 15772016803) (lf 9298023798844391161900) (lf 15772016803) (lf 15772016803)) (node (lf 12027736550504854511682) (lf 999883788799164442) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 13577380161132188991536) (lf 127558113624156) (lf 13577380161132188991536) (lf 13577380161132188991536)) (lf 3309935)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3416479) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11879686285) (lf 1135012667536048192) (lf 11879686285) (lf 11879686285)) (node (lf 1925315) (lf 1044925282631090212) (lf 1925315) (lf 1925315)) (node (lf 8121131109) (lf 8781388854094412939290) (lf 8121131109) (lf 8121131109))) (node (node (lf 95668115988614) (lf 1035935128759353396) (lf 95668115988614) (lf 95668115988614)) (node (lf 483379) (lf 16577036300) (lf 483379) (lf 483379)) (node (lf 1567320846287716380) (lf 129751768203276) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 141304224768237) (lf 8707863089876363362336) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 121506840682637) (lf 136350717116456) (lf 121506840682637) (lf 121506840682637)) (node (lf 1548349) (lf 882793495881351200) (lf 1548349) (lf 1548349)) (node (lf 9003074083391570215076) (lf 8781695091172493295628) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3195149) (lf 8560181070686570725444) (lf 3195149) (lf 3195149))) (node (node (lf 125906229502117) (lf 6862963500321660567580) (lf 125906229502117) (lf 125906229502117)) (node (lf 17114325151) (lf 720652915320291340) (lf 17114325151) (lf 17114325151)) (node (lf 13429788193594314408036) (lf 129753110380576) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3244363))) (node (node (node (lf 9463472261) (lf 11543085067) (lf 9463472261) (lf 9463472261)) (node (lf 130303739076749) (lf 1117018059967430756) (lf 130303739076749) (lf 130303739076749)) (node (lf 1744981) (lf 1071960074534895676) (lf 1744981) (lf 1744981)) (node (lf 16443547829) (lf 9445624763136495632410) (lf 16443547829) (lf 16443547829))) (node (node (lf 14429642887) (lf 1035945575126450262) (lf 14429642887) (lf 14429642887)) (node (lf 1098981675319574692) (lf 1153019920293822476) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 12913288357382309134366) (lf 8560009903114404757516) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 9445872513899808129212) (lf 8117450188125295378468) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 52231030431759) (lf 116561118134336) (lf 52231030431759) (lf 52231030431759)) (node (lf 68723570810909) (lf 999889283538378788) (lf 68723570810909) (lf 68723570810909)) (node (lf 9076870067985174806694) (lf 140747018862606) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3211553) (lf 8191345269503022563398) (lf 3211553) (lf 3211553))) (node (node (lf 15503581351) (lf 1035913683719208988) (lf 15503581351) (lf 15503581351)) (node (lf 106115557105825) (lf 882783601417551886) (lf 106115557105825) (lf 106115557105825)) (node (lf 69826572574767) (lf 120958090969136) (lf 69826572574767) (lf 69826572574767)) (lf 3162463))) (node (node (node (lf 11208351879) (lf 963877532842246168) (lf 11208351879) (lf 11208351879)) (node (lf 12819226767) (lf 98415821258766) (lf 12819226767) (lf 12819226767)) (node (lf 1108007568553951430) (lf 1071977666720940124) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 141303956283625) (lf 8707601881097975398432) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 85232590957989897410068490) (lf 1135043458626453624) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 2023575) (lf 16577429564) (lf 2023575) (lf 2023575)) (node (lf 6913040483) (lf 8117360102938608271372) (lf 6913040483) (lf 6913040483)) (node (lf 70927023841401) (lf 8781695104366632828964) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 35736342749209) (lf 15435956326) (lf 35736342749209) (lf 35736342749209)) (node (lf 106115557138589) (lf 1112510066856788028) (lf 106115557138589) (lf 106115557138589)) (node (lf 136904835916005) (lf 8117450176030667472910) (lf 136904835916005) (lf 136904835916005)) (node (lf 3424565) (lf 9445804943405474496604) (lf 3424565) (lf 3424565))) (node (node (lf 128104447385737) (lf 8486529186987256873000) (lf 128104447385737) (lf 128104447385737)) (node (lf 1630403) (lf 14899282014) (lf 1630403) (lf 1630403)) (node (lf 62129856946281) (lf 122058944790596) (lf 62129856946281) (lf 62129856946281)) (lf 3228009))) (node (node (node (lf 1206988891270258698) (lf 1116999920575774750) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 11215908654132681343016) (lf 120955406614579) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14967087323) (lf 7305550241306580729868) (lf 14967087323) (lf 14967087323)) (node (lf 17114816731) (lf 8191237162221244547104) (lf 17114816731) (lf 17114816731))) (node (node (lf 33537319477275) (lf 126454307012636) (lf 33537319477275) (lf 33537319477275)) (node (lf 16711622837) (lf 792718200235491354) (lf 16711622837) (lf 16711622837)) (node (lf 130307766132963) (lf 8781532961585907662860) (lf 130307766132963) (lf 130307766132963)) (node (lf 141304359002305) (lf 8560280138883256778800) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 15235063971) (lf 1035911484695953432) (lf 15235063971) (lf 15235063971)) (node (lf 4362592303) (lf 999920075568562268) (lf 4362592303) (lf 4362592303)) (node (lf 16040960235) (lf 107762474844186) (lf 16040960235) (lf 16040960235)) (lf 3522881)) (node (node (lf 128655344124076) (lf 9150548925446248644652) (lf 128655344124076) (lf 128655344124076)) (node (lf 15503777927) (lf 738678308946083872) (lf 15503777927) (lf 15503777927)) (node (lf 2023669) (lf 127558247841886) (lf 2023669) (lf 2023669)) (lf 3482023)))) (node (node (node (node (lf 1597573) (lf 3383707) (lf 1597573) (lf 1597573)) (node (lf 15906218149) (lf 9298185950421209350228) (lf 15906218149) (lf 15906218149)) (node (lf 7449731143) (lf 882802293115224112) (lf 7449731143) (lf 7449731143)) (node (lf 8389566549) (lf 8191147086930162090010) (lf 8389566549) (lf 8389566549))) (node (node (lf 14161240211) (lf 1144021519816441908) (lf 14161240211) (lf 14161240211)) (node (lf 1532083) (lf 1112485874379390988) (lf 1532083) (lf 1532083)) (node (lf 16980353243) (lf 6493947545257412608012) (lf 16980353243) (lf 16980353243)) (node (lf 139105067180221) (lf 7231916400593078714404) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 990879889489084556) (lf 116559775957036) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 68723839311931) (lf 990890335050367008) (lf 68723839311931) (lf 68723839311931)) (node (lf 61029942616103) (lf 84671925010446) (lf 61029942616103) (lf 61029942616103)) (node (lf 3326221) (lf 8560280149878373056580) (lf 3326221) (lf 3326221))) (node (node (lf 8412490009117514285188) (lf 7822203199355556839452) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 70922862567473) (lf 882782501905924108) (lf 70922862567473) (lf 70922862567473)) (node (lf 13429788193594314358828) (lf 103365099356196) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3162451))) (node (node (node (lf 13221798021) (lf 13087752250) (lf 13221798021) (lf 13221798021)) (node (lf 61026184060943) (lf 1144040757645934694) (lf 61026184060943) (lf 61026184060943)) (node (lf 121510330785989) (lf 1044942874817134660) (lf 121510330785989) (lf 121510330785989)) (node (lf 991351) (lf 8560289133987883630618) (lf 991351) (lf 991351))) (node (node (lf 101715631349897) (lf 125357412712548) (lf 101715631349897) (lf 101715631349897)) (node (lf 1564857) (lf 9530433550) (lf 1564857) (lf 1564857)) (node (lf 17114587351) (lf 6493992581253686394892) (lf 17114587351) (lf 17114587351)) (node (lf 70927023726687) (lf 9445615761434799013924) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 122606352326799) (lf 138551351017536) (lf 122606352326799) (lf 122606352326799)) (node (lf 95509714816837451367415836) (lf 1112519960850972708) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 57731273498665) (lf 7231844330904412749838) (lf 57731273498665) (lf 57731273498665)) (node (lf 3309861) (lf 9445723866517553774662) (lf 3309861) (lf 3309861))) (node (node (lf 57727649128485) (lf 1144000075715706908) (lf 57727649128485) (lf 57727649128485)) (node (lf 141300197695665) (lf 1044913188003184654) (lf 141300197695665) (lf 141300197695665)) (node (lf 110620845065368920025317422) (lf 130853695766576) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3318163))) (node (node (node (lf 7305658333200028598407) (lf 878300893853155356) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 131404458745999) (lf 2023560) (lf 131404458745999) (lf 131404458745999)) (node (lf 8120885333) (lf 1071978766232567902) (lf 8120885333) (lf 8120885333)) (node (lf 1121531563521933496) (lf 7305703374689027883040) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 120407060603027) (lf 105563317338136) (lf 120407060603027) (lf 120407060603027)) (node (lf 3825639465) (lf 16577495108) (lf 3825639465) (lf 3825639465)) (node (lf 15772459235) (lf 8781442889593360089100) (lf 15772459235) (lf 15772459235)) (node (lf 70927023808577) (lf 8707709976285125509168) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 1297071879269629976) (lf 17046683760) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 139101174472861) (lf 1112510067393658948) (lf 139101174472861) (lf 139101174472861)) (node (lf 15638257833) (lf 8117459183229922230286) (lf 15638257833) (lf 15638257833)) (node (lf 3473719) (lf 8781713156148537688168) (lf 3473719) (lf 3473719))) (node (node (lf 8560081976655523119240) (lf 1035920280788975656) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1459221260487139394) (lf 17180983424) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 62129856913457) (lf 140750642741316) (lf 62129856913457) (lf 62129856913457)) (lf 3244397))) (node (node (node (lf 11544002701) (lf 1035935127954047016) (lf 11544002701) (lf 11544002701)) (node (lf 11216124835161333661736) (lf 122057804283998) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 14967070931) (lf 8707502790911056789516) (lf 14967070931) (lf 14967070931)) (node (lf 9372081034554964132026) (lf 9445615759235775758368) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 51131384569883) (lf 139648446742556) (lf 51131384569883) (lf 51131384569883)) (node (lf 12416524441) (lf 999897533902471194) (lf 12416524441) (lf 12416524441)) (node (lf 134706081112293) (lf 8560181039900245147660) (lf 134706081112293) (lf 134706081112293)) (node (lf 17249050873) (lf 8707863098672456384560) (lf 17249050873) (lf 17249050873))) (node (node (lf 55528357437477) (lf 7822131141761518780444) (lf 55528357437477) (lf 55528357437477)) (node (lf 8523341883) (lf 1044957166320730163) (lf 8523341883) (lf 8523341883)) (node (lf 16040943843) (lf 127553684439066) (lf 16040943843) (lf 16040943843)) (lf 3227973)) (node (node (lf 33538393350181) (lf 8486466139891008454702) (lf 33538393350181) (lf 33538393350181)) (node (lf 13356277897) (lf 891800696276959264) (lf 13356277897) (lf 13356277897)) (node (lf 2007219) (lf 129757942218856) (lf 2007219) (lf 2007219)) (lf 3473779))))) (node (node (node (node (node (lf 548869) (lf 3408249) (lf 548869) (lf 548869)) (node (lf 59926672416781) (lf 8412670166292385923136) (lf 59926672416781) (lf 59926672416781)) (node (lf 1613961) (lf 1153009474664923168) (lf 1613961) (lf 1613961)) (node (lf 2056403) (lf 140753461313646) (lf 2056403) (lf 2056403))) (node (node (lf 9961593105863866925062) (lf 1026927928967725100) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 864788446912544936) (lf 135805524836460) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 9224371956933029675162) (lf 96766418878476) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 70926889492541) (lf 9445624766435030515744) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 88521223397517) (lf 94569274638376) (lf 88521223397517) (lf 88521223397517)) (node (lf 11585104751533025091634) (lf 738678307805233184) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 134706081079461) (lf 8707854071681992327180) (lf 134706081079461) (lf 134706081079461)) (node (lf 3162371) (lf 9445615774628938547260) (lf 3162371) (lf 3162371))) (node (node (lf 88255274414894044026257412) (lf 9371657643955939688476) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12953575583) (lf 1153049059969204328) (lf 12953575583) (lf 12953575583)) (node (lf 1941613) (lf 96767761055776) (lf 1941613) (lf 1941613)) (lf 3211591))) (node (node (node (lf 1597587) (lf 3211649) (lf 1597587) (lf 1597587)) (node (lf 97318390243469) (lf 1035945569556414550) (lf 97318390243469) (lf 97318390243469)) (node (lf 5839167571) (lf 1062946278210371632) (lf 5839167571) (lf 5839167571)) (node (lf 16712114405) (lf 8117450182627737239578) (lf 16712114405) (lf 16712114405))) (node (node (lf 10671562903) (lf 1035935129564659776) (lf 10671562903) (lf 10671562903)) (node (lf 11363716797751741530148) (lf 1112510063635562508) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 139103053717661) (lf 6051252709085342334988) (lf 139103053717661) (lf 139103053717661)) (node (lf 141304224653501) (lf 8781442902787499622436) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1302559) (lf 136350985551916) (lf 1302559) (lf 1302559)) (node (lf 68723570860061) (lf 1112516662047604768) (lf 68723570860061) (lf 68723570860061)) (node (lf 131407277777095) (lf 107761669537806) (lf 131407277777095) (lf 131407277777095)) (node (lf 3293455) (lf 8707863109667572662340) (lf 3293455) (lf 3293455))) (node (node (lf 3154452519) (lf 864776897878818844) (lf 3154452519) (lf 3154452519)) (node (lf 96718788228421268288241712) (lf 1062926487001071628) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 138554371817644) (lf 127554355527716) (lf 138554371817644) (lf 138554371817644)) (lf 3490139))) (node (node (node (lf 4764852231) (lf 15436636262) (lf 4764852231) (lf 4764852231)) (node (lf 97318524477583) (lf 135800423866400) (lf 97318524477583) (lf 97318524477583)) (node (lf 134154714497220) (lf 1044943974328762438) (lf 134154714497220) (lf 134154714497220)) (node (lf 2089207) (lf 6493992592248802672672) (lf 2089207) (lf 2089207))) (node (node (lf 101165808427144) (lf 1117019164512288870) (lf 101165808427144) (lf 101165808427144)) (node (lf 1466535) (lf 10335182874) (lf 1466535) (lf 1466535)) (node (lf 1827037) (lf 8191093036038052151308) (lf 1827037) (lf 1827037)) (node (lf 140204578824383) (lf 9445624768634053771300) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 8191075032088930599054) (lf 14227996756) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 139101174472891) (lf 990888681219186736) (lf 139101174472891) (lf 139101174472891)) (node (lf 62129454227497) (lf 7305649321597894688782) (lf 62129454227497) (lf 62129454227497)) (node (lf 3178801) (lf 9445777909713082318918) (lf 3178801) (lf 3178801))) (node (node (lf 92919941079177) (lf 7084324435803647606824) (lf 92919941079177) (lf 92919941079177)) (node (lf 9445602264933595480224) (lf 10738532384) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 140203773485231) (lf 122058407919676) (lf 140203773485231) (lf 140203773485231)) (lf 3457381))) (node (node (node (lf 756688309476966532) (lf 107212853608476) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 35737416622121) (lf 98417297653796) (lf 35737416622121) (lf 35737416622121)) (node (lf 189121772027928) (lf 1071986462813962348) (lf 189121772027928) (lf 189121772027928)) (node (lf 8389615675) (lf 7231970441589584003104) (lf 8389615675) (lf 8389615675))) (node (node (lf 837756402579759250) (lf 94568469331996) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 8120705081) (lf 16577790056) (lf 8120705081) (lf 8120705081)) (node (lf 59930162520133) (lf 8560136003903971360780) (lf 59930162520133) (lf 59930162520133)) (node (lf 70926621089857) (lf 8707746005082144538672) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 106113677893785) (lf 7822194189957278826520) (lf 106113677893785) (lf 106113677893785)) (node (lf 7084401006900703232156) (lf 990900775847247923) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 1117020816129425576) (lf 9445723835731228196878) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3522875)) (node (node (lf 12550791341) (lf 7084360466799689891884) (lf 12550791341) (lf 12550791341)) (node (lf 15369543813) (lf 882790198487318554) (lf 15369543813) (lf 15369543813)) (node (lf 70926084153393) (lf 130855172161606) (lf 70926084153393) (lf 70926084153393)) (lf 3211631)))) (node (node (node (node (lf 548871) (lf 3187075) (lf 548871) (lf 548871)) (node (lf 59927477723149) (lf 1035933474928508992) (lf 59927477723149) (lf 59927477723149)) (node (lf 876635) (lf 891802895300214820) (lf 876635) (lf 876635)) (node (lf 9224480056518695862450) (lf 7231862351899992031258) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10604372102) (lf 878307492533633076) (lf 10604372102) (lf 10604372102)) (node (lf 105564995944616) (lf 135805659054190) (lf 105564995944616) (lf 105564995944616)) (node (lf 68725718556701) (lf 120955675049996) (lf 68725718556701) (lf 68725718556701)) (node (lf 68726792364093) (lf 8781641058972081029152) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 121506572230797) (lf 125355600674856) (lf 121506572230797) (lf 121506572230797)) (node (lf 138001394393243) (lf 846764698862321696) (lf 138001394393243) (lf 138001394393243)) (node (lf 9003074085041039229092) (lf 8707863078881247084556) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3326211) (lf 8560289152679581302844) (lf 3326211) (lf 3326211))) (node (node (lf 125905692598437) (lf 756690506821730332) (lf 125905692598437) (lf 125905692598437)) (node (lf 17114325179) (lf 639588122027474956) (lf 17114325179) (lf 17114325179)) (node (lf 62129722662957) (lf 120957017227296) (lf 62129722662957) (lf 62129722662957)) (lf 3342663))) (node (node (node (lf 2483134469) (lf 13087506460) (lf 2483134469) (lf 2483134469)) (node (lf 130304007577741) (lf 9372062999808240975958) (lf 130304007577741) (lf 130304007577741)) (node (lf 14430134419) (lf 990895281242079292) (lf 14430134419) (lf 14430134419)) (node (lf 16980549845) (lf 8191246166121964421146) (lf 16980549845) (lf 16980549845))) (node (node (lf 14429642899) (lf 963886881576763476) (lf 14429642899) (lf 14429642899)) (node (lf 9002857885867424759972) (lf 1112516660705427468) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12913288357382577635406) (lf 7305631306099873546252) (lf 12913288357382577635406) (lf 12913288357382577635406)) (node (lf 139104127525053) (lf 8707709969688055742500) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 52229017165839) (lf 11677859886) (lf 52229017165839) (lf 52229017165839)) (node (lf 35738221912093) (lf 846766893926080548) (lf 35738221912093) (lf 35738221912093)) (node (lf 9076870068535266394278) (lf 127552879132686) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3277083) (lf 8781713136357328388164) (lf 3277083) (lf 3277083))) (node (node (lf 15503532199) (lf 9298113862040845713436) (lf 15503532199) (lf 15503532199)) (node (lf 106115557171377) (lf 738668413341433870) (lf 106115557171377) (lf 106115557171377)) (node (lf 62129856929839) (lf 103365904662576) (lf 62129856929839) (lf 62129856929839)) (lf 3277149))) (node (node (node (lf 10134560903) (lf 17047249022) (lf 10134560903) (lf 10134560903)) (node (lf 131403519221903) (lf 98415687041036) (lf 131403519221903) (lf 131403519221903)) (node (lf 5839151175) (lf 999920072682881116) (lf 5839151175) (lf 5839151175)) (node (lf 8658034793) (lf 8117306070738196004896) (lf 8658034793) (lf 8658034793))) (node (node (lf 85232590831888008332066826) (lf 136352529055856) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 2023615) (lf 12013928496) (lf 2023615) (lf 2023615)) (node (lf 1810593) (lf 6936768482219049484300) (lf 1810593) (lf 1810593)) (node (lf 9445881518900173848766) (lf 9445723847825856102436) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 8191210140077751713934) (lf 126458199326806) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 139100906021037) (lf 1112519961656279088) (lf 139100906021037) (lf 139100906021037)) (node (lf 13282160193960349040680) (lf 8781388847497343172622) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3326257) (lf 8707908158857985982556) (lf 3326257) (lf 3326257))) (node (node (lf 128104984289445) (lf 864783494948585512) (lf 128104984289445) (lf 128104984289445)) (node (lf 581699) (lf 13154451524) (lf 581699) (lf 581699)) (node (lf 139654017663150) (lf 140750105870396) (lf 139654017663150) (lf 139654017663150)) (lf 3457383))) (node (node (node (lf 1155085) (lf 878300893987373086) (lf 1155085) (lf 1155085)) (node (lf 62125695672361) (lf 103363220308019) (lf 62125695672361) (lf 62125695672361)) (node (lf 6241869851) (lf 6051171644292049518604) (lf 6241869851) (lf 6241869851)) (node (lf 16980599003) (lf 8781496943784004911136) (lf 16980599003) (lf 16980599003))) (node (node (lf 981886983952621714) (lf 116558702215196) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12953526453) (lf 17181335680) (lf 12953526453) (lf 12953526453)) (node (lf 64328745918533) (lf 8191237151226128269324) (lf 64328745918533) (lf 64328745918533)) (node (lf 14167680481138641338432) (lf 8560181059691454447664) (lf 14167680481138641338432) (lf 14167680481138641338432))) (node (node (lf 864779649745649816) (lf 8486529178191163850776) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 9298010295745849426076) (lf 1044943973187911750) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 8255283307) (lf 90170288537626) (lf 8255283307) (lf 8255283307)) (lf 3375425)) (node (node (lf 15772115119) (lf 9371810775139363586092) (lf 15772115119) (lf 15772115119)) (node (lf 12027664488512300269574) (lf 1044919785072951322) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1007733) (lf 129757136912476) (lf 1007733) (lf 1007733)) (lf 3342703)))) (node (node (node (node (lf 1106053) (lf 3441021) (lf 1106053) (lf 1106053)) (node (lf 15906250925) (lf 1144019866925006912) (lf 15906250925) (lf 15906250925)) (node (lf 1925339) (lf 1062939681140604964) (lf 1925339) (lf 1925339)) (node (lf 8121131093) (lf 7231916395095520575514) (lf 8121131093) (lf 8121131093))) (node (node (lf 1204243) (lf 107214464221236) (lf 1204243) (lf 1204243)) (node (lf 417827) (lf 720652909616037900) (lf 417827) (lf 417827)) (node (lf 12839492372788973043740) (lf 130851279847436) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 141304224768221) (lf 8707908125872637149216) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 121508719763613) (lf 138549740404776) (lf 121508719763613) (lf 121508719763613)) (node (lf 35738222026805) (lf 1112496870838009888) (lf 35738222026805) (lf 35738222026805)) (node (lf 9003074085041038983332) (lf 9445777877827245113356) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3244301) (lf 8707755023276515573828) (lf 3244301) (lf 3244301))) (node (node (lf 125906229436549) (lf 7084324429206577840156) (lf 125906229436549) (lf 125906229436549)) (node (lf 1581121) (lf 738667313829806092) (lf 1581121) (lf 1581121)) (node (lf 13429734148749317144620) (lf 130852622024736) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3260747))) (node (node (node (lf 11074084997) (lf 13087637548) (lf 11074084997) (lf 11074084997)) (node (lf 130304812884109) (lf 1135032458745348196) (lf 130304812884109) (lf 130304812884109)) (node (lf 6241820755) (lf 891820487486259268) (lf 6241820755) (lf 6241820755)) (node (lf 16443416757) (lf 8191345245313766752282) (lf 16443416757) (lf 16443416757))) (node (node (lf 7895918115861830975622) (lf 117655261069323) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 516135) (lf 1153057303689166860) (lf 516135) (lf 516135)) (node (lf 14967070935) (lf 8707583855704349605900) (lf 14967070935) (lf 14967070935)) (node (lf 9335178535360133824700) (lf 8191237164420267802660) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 88521357615247) (lf 117660629778496) (lf 88521357615247) (lf 88521357615247)) (node (lf 95507501207548606221221916) (lf 999897534573559844) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 1908841) (lf 7231817309306648477710) (lf 1908841) (lf 1908841)) (node (lf 3277089) (lf 8560280150977884684358) (lf 3277089) (lf 3277089))) (node (node (lf 1384489) (lf 9150620974244193681436) (lf 1384489) (lf 1384489)) (node (lf 141300197728433) (lf 891790800672309262) (lf 141300197728433) (lf 141300197728433)) (node (lf 69826438324327) (lf 122057602613296) (lf 69826438324327) (lf 69826438324327)) (lf 3211615))) (node (node (node (lf 13355835527) (lf 1035935126880305176) (lf 13355835527) (lf 13355835527)) (node (lf 16040583343) (lf 135799216603150) (lf 16040583343) (lf 16040583343)) (node (lf 1108007568553951382) (lf 1153042460013756508) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1153058410315284712) (lf 8781388857392947822624) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 87421711769747) (lf 1144052856904466556) (lf 87421711769747) (lf 87421711769747)) (node (lf 9076653869361316282518) (lf 13153894451) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 7181475939) (lf 8191147079233580695564) (lf 7181475939) (lf 7181475939)) (node (lf 70927023841393) (lf 9445777891021384646692) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 35736342732825) (lf 136354877866086) (lf 35736342732825) (lf 35736342732825)) (node (lf 139101174472885) (lf 1044938474622779443) (lf 139101174472885) (lf 139101174472885)) (node (lf 15638257893) (lf 8191237152325639897102) (lf 15638257893) (lf 15638257893)) (node (lf 3473717) (lf 8707908159957497610334) (lf 3473717) (lf 3473717))) (node (node (lf 128105521225897) (lf 1026913081534218280) (lf 128105521225897) (lf 128105521225897)) (node (lf 1728707) (lf 15570370664) (lf 1728707) (lf 1728707)) (node (lf 70926084202605) (lf 127556503011396) (lf 70926084202605) (lf 70926084202605)) (lf 3309929))) (node (node (node (lf 9887652997285959254020) (lf 774711499381112872) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 11216124826914795126824) (lf 120958292656220) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 14832853203) (lf 8117206980551277395980) (lf 14832853203) (lf 14832853203)) (node (lf 17114816699) (lf 8560172043696106668064) (lf 17114816699) (lf 17114816699))) (node (node (lf 51129505521691) (lf 10469900316) (lf 51129505521691) (lf 51129505521691)) (node (lf 12953526441) (lf 846761396367941658) (lf 12953526441) (lf 12953526441)) (node (lf 130307497681093) (lf 9445615748240659480588) (lf 130307497681093) (lf 130307497681093)) (node (lf 17249067257) (lf 8707854091473201627184) (lf 17249067257) (lf 17249067257))) (node (node (lf 1368227) (lf 9150620972045170425880) (lf 1368227) (lf 1368227)) (node (lf 4362592287) (lf 1044956066809086003) (lf 4362592287) (lf 4362592287)) (node (lf 15906726115) (lf 108861986488346) (lf 15906726115) (lf 15906726115)) (lf 3547567)) (node (node (lf 128655344107682) (lf 1116987273641852972) (lf 128655344107682) (lf 128655344107682)) (node (lf 127008023044231) (lf 792721504474628128) (lf 127008023044231) (lf 127008023044231)) (node (lf 2056437) (lf 129757271130206) (lf 2056437) (lf 2056437)) (lf 3359091)))) (node (node (node (node (lf 1204359) (lf 3441023) (lf 1204359) (lf 1204359)) (node (lf 12684992653) (lf 1035944470044786772) (lf 12684992653) (lf 12684992653)) (node (lf 5302181903) (lf 891809492369981488) (lf 5302181903) (lf 5302181903)) (node (lf 8389566517) (lf 8560081968405024210970) (lf 8389566517) (lf 8389566517))) (node (node (lf 945853788618670227) (lf 878307492936286266) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1466531) (lf 1112492471449255948) (lf 1466531) (lf 1466531)) (node (lf 14832853149) (lf 6936669403027247153164) (lf 14832853149) (lf 14832853149)) (node (lf 139105067049149) (lf 7305703376888051138596) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 990895282853224602) (lf 117659287601196) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 33539064504365) (lf 990879886938439712) (lf 33539064504365) (lf 33539064504365)) (node (lf 61029808365639) (lf 87970459942926) (lf 61029808365639) (lf 61029808365639)) (node (lf 3162383) (lf 8707854102468317904964) (lf 3162383) (lf 3162383))) (node (node (lf 8412526037914533249156) (lf 6862999529118679597084) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 70922862567457) (lf 891789701160681484) (lf 70922862567457) (lf 70922862567457)) (node (lf 139104127639781) (lf 107763145932836) (lf 139104127639781) (lf 139104127639781)) (lf 3195219))) (node (node (node (lf 882795696314450053) (lf 13087801408) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 11879702695) (lf 1135043453861691504) (lf 11879702695) (lf 11879702695)) (node (lf 134705007206597) (lf 1062957273326649412) (lf 134705007206597) (lf 134705007206597)) (node (lf 1040503) (lf 8781650062872800903194) (lf 1040503) (lf 1040503))) (node (node (lf 87971199107208) (lf 1117018065000661092) (lf 87971199107208) (lf 87971199107208)) (node (lf 1515687) (lf 16577052686) (lf 1515687) (lf 1515687)) (node (lf 14967038111) (lf 6936714439023520940044) (lf 14967038111) (lf 14967038111)) (node (lf 115457138711704186634747966) (lf 8117459195324550135844) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 87421577519247) (lf 139650862661696) (lf 87421577519247) (lf 87421577519247)) (node (lf 95509714830349899516968988) (lf 1153019921904435236) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 66528037642343) (lf 8560009904213916385294) (lf 66528037642343) (lf 66528037642343)) (node (lf 3375401) (lf 8560289158177139441734) (lf 3375401) (lf 3375401))) (node (node (lf 89464347826477860678582308) (lf 8412471989217083588638) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 141300197630113) (lf 1062927586512699406) (lf 141300197630113) (lf 141300197630113)) (node (lf 110621361578709332567638062) (lf 140749300564016) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 3342687))) (node (node (node (lf 92919001325703) (lf 954870333855924252) (lf 92919001325703) (lf 92919001325703)) (node (lf 8781505959783715618958) (lf 84671522562074) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5839167513) (lf 1153043559525384286) (lf 5839167513) (lf 5839167513)) (node (lf 1153058410315186360) (lf 8117360113933724549152) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 120409073885339) (lf 116558433779736) (lf 120409073885339) (lf 120409073885339)) (node (lf 3825639449) (lf 13288128563) (lf 3825639449) (lf 3825639449)) (node (lf 15772475619) (lf 9445525676248111906828) (lf 15772475619) (lf 15772475619)) (node (lf 70927023743041) (lf 7305793455477668479024) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 10805829789) (lf 138555109113976) (lf 10805829789) (lf 10805829789)) (node (lf 103915996946589) (lf 1112511166905303108) (lf 103915996946589) (lf 103915996946589)) (node (lf 16712016101) (lf 8191345238716696985614) (lf 16712016101) (lf 16712016101)) (node (lf 3522871) (lf 9445795942803289505896) (lf 3522871) (lf 3522871))) (node (node (lf 8560118005452542083208) (lf 9150620980841263448104) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1459212463387459588) (lf 720660611901685786) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 70926084202545) (lf 120959567364166) (lf 70926084202545) (lf 70926084202545)) (lf 3260781))) (node (node (node (lf 94568470126724) (lf 107213658914856) (lf 94568470126724) (lf 94568470126724)) (node (lf 97318524526761) (lf 135804585312350) (lf 97318524526761) (lf 97318524526761)) (node (lf 16846151899) (lf 9445372553860781031436) (lf 16846151899) (lf 16846151899)) (node (lf 2072701) (lf 8117459193125526880288) (lf 2072701) (lf 2072701))) (node (node (lf 33537319477261) (lf 105563719991326) (lf 33537319477261) (lf 33537319477261)) (node (lf 16711622825) (lf 1044919782925033498) (lf 16711622825) (lf 16711622825)) (node (lf 130307766132933) (lf 8707754992490189996044) (lf 130307766132933) (lf 130307766132933)) (node (lf 141304224751809) (lf 8707908134668730171440) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 55528894308389) (lf 7895918118056491204636) (lf 55528894308389) (lf 55528894308389)) (node (lf 8523341871) (lf 1112516666208354398) (lf 8523341871) (lf 8523341871)) (node (lf 16846282987) (lf 129752707727386) (lf 16846282987) (lf 16846282987)) (lf 3260741)) (node (node (lf 26941055082509) (lf 7084387492795500675124) (lf 26941055082509) (lf 26941055082509)) (node (lf 1908935) (lf 990879888079290400) (lf 1908935) (lf 1908935)) (node (lf 2056439) (lf 130857453863016) (lf 2056439) (lf 2056439)) (lf 3506547))))))
set_option maxRecDepth 524288 in
private def p29492 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1732385c031041a13c438550cf8ce207da028c04f00a143361d5824d0519432e10a807c80a3014416b50c98a361532863c3e11f7e165a08ac115218b00d403c47f98b0209140f9475b8d1e12520d1c2b90be61fe43ad419b8346006c0cd425b80aa096c04850c38856121a85cc13f05ad420e23b860e9fe700c4385475f85721ddc3af472d90221cb2712c58321051eae7f987aa9c1312040a190b8993f38246558c9f01ee3392704ce0901e604047124e099cd603ec704471590221c525a9cb5316aa0b5a860c18f03b942fe1d18685127942f61eb8418a1770e8c6e74f079e061a147834f6d853a3db23d7c7af0fd61dfa85cc0e9216f007c04750b58cea1b32859c68f0b3142c67d48278a15f095416b4ca38c96014c22d4313853a0e341894c9b993603fc07a81031945382e12c80949937382c08280fd1935382e65880f91c1542b6347893ca1570a7418950a984b216040f944598c961162748c6870d1e3a42853c39b04f107ae0f58418a14b086c851c17303ed1f3640587cc8e9f1db43a7509f802e427a850c0210339427e0108198a10f09642c09086a13b00c4274870aa1370e8c49c5099824e023a84bc4392039425616683c0a12705cc0cf509187b2160c20c508f8b0a160c307508d84b241b2845c4190afe15f430750898736056a843c1f900420252842c4390921420e0bc81f8a0e300e4838508187b2183a83fc17303e141f60b98198a0f7041c03c507985f20f0283bc01901d941d610d8fc0a0c700e40b99062a0e7013404847698fd61da238ec76d0e3941c610d807e8e6f1fac39b46a38b0207e435181f4a0df20443d5506d8b02173a835c7cd1016207a834c017011d419e7ce8494a0cb160420c506384360662830c25920bf16047ec505d809a023a82dc58103f141660b9802aa0af1f5c1f05055849e0242829c30b01d51cbe3f5872e8d4705cc11c46998d321a8c3075051837a3eb2827c30d0cf9413610c81730339412e81f8072a093089414250478d1e083c08285991ee201d2822c59920871f843d8504185420a7c015503f9ee2166281ec25901211d363de874ca07704dc0745039827204ec16b5037835225b23f0c7bd0fc140d605784569fd7191c1c78fea8d9b191c36650338cc618fc36b85b50d7d40c614d82f3056140be65480fb1cbd1e6e3cd8410a0030e241e144498c8a112232fc6450cbd206e800881aa05b1c843edc8110fb53e0e3228f829fdb3fb4152502b86023e0a814c1011c35207640e881aa04f11c409880cea04b0b341e45023a03201ca3bdc8110ef540863c287d8a03f1cac389501d879a406e018901b00e111262b28448a0370f7c80cc71d0eda1e0a40cc78910061c8a3bac7750eee20623aac80b0ea91d8640e8760a02f03ec6ba4bdf81f62f7a80ac1af0a61404e6c58c8b01e635d2808c0f31b01403e27a860e8cb319142b08658a01b181c359500b87261732804c1051b910a9614982a4a00f191c33586c8a00b0a6c1ab82ef0c620ac2801c1311ad9400640e88048e8b1fd43a24fff8ee6202640588089ffb18b435942b585360ad27fdc7450fea20327fcc29b05de0ac20a5c753100d051e0a382cd02953fde0ac8ff58e2a3fce40887349ae735cc07d8dc49fe318c435947cf8fea1f3a3fbc6450c560bd432c47118e221fdc2f94fef89b614c27f6c7710ea720543a94feb8cee1b323acc7110eb20ae23a1c80b0e851f2640e87c88fe71fd43f94fe9820235b27f3c63505650e963b783a49fcb03ec0798d8e9fc70a7432386770c1d0abe14d82ae85670a6c1594fe18cce0c1e14a83069fbf1f2440e873e9fbb19ac3654fdb8af63f660b981f29faf029406146b988f603a235ac6b90bee1ad27eac6450c4e3ed27e9c62d0d6e3f46302850e9f9b19147e64fcf8c5e1ada7d8c6451f61145e32481b109c214ba288c5f70c0e11121e5c5110bf2145a063c4391a5502fe06382c1017d0f1e1e582bd078d3f3617f86290cb93f2e15e82cb03bd3f265098a3f0db229027e3c1151f8b00ec03c43bd8df60e2436643ad877a0eb416b47d78f02153c386c70d0fad3f0e11a8fc1807201ea7dfc7dd0efb200c3be4fbd85f6197a7ddc64508913ee601d807a88930bfc32f4443888617ec2244fb78bee181c2204227844e01ea0f1c1af0a6507760ee82bf03c53ed617f865c9f670c0432f4fb1860219727d7c6270cad3eb601781ff00e63eae13b8fa98e2a20443a44fa78bc63e8a7d2c2450b991c2e03987170e161df41f04fa389d2165a7d0c2ef07893e7e38c8f9d8fd61eba7cdc3cd09e200cc1f04f998c5a183a7cbc57b08313e562ba84189f27088c2d24f918f021cf63de873c9f1f11f43074f8d8aea16927c5c0471f1308f40434f8789021062039c06900e53e1600d8f7c9f07189432d4f81844601ea043c06b010d3dfe01981bd09da060a7bec21500f53dee12180908ff320543fc4785901e1e127bcc5d90b2d3dde15c8751103a1d627bac047010d3dbe1ca866b1edd3dce389871f901e1c7a05dc0bb05ad1cae407872a9ee31f843de871a8e77200c39d4f6f8c8e130437986cc9edb0e3c33b8312832706240c9802a9ed7191c2e48f69836a14d24efcf691472151c4ef4f698a7214f44f04f67835e14ba7b2c53909aa13ca7b1c1d703920b5a7b0c2db062e0e9a4b6c4d50a410b9616d82e512d9) (ReplayFast.packedGroup 6 0x471e2c28418a38b11bc8e1c439092547062788f78a37f02cc22d4f798ad63de28dec04d1ef543e623791af0e5643e28ddc4751f2d46e6210870ea36f03cc238812b09621edc3dc872d0f12033c00583ee848f023c1238090a36b45d403b51a9820246a2857c251215d46ce22f8158848f0e44123442f885e11620c5c18b005546c615e8148a35f04ac23880cea173145c1fc5037883a40da0a0c141217146b68b88418a35711bc094872f019d46a61e787fca34f00840cf51a587aa3e528d1c7370e49016e02d82d6a343108c0978084a2a315ec8a850bd87b242f28cfc047083e04a4079919d810a3dcc038519b8ad616cc2cb50e182e643828ccd00503313e1e2ba8f86a32f00c42749195a2ea01c28c9c5811f0d46460f981f7035a0e2c12f518f8076462a8c6c235007201fa8c5c22300fd4626117807ca30f07fc039518582f2138a8a7c62b229d45ce8b98f74a2f311448bc518385ee076a8c0c23f03e51ff621c87fca2ff108c0988088a2fb04f482e517b88a2448c8b09179883a146c1f6516d806207fc8b6517780e645d680c83e0a2e71c8438a8072a2e315e48b7c5770c1d436e32790daa2db408c88c516b8b4e106433f846b092d0ad631a82b4a2d305e428951678332067428382b0a2cb1a942d3516387e208ec28c85cca2c31e243d6515f8e1a154a8aed0830c1e15e420c515b84b207e28acc7910f6d455e1e98418a22f107488b51558bb6193c3745153890a0c440765151842e16928a7c2f50cb5444e8898f74a29b0fc48a5c8191ee9452623c847b2155451e2bd821703e54516241860ea2873d84127825b027604e481c91419ec60eec146513f8f961f1427950bd8b461aa434d9083217a183a884c57b042e442289ec1fb227715ec2d2510b843a442a89cc7210e2a01d289bc2f10c6e0ac289ac22f1f7144ce33f85a2a26300f428483e8a25f19ac368512d871e19dc368500f89fa403a895c4db0a5d1e5e27987c70f2d1f3e37886b285731f3c15c5129811e014c16b473b8e761c5c03b512784863f6a885c03d0a1215ec0b9910b0342067417882b0a24b11bc06940bb817a02ea891c46d092544863c1911f8e3a01c288ed11b07bd445e2769116a2371e143bc511989da0f8288bc3e10a361de43c283f0a22b14042d2511384763f6a888c38b2155443e258910d8f761e2a885c5050b5218bc1f4510989fe1692883c77d213944162cb87dd0efa0f82881c67b0625440616b80b1815a02c4015472f8e5e1c9404250ff8d0a17942ce50fd842a1fe287dc6850bca166287cc7a9092543de0288066a1eb08547dc50f388720f8a3b1c7630ee143c612180928f3711b43cd50ef8062427621c83de904711bc06847678ece208a84bc40f092913ee27d850b0c1d415e3f685bc80271cac23780cf00261c3a81bc51b07e1409e3f6878ca03b00c41ef501b84860a327b0c24f012525b602b903c9057015c04a4829808e205622883ee902708f47ba47c182621f04408c00b0109203e2b5823d0b7d202e02383ee9007015c04748018f961f9434947ff879a415a3fec06920351fee03490968feb0f3484e47eb80d24072385c3cd0e151f0603690268f33190481b46538c8225b2291c6410a451486320852087bf0f341ef43e3879a0f8a1eec3cd07b90f861e683e0860b0a54182463d8c7a194a360c63f0d811afe31f86be81ab01b406a40cd80da0332069c06d01a5034603680d087db0f3c1f643f1879e0fc2067c06d019d0226035808885470a4c15142a785260a9a041c06b0105022e035808a810b01ac04243ef879e0fba3bbc3731ec101c6034807080eb01a403a407780d201da3b3c7770ecd1db64058798802b1db400a47318eda1cc2394c76d0e5110a640884288f2320443c8473990221ce2239c7c108e51f1e3fa87c68fcb205440947c5902a1f123b1c8150ec51ef63de882a8ed71ef43b547d58fd620a23d2c7eb0f491c2640187088f6b200c3ea47a390061e8a3c4c8030f111e5640787948e1f203c3874707901e1c1a3d3c80f0fc91e7e40787b48be720042f9479d8ffe17ca3ccc7fb0be51e5e3fe85f288e71e9c23944298f3e10a23cac79d085110463cb84108f271e5420847918f2610423aec79908211c3e3c8841085731d7415c40158e1e0052384c70900291c1e38380149eeb107c0358f74a0571914815503386fe40ca80ac649202940d621790349fbb191c7ee465985fe19627f7c6491fdd0ef632383bc9f6719147d94faf8c8a3eba7dec6451f793ed63228fb483c719240f143f987aa0fe2364c6470d910b9617382e48da3191c36846cb8c8e1b2a219c3d708651976322865c8caf191432b46cf8c8e1b3a04fc2a1013d196e322865a85630a6c15845318c9214c27b4c6491ed114d632485348a5b19242964f678c923d9a297c6490a5d14ce324853289c70f6427143e987a60fa222ac64b08a9115e325845688b7192c22d50dd87a643727edc21d1fb53f562b08fd4a1db090c875c137012543a602b8f7aa1cf16fc25987e98fd21eee3f587baa1cb08447ec50e38c9e154a870c2110339437e0cc86351ff1437601e843f0a160fa286dc6bd1481420e23c9082a1b3193c4ac5059806e416286bc45108220fbc3c988110f0d091e12382d68fdb1ef43f650d58422090c0b981f11fb216141898092a1a71af42df50d1849e)) (q (ReplayFast.packedGroup 6 0x2ae1ea83d701551bc63788f82a6830bec37c9000a67f0be4060533d836a097a99dc819206d4c2e98584b0a6731ca43df533788923ecc033533586b20f1a999c089240609e2998c10100e94cbe09480f301121c8438a872d00e20014066532d806e0aa40e88198a65709dc17182788667087c199532982324c52993c10f00fd4c960179186a4bb11ec92e53238d5a183a829c47b0222414a990c2d7215e0c240f8531f8616039a98ec2a903a60662983d30720b54c6e9018276a633087c03e531580724c5298bc039046201ea98ac23100fd174e2c085d2a627011c81b5311849e494a970c21525c1428600b90a0a61f00dc8704e258a5a14cc3028e2521220b2c24090aaa61b136c296530b8f7e1ca4042530983e2009407653079fd6174a982c46f02520342981c03500f54c06077802503e14bfe7d58074a5fb043c86240838252056c39a87330e5a1c7c0448083081a4bee00580cea5f308647ec4171838e05c40cc52f781f6033a97acf9f00e94bce0e6828ea5e308cc2bd92c6a5df141c27c860ea1cf023c04881270476439a976c68f0ad640fa975c1a925d3135429152e781e23aba972c30b03e94b8e10e90a2a2c7011c38f878522c6021a970c24300f64b7e00b8090a5bb08dc03e51e19052011c8f0878ea5b711bc07b80cea5b3040c236875aa5af00d496ac21f00f54b1e0b9830b03ed479e1038072a2fb45f49638de70836131c6fc517da58e379c20d8df9083e34cc6f88bdb20ba45f409381431b2e36048f392d3880e376a8f3c0f7081a479a968c3df21e71ebc24844578efa43ca059c0b308ad4b3e09b8802a59b040488fc495223e1eca965c09d08654b263178444a58f10045ed52c5827a200a961c7ad25831df41ee52bfa03e01c21d7c3af03960a3a95ec101251b4a3403a405b80b2016a95dc7c10e254ae601d83e8a56f0f5420c47c581e6497a22cc2f9078902ae0558458867f1f14403417d82fa05fc19f52b591f223bc22e88f0a34f00940cf4d5ba34e019a405c41f1015352e104807693ff029404f49e989820e5436749e793ce35146a584e91a99279e4f384ed09e235aa4f3cd5b09d63562199c11900fd0cbe27d832b807a0fa2192c32f06660c944ff432186560c6c4c98317132d0c6e195831b0642279a195c99513ca0cac4f45293a526334a959c0a9014a00aa958cf6d0b9d095e018807284a7094c12b82d6a55f06f44eb52ad923a236c2318926a0b3104c82c52ab89e213ac67847c18e561c7c21187c0a53313a41f05195837a2f5a76ec4e51d5f00c48ca4e9b815e00aa667d299199d33a66748eaf197e083c1068e9a9d5f3abc76e82091d493abe10181ff1d5d33a66438cbf19d207f46654cc9999213c468952a987220e3482d52a7808e107c0454cbf840e08041028cbea54b081c95051d78c32475a951c8090fe126d62a189b4a54300c481183dea53f192432385caa53b011c60f529b882e01fc00d81f6a533082c65e529788260b2402e9040966313a42758b30a52b155c7f7529388a2335a948c71300e54a3e0a1905ca3d347a438c48119022033a883d1070e2d4a367cf8492a51707dc0f9838b04a60b5a944c04707e14a1e079820700e94a1620b80e503f14a0e0189226a5033e7424c527f806a474293ec6bd096549ee08c822b00f949e63cf8778a07f40fc03b5277848649d61da828aa4e7088c938c57b03ed49be3d78496a36f106c22891b6a4db1ebc249526b826e023a934c13720b9499e38d872700e60004042526581da498e01281f6a4c303ec92fc03100e1497618580eca4b706d429743bd8cd612f41de466d8cda19bc20c437f86fe1afa92cc0170042068292bc25d0276024a905c02f09d6482a7f9c3cd1fe549562c090e4a4a7015c04852518cc61afa927c6310ce242ac15e838b1fb60aba926c0d90625492e2ba85a6a49319ac366524788da1252922c4750831490e0179241841a01ca906c3cf241948fe28d854f21db1c343c650d5a1da435291ec3950da148ee0fd8076a47301040475237821e01f291ac70f0fb21662113c039044d48ce2ba85a2a17b15d485e8418a4631d143ab4741837e1d04279522f882e1692916c23b1ee91d063e28740a457014c1d652298c7a3ffc1d35227820201c2912c47b01d9488e07d846f092548862088f9d0921487e3228566a2df16ac2d2866d22dd48763848716a43713fc7c65219827a023a90bd12308da473290ac4170b45484e11d8092a42315e42bb843f087a183a907c3bf051d483681b856b23d9482e2cb92099ee201ca903c15304f1481613b808924071c7c3a34f919f220f82863c3cd09d2178c86352018aea173a8efc63523bd456e2c0915a8ebb415c3ae51ff8ce242aa8ecc43923b147f6100856b23e647028fdc43923f3470c3d783dea3ef00840f951c788fe471a8fac47f08fa13da8f9c7e10eb947c601984f107c547be023841f010947b63c48792a3d71ea48e151e99f3a470a8f3c43923cb470c3d487ad0e561df4067800507bd478e0978423008e114425887bf23c31ca48d051df832a0aba8eec23d011147668ec83dea3b700d47be4f89884a3e228ecc7af2245475e170863ca3ab1e7c3d44015802a1e0c1f0438f8cee0e3c36551d38fca1a428e8c22f00f5473e242848309ef13dc282860ea39b3e7420851cba24646848e4c7290f65) (ReplayFast.packedGroup 6 0x4afc4f28a4509ca0a4475787098e12407c0828af68e132d4407c8af8852313948c3829905220a5c01883cd00d204dc047801f00821c2490e871701e201cc07480e70406120c33d8a4925de2cba522d2bf019a0d8c4f28a45011e04dc2bd85a915c219fc80f934b15ed29161b18299052e00c41e68069002e008402080530e121c5c0398203278927961e6806916862d1c57a8105026e48e490e4363819a133c1b18ac6932b2ccc80f8af286c74f0c066c0cd06c644ec2728eaf09ca00c4568917716190d8e06692bf16862c2407f8362866f2cbc19b8b04932704149d98b0c86c715ec76e85a4819b4afc1b184e513262b3475784e5230e265406684f90a0e0a444f280f3148e420c9718f97061a0f5c97749e589f2141c1488a4521064b8c7cb830d07ae4e62066cb0515e6033409584c71669265627291872755264e1b184e513264ebc5784993a57e2b34978836309ca461c565436386c61abc2d54363958e4eac9e48295052607fc9c985ab16ee2984080899306a20d8c4f24993852a0a4c4c9834b13292986591840914c12dde5bb840914e94f2695f8acca2ef080c8bb5145890a451256fc4e516862d2c56f8501165944460fb911103e54f1e0d0924f0b514f165248291264a2cbc7ed81a1033a0bc48574ac795c2407c56353c3821204dc9cdc57b27352bd657a901f168d4ede20b85a8a6970a541498031040604149a5476984060cdc3b48072a57f4edc9d2413d827a024a066c299052a00c407992bf01994f06154819aa77f17dc3028512a25340e489453bd86d203641b853bb8d4e492290fc649243d2b4607f8ad0a7731694289862d0b4d4ebe9d78eaea76f15ec12181f3276b008404853b381fe04045a84af195e2407c58d53af820203cc57c4185852e0a4c0c253978062082439d93969f2315ec0fb92e322d106167c88184a1a710848694b7d96ee11b45be4a3d8a36176c35e8a3ca7531af44ae53a782023aba9d2c01515714d8605380c0a5ef10749b052ed841e4bb28d5c0f72355004e0368012a45309cc91451e181f64bda192c41f23c10c6e192831aa417083490551178066445a87cc0f721f1203e2ec880ea08f01a4823414b85c2052a982c0f726094d76370935c9053107c4145297858e4a5a88cc033223110a6114911487a30f44214479587a21e529c1c21d27054e2611093888ca714e4329535b85c24d6a0b8c03702e14a2620f9288a5d714f497552c784324b1a927c34b249d1e6629e8798a5c715ec97151858b06461281ac64b206919663138658a7330a445798a4525dd4e4e276918780624eba4b1c961127e1b8c4b15113876a0a3a7f0c2b103352ba623d92b695bf00c4104939300e529661d1827886730e1412f401594b24e9401883cd00d60a6414b80470e121c8c00a833922262b2a00aca5906722b2c01b8031079a01ac14c829715d23f840fd8207159a07340b9819d09ca100456f804700293f8652c8031079a01ac14c829700e64e9c3894aed8bb216f219cc03106722ba4278820d1fc24e6219cc0310af64ecc568820906722b3410b8fe1041200c414b8293030e13942d24339a7662b44104857b27522b840188295052e0a4c8c3871b0e7a1dac0c384e50b4619fc3528339073a2bb29d9c57b27522b849d8c6af0442169a9d7d18703fe4e4e38d873d27254eb62bd85a6a7534ea452c53aba5e22b2a9d4d0ef079a00c40358299052e1de49d3c707008e4e962008adea7471c7492f53a188da12c29cfc3d51f2d4e7608091e9a3d24a0a9cdc30b24c6039a9ccc20d27250cde1018336a72f00c414b829309da08240c352618c6a1432892c2450515407e07d9261203e44929cac24525c9449614c82952249487614c82970062487492f500ba016172a9acc03726b13d9e26d85591ecd4e4e14b8293005e061a19bc295052603fc19b539188f213da19bc39b066d470610091c0a71f11ec08884a8a71b0d1c1a8816ea717084c184824103e14e262bd830903e94e1e11b807aa70b146c2de533b88a2106c2584f8b808e107c99d8f8aa70700dc0ea81730a0206727d6c23d1f594e0609288e6a6ff0c0432d537d8a361ffa9bdc22326054de621c9122a6ef127420c53758122024c144828b00a60e1c7b15373840e1fd2840c3d7210142660209098a6e3043c23d807900fa006400e81eb83d603b29b7c2350b514db63148656a1170f4c21e849b21153e962c08fa4a6d70f3c236841b0e1d4da62e685d1072a15fc26086cca6cf1aec2e553658af607ca881c0e522054c2e097842308da4c2a9b1c43520394d860358047241946e623691b8a6bf15ac2ea85968ecf07fc03b430786fa19a418387670d7d052e9ad814b23ad41a68348078902b106c40a45c78b8e106292ac24524a91a4e3338692993f186c333858d0d21326e64d8c9e8ca706ac2d986529fc31cf438d80728ec31d847f0522985c6152c30c86e724514d76309854b0c790a9630f82a4a6b7186415142af8c620aba37fc6ff05f63e0a9acc1cd03394d5e3128656a6ab1d5415246c18cc61b02920c031248240648f853538726492297bc46f25ee407c03a535185e218d40c882b2a69f18ac9a74085810a033a9a7c2f50cb94d3617a862b055d458e20f9162a69701dc19e87698ed21c62042c40d01094d2635385a6a68f08b42d353458d5e169a9a1c77d0f25))) (q (q (ReplayFast.packedGroup 6 0x1c3c33f836d06162984342846f17e529865f593e10996313a05dc3b503f60eeca0f84d102e64e2ca1b80bb17122e1c6328291806e0734a0940bb8776507c6b292e7077607ec1da941f286e00c46b283e10f021f840b9938b24aa133c05d94331bfd02ee33f8685052229846288b79055200dc0e680ba9acb05cc0fd84e526b22f5a69cca8315020b5a2c5c20f1a4a134469a9439006213a41f087790f021f840fd83bb079a50ec2c58685284e19fc92a83b506da0c2c2678d651a724f842658d5ea8774954a188d32a873507c6975437838a08fc142543582d624f2a19c56b0bae1652a18c56b0baa16521ddd41f09a20eec892ceb11fe540268048dec9d6313c4a1843bb83f608341079433224a0ed41dd8ead1b9e50d475882450b021fe42e6817902ee0a2480a840103bd50d62f0803107c21e043f0856b0b2a1a142678eaaa84f03c48cb5125a86608340fd91250b0e0f6c1e58dad284e25442eb8ed4a8670834a18c4e91b4d50b632385d0a84f17844a8541f89a2507c1068409285a50bc26783b5006201a41e68c11284e501c1ef8c190ef215ac26591b9182550be107820d1b3950b6204820f0b0e073ca048dcf099e1ad492a8c35185e175ca12c68512b5507ea0f9424a85704146f95429881e1242a13c43918215096204870b1791508e1088288a83f10240e79409099e507a618c46d1861507ea0f8bcca84310e46ef541fa8162f4a883d10700ed50762788f9b27a21dfc207941b9f3a4212a0cc3b5280d48e627892391f354e962eb93a4a033175c80c54178d0e03e481f5409876a5022a0ac6010a19504e99680baa41300c49048fa2a82349545ed5407848a501a246c0690f021de43c187e10e1e1c742cd848d00ed503e8a280eea81b1c8c3c48828a54f049c953540b8062502a05dc0bb21ed502e21c810513255026112828ea5db0414976540784260a2aa02c4392541500e2938fa4a80313c42cd53ff82024fea9fec0f302562cd29fdc6850929363e21c8d8e96d729145b553f989ca07548264f6d9eda421a9fbc2071fe54fd62b585d51f454a66018929894b3179452c49b18a9226c29f9c1b50a654fc623d80ee9037206c35f4fab9f56479a9f7d06118114fb60799196a7d716140f953df826e4f7a9f4c2ef05ad4f9e2728ff2a7bb4f7483d53e5a4de3e6a9f1c7af26f14f86210833ca7bf4b1c1858109082e03aa9eec01724d54f6e7cd8bc8a7b304dc1859086a7af1a3c07e84949fbb1bd47ee437188a222ba1b5c37103ce0daa1b1c037017a0d8a9eac38507854f4e301809ea7a30f849e7cfbf0b354f362b591b8a35f1cb48d745258a4a172a069c30301a54f2e2b5841d0e1d4f262b5841d0f214f16102868f16a14f0e1c486cea5034a043bf53c1825611c425953b3a30a183a9d7cb091afd4eae09380d0a74b15ac2cc53998ad62f6a9cbcb0917894e4e9948bcca27f135489f8520a69705cc10c82a90341174e323864904b2174a8fec56b0bb247f23ffc41d0ffd4566236933aa0af01b4238915909611ffe28d84e90bb215ac1f091050ffe1e041319056a57f001439592daa53721644678461117148e63c087e10b3948d6305850c9ca713c42748e52a43b0cb40a55219813200aa8fec03309e2080488251e5800a4b6a8c3c45107d9071e0e881c705ad45de22884b0a277029c16b50a7840a429a85bc00121671e1481b507782563f92822c21920c1407e0b98fd9033206742c19260a03315ac8824fe9887211bc07b91e49fcb03d4844425d84ba20aa5bec6c321192dde10290b296af050c85b80ee892711bc2494b518ad6176491a4b47821e41c2249c0f709252d0e1e691fc966b0e8c0ad4b3382e60c2c10c81f0965f1f842cd44b1825611c42584b2da5b21a3c8224b09843e2bfe185810d253641dc03f4af98fb61d2250bc6bd142d0cf6036833c95ef0c2c1b64af589e208042cb4af3874609f23d5c10325b21eac8444af181fe056a570c04d006e410256fc04d00ae102a568c24b01260e1c14541979fca3fa46bc418b832e062a566c19b200a0a3a565c29b053e0682563cf9f00ed29be23780fb092929861da837094bf105c2d34a4980aa091a523c057100604e41234a458c92192c02b83f893cb363c0828d88932b03e45e2499380ee40641ef476988de11b45f64709876a0efc6e741d78776075c1474707845a4d121b7c10122450cf6238870e866f072c9e0429988e204ac068429185360a741b740cd85420a740764015802a2ae414884cf019a07ec01880730e360cdc19e80cd05321c1a19ec4cf05210a660668221053203fc19e4707842e2c2235cc4e50b450a6610b8b42852f15ec2d14291819a07ec14c829700620f3403480730e261c1c02089930d7248640478127026e087411089e5132a1c2480f82910812297a35cc993006203340fd80730e360cde3b587690d72087419b46b9a726298435c8a6f08122d5a4f2c99316664e4c5bb499393261da452389e4932703343b48a4513260cf606681fb006201cc38d876b052a0a4c2bd8217043a2d0c596833d272e19fc56f85a2948f085c0664a45842e2d1a3b4c22101991ae60188768819b03349d2410b821604dc85b86b88e7705cc888436383a2019a148c299052a0a5c01881ff052201dc5be8aff0e261cac06a4291806207fc39d8f7e819b03342678363019a) (ReplayFast.packedGroup 6 0xf843bc871f091607ac8cb80f3175a2f1492a905316662f6c093823b084a0222038c1eb071a01c2566c0ff17990e36121821102e6024c04881f100aa014c1c68acd0396073c69c4acd8486508a09ec11124b901c65eb807102790cf607f8101185d0a1e4fb8bc6827b07ac10881cf159a3fca038c07117ae04f40fd81eb039e0a1c10780bb00de05cc0f8833d1d5e13942c7859303360d04802812513750cf64fb8bf917fe2ccc5ef413d817607ac0fd820f178e073c143817303e20e0c19e8eaf09ca066c1778341099a0f12038c48b17ae08ec09e89f7006201c4389871f167127de0808bd2827b07ac4fb81eb039e07ec75784e50b1e04f24fbc1fb0912083c07880f313ee0ffc2638b3b97a20c945ea4b39975a3dd453bc3ff17a1122e05d8bc683d70f6c59c81eb0a6e091e121824683d7122c59c80bb00622cec5e48f9b0f061c7403b80f101fe04045eb82430126024400f80210046014c2788a77099a07ac5b8855d20323e945ed4a7794f629dc59e8c2e96e32a445498dcf167b084c9c58f6305112cee0fd820d182a29ac533824326e92ce624587f9167200c403b87170efa4f6a59cc0bb01fe1c2c6058a4717e907ae2638289051a0e1c0a4847b03d52cde05d8d92959b13944928acd0b1a24a2580c1011b452b9e14d93e895a3091482d49f782e6349455f8d1d1a562aec9c589f6948f03c407981011ade368c185905308f603b4012809927162836263814c93ef2ccc185847b047e03b400c8099263a0b5a3fcc20d17911c26361859d848a41b22a9c7850e250c4e18987f8891702ec3858bf4867b03cc5e68b3317890cde1db8286827b2b342c9895a817702ec09e859d20e50726084816e827b02ec1ed813d049e494c0e4840a8627093c82d908d042619dc18941c9817604f42688f60827b04f405d83db03921674929840b012604ec048805300aa13445c58b8d228244a20e4c1c9027a02ec01882850b3a507c048809300aa0cf424581cb09a20cda245d41501750cf605d813d0392507c2ce9253099e134401882850ad60f3476b8f471ea60f8420e848c866f2e1c5c49038850b15ac27485d52209092e0e7828e8393083c0fd813d0b3a1c24145413d817646f405d81c907b604f41278247a4a6102a09ec0bb00620cf409e8247049613a42f09430849702ec0e48b83170a1674048809300aa40e40e59414848f02ec19e813d048e494c0e483db0815091e018901909d213942eb80bb03921b4c2c383cd0496154c26586cf048e0894267848b0d6a1a1c9768a430d7a3d2a123c23b0bae0cdc04782470d0e0a1219bc6d32142496414187f713d627ec36e89f6848f08ec03481370272023419b82471b910cde2eb856b16e22dfc58090d308e24f243f34247866e0ed4123828505360a7433f83688aa708ec018901909d213942eb856b017607249628803026e154c11284cf09164bb4a0b8e38891700c480c84e91e1e3c2c210848a8aa74b14142867f0aa61a1c6e44553948a0ed419b8a4705360a741b442858bae15ac9d287d90f4e434c6fa413d867a072405d81fb027a17842a9413d83f60cf405d81c90da600c41ed855309d20f843c087e10e1a090c048813d0126008402a805302761b3c2c390e5050a15a42ca455384862b42142d0d521ca0a140f883b50b0606dc0e5829d0aa64c8436a86e30bea14345064ad18122014c02a802121aa0a140f881cb053a2b9c990459d848602ea19ec0bb039200c419e859d0bae17842678ed51ea20f843c1871d00ee03ec12190eb1c85167619e81c9017600c45688ed507c244143c085690fc2167434386850486024401081f30426133c7864ad180623ac480c433d817643a410681fb017600c41e68ad109d20f843bc8b371d8a090c048813d01260084769813703e6106c70a856906792cde3c283cd0ad6090c048813d0126010409b90371c224f847604ad1841a072460a41d78d0e4e920e4c0bb0392073ca1341c981761b4c7b0840924ee43a40e481d70d0a02eca098ad108da30647cd941b0efd2b463428031283a3b4a0ebc0312032122c278841d181d072636981fb041a4d6456881d728261b3ca1c81c9166e2ce459e8b3b22512ce62eb93a8966f2cdc59c9128a87307ec121828889171a140188069079a15ac2eb93a5207e1f643ee870f0efa122c1ef543789e24f4293bd277039e509c05d5431a20a15a412190e4a84f502486a5415a1aa41261da9048a4ef1b4c05d92771ec3093c7b0816526d2157414652778812133c93b8031282a13c480c8c54a82b133c6d15413848604f293bc0bb03f649dc0e78285850a435293bc20f041a07ec05d84cf24ee3aaa9acc1fb20aa00843fc4285876a090c1424ed789e213a476b4ed589e213a476a530f88461c3a973c2130ff110462088d659f3a125a530c23b1665162e31686b085230d2c0fb40bb81761fd414880bb283e133c0188ded2012441a1ddc1cd261d0a4605d87f507b6161ca0f83bb044a05cc9c583b5286e0a445eb40bb8776507c26880bb0b1649541078dcf099e373401884e907c21e043f094310d0a37122c5c20f1b9102ee05d942707b6161ca0f83bb03f605cc9c584d10b1602ec1da9437052200c427483e10ef21e043f084cf14c10a4601b81cd26b2066414d82ad282a0a42530d25509d207ec03483cd17b60ed42b584252862)) (q (ReplayFast.packedGroup 6 0x4352664d31b1991435686a8076a87f08341038e9ca24300c489083e2a87b3764668820119814c6e27484ed1995021e98d8086a8771c5c3be90ee8b8b17140da84dea4f3114487792792741472e1b7810123961ecc00094398e3a489a99dc815221a4ceaa19c39b2665509608390c4a7ff1c7c7c4531981fe1faa98ac119263148760899318a21f15ac2ec8b76a1f71794a124797846e1996353924a8b13081c998871b0e321f847ce90fb081e4ffa26bc4d70b1219943cb44e1821a4c520d8c1b109c214c284bc12923dd166e03a871b0e321f847ce90970b353b6e8de84289707108c228910f1015268e17d86270e06196a4d0c6e32439267e16f82a686430c8410181ff1d510c8676d82091d390c7e2fa8b8286370c8418d831f133e0c644d0431f86520c7c4d140a9814e02a404744e38aee138aa18c685209550be0488391011d509e6c98ded0202324aa11c4b90831507e08790ca9213244c485826b121150761c483830cf93dfe0068f7ea837044c96e54178aea4912a0ac0fb1d5d456e0de8276853f14fc2a5891080c30a7c14e915a80bf018402f802aa82713fc2d153fb844249c614f829d24e14fc61cd883ea7d30b1c162829f053a07c40fb858104bd480e90190a6a4e70a7c14e9272a7c700ec11a93e2892f103c24b53e79ee6497a150c29d05424fc2568c29f053a2b429f1c29f053614240d053db853e0a7410b9270a1cb08440e690e4a773093c2ba85cc96af12045ab4fed85b60c5c7f68776935326a419189a2a753044406646938c3e1a4a03fc23700fd033623d80cca2bb13f48ae4e2d81e638b2618cc31185d4e9632786eea7231ccc0ac51478206451a26fc4df0a5d3b4e1098ed285570aac281819aa6fb3e7c24c5375800201da859c28527ea000485987d883c7078c986851703391f560798e268dd71a1c0eb86eb0faa1f7a86ad0d50e2d0fc611283f0a6b311dc9c853238af6455a98ec78b0f7612ba984c46f01ee4fea906c41d241949de342943295ff08ac57f525da06e40842cb5199861604928b7c2eb037d451e34784989da711ec0888ed29a97193c2a645518e1a15423dfc02f1a951cc639887be91c31184470401380261ea2569cc8b096300bc6cf40cf88a204ac258847101ea1edc3dc872d0f122b4c0674f4f89da3d3a8a0c243228d449635e8a2aa1d70f6420a93b8a1cb00dc26e50df89da4df282bc45120ad43563be83e2a0db10e464749238a36248a81cd119192538360808e0ca01b4ef408e41c9826e07227f3c5fb201935ce6b980f9020a35e21b4cfe706d10ede11683b6a033029c0a4469f8d3e4c8a7b0c21303e50e361c6810101e62faa786c6330882182c2894ec5839a00dc0b990df07752cde59b92889d83011c88b4ead885201447628ead1d823d847864ff9887237ba7b0c0511b2a04046f784011bca131c1928df69d833b1421480511d823c3675784e509da0eec6d44ec19d5a3b1421480511e1a0734a048ec09e1b01446d491190ef21e142008de5008e445c9448b371c053b062678ec0838b072c0e282d6966f14647d247fda7c643ba214c429166e1ff49508ed5887237b23fecf0d166e3b5421487fc9c2b38442d247fd879a37b470a87fd1b2538565eb8ded03f600c470a83b508720a2c1ef823b0ef2100438f8f751bc538566e481fb0412369c2bd81cd006e4bcc0b991990b4d2cde2148ed5099e364c59b8e151b913c362148d2e9dab10a40288dfc885310242144d3985a20afc0604ad380162052214ced5006234e45698ed503f610a45e9915109ca3abc07889f701f62f1c7868bc49e9704a45e24f0f82023712569ced5006234e476a915109ca3abc2808b3715a6082407f8ad5899e3612569c1fb22a215ec2d3869b09fa13d456a8ad3210642047cb4f0da2260ed4185935106cd10a65e682090af610a45e44edd8a02454276ac4091d893b4e18593089d8b01445ec45538aa620a2760cdcb020a37ba756c0511a6138462bd8e109caf433c8884e4da56e102a721c2170b4d16ae11685ab0d5645ba563c031020a2b1c71cc689248d34e603987170efa34e270ac0ff1715384618585a70d563e42706c0f31c7534ee08087fa9a730f8460ac4e522a12f7e74680fb1c192e2e76e91508ffb04043fe4b89a45e120c8074b878d5e16a25c1c60308812cde2bd8706871b2f7c5ff40718d7a12ba028cb830fea2e0c038838d00a200c459b8b871b9203fc03b87170efa0f8427283ba970f2cdc5c1838d00a200c45c380ff00ee1c5c3be8f9b1b4d2e1e3858eac966f0e3459b4b8383f601c4028942f039a00dc1dd8b7f82e6066431a8ff9051d2dc618080c0967b0e242e74b3981fe34921a7c11101da0d3c9c74051967201c402893e707752ce61c680512249291e2fe865a876f0edc14749ff85aa0b0c06044dd85360a7c0cc448b8286023a1f8c3b70495014603891bd03f601c42c383db091614dc028848b006213a41f087790f0a083403880bb07e2291c8cb43f19a761004726841f008e0fc481b85191f4a395a245c1fb00e2161c1ed848b081201460e68037077605cc9c5932d03320a6c156850d0c02182c1ec84dd21ee014401592c713fd122e1068da7071b102403841eb8946110a038c1eb00e2122c566919683d707ac0388537048f0f6c12341eb80e2122c0f589f7232d07ae018807109d2) (ReplayFast.packedGroup 6 0x129c9b74aeb82324b7256cc40f21092b3e33f911e958712842204ab194b62aae56c8ac3159e46f4560860d0bfa2bac204851327b6476c5558ab116622bf62ea8950955746f42148aaa95d743945674ad995822b62568c43928f12b0e5618aea958b1a3c9614ac395a22b3a560c40714b50a86562812f02562b0c1508ac0958b2b145ba812905422bf24abc12911c5253e236933a91c3255c470894ea9c7193c2f084511451538629f884896c313446df4b3196622d846d34ab19d5a2ac2142c031050951363d3944c96c32cc45b054df8f0a4c4aa6ec77d1f35021e11e8425010d536e02393fe96c313c45b054d995f209daa6bc1131f8946b628291ac853f0a7c48a54bba9762562a66c3d9082a5332a6ac409080e144aa69c3412145408e018902307c5534633e9080a99f102420383caa99b0f4c2d385149c5b39fc7168cf88fab1f5467654cb87121b32a64c3890df20f22a63ce0d1915530e0cb94c3191d337e66f868519b553163018444a987320c07b8c809c1b374c0808d8a97bf38345ef521f8c92487c4ea8b78a887510c683820119895306209802a94930b4c52447d58faa39caa5fc849107209a4419437f8b6a0dfaa5ec8fb11fa1b5447c4ae78abe4d3a0d9c38503662b9a519c2f314654d36179934ca96b3cb476d8d16a69b05b40604fd7820a03e457d4f078c563f849a64d739ae652d464449b79fae3c124dac9b51e0e372a4dac6890d0e3c7a4c6c9b7136a263429f898e936b152c4da49b7932226e42a089b6a977150c4aa429f853e244aa5cc54112ad277e0b680c493b313944ef89d8a96f01446e554b59ae6320407e8c8e94670ac42fd809e93bf15242a2887e93b322044678547117d27564ea89df146a276451954b380aa02425aac1031643082c3479066953f2c8454d8aa702062a7a590d4b316aa03fc59054b38202041458854b188a2210aa57c055011d52b62748db8a9574de48b08814a4b7496c1fc54a9a486372a9c8c1290f824e42a53c12f08da2e0aa1cd4390f6552963428a6ea9471a1492354a19ee646829dcc57b043a4b8c0b985a50b4e141c27c8e570ce242043079351890610628a6c031020247627ebc42919cd3dbe2ba825b049e4ee494a80930b9e3dbc2d14f5f808e107c8a648f58cae3ebc31285a291e704bc8ee48e9831a3d7a319c8f90c6623cca4f88f68c6723e447b863311ca10bc2a588fb0c7a185c47783e50942110a319c8f9105e4d4447491d70a6e14fc47a81af1fde136c1f983f511e24ad4230863307ca236428982fd00ca3f5c0c9549f8c2a151431e549d8ce61b22a4dc45108c951e6278947889f706b412f432f89f60cbc30786370341328e4018ca3011d474e252835d0d69186630c91d723a6201aa4cc57b03e9525e33d9110a92b304462881bd1841524e27884eb1e395246414911b1f35033e20d80cea0af106c82b51af8992373a8bbc4710256106c8bb933b0f6e002c8d7548f87aa0f4c2055489a91239daa43c547290d3f462fb8fd09acb12fc8df460b8c16181424347df9aca1f7a729c3db1ca6522474b52c388724b0c24c50679f3650dc3bf840f20cd50de0199436a91b029c2608148939b150429c89cc93b315044ec548b825e04a471e49d593aa522c4eb853b13b9522e2a48543146127562a5853f0a8a2752951d2a30c795226a448e5509da39e2a44c4e909d6392a410c5b1104140d62d68f6887ef40d401583f7016a116a410c6bf0bd61fcc410548782fe369aa42c2cb057a07628d6c3d323ea46b2a41d1f5245d52062ba9156a8ff173c2e581b50a6151f607987c10e261f12a3dc47528cd51e610690d48e7715ec39d4c9f8f9a1fc23bac6e5063a0e9c3ba8c9e9ebf0bc41574ed79ebe3b5c796512f872644ba7ffc3a71ffe475a2a8c5510f194e6e61981bd1815286635d8a188d270c8c34950eb87a643aa9cac22127350ebe11283ae901f1094407417589f205d24cfc623133d0aae0e982aa896300c4258535d8b024e52217c2eb26b902be057842ea1cf108487354778ce61062a3ac71324bd44de0ce913703414afe094843908de470c8fc92bf0f5149e620d9278a8e73fd492f54718062467aa37c0470d8645362e785cb047614648a6546d884601ac38f870f001e4682a35c3a30bce24e2a34c4c91b8d4f2e1e793caa8cf0f4c832515d89ea4572271c3e10f5e12520bac1750a56138a915d05504b648aaa32c56b23e63de2287c60b0a1d060e1008182a8c7146c48847dd8b96402c85a44578066470427884570fb9518610d9302a8bf07ec950545d8bba08f48284af38bce2bca9bec43902024df4941545b8c1617e42225431841a175c2b59430a0b740f42c082590042008c20c80932206416a8eec42523b94e561099394a8b31a143478dcea14708648514ee99dd23ca479885e71dcd3ba6a2c8ee50bc23ba2a2cc5e50bc63cb2a2bc1050f7d5156101940aa8a703ec6bb5451a626409e813944ca89f177428d8a1ea89b175428d856b083a16f2a25c46f289304c45c151078062441aa23c3930d9551169558cc0a02f405c6e9544383fe081c765543fa87e3762a20d06d19153f261c581f694873fe46ec496392c6286650c8fc91486510250cc6db0dbe1b5c50c4a438dce1b7452154418db61b5450a4a438dc6290a9eac28305ee4f5298dc9eb13f21b644fd50d58062)))) (q (q (q (ReplayFast.packedGroup 6 0x10541e9851921a2173413f8d650a6e1024763c4291881359668b885510920f4c44084291e5922061ec83d30a7e150429c88810d8a21ea68bc85510923df4aa384151aca102468b93371d8e06d42e693f104fe116629f8541110106d61ec801d00460f5480a853100ce0b2c0da845905194fc620a85cd118e09fc2a5887c9d8f21546b284091d0e3df468b83d319ee07ec68d90b3042e34626b2cf7d17551b1631386c490ab373c7be95471b7e0f1c42a93f1197521564249547078e36fc7438dcf03f621526a1d547078e36fc6e78855a7e2551c1e98e7d04ae1c4c38f83d5107e09cc13592a110663dd460384491a864174032884b1aca2152743c8492a8e07ec1ea8f7d1a020f4c78c80311d0e373c07f80770e2e1df476383c727e236fa7a4c1af0a693b1e1ec802307aa3b1c048808f20aa3da44f48f492abb211c2d8884e9d8f0f541e98f191efa34042148ead223208a47634f7d9efa5574aa3801d00f601e499a883eaabb551c7be955f2aba373aaafc01d25a955766df839b1b31556eaa38d98913f223c191889e9efb00747be5559917a21ec2a588beaaaf007403d835900f1555641d83171079433e2d285a7219e403aaa9c83f109a0cb441d4b8d882a2e32a8ac415045a5452aa8cf7b08512e3694f8b8caa9f3ccc28d8846aa9b0f546f451058ad63ac4882554b822601e299bc01d00464cdaaa4c3d30885551e1e98ddd099e0f4c221884129f310e46f95355887253aa812c3d31bb9215622e846310a90216008800d0e561c7c04249a9858240924d2c9a9062e0cb44d251a588f646928d1c1092345499601380e9069a03ba8d1c13727293c3e185822124c9395e2808c928cdf468c844459f8452169a042c1290109142615f82b102e1130e2d0859f0a12395c938866f0c92007420c866d08d64bbc24184c31e1e405ca7c4f0f9cae00dc016867f2a5a2f4a261ce57003a16842cf841908d600b47879355098653e2787ce57003a167c2728509083211ac016867f1d5e447c6e9466f806e007400b85090a02167c20c866f07f2102a564c101159127964f28f0f01fe040c647554588da4b42aa1d53b1fde172aaa0c47f25dd54fe298953b261954a66e782031b7d395e2d0859f0a02142401b86af0036393423d8e56923324944838269123153e601b80390a122e729aac03700722e82996c2cb0a62402a337c64b0cde53e2362c51304521432297c2cb0d8a14ba7d5c5d9040e021c11e80011f554b0617e952885c30b84a4f5231872e09cc484521982e6086499649e593ca320a787d2191e1e3224672521993ca32aa027c04f24310cee3b5833a933f4b043c94345868a49323acc42b08810e1e1c3838501250dde05083770eb10ba617481c12462267a8bfc38505060f22872c28322fd41e615190e51ec9205e3728273074d1d863b088048d271a4c9aa8816894f129c7e7405f85fa4acc02f80c291d30d84474416782ce41e20c0c5450302052a64fc2ef06a60f022f5c5b30ca6327c2f542a585be0a92a9ec48f1af154ee2e581b50b9d54e628485a49913040c644553784564c0aa9ac02f041201caa99c1b10a620f6401555318aea172aa49cf1f29263ad234ac6950b4554be1228f60aa5b10e4968552b890e519aa94c1ad2275457e8af83e2aa4f00c48f3400f8e3e15ac387800f1f11409e8139178a1bf06f486f549b8c9e526a9dbc21920bd4ec62bd93b0a6b34d649db55258176372aa91c47708f213dc2d155218b3e1062a8fc6a72a3b0884925551ba3ea52021f5c3eb0a364c3451c551986223fcaa69d4d30341545e20a82372a2b54442d355138d2a1a8484055118d3a1aac840550f88da54363428490aa1705dc1289364a78f15ec96393c689c70b2c15e81e08987169c2d2867f09ca138a059c4c3016545be0d3826922dd54261ce81fd04f1541e0849394aa0b11b42109220aa0715d447a530f88da4c3aa80c46b092153fea2c8a1ca1fb15ac87e54fd840e3de43ec87e30e3e1c747c4800123cd53ee236911ea9cb08046d752259cae169a37cc6f90d9545fe17b81ad03b144f628892b8962304449124311840e0c446ca430d8b0a0c34851431183f649c42bd913d040607fc1888b111fb24b8c284850709f208ec1818e67162e4b1c1868d6d25de42049a88e750832420c2188e7322fe34f45fd9059809a41628bfc0fb22fe04c4390872d10454d4623e84189623392c2038bf4862307ec938857b227a080ca7292e30a0e53ec963831116224bbc8409350a9f736242728eaf0af64d140cb54e789fa539c2d354f9885a4bba26bc61b09ad42162bd92e31fb64634280838b210a16a29e3c57b25c605cc284803d278d4a460189290a9ef108c11e86bd0b8153d6a178148866311b4891833109214a468b19290a9df53bc38954f3a5660302a78c5750e0d49762b585d524b953be2c09162a11710fc845520b8c9e457e8af8780a1fb17549054f859f0a43f2a76d14104864ed27b7c24f24a63dbaa75c03101f611bc8fc54e98d1e447aa73c69d0c1d53960ff8d84a61f01ac98748e591ca23dc13988eca8f30a4c1bb8f771e0d05860b09360a6df0e2485a51018722440289dc39122753c1e30f832d05453a6e17a8f06856718ac17a82b2816b02d474d51ffa5664d32872c7c70ead42161a891fe96eb527480385a69663463428491312422) (ReplayFast.packedGroup 6 0x88470842a581ee4afa14ac2111d8906961e793c8830b00cc0c240ab909a02861bb80a081470f641ea853708b214c446340a181421a4c46740a181460bec32280a101560f641ea81a511020f1416282cb07120e0c6709081229e227445185350c22189c191844902a9069605182fb014202ac20a8029062a4094224855b0abe453c32d86110bee05541c494c92a5e1be20aac8d3110a232c461889d0b1a0b740bf907881473c1c0518155111e187c0da88a9204a11242af85370ab621e445288a705ba05fc0d4858d09aa1d042ef913e82ab453c78340a1814203a6051883e81430e9420982fb02aa05ac25484270196291c05040cb8156213a050c3a9062a05ac013815502da059417d864500462ad405b82d7034a032c41e914f0141032e20a802906864a2c1c740a1804e104c07480a110de217444880cb2a79028614a8027082603a4152837b091e214c43880a1115d0dee6bc80cb10610a9614a885b10a22184050c37b05be028415286431eed109e0b58027003a01e4209816501d235cc17443a590960dde0da86e1109106ae0d5883885d305ac41742db87060bbc1a083c2854f0bbc1c1834107890a4e20a8413059e0e0ca6840ab815606d435d8d17037f1b6c36b88d4815706d40df81550526453c153889b0c4602aa153c1b502aa0a4c30e81bf01573ef44d185370892156c055429391661b5c45840ab836a02ac46088d11136220c46482dd02fe16c43cc87cb0ea60a9a055c63f0dae198c44b88bd10fe231414982dd02fe13540d482db015622e421387110ea21f0c151868709e50b6e44b82e910b106fe05181b5115a1b5c45440a390aa028c2af90248147028c0da88c111a205544598621204a112429b855b1106453c46482e304e606a444d84d502fe06fc3a08e870e7d05561e983d7088d028e0518fa110aa05541bb81b50dca0f641ea885f116222f455a8f6b0c3a22e446284490c86109c29e84d510fe453c44b829302fe0b6c3a887570e221f1c34084f286ef06d4372862726fe217c4588859156a350a051c855036a028c42f89e9204a156c9b4415587a60f5c31484a310d61102051c855036a1b941ec83d710be22344398ab506ea22e432180a31c4622f432c862710fe4dfc7f182e3034e099c42c88a102aa0a5418e83770749388e0da86e5089221fc8a782e3034e225c0bf947889470f4c1eb84a31c4521560da839710a9058e1ca816329193e860da839710aa03c40da86e5005200747d09549229e40942af8565117a067c458889710fe05fc2478da2a04b4cdca474fa188260f4c1eb844709513df61e983d708813c1e42a81b4956b0f5c1ea8ab49d8f18d428a4e878f92175c3cc4e238c5211026b2c3d907a6189c28a486b836a104c1e983d710d612a43718869088f18a42234d4388be22e268bc8cf11a61b54468435786ae3e82670c415167b0e1459e48878b1a221a5c6c361099e404a5a0d43f28792cfe45e859311a127664ec9558855b0f641e98029003a0f2c28682ad03310d8680b8c8a85230d841484ac3958622c2565c2ff1f052b0e3178ac2956f0f0c1a3835b03ed2ad625e84548a87231c2a288ba88b311642a188ce8a7b14e429e887e9523191c335908085b70b6c78343218642338466881fd1981235e31385128a87150c43f4881882a104c17d941d0789215642a88d1119e1b8c454485f90be1b7c37288d690bf234c36c88d090ab215445686e11155215637386e511a91a4e0da884b0dc221321a7d249219a1574805426581f6388a0dad025069e38143498031036a10542d284e522ea1a4c42a8dbf04ca10540da85a50a02169c018932500e62cfc5a095112a51215613286930a6e00a48a084288d2709941a781b51efa105401483d7156a2adc8678d1884cb09947be8bab04ca1a4c01881b5082a21542d285a709ca0f843c1871d04ae54a45498a912a212156132834f18d11a4e1308ab1069e09940da8a9318d243aca8a93b8869f0f4c6ee869300a20d3a349cf7d04ca2eaa1a7c2651efa2eac13283d3188236fc10381b52a9a3fcc38592a109ca22246a185d90b1a2e344458265183606d41ec801d07ae2b2c34f94f884cb3df41ec83d307aa09946df8409296a4cdc424884b0a9614fc4199015108d09960da9547106e2124138826504de20fc41c883305ee45fa0dacf7d193206d420980270d26215421a834f10aa53e48124855a8be4092349cd8303f6409412b87170efa4d8caad80f3204a06d442a8315105e21041b2835f06b20d34426883b107e20f430e82db0d2521567be954709120474a7c885e9033104c93246c59032425a124d00f0b4506d61ec83d307aa212442a8249036a09fc7b486c511023cb42048c409103008c42a81b51a2e21241ec824907aa3da413f86c52aa106d61248d1710aa3a1c7be954707a6008c0488881081206d4a5a8d65042e3ab26b2c3d32a9d2206011809107a6310468b8855085214dca4746c58a6e0f641e9888110fa151c2a588bb0d8a231a124c8551092551c20a83d907aa359476390d10492173480a8531057e0b2c1e2828c84930f6400e802307aa09fc124853127e23eccaafc067291d43467638d1710aa0f4c79690d1049e10a2868c3d31e5a008c04884289d8f345c42a83d3004614dc20490d101223b1a868c855081214dc68b83d3049e3b1a6b2cd1710aa)) (q (ReplayFast.packedGroup 6 0x3fbc0b3838903190b860a9801d0046557a051c0a308b221f20aac15302aa0b84313801d0046019c2af8fb085c305542af948e82ab05540a98029003a067c20a85a3056e0b740e18ea485bb054c151415582a6055418a82b705ca4d0438180ca854720cc41d817f1089070e18e884c82ab213420a82e105ba168c3228153056e0f641eb83d501421bdc38182e5156236bc15182eb0c1e184432a82f10a5a05540e1887b10fa14f42c68efe83870b8c453888f139a070a171c66301421b4c1718379102e1dbc3b8881d0fca494434885b10b1a22ea178c415003a008c01383d52a7654cc2e542eb882a104c82742dd8abe1be2151c0a10da621fc44b88d311520b7430f866306f20e9c3b987710eaa1f94151869102fe161c6b288bc85cb20cc4248273107d070e172861f05ba028445d81a90dee1c0c0e18155114a1d0c1bc8773102d0b960bf858d1d490b860a98029003a067c313802305c2523c7d8806685c3054c014801d0abe067a16cc8490b2220da0ecc3d907a63b1a0c7c6450c8e1c120c6d55d1091054e42680a109a2063c05f8849109a054c0d6837d068a0f4c1ea818f081614dc2b1856503b20b640bd84d5031a13cc30d80a10da60b9445388ab111e3d9419f82e085cb186c17282eb118e2264196907885d7186c05086d30c7a268440688950f8e3d9216cc17b085e06342a1858d09e5076642483d307aa063c20585651096054c0d682b7031e076416c884d01420f4c1ea840b0aca10542b185a30a2a0d1438283930a6e133426486d30c7a20343f982f11f6e1b442d682eb0bd10bc640387e502a606b415b818f03b20bc415d884d01420f4c1ea840b0aca10542b185a30a2a0d1438286470a6e1b4c1ec83d70c723f8c3078661108a1634348889f01421b4c2d9418f868a0f541eb884d0142132422a8153035a0df436982b707a61024032818f03b60af416c82ff05e21c143888309299e4efc2c386d10b5a4a6c42584bd254617a225ec53f116a118442b430982a606b415b8409031e076c17f837d109a028426484150b460c2416fc4bd05be233a184c309063b21142c6884886130f541eb84551e8652c47ab42df897a231429d88bc831f07440328409068a0f541eb884d0142132422a8153035a0df426684d1082a00a4011802720ea0c2416f87050c8e0e4c0c781f7053a19dc0e380b7249a2794417418f814206b4184817b0826009c0f3818d031e0c7409280ec8a87231445488cf117a17b444b44bd8a8614e429f88be863b1c4464d812110a2219442e886710c6269443482ed09790b7e0bd8029003a0c749a78fb5034218444f2812503ce2144432885d10ce218c4d282df097b163483c430987aa0f5c22a8029003a08641848705063a4d3c0d04309882a428c184829d258e086401180270c8e44b416b9061028e02da1a2c84d0142054c0d6837d099a134415b841500460bdc1c286fb0782172caab8339011e12f420481db21464b1c1868345298620ba25ec41507a600a400e83d5081643942b1821929a50df61ec83d50e8106fe0df837d06eb19a40b6c81b23ad054e20a81530b9e07ac15b884d109e20e4424884701421b5c819881f0f9a20243298845063a1c1442586130a7e18f48eb82ed107620b414d81910c6a05b4a668293193d0c762b0858e82a7213405086fb02a507ae1ec83d51e91054e42680a1107e1d440a986f7107221241358375082a0f641ea884b03d606be2e681af0e8107ae173861301421b4c896883d063a1dd41d388450ee63d9c40488470a7e18f20a9c3d3107e028437b84c1097a212c418884302a620bc0f5845d10811d4642680a1099220e441f884904d6028426882b707aa39747308ab529611d062ae85308e7f0b0416881e08e23187c30988988bdb14ec4d045eb87164b8a2d9c84b107a0b9c31e8373063a1d82279c8c1114a22fc4d0889289ab03a4369884d108e212c422883f106e184c173859309aa18f419f84f28b1f10541ec83d30df2189c0c785a70a1910be217888b110e2222217cb3f0b22163c46042b7856e213421785370142212436982610ac615942ae88451096211c2c685eb0bda20e43f88283101220fc173949e885f0f4c1ea840b07aa0f6415b9015108e21240e6842f0a7e14e442586f9108910be8de82b7039a0f541ec9015109a212420a83d3003a10bc13f883700f6169c2c88f290852344a217c847109210541e9801d107217342d98f2b085234548e883cb1eba0bae2c68844856f0984419884d0e22069e4258849085e152c402881d05d6028436983d907aa0adc0d381a90e7e20e4423884f1ed216b4928471181421b4c13087410a6e212438186f70ab620fc4278711108d1d069a7883b10660f4c014801d00460f54424840b00ce3ec43138845033e521a39fc3d907aa069c0d488391ed6211a28ac3d907a6184430d86130a2a22fa175c2eb03863fec21747118cc60de441046f987b20f4c46b40a3814611642a588c485270e24149408581e6021234ac57b1e1d1a4e2bc86948d030404644464387ae4d42314c21b2109188e2a5916e8543049c1504621845a4d2230ed3e31661128e322921e891f0944a59444785f2277a213c03107c10f1611993c682c30be40b040a5814a28ca1d2c70123a502ce21680b287070e247ee40a18cfe02821bdc01b1f010dde20f946e8687) (ReplayFast.packedGroup 6 0xc48b94023a3e23efc57a401d804606d4013801d107e212401486e71096189454882bb0de100a601181b5004e20fc42486df109d008e013801d082a0f641eb86d30dfa1bcc05380290a32172c07482e701960a6c31880ef02a62124427955d06f202841d3831502aa544c30786610ce21afc41e881f0632202441b80a3004505561618b4f170a0abc0e7824b032a159a0a9c51907b20f4c29b845905be064428940a18ede20743b98809014e0de407482e700520074369863d0bde185c35f85b1014103be06580a7003a009c0aa40cb803a1bcc42780e900521464053801d0de61b4c1bc8153019603bc33488491076557429f816c82a703a401486d302a620ec0b1881f101253848eb4163814e0de407482e70052146400e86f30da62124aae883d0a7e1afc8eb8fff0be2201419487c9106e14840f381aa82a7029c1bc80e90052146400e86fd0da620ec17383d907a60c5c3bb8fff0ee614dc16f87550c5a144c0bd935a81d3007437e884a8053007437e884b1092054c01488470c9203a40b180a7003a1bcc36983d907ae213c41d883306f2475c914880d065255543a28837053a19c40f3860f107218b4151862282c703a40b18649014e007437986d3082a0f641eb81eb0ab2173c558869902ce20ec4228837065206020b3c0a703ce09fcaaa8dae82c7029c00e86f30da6009c17280cb03d603bc427883b0b5a0dcc1ba415585ca23a406540e9803a1bcc05386490c620f641eb829b0c1e19c407486610da60f540aa8805103a213c1bf86bf206a20e20aac01d0c9218c41ec83d70536183c34b80a705ce1b4c1e9863d0c2e3edc4204029803a1bcc0144153803a1bcc29b80298052211a0a5c66b0c4a1f3a011c023108903be41e884903ce09ac41c40e986f20dcc45140cb906e09c442440ab840a3652053c027107d028e30a853b0c79009e00e8027108218bc2508f7c81430f4c1eb8ac280530f641ea82f10a59009e424801d01420ef44218389005219ac323802707b20f5c051860f0c4a117442540a3803a0aec558826104de0f0c1ad8836814300a40da801d109e212436d86ff109500a6380801c804f007441980270706213c4248701003a06d436d8acb1095009e4198415004e0bc42ae85ca804f338401382f7003a105401486f5156d009e20a83d907aa0a0c0d7401d8142029c00e85870386008e0ca81d8803b029c05580e9099a132426880a301420adc20a841307b20f4c00e83d7004e0f54077802306be0d2403c80ed0196168c119863529aa1104420814b08723bac70d8ef3236e33520a5c3d31839008e15b80a3015603a426484cd07aa0f5c22a80231dd652c47794023856e028405180ab01d213241ea83d708aa10541e980230c6a18dc2d18ef11dce3bf421c8370804702ac07483d7099a028c0508153056e0f4c00e8023088240c4033884108723072077c3d507ae115420a83d31cb639747328e611cbe10e42d184510c6a110445740a7815603a426684c909a2063c05180a10536054c15b841508260f6400e83d700f6169c05387050c562b9c3078e9b085e19f418780ca814f02ac07480a302a61bdc05340cb87a63b9c66d8efd1dee00c45ef91d88157105405080cb06a6169c1a0802708260d54076955701460adc055884d05b220bc7328cdb01e63882055c3b90155032e05082ef056e03bc2689001019503be05082ef0536054c15b83d907aa0f0416682cb052633849a686350c5614d42b382e08147054c419884d0142054c17282ef056e105442494bf04de0e1441b8c9f06a6477c2d1831d03ce372c41e832705d102860a9883302aa212c077884d1076028c29b80a10da6052c424826f106e52fc17281e7107a199c30c85d9037e1bec427414b81de054c419884904de20dca5f883b109a0c8c0f3883c81df05540a980a79066069c42640a382aa054c05189d9005200740cf82dd1b4d028e0aa8153082a0f641ea80a305ca213405080a705c614c429686fb2a75029e05180a702a60b9400e8023291e019c17c84d1056e03bc1e08385297d03be1ac82ac814f007403c815301461b4c1728155082a0f641e983d50df6550ca9f884d1092212c41d884f031a55740a586631e5634543858618814713940aa8153056e0f4c00e8167055a07ec051807901de029c7f98ee4814f21240538155109503be15b8cd91092212c053c1530a9620ca051c15302ce0ab415b8ab109ca05541ec83d501e20d64074818f0e0a028ca8b82e1017205a40538ca919b20b8c298852d0a5e0b4412d86c3029a31c466b812f10da21cc2a58874814f07ec0a982b707b20f4c1ea83091dca0b8c298852d0a5e0b4412d86c3029a206419640a382aa059c0a982ad06b203a4382834d01e207ec27282b708260f641e98023004e0f541e5850d262e17dc170816902c603bc260923d014e0e540a6809104b63dac0518cd906123b920b1c15501d20b8405c870502a60adc1ec802307aa058c04782eb05c614b4361832d1952335c638939119390cb615b83d306123b8c6a88e172722396a184c03123690bae1e983d51dde33647728e631c3e51c46a942ad882a169c1564167856e36bc1708167031b213441d8335105d059e15b8daf02aa054c1ec83d5031a0b8c29882cb02ce554a171c45910fa23142a588c6831b0adc6d783d52aa6059c1658ce11e02))) (q (q (ReplayFast.packedGroup 6 0x24ba3e6c57b043a169a2fcc5f91bbd1d861d587cc85c303dc17045d3882e1d82077c26101dd05b6037816c85bb174c16e4841853a210a05bcfaf1081016602c80b68eeb506c3ba42e3882e0b8a168c2c705a1212e1e2910a89eb13d4a73432f807a0cba007c06b001d0fae2d683ea90934fcc71248478bbe53da168c2d114911816729948884d309a4496414f8162053a0e9d14f1f06074c0cd45f9a8a63232169c5f90c0a1aca0f0c2c305a60782422d4c108651936669864d1dd5210e33d84310c1d1b9e177819a8dc733f42148f14825704ac6ab8e75025238a2095c76f1a7a04ac69b46e18dc61b8437286e712bd1b8649d86e1127911f623e954090831fdc7dd819a84df00c45c8426392122464131826f125d1b564ac895d0daa256a05bc453016d131649c84c512b520fe01b81d105e6019a36ec8ed11f21b7447e45478a8e20fc37386df12c120fe4ac86dd12b91b8e4ad89590dc624e2418c8311b9d20e68048c9284bb20e412e483d872a06aa41dc03113251bc677a8cd9280a3b922a3c93912761b6c49f41a78de2069c2a5854712a520e61ca83910b9d20de19a8ffc8deb1bd441b854b136120de4dc8547136520ce4b2897d08c6260a418d42b193120be7918eaf1a151bee38086fb2a864852416d13d21864ae2411c103178d20861ca92488a07140c8a2481da57601d240dc1ff037a088448348198e22168a40bc46b159d2046a7a808e86df1c647ce87370e261e7c080812f08461fc41b7480d8e6a1ccc396871f1021201e005919c900b4cd447b47f387362bc203fc03500fd1fc68d993a08fcb080c56347cf837a438a3e6cd9b040636722e4c23b0b911f2e1d58ea104063aaa1d5c20903fe36ba126c24d07560a2a3a0c74117491db608287bf1f3e448a21dd3bf0cee1b34aa14437887610dc3b647c989da0c223e3cb8f08522ed23e1c6dd13791e662428b888eeb088c2e3810700f90b8620f804705c11dce1e388fe8ee3088c8c5801b055d1dbe09790028ec34dbc2e7475b816a116a3abd43b26491d5608486948ea700bc8cf42e182520b823a8c12722b11d1620d91868e874efc30584870bf6144a3a0c1bd172d1cbe35d8f5e8e23473c18b46f9a976152ca5c46f7a73636ba37ac98f131615144c846f19226243c2a289148d870cd435946bf80561a5e218809e8d23110ca2088ee8cfb19f45d744dd85760b1c0f084dc8cfb07f45d9467785963fbc805466d8aea08cca9c4669979a04145e94667841e081c6d7466181f62f1232acbcb04062f32329c0ff1b9119460e690488c9b04146d74647820237c231ec1051b8118e60b9802a8c6f11dc977463582e602c2315c233170d04c664081311921188e3278a288a2b11bc9eb44fb8a2a16a41c586a904be13ec15f8fe08c3f00648d345658af215920d1c6510c9a068a30cc57b0c31186e80581ab0b95186611092e48c2f07ec03a4615983246f46a745ed8bda35ba254d359095118466a491bd182117de10b924a8be308b493a44599b962fc462d848108b117be2e991428a133db484645038d42168a0eac1051c71054e0b9821b006a07540ce90630a060ac428482bd04be4fac855907e81df03bc0a945ed9b5636a41ba8da4855f15ec9a282ae8bd330342758c3e8b930c0ca4c45c7844615ec1bd92248b6708040fe8dca8b1f49545e0454389d2150a2b3c51926cd159623f83168ac326d479145598cfe54022a4c581258d150e21c83dc8a7b0c2c5ab452f89024c8a270cbc509c22f32088c47b0221148623d83188a2b15ec1108b868223044434a450d88f60d12279c581065913561fb8dbf073e36ba262c6d912b912f61928d0c88b3084c185930088ab0e5c3824441a3b636ea1ecc32907b10cde0db8336885f0c94609441996122f3220ac813047a480a209c57b1f250fde1cd90ba87b34a7c7c7831687af040c07b8be487ab08b434e924a809f0cd4243401d803a013a1e9c01d2a41017e00e805e877b00749bb40b1803a02c21c7c01d22010e2600e91fe816b007405a4383803a53ca1bfc01d25650df600e8f9486f300741fb4375803a3e1a1b8c01d28450d7e00e915c831700740c54359803a2b821a9c01d0b8d0d2600e91ba868b00748324341803a464a19fc01d20810cd600e866c865b00749224329803a471a18ec01d22d50c6600e8f96832700740c94317803a1062015c01d00550c4e07d8d6c861f049447b42f9a2c61de2178c01d282d0bae276820906110ba693783dc85cb11c4a2442e3a92e07da170c72f10450b7e01990de85bb093c049905500424aa42c081f900a63d8c2ce8313051a19dc0a1922b29950b6682a802125ce416a15bc21f20b50abe2bd9224855b1924a1642a388a232ca14dc4291ce50a4e1c486f524910a0e082875a84d71724897424b8af607e20f5c131084603ec8ce41d98622095a0e1c21f1f7106fe6da84391b6106d6023841f235600148cf41af803a0e3c8c98fea8357007485a94770d99069e4a8854912b106561e7846d21ad063e0de8bc8831b318c0de8c18830303cc89c909682db05b4079902882db40bc6b64169a1663a720b3c4c52169058e0f98fd922d105561ad83c082a7081475440ef84165392074c2c12129032e0188c84814f178c2ec8f10814703d46bd407f821a01fa050cf3f1eb23d5c77d8d691a1a081c014c23d004f) (ReplayFast.packedGroup 6 0x147c6788cf32556146c98985d528a21e342a6823b0e1a33dc19b854e8a3f101c6604473808e321488b8aad1552339c227c20b09e215ac1e6842500d6011ca488f9b286e1e043bc868d0d061f8438f87850e1e202c944844f0a3e466c3ce808b025211ca4d1d0c921da4c4a48ac915055e26862048bd29337313c6088c4318725244629498b99da51041f142af922a133c1ff82ae8047176401142af855e347c2638d871b1a260c6c842af9906347c26384051316006e11791d100fa006c08782ae931736341138d951b0a362ca488d90930750344094915922a2f4c48a8ded13064c0c2008915080e476c6ef81fb122a262c7c58d2a93172454770898b21663bda4c1cc8f122b133c5e38d93190600d47c08401080e476c48a930303f6260c6c68f8b216635024c1c4011306397248ace5b1ce23e2c69e400d810e09dc00689150e91264e2ed90da932306f4276915e931f10045e947d789da06f43eb83e29317262c6478db507b626424c5c98b07b6263c4c8d27f0815262e2678c829307262c6dc83db044e260c6d38e971a7e52442638e929317262c4c7c4cf1b0d262e1ed927b044e260c6ca90b303f64c0c5fa820b17f1260e08a840a8a9b31cc67893130a36193c3c6870d0a9a13941dd944491ff23fc6d949619a763be24afca45154525762148e4692a70204756492f88063bb244fcdaf113e36fa496cd0d0a86340a48ccf9b07ba10e466249158e72060a484c03702e6094490c838e88cf10e423349078a8633f240fccbf199d086e9948153806a086c9938152886f10dc40f48078252201a47fcdb7019e35c2474c1292409145e28b91812255003e38f800e91af160498348d589020c5a431c86322cd234e67281fd19890b8e9948581068a05cc10d8ae905c506e61cd81b891231f14094889091a303cc5e2463fa5c63f6c18c838b2291170631f86410b810f5ea5b8b9a81fb03f46178bff01ea2faa07ec0fd07ae2fe2467cba30176316a465d525173523265d080bb18a5231e1059238918b10a45d248c3872e05ba460ce4109da384a45fd31520b522f68848bd89177083c60546a58d4a19e2254d0e124c241f208bc22d0d5e045c25448b99602393a45ad053027a0904056814c81fb040c07e8d6c916736bc458c2210ea922ae38a872d23ca489a143c489050d224e92a8b969047208c5e6410982120ed4109830b11560d9c31888928eab0c2c2bd87552a0e07dc05980212171224e3588585112522bea419322915319fc33cc57b1c850da633c83688a0b1414454430f93ca0c3a456c2170af654e2455c10915ed22a68b88710894f0cd42538fd32571216e107885a8cf7120418c461988da51b21b4c67b062d0ce6110857b269100969fd82210af6186418581f7004a05dc0bc825f06720b3c15e8391281e1aac1b485a8914f470481691dc914b15ec11184130b4e139433f928107c5228e2ec910f047a1f8c3a790a691431a3c27891f127ca1e042078b2e8cdf040c33744158bb210521d2c99b13d60e944fc466f825e19bc47940438086357224bc68f0e361c643f08f9d092e2dda44fc6870d123bda246c48d23e12276344889b887212649d187b291331dec2a14897841a1fd244ac203040e372a449d26322a5187e1039022814b029430f40439e72479c389871f0e361fb43a68b6700863ce2039c20710ea01ca448cf7323b921d638d88750e25223e27291208c471144311488d8f7a4e92445cfb3229e3eec7d78d5a9113193c2758a34910f13ac87f488588a24492129c253276d17ae2f5933c80872da402143a987620ea416b480781f6478400288068087010c79d4883a9b61de23b3c3cd0872104228ac3cf08de1c3c3d48514889b160495886a28347146c2288a26826b00bc3b34133895e04d4099844d034518f631e8dd284cb099478180f91c4d099608282649103446c989487f800252aa43ed375102921ee40a9161050521e62018ef490eb1d343f6871f008521ce0a3812b1201149e29388718b02186a437c76306092036211847101ea20347f240238ad6008a436c2c9058e017419f45678ace12ba435c0330b791cc621c91ca8b7b10e488e8828853303dc9e08731053112b621c91f10f5e16f2007c4ad001d21a6758890e90af178c42b48678bea5312256c80f095a4772432cbbd09d62eba35fc05700764f747dc9253100607a409c81e50d7e0c5a431c2bf04bd060e0de84eb03052186275935e90bf46fc651445588aa056a42ec1e9062d216e08292f50505143e2fd850e90b3146c4ee485789d64aba3d5c12f0f5517162e283f890ab48fc8bc45bd88da1a3c24842b988da4af20d4d3392741010e10385d90ad608f421294fd1f563e24407881323ba4cac2de81a925d6010c1c082b890a7081ca024851a69e3f340cf46b78d6e3f3c28583e8909f14142d147c38f86325a423c46f1af51b269fe8ff50f8919d601892cc8b7f527436483998cea0c5a0ddd5351f5254220dcc203109d005611e85df08421af400a905103fe4c947d680270e361c4c0dd81b90e9a1fb438f8279108e16fc8ee83990c8213642918133057119c63388ffc909f42c412b4695844215ec34a8e148f3354d47cf81d48d2b04243cc86949087210c370484d9f5e258a421d0070a8d1f0e6f880fb1b0109a64dc87c3134d099e4848267246209a2133c93904ce)) (q (ReplayFast.packedGroup 6 0x2f524dacdd70b5a37746ea85db0c9e1e6435e8dc1045a2dd488991511faa29024c7c4431b4e13446cf843913b236b2444c685111213ac9ab8a369227110c4de84d11b4626d42e4842913ce176c4c785ad1e6a508448949e79e7a100462b49b58b5a3c7478d89b51e4527662ed8946937b26f44ec80bb21fa3c724efcead1b3e375c87e8dd893b33ab478f49bd9d9602ec75a48cd855e26f2413c42500d615346248c450c9e176c2b5868508da1af44668791104e1ba24e6c047084a01ac63089cd18b1153662f846d0a9926f620289bc939b15ac0ca49bd9366101c5eb84cb07f613445e88bdd17aa1af423689b0936b193c2ed86bd22a2085c7d78b751481256e4ac935712b526ce2038bd290d72e7c4358b9c9363109498984512639154632785508dc71b8c5c848a9915255124d2c4cb19211b8e26582af010e321420084072882110c4d2840919e21b8c4358d0c934b10042d688e909a232642ed89138d7a16fc51148e999f63b0467748bb8baa286a2e4c047222e10a2045c71f0e56022c2e480d0914f109403583cf23da4c4a432d34323e11f4e29b84291c951b166018bf71f162ff2144c6050d8a00bc14487d1964a2c8c74b80731cc50a2630286c5005e1ed48b68e65041a0a223dacb15162639e40398e5a8c3b43f4742451f8bb6193c989851f1dd9153e2a78efb1dfe3b94a488eee8a9f18742a7479d9b4e30247c58c0e8a9b31a497b8c4c855f0abc2a6474b8852362a391c09d0d3d1b1672394fd1ca90abe20482ae8cfb302460b8a6914ca01ca157c2af0a9b133c5e3444fa1fa36521c4c8bb182d0abe24482af0712113c20384010a9a36e40ff8de30052375a30ec20d09d64d7c14487d929be3b7a2a7cee71d823bc22a6c54d1f1645b46e8454d9b66011c88b8db0889f369c20086c488831004738438995aa12241578407099e0ccc2008d8b1d823632199c4291ced08567338ec11cd1033e7568d8a81072454043800d00361014041941f17922f2c5848bcf179a0e6c0fe80cf025e05a62638bd4819f08f421288a726662f642ef81688107003400d80cf01062f2408c8bcb178a2f3c09488a70ee22f62041c0cf179a2f2c5e2823d073603d404141698af6088c8b28bdc819f0ffc263927b178a2f345e880cf17a9006e204800d801a006ca308bac803751845eb946100362d1c994863f2652089c0b48bcb047a2f3410a8bd882d336c4212823d0bba2f9c5e6816917b108562ee8205214e2be49fa401ba8c2006c1fd821526522a0c6198c470c3a10546304215844e36e200dd46100360fec2ee823d084a4ca47c58a730c3a2d1c6248be9185a05a610281292865006e1fd8227168e36cc989878f1ae21ca484b400d803600345d68169006a08546d38d531ab247f47c08d6a842b00d40b49303080207ec10a8d231a520ccc7c089e68667146c0de85dd0a9e1f4c3e887390f0a40dc7bf8d26842b35146a390b31f0235320b4c407177a101c1fd8169176206f42ee803b176e146c1998bb30cfa0e6c13e87470e961e143da91790a9e2eec432847526462efa0b4c407175d003600d816917ae1c8c212800d17922f2c11e85dd1f162bac10a847b273e2f4210acbcd073607f47a59332801b07741e58bc9179600342ee81bd187e13b44eb4169806a3e0400d8723218a4c0c97e8401023207ec0b48da7042a37f41c48f150a9a38c21c4d1fd082a3c1210acee5169a2d2c77f8eef089e36ba0b4c42502d20e2411e800d0bba06f47c58214871305a422082891b6105a60b48f8b1d860e2475941699d4a05a474f4723880e0fec5eb87230e4f3e2c5e847239b660c94376c4c718451b166cd86a99f163682346c6c5262508564748e328037006c10a42898baa00cc8824215a3b643d493d8bc9079608545eb8bd909d624841058bcc810f323c48a8289010d12a69d8863e816f2e8c5d285ad16ea02dc4c98baa85130a245c84473a69e3f5483e40c586fe0312144c40918da100423982890d1a12a46698cfd19f6177447987270f7a133468083a30c9e147e35e86ec8953147c7c584a88a3f147c66c468d869211ce2008289006e101c2638c8d08e61a347c585d519b511ce239868d99b212a64c18d0c88e711cc7c58cdb19ae514427490b310aa08ec0fd81b7203d0e262b590c71f4e00049ff87d8833b05cc83e926103390a2601b85ad039a100420483890452131c147828903c613347de93c3047618042548c7518f228f463f46019cae4542254c9d5095233ec4c98d008953109402393130f1e1ca4045812f1a220fae2ed864f07d50e262048407070b098455581cd006e08440b984a920fa0a3c144860105de0e241c290f6810f021c5c846838bba244a25ecba7173e2e74a488ba284272e942ea8ba6810f084c20484bd18e231bc0438c7d080231ec0de85dd18ea101c63984ed10aa0d2463c408798f6021c2008c74810f0804859840718e500360de85dd0402003400080868a9b04a445344bd897a0cda006c1bd047a1774100800c897b101c25e451f864a3e2c1a48cd6897b11cc6498f8b1d8232f2239ccd11f1633c2109cc6d0812084c19bc4011919084e48a8213098e085c8a8857b0cf21aa4203816304763dd43918789262612f2109c9150426324c20383cb066e32542758afc866f33042398cca8427011c1098407066e321488b8c92866f) (ReplayFast.packedGroup 6 0x4b2a27ac4e513a9065620d8194891b13d42d241d383a64d5a16fc5dd05bd0fae44190ee87cb00c4a7e820709d200a45b68b6f00e50f866e88f8b1bad0dfe21c83cd133e13a446242898512132c2038bcb080a0fec3938bd113063162199cf8b17ad0a26099826115620a22197c3350d610abe9b68faf06550a2610888ad0512101401e84cb07f6101c197832b08e6134415789cd1bc50abe15783eb104d0cbe203817304221224288886728b60cbc2fd83e5007a05cc24485110b5a10141fd8211115a44dc42883b52716134436786b112c60abe2a68c6483d7072c0c481ea8537011c5e84289899616b42028211007a0fec0f184d1099e377c6f58ded1be616fc51e41eb86fe030a099c2af002a04cc0f5818505120a6c199848d07c214746c584390eda134c19c8d888a3b39d4730843906224c9481180290e321394740857b1f3a14721f0c185002a07ac144853707c210a45fd448d830a0abc00a813303d60a24199802f0536109424687b506da3652246c2af002a04cc0f5818505120a6c21285b706650f8620481ea86670a6c7288e4b08da10e41998e550fa6134c7238311251a041419c8e48866700c45828b070a6e01cc4ae429b9d120a6c72f89830c810a2620281ea842b0f34212806b0ad621920f5c133002a0abc0c2828903d608541998d84842b07ac1448d8507c2100401782151d2639dc2de8e82842b00bca2e82151cb6113e73085bd1cb90856017842500d6113c236848d1ce20f34276843925a21db44cf867f042a15a49a3448d88da00bc2de93130a3e229c3c385690e2a1884a2b8e66889f39d42e48e8087c31564200848c83d70a246c2840707c2364c0f583fb089d145e2bd9151042e145a227cc0117fa11b498988a713621e1c2b486bd0e2a301ca2b862117f10f862038bfe851336142278d92830b00546414133802a0abc099818505120f842a8864d0812153c5fd464d9ce6397c18880290c832ffc2b9c4011cfd154629b8261156210a458b83b887c310941f0802f0aa21ed42b9836d0c3b15c4732457396362c7c74680731cbd15461f08537053615cc21285508b6f14dc2a88573885239e22a8c36d1b150a6e29b829a87c3392c5838b051caa00c403980511c8d0a2600a828917290ee68a8857b0652190c8074289881204ca0c2c405026700541578133030a36141dc828906670ccc601945d17ed0cce199802f17fe2fec21c84ed07c61dfc3c18f9d0e3a515c5fc9151042e15ec1a1838d06390a261448ead17f50ee61578015026606146c283b90aa215641f08e771cc615c6188940487c300bca2e8e5b09da0f843bc87852626100472e45599d1639cc8b68e5e8aa31004264848d0666147c738854f887253ac33d8d6c8a3f172473e85db0c9e30544d1448d9ce6172473f43b9819e0a221b6c439077106160998015055e101c6c28bff030a07ae1fd86c4830b07ac1b683fb04c22ac458c818522a10db6601826115624c4c3c3871528ae2fe4531822d115d07ae0f583fb0c3a3a0a0f5cd9326261e1c3ed8c05041a21820c2d1f5264504ce00a8087194e32d40998cad087200cc1ef87790f0a4c4c6578401172904ce2038b94802b0abc3718913099604cc0c281eb002a0db420487570919147695b85590b4512361b68439006229ac5338c130cfa53ac5f0869509a2302c3f28c1a86db367c99287130e3e204c1ff8dd0802b0db4017848d0812313c454801509a2315a246c40918710db6764898307fe3afa0f5c133010e07ac2048ba307fe21aa0f5c409172d061615786e31226132c0998ab1030a36d41b68c0907fe07aa1dcc3cd005e15ac10684f1091907ae6d8802f253a308c2de8b450ff607ac385864d1c321a54778436d881204ca0c2c08719ae32f466880330b7a0ffc6694133884a01ac2d6836d026627443ce8185077207fc4de89d728ba11b421c8b43251a31840828661116230ca1dcc5ad181a00c421c87fb0cfa4a84082866103f61d546054185982230e48b68c5082670db40998185077207fca2e94051bad0ee620086a91b4d06160c28da303fe45b401484011e6d061678e945d1d6904ce04383b908723214019851f08da16f4099840119f904ce01983cd084a01ac0de85dd09da06141f1899f0fae26443bc85710ae6190428e85b70f3e04cc259451f9a1a100447443b99982100467885dd09a215421b6c36d173236c4610898f1b3626d4611846d087200c42d694eb23f22f8c08288b286db27646d88db51b36153c2008439006243bc3c087790efe1e0c3de87851f3a1c744ef945708da16f49bc8daf09223bbc07880fb0cfe088470c830b06da0e5c1dc851f1b7d277e77d93131dd9153e6cd84010a9d27660438cd7197a334401985bd0802334a4ebd45d187927460ee8087172e2e7421c8ba5037a177427689d11e1a275a2a8ccf119d633dc0de93130a3615424dacc25184e30741068284922710142658913136a101c5e4945d17ad26f6a2e8c588f3b1e74992945d0e26536c62349b5855e1b8c2658db5080e0fec4c7cc23183e1094228898f262630924c7c46d0f161eec25786bd16c1244e2028087080e2e8c5d2846d09a22eac35e89b107f62e7a466c56b17b122a66108c5314f229d403946e3855e1b8c46688a90a6e10a42048bce915312c4265891313be263c26889b50b9210e44548de10802))))) (q (q (q (q (ReplayFast.packedGroup 6 0x28414a800f0b5a2b0429b806f0af6085c8a8851706921a949d8867902ee3ebc566811b0d3626340ef82c10586116c27b843d25690ba617480a101023ab46ec90fd1b3d0e2678b83251e4d0ba61fd80a1052a0ba418a840709521a3498983250f1e1ca47ba91ef0476049c22c90fd17910ba60508295080e2b34254931305d21e1c1c48715041252a2254cc4921fa303a174c0a126261e1c38a8077005e2f2214ac29501420204007874b014201bc040813309ea08a414a82611562003c2bd91510b3e139433f85b108024adc5fd8a63095211ac0f58d8f17fe198417445b1801e3634050806f010204cc27a8fdb0476147e8a5931289eb028414a800f076f02040674295801e101c5e34215a8423c4a0f5c483090a4bbc91741858d1e362c6c284390d5102860508185044e2e42050c1850802073401b8215014202041138087087216b420485b1054a08a40f1828f052a0edc300851f09ea07ac1ee45b1830a02841ed8384842b0614113800f1905061605081850b62102433884390eaa17ac5e48bd908721224212856b23e2085400987810efe11b43f08f9d0e76451c3ab822b00fa043435b84c917e51d5e8d78c308eab003c2048bc68e7713c493b4671830a1024040808317a516c60c2840917210a26a348dce81171cac97d808a830b02840c282890872476c2d885eb845e474403e802d01e222922d8c3db0912110c21c83cb17922f5c27688bb17b10a260c280810106476c5e941eb8ef21e149898ca107b645441a1867919c619fc08192c2830b02845c88401190a40e43bc878519264c4c646414f9d622b1205bc6432359004e07b81290026124a050c015179e43d45c84015a3b6101c645400f82a2020405b806f051202842448443030a10e40a78015001e132c2d68fdb0bd64b8c896894d128a16c44a34185830a054404080b700de0a245e74185801e054404080b700de00540f5814f801e054404080b700de005405084cb0912020439384d1029d02de00781851f8606145c88081001e02dc0f5c5ad0331053e9718fdb02e6454412087cd0ce2130c1859409029e07ac9c640b78142122400784cb030a089c1148edd0e4e134405b47278452073490791130ce10616007815101021dd40c24671a5c6454433887cc814302841f0c4cf17a5066601b8199020d02860078151010224540378015014216b41f08199846600dc2bd81732322066414887cc87c316b4040800f02a22454037801501420e2e01b81078af608749718fdb02e646441c58862814308a40e692f328120a52007c00f01422f62007c0a107c202040a8800f00de245421c83cd084a01ac2b5810708da485c8dc82150f2203c43bc878720e2150c4148da707fe303a083c00f20ea02841f0808102a2003c03789150872132c0838023182516de1ed83cb091216da083c4cb1b6e0f84265800f0102054403789150d6e041c86546b788723694423821481430f840408151001e01bc48a84cb006a4314a12954b01e202840e7cdf708024de43d4878510523792050d0c501e210e41e6842500d615ac90b8dc7108e1ada007c00f17b2003c1f084cb0142073c393803108021cec2de8de48e773bf41f58f408e4f003c64a41cf8142003c0e78dbb13061b162008de4839f132c2678f4c8143003c04083e11d5a3252007c3e1079a132c035856b0142073c00786c500622f548dc871323ce2f2a362c3e10142073c00784390ad60f34265842500d62e8c23692210d0a13445d5400f87c20544040891500620dfc5e591e70e361c4c3f6800e8c9b133c6da437f89962f520e7c0a107c215ac0a88081002a0f3403580bb122a10e41bf81cf28121934a82868f119519361f080bb13490dfe040815107c202ec48a8489014215ac265842500d60dfc2368d0d125a13a43c087e124ee134468840a187c2132c3628727081212242b583cd084a01ac20080a108da46e43c987790f12150c4148cfd07ca3bba050c0a10c991c9e204808102a2245436283e109961004050808102a224541f28db30dc720a43c386e31b7102861f280810b5a02844ef87870dc71dec94c46c587c215ac0a88081079a132c212806b080202ec20489150912193423691b90f261de43c48829120d193667d8d0d110224b21f0c64d07c22f62326c6c5080a1b8c01d907b29ae02040a8806f122a0f8426583fb0e4e1da43268c1f25ee3092393d0f50dc7054404082890d8b0f845e74109821235d2328c64f12b514562678dd287c30f842038dd887c31024040815107c201bc48a80352a96509420091db080e14546d843e18ca21004204815101020a241f08db08ca302040a882891bb20544040801508020a24362865104761b3e2048dd128a2375a362c151010200540e68037077608445bf46b7884a01ac2b5868f0ecd1aa627891f104164f3a34ac57b04460dec88845b78d6a16da33ed10f0d1e1f7a326c23d0c9a30cca288c2c8c9b01ac88787d90f0a19342378be926262fba326d3cb17a119062bd832911aa14722e4c56b15d91456212806b0ad617247828f150a2a38aa2e4c23d28a237422dbceb129fd003e212800e804b4bc401245a5a7f61a522a8c03d0d6d0ee69ed83b88a9f00bca18454d8416228228fc0371115147610e873a85bb105c3ee406180c20b720bbc1772301016604d805885a30afc16845118906) (ReplayFast.packedGroup 6 0x2ccc1c88a0c829b08f46e581b90bbe1334702402997b207fc01486c4825b004c6f78013016a3252021c4c9078d004e02e85ad0102010c037801309120034041932902a601cc04c80430102004c244800d0a6e04b40379393010504b62ec856b047a10941cd8205082a429c99987490e8e04bc09687db0e3e1e9c2cc81d71ef23e242e4880f09ce0114360906b0a45004e0218099002605342008384829b2f4c009c04300e602642b584250872228c0098023029a4b5c83a8d9c829b13845e4404380e602642ec856b047a109404080430912021c018952729fa081c7d581b9209600a4107871b09de1724407874d25d6198c52c8800808701cc04c805d0b5a02040a680870062081c01480431151053603983db088602642ec8439128d010e2008042813301746dd809900de01742d68081029a12240068083043608fa0a6c05d1b6a026402e814d01e243145e5414d884a15ac039805d07b606fc04c83cd00d6485c0d48bcb260607ec1188daf029a36da0d4c06b084a017403983db037e0f342b5921717964c0c0fd833d0a9a3a8c0a6d1470f621f840eb84c91b7d026602e8dbb0352131c04081a90912021c11f805d001e0eec07980ff1ae236bc09e905301320534200839116660ac21ddc08103521224043823f00e601748cb925f0e261e146dc8db710520ee62018db283c71fac03941a980ba321c02e8db5016b34ec039c29500e602d49bd8bce816b02d411e8295179e376420086ce80e7078c039829503520d246ea41a9852a078c05a80810352021c039812f11e61c9439b87f3276237020f1c1a9052a374a0d4c0b500e60a5464581a91baa15ec18b84811aea04a48ee88ab0e4101ce14a8081016a078c244808715ae376456d94fd10ea01cc1038fab09ca00b42588075036e03fc8268dc083c70a546e980b5052a2f3c6ec81e3191502d614a80b4870b377c6f7841525ae371219ed2d71b5d0cce0068c2085d30c946e14295880e0a54202833307f62f42158cdbb1b6e36cc2548d9a853f472c6db4295880e08fe02e8bca842315942bd88490c8602dc9d941a9820204bc47991cb03521c9439b91b28353109409781a911e5083e3f387ef0fda1c543a79267240e01d20f1c2070bb208f421293310e361c4c3f6871f0b82204c43a840116b1058e094849323924772062c7190e6e1c4c3cf8101025e1fc48e540b580ba36c2050ceb307fe369a02ec081001e028414a80b502c6017475680c51715017602e80b5179d03160798acd018a2f120b1c20f016a058c629805d1872028414a915109ca27dc757416381420a5405a816300ba083c0f18d3b187e08a45388261156210949718fdb0af60c0c11d851f265e30dc5f381eb256d083e04080a1016a01742c38ead179d078e04080a1016a01742148bce83974a0c5e7405d82c602d44568bd9039602d402e83fb085d0176050805d0ad617548238163016a0fec5e88bcd14c2147a0e5c0b5080a2f5a0c5c06f02021f52062c4c7116a3b4a05ac20f02c501760b18405041e0a541fd805d18a2311c263832518b1017602e8163041e2f4c007816302e6083c01e81cb018a08442d6840503c643742638fb50eb60a7a02ec163007a4384285821120fa05cc107800f01020ba405780b50316017421782bf047e2ccc15842e9817e1014108803d21c211cc2d681e3053d0a9e7b8935e853f238428d8bd0841f003c2d6820f081200dc0e6821120fa10040f1829f1bfa15ec971859f051e1c04153429f84220eec01b8473039a1be414f420f880e161c204838483bf03fc1078687207d058e0ef816301420a54040833d05d213d408084f70b6217ac01792270e323e7430086790cfe12649238439187629c41dc4601885230fa2f5ca6b182e30341dc84392396304a2d8cc61187a454421c888e89ef040445e8ac11b4e2a0c630802f0af6454433c80b70cfe53ec62c44f581023144629910909e90ba6050829505d213dc204802f020237f433c88170a9f45441e9867889ef10246d342e985d202821b6c4c918350cf61b6816303be0cf45e480a1052a490c2b587130c32153c5ea84c917b913d62148c3886db058c0ef8bd3067b102405082950ad610941748da724860db42a787130c32101c79684c91e490ba62048081080e10a478e41df82c6077c17483ff0142020419e84290b5a0d24352821716ea4ec48848409188230ec61586bd041224aa254c04708b35284921433d81420a5420484c717b2490c389871f17a2011c8d08bd485d302840b18081085209065eb84071bad077e0b181779b4e10245e4416383be09040bb82e90a6e028414a84250af6085c2009151256e19e4272846b0cfe18b47c88163060608ec22c8d3b1d5e4cbc5f58343067911666068c39005e4b32120c17705d2077c0508241005e14dc14a806f001e15ec10b91510cf2139433f862d0a26058c11d851f08b23abc07f81011c5a0d0c78444599e26040488f846b2121090629b80a1052a15ec10b91510cf2139431681630476147c75993a71d7d077e17493b102ee0ba429b857b042e454433c862d1f22058c1209149063105de1fd80a1052a0ba40bb8407158215ec8a881df005e2f4456080a1052a4c4c19287870e2a489c6278a7b016d10be5e882950d1a2f120efca6b016e077a0bbc17708f60c6417441df885e303a0bbc2e9080e)) (q (ReplayFast.packedGroup 6 0x2f320a9c4ab054a2f641138bc515fe208c05a92c309e22f220a6c00d17520a945c98893174e2d549ae83d6802b00540a684071b61053600a8bca82670cd42a8412d9846529c60f4107801e321a00ac107001e0052083cbd9179e43d4083800f191d041e0758227007601e403d840507f608ac2538bd7020e043e5e894a717a9041e25584c9016a2f742f0864f147e2f247d7888881d7003c5c840c5865e28fa05ac68f0d0a0a22022c00d192d003e022800f1b7501160408ead001e011405a8401080e131c1c440b5808a02d40078c49064a131c62d40b5801e0fec6ec4045801e011405a84071e3e100478b92551d7200bca779226816b00342038f2e808b2f64007c00f0062011405a80c501d603cca3e919f232e041c2008eee820f131c49740eb801e011405a80c5001a36f42868d70818b00c406280f30f8a467c8cb87191f3a471443c8eea818b031408380eb1a763bd470d87f50a92199a075ceb101d64e9c43c88971d41041e1dc91a91b6903ae075870b23523a82075ceeb010e3a7a062c00d12c10116007804501e61f14a3e87191f3a471405a86ed184101160078045018a254c1a2847b17c5031600780b51a7636d205ac953001d021e21c9240808b003c00689531851003e05a8045010e003c0628db1025203cc04080eb099a131c2048401028e21cc47184a5120a16440c08f150bc23c62075d255080203ac0da8dd081d73ad43a98f12818b02d40228d74801f02d460e808724aa021c02280b517ce03cc0078c0d24861c4c3e084f31875003e0629403001d031661b81b51871003e09480f3181a30e461e802f041a490c23788ab223e17a438d87130e6a003a05ac407179601140438bc5016a495424480f31792017495d9242816b0fec5e981b517a1003e342868b0e7a003a043c00d1bb6101c0134085801a36f2022c0850a1a0112041cdd5064a3742022c045080e374c0228085080e020c02284070962489c1b78d9f1baa10241e58dd709d6254426485e11bb90216022800d25a501ce6f383251bf101160228073004d020e92a8db080e749545e54045979e009c02283fb17920a6c22c4045808a519c1a0847b189d01760b48bd2808b2f2c0228423018a490c5e44045a6ba519c1a0846b10b6371a014cff700e9009e0068bda804b00346fc401d87de1e2c3d2846880273e7c998400f82021cac0178129260a02140ad8fed030d003604085ad001e0174006801d122a01bc0998025002608f41888029006e011401385730af608749a28106808b00940068081003a245403781330052101c009800f270639dc7c58440804b0204006801d122a017400782951b1600c40098311004a1f441428d94804b0204006801d122a004c007806f052a362c0ec87130e3e3e24022871b0fda1d3411e8311004e04cc0bd84250a6e36542ec94fd1f56172499581c11fbe4ba200ec01d00524dec00e802928c2003c006801d00524b5c14a8d95001e00342b581851b1100760068081026601742d68173003a15ec10e92e31fb63f2412f8029006e05c401281068053003c0068bc6804b0d2c2d3401d801a02040998489001e10940358013003a35b408e94c308de0a542218d8b087200946c4821913320c446414025879a02ac9e28024803b003c0068013178e0a546c58401003a32dc1f58e84803b003c00680810266004c5e38489052a110c6c58401003a3624641803707ca4fe4a7e401d887208f4244800d001e0c54055812513ca26744cc81e7003a0096a058cb6803b08f42ec867d221e125c23587d903b203ac38f92a7195d004e007805d1b0e0036012801d0026088c0148073004a01bc00e801301020034314808280e7009403780b5002600741118029a6062f4a012c029003a004c0398081010e22440128d79178a0d246bd8983080235da012c029003a020404380730026017400785ad010215ec01288d5021e11ec9cf812d0e421c5492f8257159a0e2c3b0412d91e6204c6f0410f9bd627949f388f2816b007404080870026020c087918c805300740408029010e004c111857b00ba4c0c6108333222a020a014c05d005202d4009807307b6078c0df83491ae251f46db40b581e635c2014c01300ba01cc1ed85ad010215ec01288d51b5e03fc92f87130f0a00a40df847b1b6e4e7c4148db2805301cc02e8013010216b401293191b5d00760098073087200740b180b50052088c9818bc48053004c05a801d047a01cc02e800f084a16b4040857b004a088c46a9303104600a45ea40b580e610e400e8163047a0f6c2448443001e109405a811d298600a44d685df1af613246c140b580260204007805d00e610e41ed8489088616b4012812513ca23ba045c101190d0076009801d044601749818bca803b01cc21c801300ba04b400e80b50115007600e812d802615ec02e80730872235404cc29f190d022e2128c9d01ee04a423784930f520884045401d80e610e4009805d003a0a9464e4029825e4de48e48088803b36bc081928322421c642728f9d093219fc14b401380ba16b4040801d00de004c244800d0106086c0144013802637bc00980731ff2007404c8163275e004c0398ff907b6110c04c805d001e372c1cd866f126a010c6fb402980262f6200ec013013201cc0078081025a1224043889117b235fc0148da9006e05cc00e814d20a6) (ReplayFast.packedGroup 6 0x3a008c00f010215d494f8317090611ec0168011080e00ec03f83e907f621b4282407fa592213c2224011805a00440078575062e11ec23583750192022404c8bd5020615d418b846b025e01fc8f58bce81330224081800f0b0e003493f9303080208d404c8107023347ec01985ec8133040c09791e31b66422403f873281132f4c2008deb23c6377a016c011001e15d418b846b005a02240818407013204641fd8575253e0dd453e8c450e22458c7c687130c2d046600783750aea0c5c235802d0112004408184071746026600780eb17210226016800f0aea0c5c23d89b2805b00440078575062e11ac1ba802d0206022404c8ba323d230ea04cc00f06ea15d418b846b002200b40448103013247a46ea4099801e02240818cef23861ea42ba840122c633ea044c103025e03ac04c8089173903ae09791cb06de01fc9138733000246cc98540998206026420080ea813304bc044d1c300fe1ea2016c00f06ea15d418b846b08f600b4008407f88461c7c3cf8089096608ec35d9200805b2f4c6f5831513ca0494221840123c608544774011805a004420c402d805a00440078575062e11ec241929f06ea0204269807f07f602646e386a7242a14141f392968133529c5e8407f97aa2e441b781ca805b003c2ba831708f62f4c008c011001e15d418b847b08d60dd4016840100fe371c8f18dc2805b101c016809919224e746ea4099a94e10046468dd12842472a016cdc51bd6003c6478dd3064a377c2018ded09a645b433282331b4500460078575062e11ac08c80110132053c6d7822f226a474403e802d01e247ec615414f8aea0c5c23d8375025b1e5c26940998aea0c5c23d8dc50aea0c5c23d8aff1841004608c814f179a003c2ba831708f6120c94f837500222b0438885ab07f604b2008c00f0aea004404c414f8232003c2ba831708f630bc0078575062e11ec1ba800f0aea00446da4119801e15d418b847b06ea101c08c927f00fe36ba08cc00f029e0264200811905d2371a04cc1bf0131053e0078db5080204640a78dc6823315d4008c62109a5003e0dc800f036a0e6c0c781190022098400681c1080e110c6f88ddb0872010c49a41c180220034701818f0022003c0068df10f5637e20c7c18f037106d60068011023237320c7c4c7001e004408c818f25fa00340408147030e098426683f70ee500a6080802882330464008800d036a070496b8bda83830044007800d1be245f47018c971b02081c4034119831e046486281b9801a00445ed41b59612063a0d4ce451eb651f4799418f802200347018011001e003464b820717b610242038dff0fea376a0c3c129025e38fa0c2c121193623b20c1c68f0206419a0a7c3251e11043e1308667040a2e6a075d4a719d5005646e893708be24d2008c00f01d6043c00a84c7080e2f641fd829b17a2107c5e9840517ae16041a08bc505c246ac84b83030022001439090a50e72060c5e44015821e03ac00a800f179e09848629303081213246ee8ee9266a426a087c015029e101c087414f979e041e200808281d7041c075814d880e2f62075c10701d6003c0a6840709922f4c5c8858917b90536083947b01d5041e0758015001e376464584f31ba616242648ddc81d703ac083810f87f62cea083c40701d700540078dd91916375410380eb0a1a531c6e9836f00e903ae6459013103a35d200ac00f029a00545ec80eb17a60a945e240eb81d60d045e983ff021d03ae1ed844317a62f5c21c80ea802b05345ec814d002a13cc083401589e614340a68015001e02040a38bd707b609842748bd5025e0c945e882e303ba0f2c0c789be829b0f6c007814d08861024200814f1bde3fe46fe8de5294e37dc26489470bce38120a7c01508021024862814d001e053c0c0d2d7023d053e078810d0682053c6f68de3294e37d20a7c4e9029e37ac5628dc6829f0f6c2218325284203aa0a6c015001e020486292fd0812100408c814f09e637dc0a3814c829f04bc1928d77101a370a0a6cdf51af6178c0948900802b003c00a814d17222f641ed844317a64df421c93a70b1a251a0a6c14d029e100c0b88def235237920b8c207280a377c2c0929082d3377c4148dea829f053c10387f51bda10e42c491cb1c0213246fa414f9a7637ba0a6c3db0886325483680eb0812324a075c5e3128d0056279800f002a03ac083cbd5064a29da075cb9117b24dcc5eb4015801e143400a8403016a32446bd94711bc102d61928c8d28fa35da00ac015192235ec6fb93ed1be9005600a8325066d0056a3e8d7f26e635f2007c00d001e36f40078bcb002a13cc0078015016a431408c8daf08024bf447f40b5820e003e00780b523b6009a007c0b5001e011205acf85002a003c07584c7080202d46488c8d029a320200ec4510039053623891e2816b143400ac0b51b6a05340078015016a321c6dd90c5081203c40a793171b5e1a3ca5692c2829f4314078814f067905365e580b5802a003c05a814d23b6323a0a9c4e902a624620b1c2450b023d840d88fa4816b003c00a814d23b6003c05a804482a71de43c28b36816b02d40078015029a3244a538336816b003c64a84ab002a0f6c221843902a6049434084c9016a1ad44d74153802a003c152935d190105365e9814d02a60a945e28aff10462f641528bc515fe089c08783ff029e))) (q (q (ReplayFast.packedGroup 6 0x369a095c12b087249b41ee412b8146003c72f8e8d1cfe39ac72785e32922231c74484c91d2104662c0800f010204bc0a78187087206e409581c1080604642b88439001e329c65784f123e20804a48878119661f841bb90ff1975070665a8e630c0a187a0dcc00f0c3a32da0dad21904a504ae097800f0102053c0958581030e10240d4c571196904ae2c081870872003c6548e630062100c0958e5d21de0ddc3bf8dbf1f3a1a14a5284991ada04149638dae830f028c0078e5f19623a2c1888403252239fa0a7cead190504be051800f025e053c0c381a90a861e0c38e81d9190506a60078d94830f003c0978d8682571004095414f9cbe32c474683110fe904be007808124aa3ab47d28ca7196e14647cd87790f0a4a242008cae8257003c227411b801e2e5408d8bfa825307ac1e9411b806210e4aa294eb18020dd46b641078d0a17842ca40eb9b1e362a051c00f001a365c0078bc70146431424f83448147028c006800f1b2d028e27980a30a1a0fec00781071ad9028e27980a3001e03ac2868d6d001e2ff41728c0081d703ac266852681d7003c0518c03014603ac007850d023604a4266812a825b193c2f38958825702040a38c0117ee301c3b785e7120104a6a788bfb17f22654175863f17e9046e007811b17f630149b98bf68237003c1db40a3880e028a067c47b062d028e20480cf05e2100426680a30689033e20480ce820f003c6c882e51b19033e06780eb001e361c0078d8b001e0c440838d92819f003c04080cf01d504660078d86820f1fd46ca40eb801e320a05fc015024102261108f8c80e715d401cc4bb062d00562ba8f8d06ca168a008c2332495003e006801517b6004401a8f81001d004601c8011023a131c00a808907f601ca044c00f002200e408e8349002a004400680451b02376ca3e8df88073003400a8bdb080e00540068039218a2f6a01cc015002200e4263800d008a37c46c093551bb500e60088015001e00340408147030e00e42bd83bd099a00340c385bf008a06a48088981130e1b5c4c24039a986110c044897c802b004400780810aea005418b8039080a02fc8c78107023e010c11b879725720fec04c924a817f00ec2038575062e4a7c23a804325720fec94b951a808710ac03f4039801e15d400a8317253e004405f84750c86010c08f8237007249cc2464039a4964c0c7c68575062e4a7c25c85cb01fa089c01c84dd08f9010e0078015017e004407584c9008615d43218329062e11d40da84128087462426485750c860ca418b929f2496168c11b84fd201e010c15d865b15de12e44b140eba31a15d418b84c901d612e42e5841301fb18b426d851281d743148c4918d0aea0c5c23a924b046e010c26a80fd01d502fe0078015002202fc09581078aea127c18b40bf801e041c09484d30102003c00a8107081202fc09484430022051c2ba83170f2e04b408c8693090e10b408d896512fe117c4be411b8022046a08cc00f002a041c20480bf02521e5c0968575062e11ac08c412d820e102400880fc825315d418b84cd05ba0ef42ba85570b45041e00780150022041c094812b825a047a094c107088602040088147001e15d400a8317231a43148c48743017e07747c685a3046e0cd42438fe701fa1bf40944107801e15d418b849f001e0054008877081d707744c48bc9232a2f2a00ac00f0022005408e94c3020e101407584c92a0604ac2ba864300fd03ae0088107002a530c0078575080e0c5c5c8846b17a603ac5ea4107801e15d408384c9029e04bc0dc8f830c4a0aec1b8852507b106e62ba855f0b4504be007801500220474a61812f020d06d62ba929f1ffa4fec807418f84420b4a095c57502560c5a0a7c00f0022041c2649503002a530c08e812f8aea0c5c221812b896e4ad2083c015020e134a027c04f062d04a641986f52915041e0a780bf020e02040088147002a110ca61811d0dfa20cc08dc129025e35ea083c107001e15d42d1814f017e02040088147002a110ca61811d0abe046c4194119801e14040408011028e110c2c3800d0abe20cc094812f0256046471b414f8812041e00880150886003c2ba8107029e0c5c2ba860b08021bcca3f414f810200440a394c3023a02fc08d86fd1065046e094812f17d9041e00785750b461f340088015001e15d43a18316802b003c178800f002a1014266857507f6455c1de84790107020c2d14099aa8619dc9244015801e0bc40078575099a00541ff8317077a0b742d18529252900b6a65828124010056007802d2762133405f857501320f1c26a840b062e0b7424d83f3002902d62ba859f0876168a04cc00f013215d41de40998bee003a016c407001e0bc40168489001e15d494f8011001a02040a380990236100426683c709aa0c5c23b847905ba028c1de849b0b460d7c2aa829d05920aec16282a101821b344e08833138a270c4b18327060d028e23c8575010612742d140838106550a04cd3b1001d020e36682dd05963fba016c00f0aea0044040840908021c1c26684c70236540c0a3802d010602d405189571af500b60408dc7136e373c097864f12050046008802d004d02266f884391bb500b6007937b0022009c007802d0a5e0222039c00d00e50226008800d080201ca016c00f002200b433d800d1bb600346f88c970e6237e2016c47b0632) (ReplayFast.packedGroup 6 0x3c00e805909a23f1c1fd94d70d6a011c6e5803b20f63f140358f851b76003c7028689073a50d2035cf4d1c760b9479c4059801e132c00e804700b237645ec90c501e2073a02cc047025637ba023c00f09960164007801d28ce00ec83d8fc7105a00740078059080a3f1c023803b20f6143c7e8952a80b3003c26880590912110c05186b500d6041c87d8ddc820f10e4a2c894a80d7016400e800f09a2028c02381070812132c0358f851b6101ae21c9459179200cc03592d1041611b46e3410780b2122400e800f09a2028c2218047020e3e141e586b5088606fc44f8e9d1dca13ac50e4107887216da035c4f127a2103c9684059808e003c2688059014604ac035840907fe132c4cd406b8d6a09841e5810700d60774a4a94930ac2276a083c4011ba6003c6d18f9b0ef21e1426581688147007490e800e80d70984a4a81dd10d1016600e8f850235011e83a801c807b3ac4a49401d825e00740a68058803b00742028058803b00740a38bd4803b016400e840717ad007602c8131003a101c5e88451008e11b4211806b0231007602c80a30262007401e8407025630446218553264900f602c8131010e0abc09584071886315c228864f007a0b945f5403d82e600f42a4875b185e04cc3438a2c803b04c4083801d00b1046e326800e803b003c21184d11b7e101c94e8c1f184a11442f0864f101600743c3878d0f1602e483787bd0f76133c61086852946456437780f1024e230a051c059080a32446498107014604c40a38087190e053c5cf8bab172e20a4810811a829f01640838087190e178c15790d91931051e203805882630fec02c411b8402221a083c059001e041c24484d107f610142c0824502363e942ce81b1035e07e208dc3fb080a519c1228fa50c16174c80a828c82133f2c866410780b2003c20383e08147003c2678c8e80b3003c26580591bb2042408380a300b204ac6e98dd5001e11b46e888290f0e1e3c38a906f0e520a0c6e084d11bba543ca5181bf06c2479c7ba8a6115a504260838059001e01ac26781091e4e3c7c78b842308da1144023811987de06543c585690f761cbc2574109820e028c02c800f099e04642688dd5001e37746e8944b10521e1c084906f0c7a528a08cc515001d041e02c8401179d028e02c8c8a810f134400740598102028c08380590232021c60b8c490b023ab461381ff2521021e02c80310146041c0958087040e479ca02871729ba3042043c00f0176021a08cc0590146041c0408119182e3ab4613916d07fe318208cc3ff0231021e60480871841046602c80a3020e3ac49fb811a80b3028c083800f172e016426584bc80b3028c083800f099e2e841ff80a3020e2e9c5cb8ba50796016408c8b9880b3028c0838ba7172e10e48f8877f1f3a003c02c840f2a1a2eac1df8709280e2e8c25688ca8233077442b4107820e046420084090256020475681311b5245b46fe41318062003c26581308233041c2008409001e132c00780311d62109c3c1871d23ce1de43c280bb023200c421387830e3a479c00780bb1b6504664148db6820f041c665800f0812344c88c87790f0a100467f88290996343a083c00f099610242008107025633240a78919001e178c08c84d1028d04662f184d10231053e6d38cfd292234320a3c7810ef21c343c28829198e1f3c6884119998634047cd81bd2415041e200812b0232102466483cb12321e043bc877f0fc21e147ce8147020e33f459b8cd8820f10e400784c9029e36fc66f9429020d053ea0c8fa50d6a516428c8a3725121784680414799aa33e40a98d04823310040958119081233247d2891902c614643bc87852512330c67d8cf9095a338a08cccbd19a6524466b40a382322f6408c80a30b02046c1038147025650149488c42828f046c10387f5001e133ca0283ff18a1046e00780bb179504660518119025610047fc811a82633bc477b85bd1df90466051812b080205c408c812f8996003a08cc4090802495408c412b899e003a08dd01d25421de40fd871f20be48b46f241199b661b8c6db40a3992a2e44204800f0802028c4d28c8d1052324c64788990f0d028e20085810a1a0d14196846b192232340988b8280b3003c26788c9079a2e942a18779261e132c467400f801a003c6cb800f178e101c02c800f1b15016608c80590826088c925867f09ca4c0c1a2846b0146003c5ff843921e60f7202cc00f00b204ac08d812f17ed046e08c80590256028c007853717fe10e408d814f0369046e3e6867f023504ae02c811924aa04ac8a886791f4a14dc07e40598232061c02c81470812003c0d48e62828f10240a34059830e10e408c85810146003c0408537028e01640da84010372329c65782f9207106e60078570836b16046548e47203a1dfc3c18f9d0e3a515c6d782211f1a0c741a1816c80b308749f48058830f0464051800f1962102400780a3163a020402c8e4f0ab2051e1228401042e3e940d8936480b30d142c0929f043a05cc3e6803727724b8c7c681eb05220cd4316951f036a13e423e92ef028e41f4420809900be016208cc119001e2f1a097c581025604bc007814f8ae2003c5ca412f8146003c72f8cb11d160c4494883ff1cfd04ae007808108522e5208cc0a3001e04648ed8409218a100496b834501e241d4235860502563a2c74b8e6d1642)) (q (ReplayFast.packedGroup 6 0x431208dc47f0ce60c5a08cc46d0eb9045623791cd261104265cb8b9f05be2e92083c5df142d032e2b580ca81fb0f348f9820b28010376236927c8197175c86940c3a4221c1a05dc5d90baa309205ac02f041a13ac15380768167451c821910e814711ac5678a5e81330d345ab811c8113015c96292531006182c059925a810f09d42d7827c810b160412283710b9d02068568dce80b73194612858918a1011694181d8805b01bc3ea818b062500963a08b98803b3e3407e924a802b0f343cd400f824a27941e389a6801b00540068bdb080e00540068025005a2f6c00a800d1bb610e400e84b1001e005400683df0f061c746d593251b79007600e8015001a4dec64b400f803a005400784cb080249fc02284b1002a00346ed8de70b7a37e2016c025002a00345ed800f003a122400a80810e4e0662012c015001a04ac6f8401d803a0092013c435293500762038015001a376c00a800d1c06009c00e8025001e00d403c80f12a96005400690751be236ac5908dcc804f00740078115004b0054013401d801a00546ed808900b6007402d8087010a022401684c7004902160408ead01120ffc0424025802a0092044c00d002a380a00ec00f01760054006801c805b003c05d8015001a00b4a9387130f0a20a46f34087801a00546ed4085802a00346de93731bfd016e00a8044805b0054042401d9b7a214c6f8401580b600b400e8015001d01ae2ba84ff020d005626884cb0aea455c16e84cf07f6101404c806b002a0b4ca3f853105964922035c575099e132c268915707f6101404c8f8d00d64dbc1ad808680d7134426583fb0aea101404c8f8d080e133c044806a810f0b4ca3f405b803a003c26884cb005a15d42d1941307f6041a016c01d001e1dd401640599a0a13b466240478c5e1d62016c00f099600b201fc33504421aca016c08700b2003c00e803f008e05ac007801d005a021c01f8059008e03c42ba84890146016c7c685a303f6492480583930aba0c5c2358267037e4a3464340a38aea02d41a785a2808f15d402384090aea02242d1855710e102269248821059a0af4061816e80b7155c30d4059803a00fc2ba83ff005a1224a98851900b23e342d1867f011208741a2846b0146016c31e8c8a8147016c569911f09125104675849922c24a2202cc03f003a155ca98403f810e00742ba803f00b2168c0518feb2492402c1c98118814700742ba802d0912021c01f80590b463e34035c18f28fd016e21c92d10066032a02cc575087602643e6403f803a021ca81802d091215d402c8401007e016c7c685a303f6492414984e30726069c13386f080b700fc007801d08020164043802d09ca016c925867f2492208414982cd057a138c1c980c302de03c413192c31b61016e01f801d0802016404395030b42430402d81ab0726099c3708dbe80b715d4023cb3d035500fe0168489003a15d490085cb00b63e340518047043a100401f81e500d5011e051801d00b63e342ba85cb2402100402c821d007e07740f28379003a021ca8180470059028e00e808900b7016c00e85750b96100402c929f0b4203f426184dd2772016c00e8059005a15d494f85cb01fa168420084c309ba1a74977862d0a56122422192e302e60d141bc884107ea211204dc031179d016e00e85750b9648042008059010e540c01684890886492c2d187cd00b6430401f82b503ce07941bc806b013620e4418864f0146510421c863c8147274c5008a05144a0c8c37b409b8912110c95a406b8aea0fd406e405baa3a007202cc01d010e003c20085f70b3a19ac366824d04520422023c4890886069c41c92b4805b00742ba812b010e00b41ff805b008e3e346ef8f5f2492155c805404780b604ac043801d0aea00b41ff8059081236d402381fb01363d7c9248293057a402ca428f8300d5016e095801d0aea00b41ff8409008e492c2d181fb09ca026c8b187130ef2028c12b8bce80b300b4043801d0aea003c08d85a3069e021c00e8575005a0ffc095811b0b463e34116805924020a0402d411b803a02d62ba85572a62402c0d5402d810e011c095801d2a0600b405a81dd1bda52546108c570c9e179c4f040b5810e011c095801d0aea100421d85a3016a0b4ca3f83451fd649241c982dd023306c412540b5803a15d40238087080210ec2d18f8d005a540c095835b016a49241c982cb057a076c0d382671de902d600e8575008e021c200843b1f1a168c1ad95030256016a016c01d010e540c023812b0aea003c05a84011bda042401692492402172c07e8f8d04fe069a06ec123062e0374015402d8aea492c2d1822d09ca4efc01686cd12c620c441740b58aea02d421d8f8d045a046a051ccc519da00cc4c54047803a028c023409b9e2608549508cf880d7016c135826680b73d7c2a38f3c80b3052c02c40478256007402387cd00b620dc035405b803a04ac221800f008e04643e6869d0aea08cc7c6809909864a7c35584f900b6137404d860e825f15d42e5900b2775026e00e8575062e0b7421883f50c71016e130940915620ebc1268189038a183c02d809b08a6211208cc01d0aea1024200811901323e34119811b85a651fc9969248823300742ba84010812168c083d5430cee06aa051c50100d708747c640598ab654c2023c575253e1f34353821d24e24ee200ec00f0996) (ReplayFast.packedGroup 6 0xee01d8ba909a200ec5d586bd07f610145cf827f17490a0e255948105060a340d342838aea4a7c255828305120a3626782318c1608c2144c171036e1abca91428389561224330860b046219b40d7802f0442028a118c4d104b610141fd8230834f03540d34281896612d4235844b0b8a393213fc42108a2146c8bc878d0f161fb43dd84af096a103c09392130b8509f60a18b5711aa07bc04940c58da61a142f0864f0cae031213dc259207a024c010805325524a140a4425f801243ba0a2c6cb028a097a13bc9bb142a4cd44fc4275a6623e7c923426d97fe51ac62b426b87460f2408340af883602ba133c5410a962842086c03b021909962ba86fa807700ec7c04237872606aa086c10d0af208dc18b84850b8d08de2bc86090c0e17fc11b869d0b523f0c24693be821b043457593710d29092e2ba837d04b60b741de824a84c748f4368825f8726024a129cdc108723712122ce771cfa39c451e8e7a844736646c98d97147a3632086c57b021a190c122822284974a542d14245a83608dc2d386a709a5043618b810d04470c5c111837b03ee1a5406f807c821b035496e9387021a005c24384bb011d08fe01e8c54846314c416e41cb833e101c0c440d584464c0c0c4401b8312101c98181fb0ad6006c01e823f033e03540e5868f018e4f3c1ee40d5a60608c4a9b80d523fa06a211fc23f28c206a200dc06f0912006c48a423f89e2067a11ec5430ffe42dc3bc42358f3e2092025c7af0a8501262fd923480173efc39d400988a2106c21c846d0ef21dfc3c2879f0f4a3e7440a83ed22b212bc232846709220024005804900960e04331861305da4dac3ca875f09b217ca117c46d10fe47e2115c0f721f200148fc4229840e0352066c0cd211e033a006c00d1671089e00687c68437003430a4217801a163a063c00d018d08560068c6c841f00345df420b801a2f020f5c00d1761078e0068d3483b3003455d41d7801a34b20e7c00d1a3907360068d1e8397003469241c7801a2ae20e2c00d157907060068abe8377003469441b9801a2eda0dbc00d177106d60068bb28363003452b41af801a2eba0d4c00d1a41069e0068b8e833f00346934199801a34ba0c7c00d1a65062e0068bba831300345d64187801a2ef20c0c00d178505c60068a5482d306f42ee827c82c7058c4b489f508c627c20b1c16312ce11844f9416388be11744b54153926a24ec22e8936829f03fc3df414d88d647a20a5c06900ee106c228846d0e261c643cf936b1f3a4564257856d0ade448ca518495070210dc92841478b7e28aa099c00d1a6103560068d22807b00f46da800d17a646f42038d5523b631dc76d8ead0802357428d80d50c22446427687810ef21c343c291791abe13246b385db1a9503560e6803704520a3c83e90050cf102be228931d1029029645c8cc480b3193c5078fbd147100f65e980d50bb2016401e9461191e00f40728133006e41740b980b120e60944026942f06b20294057836324d244a47eb8b5282671024839905d06b20864484864916d6248c5bc40afa8c22792052c037009a05cc01590730476176403a92ff0e3606dc3f080671ef21394826819f014a20fc9348382807b102409980af0b0e101c1e5803d124104ce2038da723fa3c72057c00d015e08ec83984011aba42cc0a640af8bb215ac057813302a64824662413389d606f4a6c8596815f003409985d9015e35246aa81bd07fa09dc6ae944d0e8d02be01a804d067e161c2d6905d20e6054c0f284eb037a101c058802b0802533c5ae8f13215e02bc9f9890f0a360bf417f88e0826717642b58fa321661f8c3a78277037a100475f40d597a6035402c89a11bde0354099857b0296053c0a392e2829f052c9bd80d5029e41cc11d816902c6341478581bb1ea613441874169998a3aac12b871b0e9a09e41ce839b1d9e13447274163a0e608ec0de82770e921c5412b8c8e829f052c06a816326f6054c0a784071e05058e2038f1c82a7101c75a414fa0e608ec0de82770e921c540a7840724d233b41328134829f101c6768e7301fe04d20a5c00d01aa358c0a5814d880e35520a5c00d1ac24dec63b82570e2e1df4492821d22323522099c221124903562ee84091bd9025e0f2802a80b3025c5e981fb01ca035413680e5009a07ec2d6930302662a94553905d20e61024a178d0500b200dc2008cf927e6146c4888635038d01660fd826d01ca4c0c2038ced081234142d688d300b215ec19c83171a160e8c65891a309960224681885519f104ce07281ff1b4615ec9718133028f4174881831682670c349788037009a05cc015857b20ba0c5c21884bb090d03960068d2a812f00345e98d2b03f6025c06ad30320ba41cca21835901aa22541038b7b121103560fd930328860d64839905d1a0e2a9c102890919c9025e09981ff009a417404b8da3006e019c054857b02e64b8c18b802b01ca1a5a04bd07304760134a17905d081204cc0ff81fb04c206dc0d6827b0af649c43a483170e5a025c3e591830672059c767893f0d7a12ec76440978af60c5c2359073035a4174093803703a205cc9719059071e0c0c072809701aa2bea099c1fb0b5a4c0c20490731a0a100467c93f30a362552098c57b043a3f64971915109f504ae62c851b188902062c3826102a2122435a83c709aa42fc04041238302)))) (q (q (q (ReplayFast.packedGroup 6 0xb7c61640f788420372074c4cb18ba2a24546801b1752082c267823f04be04b49678c4a81cf03a463285dd18d5003e059804301ce131c11f84cb178e01745e58101001e0e8c0748805127103a62ef85e718c5003e07384cb178e2f2c02184c700ba006c6328c6b0bba088426a800e81cf010c02e801b01d206045d58dfb01ce2f1c01384cf179e2b7c11f926b01e711b409640e7808603a46358bcb00ba31942ee80e70442135449c40e9808601745e580e9178e0e8c07b8c630bce03ca07bcbcb01d22f1c1d1804300ba177c079c5bf12723ef41e3835b0da903a60fd804300ba009c07484cf15be102c9358089273d03a60138bcf034e06c40c584cf047e11b4563812d0b4a06d2073c15104420f1a05fd2a1179d004e08080130929011e19a8f98808701745e580430992540c074805d0aea011c2d180f30085011e02e801b0086132c1ba84c9179615d433f804701ce0cb405f80f38aea01cc1b888032a85039e0c381810bce1942023c04309962f1c1ba804711a213245e5805d01ce061c0c085e711ed039e073804309962f1c1ba804711a2132426a83c711d9011e021801b042a2df402184cb178e0dd45e2801b05e22e8407b805d174a15d45e5950317560e8c2f3864f142626e41e3835d266a169a021c57500ba2f2c00d8043004e2f3c0798215174a0c5c26884cf24ae2b7ca818bab174206ac04785e70c9e10e452081651442011c50c412d806219848fd40f3804e2f3c268950301d2133c92b840b15be06ac401926b02ca151c62b935517e503a60c3812d0301010e5e3818901d203cc074818900862f3c1be8bc700362e8c266801b149e11ac2ba929f174210e41158b93090a120c19c8b9b020647ec1178033173e2e5c0ba92ef0a0503ce0218bcf1a7613345e940e98312010c02e950306fa2f1c2ba8bcb0036102c56f84d304ba469440883bd08f2127c3668bc50e7e26a4472896301e62eaa02ec3ff00b9039e0b3837c80bb0174059c01b172101765e580b301ce12ac5e38405179e34ec02e40e7979602cc5e38189080a2f3c07380e91a7608fa074cbcb016613345e38bcb0af60c649d880cf077a0a5c24f83c711a2158c47240e7816609ec1be40b38312009c5e784cb0a6e006c26780b3173e29445268ba117461144004843908da42741ee8001000600140198815032a1e1c83783d109ae2b62059c4cf004e2f3c26580b3189e10e4a2a94eb1b8e468c5f640b3899e2f4c0138bcf006210e423692d1203a47e433f877901e219843c2813724d6007c020903b01ce205420b848509060a745398248803702cc5e592e1016607ac7c2801a816741d45e480e9016606240c18bcf23fa22fc5ed4183831209840bd818303ba3ee424782b707f614cc5e88bdb17ae4654a3141838312060c0e18405179d070e8fe8bda830722fc059c0b3036e08fc07ec259207a160415b91f6816702cc074c10d17b102ce05981c3016603f45e38bcf1f361dfc7ce843909264e5a059c189016603a45e7905b08ae30d2074c0b3031205ec82d848f01d230d4130840507f630cc0ee86f70a66216461640b38312080407e8bc7021a09841cd81030d1e060c5e7905b01d202cc35a8276816706240868183179e05ec82d80e91f8a03f40598bc681d317642f1840518c502ce347839b04c210140ee84a7142a278c07484470e0606344bd8a3f08c602ca0c1c20101fa060c5e340fd81fa48745e640fd862a03f40db905b047d03f60868bd9099606249ee876903fa0c543478bd5178a416c0368bdb0ad610845a880fd079e2f3c35f8bd0812b11ac20b81f303ea008418193ab0129059e84682592a3e08849c4816721520084705429580ae0fec40184bf09760fe426f8e4c852300c40e7846f01f647ea147c0fb220d0a362648180851301a405a920d181d0a0e31286b0849b06040c586bd041508c627584ed1e61084631b862a83ab19fc33a411785a2495c127857f0afa1b3429885d08037045c00d820a822f035410740f58baa068a061cbc5018603dc07a8bd3262a2f32061c8d1172101fe5e89177178901ae62c86bd18c9010e1be827b004f009c1bf403b8af602dc14b83fb0d420842013c1892646134420283fb0956009c09b8ca3021649ac00b803b00aa14cc0358093046e105c24188f500860fa42828ab1051a2a02035ca83152629cc54785db0345010e20b810b008500ee2ba837d00d6120c03f83e8804f12ac0c484cf0462133c0c483fb080a1344061803b047e198408b802718ca3134635917b22f210d43c391310e2a515c60d402788da1a240ea87990f621ea43d687bd0f3e1e8c1268c1918c6312c0139130849b108435e84af08a245546234117986630b46e782931869030e1418ab1049a0a240f581b1036e030c08b4289880a0fec14484cf00790a2614784cf1841093614184ab09120a24126840507f60a3c614823184620df2147c4ab10be13447b7822d076a0a3c63585bf18c6312c22484510c9e282c51486df145d09360f5820b07f60f5411684d1049a3e342ba86cd2436550a144c189050613441488405051236fc61282938d7a09fa148c3fb183e0a2612185f085074c8c0c48417050612ac26885bf099e0fec202860b10be23d42968289051b0a346358c4b0bce188a146c5dd0346436c62642898956318c6328c470bbe1af40a3c451028d) (ReplayFast.packedGroup 6 0x145d486bd0bae009c5cf885f028d009e35e842100ae200c92983ff024e08ec14087e9019500160c48027000a00ee202803a800b132c0138085178e131c11f828704863dec8748093004201040938143178a11bc0029309099201a46358c65241a3132002c46f0f521ecc395871d01a24b6c1818005247607c201dc051179d009e263801b004e13245d54027810a08fc00d8ba90ad6132c5e3824321d2024c5cf8143079e10745e2806d022900960628a3b0c4a28e200ec24f01264c4426585ef09a220f408b85ce801f00940c49127003a01740c48043004a006c2bd821d25c60c5ca85927106d248bc895800f0672459428e93b901be191454181e1153e2632007c189004a3f6c12a8bcb008600ec007801d178e009c1618a93151e09ac53f4027804a4b8c1b4821d24e215ec18b8043004e016411f82110c7d0166007801b174600745e38bab17960e8c0218ba90d7a108401292e3060615ec18b803b05322e4c97880df17360f1c08189aa804f009410e927110962f3c00e857b062e010c01384f90a0e4514841838d0ff608fa013c025043a15ec02185a9004e08fc357863e808700942d6804300b2085a01dc025001e44b4971400f803a2f1c007801b007606bc5cb80590af60d2418b823f08d653b45e5806b18160db43448203002501ae00e801b001e00ec5cb81af069215ec46a838d178a0c5c2358059047e190c2b28a6714d608840358bcf016e16a433f86ab14de183c3d48179223e1cac0fb800501a501ae007803b003a2f1c0d7857b00362e5c1a488d5071a0c5c235805923d208fa01dc01b1722190400e8bc7031201641a4823f020200ec1e28bce807700745e3818900b208fc2bd814d062d009e00e8bc7062e16a423581d4803b003c01381af003a16b410b8042804f016400ec01d099e08fa00ec4d1004e2f3c00e84cb091202cc33487fd1b8e227462f401d89962f54267801c804b003c5e4401d804e2f3c007801d182211b45348a6500362e5c0d7825f025a4b3c607401d804e2f3c11987cd003a15d402c929f1f1a069c0b881b7025203ca00ec7cd004e2f3c11f846d0cfe006c137952c801f007400794ed00b90076007805d003a003c884805c803b14dc00d8226801f00940bd801d1796010c0ee800f186630d437b8682801f0ce4007401d801e0094a7683390369003e059802502f600742d6800f030e06d401d824d00d62f2c0ee81ff037a08845ba89ca80d7003c0c08087003a00ec0c585ad030e00940da817b045a2dd48a88517147a06e41fd939f06861d0a01dc00f004a06d40438bd3005e132c5e3803b020208b4051854e801f048403584cb010e00745e982870aca16b41308135001e1c4c395857b062e23545e280e7288e0252073c087003a2f4c03584cb050e04d4389872b0e361d342d68261178e003c0bd81dd01ce07fc23780e918ca15ec1d180ff062d03a60ff8069037a414443b89cb0b7216ec387406b803a16b42df94ed179607fc2d68bcb01ce05ec0ee800f139227ec0de806a803b021c012817b02122f2c0a78bc70996009c5e7801d00b208fc62e846d01d100760da820b045a492c00e812e829f04245e5802f010e00940a781b5036e082c116924b0cfe50e4080924714de062c1ba8bc4829f0424090d4ed17950426017808702f609840ff8043041608fc6318c6b031a042403b871b0e2e1d343be812115e62f1a090c027179e13b421341098202059c5e34087899a021a07fc27904760252043c0ff1796021c02c80e7001e009407f93b102f6077400d8b9b07561bdc4e440ffa9da021e01293b1036900ee01281b5030e069c0bd8bcb03ba206a012c18929da00940438bcf004e2f1c07f8059041200bc0bd8bcb00ee1c6c38c874d0e6e00ec0908a8b151e3174631818d15e631ac2bd802702122f1a090c03b004a00bc0438bcf004e2f1c10480ff179601dc38c87370e361d341cd8059062a05a45408a8318b205f42bd81098212133411f410981fe09d483b867f10322f1201dc025005e021c5e78027178e082407f8bcb00ee1c6c3a6839b00b20c5400d810902d22a04541857b00760d2446a83c7001e04844cb4109804a021c5e78027178e08245e5839b02f6077402c831515162a3c0c68108804b006c10a802500b33dbc021402580362e940438bcf004e2f1c5d4802505a20fec2998b9f0a36053c2648bab0bb60e7c02c414f80362e7c28d8ba310be09fc22881a30b6a090c4fe4025810e2f3c0138bc702f62f2c0fe839b0049042601d83c7001e271a012c01b174a2ea45e585dd004a077401383fb173e146c4e489cf13ba4c342998297057e0b2c0aa408780362e44104808702ea132c62c814f1796010c62e810900ae49ac4ca87c8829f021c0ba82091ede053c2678105047d021e04382471795021e13080430306021a0bec04318c612ac2df83c718ca003c35e89ee82eb2f1c10480ff029e010c3e48c590af60d2418b814d047d053e1ed8f6f05a21f2462c82950815021e1308043178e0e6c0a7871b0ed61d3438980ff041201a41e68eaf0f92139463184210af60c5c235870f010e44cc0be410982f6006c08482610086132c0ba81838306133c3c1823f0e3a515a0c1c4d104c2010c88c84cf18ca1e6411f417598b20b7c6224167804e2f3c021805d179603c43308105026e200c9ca8c351866)) (q (ReplayFast.packedGroup 6 0x3c20b92f90a1e3f44243830b276a07e2017c007004e0964a33896d207a101412d827b002e008426883e91fde235a001c057001e00bc0598bd9179a016c5e9800500c2000c2ec8bca80071a3c2b592ed0b32000c3ec40518002000c62c925d188900be0078bd900ae001c002800f003600bc5e78051047e30d400d8ba9020a00146148205004e31742368a89151a0fec625814b000221ea028c58104b2519c35191031c1620ac00b805507d24a542e6402f80ae001400d806d005e07ec0289061103d00be00d800f000a01fc5e382590d460c0c02b8027005e2e8c5cc8ba117361a3c96c839b02060cec3d8402f8036003c002807f178e015c017407f84b2024c09b844c80db0f6c013801b047e317461a8ba908da041404d94e880af133c02b405b800a195202bc06d00b6015c0138005001e006c5e384cd0b7e13541e3807f01022e9c5cc8ba917562e6c08785d90d7a1baa040c4cd00fe2f3c002800f0136020461a8c67185231ac36485e503be2f142b480ce810300140078081184e36bc6df856b0bae077a040c00509aa003c040810718d102062ec893880ff009c002800f00362e8c62d8c231b8e31746fd809b0ad617640ef406d80b60014007801b04b21434226405b804e133402d908d107a3fac843405b899e2f1c02b8bcf000e009c036938f01862f145ed805b17a901b65ed802717aa1ab425284cf00ae2f3c0368bc5027a027403f406d978e0324061805b80362e4400788cd079a4f84a3a4057801e2f640598057004e00145e58bd5178a133c5e392870e321cdc9fe84cd17b9015e00d850d08f6424400e805700b602040368b908103001c9d4938f027a2974391406d82162f1c0678569000e0014007801b00da1f8c38e8acd00e901b62cb84e5065608e4492405b800e0014560806d040e199c536805a80db001c002801b14a62e64087805ba71e1c8c09e4057800a015c61484050175015e2ec85e5099a31aa003c0b3007610d4003805b179d001e0078bd9000e015c9cc400780ae2f6c036840500c2106c003843d087e0f3c0598069001e02145428a8718c245e43c3908f01021e42042c0b3080a0184003843d087e01b40348a5b14ba2f5c8bc8787211e0694040c46b22ad01fe52e80cc80db2f4403683fb179d01b6059803b086a016e952801c800f006c02d8b908007000c00393cc80b7015c02d806b847e04045e3866101e20624334926b026e007c98f405b8076016c00e820700ae08fc5e38027086a0ae45ea405b80d6015c11f805b179e10d4013800f00da316c89187a90f0a10141fd8c6122f23122036c03b040e01ac02b823f086a01b403b87191f3a448c10385d90ad640fc342802709a2317a036c06b00ae08fc0348027000e2f542b584350842485a035c05717b5016e1ed8442802b11b4210856b00d20f340188015279a104438e877900ee164c1f140578166016c02b8bc7004e01ac46883fb00fe2f52035c50d086a02cc0288057178e018415c8bd280c3009c5ea405b8166014421a80be80af1344013818924ae06ac8464051800a003c0fd8051041e309c83081ff182d01460fd8005040e08349f781ea80870024021909c804f02cc00e8027040e00ea013c4cb178e009c2028bcf098e00be5e98101220d009e263801d09960014264802f004e308462b85e30c9e09b47de8958804f00ec26384cb178e1324017801d0bc6040404080270036249404c88f6807700145e5402f803a132c5e3800500b5009e263801d09962f1c00281eb036e16241464005800a00760078bd8800b06248748189004e001416c823e800b001401d8051003a015c0308a8d1512312c10d820d005e052a030c2d90311015e01d800500362e7c5d48189049e024c09390550082253a00ec01b172206241308ab102022f1c00e8bda80a300eca08404380020652002c03b0312001416c8c5c807700ec0c482d1000a16b429980430256001401d8c590baa2552012cc59001e317c342864f0049010e01d818905a216b42998005001e006c0218ba5173e084c42f81a2808706248788057004e00f401d8051188e17542108189024e02340218c4d0d0a1af432780dd046a1ba2021c18900a6010401d804300a2311c2ea8a731582009c01e846d0ad60b441d684d105162f1c0fd8101165a0a241128c2c80af3dec0c4405180d2009c01e846d0ad606240d287b722b242640ca4043804e00f45e7803b003601445288a4d174a2e7c0048542807710145e780510312009c002801b17462e84236803b1752093c988905501262e7c0208127267500ee0138189080a2f3c00d8ba1007610e40028ba3149a2944021868f17360fc45cb91f1001243a45cf40438ad62f3c00d8027174210e40028ba308da0f34a8280032a5900ee0138189000a006c01d8ba317562e842368043175215ac35e85d721ce010402b80af173d010e0308188804f0624002801b099a0b440138ba318be01445e7840507f6010c62c8c4518ba14cc2f0864f0a3628e43fb84491f5e0abc50189dd146205fc609402783120b442668005004e10141fd885f008616fc299805908923ef480d405980b231346258993188d016602c8c6b29c6318a02cc05901ea319202cc6bd0bae051a021c3fb15820b44266824f20aa0ab4049801721164da494a83e8804f062426682d9003606245e780511756) (ReplayFast.packedGroup 6 0x14c428989d515c9015602a8119012102f601b80bd039b071400141698c76292c12f816883973fa40e4c127022b013404740e5a63627b436b89ee813f24342698947076609cc49a4049809a023c0e3801d13ca072401b803b2126012407281e503d200ac04f80e3062d039683e81c881bb013404780dd13ca0494072801d001a110c0d781cb022a4ad20e5c04d011e039400681af003a110c06e89e5024a23bc0bf88e500ca23c422f88d8839302d408488e6838f0134048407182e64b8c2bd802b10820c5a033c42100e1000e0338002817b02f400141c583a2000a032c0650005018e0318002806b00d40014037806e000a026c04d0005030e0a880c2801f1b4c00740a1803a02820d9ceb1118106262448a428237046c2df40b38c8a02ca077c0ef0241029e053818880a7014c0d94067809a019a02ec40900b905a60b48b728387132c0728d6c838300740b48b5a837f00745b240fd82d203f20dac0cd196e0804653412985ee043a045c08b025105160da85850731046e08d8144837b12e42608353012506ee36985d70375048600e81208377028c442408987fe02220dcc42128c904560c782fb022906de263802e800f0a4c00341b584c6001a0a2c145000d01a629e800680bb01a402e41b18496001a0d7c85f000d02260448006811701a404541ad92be001a0d5d1a3000d06a64088006834f142400341a380d213520b6c06902d9067e03482da833301a4190419580d226a20c7c387000d06369358006831752bc003418980d236ba0c3c0691b7d06160348b40830701a47744181a0b6001a0bfc069037d02a6054800682fb50bc00341798916001a0bac1c9000d05c69ef800682d329140034167a07a001a0acd129000d05060a0800682ab2b7c003414f9056001a0a6d069000d052e9ee800682934c84003414780d24a4a0a1ce09000d04fe0348b0a827b01a470e405580aa001a029c053000d04ee0348cda827301a477e413780d23bca099c0691cc104c60348a9c825f01a45a4412d80d23be2095c06919a904a60348db4824701a472f412180d236c208cc251000d02360468006822f0964003411580d20f02088c069078d043e03483c8821701a41e1410980d208e2083c255000d03fe0348eea81fb01a45a240f580d2076a026c04d000d03ce0348cbc81d301a475140e780d23a9a049c093000d023e04780068123024400340e58286001a06ec137000d035609c800681a704ec00340d180d23372066c0691951032e0348d86818f07ec9de80b4818b42bc00340c380d20f1c1fb8184817f001c9f994b30a6502ee0348db6816f01a4a218eeb1dea3bcc77c90271ded02d60348ce881670c0489d40af800e01540d680908147001c41e82370125026e16a82cf0291018607e80068037006c4ba89790a7625c200dc061003502062be8080813342a4003409580d2321a043c2a3195d02160348e5b062232b2040c60b062d01fe16091b080db51cc0ac406b800e014c09f808e80d3001c8de800280c314e42a2897680b7091473a4059a9263ac47a78eca80973b5c02582311db1012e75884eb1d7900be001802f0996012c091405789762172017c4cb00960474a61802f0006101c348404b84fa001a017c04b005e132c028c003080e362a025c003099601bc025811d00a200bc00391bd0202101c2048db11bae23dc26485e71bb9012e037804a80a300bc00e8dd2805f001c03784cb07b6110c001928f032e0474028803d1be200bc4778def232e102476a4051887223ba025c00709962d5c8cc8e088083081c7fc402f800e01cc82e40278ad21ae2012c41b08a21e143cf85670e8900362008002800f00bc01284c9004a000c203800d000e10040dd819f0886010401d802703c6035410a829106ea23540c785770bb6146c2968a1e808300ec0cc4027807600942658199039a04cc0f1819f09d21a1496180f10202009a012c025007710240014025804a085406a802f0396075c0cc8133000a03c48628002804b000c0e5802f03ae07140e3825f004900be00680e4804f431410a400d801a00762038002801b003426781cc801b067c001801d042a131c0eb800d039e46dc012c40103750036204847b004a04cc0ec81c10332003427284ed217a04c40d4400d804a04cc00e82151d5e04440064025803a08542c3840903323ab427482291fe5007626381d700064bf48628401039e03c48bb81ba803725bc29f8972801f06ac4b14007818e067a001c1890036000c5c8400580964de2001c05717a6000c00281010cc2003c9ec8bc6800b007400387f9000a2f3c04d802700ee1c647ce802526f2304a012c01d000a2b445e74007800641140078057047e00145e7801d17b610e4013801517a9001600e8057005e08fc002803b001e2f6c20285d90ad6081c11d8069000e009c1fd802500820cac2728f790fb21f8c38e805100ed01060138c0f1826369c1e7841b0a360462012c56b00d2009c09a80b50e26311c9b58c58801f015c0354005880a001c00292df07d1001602b802f047e0074003802709ca003c18b858507f602440498263261a007c0208127237e10cc02d8025004e00142688bc700b2308c4a78c1e80b3040410393310b361c6433f873708a9009611f8027000a01646118c5d02561764012405b8c8a189c32e82bb211d003e02b8003004e))) (q (q (ReplayFast.packedGroup 6 0x5e369803f00fa013c0b886d3007e01f402781fb023201540b98071003e005c04992e31fb60d449278347011a427c02f816e8127003c18680d301ea1ac40ac862d269501c600786d3007e01f4027830d00aa034c0fd84cb0126001408c801d011e035403880f505061ac40ac83a905560d840c1815f04d101c600786d3007e01f4027830d03f600142658093003a1aac18c92e30c16121c1a883470c0601c4261836103a61b72027c00f000a132c0fd801d03320cd47f88ffd24b20634027407d899607ec0a5807d0226013a04cc2fb01ed00fe087803f02d600fc087809902ca053204cc10f0132003c00280908133003c00e810f000a374c007801d021e00142658dd5001e007408780050132028c6ec8221001e00fc0c7810f000a0074369810b1b821e6405e8d9e8147003c00e810f000a2b7401f80990b0e028c1d881d50211028e0c7811902b205940c5403f807e043c26586d30146258c007810f09961b4c051803f000a0484224811b098a245c139893c82371b4c26580a3098a1b9436b893e807f003c087800501320074369811b0c4a40ac7c182ff025200fc00781210d6a0d940ba836111c904a6007821f0d85046e08786d30996024c2a3410f801e00bc00786d309a503d600785f50bfe1ac2049d3531042024a076c8fd11da1b6447d40e5801e530a027c00f0d6a3f9c2bd804e8133039404c892a81cb1b4c067c0a3037a046a04cc9250dae1b6c36f8929124e1bfc48d4021813200840b340ad85860b3c087409d803a3762007c4cf001d025e01b8634810701341e58193006e000a02dcb2915362c5c09f8b2b164e081c1424047862206d2007c04d098e071c0478047035202b40078035012e01ea007c4cd098e013402381a9032a023c03f817d2032003407a804d011e02b416a84c7035e05f426681c70232020c01d865f001e0ef424e84a10b0607a40f6843301621a7c01b80b502c5011e07a805b099a01340b3811b038e020c23d80cf03d207bc91b8047003200dc58880ed016a04440d184a501c9011e026816701ea071c06781e903de00ec91b8055001a11ec848853503da01ac263805b02fa023c2668119003a00ac04e80d7008e000c22480a78176210a023c08326c22dc499f82fd13fe0bcc007819d008e1a7c18d867f13aa02d467381a30ca6372c05383a481eb016c26681c7098e020c07a80cf03d248dc00681af1bf638146f4818708a23264103891e81f300dc0e640f59bf601340b3801d001a377407a8e050ad6381a07acde9079a415c6c1405b807601340b384cd001a131c08d80bf003a016c1118168800f33c46758cef19ea001c67b4091803a322a041d3b1069204a407c84cd03460544088805d003a05dc32f80831bf60554048800d035e06c49f9814f121602bc3e680f4829f24e4133893708a23d1a094c0f902a20174160801d02aa14840d440f982ee03e402e81ad099e131c26680a3022221346fd40f980ba03e425581288107003c4b18395072616fc363814f0aea020c1a24129899e133408881770af623d4067800f12c60e540d385be81f31334267801d02ee12246e78e7d00ba3a6408681290a4235b407c82eb0f9a39620d6c29702ef127418c41698102131c6c841299976133465840258bc617740408439009a023c006812915322a5c65b8caf197201cc2ba83451966021c2358009004a0f743d0854508c904a6040857081ef063c08740bb831e04a2040c4cf000b132c00284d10146013402e808f031a003409380810eea02ec0b48177192610e407b94eb1c7903de21c92791c623d1c91191d501ed05de7ac8f4524f234520b4c03d1ea102ee00284cb009a063402e84d10146003404080bb01fb00f46f840bb800a132c026818d00ba1344051800d01021dd40478127038e08ec05d80fd027a1f0c2fc8007192104f621c8c91045e323207ec43900624074a7587810fda03f48ec91fb027a38bc71f840d081e179c9c240fd8f8617e40038d7a817737ec05d8d1b1a0245648869178817710e493c94eb1c6900160ee8005192a00146f780fd007601340c6800501760a3c6bf40bb89960014098804d02fa00c408c8055017603ec0ac80bd23b204e40ff8ed0826305a45c040bb809a063405d81b281fb5054002804d031a35fa05dc0d300aa046402680bd031a2c0c0ac40818aea0204a3f400583a210e40bb80fd017600148f8877f1f3a543c26881868177132c05d40fd82ee013404780d5024e071c0e884cb023202f409880c501fa49e4097413182ee02f483a804d011e03540e38119026203120bbc1d1023205dc83a804d038e02f401d808f01aa07640b380c515662abc11e81ac83b3074421c817720ea01340478127031a132c0188207001a0f7c41d877901f617e43cf91591af50756026808f01aa063401b80bd038e04640b980c527a600aa0bbc1d103aa076c002c1d103ba0134047818d024e001401d8da70a861de43cf915903b100160e8800502ed07760268035011e057c03c41db83a2075421c84ad0046076c030921d1b99076e0e881d5087247c43bf8f9d26f21de43cf81d7009a023c3a881d9801a17e20eac4390996075401181c7022e37e20ebc04d031907562658da483a3071c01e81171be1073e00e844281a7041c069809282330034026833f006e18342fe82c70576007401d80630cba) (ReplayFast.packedGroup 6 0x4e0078079003a110c0e3801303d24ab2009c0050066004c46d815711cd004e0078055038e045c0358079003a110c00d81b7009a023c0178119000a0e5c0f28109001a00ec22d853307960c5c0a28511230a11ac0718705005619fc34c80630946004c54a4033809a00cc0474079801e006c026808f038e00bc08c801d000a05441cb82b300f2021403e81e902121bf41b5803302390216017804d011e006c0e382b30dfa003c05a800502a20e5c1b580c7023901f60078443000a05441cb891d02fe0e6c46d81570dfa239c806825280f334e405940718ec61dda00dc00f000e00140a881b7007601c40648037009a023c0e38119003a110c08b817300aa00ac06b80e1001a14cc00d88ef11d605fc1b983a107360c143b288090c66191405981cd0281006e007800502a20e5c4f2942702ae4b1c10c858306ce06740c882a9269e4d8400d4071809a023c04b81a880c3001c64c402f801e001c0388021079a00140c381a3193237cc017821f262e04346fd8dad1c0a0184236820109e2381c41a81b880e3003c0038071001e001c0108005229a37ca038c02f1bf50086003801d1bb9001600780070042007400280711bb901ce23188f880e31344010406d80d20174026808f001a01b405f800f003a365c6c784431b26513c6c6406d801e01cc26986a724661394a8c4069800e007419c8e7c804300746c58021038e01a408b806680d315c40654067801e00f474740218042320c02dc03525a90086065800f009a059c1cb800b0042019c034810500de04940368109007601c400e805a80e301340478097038e046406281c511c901b6007800b0042019c034810500de02ac9c04069801e013401e81671d1d019e641805f801e00d403c811f007f013404781c7006a01ec03c81e90067036c18b40218016007c010804d003a00340478127021a32b40db8caf087232cc19891d522b10086007810d1961007e0078017007a060474740178622041400b8007009a0074006808f1cfa39c409384c91cea45643db87b90e2a1e2443e40178622502a005c007001e373c5878e6b161a0074733800b195613246e3800d04be39a2005c01d1cce04346e59075030239248fe8e6e800f00fc0fd8017001e00fc0058033000e007c08e94c3036e00fc0fd8021000e002c00f86d30b7e52f404c80ec806700fc0058033016a1b4c0348007003e014e00784d2806700fc00381fb2759007e00781fb003a001400f93ad0309007e007801d000a0484086921d01de16cc75c400b80be007c01f81fb02320154069800b0c8a00cc0ac82ff0335002e36980cf000e258c00f803f03f61b4c0059259033e41fc007803f03f6007c005925921421b4c067805f000a3f04003801d00a64f54550835502e2405ca5e400b8016017e00f803f03f6001c369805f019e258c07b80bb0dcd017e00f803f03f61b4c01b8173229e068200fc037003d00ce32282f502b1007e01f81fb006641f400f86d3019e453c2a34033803e1b4c06780070cb2258a00fc00f00aa00fc0fd8fc102320074369818f006e007c05d82f7099600140ac810b02422a842ff860302e2081c243831916c5007e007818f0da600fc0fd80550042046400e907d05de067c07b92e3099600140ac8b5f038206fc32581bb16c5002e0b2808e800f007c01f81fb0016001c0198fc1190500ce3698119007e07ec02a800b02e6017c00f8fc10066025202fc00f059a0b3c15e810702924d9435a4033801e0e8c01f81fb00163f0400386d30066019c08886b525c60c6402f80df11d9019e007803f03f6008400580070da64bc4186806905061ac43168631014e066a019c00f007e07ec36983a300163f0400380c3061a0474a6188ed006602ec1ab92e30b16066a02fc00f25e22792019c351068e23b200fc03f03f6002c7e080070cfe0074026808f024e007c0908085040e00cc0808b350e6a41bc24a849908d6007418c81888067003c01e80211e41007e01f81fb003e00cc010804e806700fc003801f00660e8c01d801d0da64d5c02f800f0c9602b418f815280bf003c005801f007e001c01983a300be00dc026808f0da600ec9ab812700ce01b40cb817909a5019e05c8463000602ec49d405f809a023c093817d006e046480e877f0e6e057405c800301f202bc04b82d68067003c1888122803f00c4026808f007e001c33f801f062210e4a759545038604ca00fc67f26f9002e01f81fb0016005e01a807a8017003c01f81fb004219fc00b801f00be0344079812b006610e4033813b001647c2033c31908d654b202fc00f003e005c01f81fb0042001c33f805f063211ac03380332a5a00f46844067801e329c6628ccd074610e42ef849100ba1ec44468da680bf007c642803f0402325200fc03f03f6008400b805f00ce001c33f801f1136013a033c00f000e19fc01f8067008e4df4a214067801e03c4369816d0286134a02fc017007e07ec010831908d600c4003867f007e007ca96804f801e00f4096401f801e07fc188937d007a3b3200bc00f000e00fc00e86d3030a0c6402684d30976023a003c00f0cfe00fc0fd801d0da6132c002807d009e005c0c2802103560c64235801f00be0174003405f801e022200fc00f024200fc00e81ff1d6e3ad475d8e0f0bbe1af407d84950f621ea43de879f0dd2019c32784510141)) (q (ReplayFast.packedGroup 6 0xc00380010399001e0e38013017500060e3804d0012045400580010026001c0018005006e34e406282f300ca05cc83e802b0432035c0074003801a000c008808a800700040018121040e01ca008c00b000606dc564800d0062004410391d9025d00460018001036e04c2006c00b000600740458ac9220d001600180010016071c00280110202003406880cb1b0a365401181171b2d0046026800b000a00f4008816700cd0046026800302ce0322006c00b0186000a002c005000e00040058010800b0004001925f0e2e1c643be8737001a00147cd8062800b002c0e48005005d003600a8003000206dc005925f0e323e74006843926f2435474a84f11ca100560058001000e000c0e4801524be1c6439b8005008d005600181c7036e00040188017022e013c21c801523b204e200ac1c7036e000c08b804f041a03a400a80e6802f013400b803d02ce026200bc003000206dc01880770e323e7421c937921aa03a42788138802701ac004400b83ae002601d800700160204063800b00120004040809c80130024005808100f2000400180070012002c0408083024204d438d874d048203542f1915a8017001c0008003001600b4004801181060144006c0030392012c03a400b838e03540038003000200240db800d01ca002c08b87fb016d002e0018001061220ec21c80588013045400481b703aa026a004c1c7022a025c05d81b7017a01fa003c06f000706dc00380031921001e0e38115009a00d403d81e503ba00fc05881a8800700040e481c7000e000c059812108da00340d7802908a245643db8117002606942ec88b680070454067800d001200ec05c8a950006058405540038002002c0018019006e012466489428017045400080af017e03e417b80a7199202a2004c081000e039409e4007809a00f40b3809e8003001c02e84c9001a04340d7800b000200f404480410022027a000c10d0016024400384c9021a002c00481cb00023294003810d0672034a000c1c9000e043400584390012003400091d907be040c3bc879f22b20ce4671400183920434005800d0002253c646400b800e002c02e800d099206bc00b80a1009e004402d40178392002c09080090202012c941400b800e072400484d10016011401e805f009a059a005c00700ba003426481af001600f402a8093010a00461a2845104ca0292005c1c9000e002408080050e6a1c5403a82030021002600384d1021a0024090807d015a01a400b80328013001c268800900360234036801f0015006e0e48007001213440068439203a1de43cf801b22b2363200dc00709a213246c84009800e017400684c9035e13440868cb51966033454b8a99011e32bc21c8025010e002445b80a307ba010c3808026800f071c0e48007022e00e401080810182006c022c101008a012e38c87370009006e010808100e1001e00d806120ea001a01cc03d0129006e00d803500ad006e0e38117003615ec01c401b807605ec01080c10096006c0ff84270f061c74029401b8042030405a91fd0035014e12b80208073045401080810072014a02bc1c7022a0084040807b00ae014a06ac23b038d007600e8adc810700740c24049803a020a007c00f0091034e00780dc816f003c05b4007800e36b2068c01d001e03aa01ec00f007900b6007801d0059033e007906c8193003c32340c7803a2e3202cc01d001e0162062c1192275030e007801d1c190306003818680970074003804a817f04640a040bb8232031205cc00f039d0016002815a816b001c68c40b3803a33ca056c01d195902ae00289348153001450340a7803a0f2a052c005126d028e0028a088143003c09b409f801e342204cc00f02590256003800f1ea9024e007801d1e41023e0078cb0811b003c091408b801e2b8a044c00f1a05021600e800f1e3501f6007801d1ce501e600e8d9e80e700745b14071800e3662031c00f1bdd017e0078df080b7003c07f4055801e00747894041801e33e2019c01d1ccd00be0078e4e80530074675401b800e346a009c01d19e9004600e83391b81001600281510022016c02f4011801e06dc026808f024e00bc00e800502a2004c02e800d035e110c00d8033288200440148eaf09ca10e401e8df124661a9c37e8125256900a6002802926621c4c3cf8dd122b23752014c00f1ba50046007800502a205fca2089e5298e509c0ab81010d4e45b40148011014900ce007801b003a110c026808f038e0464002803300822a5402a869102ae251c46f82732582243202ac00f002600bc002815106720492020c00f000a004c00d801d0886013404781512542531c477811d01b60c62019c00f0242022c41d80948037003c00e8443036e00340d78005003600cc045812112821fac0a3403384e2251a00dc00f005e004c00e800502a205fc1388339061d004e007801d0036004c0c28033288201040bf4033801e001c009801b016a0c5403c801d08860134047800502a22524173894704e2022c477811d01b20324499837310de0e9a009c00f002602a4002815101820bcc0db804d02fa023c80c80c90232071c4ff92c101720074221801b024e045c0148931123a001c0f38109062a24cc019837300e20c12019c00f000a054404f4029801e510401480fc8027003c03c801d088600140a88013023a530c46c807311dd) (ReplayFast.packedGroup 0 0x5006e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29492 : (runProg 6 (evenMask 217) (s29492,get4 s29492 0) p29492).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1081 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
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
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 50] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 41, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 42, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [24, 58] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [24, 58] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [24, 58] 0 1 (by decide))
  have Z5942 := (m.poolC false [53] [24, 58] 0 1 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6103 := (m.poolC false [6, 9] [58] 0 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6169 := (m.poolC false [9, 12] [24] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 29] [58] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [24] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [58] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6229 := (m.poolC false [9, 63] [24] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6277 := (m.poolC false [12, 51] [24] 0 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 29] [58] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6327 := (m.poolC false [15, 45] [58] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6381 := (m.poolC false [17, 46] [24] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6479 := (m.poolC false [23, 51] [58] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6517 := (m.poolC false [29, 51] [24] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 51] [24] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 51] [58] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6673 := (m.poolC false [46, 51] [24] 0 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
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
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h4 h8 h10 h36 h38 h44 h72 h74 h85 h102 h103 h104 h108 h120
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u100 := (R (R u104 (R (R (R Z2060 u72 72) u102 102) u103 103) 104) u120 120)
  have u112 := (R (R u104 (R (R (R Z2061 u72 72) u102 102) u103 103) 104) u120 120)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s29492 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3841,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1108,Z5622,Z1108,Z1108⟩,⟨(R u104 (R u100 Z1851 100) 104),(R Z6788 u4 4),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R u121 Z2936 121),(R (R Z7289 u10 10) u74 74),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z300,Z4304,Z300,Z300⟩,⟨Z1229,(R Z6014 u4 4),Z1229,Z1229⟩,⟨(R u101 Z2317 101),(R (R Z6901 u10 10) u74 74),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3160,Z7456,Z3160,Z3160⟩⟩,⟨⟨Z686,(R (R (R Z4780 u8 8) u72 72) u120 120),Z686,Z686⟩,⟨(R u91 Z1430 91),Z6280,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2580,Z7008,Z2580,Z2580⟩,⟨(R u112 Z3306 112),Z7683,(R u112 Z3306 112),(R u112 Z3306 112)⟩⟩,⟨⟨Z901,(R Z5069 u120 120),Z901,Z901⟩,⟨(R u27 Z1572 27),Z6680,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u101 (R u85 Z2742 85) 101),(R (R Z7186 u10 10) u74 74),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3884,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u85 Z1130 85),(R Z5811 u120 120),(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u37 Z1972 37),(R Z6823 u4 4),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u57 Z2954 57),Z7340,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u27 Z518 27),(R Z4500 u120 120),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6064,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u112 Z2367 112),Z6923,(R u112 Z2367 112),(R u112 Z2367 112)⟩,⟨Z3195,Z7506,Z3195,Z3195⟩⟩,⟨⟨Z721,(R (R Z4807 u8 8) u72 72),Z721,Z721⟩,⟨Z1506,Z6328,Z1506,Z1506⟩,⟨Z2616,(R (R Z7039 u10 10) u74 74),Z2616,Z2616⟩,⟨Z3384,Z7757,Z3384,Z3384⟩⟩,⟨⟨Z934,Z5116,Z934,Z934⟩,⟨Z1623,(R Z6725 u4 4),Z1623,Z1623⟩,⟨Z2797,(R (R Z7206 u10 10) u74 74),Z2797,Z2797⟩,Z3725⟩⟩,⟨⟨⟨Z88,(R (R Z4016 u8 8) u72 72),Z88,Z88⟩,⟨(R u85 Z1176 85),(R Z5870 u120 120),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R Z2164 u108 108),(R Z6847 u4 4),(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7392,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R (R Z614 u74 74) u108 108),Z4688,(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨(R u91 Z1381 91),Z6106,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u112 Z2418 112),Z6949,(R u112 Z2418 112),(R u112 Z2418 112)⟩,⟨Z3234,Z7534,Z3234,Z3234⟩⟩,⟨⟨Z764,(R (R Z4868 u8 8) u72 72),Z764,Z764⟩,⟨Z1527,Z6400,Z1527,Z1527⟩,⟨Z2654,Z7079,Z2654,Z2654⟩,⟨Z3509,Z7788,Z3509,Z3509⟩⟩,⟨⟨(R Z1013 u4 4),Z5247,(R Z1013 u4 4),(R Z1013 u4 4)⟩,⟨Z1653,(R Z6746 u4 4),Z1653,Z1653⟩,⟨Z2831,(R (R Z7238 u10 10) u74 74),Z2831,Z2831⟩,Z3763⟩⟩,⟨⟨⟨Z181,Z4160,Z181,Z181⟩,⟨Z1201,(R Z5969 u4 4),Z1201,Z1201⟩,⟨(R u44 Z2233 44),(R Z6878 u4 4),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨Z3105,Z7429,Z3105,Z3105⟩⟩,⟨⟨Z656,(R (R Z4746 u8 8) u72 72),Z656,Z656⟩,⟨(R u27 Z1398 27),(R (R Z6209 u10 10) u74 74),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u121 Z2529 121),Z6982,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3275,Z7646,Z3275,Z3275⟩⟩,⟨⟨Z809,(R (R Z4902 u8 8) u72 72),Z809,Z809⟩,⟨Z1544,Z6554,Z1544,Z1544⟩,⟨Z2688,Z7159,Z2688,Z2688⟩,Z3589⟩,⟨⟨Z1040,(R Z5412 u120 120),Z1040,Z1040⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z6765 u4 4),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2870,(R (R Z7260 u10 10) u74 74),Z2870,Z2870⟩,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3860,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1112,(R Z5728 u120 120),Z1112,Z1112⟩,⟨(R u104 (R u100 Z1863 100) 104),(R Z6794 u4 4),(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨(R u121 Z2941 121),Z7296,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z324 u8 8),(R Z4356 u120 120),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R (R Z1250 u72 72) u120 120),(R Z6021 u4 4),(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨Z2329,(R (R Z6906 u10 10) u74 74),Z2329,Z2329⟩,⟨Z3174,Z7474,Z3174,Z3174⟩⟩,⟨⟨Z700,(R (R Z4785 u8 8) u72 72),Z700,Z700⟩,⟨(R u85 Z1475 85),Z6301,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2586,Z7025,Z2586,Z2586⟩,⟨Z3321,Z7699,Z3321,Z3321⟩⟩,⟨⟨Z913,Z5077,Z913,Z913⟩,⟨(R u91 Z1586 91),Z6700,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2758,(R (R Z7191 u10 10) u74 74),Z2758,Z2758⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3890,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1134,(R Z5832 u120 120),Z1134,Z1134⟩,⟨Z2086,(R Z6827 u4 4),Z2086,Z2086⟩,⟨(R u121 Z2975 121),Z7357,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u91 Z546 91),(R Z4540 u120 120),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1344,Z6085,Z1344,Z1344⟩,⟨(R Z2380 u102 102),Z6934,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3201,Z7512,Z3201,Z3201⟩⟩,⟨⟨Z726,(R (R Z4811 u8 8) u72 72),Z726,Z726⟩,⟨Z1511,Z6340,Z1511,Z1511⟩,⟨Z2627,(R (R Z7044 u10 10) u74 74),Z2627,Z2627⟩,⟨Z3390,Z7763,Z3390,Z3390⟩⟩,⟨⟨(R u27 Z945 27),Z5146,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1635,(R Z6729 u4 4),Z1635,Z1635⟩,⟨(R Z2804 u102 102),(R (R Z7212 u10 10) u74 74),(R Z2804 u102 102),(R Z2804 u102 102)⟩,Z3742⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R (R Z4036 u8 8) u72 72) u120 120),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1181,Z5910,Z1181,Z1181⟩,⟨(R (R Z2169 u74 74) u108 108),(R Z6853 u4 4),(R (R Z2169 u74 74) u108 108),(R (R Z2169 u74 74) u108 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7400,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z618,Z4704,Z618,Z618⟩,⟨(R u91 Z1385 91),(R (R Z6176 u10 10) u74 74),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u112 (R u104 Z2469 104) 112),Z6955,(R u112 (R u104 Z2469 104) 112),(R u112 (R u104 Z2469 104) 112)⟩,⟨Z3258,Z7552,Z3258,Z3258⟩⟩,⟨⟨Z773,(R (R Z4873 u8 8) u72 72),Z773,Z773⟩,⟨Z1531,Z6476,Z1531,Z1531⟩,⟨Z2662,Z7089,Z2662,Z2662⟩,⟨Z3546,Z7796,Z3546,Z3546⟩⟩,⟨⟨Z1022,(R Z5323 u120 120),Z1022,Z1022⟩,⟨Z1657,(R (R (R Z6750 u4 4) u10 10) u74 74),Z1657,Z1657⟩,⟨Z2850,(R (R Z7244 u10 10) u74 74),Z2850,Z2850⟩,Z3784⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z4180,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1208,(R Z5975 u4 4),Z1208,Z1208⟩,⟨(R (R u44 (R Z2248 u36 36) 44) u48 48),(R Z6882 u4 4),(R (R u44 (R Z2248 u36 36) 44) u48 48),(R (R u44 (R Z2248 u36 36) 44) u48 48)⟩,⟨(R u57 Z3118 57),Z7435,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R Z666 u69 69),(R (R Z4755 u8 8) u72 72),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u27 Z1402 27),(R (R Z6221 u10 10) u74 74),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2553,Z6989,Z2553,Z2553⟩,⟨(R Z3285 u48 48),Z7651,(R Z3285 u48 48),(R Z3285 u48 48)⟩⟩,⟨⟨(R u112 Z816 112),Z4958,(R u112 Z816 112),(R u112 Z816 112)⟩,⟨Z1548,Z6579,Z1548,Z1548⟩,⟨Z2700,Z7163,Z2700,Z2700⟩,Z3602⟩,⟨⟨(R u85 Z1072 85),Z5443,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R Z1763 u102 102),(R Z6770 u4 4),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R Z2880 u40 40),(R (R Z7264 u10 10) u74 74),(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3822⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3868,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u85 Z1122 85),Z5744,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R (R u37 Z1888 37) u38 38),(R Z6800 u4 4),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2946,Z7311,Z2946,Z2946⟩⟩,⟨⟨(R (R (R Z349 u69 69) u72 72) u103 103),Z4436,(R (R (R Z349 u69 69) u72 72) u103 103),(R (R (R Z349 u69 69) u72 72) u103 103)⟩,⟨Z1254,(R Z6026 u4 4),Z1254,Z1254⟩,⟨(R (R Z2350 u38 38) u48 48),(R (R Z6912 u10 10) u74 74),(R (R Z2350 u38 38) u48 48),(R (R Z2350 u38 38) u48 48)⟩,⟨Z3180,Z7478,Z3180,Z3180⟩⟩,⟨⟨Z707,(R (R Z4794 u8 8) u72 72),Z707,Z707⟩,⟨(R u85 Z1493 85),Z6308,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2590,Z7030,Z2590,Z2590⟩,⟨Z3341,Z7728,Z3341,Z3341⟩⟩,⟨⟨Z924,Z5085,Z924,Z924⟩,⟨(R u91 Z1596 91),(R (R (R Z6714 u4 4) u10 10) u74 74),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2768,(R (R Z7197 u10 10) u74 74),Z2768,Z2768⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z3984 u8 8) u72 72),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1138,(R Z5853 u120 120),Z1138,Z1138⟩,⟨(R u121 Z2109 121),(R Z6834 u4 4),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2979 121),Z7366,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u91 Z555 91),(R Z4608 u120 120),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R Z1356 u74 74),Z6090,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R Z2404 u48 48),Z6940,(R Z2404 u48 48),(R Z2404 u48 48)⟩,⟨Z3205,Z7520,Z3205,Z3205⟩⟩,⟨⟨Z739,(R (R Z4829 u8 8) u72 72),Z739,Z739⟩,⟨Z1516,Z6362,Z1516,Z1516⟩,⟨Z2644,(R (R Z7050 u10 10) u74 74),Z2644,Z2644⟩,⟨Z3449,Z7767,Z3449,Z3449⟩⟩,⟨⟨(R u91 Z977 91),(R Z5179 u120 120),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1644,(R Z6736 u4 4),Z1644,Z1644⟩,⟨Z2811,(R (R Z7228 u10 10) u74 74),Z2811,Z2811⟩,Z3747⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4052,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u85 Z1186 85),(R Z5955 u4 4),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u44 Z2175 44),(R Z6870 u4 4),(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u44 Z3072 44),Z7406,(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨Z642,(R Z4716 u120 120),Z642,Z642⟩,⟨(R u91 Z1390 91),(R (R Z6189 u10 10) u74 74),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u112 (R u104 Z2481 104) 112),Z6972,(R u112 (R u104 Z2481 104) 112),(R u112 (R u104 Z2481 104) 112)⟩,⟨Z3263,Z7558,Z3263,Z3263⟩⟩,⟨⟨Z777,(R (R (R Z4890 u8 8) u72 72) u120 120),Z777,Z777⟩,⟨Z1536,Z6509,Z1536,Z1536⟩,⟨(R Z2672 u36 36),Z7108,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3563,Z7838,Z3563,Z3563⟩⟩,⟨⟨Z1029,(R Z5386 u120 120),Z1029,Z1029⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R (R Z6755 u4 4) u10 10) u74 74),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R (R Z2857 u103 103) u120 120),(R (R Z7248 u10 10) u74 74),(R (R Z2857 u103 103) u120 120),(R (R Z2857 u103 103) u120 120)⟩,Z3793⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),Z4220,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1216,(R Z5992 u4 4),Z1216,Z1216⟩,⟨(R u37 Z2291 37),Z6889,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z3138 121),Z7444,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z671,(R (R Z4760 u8 8) u72 72),Z671,Z671⟩,⟨(R u91 Z1422 91),Z6233,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2560,Z6997,Z2560,Z2560⟩,⟨Z3291,Z7657,Z3291,Z3291⟩⟩,⟨⟨(R u65 Z859 65),(R Z5043 u120 120),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1552,Z6588,Z1552,Z1552⟩,⟨(R u37 Z2712 37),(R (R Z7176 u10 10) u74 74),(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3615⟩,⟨⟨(R u85 (R Z1089 u69 69) 85),Z5473,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R Z1788 u36 36),(R Z6776 u4 4),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u57 Z2923 57),(R (R Z7281 u10 10) u74 74),(R u57 Z2923 57),(R u57 Z2923 57)⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3879,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u85 Z1126 85),Z5750,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103),(R Z6804 u4 4),(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103),(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103)⟩,⟨(R u57 Z2950 57),Z7334,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u65 Z443 65),Z4460,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z6043,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R (R Z2355 u38 38) u48 48),(R (R Z6916 u10 10) u74 74),(R (R Z2355 u38 38) u48 48),(R (R Z2355 u38 38) u48 48)⟩,⟨Z3188,Z7485,Z3188,Z3188⟩⟩,⟨⟨Z717,(R (R Z4799 u8 8) u72 72),Z717,Z717⟩,⟨Z1502,Z6316,Z1502,Z1502⟩,⟨Z2594,Z7035,Z2594,Z2594⟩,⟨Z3376,Z7740,Z3376,Z3376⟩⟩,⟨⟨Z930,Z5093,Z930,Z930⟩,⟨Z1615,(R Z6719 u4 4),Z1615,Z1615⟩,⟨(R Z2777 u38 38),(R (R Z7201 u10 10) u74 74),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z3996 u8 8) u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1147,(R Z5863 u120 120),Z1147,Z1147⟩,⟨(R u44 Z2128 44),(R Z6842 u4 4),(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨Z2998,Z7384,Z2998,Z2998⟩⟩,⟨⟨Z565,(R Z4636 u120 120),Z565,Z565⟩,⟨(R u27 Z1377 27),(R (R Z6101 u10 10) u74 74),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u112 Z2411 112),Z6944,(R u112 Z2411 112),(R u112 Z2411 112)⟩,⟨Z3210,Z7528,Z3210,Z3210⟩⟩,⟨⟨Z755,(R (R (R Z4855 u8 8) u72 72) u120 120),Z755,Z755⟩,⟨Z1522,Z6384,Z1522,Z1522⟩,⟨Z2648,Z7062,Z2648,Z2648⟩,⟨Z3489,Z7784,Z3489,Z3489⟩⟩,⟨⟨Z990,(R Z5187 u120 120),Z990,Z990⟩,⟨Z1648,(R Z6742 u4 4),Z1648,Z1648⟩,⟨Z2821,(R (R Z7234 u10 10) u74 74),Z2821,Z2821⟩,Z3753⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4108 u120 120),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u85 Z1190 85),(R (R (R Z5961 u4 4) u10 10) u74 74),(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R Z2220 u108 108),(R Z6874 u4 4),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨Z3100,Z7410,Z3100,Z3100⟩⟩,⟨⟨Z647,(R (R Z4733 u8 8) u72 72),Z647,Z647⟩,⟨Z1394,(R (R Z6194 u10 10) u74 74),Z1394,Z1394⟩,⟨(R u57 Z2499 57),Z6978,(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3268,Z7565,Z3268,Z3268⟩⟩,⟨⟨(R (R Z799 u8 8) u48 48),(R (R (R Z4898 u8 8) u72 72) u120 120),(R (R Z799 u8 8) u48 48),(R (R Z799 u8 8) u48 48)⟩,⟨Z1540,Z6533,Z1540,Z1540⟩,⟨Z2677,Z7133,Z2677,Z2677⟩,⟨Z3572,Z7844,Z3572,Z3572⟩⟩,⟨⟨Z1036,Z5405,Z1036,Z1036⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R (R Z6761 u4 4) u10 10) u74 74),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2863,(R (R Z7254 u10 10) u74 74),Z2863,Z2863⟩,Z3810⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),Z4272,(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨(R Z1225 u8 8),(R Z6007 u4 4),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u101 Z2310 101),Z6896,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z3149 121),Z7450,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z679,(R (R Z4765 u8 8) u72 72),Z679,Z679⟩,⟨(R u91 Z1426 91),Z6269,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2574,Z7003,Z2574,Z2574⟩,⟨Z3297,Z7676,Z3297,Z3297⟩⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R Z5051 u120 120),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u27 Z1560 27),Z6660,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u101 Z2734 101),(R (R Z7182 u10 10) u74 74),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3632⟩,⟨⟨(R u85 (R Z1094 u69 69) 85),(R Z5504 u120 120),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R Z1817 u103 103),(R Z6782 u4 4),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u121 Z2932 121),(R (R Z7285 u10 10) u74 74),(R u121 Z2932 121),(R u121 Z2932 121)⟩,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3854,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1109,(R Z5643 u120 120),Z1109,Z1109⟩,⟨(R u100 Z1854 100),(R Z6789 u4 4),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u121 Z2937 121),(R (R Z7290 u10 10) u74 74),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z321 u8 8),Z4308,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1232,(R Z6016 u4 4),Z1232,Z1232⟩,⟨(R u101 Z2320 101),(R (R Z6902 u10 10) u74 74),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3167,Z7457,Z3167,Z3167⟩⟩,⟨⟨Z687,(R (R Z4781 u8 8) u72 72),Z687,Z687⟩,⟨Z1447,Z6284,Z1447,Z1447⟩,⟨Z2582,Z7022,Z2582,Z2582⟩,⟨(R u112 Z3309 112),Z7691,(R u112 Z3309 112),(R u112 Z3309 112)⟩⟩,⟨⟨Z906,Z5070,Z906,Z906⟩,⟨(R u91 Z1580 91),Z6694,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u101 (R u85 Z2745 85) 101),(R (R Z7187 u10 10) u74 74),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3886,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u85 Z1131 85),(R Z5813 u120 120),(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u37 Z1973 37),(R Z6824 u4 4),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u57 Z2956 57),Z7343,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u27 Z531 27),Z4512,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1329,Z6068,Z1329,Z1329⟩,⟨(R u112 Z2368 112),Z6926,(R u112 Z2368 112),(R u112 Z2368 112)⟩,⟨Z3197,Z7507,Z3197,Z3197⟩⟩,⟨⟨(R Z722 u74 74),(R (R Z4808 u8 8) u72 72),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1507,Z6333,Z1507,Z1507⟩,⟨Z2618,(R (R Z7041 u10 10) u74 74),Z2618,Z2618⟩,⟨Z3385,Z7758,Z3385,Z3385⟩⟩,⟨⟨Z935,Z5127,Z935,Z935⟩,⟨Z1626,(R Z6726 u4 4),Z1626,Z1626⟩,⟨(R (R Z2800 u102 102) u120 120),(R (R Z7209 u10 10) u74 74),(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩,Z3727⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4020 u8 8) u72 72),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u85 Z1177 85),(R Z5871 u120 120),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R (R Z2165 u74 74) u108 108),(R Z6850 u4 4),(R (R Z2165 u74 74) u108 108),(R (R Z2165 u74 74) u108 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7393,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z4692,(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨(R u91 Z1382 91),Z6146,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2421,Z6950,Z2421,Z2421⟩,⟨Z3245,Z7536,Z3245,Z3245⟩⟩,⟨⟨Z765,(R (R Z4870 u8 8) u72 72),Z765,Z765⟩,⟨Z1528,Z6449,Z1528,Z1528⟩,⟨Z2656,Z7081,Z2656,Z2656⟩,⟨Z3510,Z7791,Z3510,Z3510⟩⟩,⟨⟨(R Z1014 u4 4),Z5266,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨Z1654,(R Z6747 u4 4),Z1654,Z1654⟩,⟨Z2832,(R (R Z7239 u10 10) u74 74),Z2832,Z2832⟩,Z3775⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4168,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z1202,(R Z5972 u4 4),Z1202,Z1202⟩,⟨(R u44 Z2239 44),(R Z6879 u4 4),(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u57 Z3106 57),Z7430,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z657,(R (R Z4751 u8 8) u72 72),Z657,Z657⟩,⟨(R u27 Z1399 27),(R (R Z6212 u10 10) u74 74),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2537,Z6983,Z2537,Z2537⟩,⟨Z3277,Z7647,Z3277,Z3277⟩⟩,⟨⟨(R u112 Z810 112),(R (R Z4903 u8 8) u72 72),(R u112 Z810 112),(R u112 Z810 112)⟩,⟨Z1545,Z6560,Z1545,Z1545⟩,⟨(R u100 Z2689 100),Z7160,(R u100 Z2689 100),(R u100 Z2689 100)⟩,Z3591⟩,⟨⟨Z1041,(R Z5413 u120 120),Z1041,Z1041⟩,⟨(R Z1737 u38 38),(R Z6767 u4 4),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2872,(R (R Z7261 u10 10) u74 74),Z2872,Z2872⟩,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3861,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1113,Z5729,Z1113,Z1113⟩,⟨(R (R u100 Z1868 100) u108 108),(R Z6795 u4 4),(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨(R u121 Z2942 121),Z7301,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z326,Z4364,Z326,Z326⟩,⟨(R (R Z1251 u72 72) u120 120),(R Z6022 u4 4),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z2336,(R (R Z6907 u10 10) u74 74),Z2336,Z2336⟩,⟨Z3175,Z7475,Z3175,Z3175⟩⟩,⟨⟨Z701,(R (R Z4788 u8 8) u72 72),Z701,Z701⟩,⟨(R u85 Z1481 85),Z6304,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2587,Z7026,Z2587,Z2587⟩,⟨Z3322,Z7719,Z3322,Z3322⟩⟩,⟨⟨Z918,Z5082,Z918,Z918⟩,⟨(R u91 Z1590 91),Z6710,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2762,(R (R Z7192 u10 10) u74 74),Z2762,Z2762⟩,Z3647⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3891,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1135,(R Z5834 u120 120),Z1135,Z1135⟩,⟨(R u121 Z2096 121),(R Z6829 u4 4),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2976 121),Z7358,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u91 Z548 91),Z4544,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1348,Z6086,Z1348,Z1348⟩,⟨Z2382,Z6935,Z2382,Z2382⟩,⟨Z3202,Z7516,Z3202,Z3202⟩⟩,⟨⟨Z728,(R (R Z4812 u8 8) u72 72),Z728,Z728⟩,⟨Z1512,Z6344,Z1512,Z1512⟩,⟨Z2632,(R (R Z7047 u10 10) u74 74),Z2632,Z2632⟩,⟨Z3441,Z7764,Z3441,Z3441⟩⟩,⟨⟨(R u27 Z954 27),Z5147,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1640,(R Z6730 u4 4),Z1640,Z1640⟩,⟨(R (R Z2805 u102 102) u120 120),(R (R Z7213 u10 10) u74 74),(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩,Z3743⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4040 u8 8) u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1182,Z5942,Z1182,Z1182⟩,⟨Z2170,(R Z6854 u4 4),Z2170,Z2170⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7401,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z621,Z4708,Z621,Z621⟩,⟨(R u91 Z1387 91),(R (R Z6177 u10 10) u74 74),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u112 (R u104 Z2470 104) 112),Z6956,(R u112 (R u104 Z2470 104) 112),(R u112 (R u104 Z2470 104) 112)⟩,⟨Z3259,Z7554,Z3259,Z3259⟩⟩,⟨⟨Z774,(R (R Z4874 u8 8) u72 72),Z774,Z774⟩,⟨Z1533,Z6477,Z1533,Z1533⟩,⟨Z2665,Z7091,Z2665,Z2665⟩,⟨Z3547,Z7833,Z3547,Z3547⟩⟩,⟨⟨Z1026,Z5326,Z1026,Z1026⟩,⟨Z1658,(R (R (R Z6752 u4 4) u10 10) u74 74),Z1658,Z1658⟩,⟨(R (R Z2853 u103 103) u120 120),(R (R Z7245 u10 10) u74 74),(R (R Z2853 u103 103) u120 120),(R (R Z2853 u103 103) u120 120)⟩,Z3786⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z4184,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1210,(R Z5976 u4 4),Z1210,Z1210⟩,⟨Z2276,(R Z6883 u4 4),Z2276,Z2276⟩,⟨(R u121 Z3132 121),Z7438,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R Z668 u69 69),(R (R Z4756 u8 8) u72 72),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u27 Z1403 27),(R (R Z6226 u10 10) u74 74),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2554,Z6992,Z2554,Z2554⟩,⟨(R Z3288 u48 48),Z7654,(R Z3288 u48 48),(R Z3288 u48 48)⟩⟩,⟨⟨(R u112 Z819 112),Z4963,(R u112 Z819 112),(R u112 Z819 112)⟩,⟨Z1549,Z6580,Z1549,Z1549⟩,⟨(R u37 Z2703 37),Z7167,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3603⟩,⟨⟨(R u85 Z1077 85),(R Z5460 u120 120),(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨Z1765,(R Z6773 u4 4),Z1765,Z1765⟩,⟨(R Z2884 u40 40),(R (R Z7278 u10 10) u74 74),(R Z2884 u40 40),(R Z2884 u40 40)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3874,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u85 Z1123 85),(R Z5747 u120 120),(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R u101 Z1898 101),(R Z6801 u4 4),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u57 Z2947 57),Z7317,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R (R Z350 u69 69) u72 72) u103 103),Z4448,(R (R (R Z350 u69 69) u72 72) u103 103),(R (R (R Z350 u69 69) u72 72) u103 103)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z6028 u4 4),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R (R Z2351 u38 38) u48 48),(R (R Z6913 u10 10) u74 74),(R (R Z2351 u38 38) u48 48),(R (R Z2351 u38 38) u48 48)⟩,⟨Z3181,Z7479,Z3181,Z3181⟩⟩,⟨⟨Z711,(R (R (R Z4795 u8 8) u72 72) u120 120),Z711,Z711⟩,⟨Z1496,Z6309,Z1496,Z1496⟩,⟨Z2591,Z7031,Z2591,Z2591⟩,⟨Z3372,Z7735,Z3372,Z3372⟩⟩,⟨⟨Z925,Z5089,Z925,Z925⟩,⟨(R u91 Z1597 91),(R Z6715 u4 4),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2771,(R (R Z7198 u10 10) u74 74),Z2771,Z2771⟩,Z3663⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z3988 u8 8) u72 72),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1139,Z5854,Z1139,Z1139⟩,⟨Z2112,(R Z6835 u4 4),Z2112,Z2112⟩,⟨(R u121 Z2980 121),Z7367,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u91 Z557 91),Z4616,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R Z1357 u74 74),Z6096,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R Z2406 u48 48),Z6941,(R Z2406 u48 48),(R Z2406 u48 48)⟩,⟨Z3207,Z7522,Z3207,Z3207⟩⟩,⟨⟨Z742,(R (R Z4840 u8 8) u72 72),Z742,Z742⟩,⟨Z1517,Z6377,Z1517,Z1517⟩,⟨Z2645,(R (R Z7051 u10 10) u74 74),Z2645,Z2645⟩,⟨Z3469,Z7768,Z3469,Z3469⟩⟩,⟨⟨(R u91 Z979 91),Z5180,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1645,(R Z6737 u4 4),Z1645,Z1645⟩,⟨Z2813,(R (R Z7229 u10 10) u74 74),Z2813,Z2813⟩,Z3749⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4088,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u85 Z1187 85),(R Z5956 u4 4),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨Z2211,(R Z6871 u4 4),Z2211,Z2211⟩,⟨Z3074,Z7407,Z3074,Z3074⟩⟩,⟨⟨Z643,(R Z4720 u120 120),Z643,Z643⟩,⟨(R u91 Z1391 91),(R (R Z6190 u10 10) u74 74),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u112 (R Z2484 u108 108) 112),Z6973,(R u112 (R Z2484 u108 108) 112),(R u112 (R Z2484 u108 108) 112)⟩,⟨Z3264,Z7559,Z3264,Z3264⟩⟩,⟨⟨Z780,(R (R Z4891 u8 8) u72 72),Z780,Z780⟩,⟨Z1537,Z6510,Z1537,Z1537⟩,⟨(R Z2673 u36 36),Z7114,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3564,Z7839,Z3564,Z3564⟩⟩,⟨⟨Z1030,Z5387,Z1030,Z1030⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R (R Z6758 u4 4) u10 10) u74 74),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R Z2858 u103 103),(R (R Z7251 u10 10) u74 74),(R Z2858 u103 103),(R Z2858 u103 103)⟩,Z3794⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),(R Z4240 u120 120),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1219,(R Z5996 u4 4),Z1219,Z1219⟩,⟨Z2299,Z6891,Z2299,Z2299⟩,⟨(R u121 Z3142 121),Z7447,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z673,(R (R Z4762 u8 8) u72 72),Z673,Z673⟩,⟨(R u91 Z1423 91),Z6237,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2563,Z6998,Z2563,Z2563⟩,⟨(R u112 Z3293 112),Z7673,(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z5044,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u27 Z1554 27),Z6592,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u37 Z2714 37),(R (R Z7177 u10 10) u74 74),(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3616⟩,⟨⟨(R u85 (R Z1091 u69 69) 85),Z5478,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u100 Z1799 100),(R Z6778 u4 4),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u57 Z2929 57),(R (R Z7282 u10 10) u74 74),(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3880,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u85 Z1127 85),(R Z5803 u120 120),(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u37 Z1969 37),(R Z6805 u4 4),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u57 Z2951 57),Z7337,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u65 Z447 65),Z4464,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6044,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u112 Z2356 112),Z6917,(R u112 Z2356 112),(R u112 Z2356 112)⟩,⟨Z3192,Z7501,Z3192,Z3192⟩⟩,⟨⟨(R Z718 u74 74),(R (R Z4802 u8 8) u72 72),(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1503,Z6325,Z1503,Z1503⟩,⟨Z2600,Z7036,Z2600,Z2600⟩,⟨Z3378,Z7754,Z3378,Z3378⟩⟩,⟨⟨Z931,(R Z5098 u120 120),Z931,Z931⟩,⟨Z1620,(R Z6720 u4 4),Z1620,Z1620⟩,⟨(R Z2778 u38 38),(R (R Z7203 u10 10) u74 74),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4000 u8 8) u72 72),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1148,(R Z5864 u120 120),Z1148,Z1148⟩,⟨(R u44 Z2129 44),(R Z6843 u4 4),(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨Z2999,Z7385,Z2999,Z2999⟩⟩,⟨⟨Z596,Z4676,Z596,Z596⟩,⟨(R u91 Z1378 91),(R (R Z6102 u10 10) u74 74),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u112 Z2412 112),Z6945,(R u112 Z2412 112),(R u112 Z2412 112)⟩,⟨Z3211,Z7529,Z3211,Z3211⟩⟩,⟨⟨Z758,(R (R Z4856 u8 8) u72 72),Z758,Z758⟩,⟨Z1524,Z6394,Z1524,Z1524⟩,⟨Z2649,Z7068,Z2649,Z2649⟩,⟨Z3491,Z7785,Z3491,Z3491⟩⟩,⟨⟨Z1000,(R Z5188 u120 120),Z1000,Z1000⟩,⟨Z1649,(R Z6743 u4 4),Z1649,Z1649⟩,⟨Z2826,(R (R Z7235 u10 10) u74 74),Z2826,Z2826⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4124,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1193,(R (R (R Z5962 u4 4) u10 10) u74 74),Z1193,Z1193⟩,⟨(R Z2221 u108 108),(R Z6875 u4 4),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R Z3101 u108 108),Z7424,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z648,(R (R Z4736 u8 8) u72 72),Z648,Z648⟩,⟨(R u27 Z1395 27),(R (R Z6195 u10 10) u74 74),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u121 Z2516 121),Z6979,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3269,Z7633,Z3269,Z3269⟩⟩,⟨⟨(R (R Z801 u8 8) u48 48),(R (R (R Z4899 u8 8) u72 72) u120 120),(R (R Z801 u8 8) u48 48),(R (R Z801 u8 8) u48 48)⟩,⟨Z1541,Z6536,Z1541,Z1541⟩,⟨(R u100 Z2681 100),Z7134,(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3574,Z7848,Z3574,Z3574⟩⟩,⟨⟨Z1037,Z5406,Z1037,Z1037⟩,⟨Z1712,(R (R (R Z6762 u4 4) u10 10) u74 74),Z1712,Z1712⟩,⟨Z2864,(R (R Z7255 u10 10) u74 74),Z2864,Z2864⟩,Z3811⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),Z4292,(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨(R Z1226 u8 8),(R Z6008 u4 4),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R u101 Z2311 101),Z6897,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z3150 121),Z7451,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z680,(R (R Z4766 u8 8) u72 72),Z680,Z680⟩,⟨(R u91 Z1427 91),Z6272,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2577,Z7004,Z2577,Z2577⟩,⟨(R u112 Z3300 112),Z7678,(R u112 Z3300 112),(R u112 Z3300 112)⟩⟩,⟨⟨Z883,(R Z5052 u120 120),Z883,Z883⟩,⟨(R u27 Z1565 27),Z6664,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u101 (R u85 Z2736 85) 101),(R (R Z7183 u10 10) u74 74),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩,Z3633⟩,⟨⟨Z1095,(R Z5505 u120 120),Z1095,Z1095⟩,⟨(R u104 (R u100 Z1845 100) 104),(R Z6783 u4 4),(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R u121 Z2933 121),(R (R Z7286 u10 10) u74 74),(R u121 Z2933 121),(R u121 Z2933 121)⟩,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3858,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1110,Z5677,Z1110,Z1110⟩,⟨(R u104 (R u100 Z1856 100) 104),(R Z6790 u4 4),(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨(R u121 Z2939 121),(R (R Z7291 u10 10) u74 74),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z322 u8 8),Z4312,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R Z1248 u72 72),(R Z6018 u4 4),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u101 Z2322 101),(R (R Z6903 u10 10) u74 74),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3172,Z7458,Z3172,Z3172⟩⟩,⟨⟨Z691,(R (R Z4782 u8 8) u72 72),Z691,Z691⟩,⟨(R Z1468 u21 21),Z6293,(R Z1468 u21 21),(R Z1468 u21 21)⟩,⟨Z2584,Z7023,Z2584,Z2584⟩,⟨(R Z3312 u120 120),Z7693,(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩,⟨⟨Z907,Z5071,Z907,Z907⟩,⟨(R u91 Z1584 91),Z6696,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u101 (R u85 Z2746 85) 101),(R (R Z7188 u10 10) u74 74),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3887,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1132,Z5814,Z1132,Z1132⟩,⟨(R u37 Z1974 37),(R Z6825 u4 4),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2973 121),Z7347,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u91 Z541 91),Z4532,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R Z1330 u10 10),Z6078,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u112 Z2371 112),Z6927,(R u112 Z2371 112),(R u112 Z2371 112)⟩,⟨Z3198,Z7509,Z3198,Z3198⟩⟩,⟨⟨(R Z723 u74 74),(R (R (R Z4809 u8 8) u72 72) u120 120),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1508,Z6335,Z1508,Z1508⟩,⟨Z2621,(R (R Z7042 u10 10) u74 74),Z2621,Z2621⟩,⟨Z3386,Z7759,Z3386,Z3386⟩⟩,⟨⟨Z936,Z5136,Z936,Z936⟩,⟨Z1627,(R Z6727 u4 4),Z1627,Z1627⟩,⟨(R (R Z2802 u102 102) u120 120),(R (R Z7210 u10 10) u74 74),(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩,Z3729⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4028 u8 8) u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u85 Z1178 85),Z5890,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R (R Z2166 u74 74) u108 108),(R Z6851 u4 4),(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7397,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R Z616 u108 108),(R Z4696 u120 120),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u91 Z1383 91),Z6150,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2424,Z6953,Z2424,Z2424⟩,⟨Z3246,Z7537,Z3246,Z3246⟩⟩,⟨⟨Z770,(R (R Z4871 u8 8) u72 72),Z770,Z770⟩,⟨Z1529,Z6460,Z1529,Z1529⟩,⟨Z2658,Z7085,Z2658,Z2658⟩,⟨Z3512,Z7792,Z3512,Z3512⟩⟩,⟨⟨Z1016,Z5267,Z1016,Z1016⟩,⟨Z1655,(R (R (R Z6748 u4 4) u10 10) u74 74),Z1655,Z1655⟩,⟨Z2845,(R (R Z7242 u10 10) u74 74),Z2845,Z2845⟩,Z3776⟩⟩,⟨⟨⟨(R u100 Z187 100),Z4172,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z1205,(R Z5973 u4 4),Z1205,Z1205⟩,⟨(R (R u44 (R Z2244 u36 36) 44) u48 48),(R Z6880 u4 4),(R (R u44 (R Z2244 u36 36) 44) u48 48),(R (R u44 (R Z2244 u36 36) 44) u48 48)⟩,⟨(R u57 Z3110 57),Z7431,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z660,(R (R Z4752 u8 8) u72 72),Z660,Z660⟩,⟨(R u27 Z1400 27),(R (R Z6218 u10 10) u74 74),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2541,Z6986,Z2541,Z2541⟩,⟨Z3279,Z7648,Z3279,Z3279⟩⟩,⟨⟨(R u112 Z813 112),Z4904,(R u112 Z813 112),(R u112 Z813 112)⟩,⟨Z1546,Z6564,Z1546,Z1546⟩,⟨(R u100 Z2693 100),Z7161,(R u100 Z2693 100),(R u100 Z2693 100)⟩,Z3593⟩,⟨⟨(R u85 Z1069 85),Z5431,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R u100 Z1752 100),(R Z6768 u4 4),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2874,(R (R Z7262 u10 10) u74 74),Z2874,Z2874⟩,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3862,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1114,Z5742,Z1114,Z1114⟩,⟨(R u37 Z1879 37),(R Z6796 u4 4),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u121 Z2943 121),Z7304,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z343,(R Z4408 u120 120),Z343,Z343⟩,⟨(R (R Z1252 u72 72) u120 120),(R Z6023 u4 4),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨Z2339,(R (R Z6908 u10 10) u74 74),Z2339,Z2339⟩,⟨Z3176,Z7476,Z3176,Z3176⟩⟩,⟨⟨Z705,(R (R Z4790 u8 8) u72 72),Z705,Z705⟩,⟨(R u85 Z1482 85),Z6305,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2588,Z7027,Z2588,Z2588⟩,⟨Z3326,Z7721,Z3326,Z3326⟩⟩,⟨⟨Z920,Z5083,Z920,Z920⟩,⟨(R u91 Z1591 91),Z6712,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2764,(R (R Z7193 u10 10) u74 74),Z2764,Z2764⟩,Z3649⟩⟩,⟨⟨⟨Z35,(R (R Z3976 u8 8) u72 72),Z35,Z35⟩,⟨Z1136,Z5835,Z1136,Z1136⟩,⟨(R u121 Z2102 121),(R Z6830 u4 4),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2977 121),Z7364,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u91 Z550 91),Z4548,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1351,Z6087,Z1351,Z1351⟩,⟨Z2398,Z6936,Z2398,Z2398⟩,⟨Z3203,Z7518,Z3203,Z3203⟩⟩,⟨⟨Z732,(R (R Z4815 u8 8) u72 72),Z732,Z732⟩,⟨Z1513,Z6353,Z1513,Z1513⟩,⟨Z2641,(R (R Z7048 u10 10) u74 74),Z2641,Z2641⟩,⟨Z3443,Z7765,Z3443,Z3443⟩⟩,⟨⟨(R u91 Z967 91),(R Z5161 u120 120),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1641,(R (R (R Z6731 u4 4) u10 10) u74 74),Z1641,Z1641⟩,⟨Z2806,(R (R Z7214 u10 10) u74 74),Z2806,Z2806⟩,Z3745⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4044 u8 8) u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1183,(R Z5953 u4 4),Z1183,Z1183⟩,⟨(R u44 Z2171 44),(R Z6855 u4 4),(R u44 Z2171 44),(R u44 Z2171 44)⟩,⟨(R u44 Z3066 44),Z7402,(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨Z639,(R Z4711 u120 120),Z639,Z639⟩,⟨(R u91 Z1388 91),(R (R Z6185 u10 10) u74 74),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u112 (R u104 Z2475 104) 112),Z6957,(R u112 (R u104 Z2475 104) 112),(R u112 (R u104 Z2475 104) 112)⟩,⟨Z3260,Z7555,Z3260,Z3260⟩⟩,⟨⟨Z775,(R (R Z4875 u8 8) u72 72),Z775,Z775⟩,⟨Z1534,Z6479,Z1534,Z1534⟩,⟨(R Z2668 u36 36),Z7092,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3550,Z7834,Z3550,Z3550⟩⟩,⟨⟨Z1027,Z5367,Z1027,Z1027⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R (R Z6753 u4 4) u10 10) u74 74),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R (R Z2855 u103 103) u120 120),(R (R Z7246 u10 10) u74 74),(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩,Z3787⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z4192,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1212,(R Z5984 u4 4),Z1212,Z1212⟩,⟨(R u37 Z2278 37),(R (R Z6884 u10 10) u74 74),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z3136 121),Z7440,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R Z669 u69 69),(R (R Z4757 u8 8) u72 72),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u27 Z1404 27),(R (R Z6229 u10 10) u74 74),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2557,Z6995,Z2557,Z2557⟩,⟨(R Z3289 u48 48),Z7655,(R Z3289 u48 48),(R Z3289 u48 48)⟩⟩,⟨⟨(R u112 Z822 112),Z4988,(R u112 Z822 112),(R u112 Z822 112)⟩,⟨Z1550,Z6585,Z1550,Z1550⟩,⟨(R u37 Z2706 37),(R (R Z7173 u10 10) u74 74),(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3613⟩,⟨⟨(R u85 Z1081 85),Z5462,(R u85 Z1081 85),(R u85 Z1081 85)⟩,⟨(R Z1786 u36 36),(R Z6774 u4 4),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R Z2885 u40 40),(R (R Z7279 u10 10) u74 74),(R Z2885 u40 40),(R Z2885 u40 40)⟩,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3875,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u85 Z1124 85),(R Z5748 u120 120),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u101 Z1899 101),(R Z6802 u4 4),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u57 Z2948 57),Z7318,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R (R Z352 u69 69) u103 103),Z4452,(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z6036 u10 10) u74 74),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R (R Z2353 u38 38) u48 48),(R (R Z6914 u10 10) u74 74),(R (R Z2353 u38 38) u48 48),(R (R Z2353 u38 38) u48 48)⟩,⟨Z3186,Z7480,Z3186,Z3186⟩⟩,⟨⟨Z712,(R (R Z4796 u8 8) u72 72),Z712,Z712⟩,⟨Z1500,Z6311,Z1500,Z1500⟩,⟨Z2592,Z7032,Z2592,Z2592⟩,⟨Z3373,Z7737,Z3373,Z3373⟩⟩,⟨⟨Z927,Z5090,Z927,Z927⟩,⟨(R u91 Z1598 91),(R Z6716 u4 4),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2774 u38 38),(R (R Z7199 u10 10) u74 74),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z3989 u8 8) u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1140,(R Z5857 u120 120),Z1140,Z1140⟩,⟨Z2117,(R Z6837 u4 4),Z2117,Z2117⟩,⟨(R u121 Z2981 121),Z7369,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u91 Z558 91),Z4632,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R Z1358 u74 74),Z6098,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R Z2407 u48 48),Z6942,(R Z2407 u48 48),(R Z2407 u48 48)⟩,⟨Z3208,Z7525,Z3208,Z3208⟩⟩,⟨⟨Z744,(R (R Z4850 u8 8) u72 72),Z744,Z744⟩,⟨Z1519,Z6381,Z1519,Z1519⟩,⟨Z2646,(R (R Z7052 u10 10) u74 74),Z2646,Z2646⟩,⟨Z3470,Z7782,Z3470,Z3470⟩⟩,⟨⟨(R u91 Z980 91),(R Z5183 u120 120),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1646,(R Z6738 u4 4),Z1646,Z1646⟩,⟨Z2815,(R (R Z7232 u10 10) u74 74),Z2815,Z2815⟩,Z3750⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4092,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u85 Z1188 85),(R Z5958 u4 4),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R Z2217 u108 108),(R Z6872 u4 4),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨Z3089,Z7408,Z3089,Z3089⟩⟩,⟨⟨Z644,Z4724,Z644,Z644⟩,⟨(R u91 Z1392 91),(R (R Z6192 u10 10) u74 74),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u57 Z2490 57),Z6976,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3265,Z7562,Z3265,Z3265⟩⟩,⟨⟨Z783,(R (R (R Z4894 u8 8) u72 72) u120 120),Z783,Z783⟩,⟨Z1538,Z6512,Z1538,Z1538⟩,⟨Z2675,Z7131,Z2675,Z2675⟩,⟨Z3566,Z7842,Z3566,Z3566⟩⟩,⟨⟨Z1031,Z5403,Z1031,Z1031⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R (R Z6759 u4 4) u10 10) u74 74),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2860,(R (R Z7252 u10 10) u74 74),Z2860,Z2860⟩,Z3795⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),Z4244,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R Z1222 u8 8),(R Z6005 u4 4),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u101 Z2304 101),Z6892,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z3143 121),Z7448,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z674,(R (R Z4763 u8 8) u72 72),Z674,Z674⟩,⟨(R u91 Z1424 91),Z6245,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2568,Z6999,Z2568,Z2568⟩,⟨Z3294,Z7674,Z3294,Z3294⟩⟩,⟨⟨(R u65 Z866 65),(R Z5047 u120 120),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u27 Z1558 27),Z6654,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u101 Z2729 101),(R (R Z7178 u10 10) u74 74),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3619⟩,⟨⟨(R u85 (R Z1092 u69 69) 85),Z5485,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u100 Z1801 100),(R Z6779 u4 4),(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R u121 Z2930 121),(R (R Z7283 u10 10) u74 74),(R u121 Z2930 121),(R u121 Z2930 121)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3881,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u85 Z1128 85),Z5805,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u37 Z1970 37),(R Z6819 u4 4),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u57 Z2952 57),Z7338,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u65 Z450 65),Z4468,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6056,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u112 Z2358 112),Z6920,(R u112 Z2358 112),(R u112 Z2358 112)⟩,⟨Z3193,Z7502,Z3193,Z3193⟩⟩,⟨⟨(R Z719 u74 74),(R (R Z4804 u8 8) u72 72),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1504,Z6326,Z1504,Z1504⟩,⟨Z2601,(R (R Z7037 u10 10) u74 74),Z2601,Z2601⟩,⟨Z3380,Z7755,Z3380,Z3380⟩⟩,⟨⟨Z932,Z5106,Z932,Z932⟩,⟨Z1621,(R Z6721 u4 4),Z1621,Z1621⟩,⟨(R Z2779 u38 38),(R (R Z7204 u10 10) u74 74),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3697⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4004 u8 8) u72 72),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1158,(R Z5865 u120 120),Z1158,Z1158⟩,⟨Z2148,(R Z6844 u4 4),Z2148,Z2148⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7388,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z608,(R Z4680 u120 120),Z608,Z608⟩,⟨(R u91 Z1379 91),(R (R Z6103 u10 10) u74 74),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u112 Z2414 112),Z6947,(R u112 Z2414 112),(R u112 Z2414 112)⟩,⟨Z3219,Z7530,Z3219,Z3219⟩⟩,⟨⟨Z759,(R (R Z4857 u8 8) u72 72),Z759,Z759⟩,⟨Z1525,Z6396,Z1525,Z1525⟩,⟨Z2651,Z7072,Z2651,Z2651⟩,⟨Z3495,Z7786,Z3495,Z3495⟩⟩,⟨⟨Z1002,(R Z5189 u120 120),Z1002,Z1002⟩,⟨Z1650,(R Z6744 u4 4),Z1650,Z1650⟩,⟨Z2829,(R (R Z7236 u10 10) u74 74),Z2829,Z2829⟩,Z3756⟩⟩,⟨⟨⟨Z139,Z4140,Z139,Z139⟩,⟨Z1194,(R (R (R Z5964 u4 4) u10 10) u74 74),Z1194,Z1194⟩,⟨(R u44 Z2226 44),(R Z6876 u4 4),(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R Z3102 u108 108),Z7425,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z651,(R (R Z4740 u8 8) u72 72),Z651,Z651⟩,⟨(R u27 Z1396 27),(R (R Z6196 u10 10) u74 74),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u121 Z2519 121),Z6980,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3271,Z7640,Z3271,Z3271⟩⟩,⟨⟨(R (R Z802 u8 8) u48 48),(R (R (R Z4900 u8 8) u72 72) u120 120),(R (R Z802 u8 8) u48 48),(R (R Z802 u8 8) u48 48)⟩,⟨Z1542,Z6548,Z1542,Z1542⟩,⟨(R u100 Z2683 100),Z7139,(R u100 Z2683 100),(R u100 Z2683 100)⟩,⟨Z3577,Z7849,Z3577,Z3577⟩⟩,⟨⟨Z1038,(R Z5408 u120 120),Z1038,Z1038⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R (R Z6763 u4 4) u10 10) u74 74),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2866,(R (R Z7256 u10 10) u74 74),Z2866,Z2866⟩,Z3813⟩⟩,⟨⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),Z4296,(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨(R Z1227 u8 8),(R Z6010 u4 4),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u101 Z2313 101),Z6898,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3155,Z7452,Z3155,Z3155⟩⟩,⟨⟨Z681,(R (R Z4767 u8 8) u72 72),Z681,Z681⟩,⟨(R u91 Z1428 91),Z6274,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2578,Z7005,Z2578,Z2578⟩,⟨(R u112 Z3302 112),Z7679,(R u112 Z3302 112),(R u112 Z3302 112)⟩⟩,⟨⟨Z896,Z5064,Z896,Z896⟩,⟨(R u27 Z1566 27),Z6673,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u101 Z2738 101),(R (R Z7184 u10 10) u74 74),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3635⟩,⟨⟨Z1106,Z5561,Z1106,Z1106⟩,⟨(R u100 Z1848 100),(R Z6784 u4 4),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u121 Z2934 121),(R (R Z7287 u10 10) u74 74),(R u121 Z2934 121),(R u121 Z2934 121)⟩,Z3839⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3859,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1111,Z5719,Z1111,Z1111⟩,⟨(R u104 (R u100 Z1857 100) 104),(R Z6792 u4 4),(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R u121 Z2940 121),(R (R Z7292 u10 10) u74 74),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z323 u8 8),Z4348,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R Z1249 u120 120),(R Z6020 u4 4),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z2325,(R (R Z6905 u10 10) u74 74),Z2325,Z2325⟩,⟨Z3173,Z7460,Z3173,Z3173⟩⟩,⟨⟨Z699,(R (R Z4784 u8 8) u72 72),Z699,Z699⟩,⟨(R Z1469 u21 21),Z6295,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2585,Z7024,Z2585,Z2585⟩,⟨Z3317,Z7696,Z3317,Z3317⟩⟩,⟨⟨Z908,Z5072,Z908,Z908⟩,⟨(R u91 Z1585 91),Z6698,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2753,(R (R Z7190 u10 10) u74 74),Z2753,Z2753⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3888,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1133,(R Z5828 u120 120),Z1133,Z1133⟩,⟨(R u57 Z2067 57),(R Z6826 u4 4),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2974 121),Z7356,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u91 Z544 91),Z4536,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1331 u10 10),Z6080,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨Z2374,Z6932,Z2374,Z2374⟩,⟨Z3199,Z7510,Z3199,Z3199⟩⟩,⟨⟨Z724,(R (R Z4810 u8 8) u72 72),Z724,Z724⟩,⟨Z1510,Z6336,Z1510,Z1510⟩,⟨Z2626,(R (R Z7043 u10 10) u74 74),Z2626,Z2626⟩,⟨Z3388,Z7760,Z3388,Z3388⟩⟩,⟨⟨(R u27 Z941 27),(R Z5144 u120 120),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1628,(R Z6728 u4 4),Z1628,Z1628⟩,⟨(R (R Z2803 u102 102) u120 120),(R (R Z7211 u10 10) u74 74),(R (R Z2803 u102 102) u120 120),(R (R Z2803 u102 102) u120 120)⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4032 u8 8) u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1180,Z5894,Z1180,Z1180⟩,⟨(R (R Z2167 u74 74) u108 108),(R Z6852 u4 4),(R (R Z2167 u74 74) u108 108),(R (R Z2167 u74 74) u108 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7399,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R (R Z617 u74 74) u108 108),Z4700,(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨(R u91 Z1384 91),(R (R Z6169 u10 10) u74 74),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u112 (R u104 Z2463 104) 112),Z6954,(R u112 (R u104 Z2463 104) 112),(R u112 (R u104 Z2463 104) 112)⟩,⟨Z3252,Z7538,Z3252,Z3252⟩⟩,⟨⟨Z772,(R (R (R Z4872 u8 8) u72 72) u120 120),Z772,Z772⟩,⟨Z1530,Z6469,Z1530,Z1530⟩,⟨Z2660,Z7086,Z2660,Z2660⟩,⟨Z3545,Z7793,Z3545,Z3545⟩⟩,⟨⟨Z1018,Z5316,Z1018,Z1018⟩,⟨Z1656,(R (R (R Z6749 u4 4) u10 10) u74 74),Z1656,Z1656⟩,⟨Z2847,(R (R Z7243 u10 10) u74 74),Z2847,Z2847⟩,Z3780⟩⟩,⟨⟨⟨(R Z188 u72 72),(R Z4176 u120 120),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1206,(R Z5974 u4 4),Z1206,Z1206⟩,⟨(R (R u44 (R Z2245 u36 36) 44) u48 48),(R Z6881 u4 4),(R (R u44 (R Z2245 u36 36) 44) u48 48),(R (R u44 (R Z2245 u36 36) 44) u48 48)⟩,⟨(R u57 Z3112 57),Z7434,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R Z665 u69 69),(R (R Z4753 u8 8) u72 72),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u27 Z1401 27),(R (R Z6220 u10 10) u74 74),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2547,Z6988,Z2547,Z2547⟩,⟨Z3282,Z7649,Z3282,Z3282⟩⟩,⟨⟨Z815,Z4957,Z815,Z815⟩,⟨Z1547,Z6577,Z1547,Z1547⟩,⟨(R Z2695 u120 120),Z7162,(R Z2695 u120 120),(R Z2695 u120 120)⟩,Z3596⟩,⟨⟨(R u85 Z1070 85),Z5432,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u100 Z1754 100),(R Z6769 u4 4),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2877,(R (R Z7263 u10 10) u74 74),Z2877,Z2877⟩,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3866,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1115,(R Z5743 u120 120),Z1115,Z1115⟩,⟨(R u37 Z1885 37),(R Z6797 u4 4),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u121 Z2945 121),Z7310,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R (R (R Z348 u69 69) u72 72) u103 103),Z4428,(R (R (R Z348 u69 69) u72 72) u103 103),(R (R (R Z348 u69 69) u72 72) u103 103)⟩,⟨(R (R Z1253 u72 72) u120 120),(R Z6024 u4 4),(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨Z2348,(R (R Z6911 u10 10) u74 74),Z2348,Z2348⟩,⟨Z3178,Z7477,Z3178,Z3178⟩⟩,⟨⟨Z706,(R (R Z4793 u8 8) u72 72),Z706,Z706⟩,⟨Z1483,Z6307,Z1483,Z1483⟩,⟨Z2589,Z7028,Z2589,Z2589⟩,⟨Z3327,Z7723,Z3327,Z3327⟩⟩,⟨⟨Z922,(R Z5084 u120 120),Z922,Z922⟩,⟨(R u91 Z1592 91),(R Z6713 u4 4),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2766,(R (R Z7196 u10 10) u74 74),Z2766,Z2766⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z3980 u8 8) u72 72),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1137,Z5836,Z1137,Z1137⟩,⟨(R u121 Z2106 121),(R Z6833 u4 4),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2978 121),Z7365,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u91 Z554 91),Z4592,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1355,Z6088,Z1355,Z1355⟩,⟨(R Z2403 u48 48),Z6937,(R Z2403 u48 48),(R Z2403 u48 48)⟩,⟨Z3204,Z7519,Z3204,Z3204⟩⟩,⟨⟨Z733,(R (R (R Z4822 u8 8) u72 72) u120 120),Z733,Z733⟩,⟨Z1514,Z6357,Z1514,Z1514⟩,⟨Z2642,(R (R Z7049 u10 10) u74 74),Z2642,Z2642⟩,⟨Z3446,Z7766,Z3446,Z3446⟩⟩,⟨⟨(R u91 Z971 91),Z5163,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1643,(R Z6734 u4 4),Z1643,Z1643⟩,⟨Z2810,(R (R Z7227 u10 10) u74 74),Z2810,Z2810⟩,Z3746⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4048 u8 8) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1184,(R Z5954 u4 4),Z1184,Z1184⟩,⟨(R u44 Z2172 44),(R Z6869 u4 4),(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨(R u44 Z3069 44),Z7405,(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨Z640,(R Z4712 u120 120),Z640,Z640⟩,⟨(R u91 Z1389 91),(R (R Z6186 u10 10) u74 74),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u112 (R u104 Z2476 104) 112),Z6971,(R u112 (R u104 Z2476 104) 112),(R u112 (R u104 Z2476 104) 112)⟩,⟨Z3262,Z7556,Z3262,Z3262⟩⟩,⟨⟨Z776,(R (R Z4878 u8 8) u72 72),Z776,Z776⟩,⟨Z1535,Z6488,Z1535,Z1535⟩,⟨(R Z2670 u36 36),Z7093,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3551,Z7837,Z3551,Z3551⟩⟩,⟨⟨Z1028,(R Z5369 u120 120),Z1028,Z1028⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R (R Z6754 u4 4) u10 10) u74 74),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R (R Z2856 u103 103) u120 120),(R (R Z7247 u10 10) u74 74),(R (R Z2856 u103 103) u120 120),(R (R Z2856 u103 103) u120 120)⟩,Z3789⟩⟩,⟨⟨⟨Z247,Z4204,Z247,Z247⟩,⟨Z1214,(R Z5985 u4 4),Z1214,Z1214⟩,⟨(R u37 Z2285 37),Z6887,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z3137 121),Z7442,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R Z670 u69 69),(R (R Z4759 u8 8) u72 72),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1421 91),(R (R Z6230 u10 10) u74 74),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2558,Z6996,Z2558,Z2558⟩,⟨(R Z3290 u48 48),Z7656,(R Z3290 u48 48),(R Z3290 u48 48)⟩⟩,⟨⟨(R Z824 u72 72),Z5042,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1551,Z6587,Z1551,Z1551⟩,⟨(R u37 Z2708 37),(R (R Z7174 u10 10) u74 74),(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3614⟩,⟨⟨(R u85 Z1083 85),Z5463,(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨(R Z1787 u36 36),(R Z6775 u4 4),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u57 Z2915 57),(R (R Z7280 u10 10) u74 74),(R u57 Z2915 57),(R u57 Z2915 57)⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3876,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u85 Z1125 85),(R Z5749 u120 120),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u101 Z1901 101),(R Z6803 u4 4),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u57 Z2949 57),Z7333,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z406,(R Z4456 u120 120),Z406,Z406⟩,⟨(R u57 (R u27 Z1269 27) 57),Z6041,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R Z2354 u38 38),(R (R Z6915 u10 10) u74 74),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3187,Z7483,Z3187,Z3187⟩⟩,⟨⟨Z713,(R (R Z4797 u8 8) u72 72),Z713,Z713⟩,⟨Z1501,Z6312,Z1501,Z1501⟩,⟨Z2593,Z7033,Z2593,Z2593⟩,⟨Z3375,Z7738,Z3375,Z3375⟩⟩,⟨⟨Z929,Z5091,Z929,Z929⟩,⟨Z1606,(R Z6717 u4 4),Z1606,Z1606⟩,⟨(R Z2776 u38 38),(R (R Z7200 u10 10) u74 74),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3666⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z3992 u8 8) u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1141,(R Z5858 u120 120),Z1141,Z1141⟩,⟨(R u44 Z2118 44),(R Z6839 u4 4),(R u44 Z2118 44),(R u44 Z2118 44)⟩,⟨(R u121 Z2982 121),Z7383,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z560,(R Z4633 u120 120),Z560,Z560⟩,⟨(R u27 Z1371 27),Z6100,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u112 Z2409 112),Z6943,(R u112 Z2409 112),(R u112 Z2409 112)⟩,⟨Z3209,Z7526,Z3209,Z3209⟩⟩,⟨⟨Z752,(R (R Z4851 u8 8) u72 72),Z752,Z752⟩,⟨Z1521,Z6382,Z1521,Z1521⟩,⟨Z2647,Z7058,Z2647,Z2647⟩,⟨Z3472,Z7783,Z3472,Z3472⟩⟩,⟨⟨Z989,Z5184,Z989,Z989⟩,⟨Z1647,(R Z6739 u4 4),Z1647,Z1647⟩,⟨Z2817,(R (R Z7233 u10 10) u74 74),Z2817,Z2817⟩,Z3752⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4104,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u85 Z1189 85),(R Z5960 u4 4),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R Z2219 u108 108),(R Z6873 u4 4),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R Z3099 u108 108),Z7409,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z645,Z4732,Z645,Z645⟩,⟨(R u91 Z1393 91),(R (R Z6193 u10 10) u74 74),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u57 Z2493 57),Z6977,(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3266,Z7563,Z3266,Z3266⟩⟩,⟨⟨Z789,(R (R Z4895 u8 8) u72 72),Z789,Z789⟩,⟨Z1539,Z6517,Z1539,Z1539⟩,⟨(R u100 Z2676 100),Z7132,(R u100 Z2676 100),(R u100 Z2676 100)⟩,⟨Z3568,Z7843,Z3568,Z3568⟩⟩,⟨⟨Z1033,(R Z5404 u120 120),Z1033,Z1033⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R (R Z6760 u4 4) u10 10) u74 74),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2861,(R (R Z7253 u10 10) u74 74),Z2861,Z2861⟩,Z3799⟩⟩,⟨⟨⟨(R Z272 u38 38),Z4255,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R Z1224 u8 8),(R Z6006 u4 4),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u101 Z2307 101),Z6895,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z3144 121),Z7449,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z675,(R (R (R Z4764 u8 8) u72 72) u120 120),Z675,Z675⟩,⟨(R u91 Z1425 91),Z6249,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2573,Z7000,Z2573,Z2573⟩,⟨(R u112 Z3296 112),Z7675,(R u112 Z3296 112),(R u112 Z3296 112)⟩⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z5048,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u27 Z1559 27),Z6657,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u101 Z2732 101),(R (R Z7179 u10 10) u74 74),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3620⟩,⟨⟨(R u85 (R Z1093 u69 69) 85),(R Z5503 u120 120),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨Z1811,(R Z6781 u4 4),Z1811,Z1811⟩,⟨(R u121 Z2931 121),(R (R Z7284 u10 10) u74 74),(R u121 Z2931 121),(R u121 Z2931 121)⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3883,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u85 Z1129 85),(R Z5807 u120 120),(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u37 Z1971 37),(R Z6820 u4 4),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u57 Z2953 57),Z7339,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z455 u74 74),Z4472,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6060,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u112 Z2359 112),Z6921,(R u112 Z2359 112),(R u112 Z2359 112)⟩,⟨Z3194,Z7503,Z3194,Z3194⟩⟩,⟨⟨(R Z720 u74 74),(R (R Z4805 u8 8) u72 72),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1505,Z6327,Z1505,Z1505⟩,⟨Z2606,(R (R Z7038 u10 10) u74 74),Z2606,Z2606⟩,⟨Z3382,Z7756,Z3382,Z3382⟩⟩,⟨⟨Z933,Z5115,Z933,Z933⟩,⟨Z1622,(R Z6722 u4 4),Z1622,Z1622⟩,⟨Z2784,(R (R Z7205 u10 10) u74 74),Z2784,Z2784⟩,Z3699⟩⟩,⟨⟨⟨(R Z87 u74 74),(R (R Z4008 u8 8) u72 72),(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R u85 Z1175 85),(R Z5869 u120 120),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z2160,(R Z6845 u4 4),Z2160,Z2160⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7390,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R (R Z613 u74 74) u108 108),Z4684,(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨(R u91 Z1380 91),(R (R Z6104 u10 10) u74 74),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u112 Z2415 112),Z6948,(R u112 Z2415 112),(R u112 Z2415 112)⟩,⟨Z3233,Z7533,Z3233,Z3233⟩⟩,⟨⟨Z761,(R (R Z4858 u8 8) u72 72),Z761,Z761⟩,⟨Z1526,Z6398,Z1526,Z1526⟩,⟨Z2652,Z7078,Z2652,Z2652⟩,⟨Z3508,Z7787,Z3508,Z3508⟩⟩,⟨⟨Z1011,Z5202,Z1011,Z1011⟩,⟨Z1652,(R Z6745 u4 4),Z1652,Z1652⟩,⟨Z2830,(R (R Z7237 u10 10) u74 74),Z2830,Z2830⟩,Z3757⟩⟩,⟨⟨⟨Z175,Z4156,Z175,Z175⟩,⟨Z1199,(R Z5965 u4 4),Z1199,Z1199⟩,⟨(R u44 Z2227 44),(R Z6877 u4 4),(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R Z3103 u108 108),Z7428,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z654,(R (R Z4742 u8 8) u72 72),Z654,Z654⟩,⟨(R u27 Z1397 27),(R (R Z6197 u10 10) u74 74),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u121 Z2525 121),Z6981,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3273,Z7643,Z3273,Z3273⟩⟩,⟨⟨(R u112 Z807 112),(R (R Z4901 u8 8) u72 72),(R u112 Z807 112),(R u112 Z807 112)⟩,⟨Z1543,Z6552,Z1543,Z1543⟩,⟨(R u100 Z2687 100),Z7158,(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3579,Z7850,Z3579,Z3579⟩⟩,⟨⟨Z1039,Z5409,Z1039,Z1039⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z6764 u4 4),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2868,(R (R Z7259 u10 10) u74 74),Z2868,Z2868⟩,Z3814⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),(R Z4300 u120 120),(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨Z1228,(R Z6012 u4 4),Z1228,Z1228⟩,⟨(R u101 Z2316 101),Z6900,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3158,Z7455,Z3158,Z3158⟩⟩,⟨⟨Z685,(R (R Z4773 u8 8) u72 72),Z685,Z685⟩,⟨(R u91 Z1429 91),Z6277,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2579,Z7006,Z2579,Z2579⟩,⟨Z3303,Z7682,Z3303,Z3303⟩⟩,⟨⟨Z898,Z5065,Z898,Z898⟩,⟨(R u27 Z1571 27),Z6676,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u101 Z2740 101),(R (R Z7185 u10 10) u74 74),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3637⟩,⟨⟨Z1107,Z5587,Z1107,Z1107⟩,⟨(R u104 (R u100 Z1850 100) 104),(R Z6787 u4 4),(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨(R u121 Z2935 121),(R (R Z7288 u10 10) u74 74),(R u121 Z2935 121),(R u121 Z2935 121)⟩,Z3840⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29492 ok29492)
