import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s40872 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8523849849) (lf 107762474844186) (lf 57349)) (node (lf 15235080355) (lf 963877533244899358) (lf 15235080355) (lf 15235080355)) (node (lf 1630279) (lf 7896161310237346398232) (lf 1630279) (lf 1630279)) (node (lf 107598678076773038304280612) (lf 8486511179185817124916) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 13490135177) (lf 3277089) (lf 129757271130206) (lf 13490135177)) (node (lf 7181033517) (lf 1026919680415924276) (lf 7181033517) (lf 7181033517)) (node (lf 16040845519) (lf 9150422815860589019164) (lf 16040845519) (lf 16040845519)) (node (lf 136904835915977) (lf 1117015866312949856) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 101715631349897) (lf 3227993) (lf 122056797306916) (lf 101715631349897)) (node (lf 4362543145) (lf 1117009268907638868) (lf 4362543145) (lf 4362543145)) (node (lf 8120868889) (lf 8265105202209998159902) (lf 8120868889) (lf 8120868889)) (node (lf 110621361578709332567834702) (lf 120955406614536) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 18144022421519) (lf 864774700667502616) (lf 8707908158857985982556) (lf 18144022421519)) (node (lf 139101174472885) (lf 6346391613663047041048) (lf 139101174472885) (lf 139101174472885)) (node (lf 140202833862815) (lf 9150395803058917769260) (lf 140202833862815) (lf 140202833862815)) (node (lf 16980549845) (lf 129751768203276) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 1204359) (lf 8121098337) (lf 129753110380576) (lf 1204359)) (node (lf 99517413531813) (lf 109964250382376) (lf 99517413531813) (lf 99517413531813)) (node (lf 114912455614661) (lf 9150611964845915668504) (lf 114912455614661) (lf 114912455614661)) (node (lf 134706081079493) (lf 9298023806540972556346) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 1216014783430647814) (lf 3375413) (lf 108861986488346) (lf 1216014783430647814)) (node (lf 59927477723149) (lf 1080971125435793466) (lf 59927477723149) (lf 59927477723149)) (node (lf 15101206729) (lf 1144024266984898588) (lf 15101206729) (lf 15101206729)) (node (lf 9150666052578913616040) (lf 8265105231896812109908) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 10404369013426366930962) (lf 3375461) (lf 129755526299716) (lf 10404369013426366930962)) (node (lf 16711622809) (lf 1080987063388209219) (lf 16711622809) (lf 16711622809)) (node (lf 14832853147) (lf 9150368779262130241576) (lf 14832853147) (lf 14832853147)) (node (lf 8855513644349823500462) (lf 129751499767816) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 122608365609119) (lf 1135014318682636312) (lf 122608365609119) (lf 122608365609119)) (node (lf 4362592303) (lf 7895963151853741735960) (lf 4362592303) (lf 4362592303)) (node (lf 6510338141) (lf 8265096202707324796972) (lf 6510338141) (lf 6510338141)) (node (lf 8389615707) (lf 87970459942926) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 4630814725) (lf 3211529) (lf 1802332) (lf 4630814725)) (node (lf 3154452519) (lf 109962706640940) (lf 3154452519) (lf 3154452519)) (node (lf 745551) (lf 7822176177757792567324) (lf 745551) (lf 745551)) (node (lf 13208364209916567142438) (lf 9298239979323086733370) (lf 13208364209916567142438) (lf 13208364209916567142438))) (node (node (lf 14027071625) (lf 3473723) (lf 8560289133987883630618) (lf 14027071625)) (node (lf 131404458745999) (lf 1080971125838446656) (lf 131404458745999) (lf 131404458745999)) (node (lf 1744981) (lf 9150611967044938924060) (lf 1744981) (lf 1744981)) (node (lf 68726792478765) (lf 9150612004428334268512) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 18143888236557) (lf 3162479) (lf 130856648556636) (lf 18143888236557)) (node (lf 137451705688218) (lf 1144039662764933220) (lf 137451705688218) (lf 137451705688218)) (node (lf 12839492374438441861148) (lf 1008916278968844328) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 132507192107217) (lf 103363488743436) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 35736342749209) (lf 109961632899100) (lf 35736342749209) (lf 35736342749209)) (node (lf 17114325151) (lf 9297942723055982067736) (lf 17114325151) (lf 17114325151)) (node (lf 6510223393) (lf 8264979110216524578862) (lf 6510223393) (lf 6510223393)) (node (lf 68727732019261) (lf 87970459942926) (lf 68727732019261) (lf 68727732019261)))) (node (node (node (lf 11208302727) (lf 3391763) (lf 122058944790596) (lf 11208302727)) (node (lf 10920940896786378440740) (lf 1008901983371526190) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 6376005711) (lf 8264925057125391384604) (lf 6376005711) (lf 6376005711)) (node (lf 57731273498665) (lf 9150666030031676768320) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 10268893331) (lf 3260743) (lf 8560136014899087638560) (lf 10268893331)) (node (lf 134153036562613) (lf 131954818703472) (lf 134153036562613) (lf 134153036562613)) (node (lf 122609976631447) (lf 6862999530218191224862) (lf 122609976631447) (lf 122609976631447)) (node (lf 132507057823917) (lf 9372063014101892137072) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 103914386186381) (lf 3416479) (lf 8560289157077627813956) (lf 103914386186381)) (node (lf 68723839311917) (lf 1144052853146370172) (lf 68723839311917) (lf 68723839311917)) (node (lf 1135028616763703452) (lf 9298167911833444024360) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 1859795) (lf 6936696424625011425292) (lf 1859795) (lf 1859795))) (node (node (lf 10805813401) (lf 1135014318951071772) (lf 10805813401) (lf 10805813401)) (node (lf 1614019) (lf 8486340027006813945880) (lf 1614019) (lf 1614019)) (node (lf 15772475619) (lf 8264979113515059462196) (lf 15772475619) (lf 15772475619)) (node (lf 1139548160517701820) (lf 8117450176030667472910) (lf 1139548160517701820) (lf 1139548160517701820))))) (node (node (node (node (lf 155655) (lf 8523817073) (lf 122056126218266) (lf 155655)) (node (lf 29140078370853) (lf 1026927928028200990) (lf 29140078370853) (lf 29140078370853)) (node (lf 118211393167559) (lf 9298113859841822457880) (lf 118211393167559) (lf 118211393167559)) (node (lf 130307766132963) (lf 9150611980239078457396) (lf 130307766132963) (lf 130307766132963))) (node (node (lf 1171595) (lf 3309861) (lf 130857722298476) (lf 1171595)) (node (lf 1342130966965354530) (lf 1116991672963498036) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 1712209) (lf 7822284264148849655836) (lf 1712209) (lf 1712209)) (node (lf 132506789388457) (lf 1080989268317175908) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 101165338640520) (lf 3195229) (lf 7305757420083579682852) (lf 101165338640520)) (node (lf 8120639529) (lf 1008923973604081750) (lf 8120639529) (lf 8120639529)) (node (lf 1549304248956272664) (lf 8855446048566051340318) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 140203907735787) (lf 130851011411976) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 52228882882575) (lf 954870333587488792) (lf 52228882882575) (lf 52228882882575)) (node (lf 103915996946589) (lf 7084261376612771282968) (lf 103915996946589) (lf 103915996946589)) (node (lf 140202699579599) (lf 8855274919476792344620) (lf 140202699579599) (lf 140202699579599)) (node (lf 16443416757) (lf 8560136003903971360780) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 1335435) (lf 14167666970339759226976) (lf 107763145932836) (lf 1335435)) (node (lf 125905424130181) (lf 1008913530189774888) (lf 125905424130181) (lf 125905424130181)) (node (lf 114912455614601) (lf 9298194924635115274264) (lf 114912455614601) (lf 114912455614601)) (node (lf 9003074085041039229124) (lf 1135017069743407162) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 11745353871) (lf 3506485) (lf 127553684439066) (lf 11745353871)) (node (lf 130304812884109) (lf 1135014320964337722) (lf 130304812884109) (lf 130304812884109)) (node (lf 5839167571) (lf 8265105201110486532124) (lf 5839167571) (lf 5839167571)) (node (lf 7449960547) (lf 9298167936022699835476) (lf 7449960547) (lf 7449960547))) (node (node (lf 120407194837147) (lf 3359079) (lf 122059079008326) (lf 120407194837147)) (node (lf 4094124059) (lf 1135030260728823904) (lf 4094124059) (lf 4094124059)) (node (lf 14698569883) (lf 8855247895680004816936) (lf 14698569883) (lf 14698569883)) (node (lf 1974385) (lf 8117504215927661133832) (lf 1974385) (lf 1974385))) (node (node (lf 122606218043535) (lf 878288799225069596) (lf 122606218043535) (lf 122606218043535)) (node (lf 8523341883) (lf 8855193843688383250456) (lf 8523341883) (lf 8523341883)) (node (lf 6510338081) (lf 9150593961442522431532) (lf 6510338081) (lf 6510338081)) (node (lf 17114833147) (lf 107761669537806) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 11074117765) (lf 3195149) (lf 1949806) (lf 11074117765)) (node (lf 11745435815) (lf 1008913530458210348) (lf 11745435815) (lf 11745435815)) (node (lf 1695939) (lf 8855193845887406506012) (lf 1695939) (lf 1695939)) (node (lf 131407277777063) (lf 1117002671636545600) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 114359947870344) (lf 3408193) (lf 103364830920736) (lf 114359947870344)) (node (lf 130854635823246) (lf 1135014321366990912) (lf 130854635823246) (lf 130854635823246)) (node (lf 121510330785989) (lf 9150666010240467468316) (lf 121510330785989) (lf 121510330785989)) (node (lf 13429788193594314408036) (lf 9298240000213807661152) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 51129237069837) (lf 3342703) (lf 129757942218856) (lf 51129237069837)) (node (lf 35738222026781) (lf 1135033563021803622) (lf 35738222026781) (lf 35738222026781)) (node (lf 139103322218715) (lf 1117002670025932840) (lf 139103322218715) (lf 139103322218715)) (node (lf 1085498367919587536) (lf 120955675049996) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 53328528777241) (lf 963856091493089308) (lf 53328528777241) (lf 53328528777241)) (node (lf 11806208975238779568160) (lf 8264952076524132401176) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 123709890896033) (lf 954873083842953262) (lf 123709890896033) (lf 123709890896033)) (node (lf 68726792364093) (lf 7674584203072756809742) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 13355835527) (lf 3162395) (lf 114362497499206) (lf 13355835527)) (node (lf 128104447402149) (lf 1035935128356700206) (lf 128104447402149) (lf 128104447402149)) (node (lf 7449731143) (lf 900818891990007836) (lf 7449731143) (lf 7449731143)) (node (lf 66528037642341) (lf 9372062987713613070400) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 10671546515) (lf 3195211) (lf 8707745996286051516448) (lf 10671546515)) (node (lf 1564857) (lf 138551888470140) (lf 1564857) (lf 1564857)) (node (lf 122060220809366) (lf 8486313008707584557086) (lf 122060220809366) (lf 122060220809366)) (node (lf 1080994218402152620) (lf 76974940848136) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 121506840682637) (lf 3408255) (lf 8117504250012521594950) (lf 121506840682637)) (node (lf 68723570810909) (lf 6346382606463792283672) (lf 68723570810909) (lf 68723570810909)) (node (lf 52232909938719) (lf 9150611973642008690728) (lf 52232909938719) (lf 52232909938719)) (node (lf 8121131061) (lf 8707583855704349605900) (lf 8121131061) (lf 8121131061))) (node (node (lf 15100813469) (lf 878296495940796446) (lf 15100813469) (lf 15100813469)) (node (lf 1613893) (lf 900825488791437336) (lf 1613893) (lf 1613893)) (node (lf 1876069) (lf 7822284277342989189172) (lf 1876069) (lf 1876069)) (node (lf 8523735135) (lf 8191246159524894654478) (lf 8523735135) (lf 8523735135))))) (node (node (node (node (lf 548883) (lf 8523751489) (lf 90170691190816) (lf 548883)) (node (lf 88253503491431971867082756) (lf 1116979578335592478) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 127007083520135) (lf 9298122867041077215256) (lf 127007083520135) (lf 127007083520135)) (node (lf 130307497681061) (lf 9298239976024551850036) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 147337511018500) (lf 3457321) (lf 7674566195271317061658) (lf 147337511018500)) (node (lf 3020201997) (lf 864793392365174842) (lf 3020201997) (lf 3020201997)) (node (lf 1513271053890756686) (lf 9150449837458353291292) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 136905372803273) (lf 1117019164847833190) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 17044376608787) (lf 3342685) (lf 8707863092075386617892) (lf 17044376608787)) (node (lf 12416622761) (lf 1117010368419266646) (lf 12416622761) (lf 12416622761)) (node (lf 6241869851) (lf 9150620975343705309214) (lf 6241869851) (lf 6241869851)) (node (lf 140203907735759) (lf 90169080578056) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 88521357615255) (lf 1026904287253135384) (lf 88521357615255) (lf 88521357615255)) (node (lf 7084401006900703232156) (lf 8486213926217247342616) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 8265145767599913156766) (lf 8265006130714777223212) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 136905641238713) (lf 8191291194421656813580) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 1597603) (lf 3195139) (lf 122056797306916) (lf 1597603)) (node (lf 125906229436549) (lf 1116999921246863400) (lf 125906229436549) (lf 125906229436549)) (node (lf 128106595131529) (lf 9298275989428408090648) (lf 128106595131529) (lf 128106595131529)) (node (lf 9003074083391570215076) (lf 9150548933142830039098) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 10805698701) (lf 3424567) (lf 8117414153830718210074) (lf 10805698701)) (node (lf 129754989961356) (lf 954870336271843392) (lf 129754989961356) (lf 129754989961356)) (node (lf 102157552558725185994768402) (lf 8412724189696705167388) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 15906726115) (lf 9298276022413756923988) (lf 15906726115) (lf 15906726115))) (node (node (lf 120409073901723) (lf 3539303) (lf 120960238452816) (lf 120409073901723)) (node (lf 105016045559963) (lf 1035953271707844708) (lf 105016045559963) (lf 105016045559963)) (node (lf 53332555816989) (lf 8486340035802906968104) (lf 53332555816989) (lf 53332555816989)) (node (lf 7584211049) (lf 6051171644292049518604) (lf 7584211049) (lf 7584211049))) (node (node (lf 8191210140627843104918) (lf 783712106397941788) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12953575599) (lf 7822194189957278826520) (lf 12953575599) (lf 12953575599)) (node (lf 794717) (lf 9150666019036560490540) (lf 794717) (lf 794717)) (node (lf 17114816747) (lf 127552879132686) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 1105927) (lf 3326221) (lf 120958896275516) (lf 1105927)) (node (lf 11745419399) (lf 1116999921515298860) (lf 11745419399) (lf 11745419399)) (node (lf 1794243) (lf 6862963500321660567580) (lf 1794243) (lf 1794243)) (node (lf 1071984270166999238) (lf 9298113881832055013440) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 10403111059) (lf 3195205) (lf 120957017227296) (lf 10403111059)) (node (lf 1387172460931514421) (lf 117661167083606) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 134155184283858) (lf 9372062967922403770396) (lf 134155184283858) (lf 134155184283858)) (node (lf 13429788193594314358828) (lf 9372081019704308629600) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 51131384602653) (lf 3473779) (lf 8560181066288524214332) (lf 51131384602653)) (node (lf 68723570860085) (lf 1135039056821846128) (lf 68723570860085) (lf 68723570860085)) (node (lf 139103053766813) (lf 8265096200508301541416) (lf 139103053766813) (lf 139103053766813)) (node (lf 958563) (lf 5903651734897633214476) (lf 958563) (lf 958563))) (node (node (lf 10805829789) (lf 1026906486276390940) (lf 10805829789) (lf 10805829789)) (node (lf 106115624304824) (lf 9150395792063801491480) (lf 106115624304824) (lf 106115624304824)) (node (lf 1013431976714698912) (lf 8855446057362144362542) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 139105067049149) (lf 108861181181966) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 9740061028098481635332) (lf 3293467) (lf 120960238452816) (lf 9740061028098481635332)) (node (lf 128105521160329) (lf 1135002772938129454) (lf 128105521160329) (lf 128105521160329)) (node (lf 7449731087) (lf 8855247889082935050268) (lf 7449731087) (lf 7449731087)) (node (lf 13282196226605860044900) (lf 1117009269243183188) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 14429642887) (lf 3178833) (lf 8560280130087163756576) (lf 14429642887)) (node (lf 1564823) (lf 1008922874092453972) (lf 1564823) (lf 1564823)) (node (lf 6510272597) (lf 7822257243650597011486) (lf 6510272597) (lf 6510272597)) (node (lf 1957999) (lf 78074452492296) (lf 1957999) (lf 1957999))) (node (node (lf 990879889489084556) (lf 711652313336627224) (lf 8781641079862801956934) (lf 990879889489084556)) (node (lf 106115557187741) (lf 900805697581842456) (lf 106115557187741) (lf 106115557187741)) (node (lf 105785658228184424664121374) (lf 9298275998224501112872) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 7852564565) (lf 8781388846397831544844) (lf 7852564565) (lf 7852564565))) (node (node (lf 123708011454617) (lf 837756401438113822) (lf 123708011454617) (lf 123708011454617)) (node (lf 11953940565910645915652) (lf 9371810764144247308312) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 59930162520101) (lf 8855301945472603127860) (lf 59930162520101) (lf 59930162520101)) (node (lf 140204578824415) (lf 8707854072781503954958) (lf 140204578824415) (lf 140204578824415))))) (node (node (node (node (lf 1204357) (lf 8389599297) (lf 114359947362336) (lf 1204357)) (node (lf 125905424130211) (lf 1144021518340046878) (lf 125905424130211) (lf 125905424130211)) (node (lf 7896134315035445444742) (lf 9150593950447406153752) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 130307766132901) (lf 7896071256936496496698) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 11611119757) (lf 3309867) (lf 7231862351899992031258) (lf 11611119757)) (node (lf 7315234829) (lf 1008908580441292858) (lf 7315234829) (lf 7315234829)) (node (lf 132506252353743) (lf 1026930676673052700) (lf 132506252353743) (lf 132506252353743)) (node (lf 9150666052579048063176) (lf 1144046260170244208) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 50031738724379) (lf 3277151) (lf 114362363281476) (lf 50031738724379)) (node (lf 12953526425) (lf 1026943869671735392) (lf 12953526425) (lf 12953526425)) (node (lf 104576584825608357357961242) (lf 8855211866882985787432) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 140203773452463) (lf 114358336749576) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 88521357582479) (lf 1080971123154092056) (lf 88521357582479) (lf 88521357582479)) (node (lf 9298010295745849426076) (lf 6641584554839210524696) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 9371950412022486253726) (lf 1008916279237279788) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 136905574121656) (lf 8560289126291302236172) (lf 136905574121656) (lf 136905574121656)))) (node (node (node (lf 2483101701) (lf 3514795) (lf 1540156) (lf 2483101701)) (node (lf 8412526037914533249156) (lf 878300894926897196) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8560226109437932765320) (lf 9150296715071022415900) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 61029808365639) (lf 9150593969139103825978) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 14027071631) (lf 3326265) (lf 8191237158922709663770) (lf 14027071631)) (node (lf 61026049777679) (lf 1026926277485690944) (lf 61026049777679) (lf 61026049777679)) (node (lf 14698602707) (lf 9298167905236374257692) (lf 14698602707) (lf 14698602707)) (node (lf 1126030764565946594) (lf 8855446079352376918102) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 8043618172539944263818) (lf 3244397) (lf 130855843250256) (lf 8043618172539944263818)) (node (lf 104466222637210) (lf 1117018065000661092) (lf 104466222637210) (lf 104466222637210)) (node (lf 68725987057693) (lf 8855301938875533361192) (lf 68725987057693) (lf 68725987057693)) (node (lf 62129722695761) (lf 84671790792716) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1318945) (lf 837755301926486044) (lf 1318945) (lf 1318945)) (node (lf 12819325087) (lf 9150359763266782461976) (lf 12819325087) (lf 12819325087)) (node (lf 6510321697) (lf 9372062976718496792620) (lf 6510321697) (lf 6510321697)) (node (lf 16846119099) (lf 7231817309306648477710) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 4764803079) (lf 3260687) (lf 130854501072956) (lf 4764803079)) (node (lf 1384489) (lf 837765197531136046) (lf 1384489) (lf 1384489)) (node (lf 1925259) (lf 8855211860285916020764) (lf 1925259) (lf 1925259)) (node (lf 1071983720075411622) (lf 8855446067257749012544) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1237015) (lf 3342661) (lf 130852622024736) (lf 1237015)) (node (lf 134702591025317) (lf 125357748478052) (lf 134702591025317) (lf 134702591025317)) (node (lf 1761367) (lf 9150341752166807830558) (lf 1761367) (lf 1761367)) (node (lf 139104127639781) (lf 9298276031209849946212) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 10478164998020239958028) (lf 3449251) (lf 8117504248913009967172) (lf 10478164998020239958028)) (node (lf 35738221977645) (lf 1135043454868357240) (lf 35738221977645) (lf 35738221977645)) (node (lf 139103053717661) (lf 8412724196293774934056) (lf 139103053717661) (lf 139103053717661)) (node (lf 2007267) (lf 8117261023746805940236) (lf 2007267) (lf 2007267))) (node (node (lf 123705863954585) (lf 1080949681804935196) (lf 123705863954585) (lf 123705863954585)) (node (lf 106115490054304) (lf 7822257240352062128152) (lf 106115490054304) (lf 106115490054304)) (node (lf 7181492323) (lf 9150666020136072118318) (lf 7181492323) (lf 7181492323)) (node (lf 139104127525053) (lf 127552879132686) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 1188972293469052932) (lf 3359007) (lf 127558113624156) (lf 1188972293469052932)) (node (lf 1044936279962468488) (lf 878307492533633076) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 14027448463) (lf 7084387479601361141788) (lf 14027448463) (lf 14027448463)) (node (lf 128108608659625) (lf 1117010368754810966) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 31338296188937) (lf 3293521) (lf 107763145932836) (lf 31338296188937)) (node (lf 4362543157) (lf 1035944475614822484) (lf 4362543157) (lf 4362543157)) (node (lf 6510272537) (lf 9150422816960100646942) (lf 6510272537) (lf 6510272537)) (node (lf 62129856897071) (lf 103363220307976) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 990895282853224588) (lf 810731505138958360) (lf 8781641085360360095824) (lf 990895282853224588)) (node (lf 139100906021037) (lf 8486204919017992585240) (lf 139100906021037) (lf 139100906021037)) (node (lf 140202833862871) (lf 6862999537914772619308) (lf 140202833862871) (lf 140202833862871)) (node (lf 16712114405) (lf 114358605185036) (lf 16712114405) (lf 16712114405))) (node (node (lf 303139) (lf 109961767116830) (lf 303139) (lf 303139)) (node (lf 954873085387358340) (lf 1080973871933161496) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 64328477483045) (lf 1008916279774150708) (lf 64328477483045) (lf 64328477483045)) (node (lf 140204511707326) (lf 87971265249306) (lf 140204511707326) (lf 140204511707326)))))) (node (node (node (node (node (lf 155653) (lf 8523849841) (lf 108861986488346) (lf 155653)) (node (lf 124255955353763) (lf 1008893187278503966) (lf 124255955353763) (lf 124255955353763)) (node (lf 12027736550504854511682) (lf 8265096191712208519192) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 107598382910851810972958756) (lf 8855446060660679245876) (lf 107598382910851810972958756) (lf 107598382910851810972958756))) (node (node (lf 13490266249) (lf 3326241) (lf 130856782774366) (lf 13490266249)) (node (lf 1342104577880981538) (lf 1026927929504596020) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 14966972559) (lf 9297996768450533867548) (lf 14966972559) (lf 14966972559)) (node (lf 136904835915945) (lf 1135030264822464608) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 828750302635278472) (lf 3277145) (lf 129753378816036) (lf 828750302635278472)) (node (lf 4362543129) (lf 1135023663659057236) (lf 4362543129) (lf 4362543129)) (node (lf 8120967193) (lf 9298122870339612098590) (lf 8120967193) (lf 8120967193)) (node (lf 110620845065368920025317422) (lf 122054918258696) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 34636831121423) (lf 878307490654584856) (lf 8707908159957497610334) (lf 34636831121423)) (node (lf 106115557073053) (lf 6420178589958019465240) (lf 106115557073053) (lf 106115557073053)) (node (lf 140202699612375) (lf 9297969755648862617644) (lf 140202699612375) (lf 140202699612375)) (node (lf 16980549813) (lf 130851279847436) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 1335431) (lf 8121098305) (lf 130852622024736) (lf 1335431)) (node (lf 95119098552453) (lf 954855489308098600) (lf 95119098552453) (lf 95119098552453)) (node (lf 128106595147973) (lf 9298185917435860516888) (lf 128106595147973) (lf 128106595147973)) (node (lf 134706081079461) (lf 9371810782835944980538) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 1216014783430770703) (lf 3391797) (lf 114359544709146) (lf 1216014783430770703)) (node (lf 103915460010125) (lf 1116994971498381370) (lf 103915460010125) (lf 103915460010125)) (node (lf 16174948553) (lf 8412670146501176623132) (lf 16174948553) (lf 16174948553)) (node (lf 1925227) (lf 9150548947436481200212) (lf 1925227) (lf 1925227))) (node (node (lf 10404369013426501148690) (lf 3391845) (lf 130855037943876) (lf 10404369013426501148690)) (node (lf 9150449853405299277976) (lf 1080987068958376032) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 14967070931) (lf 8264952085320225423400) (lf 14967070931) (lf 14967070931)) (node (lf 9372026984762365821102) (lf 130851011411976) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 87421577519247) (lf 1143997877564981272) (lf 87421577519247) (lf 87421577519247)) (node (lf 4362592287) (lf 8264898033328603856920) (lf 4362592287) (lf 4362592287)) (node (lf 53332690051105) (lf 9150539918246993887276) (lf 53332690051105) (lf 53332690051105)) (node (lf 8389615675) (lf 90169483231246) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 9463472261) (lf 3227913) (lf 1818718) (lf 9463472261)) (node (lf 6912548903) (lf 109964250415148) (lf 6912548903) (lf 6912548903)) (node (lf 876623) (lf 8264898035527627112476) (lf 876623) (lf 876623)) (node (lf 131407277777123) (lf 9298276008120105762874) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 87970460827784) (lf 3506491) (lf 90170691190816) (lf 87970460827784)) (node (lf 104465350049934) (lf 1116998270033264704) (lf 104465350049934) (lf 104465350049934)) (node (lf 5704933445) (lf 9298185919634883772444) (lf 5704933445) (lf 5704933445)) (node (lf 68727060930661) (lf 8855473106447699329120) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 33537319477275) (lf 3211631) (lf 127558247841886) (lf 33537319477275)) (node (lf 1548349) (lf 1080990367493259366) (lf 1548349) (lf 1548349)) (node (lf 12839492372788973043740) (lf 1026930677478359080) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 132507192074449) (lf 107761535320076) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 53328528793625) (lf 109964250284060) (lf 53328528793625) (lf 53328528793625)) (node (lf 9371810785588751483038) (lf 6862999526919656341528) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 123710025212113) (lf 8412553062806469427246) (lf 123710025212113) (lf 123710025212113)) (node (lf 8389501021) (lf 7231844330904412749838) (lf 8389501021) (lf 8389501021)))) (node (node (node (lf 13355786375) (lf 3375385) (lf 127556503011396) (lf 13355786375)) (node (lf 89464347826474012186542088) (lf 1008913530592428078) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 7449747535) (lf 9150368772665060474908) (lf 7449747535) (lf 7449747535)) (node (lf 66528037642343) (lf 9298239982621621616704) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 10671562903) (lf 3293511) (lf 7674728328156437577760) (lf 10671562903)) (node (lf 134152768102564) (lf 136352864755832) (lf 134152768102564) (lf 134152768102564)) (node (lf 118211661586583) (lf 7896017198347805163550) (lf 118211661586583) (lf 118211661586583)) (node (lf 139104396091565) (lf 9372081028500401651824) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 121506572230797) (lf 3539325) (lf 8707863109667572662340) (lf 121506572230797)) (node (lf 68723839311901) (lf 1144052856904466556) (lf 68723839311901) (lf 68723839311901)) (node (lf 1135030266232471708) (lf 9371954888128416448552) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 137455329886418) (lf 8117288045344570212364) (lf 137455329886418) (lf 137455329886418))) (node (node (lf 106113677893785) (lf 1144000076588236828) (lf 106113677893785) (lf 106113677893785)) (node (lf 1630403) (lf 8855274908481676066840) (lf 1630403) (lf 1630403)) (node (lf 15504007331) (lf 8855274923874838855732) (lf 15504007331) (lf 15504007331)) (node (lf 1139544861982818492) (lf 8191237152325639897102) (lf 1139544861982818492) (lf 1139544861982818492))))) (node (node (node (node (lf 286727) (lf 8523817057) (lf 127553684439066) (lf 286727)) (node (lf 55528357437477) (lf 1035935127282958366) (lf 55528357437477) (lf 55528357437477)) (node (lf 127007486189767) (lf 9371900836136794882072) (lf 127007486189767) (lf 127007486189767)) (node (lf 128108474425541) (lf 9371972909123995729972) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 1269899) (lf 3326245) (lf 87971265249306) (lf 1269899)) (node (lf 1342130966965370914) (lf 1116999922052169780) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 1513271053890756686) (lf 7896071240443822080028) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 136904835899593) (lf 1117018065336205412) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 828750302635278472) (lf 3244381) (lf 8707745998485074772004) (lf 828750302635278472)) (node (lf 8120639513) (lf 1008923977362178134) (lf 8120639513) (lf 8120639513)) (node (lf 1549304248956256280) (lf 9150593953745941037086) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 132507192090799) (lf 84671522357256) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 52231030431759) (lf 963877532842246168) (lf 52231030431759) (lf 52231030431759)) (node (lf 139100905971885) (lf 7822131139562495524888) (lf 139100905971885) (lf 139100905971885)) (node (lf 140202699579551) (lf 9150422824656682041388) (lf 140202699579551) (lf 140202699579551)) (node (lf 9298276040562678857908) (lf 8560172032700990390284) (lf 9298276040562678857908) (lf 9298276040562678857908)))) (node (node (node (lf 1597579) (lf 14167666970339222224960) (lf 108862657576996) (lf 1597579)) (node (lf 99517413499013) (lf 1026927928699289640) (lf 99517413499013) (lf 99517413499013)) (node (lf 128106595147913) (lf 9150666008041444212760) (lf 128106595147913) (lf 128106595147913)) (node (lf 9003074085041039229092) (lf 1144024268998164538) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 13892837519) (lf 3522869) (lf 129752707727386) (lf 13892837519)) (node (lf 103365704188044) (lf 1144021520219095098) (lf 103365704188044) (lf 103365704188044)) (node (lf 6107619411) (lf 8412679153700431380508) (lf 6107619411) (lf 6107619411)) (node (lf 8255299691) (lf 9150666041026793046100) (lf 8255299691) (lf 8255299691))) (node (node (lf 120407060603027) (lf 3408231) (lf 127556637229126) (lf 120407060603027)) (node (lf 4228341787) (lf 1135030264486920288) (lf 4228341787) (lf 4228341787)) (node (lf 16846119067) (lf 9150395800859894513704) (lf 16846119067) (lf 16846119067)) (node (lf 62129856946281) (lf 8560280116893024223240) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 122608365592719) (lf 756690508633669660) (lf 122608365592719) (lf 122608365592719)) (node (lf 4228243487) (lf 9150341748868272947224) (lf 4228243487) (lf 4228243487)) (node (lf 6510338129) (lf 9371954890327439704108) (lf 6510338129) (lf 6510338129)) (node (lf 16980599019) (lf 108861181181966) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 13221601413) (lf 3244301) (lf 107764756545596) (lf 13221601413)) (node (lf 15503532199) (lf 1026915282369413164) (lf 15503532199) (lf 15503532199)) (node (lf 1794255) (lf 9150341751067296202780) (lf 1794255) (lf 1794255)) (node (lf 128108608413863) (lf 1144024269400817728) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 114359947853960) (lf 3440961) (lf 107762877497376) (lf 114359947853960)) (node (lf 1071961176664227982) (lf 1144019867797536832) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 134705007206597) (lf 9298239962830412316700) (lf 134705007206597) (lf 134705007206597)) (node (lf 13429734148749317144620) (lf 9372026976508780085344) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 51131384569883) (lf 3482023) (lf 130857453863016) (lf 51131384569883)) (node (lf 68723839311931) (lf 1144040762276560998) (lf 68723839311931) (lf 68723839311931)) (node (lf 123709890977949) (lf 1135017068535447592) (lf 123709890977949) (lf 123709890977949)) (node (lf 132507124990160) (lf 122055186694156) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 53330676293657) (lf 963877533110681628) (lf 53330676293657) (lf 53330676293657)) (node (lf 106115691421857) (lf 8412526029114077249560) (lf 106115691421857) (lf 106115691421857)) (node (lf 123709958095056) (lf 1144024268192858158) (lf 123709958095056) (lf 123709958095056)) (node (lf 114852565098911132447113276) (lf 8191093037137563779086) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 13355901063) (lf 3195163) (lf 120959567364166) (lf 13355901063)) (node (lf 101716168319113) (lf 1080959577409585198) (lf 101716168319113) (lf 101716168319113)) (node (lf 5302181903) (lf 7896017197248293535772) (lf 5302181903) (lf 5302181903)) (node (lf 62129454227497) (lf 9372081002112122585152) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 14429642899) (lf 3260747) (lf 8117504229121800667168) (lf 14429642899)) (node (lf 1515687) (lf 139651399639166) (lf 1515687) (lf 1515687)) (node (lf 118211594469526) (lf 9150395795362336374814) (lf 118211594469526) (lf 118211594469526)) (node (lf 1135039063399415980) (lf 8190984947447971807240) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 121508719763613) (lf 3309953) (lf 8191291226307494019142) (lf 121508719763613)) (node (lf 68723570745373) (lf 6420169582758764707864) (lf 68723570745373) (lf 68723570745373)) (node (lf 69825364418591) (lf 8855473075661373751336) (lf 69825364418591) (lf 69825364418591)) (node (lf 8389566565) (lf 90169349013516) (lf 8389566565) (lf 8389566565))) (node (node (lf 123708011454621) (lf 783713205909569566) (lf 123708011454621) (lf 123708011454621)) (node (lf 1459221260487139394) (lf 8265006119719660945432) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 59930430972003) (lf 7896071253637961613364) (lf 59930430972003) (lf 59930430972003)) (node (lf 8523735103) (lf 8560181040999756775438) (lf 8523735103) (lf 8523735103))))) (node (node (node (node (lf 9518817198302440767492) (lf 8523620417) (lf 1310752) (lf 9518817198302440767492)) (node (lf 88255274378863047984037892) (lf 1116999920575774750) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 127008023109831) (lf 8412724187497681911832) (lf 127008023109831) (lf 127008023109831)) (node (lf 125909316706469) (lf 9372026952319524274228) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 147337511141389) (lf 3522857) (lf 8117288053041151606810) (lf 147337511141389)) (node (lf 7315234853) (lf 878307492936286266) (lf 7315234853) (lf 7315234853)) (node (lf 1513271053890756686) (lf 9298023790048298139676) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 136905372803241) (lf 1144040762612105318) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 32437673631771) (lf 3162463) (lf 107764756545596) (lf 32437673631771)) (node (lf 12416622745) (lf 1135024763170685014) (lf 12416622745) (lf 12416622745)) (node (lf 6376087635) (lf 9298194927933650157598) (lf 6376087635) (lf 6376087635)) (node (lf 140203907735727) (lf 8707601867903835865096) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 88521357615247) (lf 1026927927625547800) (lf 88521357615247) (lf 88521357615247)) (node (lf 9298023808194401697964) (lf 9150296712871999160344) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 9371954918371161194654) (lf 9150449846254446313516) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 16712106216) (lf 8560226075896518934540) (lf 16712106216) (lf 16712106216)))) (node (node (node (lf 7158066364012550996100) (lf 3227907) (lf 127554355527716) (lf 7158066364012550996100)) (node (lf 6641602578041397330052) (lf 1135014319756378152) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 128107132035209) (lf 7822131141761518780444) (lf 128107132035209) (lf 128107132035209)) (node (lf 9003074085041038983332) (lf 8412724206189379584058) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 14026924173) (lf 3473719) (lf 8560136011600552755226) (lf 14026924173)) (node (lf 1433647) (lf 963877535526600768) (lf 1433647) (lf 1433647)) (node (lf 14430150867) (lf 8486511165991677591580) (lf 14430150867) (lf 14430150867)) (node (lf 16846266603) (lf 9372062998708729348180) (lf 16846266603) (lf 16846266603))) (node (node (lf 120409073868947) (lf 3309929) (lf 122059750096976) (lf 120409073868947)) (node (lf 138001528627387) (lf 1080989264223535204) (lf 138001528627387) (lf 138001528627387)) (node (lf 51133398294557) (lf 9150422822457658785832) (lf 51133398294557) (lf 51133398294557)) (node (lf 62129856913489) (lf 78074720927756) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 8191210140627843104910) (lf 878297595318222876) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12953575583) (lf 8264916047727113371672) (lf 12953575583) (lf 12953575583)) (node (lf 6510321697) (lf 9298239971626505338924) (lf 6510321697) (lf 6510321697)) (node (lf 17114816731) (lf 129751902421006) (lf 17114816731) (lf 17114816731)))) (node (node (node (lf 1006706695) (lf 3162383) (lf 122058407919676) (lf 1006706695)) (node (lf 15503581351) (lf 1135001673426501676) (lf 15503581351) (lf 15503581351)) (node (lf 1925315) (lf 7084324429206577840156) (lf 1925315) (lf 1925315)) (node (lf 1071984270166999206) (lf 9371900858127027437632) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 14161207443) (lf 3227973) (lf 122056528871456) (lf 14161207443)) (node (lf 1387172460663054372) (lf 117661167542358) (lf 1387172460663054372) (lf 1387172460663054372)) (node (lf 134154714497220) (lf 9372080982320913285148) (lf 134154714497220) (lf 134154714497220)) (node (lf 132507057873125) (lf 8855473108646722584676) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 51131384569869) (lf 3506547) (lf 8781541995173441486908) (lf 51131384569869)) (node (lf 33539064438813) (lf 1135039060579942512) (lf 33539064438813) (lf 33539064438813)) (node (lf 139103322218709) (lf 9150539916047970631720) (lf 139103322218709) (lf 139103322218709)) (node (lf 1007715) (lf 84671790792716) (lf 1007715) (lf 1007715))) (node (node (lf 123705863954589) (lf 1026927927893983260) (lf 123705863954589) (lf 123705863954589)) (node (lf 869299194305118368) (lf 9297969744653746339864) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 123709957996704) (lf 8486529190285791756334) (lf 123709957996704) (lf 123709957996704)) (node (lf 139104664527069) (lf 114358739402766) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 1188963496369373188) (lf 3375389) (lf 127557308317776) (lf 1188963496369373188)) (node (lf 828755251310133384) (lf 1135014320159031342) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 14027448519) (lf 9150395794262824747036) (lf 14027448519) (lf 14027448519)) (node (lf 132506789404901) (lf 1144030867007455316) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 7895918115861830975622) (lf 3211601) (lf 8707854082677108604960) (lf 7895918115861830975622)) (node (lf 1368215) (lf 1008922877850550356) (lf 1368215) (lf 1368215)) (node (lf 8120885333) (lf 8264979101420431556638) (lf 8120885333) (lf 8120885333)) (node (lf 62129856929895) (lf 84671522357256) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 990895282853224602) (lf 878288798956634136) (lf 8560289158177139441734) (lf 990895282853224602)) (node (lf 139101174472891) (lf 7822122132363240767512) (lf 139101174472891) (lf 139101174472891)) (node (lf 105785658228184424395685918) (lf 9372080988917983051816) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 7852564533) (lf 103363488743436) (lf 7852564533) (lf 7852564533))) (node (node (lf 15101075617) (lf 878304192522305566) (lf 15101075617) (lf 15101075617)) (node (lf 125908377215173) (lf 954873082366558232) (lf 125908377215173) (lf 125908377215173)) (node (lf 64328745951333) (lf 9150449850652492824628) (lf 64328745951333) (lf 64328745951333)) (node (lf 140204578824383) (lf 8781650056275731136526) (lf 140204578824383) (lf 140204578824383))))) (node (node (node (node (lf 1335429) (lf 8389533793) (lf 120957017227296) (lf 1335429)) (node (lf 99517413499043) (lf 878296496611885096) (lf 99517413499043) (lf 99517413499043)) (node (lf 8486430125394151096454) (lf 9298167903037351002136) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 134705812644037) (lf 8265006138411358617658) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 774704907278172292) (lf 3326251) (lf 7674584209669826576410) (lf 774704907278172292)) (node (lf 33538124849165) (lf 1008913531397734458) (lf 33538124849165) (lf 33538124849165)) (node (lf 15101206735) (lf 1080973872201596956) (lf 15101206735) (lf 15101206735)) (node (lf 9150666052579048063144) (lf 1135043458961997944) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 10404224882845128286226) (lf 3318163) (lf 120959433146436) (lf 10404224882845128286226)) (node (lf 16711688377) (lf 1026943873429831776) (lf 16711688377) (lf 16711688377)) (node (lf 14967087323) (lf 6641611585233067819048) (lf 14967087323) (lf 14967087323)) (node (lf 140203773255855) (lf 120955406614536) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 122606352326807) (lf 1116976279800709144) (lf 122606352326807) (lf 122606352326807)) (node (lf 9298023808193998979228) (lf 6862945483724127797272) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1843297) (lf 1080973873275338796) (lf 1843297) (lf 1843297)) (node (lf 16712007864) (lf 8781650055176219508748) (lf 16712007864) (lf 16712007864)))) (node (node (node (lf 4630585349) (lf 3547567) (lf 1605700) (lf 4630585349)) (node (lf 8412526040113556504708) (lf 837764098019508268) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1044945627757707400) (lf 6641584557038233780252) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 13208364209916567371846) (lf 9298167921729048674362) (lf 13208364209916567371846) (lf 13208364209916567371846))) (node (node (lf 10805682313) (lf 3359035) (lf 8117504225823265783834) (lf 10805682313)) (node (lf 61027123585039) (lf 1026927930309902400) (lf 61027123585039) (lf 61027123585039)) (node (lf 14430134419) (lf 9371954881531346681884) (lf 14430134419) (lf 14430134419)) (node (lf 1941613) (lf 9150593984532266614870) (lf 1941613) (lf 1941613))) (node (node (lf 8043618171440365453450) (lf 3260781) (lf 122060555403356) (lf 8043618171440365453450)) (node (lf 137451705696443) (lf 1135032459752079460) (lf 137451705696443) (lf 137451705696443)) (node (lf 68725718556701) (lf 9150449844055423057960) (lf 68725718556701) (lf 68725718556701)) (node (lf 7584194641) (lf 87970325725196) (lf 7584194641) (lf 7584194641))) (node (node (lf 18144022470681) (lf 878304192388087836) (lf 18144022470681) (lf 18144022470681)) (node (lf 17114325179) (lf 9297933715856727310360) (lf 17114325179) (lf 17114325179)) (node (lf 794705) (lf 9372080991117006307372) (lf 794705) (lf 794705)) (node (lf 9372081034554964132026) (lf 8117261024846317568014) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 4764852231) (lf 3293455) (lf 108864805060676) (lf 4764852231)) (node (lf 22542605918217) (lf 864786795295408174) (lf 22542605918217) (lf 22542605918217)) (node (lf 1053962173398139018) (lf 9150359765465805717532) (lf 1053962173398139018) (lf 1053962173398139018)) (node (lf 1908841) (lf 9150593972437638709312) (lf 1908841) (lf 1908841))) (node (node (lf 2080579607) (lf 3162439) (lf 7231970441589584003104) (lf 2080579607)) (node (lf 134702859460773) (lf 125357748936804) (lf 134702859460773) (lf 134702859460773)) (node (lf 5839151175) (lf 7895990176750040891422) (lf 5839151175) (lf 5839151175)) (node (lf 130307900350637) (lf 9150666050922397696102) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 88521223397517) (lf 3187075) (lf 8560226106682844512324) (lf 88521223397517)) (node (lf 35738221977629) (lf 1135043458626453624) (lf 35738221977629) (lf 35738221977629)) (node (lf 1135030266232520916) (lf 8486511172588747358248) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 2007251) (lf 8191048000041778364428) (lf 2007251) (lf 2007251))) (node (node (lf 12953329823) (lf 1116978478823964700) (lf 12953329823) (lf 12953329823)) (node (lf 565315) (lf 7896044216647034552344) (lf 565315) (lf 565315)) (node (lf 15504023779) (lf 7084387492795500675124) (lf 15504023779) (lf 15504023779)) (node (lf 1139548161054703836) (lf 129751902421006) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 10268778631) (lf 3440927) (lf 129757136912476) (lf 10268778631)) (node (lf 1044936279962452104) (lf 109964250480692) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 14966972615) (lf 900822190524940316) (lf 14966972615) (lf 14966972615)) (node (lf 136905372803303) (lf 1144031966519083094) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 2214797321) (lf 3342673) (lf 108862657576996) (lf 2214797321)) (node (lf 3825639465) (lf 1080980468130512980) (lf 3825639465) (lf 3825639465)) (node (lf 8120885273) (lf 8265006123018195828766) (lf 8120885273) (lf 8120885273)) (node (lf 69826438324327) (lf 107761266884616) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1302559) (lf 878300893584719896) (lf 8560289163674697580624) (lf 1302559)) (node (lf 139100906021021) (lf 9150287705672744402968) (lf 139100906021021) (lf 139100906021021)) (node (lf 123710025162911) (lf 7084360466799689891884) (lf 123710025162911) (lf 123710025162911)) (node (lf 16712114389) (lf 120955675049996) (lf 16712114389) (lf 16712114389))) (node (node (lf 319523) (lf 109964250300446) (lf 319523) (lf 319523)) (node (lf 1026930679425286276) (lf 1117002668952191000) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 57731139018789) (lf 1080973873812209716) (lf 57731139018789) (lf 57731139018789)) (node (lf 140204511576254) (lf 90170288537626) (lf 140204511576254) (lf 140204511576254)))))) (node (node (node (node (node (lf 286725) (lf 8523849825) (lf 114359544709146) (lf 286725)) (node (lf 1351717) (lf 1008913529518686238) (lf 1351717) (lf 1351717)) (node (lf 12027664488512300269574) (lf 8855392002071987912728) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 107598678058756990325784612) (lf 9150593965840568942644) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 7379454317793297612932) (lf 3195173) (lf 129757942218856) (lf 7379454317793297612932)) (node (lf 1342130966160048162) (lf 1035935128759353396) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 16040714383) (lf 9371783744745506291740) (lf 16040714383) (lf 16040714383)) (node (lf 136905372803301) (lf 1144037464077221984) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 87971199107208) (lf 3490139) (lf 130852890460196) (lf 87971199107208)) (node (lf 8120705081) (lf 1135023667417153620) (lf 8120705081) (lf 8120705081)) (node (lf 1549291054145634328) (lf 8412724190796216795166) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 110621361578709332567638062) (lf 127552476479496) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 52229017165839) (lf 109964250251288) (lf 8781713150650979549278) (lf 52229017165839)) (node (lf 139101174472877) (lf 6641539518842936737816) (lf 139101174472877) (lf 139101174472877)) (node (lf 122610245099679) (lf 7084387488397454164012) (lf 122610245099679) (lf 122610245099679)) (node (lf 16443547861) (lf 7231970430594467725324) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 1597575) (lf 8120967233) (lf 1343524) (lf 1597575)) (node (lf 125905692598437) (lf 954870334661230632) (lf 125905692598437) (lf 125905692598437)) (node (lf 110514274869385) (lf 8855473066865280729112) (lf 110514274869385) (lf 110514274869385)) (node (lf 130307497435301) (lf 1008916280176803898) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 9961593105864873598982) (lf 3424565) (lf 120956614574106) (lf 9961593105864873598982)) (node (lf 130304812884133) (lf 1116999922454822970) (lf 130304812884133) (lf 130304812884133)) (node (lf 16175079633) (lf 9150539909450900865052) (lf 16175079633) (lf 16175079633)) (node (lf 7449976939) (lf 8855446078252865290324) (lf 7449976939) (lf 7449976939))) (node (node (lf 87421711769747) (lf 3457381) (lf 114362497499206) (lf 87421711769747)) (node (lf 1531963) (lf 1117015862219309152) (lf 1531963) (lf 1531963)) (node (lf 16846151899) (lf 8412526037910170271784) (lf 16846151899) (lf 16846151899)) (node (lf 9372026984762097385646) (lf 8560172030501967134728) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 105014032031887) (lf 1144021517937393688) (lf 105014032031887) (lf 105014032031887)) (node (lf 4228341807) (lf 8412471985918548705304) (lf 4228341807) (lf 4228341807)) (node (lf 6510338129) (lf 8412724198492798189612) (lf 6510338129) (lf 6510338129)) (node (lf 8523833403) (lf 1163278) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 11074084997) (lf 3326217) (lf 1900648) (lf 11074084997)) (node (lf 6912598055) (lf 954870334929666092) (lf 6912598055) (lf 6912598055)) (node (lf 876635) (lf 8412471988117571960860) (lf 876635) (lf 876635)) (node (lf 128108608643271) (lf 1008916280579457088) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 114358739894408) (lf 3350935) (lf 6936714450018637217824) (lf 114358739894408)) (node (lf 130854635823270) (lf 1116999922857476160) (lf 130854635823270) (lf 130854635823270)) (node (lf 51132995625029) (lf 9150620974244193681436) (lf 51132995625029) (lf 51132995625029)) (node (lf 62129722662957) (lf 9150621011627589025888) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 51129505521691) (lf 3285391) (lf 129757271130206) (lf 51129505521691)) (node (lf 35738222026805) (lf 1117019164512288870) (lf 35738222026805) (lf 35738222026805)) (node (lf 12839492374438441811996) (lf 1035937876733116456) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 132507057856721) (lf 108861046964236) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 53330676293663) (lf 954848892238331932) (lf 53330676293663) (lf 53330676293663)) (node (lf 1581121) (lf 7084360455804573614104) (lf 1581121) (lf 1581121)) (node (lf 123710025212065) (lf 8486340039101441851438) (lf 123710025212065) (lf 123710025212065)) (node (lf 8389500989) (lf 90169483231246) (lf 8389500989) (lf 8389500989)))) (node (node (node (lf 10134610055) (lf 3408153) (lf 129755526299716) (lf 10134610055)) (node (lf 10920940896786378440712) (lf 1026916381881040942) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 5436465167) (lf 6862999529118679597084) (lf 5436465167) (lf 5436465167)) (node (lf 62129454243881) (lf 9372026958916594040896) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 10268893319) (lf 3342663) (lf 8117450185926272122912) (lf 10268893319)) (node (lf 134153036538020) (lf 136352865214584) (lf 134153036538020) (lf 134153036538020)) (node (lf 122609976533143) (lf 8264952079822667284510) (lf 122609976533143) (lf 122609976533143)) (node (lf 139104127590573) (lf 9372081032898448162936) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 121508719730843) (lf 3359103) (lf 8781650085962545086532) (lf 121508719730843)) (node (lf 33538661785629) (lf 5829873772398985314328) (lf 33538661785629) (lf 33538661785629)) (node (lf 1826911) (lf 8486529186987256873000) (lf 1826911) (lf 1826911)) (node (lf 2007157) (lf 8191075021639542636556) (lf 2007157) (lf 2007157))) (node (node (lf 123705863938201) (lf 1144021518205829148) (lf 123705863938201) (lf 123705863938201)) (node (lf 1728707) (lf 9150422813661565763608) (lf 1728707) (lf 1728707)) (node (lf 15772442787) (lf 9150422829054728552500) (lf 15772442787) (lf 15772442787)) (node (lf 2089087) (lf 8560172033800502018062) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 548871) (lf 8523817025) (lf 129752707727386) (lf 548871)) (node (lf 55528894308389) (lf 1080950781316562974) (lf 55528894308389) (lf 55528894308389)) (node (lf 127008023060679) (lf 8265105198911463276568) (lf 127008023060679) (lf 127008023060679)) (node (lf 128108474425509) (lf 9150620987438333214772) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 1155085) (lf 3375401) (lf 6936696432321592819738) (lf 1155085)) (node (lf 1417261) (lf 1135014320561684532) (lf 1417261) (lf 1417261)) (node (lf 184724396580942) (lf 8265006121918684200988) (lf 184724396580942) (lf 184724396580942)) (node (lf 136904835899561) (lf 1144039663100477540) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 101165808427144) (lf 3277149) (lf 8117504231320823922724) (lf 101165808427144)) (node (lf 94300641436780481642561560) (lf 1026938372113596502) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 1794139) (lf 9298167906335885885470) (lf 1794139) (lf 1794139)) (node (lf 140203907735783) (lf 8191047997842755108872) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 86441664369572614550798358) (lf 1008889888743620632) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 139100905971869) (lf 8264852997332330070040) (lf 139100905971869) (lf 139100905971869)) (node (lf 140202699514015) (lf 9297996777246626889772) (lf 140202699514015) (lf 140202699514015)) (node (lf 2039929) (lf 8191246158425383026700) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1335443) (lf 14167666968140198969408) (lf 114360215797796) (lf 1335443)) (node (lf 125906229502117) (lf 1080971124227833896) (lf 125906229502117) (lf 125906229502117)) (node (lf 128107132035269) (lf 9298239960631389061144) (lf 128107132035269) (lf 128107132035269)) (node (lf 8707908163813707907236) (lf 8486457139288823463994) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 7600842271574514024582) (lf 3359031) (lf 130852219371546) (lf 7600842271574514024582)) (node (lf 129754989961380) (lf 109964048818240) (lf 129754989961380) (lf 129754989961380)) (node (lf 5839151123) (lf 8486466129995403804700) (lf 5839151123) (lf 5839151123)) (node (lf 909419) (lf 9298239993616737894484) (lf 909419) (lf 909419))) (node (node (lf 120409073885339) (lf 3424615) (lf 129755660517446) (lf 120409073885339)) (node (lf 8254873627) (lf 1144037459983581280) (lf 8254873627) (lf 8254873627)) (node (lf 9224371956933029675162) (lf 7084387486198430908456) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 7584211053) (lf 8707908112678497615880) (lf 7584211053) (lf 7584211053))) (node (node (lf 7010483411371519295630) (lf 878294296783290396) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 8523341855) (lf 7084324427007554584600) (lf 8523341855) (lf 8523341855)) (node (lf 53332689952801) (lf 8855464070661142249516) (lf 53332689952801) (lf 53332689952801)) (node (lf 16980599003) (lf 120955809267726) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 13221798021) (lf 3260685) (lf 108864268189756) (lf 13221798021)) (node (lf 11745419427) (lf 1026927928967725100) (lf 11745419427) (lf 11745419427)) (node (lf 1925327) (lf 9297915703657241051164) (lf 1925327) (lf 1925327)) (node (lf 131407143526599) (lf 8855392024062220468288) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1204243) (lf 3547567) (lf 108862389141536) (lf 1204243)) (node (lf 33538930286629) (lf 1144021520621748288) (lf 33538930286629) (lf 33538930286629)) (node (lf 1098999269653364932) (lf 9372026939125384740892) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 13429788193594314407980) (lf 9298276029010826690656) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 33537319477261) (lf 3359091) (lf 130857722298476) (lf 33537319477261)) (node (lf 33539064504365) (lf 1117024658312331376) (lf 33539064504365) (lf 33539064504365)) (node (lf 139103053766869) (lf 1144024267790204968) (lf 139103053766869) (lf 139103053766869)) (node (lf 132507124957392) (lf 127552744914956) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 10625756950164884652056) (lf 1008892087766876188) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 106115557171361) (lf 8486313005409049673752) (lf 106115557171361) (lf 106115557171361)) (node (lf 1013431976714698912) (lf 8265096203806836424750) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 139105067180253) (lf 8707601871202370748430) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 13356032135) (lf 3244315) (lf 122059079008326) (lf 13356032135)) (node (lf 128105521160357) (lf 1080971124630487086) (lf 128105521160357) (lf 128105521160357)) (node (lf 7449862223) (lf 8264952078723155656732) (lf 7449862223) (lf 7449862223)) (node (lf 66527500738601) (lf 1008922878186094676) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 10671546503) (lf 3293515) (lf 8191291205416773091360) (lf 10671546503)) (node (lf 1515671) (lf 139651400097918) (lf 1515671) (lf 1515671)) (node (lf 122060220711062) (lf 9297969747952281223198) (lf 122060220711062) (lf 122060220711062)) (node (lf 1135037413930598572) (lf 78074452492296) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 121508719730829) (lf 702645114081869848) (lf 8191345269503022563398) (lf 121508719730829)) (node (lf 106115557187765) (lf 6641530511643681980440) (lf 106115557187765) (lf 106115557187765)) (node (lf 105785658228184424664186958) (lf 9150620980841263448104) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 8389566549) (lf 6936714439023520940044) (lf 8389566549) (lf 8389566549))) (node (node (lf 12953329817) (lf 878297595452440606) (lf 12953329817) (lf 12953329817)) (node (lf 1459212463387459588) (lf 8855301930079440338968) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 57731139264549) (lf 8265006135112823734324) (lf 57731139264549) (lf 57731139264549)) (node (lf 8523604031) (lf 8191345238716696985614) (lf 8523604031) (lf 8523604031))))) (node (node (node (node (lf 1106053) (lf 8389599345) (lf 103364830920736) (lf 1106053)) (node (lf 95119098552483) (lf 1134993976845107230) (lf 95119098552483) (lf 95119098552483)) (node (lf 127008023044231) (lf 8486511163792654336024) (lf 127008023044231) (lf 127008023044231)) (node (lf 134706081112293) (lf 9298276004821570879540) (lf 134706081112293) (lf 134706081112293))) (node (node (lf 1206988891270258692) (lf 3195179) (lf 8560009910810986151962) (lf 1206988891270258692)) (node (lf 4094009357) (lf 109964250529850) (lf 4094009357) (lf 4094009357)) (node (lf 184725470445649) (lf 954873082634993692) (lf 184725470445649) (lf 184725470445649)) (node (lf 132506789159081) (lf 1117024662405972080) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 50029859676187) (lf 3211615) (lf 120958896275516) (lf 50029859676187)) (node (lf 16711622837) (lf 1135024766928781398) (lf 16711622837) (lf 16711622837)) (node (lf 8255168603) (lf 9298275992726942973982) (lf 8255168603) (lf 8255168603)) (node (lf 131407411994799) (lf 107761266884616) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 105014166282395) (lf 1035935126880305176) (lf 105014166282395) (lf 105014166282395)) (node (lf 9298023808194401697948) (lf 9297870665461944008728) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 9371954918371161129118) (lf 9298023798844391161900) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 136905574121656) (lf 8191345237617185357836) (lf 136905574121656) (lf 136905574121656)))) (node (node (node (lf 1089541) (lf 3252619) (lf 129753378816036) (lf 1089541)) (node (lf 8412526040113757855906) (lf 1144021519011135528) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1044949476249747652) (lf 7895918118056491204636) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1892455) (lf 8486511182484352008250) (lf 1892455) (lf 1892455))) (node (node (lf 10805698697) (lf 3506487) (lf 7305793443383040573466) (lf 10805698697)) (node (lf 3154436111) (lf 1008911878976176192) (lf 3154436111) (lf 3154436111)) (node (lf 14698586323) (lf 8855446047466539712540) (lf 14698586323) (lf 14698586323)) (node (lf 16040943843) (lf 9372081013107238862932) (lf 16040943843) (lf 16040943843))) (node (node (lf 6862900449933387776138) (lf 3178861) (lf 127557308317776) (lf 6862900449933387776138)) (node (lf 138001394393243) (lf 1080989267981631588) (lf 138001394393243) (lf 138001394393243)) (node (lf 68725987057749) (lf 8265006128515753967656) (lf 68725987057749) (lf 68725987057749)) (node (lf 7584211025) (lf 7231763265011608305676) (lf 7584211025) (lf 7584211025))) (node (node (lf 8191210140627843072142) (lf 810733704162213916) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 17114341567) (lf 8412490000317058220056) (lf 17114341567) (lf 17114341567)) (node (lf 6510321745) (lf 9372026947921477763116) (lf 6510321745) (lf 6510321745)) (node (lf 17114816699) (lf 130851414065166) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 1543577607) (lf 3211535) (lf 127555966140476) (lf 1543577607)) (node (lf 15503515783) (lf 1135014320024813612) (lf 15503515783) (lf 15503515783)) (node (lf 1925339) (lf 7822194192156302082076) (lf 1925339) (lf 1925339)) (node (lf 1044962122311188646) (lf 9298122889031309770816) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 14161240211) (lf 3260741) (lf 127554087092256) (lf 14161240211)) (node (lf 1387172460931489828) (lf 123158725222496) (lf 1387172460931489828) (lf 1387172460931489828)) (node (lf 1098999269653364932) (lf 6862945487022662680606) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 139104396091627) (lf 9150621013826612281444) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10478164998020239958042) (lf 3539315) (lf 8560280145480326545468) (lf 10478164998020239958042)) (node (lf 68723570860077) (lf 1144046256076603504) (lf 68723570860077) (lf 68723570860077)) (node (lf 123709890928797) (lf 8265105207707556298792) (lf 123709890928797) (lf 123709890928797)) (node (lf 1666398940121808978) (lf 6936669403027247153164) (lf 1666398940121808978) (lf 1666398940121808978))) (node (node (lf 10805829785) (lf 1035913685531148316) (lf 10805829785) (lf 10805829785)) (node (lf 106115624304800) (lf 7084387477402337886232) (lf 106115624304800) (lf 106115624304800)) (node (lf 123709823778976) (lf 9150620984139798331438) (lf 123709823778976) (lf 123709823778976)) (node (lf 139104664527037) (lf 120955809267726) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1188972292462395396) (lf 3391773) (lf 129756331606096) (lf 1188972292462395396)) (node (lf 1044936279962468516) (lf 1144009972192886830) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 14966989007) (lf 9297969746852769595420) (lf 14966989007) (lf 14966989007)) (node (lf 136904835916005) (lf 1008923977697722454) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1253401) (lf 3244369) (lf 8707863089876363362336) (lf 1253401)) (node (lf 104465954029718) (lf 1026937272601968724) (lf 104465954029718) (lf 104465954029718)) (node (lf 5839167513) (lf 8412553054010376405022) (lf 5839167513) (lf 5839167513)) (node (lf 69826572574827) (lf 90169080578056) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 8117414157133615939724) (lf 878294296514854936) (lf 8191345275000580702288) (lf 8117414157133615939724)) (node (lf 139100906021045) (lf 7895909108658213191704) (lf 139100906021045) (lf 139100906021045)) (node (lf 123710025195735) (lf 6641611587432091074604) (lf 123710025195735) (lf 123710025195735)) (node (lf 7852433461) (lf 107761535320076) (lf 7852433461) (lf 7852433461))) (node (node (lf 8265006124671624773784) (lf 864777999202385950) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 117111478853765) (lf 963880281621315608) (lf 117111478853765) (lf 117111478853765)) (node (lf 59930430971973) (lf 9298023803242437673012) (lf 59930430971973) (lf 59930430971973)) (node (lf 140203773386943) (lf 8707908115977032499214) (lf 140203773386943) (lf 140203773386943))))) (node (node (node (node (lf 1597573) (lf 8389533761) (lf 122056528871456) (lf 1597573)) (node (lf 125905692565667) (lf 878300894658461736) (lf 125905692565667) (lf 125905692565667)) (node (lf 8486466154191170060422) (lf 8486529178191163850776) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 134705812644005) (lf 8855301948771138011194) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 1171471) (lf 3440943) (lf 103364428267546) (lf 1171471)) (node (lf 59927477723173) (lf 1026922978950807610) (lf 59927477723173) (lf 59927477723173)) (node (lf 16174948559) (lf 1117002669220626460) (lf 16174948559) (lf 16174948559)) (node (lf 8855486620552901755048) (lf 1144050658216755320) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 10404368998033204142098) (lf 3342687) (lf 122058944790596) (lf 10404368998033204142098)) (node (lf 12416524441) (lf 1035951072684589152) (lf 12416524441) (lf 12416524441)) (node (lf 14832853203) (lf 6862972514117985091624) (lf 14832853203) (lf 14832853203)) (node (lf 9372026984762366017742) (lf 122054918258696) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 105014166282383) (lf 1116999920173121560) (lf 105014166282383) (lf 105014166282383)) (node (lf 1564735) (lf 900812294651707416) (lf 1564735) (lf 1564735)) (node (lf 6510338141) (lf 1135017068803883052) (lf 6510338141) (lf 6510338141)) (node (lf 2056315) (lf 8781695091172493295628) (lf 2056315) (lf 2056315)))) (node (node (node (lf 2483134469) (lf 3383707) (lf 1622086) (lf 2483134469)) (node (lf 8412526040113757855876) (lf 878304193461829676) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1044949476249747592) (lf 7084306414808068325404) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 13208364209916567371814) (lf 9150611983537613340730) (lf 13208364209916567371814) (lf 13208364209916567371814))) (node (node (lf 14026907785) (lf 3391803) (lf 8191345245313766752282) (lf 14026907785)) (node (lf 11142328850567594819598) (lf 1035935129564659776) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14698569875) (lf 8486529180390187106332) (lf 14698569875) (lf 14698569875)) (node (lf 62129722712165) (lf 9150666042126304673878) (lf 62129722712165) (lf 62129722712165))) (node (node (lf 8043618172539877081226) (lf 3309933) (lf 127558113624156) (lf 8043618172539877081226)) (node (lf 1126004373065261210) (lf 1135032463510175844) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 12839492374438441861204) (lf 9371810772940340330536) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 7584161873) (lf 90169349013516) (lf 7584161873) (lf 7584161873))) (node (node (lf 35736342749213) (lf 864776899690758172) (lf 35736342749213) (lf 35736342749213)) (node (lf 12819226783) (lf 9371720692151699734552) (lf 12819226783) (lf 12819226783)) (node (lf 6510223393) (lf 8486313017503677579310) (lf 6510223393) (lf 6510223393)) (node (lf 2072701) (lf 8559982882616152113166) (lf 2072701) (lf 2072701)))) (node (node (node (lf 9597689991) (lf 3326223) (lf 114362363281476) (lf 9597689991)) (node (lf 31338833158153) (lf 878307492130979886) (lf 31338833158153) (lf 31338833158153)) (node (lf 1695823) (lf 9297933718055750565916) (lf 1695823) (lf 1695823)) (node (lf 62129454243941) (lf 9298167925027583557696) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 5838675991) (lf 3211591) (lf 8117414157129253093408) (lf 5838675991)) (node (lf 103366442524836) (lf 126457260564582) (lf 103366442524836) (lf 103366442524836)) (node (lf 6376054855) (lf 8264925058224903012382) (lf 6376054855) (lf 6376054855)) (node (lf 139104127639725) (lf 9298276032309361573990) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 103914654638235) (lf 3219847) (lf 8560280149878373056580) (lf 103914654638235)) (node (lf 68723839311925) (lf 1144050654123114616) (lf 68723839311925) (lf 68723839311925)) (node (lf 1008927827197329564) (lf 8855446054063609479208) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 2056419) (lf 8559982881516640485388) (lf 2056419) (lf 2056419))) (node (node (lf 15100813471) (lf 1116999920441557020) (lf 15100813471) (lf 15100813471)) (node (lf 581699) (lf 8264979098121896673304) (lf 581699) (lf 581699)) (node (lf 15772459235) (lf 900822192135553076) (lf 15772459235) (lf 15772459235)) (node (lf 1139548161054703804) (lf 130851414065166) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 11342520455) (lf 3490079) (lf 130856648556636) (lf 11342520455)) (node (lf 3154485283) (lf 954870335466537012) (lf 3154485283) (lf 3154485283)) (node (lf 16040714439) (lf 8264979100320919928860) (lf 16040714439) (lf 16040714439)) (node (lf 132506789404873) (lf 1026943873765376096) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 10330428900450345598984) (lf 3162451) (lf 114360215797796) (lf 10330428900450345598984)) (node (lf 3825639449) (lf 1080980471888609364) (lf 3825639449) (lf 3825639449)) (node (lf 8120967253) (lf 1144024267119116318) (lf 8120967253) (lf 8120967253)) (node (lf 61030076833839) (lf 108860778528776) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 18144022454287) (lf 837753102903230488) (lf 8560289170271767347292) (lf 18144022454287)) (node (lf 106115557138605) (lf 9297861658262689251352) (lf 106115557138605) (lf 106115557138605)) (node (lf 140202833862863) (lf 8264952087519248678956) (lf 140202833862863) (lf 140202833862863)) (node (lf 16712114357) (lf 122055186694156) (lf 16712114357) (lf 16712114357))) (node (node (lf 11208532131) (lf 954870333990141982) (lf 11208532131) (lf 11208532131)) (node (lf 8412670170696942895236) (lf 1135017067461705752) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 64328745918533) (lf 1135017069340753972) (lf 64328745918533) (lf 64328745918533)) (node (lf 140203706269886) (lf 1261594) (lf 140203706269886) (lf 140203706269886)))))) (node (node (node (node (node (lf 548869) (lf 8523849793) (lf 120956614574106) (lf 548869)) (node (lf 55528088969251) (lf 1026907585788018718) (lf 55528088969251) (lf 55528088969251)) (node (lf 12027736546106338197510) (lf 9150539907251877609496) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 107598678076773038304034852) (lf 9298167918430513791028) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 1155211) (lf 3227941) (lf 130857453863016) (lf 1155211)) (node (lf 1342130966965370924) (lf 1080971125033140276) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 8781650092566125265038) (lf 900825489059872796) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132506789388489) (lf 1035953272043389028) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 101165808427158) (lf 3178845) (lf 7231970443788607258660) (lf 101165808427158)) (node (lf 3825541145) (lf 1144030866671910996) (lf 3825541145) (lf 3825541145)) (node (lf 12691900407449786155032) (lf 8486511167091189219358) (lf 12691900407449786155032) (lf 12691900407449786155032)) (node (lf 110621361578709332299202606) (lf 129751499767816) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 52228882915343) (lf 954846693215076376) (lf 8781713156148537688168) (lf 52228882915343)) (node (lf 139101174472861) (lf 6862900447727854010392) (lf 139101174472861) (lf 139101174472861)) (node (lf 140202699612319) (lf 8264979109117012951084) (lf 140202699612319) (lf 140202699612319)) (node (lf 16443547829) (lf 8117414146134136815628) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 1204363) (lf 7584096321) (lf 103365099356196) (lf 1204363)) (node (lf 125906229469349) (lf 1008898684836642856) (lf 125906229469349) (lf 125906229469349)) (node (lf 128107132035271) (lf 9150620972045170425880) (lf 128107132035271) (lf 128107132035271)) (node (lf 134705543946405) (lf 1117002671233892410) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 10671480967) (lf 3473717) (lf 122056126218266) (lf 10671480967)) (node (lf 130303739076749) (lf 1135009370007896122) (lf 130303739076749) (lf 130303739076749)) (node (lf 1080987069898670280) (lf 9298113862040845713436) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 893035) (lf 9150593983432754987092) (lf 893035) (lf 893035))) (node (node (lf 102815008792731) (lf 3539301) (lf 120959567364166) (lf 102815008792731)) (node (lf 4228358203) (lf 1117015865977405536) (lf 4228358203) (lf 4228358203)) (node (lf 14967070875) (lf 8486313014205142695976) (lf 14967070875) (lf 14967070875)) (node (lf 9372022478413690945710) (lf 8191246156226359771144) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 122606218076303) (lf 711654512359882780) (lf 122606218076303) (lf 122606218076303)) (node (lf 4228341791) (lf 8486258962213521129496) (lf 4228341791) (lf 4228341791)) (node (lf 794719) (lf 8855446056262632734764) (lf 794719) (lf 794719)) (node (lf 8255135803) (lf 103363622961166) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 13221568645) (lf 3178765) (lf 1933420) (lf 13221568645)) (node (lf 11342766243) (lf 1008900883859898412) (lf 11342766243) (lf 11342766243)) (node (lf 1486246157188972610) (lf 8486258964412544385052) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 131407277777095) (lf 1080973874617516096) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 114359947870348) (lf 3375425) (lf 8781388857392947822624) (lf 114359947870348)) (node (lf 130853629116558) (lf 1135012668542779456) (lf 130853629116558) (lf 130853629116558)) (node (lf 6241820741) (lf 9298194926834138529820) (lf 6241820741) (lf 6241820741)) (node (lf 68726792429613) (lf 9150666047623862812768) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 33537051025421) (lf 3309935) (lf 130856782774366) (lf 33537051025421)) (node (lf 35738222026797) (lf 1135033559263707238) (lf 35738222026797) (lf 35738222026797)) (node (lf 123709890978005) (lf 1080973873006903336) (lf 123709890978005) (lf 123709890978005)) (node (lf 132507124990184) (lf 114358605185036) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 35736342732825) (lf 954870333855924252) (lf 35736342732825) (lf 35736342732825)) (node (lf 4362575905) (lf 7896017195049270280216) (lf 4362575905) (lf 4362575905)) (node (lf 123710025113761) (lf 9150422825756193669166) (lf 123710025113761) (lf 123710025113761)) (node (lf 8389369917) (lf 7231862345302922264590) (lf 8389369917) (lf 8389369917)))) (node (node (node (lf 11208351879) (lf 3490073) (lf 130855037943876) (lf 11208351879)) (node (lf 92919941079177) (lf 1026927929101942830) (lf 92919941079177) (lf 92919941079177)) (node (lf 6375989319) (lf 7084360458003596869660) (lf 6375989319) (lf 6375989319)) (node (lf 66527500754985) (lf 9298276011418640646208) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 14429659287) (lf 3162443) (lf 8191237162221244547104) (lf 14429659287)) (node (lf 1396149973103722518) (lf 138551888011388) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 122060220809414) (lf 8412526032412612132894) (lf 122060220809414) (lf 122060220809414)) (node (lf 1135039063399416036) (lf 76974940848136) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 103914654638221) (lf 3383707) (lf 8781695121958818873412) (lf 103914654638221)) (node (lf 68723570810925) (lf 6198808653873847435288) (lf 68723570810925) (lf 68723570810925)) (node (lf 53332690001951) (lf 8855464068462118993960) (lf 53332690001951) (lf 53332690001951)) (node (lf 8121131093) (lf 8560009903114404757516) (lf 8121131093) (lf 8121131093))) (node (node (lf 12953329821) (lf 774706006654812190) (lf 12953329821) (lf 12953329821)) (node (lf 1859779) (lf 9297996766251510611992) (lf 1859779) (lf 1859779)) (node (lf 8634112179769926238370) (lf 9297996781644673400884) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 8523833439) (lf 8781532962685419290638) (lf 8523833439) (lf 8523833439))))) (node (node (node (node (lf 286739) (lf 8523751521) (lf 130852219371546) (lf 286739)) (node (lf 55528894341157) (lf 1080971123556745246) (lf 55528894341157) (lf 55528894341157)) (node (lf 118210990497927) (lf 9150548914451132366872) (lf 118210990497927) (lf 118210990497927)) (node (lf 130307497681093) (lf 9150666023434607001652) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 147336437276676) (lf 3408169) (lf 7231844337501482516506) (lf 147336437276676)) (node (lf 4094009381) (lf 1144021519816441908) (lf 4094009381) (lf 4094009381)) (node (lf 184725470322766) (lf 8855301932278463594524) (lf 184725470322766) (lf 184725470322766)) (node (lf 128108474212521) (lf 1080990367828803686) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 1269787) (lf 3293533) (lf 8781641061171104284708) (lf 1269787)) (node (lf 12953526453) (lf 1080981571400237142) (lf 12953526453) (lf 12953526453)) (node (lf 6376104027) (lf 9150611968144450551838) (lf 6376104027) (lf 6376104027)) (node (lf 132507192058031) (lf 87970057289736) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 86441664369572614550765582) (lf 1008913529116033048) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 139100905906333) (lf 8412426949922274918424) (lf 139100905906333) (lf 139100905906333)) (node (lf 9371954918371161194702) (lf 900825490133614636) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 991337) (lf 8117504218126684389388) (lf 991337) (lf 991337)))) (node (node (node (lf 1597587) (lf 3162371) (lf 120957285662756) (lf 1597587)) (node (lf 125905692565637) (lf 1116985075893731368) (lf 125905692565637) (lf 125905692565637)) (node (lf 114912455598217) (lf 9372026936926361485336) (lf 114912455598217) (lf 114912455598217)) (node (lf 9003056068993060733092) (lf 8265105217603160948794) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 9597722761) (lf 3408183) (lf 7231970438291049119770) (lf 9597722761)) (node (lf 129753983254668) (lf 109964250579008) (lf 129753983254668) (lf 129753983254668)) (node (lf 6107586579) (lf 9150548916650155622428) (lf 6107586579) (lf 6107586579)) (node (lf 16040960235) (lf 9372026969911710318676) (lf 16040960235) (lf 16040960235))) (node (node (lf 120407194820755) (lf 3457383) (lf 130855172161606) (lf 120407194820755)) (node (lf 11585104751533025091610) (lf 1144037463741677664) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 1810525) (lf 8264979106917989695528) (lf 1810525) (lf 1810525)) (node (lf 62129856946257) (lf 78074720927756) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 8191075032088930599054) (lf 774704907143184412) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12953575611) (lf 900814493674995736) (lf 12953575611) (lf 12953575611)) (node (lf 6510321745) (lf 8855473077860397006892) (lf 6510321745) (lf 6510321745)) (node (lf 16980598971) (lf 122055320911886) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 882795696314450053) (lf 3293453) (lf 114361826410556) (lf 882795696314450053)) (node (lf 15503515811) (lf 1080971124496269356) (lf 15503515811) (lf 15503515811)) (node (lf 1695883) (lf 6641602571436743295004) (lf 1695883) (lf 1695883)) (node (lf 131407143297191) (lf 9150539929242110165056) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1234031379621265427) (lf 3178821) (lf 114359947362336) (lf 1234031379621265427)) (node (lf 11363716799950966136868) (lf 116561655914580) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 120960574963908) (lf 9298275991627431346204) (lf 120960574963908) (lf 120960574963908)) (node (lf 13429788191944845590572) (lf 9372063005305799114848) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 51129505521677) (lf 3391859) (lf 8117450201319434911804) (lf 51129505521677)) (node (lf 33539064504349) (lf 1117024662070427760) (lf 33539064504349) (lf 33539064504349)) (node (lf 121510733455517) (lf 7896161319033439420456) (lf 121510733455517) (lf 121510733455517)) (node (lf 132506990739664) (lf 130851279847436) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 10625756967207516209176) (lf 1008913529384468508) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 869299194305118368) (lf 8855247886883911794712) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 123709958095008) (lf 8486511175887282241582) (lf 123709958095008) (lf 123709958095008)) (node (lf 139105067180221) (lf 107761669537806) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 1122313) (lf 3277083) (lf 127556637229126) (lf 1122313)) (node (lf 128104447385737) (lf 1116999921649516590) (lf 128104447385737) (lf 128104447385737)) (node (lf 6375989263) (lf 8486313007608072929308) (lf 6375989263) (lf 6375989263)) (node (lf 66528037642281) (lf 1080980472224153684) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 14429708439) (lf 3342667) (lf 8191345248612301635616) (lf 14429708439)) (node (lf 1564839) (lf 963886881576763476) (lf 1564839) (lf 1564839)) (node (lf 999917328870719638) (lf 900822190659158046) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1135039063399366828) (lf 6051171642093026263048) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 846764701413228684) (lf 878287699444989976) (lf 8560280150977884684358) (lf 846764701413228684)) (node (lf 106115557187757) (lf 7084252369413516525592) (lf 106115557187757) (lf 106115557187757)) (node (lf 105784551419033653416149022) (lf 9150666016837537234984) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 8389566517) (lf 7674584201973245181964) (lf 8389566517) (lf 8389566517))) (node (node (lf 15100813465) (lf 878300893987373086) (lf 15100813465) (lf 15100813465)) (node (lf 1459221259480481796) (lf 9298023787849274884120) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 59930162520133) (lf 8412580087702768582708) (lf 59930162520133) (lf 59930162520133)) (node (lf 14093884496544365527102) (lf 8560280120191559106574) (lf 14093884496544365527102) (lf 14093884496544365527102))))) (node (node (node (node (lf 1138821) (lf 8389599329) (lf 107762877497376) (lf 1138821)) (node (lf 99517145063587) (lf 1144001176099864606) (lf 99517145063587) (lf 99517145063587)) (node (lf 8486466157489772093634) (lf 8855446045267516456984) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 130307766132933) (lf 7822284280641524072506) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 11610988677) (lf 3244331) (lf 90170288537626) (lf 11610988677)) (node (lf 7315365933) (lf 963877535123947578) (lf 7315365933) (lf 7315365933)) (node (lf 14027448521) (lf 1008916278163537948) (lf 14027448521) (lf 14027448521)) (node (lf 136904835670185) (lf 1135039060915486832) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 50029725442067) (lf 3244383) (lf 108864805060676) (lf 50029725442067)) (node (lf 12953526441) (lf 1144031966183538774) (lf 12953526441) (lf 12953526441)) (node (lf 6376087579) (lf 8264916056523206393896) (lf 6376087579) (lf 6376087579)) (node (lf 140203773485231) (lf 108860778528776) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 122606352326811) (lf 1080947482781679640) (lf 122606352326811) (lf 122606352326811)) (node (lf 9298023808194401632412) (lf 6346436649659320827928) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 9371954918370892693662) (lf 9371810775139363586092) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 16712106168) (lf 8560280119092047478796) (lf 16712106168) (lf 16712106168)))) (node (node (node (lf 872488965) (lf 3318163) (lf 130852890460196) (lf 872488965)) (node (lf 8412490009117514285188) (lf 878297596391964716) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 936859236700815496) (lf 8264852999531353325596) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 61029942616135) (lf 8855446063959214129210) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 14026924169) (lf 3522871) (lf 8117450182627737239578) (lf 14026924169)) (node (lf 7449468943) (lf 1008913531800387648) (lf 7449468943) (lf 7449468943)) (node (lf 14295916691) (lf 9150593952646429409308) (lf 14295916691) (lf 14295916691)) (node (lf 16846282987) (lf 8412724221582542372950) (lf 16846282987) (lf 16846282987))) (node (node (lf 8043492070650799079562) (lf 3195245) (lf 129756331606096) (lf 8043492070650799079562)) (node (lf 138001528610971) (lf 1117018061242564708) (lf 138001528610971) (lf 138001528610971)) (node (lf 53332555767837) (lf 8412580081105698816040) (lf 53332555767837) (lf 53332555767837)) (node (lf 7584194665) (lf 8559928838321111941132) (lf 7584194665) (lf 7584194665))) (node (node (lf 8191210140077751713934) (lf 878300893853155356) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12819325103) (lf 8855211858086892765208) (lf 12819325103) (lf 12819325103)) (node (lf 53332555735073) (lf 9298276000423524368428) (lf 53332555735073) (lf 53332555735073)) (node (lf 16846250171) (lf 84671925010446) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 2617319431) (lf 3244303) (lf 129754989428796) (lf 2617319431)) (node (lf 8486285992611741450374) (lf 1144021519279570988) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1794187) (lf 8264916049926136627228) (lf 1794187) (lf 1794187)) (node (lf 1071984270166769830) (lf 8412724209487914467392) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 115459056910483) (lf 3293509) (lf 129753110380576) (lf 115459056910483)) (node (lf 103916265447589) (lf 123158725681248) (lf 103916265447589) (lf 103916265447589)) (node (lf 134155184283844) (lf 8264898036627138740254) (lf 134155184283844) (lf 134155184283844)) (node (lf 132507057873069) (lf 9150666049822886068324) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 10478164998020038606860) (lf 3252619) (lf 8781695117560772362300) (lf 10478164998020038606860)) (node (lf 68723570860061) (lf 1144046259834699888) (lf 68723570860061) (lf 68723570860061)) (node (lf 139103322218653) (lf 9150548923247225389096) (lf 139103322218653) (lf 139103322218653)) (node (lf 2056437) (lf 7674539165976971395084) (lf 2056437) (lf 2056437))) (node (node (lf 106113677910169) (lf 1035935127148740636) (lf 106113677910169) (lf 106113677910169)) (node (lf 106115624272032) (lf 900822190256504856) (lf 106115624272032) (lf 106115624272032)) (node (lf 6913040483) (lf 9298194936729743179822) (lf 6913040483) (lf 6913040483)) (node (lf 139104664395965) (lf 122055320911886) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1188972293469052934) (lf 3490077) (lf 122060555403356) (lf 1188972293469052934)) (node (lf 1044928033423917192) (lf 878304193998700596) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 16040730831) (lf 9371756723147742019612) (lf 16040730831) (lf 16040730831)) (node (lf 128108608659657) (lf 1080981571735781462) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1677910025) (lf 3260753) (lf 8781650066171335786528) (lf 1677910025)) (node (lf 1515577) (lf 1026937276360065108) (lf 1515577) (lf 1515577)) (node (lf 8120967255) (lf 8486340030305348829214) (lf 8120967255) (lf 8120967255)) (node (lf 69826572574823) (lf 1114120) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 990895282651873420) (lf 878296495538143256) (lf 8560280156475442823248) (lf 990895282651873420)) (node (lf 103916399599773) (lf 8264843990133075312664) (lf 103916399599773) (lf 103916399599773)) (node (lf 140202833862875) (lf 9297942734051098345516) (lf 140202833862875) (lf 140202833862875)) (node (lf 16980582645) (lf 108861046964236) (lf 16980582645) (lf 16980582645))) (node (node (lf 1335331) (lf 878307491057238046) (lf 1335331) (lf 1335331)) (node (lf 1026937276696404162) (lf 1008916277895102488) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 59930430971941) (lf 9371810779537410097204) (lf 59930430971941) (lf 59930430971941)) (node (lf 140204511707358) (lf 8781695092272004923406) (lf 140204511707358) (lf 140204511707358))))) (node (node (node (node (lf 1138823) (lf 8389402689) (lf 127554087092256) (lf 1138823)) (node (lf 125906229436579) (lf 878307491728326696) (lf 125906229436579) (lf 125906229436579)) (node (lf 8486466157489704943750) (lf 8855464059666025971736) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 128108474179749) (lf 9150449853951027707962) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1216014782356905990) (lf 3457327) (lf 107762474844186) (lf 1216014782356905990)) (node (lf 59926403915789) (lf 1035935129162006586) (lf 59926403915789) (lf 59926403915789)) (node (lf 132506252353737) (lf 1135017067730141212) (lf 132506252353737) (lf 132506252353737)) (node (lf 9150634525732254580904) (lf 1144052857240010876) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 10404369013426501156891) (lf 3514795) (lf 127556503011396) (lf 10404369013426501156891)) (node (lf 16711622825) (lf 1080987065200279648) (lf 16711622825) (lf 16711622825)) (node (lf 16846135515) (lf 8264925063722461151272) (lf 16846135515) (lf 16846135515)) (node (lf 9372026984762366017710) (lf 127552476479496) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 122606352326799) (lf 1134990678310223896) (lf 122606352326799) (lf 122606352326799)) (node (lf 4362592315) (lf 7822176175558769311768) (lf 4362592315) (lf 4362592315)) (node (lf 53332690051153) (lf 1144024268058640428) (lf 53332690051153) (lf 53332690051153)) (node (lf 8523849851) (lf 84671925010446) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 4630618117) (lf 3178761) (lf 1704016) (lf 4630618117)) (node (lf 1368103) (lf 878307491996762156) (lf 1368103) (lf 1368103)) (node (lf 1044949476249731208) (lf 900812294920142876) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 13208337187768711561254) (lf 9150620990736868098106) (lf 13208337187768711561254) (lf 13208337187768711561254))) (node (node (lf 14027071629) (lf 3440955) (lf 8560280126788628873242) (lf 14027071629)) (node (lf 131403384938639) (lf 1080969473014235200) (lf 131403384938639) (lf 131403384938639)) (node (lf 8043744303020015894674) (lf 8855464061865049227292) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 68727060930667) (lf 8855464099248444571744) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1286173) (lf 3342701) (lf 129757136912476) (lf 1286173)) (node (lf 137451571470490) (lf 1144039659006836836) (lf 137451571470490) (lf 137451571470490)) (node (lf 12839366271999406669852) (lf 954873083440300072) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 132507192107241) (lf 1146892) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 53328528793629) (lf 878307490923020316) (lf 53328528793629) (lf 53328528793629)) (node (lf 17114325167) (lf 6862972505321892069400) (lf 17114325167) (lf 17114325167)) (node (lf 794657) (lf 7822257252446690033710) (lf 794657) (lf 794657)) (node (lf 8389615725) (lf 8707556835206096961550) (lf 8389615725) (lf 8389615725)))) (node (node (node (lf 10134560903) (lf 3358995) (lf 120959433146436) (lf 10134560903)) (node (lf 57727112224777) (lf 109964250431534) (lf 57727112224777) (lf 57727112224777)) (node (lf 5436465223) (lf 7895990175650529263644) (lf 5436465223) (lf 5436465223)) (node (lf 66527500755045) (lf 9371954901322555981888) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 5838725143) (lf 3227975) (lf 8191201133424225517600) (lf 5838725143)) (node (lf 1098981675520925860) (lf 131954818244720) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 122609976631495) (lf 9371729702649489375262) (lf 122609976631495) (lf 122609976631495)) (node (lf 139104396091621) (lf 9298276037806919712880) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 121506840682651) (lf 3375485) (lf 8707854102468317904964) (lf 121506840682651)) (node (lf 35738221912093) (lf 1144050657881211000) (lf 35738221912093) (lf 35738221912093)) (node (lf 1135030266232520860) (lf 9150593959243499175976) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2056403) (lf 87970325725196) (lf 2056403) (lf 2056403))) (node (node (lf 123708011454623) (lf 1134992877333479452) (lf 123708011454623) (lf 123708011454623)) (node (lf 680003) (lf 8412553050711841521688) (lf 680003) (lf 680003)) (node (lf 15369789603) (lf 7822257255745224917044) (lf 15369789603) (lf 15369789603)) (node (lf 1139548161054572732) (lf 8560136005003482988558) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 11342651529) (lf 3178785) (lf 127558247841886) (lf 11342651529)) (node (lf 3959808045) (lf 1008913530995081268) (lf 3959808045) (lf 3959808045)) (node (lf 13893165199) (lf 8855274910680699322396) (lf 13893165199) (lf 13893165199)) (node (lf 132506789404841) (lf 1080987069293920352) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 88520954929289) (lf 3211609) (lf 120957285662756) (lf 88520954929289)) (node (lf 8120639541) (lf 1117009265149542484) (lf 8120639541) (lf 8120639541)) (node (lf 6510256153) (lf 8265096195010743402526) (lf 6510256153) (lf 6510256153)) (node (lf 69826438291503) (lf 114358336749576) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 52229017165851) (lf 878304192119652376) (lf 8781650099156684619868) (lf 52229017165851)) (node (lf 106115557138589) (lf 6198817661073102192664) (lf 106115557138589) (lf 106115557138589)) (node (lf 123710025097375) (lf 8855247897879028072492) (lf 123710025097375) (lf 123710025097375)) (node (lf 16980549861) (lf 127552744914956) (lf 16980549861) (lf 16980549861))) (node (node (lf 15235063971) (lf 963857191004717086) (lf 15235063971) (lf 15235063971)) (node (lf 1026937276495052932) (lf 1144024266716463128) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 59930162274341) (lf 1144024268595511348) (lf 59930162274341) (lf 59930162274341)) (node (lf 1148555359906676926) (lf 103364428267546) (lf 1148555359906676926) (lf 1148555359906676926)))))))
set_option maxRecDepth 524288 in
private def p40872 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4ba628b818702394b9e17883d694c3298413f8a46a5cb07ac1ea52e38f2e47d2970c1e707a94b7e2888149109221ac047800302394b764ae88d0a5b724e41f752d9810a031296bc77b242149f61d8927ca5ab0ecc1eb82ed03594b4e4348846a5a30f6c964c03f2592023a967c69723ed4b3625984eaa5970f6c04892c987da4b1e42888c511b14b1646f92c392ae215a960c91312b623c2452c95911494afe4b388baa57b021c04481b9018e030c252807f164a072c4cd52bb838a25c295cc1c10396280a95bcb290396267a52cc39f0742296295ac24905860ba413a52b3877a0b0a958c14920014abe33f824b0ca9219643282d0a55b23241e452a587624a92955c9db1012278a954c6090ec54a9e18f923ca54b092416152a3969a2d744078b24a3f70e9c089830b01b647ea950c77f0dbe1f6a94fc3b307ad4a7618f87770d261e5294dc75f0fbd48ce1df8720963f48cc58f8b4d104a2afa919d2332536208455a529b9046209458f52578efe495a94cc31724cb0ed41e851f5a4ca47d2934d2691042202c5aa51b784c20b9c8db888ca4df1e0c17151fb831a0b9c8fd887aa4cb4994937529782a6415293cc9cd102e277a455c3bb24f120ee41d88aaa52b1ea43fb4fa18116021c7d092931e9605048045293811602240c2929182fe3e7a947c089010e030a946c9bd10462762945c4a5018d05d62ab81eb02e94a261c0830f250f1e0c17041758116021c0ba528593ea208c5064fa1811602247d0901d2507061c7fc5281a502206440a8abea5032d444118ac6a4ff06e40e0927b142922464a58890a4fb02241eb82eb058549ee04580890b0206ba93cc08b24ef1ed41a05275810e0ac40438029002e1b8411c82aaa4e714dc938c113200d49be5658825165949b69368b2d10022ca2936c81710162d8292fc08924bd49ae3bf87dea4d32c7c4048b2ca4cf070c4fa52659016203455a52638d0e4986251874ea4bf1c4c163525d8116492292dc30f05c13ffe0a08ffea4b31b8c3ee52578dbe1f7292ac147202948b69168b2910322ad2916c817104a2b1a0d9c209202106be0d782f1036548ae0458087245648b2929c75d0fb5489e1e09226a4a33ffc0a49050a49f1e0c3ef522d8116021c927522ba45648b2927d22b200d49361da83d6a49742fc7cb814121e149261d78338a44f022c04480ef244d24be4a5892ea48f1de492282eb0f2925363be83150f2920f641e894d0ea921964518864a48b176c32a48a392c2228a921c7b50ff549068dc82d2915b20f445682e69253259c494523fa05e16d4816523d8eee1e5291dc14f1ff105d61c38174a4731ea43b152378f0e0b8a91ac08b010e05c2463c8c7079148ce5618827164948c6918881d10062b2a918cac710222d82917c0f305e948b67fc814f1e7148ae4338f3b245305147a448678292050480d48399072219a913c58b036d48963da8762a447021c0148017047208dc1c582b0a43b021c90e922185220a4c7c0521f96b22d744038ac2a43b021c90dd10305323daa90cc81f16b1485e49489671119485614c8bb98d4e1b32164c7a90ff10b1e16382ef05912ec65dc84fd1761484e07381088d8b2ecc60b86c51825095e0fe8256a42312cc26947e38a4204da3f0c7e30eae1f8269ec7af067d28be0738a27896613a2511c779181d18ce5138a2f09fa288a316c24f0bc6194a1ecc7570ebe1342086c62d0eb218ca082c10d05da04121eac3d905d20f5269dcd3d1a6a202c69d520f863e48363bd8798a417397c76588231d9d48267308edf100e3b82903c3b50ff524ce18e8278906f20dc4995205a3be478449cc93911a7255c4695203862e09e4900c2ef07a147fe18d879a91ff23444ae88fea3fb012c1fd489d857a0b9c44e91fb92b222c28fcc3e3083547de18f879aa3eb2d745928813158509ee13d82f10ff947ce384845b0972160c3d984d789d20bc43fd44cf899e1d6c26b51f18eae1d7c266489f9296227a8f7c0e9234509ee274875f0fed09de13b82eb04f5303e18f8798980f47bc6038c0f09e230626abc3210f35354e19087989aa335446ab8d5f09e2354a6a8d1f11aaa13cc6a851f189ee13f46a751ef980230342798c02980313dc27e8c00a3db171c2cb51eb84a647a62ed8652a3cf1de43c951e581de162c1e091e389d21d7c3fd51e187b617d401d83ee906b0244425883511a60fba8efc5f50d95477642691db928a24328ecc3db0bfe01041f751d78072097c03a4899906e22628eac031005211dc8e9c6af08b5474646b8889923622228e7c5230ec547363a086af0dd122564ae8894a39702848d5d1ab11294726293845a910f00f44438090a38f1d1437451c580b201d28e1c31f23831ddc3cb51bf863e09ca8dec31907ad46ee4b0894e91b7256c46d51b985ce22848dbc967115946d602d80a0a3670f043d491a4a363211c8d7c95b10a546b607f82f490d3256c43451ab92ba21528d4c93d1236213a443c2131096255c44351a78bee1b2a8d2c5810ff5468e12582f4a3430eec1a0519f87761ed419e519d890a02b28cdc219045200ca8ccc719232f094c32c4edba32e3b6c3358d6ca32f19743308d6ea32b092c32951938cba175c300519183c205e28c7c2f9041e0d64167518d81ce13a28c5c39f0742371a8c4c5d70c79088e10a822300652f4617c830317a1) (ReplayFast.packedGroup 6 0x26e604589b91ff928ee01f8a178122123450ac851118a23ea4dcc175010e26e492a8f5e9373115c09f80871476157c2e290390396022c0438089028e3ccc7be8329030e26e41b18a1511762a9a4dcc08b13ea2a4445dc3b90671072e22b8087039607cc0f3855f1176285c4dc8a3b9476052c0a48f7294773dec0a391149373022c04389b8942f22ec0e581e703e6277c4f889e3141b0c6c93248bb839607cc22b81e70abe0f3445d89cd13be49e44ed87970ef6271429a9040917722ec0e581f308ae079c2af81db141a28462d89040941b022c50189ff153122ee0e583cb079a07cc22b81e70abe076c045844f11560d042ca926d0eae410445d8b290b42410a45dc9e30a721e5c59248739176259c439815493ff044c7fe484392ae210a4f8d27913b527ae18d89e78d221e6a4dcd09d1ea626be0a990a49347268c4dc8355135d268e1ab836b1475234616182530e39072e0e580870112031c46883b507ae0c6418b92fe91a3072c981808902ea3f0422c844f24fa1c8c86c82b714ea29c44018a6a839705d40448fc10116422c0e58a61035e434c0c392ef1429072e04380890186031c0ba8fc10116422c7af8457089e072c50b84a7085210bc86690cb07ba11ac02d803f1346027c42a895d11a24b7c1f690d10982156a4d1c17501123f04866805b08d60f74045908b08ae113c0bd818721a6164426c8a0d21b2101415b88df258646d20e5c0870112030c0638017003e128c5084175839606e40438089018e268c4ff81752606279c94985c3260248a41eb91c113b20ed495549e79346072c0dc83d506e60e1493e92d513d6279c13f89f093ff268c0e581b9011602244ff81af252616fc50149ff810e022406180c7089e27fc50b84a7085229841da8a0d0591298622b844f0b2a4ae42c74a0d88b2115c22783b507ae4b5493e82ed05d6164439084eb0ec219524ffc0870112030c0638457002e007c22784a325aa28442ca49a3934627fc04480870372031c0e58459089e4c0c93e9301249a1c8a4ffca0d0112021c0dc80c7039627fc1638a711346170c1ea922913be0e0c1b88a5304fe2a9a508d24d06320c5c0424a0d93fe06e40458089035e4aea4d1c9ff1652022404381b9018e072c4d19267133e070c27c8a1525722c4a4d1c4a315cd072e4ff81b91346072c5308a10932f257449b41cb839606e44cb92f31346283250bc087089e022406380c30866129a506d1c123e9268e0dc899725e6072c4ff89a3260628348e08a1716aa20345a64a179022285a506d23116a1268e0dc8089010e48d40634997839606e40458087155a489c4ff81b9141a07044cb8b6113464c0c55f8b55142f208c5ae4997837220344089303132e2d4455f8b4c941b06e450b881126062832556c1cb08ae113c2ca9293140627d44098a1694234adc56341cba5ee2c240dc8087089e02240e5927b25e62c7c25380c308661e6a0e5d20d03964bdc4ff84a1155a284493f899e94234bdc90681cb09422ab40dc92ff16124af494291c314214af60dc808b010e07040de929312da170c0b852bba5262852906c1b913fe4834530ca6115cd483655f920d161206e495d8a6115c54aee4118a6115bd48360dc920d24f6022c043922793ea4a4c97b85c3245205c44de520d961206e4043808924ce031a584c9ff0372021c00b801f01124aec98381cb25e6489c06380c30946021498492b7253a4af4412898d241a2c22984c5bf15694c1e0dc9302a57706e495d9303810e022494552bb8b7e06e495d4abf864247024ffc1b9157e27fc2df92bb94c22b52933c44f094e298604380890102030a4b8d2bb12e127fe2df9267157e27fc91381cb115606e44c68a99140606ec4e683d524fa0e0c53052e3856e452a4ffcabf011227fc0dc85bf1612263497992f7010e030c906c4fb09ea2b545928af1086648324ffcabf08ae113c2c8929313fe280c27c8970a4cf4c0c93352bb8a06284295cc08b01120ecc07781aca4cf4bdc55f81b908ae022c2278089039606bc979858f01de00ac00f844f23ea4b8c3cd875b09d6109c20d867b094d278e4e6880513c5072e0e58ab5257226320e5c1cb257626020e5c1cb24cd4c163498c0ea6072afc0dc8457089e4b542ca929325df280c4028a16a5db038c0834abf8372021c04480c7157e4bbc91ac4a115592afe55f92930f7a06e422c808701120f5498183d7076a0ebc98292ed0baa030c25292ff26124c1c3cb91ff0ef21df413792350dce0abc1cc5309900220545aa530796ba200c5a652ed810e0224976530583724c0c1eb82f1020d4c0e0dc80870112031c980c317063206e497fc087002e007c04480c30942021255fcabf25de06e44fa92f7094a28344018815142e284497ec3b506360f5a914c08b010e48a47a992fb829e429297cc113065d2afe0dc808924f64bbc3de808725aa48c455f80c7093e2ab2979c08b01120bb417481aca5ab022c04492d4a5df06e40438089103a201c977927b25162d52977c81d25de4bdc506849f13f148a60a0922892cb259c4b252ef837a4bbc0dc808b010e207497984a502e22762979c1b90ba94bbe0dc808701124bb4977929325e54bde0dc92f5810e022406352938116022494990a702fa3f5a979c1b9103a2834978c4a50ba54bbe0dc808b010e02240d792ed8b86031a975d22d1585)) (q (ReplayFast.packedGroup 6 0x47e24acc0691189255e02d840492ab0284005828492a713642024951806e46da4a7c71123e5252e22f935c928b117c247494187b64ca2492c1bb23f520d61ed883492471204980491f8f12134a48dc47523d923362818c0087db0f6c1f643f187b60fc21f5c3db07d50fbe1ed83ee88070f74201440787ba101a202c3dd0809231623e91c291272334449486192b22182186c8c50619226e462889a91172314445485d918a217245ac95d1169004e4ae8012910b25744424519923e146243bc91f10ed244e4a58924920b25844a7483192c220c2481c961124522f64b088bc90eb258443a40cf92ce033a43cc96710f1240648d896a91fb2514481483392ae20ca476c9571201237e4ab88de8963256c25848b192b622c2417c95b105d23ae4ad894091d3256c489475592aa1d52473c9530ea922e64a887548a33241428c44b191fa12c2223c8eb088d22d64748446916723b422348b191ce111a186c8b906190b9e45a82e6915f22cc173486191620b9a42fc8af05cd033e42f80ce9063218406740139062004a419c833002520be4178012a36b11ac8da5373808e0fea584c4bb16112d561f08b54a48f19d492347e381161f8a09cc08b027104d604581348277022c09d413d811604f220fc3e3083d105e1f18416a33b02248ce40ad811202b25e8c30517a104de0458136897f0f9425f409b810e026a8c7c773231d10761f1841c88330f8c20c45e787ce179a1fbc3e107ed0ffe1f083fe87fb0f841fe43fb87c20fea511c3e126e51a363468a22a3fb0f848fe53778982157248cc94512314dd696e8840a6e70134265862707fd4dc623e845aa69b147c9a6536f89ba111c20288e912ba23724a3c91b128d4db6305861b0ec54dae1f0843d07f54da63f48704a6cf016c1ee884110aa23740398075013e028420280dd075609048db4835807e0a7c2ff883480c3017c03082f4a6cb1a9438251b7a48601cc18391b6a6c717a436846718c6e19c29b0c4810a3617142c85217a42e098249cc9390d954d7e27a8072a6b300fc9ac535d806e4d62422c8c510894d6e3c78e80a6b3023c428c851118a23ec24753578efe1f729aac05924854d4e02c8f58a3770b9c3aa91bb115d08f613682f4846b08f400d8234a6a312d4296534f83460bd29a6c51d0ec5487e90f86ce90e3226443848b785ce233445b486b92ba21aa848d34d02960544848534da1d6050c85d508d808a09bc11e43f987c20fe27aad08d1ec23d540a28f86a11b42340a0814f2161423686e814921194d2e420884992ba21229a4c22504ed4d1e1f2845aa68b0f8402683faa6872adc566880b15892436486894511a94d0628d855ca67f4cfc7ca814b1eb54cfe0a3815321794cf63d987fa9ae71f243664d719ae235844058d72a6770ba4162533987720cf2849c84912ba3d8e4208f5981f601ca7a8cf51029a050c0a88f589ea33d8c0a9814b1ea13d8e7b1814721254cde1f284eaa66b0bac162492d92b224b2999cf4702a641c2998c4b30ec5253e4a78754a65f008c11b532d804608ca43ec91f10f9322e27d8c8aa65717a43655329807e17d441a53278b6614fa992c0fb00ed4c8e0bf85a901f60732990c02508b54c7e29f931d921223ca932d26523bd24de49b895d11e54c6e42888c511f62d7203cc03f24f2024203bc079000201da98cc4c725a14b6e8ef85f525b54c561f093150ab54c5e26584c926154c5626584c926194c4e3a184a6a623163c07784eaa61f09241624aad8a362ab2441c8c511054c3622d930b8d6e1ad43b152bb81124aea984c02f08b54c1e17684eaa6031fd42ca52ff8f5e0cea97bc3e70ec54bbe18c83cea5d716842a052df862e0f4296ac8c510a122064a28880921325744845265926e257493252c38b36125295ec51b0b294aee05692b980ba032a95bc5b509294a4e2e29292a557170424a529382d2146c2ca855d0abe1fc4942c7810fb94a060a88540a4ff0f84025861f07f549f601b9254a4f716ec24a527990a2231447d8494a4db00dc048526591e6125292ac443244d490e01b807490df25144375235808e0212918c063084a47e2916c2c30e4d48a610282aea44f4864048521f927a243a90cd1a90d9948362d785bd21dd470e323842323f144563de86cca13b23ec488848d088214fa845c5a70b7616c48ba4f73804e006404d424787c6468c17a91f9083a091c227847b006612ec2744b61848646225aec5b7092924f648d893c96ab01341fe4597863a042a2c9c5970896164a5a8c44d08aa1642589c7110e12116a584c0eb09d12b9e1dd924295970c4c1704ac7811622ea561d21f15862b1c4008aca9587203440c8b6094eb4a045618b59103a2d32429c85312b620fa4dcd2eb245a4864592441b9ebe05248684123810e048c79f41b785da0ba40db412394ea26e409f81cb02ea115c0158017003e113c04481492082404c7d2855f0ac2166c2e285c90982410c81f81870a2e11bc535903b0992048c573809f0146016c02982b7207a3bdc82484250832106c1fd918d09d2193c323808505da089c13a4ae790a621744ad88c511e2247424885710fca48c2091c39507360c94455828d24621244479895d109221ac048800302452ab62e2855e9523014c048884912ba210403948ef91de111a53ac08b1ff929ae1ed803f091a0fb4530d2dd11e5) (q (ReplayFast.packedGroup 6 0x547e240845aa6d701349b5551d807a0a7c048551b88c61ccc247551980b2545e9bd87332a2920de41b88e2aa2b531c4a25513829e5314a6a55118b6a1cd4245550f889a2d442c783c10ff107ee0fd82450509543635786e6aa172244453550184c254043005429a85204daa84c51b2981541e22a86e8aa0b057ca81c5210ab95406481888ea9ff11542ae54fd8b7a53bc7ac54fba9f22854a6a54f9806e53de0a7808ea9eb210c9a954e7806e539aa79c45f0b7a53c69a994efa99e1232a76c52102754e9e9d3883e8233225442486a7053222d404980910232001414454eb888e476c29e540d8dde1ba43d5940ca9d3185c9e154e78122537e42494df11e61232a72c6b30d62538e26594e189921d8aa6fc059108e212c46d884300e613e420254d988ca536424654dd90ba23eaa6dc8b111e1536647891af23e524fe149893ea9af05f404f54d58b6e123249fc7390d4e17dc36594b71117222c49f54d18e725342a69c8f10915534601c9425128a533e42288faa99b004ca65c83110bd52bea578406a6d718949b554c9a5fe04f2a5fc841107e221446d82130cba101aa5bc1f90425504622f8037296e5044a5f54c791be23d2a62ca15011d52fe02c884111ba52faa61d31d0a8953062418590a97f101c3329354a97b1b2ca5dc937128952e649e88f9091d46a636591a9012152de01b94b5928a52ce50a8090a963144445a54af8cc24712a56c3e30bbe176c019841d23f211ec58454ab88f628baa3fc3e328fd52a623d91f8a94f008404254a58a4e06d2a51c03b270d5286357872291df21744774f6380763d8aa4fc3ef11ae236444488450426002c03a549d887a47f2a4dc7af0679526601c938ea92f0104a4a51d1a3a2084aa4ac4c7264e24341f65493874a22729fec46927f94eee9dd83eea9231494291946ca91f0934101548d8d4e22c2a45c05b08d6027aa44c907264d521e8ed9326a90b2424993548390ba50c2a1bc0fb286d520635388b4a82f10c4a0b547f88fa4c32a3ec6a70509509e09d9427026d51ee15b91b4a8f30bcc16254778abe15743c087ab0ec551d63da83bb0ff151ce15b91cb271151c625984d0a8df14ac294946d8c1e18843b1546ba78250c442e8910a8d313c4202543780a650da993c4c7264d519e12785e30405519607784ec91ff0fb447f8504a8c71dfc315546188da22c2964c14f2591517e15f82c105e9517627a81cca8b706a4a2cc1ab05e9515e25d84eaa783168c9e0544fa89e4d4a9c7d35300b2119c26e938ea8ab120c22d545388b604ec3db833aa8a3146c2ad544f90822124994544d89be12faa25c21f0065512645082cea88f0ba40d8544582fe145c08e54438d5a0a12a20c06500ce0bd29bdc46926f54d3e0d2934ea87f503c22d509380a6424a9d2c51102fa4e9408e52c987ba4b22a1ec023047150ee2ea8590a87346ac051541b87c6506aa1bc1850b5250c442cc1cd11022162a1ac83f235e50c2a19c06d05e950c62378185013d50be1dc833aa85b016c235817d0282027c8d8808ea8571abc8e4c08b239150a62b0813b284f0ee497f542584be47124a0c2991281508e07d935ca843504c047495b88fa256a196c5a10a790cae195832d2375507e323869ca83b0a9c024809aa8371abc9b854198efa0c52a0bc61726e54b2626392c8a82b0244a09d2c707dd50464248090a81f1acca06c6b10ec5150e3de850d0a85502e3c382e4a813101c15986350e41501e3de853ca80b0a449c4540389ba10129c4c6ad03f24e22a00d34d0ec61acc22d53ff811212149f6c73f0d5e18649f653fd8d5a22d29fdc3e108b54fe63a686e8a7ef1d8427451fb8d5e11f439f91faa7af11bc9eb4315862a1e5a9fac02d046d4fce3129344a7b34f649aa53f1862a0b829f7c407258a46d29f6c60d27bd4fae936934b24854fa601b825f27724dd492153e7832602b29f2c5290ec54f8e9a58090a7c324ac4818600a7bf1b9c9a3c7d30f9a4d349a38762a7bb0edc97f53dba696023a9ecd34b24d94f5e0c3809e92ab213c4238899235e25529eac4250c4a4dca9e9c31105c14f46026862507fd4f3e0e880ac8fff0eec3da87fea553185495453cd8c02244c45c53cb88e24f2615b91c2a78f113437453c5925e22ba9e1c6af0e7e1ba29e0c50f0a7d46b608091ac81e7139407953958a1e4e529dfc8d9277b4b5404753bb91b6233a9dcc5fb07dd4ede10583eea76b1e3c75353b38ade246447053b18c421bb43c083fea75f1e043ef53ad91b620fa9d5c6ed0ab20ffa9d4c89905094ce63dc933881db03a40768032a74f46bc04f53a590de216404f53a3832a04ec19d92ff0ebe1d5c2698560a7431ef4367539f814a46ac142539d8f0a13529cdc1f905094e663b08630a72f191c20b53958b3a14fa8e4c48123914e4e1fc93918f0a18aa9c7c83f11b61012949c481252518360ff860ca71b19ac03a538b8f1a03d42835389856e0a129c3c4c707d94e160fe8032a7071b349c0c4450a814dfe30986270ec54df64348511023a0044458537b8c6e101a9bcc94711c54d760298072a65300dc0475301807e0fb2974c4dd12ad47ee3238720a3e7014c04f51ed88fa1062306c60d0c86179a8e1c053014146de23f806901593006040841892d71ed41dd833a92cf061c97489618012027a4aec5c50a3612042ca495b8c8e) (ReplayFast.packedGroup 6 0x166c2ca568782da59d2b42c16301355a0e2d78490acbf597c28256818fae1d8ab3dc51b08ea59eab3fc5230b1d59f616b826d046559ee2e18594ab9b11bcae65675809259d2b3cc5b7092159de2298726aceb0a8c04d56738b823232b38c84311ea4aaab37d4cf092959b64219324acd700e49a9564b80b2592ab34c2f304e5592eb258944accf080c019470780d223e43838947088a1c02b32c05b26f5598e98e8540acc3114c019565f91da23d29d3d3a700e559761da84830ff9596e4098e48acb316c4740532f802a4cbab2bc0230c5a47e2a12c03928495956381894991362522b29c4730852594603191f8a7b7176c3284071a7b601c2b27c91d10ba027ab26c46500a6123cb25d4cf00e94d564a294cf26a9471602c91c5275a4dea090c32902960482b24c0d1032204da16ec31105b9591e034895aac8b099c0fe8232ac87052408e56418a82477404955fd8d5a57f2b1fc6230c221d8a383c47f11f223c44a388e90ae215b40bd84d9015a107c15986350e0d58f60ee80acac77167cacd43fd808e0ff2b1cc2ff05a558de21f8473087548663e486a5243158d61d388b6ac670c4c084463f8486175c31f5631870a1f82b17c48500d219348fc54af807623cc47888f525ba236c42194af07dd58b6231872f092158ae0f4941ca613022c29583352611255e2358956a9df16f407d94eea79b118c24746ab8d4a1aac9e655abab2e56aab14c619054e4f0aa04c05b235e236ca0480a0916708dc11a81ff05b61d8a223c6a7052e0ca422388b310de2264090800f2ac1520e974805b29062392b13c511028a0472b12c4912c4724dc365562180760fb2b0fc5bb091958762189372ac3710841fb495791b646bc02d8957013e1364ac241fb83f646229f4c05327d1586622a86d50ac1585e02c8406ac2b04145fc561388860a7c3655377827e4ddab08c7b12a69513e01b814f289d24361f6890d0a79583e259960d81de13a2b05c6190ddd582621083f8ac0f15049ded3bd122158163c084d0ac0702bc7845601a5a6023aac0d5810125524ea4982889f6b02bc7da543380d650caa81c1632a05165e03f8596abff259c42355fd8fd21c02afdc73d092957e604081e10209124e2dd8492abef1e3c73855f583da020408255f38a3611ec2c755f180960ffa6d0cda90a023682af7c099056157b61da92eeabd723dc246537187c64dc28ddc5d7237557a60a09556abcf01a423f8418a72f11f49cb55e581ce13aaaf1c419093611ec2e95309a61204eaa77c05308ca53bc03955e1802a50f2aefc13b285e04daaeec45f2bb716f424655d9805a08e2aebc5ad0919575634a8276aba7011c1ff55d188d6255aae7c465091957360c391f2ab97154cae4c7810fb5571e2c095c587821ff2ae1c4a5018e0f542ea95c182da026aa54c4eb295213a2adfc30b01b62182adec4e911993a4602683fe9af30d7c1b283531bb5314e6bc8d7b189e0d146294d7b9af20d241a78d7a9a8b3a446a486631a8956ee02993a700e933be0c3832919dd56e614c9056ab6f11846c2c5a5091935e66288d7906b63612ac6d58d1eed36360b583969b0756dc6ca8d83068a3632adbd5b71b0a0d446bd55b786960d746bc55b588a2115c072c0e501c200caad9ca61091956c601d8072ab5f00fc04855ad88ca02824b3c869235e11bc4b355ab8bea0fbaad4c6092699508601f9420ab4f016ca9555a581d600caad1c64d083d39e63c482e297eb2fd473a8bf709ee2fea73ac4fb09f23a025face7517ea140c73c55a188ca028aacfc05b08d60292714c369069e38a2acec5a52b371184249559988ca123aacbca61091d565653083eaab2731b463e92cb86a232e25dacbbb176e1b0c5da4ebb9076258a748c66f0cca3a42751c03f25953a860298074980f01ac8fc48cd980e233475084f909ea3a9a750cea309fe3aea466c501119a13ec75055918cee4912ac7c06101093a2e13780c49d13563c7458e890cda3a52745c66b0cde3a2aac7cd471a9219a46a1558d89ba3df2ac5c6a508c622c2ac4c8f329a9561e0bd84d90ae5536ea6d8490ab0b05ec2c85487a90e2132ac1c961023956068ee853ea90b5214479557f8a1e118445a557d8a220514993557b942a555aabcc40d0e4d55de425884911a623cc1f6848d0982166c2b1557588ca47caab9c05b080d55c62d7848caadf00fca7b556d8fd215c290cd219012955ae0af87e2aad3149c0cb8590aacf0fb4486853eaacb285424853a3a74604daab1c03700a6470c04f924300e60eac06d824112a155863538288aabf0164202555d8b5e131c246955b94c20fb2aacc1492aaf00fc0475555848619841315553846608dc342894caaa31ff43fb82e90eae1e5aaa7c2530ca555361798654aa97149c09c424d8066093417a55498f561eb422d55478cbe4622aa2c015004608eaaa1c42b00c6256aaa0c1690ab9483e346920f07f946a601e85f7235154fe3d2832eaa7b07ac1bf83d2aa771db4181835d05a154e61df87130591135e3ab875b0af2135aa9bc70d0ff954d658987f8aa670e3456555318f062b2a743ce871a92351432f8d429d0f54c433686671d0d54c674886611d1554be43c8862aa5b118424592c10ad954ae232848f29ba0282a94c6af0dd5549e3d487faaa4b1d1425352eb8a1e4baaa91c1870a2e23bc04f55218a36)))) (q (q (ReplayFast.packedGroup 6 0x5ac55648eb91d623c29b4c46d26d157f653096d09d170104745521985424862a91c46f2a454e960a293a494cb4a545325439856e50e2969c14925a5520e23594829af711b4afe4d799af235eab93c45f29a946a614f91a8aa23118ca88572580763d62090c511024114d609f8534ad57479cb5552e988d64ba2a9ec30f2a795c8e02093b8ae4300e49dc40f380d603ca258c3df0961274632e89d0ac8b0114b22557388d655ca31fc6610c7d58e63b49638ab4711f4ad1553f875254fa5b0c66116c124e649c83eeae3f120c0d583bf01595c7602583f89cf30c4c73c55338f0654cab8dc0e72599183635a860cae331ab41445717ae1e123ab8ac2e104695c4e1f1845aae2314849b8570f94c20fbab86c4650b7629aab85c28d0bd21bb2b84c3b105955c1e3ad8796ae0b16f4ae757038fb25baab80c3ef14c2546ab7fc50f0add521ea43956eadfb4b042b85233a4661c7233cc5db0cf24652b7dc51b0b8a1572b7cc03f2def1194aae55ab8e7256aa5aac61f16a95bd639c848ea6ef4c049bb9556ade7012c04d56f1884a4dcab77c42f26e556c602c95b0addb117cb0b56eb8a4205942b056e9832e149c0ae8136adcf1abc39056e589b21642b71c6590d395b861908796adbf59e450a968cadbb23ccb6dc4652ae15b662398418adaf11ec22d535fa6be1012b6ac8cf11b246bc4229562ada7152422d56d188c2167c24656cd89823a8aaebc4612bad5b2e26c8508ad93143c2a056c3829e4c62b58c45b25ef0f9497b566dacda212a989c477262550d602994351eb15aa601d955cad430a9c376493f807224fab27c77b0f25084e0058212a61b0f842648547261958ce231872f091d57ae2169402a9cf117ca7354038c3e4d129c2c7210e3e0f0435b91a4927f097c49f533991ea576a96dc05915394b662169524a54710b430b83faa4bb236c54e522b8a7e1184911d1db2bd54746023842507f13d5612f80392c993d4609893389d1747441f74b3f830a11bc2d1850f2c9d2cee23294d4966f12cc2734b338a1e518258cc3db25b52c3639c894495eb0de49ee472588f61204328471f8e4a113438f4ab987c601b49c24a9d88ce500a540c0e7020d29963fe8ae7076a0e5a38dc7170e36116a525c77305a1281e7a88f5493a3091437c918891a31164227808911a20b1a4c8d2bf1141048e0918459010e005c00f808913a21ba43768991166e5b043bb8abf0f261a443a292d8932329945408459024627443748a4b153a5b0c55c83591322209458c499183720bfc3b48087011212940ee81ef018a281c4c8806f15b3036c432c86501f92996091845913a21bb43749419166e299455c8a9d15b22c6425281ef132213ec2808b0d15ea154c2e58579101a2cfa56cd419166e13dc2818ad9161a264407380812c652a760438089018e128c56c4a65a8322cdc091845913a21bb41c096a893a3048c0438029002e02244e88ab914ca2cdcb5882372d925b0c0614a6593a22ae4b5e81ca93a3048c014801713a22cdca0c96cc93a3048c5258823101a2ccc59f88ab24be2a7413f8a64824748ac55c8123166e5b449158ab902462cdc04389d116760aba4e8d22b1572048c59b89d116771b8c59d49d182462cdc9158ab913a22cee4118b3293a348ac55c8123166e27440438089104a2c642528e8b0e9d2746043882316661b8c91182ae8247022c0438029002e5064b65812323820e3c18f89d104720abc3ec904114b33ff40a48f3e824748ac55c941915020be492e808b010e00a400b80891676048cb608239055e5a843c98d570f361d5c3bd899125460bac1748af503720d04161953b14b24ab645192acad43021c00b801f01121a443a280c7018a02140f7881f1631048ea0c8459010e00a400b844f01121b9c15782392d56048c967826f01865a8406256cba83211640438029002e0ac415582392d560c7c34991c10dcd48ae22c80870052005cb6596d3166e5af418d91ff0f2e1dec91582b105561b9c3498238a4572bd459d845701160dbc1c18a9d13a2158429d922b200e076c0898a06ada75aa41c281caad9750641be8b372d535b0c1ea525d86865aa455c83d525c249740f981ed13a22a7458c8991069e2a04a0c96caad535aa454094192da62cdab54c3452d515b4e04383430562208c59986e32da3206459d56cf876e0b0ab66c23b2d615b2e2818b36ad93020c56c5229a4520b3ab63c24104c15b163b782d0ad8707cc0f68b190a062642b60c69323ed5afe3c182dead7b0c6c8e056bb8aae1752b54c35d153a5aa459d56b981123ecab5bc7770f25229645282d0ad6b0e54b59c3b706815ac6043921d055e292ab57c3b70e455ab61ec95ca8247048c4e856ab8052005ca0c91f704715aa604583791a7950e6238943927115a9e5308490ac8717140fa52d38a22590c9698092ad4b15842f484c107e14a8e0438017003e022406180c709460212934d26925455a8e3c49210ad4307a4253569f8bd2508252dc66b284126c652d81e71361256e213895aa81311aca04528da51a276ab4ec7fb0e395a6e3c4925a8a6b14d4594853b15e15a661488a16ad2f1f6437545358a6a14dc29c8b028a6b271429a89dead2b0f8c1f295e4ad27016c962937aad230bc4274564fac9e15ba48ec85d12395a3e1c183d4ad1b053c049568b808a0b5c1358232ad13) (q (ReplayFast.packedGroup 6 0x4d7aa28c5c328a103e682380f9053240fc07c803f01225fee42488f30e7649eabfcd2d52f615fdeaa19104ab2f1cbc2319596afeb0504a6257f3af4628eab9dc72f2e755e562d49794a8bb13c4a2e56c98b465b22bf8c5c525795da62939768afdf11842d28a3aafdb224413057eb82be5dd2bf4c3af06e64bfabf3c38503e958069a791b6a88b0504b009444afcb0f9c0ff8032afc719b465f57e18a4204f2a22c14128895f7e3bf8630afb70b5c191575388c65d4a355c16b0ac51aa635486aaaf830c3c17a57b591a65c8a33fc67f0e915ec614c8090af5711848c24b198e722c62bd4c5c50a36248abcbc483033e02b2ba9c6a50e0503e607c80b11e7d576e231955ca8b31cbc23194d2a4bb16bc26380412ab6122a88ad59d2193531c54e48e78f92052c2a048a5832655aa3d3cb09083d1e4649b86d08bfb0ec41e840f981f240fa2f7c8a5117d146646d92da8a271a9423488b4864f0ed43fe40f9af425f0407c974d208e03e4193851321b2430c39797968a275eacaed4327a026411c07c832707b61464478851320924104a3090428a33575c247872f228d144e82380f91dee0c9c02483db11e623c44cb92dd2c421304824872f0d4a144c0b18521013644542b045138d4a410cba98ffc864f0c9c28990128a2b1364aaf45139dee144c47992dd29464102289d4d5091e1cbc8a04327a0263bdcaed96870a3614bc241856500760f6c04488f311ea225496e88432c420fbc2fe85ef2fbe0f8c22d86a31eb2130c00588b520720a5c14487a7065207ee28c88e681f3404c8238ef70f2203e4193803b03f65d542ff902483f74ce488040f9a08e3bdc3c880f900d200ec24283e903f6144c230913b0b6e5ec4bed451380760f6c906848d0d4e23cc289957f2081144eaae913a83f71e440fd832788c2410a0fdd6871dee411c3c880f900d2121437883e9013a5f6caed84d9007623cc47a8895108623b482185ad064d03e6bd180f9219a434c02c81fb2186476492e88ce83f71bc46c286a700760f6c47988f1112a4b74a40957f11b647841f785130a2a4344b0b85fd0bde22e4b43892f21920a5c0fd40f9af461bc4a2c95db007656ac47992dd23b203e487d5459af461bc410295db2f4600ecad580f92079485eaeb913a81f300ec47992dd07de23d442188f111b60164b0b95b100ea2d8412180f9242d481635382972f01227635397808f23411c3c890132f52234c47a947c8f233bdc01d8485208e0fa4bf08069113a5f6c3c890d111ff1cecbea47918d4e5a1c86482970f22435439c92048f2302241f195210d6a01a402484df0a3651fc2729785090a08f430e945905b21e4411a97b5236e02642bd9476913b01a401d848507d25f6c26c889d0b7a03ecbd788fe913b2274a3ec5bd0e76125244ed68709b200ec378809d11e623d444a884311da16f4193d03901f63d6414b80770a12002c02a805728fa5584184832711395f8677b90132fbf53c481e5339a6724762beec7b7067d5f6e20c841f0c8e10faa78c5bd0076117ca7857d98c9e107abebc14306525d3abeac4c70b5e5d1abe9c8f325ba588447a884311e2236c22f955f09ea56c2be8c03b2f9f117caae5115851a4452be6c1ff0bcd5ec626c80fb2f615f2e194814318f15f2635286cca70705449c157c78fe21eeabe2c02d04754f862eb93e10c7915a62b488b4af8724144958b60af835e8406557bf92522482a2fc7e50e4d5166a2f919d04ae5162bdec00310d2589abddc4fb161d5ee627688cca8f30bc4a3c57b791ae24f436857b5847200c422d87150e161a6abd9d6a723b15ec626388feaf5f131c82057ad85d64ceabd5c8f325ba5ea68ec9024af4f2254a3e57a581a200cabd1c45f08c244a2bd0c0af1e7d5e7e020955ca673234c99c4a6194c25c8abcec26b04ce0bd2bcdd1d911a623d4aee5799abae3df2bcbd59723b15e5626e856eaf27476422f9596af231a9c149939aaf1f29848ec578d8e721cbc8a5578b8e724112906c5ad24195e261db82c4af0f00b4119578583565e0e16091b6af031f14366577f961200cabbec5112ef9222e35394b711161b3abbec1450a7d5dee0108163014e1f8abbcc5112cf2562c478423d84d208f29bed67926fa23c2b44c6a511e6250cb1687050fca5a2212bc64904ad15be0bf85170add5dde0b197758a4204e2bb9c61d0ec55dc6a3b845aac47588cacd576f808a0aba475c8eb0e0548ee02e80690875219e433923b200d512e118944aa7eb00649fa576daeda04ea7ffc14d1ffd5db606a940ea3bb477404a576b8a2205242a05769834e4674bb3c02102795d9622a86eaaec7064c09c57618dde5864376575fa036054c80a575d88c61cd424952c7812a4b1c1f6575b807e52cea59848e9d1717ec0fc8e8aa88707e4a2153c1829e4f02bacc6e708aa156ababc45f295f0164a575755ae1e575aba9c5171161518628786ad28c15d4602c937aae9f145c0bf811eae9b118c824574b898e3a8aba4c78509a54f9629593e4ab3716b4acd574787da5d165308494ae871154376574191e658ea44dc89b11f55cfeab2808eae7b10fc8fc573b8122118c4285739803a00c41195737890602b2b9ac2d704695cce22686ec85bf1e1c16f57318eae1d74317572f82e20e42b96c0ef05e9049e1c9812707355cae39a964aae0317ecb8057298fb2) (ReplayFast.packedGroup 6 0xd9463e590f8d62179ac02c2f330095e9ebd38854b21b51b4b78590b85326032c84c3e12a41407e80f9079029e3d32a1ec045287a02122bec57d0aee116ac83c045046e0c44bce80612f4964160a4808eb20712ec07580d6b2031dec3cb58ff807a604aa8ad5152dd963f61da83af0f75046642497b1000e04628d4c739007a0a7c8d48443296563ee034847f23f163e60b3941ca643022424293212339470e23291c2b1ef1f6435558f5a9ba51eac79c6af2a4163c626895f0b1df185c21183fab1db122406258eb8912031ac74c09d018d639ea0b80caa5734ae48ce58e5888259e2abbc03f2842024409f9576b1c7131cbbe58e18c2e1b9ac6fc48901954236220956683870a9430c908c837f06fc0e181bb191906fe5f581bf16dd63761ae834b1bc5636e01b873929656366c6c88f116751afe48484650b6e05142889679116a1afc2a058d9a35e21a44b058d7852a6032c6ac8f12ae1634e27c848cb1a3531c96d58ad884662b2649cc9306a231e2c67c2a90135633604c8178b0070e3411a566780d211fc1f18089300647e4584864b2ccd632e30a9400b1931e64466577f80d211fc1f180892efd631e12f8076aeff600cb2b977ea6fb05149be58a5801a562a9d0c5e92742156abe4c15131490a8615097c8b18b108ca0156cb8c6a199cb65841eb187178432958c1878246dab41c93d11f25a0aa5dd4bb30214eee9dd955eb17f00f4a8955a98c2a56a2471c6a511c552f614f973a91c71cbca5e46f9adda1be424a47018e02238ac5ec44b0ac1606614b9818ae8355fcba058198e5e16dc3e49819091562ee0d380acb17310f49a254c18a4e069ca6058b788024daac5ac7bd0a8962ce14c973ab16317a4bac5835aa2224dcc1a58af9766304c1c6820f179162b630b83f6b15707e4bc8956105660c94bb3d767015962a62e087350929245e1478916b14f149c0d38136a38b00e48e249178652245a8e2c25f23894f8e01c93e2b04f1f0cc13400f801e0a2ac52c7c90a89628e3c182e4a7c74d4c14f93e2b143503cc2d589f80022a72b12c2930d4e17dc39c96248de7100c379959cb13b18b410193f7083d61de2ee86b90eae18aac07c78f1d8d5c662dd8ec4acab1ab4b2a9442997f32fc624820d18e14b0651c820d149936963af87dc9a2f35f468b820d1b4915ce9608572922f07e4b8c4915852a0a44883456f926e603a08ec4dd02fe15bc28b8143122a245c43588df30ee0472438c87102355c060209700ab2f565c8ec589b898e3d22c4ccf8902863d9a94dc2e3072149463ad929a935f49440a389aeaec300fc42492dd011e0fbc1f6813f2ec1625e9cd84433085625635987f8b1270b7cb5f86eeaadf55bcb935891829e41da380c9470e01623e26995bcb11b04f409b815d0675622e1dc8340b1131f64bfe4d7b8e6235eab40c57b09d11f463e89680b10f323465c88071975437e86f904e9d1f55940484d459a8a3a5474786671a8d62163b0862e823f046c08f800f088a0a22c41cc9b0cd630faa52d4a502754dde97585c3108e233c9bb588188d64e9ab13c471274d25860be89612c4d61fe14a9054adb3018c21496d8b0fb0fbc1f697618bd21304bb04ea59d4e2054752587b88be1232c3cc0d5027561de0048a9cb0eb0354269424d849a094417a587391b24b541488090b0e3053c828586f898e41c2b4fc6ef2eca5a7c2af581d81f64082b89c29520ad567e0bd959eac6f58dcb89843aa5d711d42e1981ca1bf17042d590dea3bb00fc0a991dd0f8e4baaa6fc45f29bd61b6373986b88aa15827f9c4631fe551a601f9468b01b1ab4c0658459d4600fc54884653089316e2808c5ab0d3424c04758678f8e1512c32c46f274d5a7e09f969ea683170c9a058638a461662c30d3752945617e2f484dab0bb10ac20c5745ae8a0fba7acc8d9108a3d62298c5311161616e3ec86ec89c313842c8561f91ea587aab6c4710a2e061cab644db8fb25d820fdc4db03f561660c2948ab0af0ed4391585589e25742c06c03f3019614e2aa84ceb0a3234c47a9704aadf2854ab7584fa36a1be4ab9584d81aa1d8aa5bc25f296d612e1f385e108b561268e087970ef61582c23c3292ac2003c08d584589fe28eac21c5bd147542ee0a9814721756106296845aaeaf5d5c4a257c98f8a5f22c1fd753128e60f647c96328a331464a51583b91e65d728f1c647272e301c38e923323c560e61cb926fa4de0e42c1bc46f116160d63e197c8b06705ecaa54acb8f0e2b2ac18c2b326d160be031841cb05b1dfc3ed559f8566567ac15c951011d60a6a1984e5083d609e352872d0d9160962e4855ea52f4a5c83c58238bfe17d481953a780a64e9ac10c50f0a79607e42088552ac5507e213941eb03b146c4ab581b8e76604aa34c09108ca016c4238a3b1d46236ca3457b78bfe5edc8ec4285912a0a12be4c72d2f91606647989973021605e2dd8078a82b17a4a0a5815881a2332c09c465296525462388053108e212c8d78843013e02844a88072b0231a9439786ccb01f1a9439786cab01b11c44aac2b712aa0242c05d3e50279556eaad848eb013215c46f92e8a433054c90c495181b60eac15c89508a331464467580790924b749bb580585d60422c01c06908314b1e01f855b0abe130409f92c6b003131c80d57ff97f212945fb57fd8a4205942af535f80b2))) (q (ReplayFast.packedGroup 6 0x165c03f966892a7254cab45a19928a531cae85a1794c256da849c0372125685636e87e0b4271c4c162471788aa166438b9954b4231adc22d594bb2962442d07c03d142d683602096f6b41716dcd04c14f21195dae2d887c32ed5681e38791b68adf15bcb1958118f7a6042ac2d1af1162027c2869584b0cb0614c32559980b64dec3999598b40b4bac41f53778a364ddad01d2332a4d504e01d941324d94fbe02d846b27dd68063c991e70eee1b9a35fc46502fa4e9404f801110aa46bc47886be8acf119446788d3235e236c47a948b2ba2159c24656bf84425afacffc31305c567f62a984ceb3f7519458484e7097204f2525c34f149567e63d887f6a11b131c846955cb3ef0f6ca3059f58e82129acf9d5431fa167c60029560a3a7022424291d2a447488c2a254c38b6e530ca6a59ef86366122cf6c557070e1f82cf5d0ff33d344f412f8f1ab08f21ac44a9846823b119c08e5379856e4de22efc5df0405679e70383451cb967962bd9464b3c71d843ae852cb0830c6c3cc54b7807252da2f2c03104061d843ae85e53081678607199df8b0206c26b4c6651ad13b4e1f199de9ad706140be90c09acb35947698d670cbe35aa769c66d0cce3b4a6b2c66f0cc619a46b259df88e6116aceecb090066105407884ec821701bc08559db841a40ca139c2ef05d209caa1fc3e1292250facecc2b71ba1636623298d8b3af524436d93fab3a700ecba25855a5a22124c2a99d2b3ab522ca6e987ab3a723ccc3d56b18f9a1b543e996b0b3a31abc24093fab39f1c8c38e82530ca9673609f96f2ab170004ad55459ab165162ce5c037271d5666a639598b39304240fa5693ad26648ace3c56f2c596716a638494b3874c2cc8459c192ae66fe22a9408b37b1ec4cab59bb85264e22cdcc5c3336f11d425359b58f024842cd9c073300e2102c2ad855108d4676160919cb36314ac294936cb35f12dc25a813ab35b3a8442092dd2e4166ae2c885930a4a655ab5fc3112d7d195e206865705e64b32cd4c31105e9669e4088ed086ab0d541a6836706ca320a1aac35518ca0dac6f3435586aa0d4c63a4ddb86ce0d546ed59a588f2129a568cae309f62b42910c49b0b95486e910921ab3470d1c1b083591bcd4826c898ee3b29a48247718e64a863575ca6e9430b3430f843079400b293011cca4599fa8625374acd599d80d25e5c065594f808e10940318084ab730a54adc594d8fca653aa0fc80d329909a63a1941e84af09a412b571181165c42906c1b924194ff61ee93fcaa831714aa0597f8c2265fac8ec0b301f1645e18d991caf531dd4c8b545783425ea275ac0ef1d6903ae0759456a6cf11ac9b354538116514a123d433048d1c1e2368706ab8707ccae1547788aa51da9c6c84311a64e341f7599b8f62116acccc70d0b1d665e2d99580af7b05f42d984c70a224c9cab397bd120d424e84994f8b32b1e142684d8588c223c46c253b3830e145c2d293b2b32700dca6f9328b32325ac2c955418a365502c2ac8db30a9663e2b39052a7df1c8c38e82b30c6a4fba974c46525d16636233805921931694864598b88de46bc458800d28615d4e3979752a13b130484e56dd90925b72cc4c1a70bc5661e01f94b4b30b187cb785983886249fa4b0c8f312c223c2c65c6093195660602598eeb2ff07fc326990eb2fb12cca07597b90f60632cbcc48f299e4d72cbbc03729654ede01d884311a64edc7505975918a0054c77462b8ec218aacb9d233058565c6323941b32df1c74919933cb2db012c951596b889a1b9acb4c7610eb21342cb3c42d262565962139312952300dc14c8a9092ab0a644aa5963882e65866038a269d6b15ec5134ead85d20b0a729c2f1058539367268ead1ca6207475a4ead900620447284e4d9d5a39344038eaeb2bf1e3c74a595d8f1e1cdc74a595ba36a4b14ae850038292400a9bcd66526f21cac31b86a508d21c0acacd09f223a061c7e759578e2665561df87f8a5634ac482f589bb1363d0aca9cee3241265467719950b29f654c9048ee3329d654e40488111006399aca8c81d1dc93b8e411880d1dc5653e40488011cc53b8e40c8ee2b29b20044058e5cb0730ba41e583b730714efe14f90f887e300fc9df83f08e2b1c5412998c2a8d74f040a7946b12220004ca5d2d529ed6526b78842500c652b4c9350c9a1921232974c5a5091a531c97459478bd257c2ca2d5f12de61b942b05407abe21b9c2609406b287011c9b983f90f0a1774315594189021d3c390593f81f20312c9ec6b3089a018c8e8990d09661062c9dc1792a9564e6293808b2daf0f8cb6b428ba3560a2ac9bc2a92b81258643591af12c164d617598c2b26753949fd5931802a01b48f483fab25f065cab5592d834e1652c95d4a31eb300ec0298f58b253021cb8e9317a62e6422c93d6f127224742c92c1492651025601b8094ae6f0584b3a45e380ba5cda127c24f0bc61952c91c17d29154e06049884f109a24f48ed93810d9d4ece23784dd27665742c90c77b28e1647e168815510ee22a2c8ec6850f29646e18d87790f2d6466167950b04c5645e17e82d2b22b1a148f357c38bae5f0a6bcc6252ddd31e66668cc9101632d2629cc531af231e4632834718cd31e61ac834d18f16446c888c6cb227644cc8a8e5b10223b3ac8ac80f104e39a2c89c8231042202472f5911869a) (q (ReplayFast.packedGroup 6 0x3962d88d1d10992132cb788063084a011c22b851f295a1d8ad87d1e72c9e0ffad86c047086258741fc860b0c3613249a687d10abd1c0639f95288c6f18dc3809750b6171324bb8d34d2ee16c26260850ab60f1d142398427094d6c1628e851f26da0fdc265844b08aa4d3432285e7004647e2768c8f3051a5d82767cecf1da2206472f5b03a69a6c06264930b27f56bfe17682e903696bf629b991e9b6f1b6422d4d959b6e36544008d929b6f20344038db69b7736ec6cb88191b71699e3ec9a66b197147422b844b31955246a4899d0b5f714a4b1f5af9861e0c5c11c5af7851a52cad7ac45305526bac3755af38d4e0a4c3655af180765c5ad77daeb054a68fad76c78109996bae3e787d525ed6ba622286c8865b143c3e1832ca93f00eca4f44db82da136a942d54925096b9e17782e904f16b962f49744a82b00fc3ec96970dce0a34a0a560d8b0a5832d71c3a7065e063443e88c2b5c30ecc0da5adf9bf20d647225add8d5e1d04d005adb88ca027ca6e8b3aa9b7167c28794dab5b300e4a795a818a4e04da86ec5c10b6a4372915c59f0a1e48aacdfd1db11ee5b429c6c481119e66fcd64485ba796216c4a38857006e014c35682b708e26a049c68702b5af018c2158084b5ab166cce3562f887e58bad69c4b90b0614b2d68d48b29ba2c32d67c7a325f16b3623a845ab5970f64af85ac9919e234c4ab88f50b3661ead63c16529d96b1626f841eb58711d4291845ab5831d1430a9a9f0dd56afe25c963eb57b6af46688813196d6af6406882519754ede02993b710ae56b2d5dc08700866772cd0c4c933416ae6036864f23f16ade3a08722b56b4c7c2455ab3890a6ab2d58c781355f12d426840e581ca041aa01c431280535ce35382971ae56ab62aa854f0ab24c52cd6c25f33596aaea8e9562b5530a7c936530d89964c32c93d6ef0bb6649ad53d609002a1062afdc5b52bf56a9621683fab54700fc0a485112acd6a8621f95e6b53f1f3c3b15a9dafca1d8ad4dc3a323726a4ad4cc3bf0f52549c16487df31e61f72d4bc31b32016a561da933cb12b63ccc4a857c80f701ec0655a938ede0d741675a918ef65b82d47c38d249d6a362aa85d0ab4b07a4c6653f18efa4fc2078c0f12b496a2e48988a6a95312cca54549b86f6526aca3d9f9252a1baa48cd41d0c4a4f44a7285592d411bee26099468deb006409b46f388e610a4253440389ba111422185a50de624642b686f50df65674a6384028de7137422188e111ee1bcad44c55309996a1e148980c9d170a447455581853e5602d42c4a11199595631b9654b2a76534ca98e6ab50300ec9e5885510ae4b744219a8107dd5cf6034847f2e796a0e24185c5033e4af2cedc47f00d2579c33e841ea3571984ced4d71a80a46ac9e54d3b9a7635c44038819103e3b3a2d1c5a32dfd6a063308ea0b4ff16bcce35a7d884247f2d3dd1ab2b5969e623094b2b4ef162c1e080ef0ff61d7c2775a73918a005421193970d6e0fe41fd84b326d950fe1d580db1159438e310943e9d6316d42dc90e29d4f69cc758853b1d4d69d62c1933cb4e769cc76888091d9169ce40088151d9569c671c81131a1569be1f984ce987f327461f866f1935453e869914f21a168be1f283e10abe1352d10da2f196e688465a5a2fb45e333c40d8cc8b45f2084d175a6d8f764bdad35c2ef07ad69a61eb82ef04e9699ec359696b4cb200c6685a6387620f5ad30c49f0ba5697e0a29012b4bb0fe43175a5b9ef60a4487f4f3990ce3ce47a45a598f66473ad2bc7c31f0107f602281fcb4ab405c0a290009e733cec0a28f389d633b3429b8eb0b4a703e40635a5188f610e2cbcc46532f1693e07c9120b49b205c4028db8acc31164b305a4b88ae11440195a498a42147406b524b8086570284ac27307ad07f613381fc80f7031c03d80ac9ecf492c7b38f5d029e42527b3d24b028a05247b35a479dd23dfc12f8f6ab48b1e3c8055a43807e5f52d20c4590dd968fe22986ecb47b5cccba18594a5f30e9c97c4ed79382270c0194c47988e3b5c6604c47b47a311432f8c46b47b199c3368cbcacef1124b3b5a3b902e2014668514f8b46167c86750db996e32c43368c42a16f647406450af83fe1d8a847d0af211e43940a190b6a15f453c857814521b5423e0a8814b211d68e681c815302963d4a99fd33f20a568de82985ab209d68d61d981b09db70c4c76d5a2db45a276a669c80b19a568ce65b8cb9100232eabecc06d08fa5f62d18da23102a20046665a2f902e332ad10c815344168b64e284fd139924b6496863c9f2f27144ed84f313913e267ae8f8902963e5a0fec1fd046d5296228855c935f26bca528f40b457051c0a990be92ab11c435289549b6736cc1b583571b1136ce6d983531c8168a618981ed020d689ec17841908fa18b2c4cda2731323d72d13da272166053484a5a27828e05048705a258c321a82d11cccb199e20246695a21999e208465c4d699ad24384859814522a935a66b49095029643c2d0fcc9b193a20246504d6982a2050c85f4aa79572194a529c3b30359268e4d18a53154e0d4c4ef41ad9ad206b2d0ece9108755f860bc97e102dd52964d78f3902963d2276dc2e10eb6035a76bccc50cc2312a642cc7d1902202c6424d69a94a04d26b2cd651db63b5c6b48ed4b43714ec29c8af2acd30ebc19d4597863a) (ReplayFast.packedGroup 6 0xb2e1da899502b20e141b7837d0596655c3fc870d12fa07cc5cc834306161874506887c92fb0ed44ca82cb0ff21c34cab87fb02b20e141b7834306fa0f5c17b831712fa1874d919303149613ec54b461d8c3a379c40b8de08c3b1da416888a10c3a34c466a8d1d15330914a1f461d8ed20b44450861d19ee3714120943e8c3b1da416888a10f1a1874121943f0a0637024bec97f12fa2e64525c7090af926560f691bc859705641b783b506fa0b2c17f830b17850b2e0ac836f076a0b2c25281f3260626544bf85d50ba662543f8874a932b13ec2ea85d30af21fc454b98950e950b2e0ac836f070a26541658a4b1c4a283604186952baa0a9493049959532140c4be42cb8f621ecc3ae8159070a0dbc1a183b506fa0b2c5258e351bc233cc5ee82e70ed208fc12982d11b82249ea1f88a085971e340ac838506de187452587b10f6605641c2836f06860ed41be8de11a5e2a6c5ee8e3b04865b1427d88a11c5e50fc6e08713064e162422d4159876a0df41ea8a0d25c207cc0f6896b02b21ea416589951496378463e89271c75292e2818b86932b37946408e43124f0da481c42cb932a05643d487b10f660ed41be929925c249d41ea81ed03b625ac1e882f703e628341658927064e1c4422d855f164e2e3c84549278f6604e43d487b10f3a06e42b287f1124e609405f9acd135e2772493c1390e961d3435d86e10cb6157c5258c4b187233046398b7b048608342eb87731846249c3004a4b979a292c6859a7118322f8606d9ae2979b0d5c1a78e149497413c61385b50226343c6758d150ee6292c75d87ca859726541da929906fa49d41e882eb02b21ecc3d887a90ebe4b841ea81ed03b60bb40f98a0d179a0c9c2b28be10b12120c1658be7184240e41ab834f17a5309e82785b5216130865ba84f716ed2f9e5f385031841308e06d9634984313ec6544be797ce249428184fb1a012f9e12182450a06347a5f0c59108b60f8c2754bdf848624925e6c7a90f621ecc3ab875f0e221fc422d9a2f2b792e3e3a080bf056126561da929906fa49d41e882eb02b21d743d987b105ce0f540f681f3141a2e3c388899508b52e3e1da837d141a4a6497083d503e607b40ed83d124ea25ac17581590eba1ecc3d882e717c21ea41938565177e265422d848305962f345c78bdf2e32413a5e6cce9179a349a5efcbdf182a205c6144bdf8a062f2e6838d5b1b9e6c946594bbfb59a26565a28b1d0a0626525cdc74b0e8e128c34f42e78e1a54dcb6b865882b30ed41be929925c20f540f681db12d60f4417b81f3037228343fd99570ff21594aa5870d02b22f8461385e90dc2495c55682e717363b147068cc51a223b7429c8b8f0ede044cc8f4b9b97362efc1ab835118dd2efe82b87c3102e42c4683811319652e6e6638d131bae6c946144b8f869e0d4466342e7971e349a0acc3b506fa4a6493a83d503da076c4b599570ff21fec1e882f703e628340ac82e70dc2495c9318e2710fa2e665ee8b87902e2f9a43ec5031c49187667c8cf30a062e1a173c6f105ce18746708cf919ea2d84106892b114658e230ec2430de2187471e8be51b8e2d8406d887c8c3b090c378861d01b6140c7198dc116c221f61d593c48c3b090c3788bdf177e25fc5b083ab162624c42c188b701be2f6a173cb9b1a5e140c6994159876a0df494c92e124ea0f540f681db32ae1fe437887fb0aca0f4417b82ed03e606e450681591732187437186e110fa4bdc589858305cd21f63fd87f90dc61b840dc86f102b215943c586f105ce69d45e542e784862f1c1d38c2101b60b9c43e818d022632ac27c8cb09797506c966461d876a0df4506929925c20f540dc81f303da0f4417b99570ff21fec2b2927503b61bc40ac8b9905620ab405f809725261d3cb18860d17962c4c01892f70c3a6be25e5c20504860e9c2b2858334b22f1c3b2861d1796308406d92409843308c609881718412f2e5e583a701b60b9c43e818d022630ee63584f918d92f1e1218b61126258d406d80df178e2d8449588a3041a1dcc1694b99874e2e645c78c3b189634845d58245364d30ee61d8b670a06310a61dc34f20712e6661d8b991a56313468d4b8f971e40e2626c24512492e3e1a78351189a495c622415982b2336466b850316fd056665e8ce7171e342c6878c390dc2495c1a78d150a720564b624b8f8ed22e3c61b8d05069e1b8492b90571a1a0b443e18159915221dc0ac808d05612e3e40b8503171e495c5ca4ce799d633946739257102e33b265ecb611256228c65e8b8519d6140c6724cbd8ee60834167834f186e30e42818b64984f1fe438687fb2a961594cab8be1184e34445c885031a0d309e6138d5b1ada140c5d34c27979a309c76a8c1d1ba66c9465e4c27874e36f46ea8cc5184e0904d93ca4b01b646e26dec66d1b7a30545bc834f022642cc2dd8743209d36f66de8503196536f649282410a06373a5e6cdbd1c1a31bc5e69b25848224925f0cbe11c7e140c71a437d861e0df41e85b238af2481ad90c49f0d0e10d2d8fc71d04a61c8ad8ec6250dd12c660a88f4092c311944b084908ea31abc39f871c8c0f010435382931631180e30187510c0d313e1a88c4e9b77011c1fc4d959b2a36ead8dd8cb23a56c6658488ccb62f1684263890cb62b0a9437758a1854a6282747c4651d1d6c4e7638ec91032))))) (q (q (q (ReplayFast.packedGroup 6 0x277c4d889a713aa1e8c54c895f0b621f2a4c9c2fd0e261c34378865b1326140c6628c6318720914611893109fe4624652878519812736a2080ac93271dec4c949b5936a2c4a4bfc3b506fa05641a1836f07060e1405581ad012e0b2c4ba89b30e261c340f989cd1626025c0d683b5132a05641c2838306860df41e2896d136a26c44d389d5055e0bf44bf8205153251224e6c73f162661044f849b3810e2c4a4c9c993162526b630682ae932725b427f89c492eb063c1da837d02b20d0c1b78383070a02ac0d680970596265419387f90ebe1d5c3d8897512da6b343a5874d05525ca422d858909062dd40629417099a13c45b9497f8ee61dbc3b48cc3322e333a4bac3b50ff21ec43ab8327031e0df40ac834306de0e0c1c280ab035a025c16583cd03e625d427f82b5138925d622d85890a0613e43cb8cae831f0ed41be815906860e0c1c280ab035a025c0f981b9132a25d44e68b77186e32e46368927031e31824beca9910f3228491442b58abe0f620c7c2fd074e036c4bd88a1114621e454c8cb32a6e15940c782b510bd25ee17e96c492eb02ac4ba811302b20dbc1c181ad02723ff24bac975076a0df40ac834306de0e0c1c280ab035a025c16581f319fe157c50183d92a69249e1da837d02b20d0c1b78383070a02ac0d680970596249a4bac15906de0e0c1c280ab035a025c09c81f30982158c4ff8d0d12e714ec8204927b2ae1ec44be42cb827207cc1da89950abe0b2c19387f90eae1e74d178927140a273c59581133436401a493c5650abe04e40dc858d124e49cc27f8972924f27f44c4887d82262f822c6c96f09fe271a165c55f02721bc438687130596163429b84ff12dd14de29b90408b1b0b2c2c6897313fa68bc281877b142516364ff89d712de26dc4d989c7048a0bf4d178c230ef61e1449889dd2a8e274a165c98f163a281453f8b2b14c6036c12283a705fa09568dc96c4812f06b405583b5132a05641c2838306de0df41eb82ed062e0c6c12a808705520a8c165874b0e1a1c4c38480970b36163409c8b1326e24c841f285d30baa15943f8856125ee13043c284eb07c21ca443e8495124e23cc00092dd07da40a430e897502263ee402d90b492eb280450984fb12e521f61f09119205a187443e85ff20e921f65988a8310fa28aa493c3e10e52125447988f125ba46bc49390290c3a3ea4232809f0226427a493c3ed008240448158ffb32463e8a2c6c5773529025e0ac825505520ed41be8383015606b4151809705961d3c3a587090e261c34378808707ae0c6c18b82f705da26542c68687124e25d42289a952a4215944bf85b112f525fe4bf90eb0b7e25ea4bfd01b0b7a25ee4bd897f13262f1c6aa8ba309f6357a4c9cec1182613ec75b497f9a0a32f466b497b9d8a2f2c60a49758e220ed41eb831b05da26542c88b13240e0f941f08757311d249e3849a7516264dc499b458d8e961c243898087076a0f5c18b89950b1a69d45899321004a0214064458d876a0f5c18d899517e90b2e04383b507ae0c6c17689950946129424e858d124e1fe43af87b30f620b2c2c84927876a26541eb82ed062e0c6c04384a3094a1634493858317e9249e3a187090e1a159425284a316260f840868bbf1d0e40cc30e892713de28744bd8bdf1515249e43e8a3112ea140c514487d848608345048993124a2ce230ec9ad136e08344e9458db52a481c193875f0f624dc42778bf484ab0ed41eb8317035a265412a84a30b1a1874d4a9207064e1ec43898b132642009400e8085018518761da8995035a0f5c176831706360954251858d0c3a160c2528bf48c3b187422996108c3b129424e8591359a0f94165458d803e005c042928e85973b4c2754255876a0f5c17581ad0196031c12a8327058a178a12ac713257106b60ac838306de0ed40ed83d705da4bcc12a82cb035a6b84017858716250b2e12a871303b60ed41eb92f305da26540ac838507060dbc16587fb0b0e16042c597691626157c1f0858d139625bc27c89ce8b1b3ce4154991d34aa417a173c773041a6462165c7110e121fc498481b084ab076c1da83d7063626540ac838507060c9c3fc95c70596161c2c58757345e2332055c2e704aa076c1da83d705da26540ac838306de16343d8861d036a06c405593088c3b0ed412a82e7132a05641b785810fe20b2c54d850312fd16363fd85810b1616345ee84f717b5163627d85031c5d0b9e1da825503b60f5c18d899502b20dbc5f282e70ff616042c58e3909f238c2173c159076a09540ed83d706360dbc55292f30f662c4c165c7b10f66076c1da83d725e60c9c2c6845a84ab05641c2838306de0d0c1da837d0596187443e8de5154a33e46408e4315460bf40dd80db2d8a2284454883901fa01bc493875d0f661ec44be8dc7153238fc386953705ce6b3417582550e964934bcb82a9018925f6389832728aa0b1a493d9570ff2371c3868a991c7d21f630e83b502b20dbc1be831b249a07cc43e897d0eca1d5c3bd877932ae1fe43788a0d124e378427f8dde924f0c6c92681f302b20dbc1a1892714962a5c4508929231209146e084ff1b7d2a5e17e82d09497196c8ff492785fa370c1688245124d28363bd8cf309fe33c24bec31b0f2d21f618d83b50f2e1d5c3bd87f90e1a38d427f8e2c8c3b05641b783b5132a0b2c5f289eb17ad) (q (ReplayFast.packedGroup 6 0xd241ad8de290772ec427f85031b451f2e86885af219d1dce539881914dd1d4e3a9987116323e1a3a9d75f1ec1017e045805f2f491c262938483325918fe07380e30b31180e06d83a31159098e18382632a165ea215ac31b056a1e5a16ac76f04120b3ca8596c685970b3cd459192856b0b2c6a6877d1bfe1de47468603064218fc7258d570cb6083417d81ed34c6372c1208261111a0ad408342cb8c7e392c30181ed0efa37fc3bb8e9f0c0618fc72582cb06421d9438482d5040a01fc84a4709914224a438442cb86860d441b48e2b19420ebc16547098c7e392c30183210ef23a346ab96c10d063a6474989d107ae0ec46e5463f8efa37fc3bb8e9f0eca0be41ae82d10c06355c3bb8e9f0c7e3534349881d1d3118fe45089290e1233f43018d570eee3a7c3be8dff05f21de4746875b041a207474c867b1d2618fc12184013536579406f8e7a8e13180c19081d525d9180e3018e4b17fe1d4c67e81c10e111d4e3bd8e730eb613d473d875309fe3a123a9c0ef2d011c263be8dff0ef639cc3bb8e9f2a76228c464835d05fa0e8c1e446038efa37fc5ff877b0eee3a7c18d91ff0e1225ec453883b1226258c301875319fa0ecc0ed83d68ea739cc5ff84ff1d0a07cc3b9838302b1180e32d87791d1a1df46ff877b1ce61ddc74f87651b3e1b1c10786010c061d4c26387ca8ee72ffc6ff897b11424afc6509acf1c560ebc1eb470986860d441b48e2b19420ebc0f383d28933162424c87731d3e0e3c38447739d3a20647254711b2d24e4224cce9d1c96126440c8e9e89333a74725849910463a6224cc5890dc6126473985532d59126674e8e4b0b121c443b983791c560e7c24c8dff0ed2328418282d1114623244288cfd037a0f22428c4f31cf614045ff81d90af64bc23b9c7112071126637187290f7a0a342cd8aed15d61e0c1c587dd20ae552422e8499209e122c479899717711c467258e9d0686206474f871119420d241ad8e2b1bfe1ebc3c1882324b23a62388ce9d1c960d0c2c488191d3e1c262ab95a48d5702a416145899d3a3a144128e4a874b12dc25a942686fb0e2cb5f42dd84420b72165c1e325dd0ad606c80e3115a0eac67e42578ef2645a12ac301048608343b982cf2fda229a0e5c51b0abd06b6428809282b307cc1ea40ab876a056404b818f352a160c3d987f90e1a06b4cab856507060e14556852703e606e4055899506860df412b82b500de072c12a82cb171a2e5429c85bb20e10b2e08990070596303429c8c108597044c06f895f0f460e9460d425584aa0b2c1d2811309f2338a1d2d0070b6a4012165cce51c0e044c06d897e84ab0bf412a82cb074a16246808d0d1a0e03744bd82452371162627c8d030a724102165ccdd09f2336a12ac2fd074e044c06d818d2a5e03f20e5c3b5031e1ecccab9a950b06025c0f9899502b20e0c35583b5031e1ecc3fc870d352a160c04b81f3132a05641c181cb19662de427c8cac839702ac1d281590706063cd4a8583076a025c0f981b9035a26541c2834306fa09140e5858916fa2db45ba80df04aa0ed44ca815907060df45b682ff0e120b2a2c4cc3b01b60bf4270ca9910c603f215ac257076a056404b83cd031e112cd4a85830f661fe438684e1035a655c15a850d0e52031415485888e130bfc17d8b7b0d262d9a355cc6116d613e462f4589a07e40f422f83dd128a23cca40904689c350cc20f4257876a063c3d987f9012e6a542c181f3132a128c3a18256893b1decc2042cba3fe2dea12bd1ff17e9072e61b8c3509f22d920c7c18f24be249a0c7c159012e0ed41be834306de0e0c1c280ab035a0b2c12b83cd031e0ad4062849d0396666ca9a42b5876a2734388965c84af0aa405f89b30e95063e384818f076a0df40ac834306de0e0c1c280ab035a025c165813903e6265406082570e9a1c342af8b1323fe25c408990070a7216845a38a71048a044c803853916b224944cf4257812e02ec1da8159079a0304384818f06fa0d0c1b78383070a02ac0d682cb03e606e44ca8865056a1aac3cb83430372138403782570226162429c8873359d16266188ed905fa1dcc2c446ab8dc21a24931976f2b1d16262c48ad9186116260898539323d095e1a181b909c234545c987a30a721dbc17e82d11076258c3e586bb04ad138628184e1102e2e52270c2ff0a061da40899afd09c26b3c97c8c090f3a1fec3fc87110e7e26b4998859089c31da417f85ee856b0ed41be8343070a06e41e6886507060f341c283b506fa1e5c12b86d70e7e505c2af83270ff247c4466858908b62a24281897884af01843a58711135a0ad417a8257055d0ad627087f121160ad435544e18ff613843b148658cb601bc3ad87650eae1fec3fc85650de21c34388873f2a861644bb784eb01b2219443c892d0a062e144ba8bd2925b38544ba8cea90f35b04348958e90cb21e417e886490f325f44c983a510f2091417f82fb1362044c4af818d0ea624b443d49b197265b045bf4993970625d45e0497f8f466b8a4becc29172225d63d1895f82266b8a43cc3a5048a22b443c4709831e0ed41be815906860dbc1c18385015606b404b82cb079a26541e2897512fe1d5c3fd89b50e1225b458947098e261c444e6876513661c2438682fd1326257c0628741359a26c44d3897d13a9257e38487130e1a0304ca086bb1626) (ReplayFast.packedGroup 6 0x2bae1f283e30a0613dc4c495e515dd2b7e1f084ce95b3131cd514aa3937e2a4c1ab8ac89117120c0448525342108ae149888a8437086c115803281fb036c0e080fc95330bb49734a8980c66172538c73b0e6a4532525cc93141b0d141ae8c829413022c290941a94071d6c6d249ff83364b324fec02f026e0ddc09e49f1899e12fa4eac15d136b065caa549b38d5e11dcd5b49938b6a619a4bfc9632bbd25f6017942692f31a34aa9496381aa58fa46bc2eb05c25912431c4e9327213aa2bfcc532071104e30c8f4c8453104c2bf88d712c6410400b86d9003a08a424b845b0bd250840a488631ff9235e2bf8229092e007400b86d908b6218c312841312c64ac400e80170db2116c286857f11ae00d43de905f2c0e168488e49638afe235c31280491e86104c4da8049006a1ef47a5850f362d235e00e80170db225fa431c7ad35f51d4e2d590768e4b26cc328457f845201143128619087d1076288960684531b7c1148979083a186436c872513a911764318753029a05447a4441d932610744bc897d008a012401a86250c321b6436f85e91e8e3d0c77383ef0afe233c7a289b311b65d447a7441d9326189420e905d0dbe08a44bc897d0c22186436c857f136619444ea441d932625e4209897d008a08a401a86190db21b7c2f483ef11ae233c4a388db083a275431a89f112c6274c4d9845d1e52585c8b449f18c6a264c4bc84130c221864328857f22ea35ec8bc49d5b40235124d9c47713a510762f494210292054c0a7813f0dbe1b6430c8413083a25f44d989632442274ed8f92450e3926ce4e9897912fa1b7c4d949d3883a00648119059201e07743e79afb026d26ce3988e990fd2410a4c9c41d082612242e5497fb58611d4aa4963e92f31864822457f802e005436c8ed308e625e220ec045009200d43128619040a1b7c2f4841d0afe3c147a69073334a129c22e90631f625b541f7457f883a104c02480350032189430c85e912fe15fc83c89931f16576c7ce4993a0f2418ca10901f02924a5cb74900a92ff41e483183ef2bfa41fa2bfc97d0db21b7c392857e92c7005c36c897f26e21eb4b1f457f89021c7220ec6190db21b7cd0086250826133c11486190dbe351431a857f132610744d989628e4b007400b86110c321b64392845b2a922746291963e92f325e420c4963899e417c4b185af1cfe19bc74049b3808a104c01a80170bd20fbc46788d311b623d42638f012a365bb4adb907d20d641dc4bf941b135b1494b1f4993899e264c82e441d883a34fa4c9c96330de1076737866f1ce1104e36f822913a226b42098d450c221dfc30c934d002e1b6400e845b0e4a27c420e457f894e11cc23b93da883b1b7c11489d1135a104c6a2857f008a005c30886190db21dfc9a6841d26e227f220ec9b30ca9104e4ea89d1008a012436f841333720312209c01d002e184436c877f13a6264c20e89ad0afe27440228619082611f44fed1e9136760145fa4993883a27544be80450092184430c86d90dbe19549ed9b1f08ee031220ec9ad0afe27544e887cd003a005c31286190db217a420e899308b61474b1f4993a0c6112c22e8045009208147a698071e3e264cc0f8fea9327112c01a899300b239d4cd9441d8afe27544e887cd008a012401a80150c4a186410285e923f2107423e844b08e658fc259855d027e41cc4d98f8b1fca3c94c15916693670fbc46988f528423cdc7cc85a72b9d26c64d889b31b5620246d4499388ba4eea2bfc6190db21b7cd0086df0c32184411489d1003a005c36c96d30afe264c2a985490f9a351400c86110c3227c425f963e93e3104caa684ec93271c948f38d448aff155c00e80170db25b4c4e887d912fa012400c86190dbe264c2bf85c523ce1f8c4fe499393fe155c4ea89d10fb225f411880450092189430c86e50efe1b7c4f88d3d20aa314c4c9984113f9264e82a899314063cdc7cc8cef1eb9280e782907320c63ec4c3f98449327077c4c949f1803227c2500c5490aae509a4ffc557003a005c36c96d313a21f644be82290092006430c86df08e6172423b93db23ce35144f889fdb132687a4f8c5570a921f64a1349d593a2007400b86d90dbe2754cd284792da5275630c91e713a2011411486df13aa1214241847f27b63514839906f13df3c14cc6907e93ab007400b86110db21dfc4e9d34d08b527463bf86d90c32189400b80450c224d34b1b49b3901e20846dc49b19b6236d44058da6935b186436c86df340125f64be87a90462011400e80170c22189430c86d90dca1dfcb1f89ad252a26c44bc8529096a4cf4d4a934d15ce0ba43ef923d072201244d98170936b01247bd49b383d2078446649b188b64dc423b8438935b6964d619a5108b5264e629905492fb25f43d486110c321b643bf86df132658fa4bec7a90c221b643bf89ad0fea25f24d6c6d9003a005c3d4804500920054164971f2c7e6b0c0624993a52a0114024897f13261ea400a897d078246740624993803a005c23b845b267a0bbc32a923292ff005c00a847d083212e4a0d497daa4e007400b87f934b2547a4bcc7ad357d25d6a4883fa92e318b48f4823892c7352469f84fd1a8124961c789248247048c56f866915c524b62119396924f1ea43bb87dc924b15649d74879862e4932439c2d1037a4ab2432c2a32de5218ebaf8f3a90a3))) (q (ReplayFast.packedGroup 6 0x834d4d41b5863a01ec67f89c3063a01ec67f8025089202b40f481b51485040e3708d1081c70f841f2855519e501ee40c83c5004a11244ee8b951926038c03d8aa50f6a655c0568102836b129404c80c682070f1464983bb0f6a317c5ca896b068205840ae928a80f7038c1e28819069606d462681d318be079419283c519262e541f383e300f646641df810314a2079463582c7261e129404c80f90e9a032c37080810d3d040e6498c5f078a0efc5ca8c6b08a60a3467e84a5058e51e416280f920721d3417586ed195e040a03dcc5f03ca0f145ca844900f5074e62f81e519260f145ca84490e2601ee3b984a500f609fc528407b813201ea0dac3c51032324c0718a1307462e5418180db036a21840e9870d0e262f34122877283a708fc1f383e30cb22f3412282430ee62f4c1df930e836b20640718a1303820c0c1a583a311960f22071cc9318be0f145ca881907c6074c6408cd90b0269dc3788713154a2c443b9918b0f460d2c071899d09ea2c042529a8c81c70f145ca8c5f192616041e09537179a09140ec80e3021e06d4197809d1182227c15e41d987820764cf048c98782469218ecd2712e6206456f831d1a362a2a18ec13f18be324c68e83c5172a0d8c40c83e707c20f941f182f92d8a22844648c4d2e362c4426987570f0a655c59c8773074235ec5e992af063a2f346d18245115923261b182f92d8a228c4648c93078a2e541f083e5038e134c3ab99570ee60e841e44973827e2064228856112e62c026d4c1ef0ba936961f083e31b79349ea0c813f1a4e2b7c1b1881f103a0f141f083e31b4a36a48289079072a36c46dc8dbd894210d26dccc6b07ce0f9465692250ef22c6c2fa85fb20f66bbc8174db1903e2b5c5678aed1aae28dc4c28dab89ea2b4a6d4da1b0a762bf467f8ace9b4b04fc6938adf103a369429d8afd0d222b3a6d2c13f1a4e410226ac78909a9346e09f845107c20f9468d4da381b2037c08381d9142535ee1d082f9041a090460888a1114622b446480d901be0f2450981b90782677a6b6c4cf1601356e6568acd1592201455b4d339a0e2b344078ac09a63412c80081471e8534ae3bb8c209a4f11441f083e519e21582690cd2116a6209c5954d21903a207c5914d0d9a1a4d0a68fc31105c53476228802f0276336409b4c93992620644068b629a37247c2b04d158f020f841f284cc9a275ba45734d1187ce0f843bc86850c51341e683882710222cba5edc031003a2f6c11d4b939a222e4c5914d11904e20945a74d0f95e62c9c28084f3131e5a545854d0d9a1a2cbc4068b269a1b20944098b5e9a1728a44128a309a0f2d5c4098b229a0b0f9c1f287d09a072c6c4128b389a032c6c56d8cff87c20f8c3488bd7893e10d234bc697047128de1f283e317ad22465288a3914362934182880d10461da4659866d14ae293c1679539114e28dc44896c699fb0efc389930e99f30a4c87c4cf7878e40e267ac9290e5a2d82679c77b0999278622883e107ca27842b0881913ba33c63bd84d299df13d45874ced969e2d5c4008b5299d7202c5a74ce988a21decd174ce783e6157a5bec031003a1dfc5be4ce588a61124671c3b130ad295652a8a51102a293a670ca491452298c53f82d51655337608981bb1ff1336e0f68084998700746614cd98b022b9a614c3e707c630a266bd2b11e8533563c084d2998f331c66a8b2f10022caa66ac80b102e2d8a663cb5b16be2014593487d940a273c54d887d131d33160f983d69987079c04d4cbd87ce0f8c387919699674b04104820b150532be30a8619003a009434386e1010a67fc1c94cad995a2d8c4098b2a995b207c4038b2e98bf317c5ad8825165532ae2798b0a995300c400e8619047132863c09a8899272d7c4038b5a99070f041644c8198be206440395c716bd31be89182b71f9d31ae1f0903a98c7444c1e390ca9863318c6188a3298c728b418b8ac098c313cc5584c5f9032207c5934c4d933a20644c14c3b89e62aca61ac1db015930c640a8a3098531c343284c2785d648025ebc57909cd198e3318bd7169d308e32e8661145930863d492f698230be4d494c0d88a6112443c831734c61c9a604c4a3094a2f9c5198a31102e28a25f3c66715c92f9694c887917c3079c1cc4bdf87c20f8c0418438922b24547ba4a5d95ca2ba44008aec8ee71dcc52e4bd397a628ca5eec3e707c200c400e95530ef218ba5edc68d04652f5e3338a2c94e729b4537881514e52f365e68b4897a7287c40c8a30979b2d1440c8abc97972abc572881915d12f1e5cc8b57169e20345604bc3945a08345434bc19d6245642e090e4977f114c228831b31fa0f4a5cacb9516a62d3c40c8ac097732ee45938b2b102a2c8a5dccbb916a620845ad4bb99036205c5a74b99973220444118b5e97632ec4408881d16c52ec65ab880716a52e66566880915892e565ca8ac9102a2b125cac823103a2d6a5c9c823164d2e4618b9a62971f1fc4b1f4b8789ee2b4a5c2c9850a062b925c1d86126a527f622889fc96ff46bc46d984e8cc7198c3328a308497092c32c4b7d8f0608e25bdc61905552de65bc8a3f069a29e25bcc347068a28e25bac5b712c12dce3e686ea96db50fc446826096d76154aab4b6787c60f8421a4b59a36249b25a3cad32d2a2612598c4ff0a02357a49cc6a5304624e258ccaf31602) (q (ReplayFast.packedGroup 6 0xdb409d8aa503e6076c593855f142614e493841d3951601ec56281d306d20b3a0e9c07b158a2a2c0f981d303ae25ec4ce42cf83ce27720ebcb2700f62b1406c8b5f08a200bc0eb81e3142604dc4ee855f0a7207ac9388aa483d70ed493b41d380f62b1406c8b5f076a114401788a1257e074c4ce81d703c6284c09b89dd359e49dc55241d380f62b140f98b2708a20f840f3855f09fe35b207bc2ed07a1036603d87e501b2331c07b8ced03a6200456281eb03e6200416783af151600c400e83d507ae0dbc18b8a51146208cc1049024859f2004545879f08a20f9c01783e3154a0ea41ea82cf0706277409d830114620c5c9578c0d34c60f5c5a28a6f07661bfc509811321590c0654c83510ede0bec1818a6f04820c041eb83b314260c162f792f886030ba418c899d2d8a2284a1f830111590c0e17d8351076232f4d318b450632090c4ce96c511424afc45692f9060303745098b110af606c2167c801154a2a64545835107521dbc3cf83e507c629441808a6f076232f4d318b4505d60bdc18b8319059e0b14518899d11421bc412189650fde22b42b280dd09de2c42180c80114a209fc55242cf85ee0c5c1678209146107ae06c807b03a6200456287e5198e07ac1bf92e483d70c3c0f581f110022a944ee83d715320eccd148a13133a036c0dd830083e30c3c1d7836d07a507ae4008451005e06e40ef81f103d6284c09b899d13ba036c1808aa5075e0db419c43018f3e0f941f1835712be15942b584e71621074e06c87e501ee33b4663807b15922d6c0e98301160a0c0c24f8305063b14044d0430588a211240f89a290c7e174a181c0d90fca2972180c7e501b201ec56481d30f120b4c663830f19890b4e2298451075e69b2131c3e107ca247a0e9c0d90fca03dc67681d304c61a5452e426381b21f9407b8ced04c6331a0e9c0d90fca03dc6768cc703a6098e52e83e107c62f5a0e9ca3301b22d6c546876905fe1f9407b8ced198e0f841f1865b03a62cf41068a5d0cfa127c5a484370bae01bcaaa888d111e24a44818b610c021bc435d874a83a703643f280f719da1a1c52e40f79012200c5ad40d9806200740e980d903b2098ca0c82d3151a1dd48ff991b0cb603dc57442d381b20764131876d1006074c018801d23fe646c32d8ae101ef4b3c340823901ed098e582880315f903de07b8b3d16a62a345198b4905f6083437b8b611256228c16940f78fca1124229871d10061e7c5438b35145a2d0c17d820d0bae090c07b9695161e12a441e88a112420b3c3e2860081ef2a1c17d89992f52098c81b88a10fd603dc45640d983a627ac5748103100a34040e989eb01b207960ec8ace81b320140e983e507c62b5c8ff865b0cf61a4c56e8a210486506453d82fb041a079456984eb2d2a679406c898513f65ea41d691b883cb083417d82430ed61e7c25481e5112609820f2c5d70ea9074e3f2807b1592356c4018ac101c733fc557407b878a01ec3f288071ab6324c5d88cff15d101ee1e2807b16c6074c5ca8b5b03ca2cf4071865b0cbe30a45e640e380f62d8c0e98c5f078a2d6c18281e5167a2f2c51b8b15172a127c1f083e507c6038c38983010ee624c444984f3086a2c1434a891f17a62a3410696c681c701ec5b181d318be0f145ad830503ca2cf45e58a37162a2e5424f83e107ca0f8ca3a8aa909e610dc21a8b0500de19f434a891f179a2f4c0718a8c86032e5437887130e1a1dcc5e68245231107961e281d303ca2f2a15ec673185107960e98c5f078a2e541f083e33641074e03d81d302063484574868b1b49074e03d8b3d03a634845a981d9160a1dc45748da5259e196c3408a3328322d241808243151a175c10682612a0233d444641d987c20f9467841d380f6074c3488ae883a701ec5b181d31692253457492cf151a2cf4018801d146608e48d541d38cf630a20dac6912c9d038e3308243068a0b9a03dc81f063a01ec0da80e3195a3484cab8757260a074a071c1b5063a01ec07181d903ca33fc65e8aed146e655c3ab879d0f6a5b849828a21159e2b6c4c28ad3152a2b7418082430eda0374254839f237507960ec881d07ce0f8c5d88afd166a28dc8cc876d15c22c3c5a192cf0952308c2eb8a2d28322a1c1068c111142229c41e89130f7e18020ecc81d0ef25b840818bb115fa266451b8cee836b0c7403d881d036a076407181e5057a2ec467f8aec857b2074229844907c628dcae388c90f3a0c0c15e924702061c82181c4491b4a33fc3409384857b1bc45708a21159e2b6c569870d0eda12a4be18adc83cb4b3c57688c90eae4c1457041d9903e07620e9c1e503a506d618e807b103e06d40ecccad1a425b0415e81d383a62c6c081c10303b10af669081e58d222b5a0e9c5e9145200c400e894d185208e453f91ab163906d618e807b03a65b0418e807b03a606d414681d906c233fc0f2865b0cf60af45338a2b06020b54a0c8a82857b1dac36382bc81c70f841f2877b01c6278426642bd9442297c56e83010482082c11fc5d72a01079618e81d3036a0a3403d81d919fe253456d836115da288452f8a7b18520c0416a866115b90766346868517b9074e03d881d07ce0f945d88a6d141e28dc1d08b0f01be074c59a868d0ef228b4b709225060209044cc8aa103820d2c30188c683a7207457092cf145a50641808241150e) (ReplayFast.packedGroup 6 0x38c0e981b503622ee46638879249a0c3c11983d506860bdc17583b53426076438681bb146229445378a8b164e2d1416a8209181243f42e090c283b306d40d88cc71772038c1da81d3249a0bacd0983d506860c3c17b809710f20f9c1f194750cb209fc0ddc817145233843338b1c812f038c0da81b1198e2ee40e980968363078c0d881d907c6127c1f081b3810210da0d8c0e303a60364018801d0362098c4d283d5056a295c0f583af03e20dc41eb8a8f13ca0c5c0dd8a35046606ca0f5c0d903a6038c0d88263134a078c0ec849f056a05ec6358451005e2aac09e8cdd13ca07ac1d89a6304ca0bac07c82c283d7009422481ea856b0f540bd968f06de27f44f28cdd1555098e0f180e303a6025c01281b102f611240e980e303c6098c0f5c0ad03d509fe5528a5104fe29ba0f5c01d2b8506c60ec81e3093e038c0e981b103d634741ea82632d1e0dc40b282b5057907ae0d881d903c6127c0da80e303a603645af89a514320ecc1eb81eb059e6bfa0f5c1a70ba506c60da80e303a603640f58b5f134a28641d98a9903620b3e2bd84fb162d099606c80e303a60f5c18b8a3505d60f540da8b5f03b2114c2288031003a0f941f1953d151e5a3c1b88a5704661eec10486ed255256448198667169507ae0f180e303a609941da81eb1532098cb4799df057b27a44f6827f13e5099607181e303d6074c92683d5061e02ac1cc41e383b20f841f181e3094210da0f1c265102a078c4cc808103b1078e13280d9036a078c51b88152f75099607180d9036a078c1da81d903a601ec15e8a7307aa0f5c1a182eb05ee0c5c1878c3115160b4c13282d500de0b3c52a82a90942032a169c3e707c6196c331865516890b3e0ec81d318d601bc25082cb81f2032215ec0e303b2074c63583d5057a01bc25080cb01926bd4c8e42bd836a038c06c81e3076a074c1eb830f15161dbc1f183e723322d1403d83171862090c18c899d0cc60bdc1ea8343153200bcc8c820914aa5a3c1b789dd154a1e8c4bd88a1257e4be450980a914a507660da81d915c909960da80e301b2078c1da81d307ae0c3c5458319133a01ec18b8c3105ee0f541a1824104ca223c451897a83b3076440a8ae083c72d7c40a8b5683b306d407181d303b221e452e41d9836a038c0e981d903c6288415e8ae515ba0c245f380ab249a0f541318a43061e0d0c52f82d514f50ad62c085d084c7493417583b53425078e0da8a5c83b30364576801d004a038c0e9924d0632021463580ab094a032cd1f90b6836b038c0e980d9063606d40ec8cff249a2bb20ecc0e30636074c06c83e707c607645df83d305de0ed41d78ce525ee50645478aab0cb21d943bc835115da4b3c0f141d9836a038c18d81d301b2114c224834303b2369496786810d1650643cb87650eae078c1da87f934c61c8211fccb3145628741078a1a83c72d5c51a8b4b16822a3c36182fb041a0b2a0ecc0d915da038c18d81d3249906d60e980e3063603640da924d060106d607181d301b24bf44f582b482ab09041218a6881c701ec0ec81b503b201ec0aa8a790ede038c5608aaf1b4a4b3c345865b0d02287c55d8abd05f6083412186c3047d076603d81d3172a2b1440b8ab703b269845e541d980f62b1440b8ab702aa29e417f80d9159a15e42c08ab313ee078c54987a306a207620f1c0df00f62b145ca80d9159a0f9c1f287b5244a51d4cab86f10e1a1dcc5e683ab048a22bc497954709e62aec3c28ab083b301ec06c8acd158a205c55b8579156616041f081d930a631820ecc07b13ee2b140aa8a7905fe1dbc18289be82ab01eca0c8ac502aa2acc1318c6082ab0f941f380d900f62b340f1922528322b1440b8ab703b226fc1f1857934ee46344fb81550376260a0f1c07b03a650645628817156e07645ca84510f1215845e5849f0ba9076603d80d9159a07645588ac5146e30ea0ecc3e107ca155426a41d380f6074c0f181d9036b2adc40d8ac1036a0c844f38aae836b206c5608983036a13fc55841b5836a2aba0ecc1e300f6074c0ec80d9159a28dc55981ef156213d44c141e383e6074c06c845107ca11241f181e305e20ed41d983af05a60f2c5978aab143216543be84ef151e2c5c1a8998e83c7074c18d83d106060b3c0f181d301b227ac0558aec865f41ac7a4998720e10c0e228816b0abd078e0e98cc3020668fc18181e306fe2f6c90d8a4912ee0cbc27f8a44865f0f841f28cf2860703640e98103347e0c0ca0c83988607330c01781d717b6486c52b8d1303d50b3e0e9830319860cbc22986eb059e486a197ca491036293a181c1d306360f441c18ce908a2157c1b780d906020d0c0dc81db132a1e5c3ab92070aca0c0c54d87a310f90c0e01784510276206c2c68aa115fa49cc507430196ae206c59742cfa8322f6a0e9c1d3102e036403d82cf159a2adc1808ae70af22acc27d81ef13050c060e9881700f60b3c55b81dd00f60b3c0e98817156e06e40f4815580f627dc54987a307c226fc55192f90226230c43b81550a5e14ec2678ab0859f074c40b81b908a200bc167813f03e6331c5dc83b50156076c4ca8a49140a04dc4c7836b03d62a6c3d183a7359e21f445f85652b7e0c9ca9b8713163a091453142cf83e6079c4e741d7875e0c3c1b683d083a7036403d8ac516be0ed40e9830f07a20dfc4ee802f08a2)))) (q (q (ReplayFast.packedGroup 6 0x3f427a89a933ca272a13fcffd2072052c820402b87c20794cfe80250f5e1e7413f818f0b3605541f1903f005633fc2bd832f05a2077481e90131ffa67540a28fa520821f3407c402b87c267f4229844900562f1c39a8da50d021c74824432f865e2b1453c8a9313061d9c1a792f913222a5a197c8a317a20cbc406850113490cbe5458aa50eea0c12168ca1313ee203450c402b806200745508a87158221444cc8afd0eea0be416881c711422f1c95f92cf1b4a1a2c97c88930472283c0ee9010804b07941f083e3086e063c0aa8255178e17bc012827f08a200740158449065e1b8c04d83912d6226ba197c255004a572c0aa818f0af607945cc8bc707c20f8c2639b21067a0e44146839f01763414197457b960e2c044068ab0873f0f9c1f2877c867b00c40f28083003a08e40aa8b990f7a0cf4146839e867b00c400e823905ce08fc813402582aa09540c78bc704fe079400e988b0af6026c01283b7067a6bac00e809b03ca00c4931993f0476020c11f9024804b09540128449015a0cfc062834301064bdcd7597390efe486c4488a3e8af72bd437188770e9619f4b3b427f88a200bc09b81dd07ce0f943be845112f909563bb92f6831f07cc0ec818f02b21f642ea41d9870a0f520c7c1f3003a1efa0aac01d0c3a063c0ec815503e667b43df415583b246cc0c7861d0f521fac017815506860b9c3f0919f0aae1f8a0aac1d90f52063c3f5815504fe347412a427f8d0a07620aac1d90c3a1ea4ae58a3702aa415c827873b15fa249c39d857a83b309fc00e818f0f521fac018887903ca0764347823b0106187407c9039327e0324139809b02b6330ca4d82e796f22a4c3b68a7684ff07940ec8083031e187400e80f9327e03240b3809a83b334ac13f818f0f521fac30e973903b208fc1f383e50c060b9a17fc1e72bda0eea13fcc210f02063c1f183e702aa187449388790f521facb9c81d90d3646644b5827e83b30f9c1f097de82ab063c30e88790f521fac0f284510e521a5434386910c065ce411f815505fe1f844b5855d25c21a4c0ec8d0e8d272de43618aa483b304fc1f19109209e17040ec90c502d23db217fc155031e1ea43f581e510f21a54343823f2e72180c34883e707ca0b9e3e8923f1a1d05560c787a90fd6079443c86950d0e08fcb9c87290f7a0f9c1f281550fa20b9c0f485d485cf166c3f28d1d205a125447c890110560f1412ad1a107210556a9c818f0f521fac0f288790d2a1a1c33e861d0cb600743f0896b0aae026cb9c921b327e694c50d8a39149a28f403781f302aa2de4173418f8c3a21e432d87a90fd60794018801d111e1a5433e86870d2208e415687a90fd6229c3018451031e0f8c1a1837905fe46ccd3b86930dee0954545882514fd1a4e6858a1e84ab1bdc681825515f21a4c5a242ff8f521fac301834325ee1d9417f887307ce0f943e897ae90e729f45588af704aa28921cfd0472f6e409217fca85153e2d1455e8a0b13ae0bfc1cf8872914f0e3caf748a3913e26dc1a48a76913f0d6c1a289ba911f34ac30e87a903ca223c041889f070a1b1c68287db0baa2df405d82ae913f1ea43ee8b7d055921464288ac08c3b07941f083e30c3a020c21b488f83ca21f61f183e1086d1e7e1f083e3036518763cf887d005e1ea43f5845308a20f9c0158449047e6bac9a3888f0c3a40e4820814b284e3ff2449cbc31669223e371838f013256940bc81e70eaa1b1a43ec7a90fd621e4654902490f32d9c0f248778dc61d3a41ed091209d198e0b098ce84ff1b0c13f45ef93ca277440689be85f7198c5af85ef16ad0b9e17d82e68ff3331403d47eb87ce0f943b74773a55a463a342c1e92d75079634281e50fd61dcc695807a8ee707943b98ad68fd72abc56b881315d91dce5728b8515ae0f8c27e8acf2e362e1a342c1e50ee61fac1da89950d0a30823f5c77303ca2b5c576880b2d7a2b923dfc09b34a51e7e3bf8c208ee7025c57441e583ca025c31f8ae883cb07945728773159d1df63e885d48ee713cc2808b4683cb0f941f181e5012e2ba455f91c1130a0bb42758daa8c531b7c34386288edf1e0c3b1476d86b228f23aac7a909ab1ddc3ef449f89aa345424f46f78d862b12363cb93156e2b144108ac087930f246838ab68d870eec58c96950d2713f465546858f021ddc1dd46638cc6203c4048b268cc733ac591463f87c20f9465046038f0230822f7c80910422cba2c6c29520711606bc691488af72d3c2798b0e8a7303e47ee451381f23dd2277c2b71fa5136e17682f304f10eee58c83bb0a0213fc59343bb931e0eec4ce449f89b6262c24f898889b7136c24f84f915e5136e58584ff15dd135622883e508920f8c27384cd89d603bc2ca44a980de10ea24fc4f509e2263a03dc07b012e2b2206cc09701b22d8a1e9c4552a1d0f262cd8d32877713f457543a986b628321d3c2a909b50e8e1f29ac287430bacd35438380c6689a1b7c3611bb5074e40881d28613119cbca4303807e0fba180c321242503860708eda85ef11dccfa42d5885e36ea169c4b92c190b3e23e9ab885930ed416440978f7a025a15ec03726cd0ad6397968884cb00dc4a84263852662aa0f8c47d23c507ae397977883c70bb4c1441d988be4d620e9c72932a106ee0a297bc836b00f4a5e41b187ba144a071c4552ed9025e0188097003a) (q (ReplayFast.packedGroup 6 0x175481789bf092a1ca478d86ef01f662ba4dfc8f5108659ac78046f98b7a43fc8a08f1b20721ab4147803926a6210441f8843112a236c47a86f9273526ee49380c8936f410422f979f204926a60578fa2934b054482a49a18902473c22d499d8f7a530a4ccd8d9213d2646a338032931f0ae481c498ba286262648f90a8930b1f64373498391e6265c90a497d8e5225da4bdc5a5142d25de240845f0122285c423859b3381086e2d79a0e803b007410d405f803a017a445c01d111525ce00e8db692df0074bb84965803a4a124a8c01d2da5253e00e9acc81db0074076424d803a0932078c01d01e124ee00e9a9881cb0074072492f803a6aea493c01d23a5248600e99dc923f0074a15457d803a15f2482c01d320d240e00e98f291970074a2548c9803a500238dc01d0e35231e00e954891870074a9048c1803a514a45fc01d239122be00e8b12915b00744a748a9803a466a22dc01d08b5088e00e82228067007401948a789820ffa228c01d0dda552422848a38b0e0bfa450d84710a9227e3ec889091272854c82489188be224414699871d4628ecabb87290982166cc584891aec223cc4a2987b0e52166cb4f488f854a582a43ec03f0e6a52d21f5c4c707d521ee147938890f30aac3744629803a1cfc8e998cb0c5121de39c91a690e7119439982b72ca921862d7854490bf058c06a942890a3132c30d95f0907351eca6e96328ff3117c8ec85ff00824e3439497168fd765a41ff47bf92ce23c23d1c7c70b6a598cae7479f898e556a3cec01d23a612bc28e851f28da5272131c1a704c51e46b418d728efb1ee419f47758a1e167c2a0476d898e16bcab34767913260f237ec4bd2c7d1b1e00e8a23090a02241fd83f90c266acc9869b0a895f007435791d30e7e121404398f3095e632c32186e70cfb680c3a842bb831a19f215cc28f09ed037e01c845f07ba23cc47891af11b62dfc8da948b2dda557cb2582b90dfa0aec06f825d116a2ccc363418d8072016422f83dd11e623c447a91af11b6210c8da948b2dda557c03a82450756037c12e8861116e21ec498863d0bb222d4abf851103191bde5bf98d48d8f2184288997a8d8700dcbd84685806e1a12349c43d32511a461da95268d1f5454122964b32f21a1e1838b6c8d0b537cbd84683a8b6273233ec45f2ae118fe22f97172ab62514bab95152c96175c3b888f50486210ca8083072b6118a615595068c3b634caaf4603ae2e556c3b893e08be307e414986a729265e422f7d5f109825bcc376813f316915eeb919375284914f6a6796d0895f0074357848501126c6c9ef43df80a6119401c964d32f2123ca95825b04ba23cc4788997112a46bc04f80db0756217c0fc82930d4e558436686cb0f461dac2f8890507be004c257948089ef0adcd3d9388893f1d6c2964453854e4fcca74843c88a308dc11a81ff0f121d8a224cdef1c122034705441b8f12347a20bc2b72b41070639e92aa837f4e4c9b941bd837e07140e081bd16ed101e25c84bb28362a9a1f3c78526610f9621183e3b1f61914b3343e18f861cec1f084c107c61b34221844509224c7429e43e3927624f48ed88f931ca14f21f0c73b2be217a43c8947c8793447407c8fd687770f1c0a18c8c873f4104263903a86eb53b41ba97fc86fb15542a9839a8007016c23593a5000650b219ed4c531510cbe00e947531e62b9a18ed2bb018d0c563418c0e85ff007499e999b0ff50bee74492451a890b9e1ee850f26dd0b46168814125f50b4620d8ff884ab1094af3423f88e6108420c9931082d079639c8b5c8367450c12f9100831f128c3a44113852e40e2081c29d2071036663791b4812f31bcba9401d803a31aa03dc45f30f6531c2034031807665e2015c8f11289007600e807b012e00ac00e8031352e2d6a018c01d00622cac1f283e302062c54af280d8820700c400e84f71655036628189a08063007401581e5012e044cd4b8b5b134213ec58a8a3701b100ae018801d0056025c081402b80620794015811389421e7a018c01d0062025c582831b076a1fe44ca81128207040c5ad415584921c82089c9a109fe2caa081c31d160903f6c7a96da8063007406c402b87ca0f8c3618b1907762c9c27895e51621007600e802b03ca128425182fb184200c400e802b03ca128c25086c705f61e043eb82ff294900c600e802b03ca128425186c71a2a57d41dd402bad7a1ddc610801d0056128c0f2402b803a0f2425081e4804b020c13c401d806200740f28155004a00ac68683c9253a1a4408180fd129a21dc11c823f05ce1d3cd75902681fb1ebc12a402b80560e1c970402b804a0f841f2802b19aa5292015c1e507c20f8c0d9802502aa127a012c025283200ac1c59287004a0794a0c802b06fa1e0c0aa845308920bac174830f178e21dc07e86e30cfa03e49168b9a805f413c51d8f40805707940aa80250d0a0c540159289178d00ae017801d2512026c3c1845107ce00c41f28cff01fa17bc0c7802b046e0b941ba813b0fa23ce40ee82d1065e20345528a5102262ce2197caab14ae2d04089c11304163fea18ac02503ca1e7c31f92890f06260c55883150a022b120c7c69517bd03f61f383e10c5100ae51a8a31101a287a012c68503ca1e7c1f083e3031e009401587af33fa271c4db89bf12de1dd444f82f9152e22a441c887d00de) (ReplayFast.packedGroup 6 0x20b20c0c2cd29320602166cfe3095e458a0abd033059a16f449588e102ae505c50748e189ba012c07d92db11c223f428284c107fe185c81a492ba22212bc7e542cd859a442a45bc309202622dc4958931131e012c04388c30d46120428d970511e623c44cb8957261a0ffc149873b2655263eb8288f1235e648c0fc8293213e058c50f4931a06640a404e848912620322495c8b7010e240c1849065013a021c4818489019264a42189148916f404c1849025091222dc49580c91fb224c621899289257404c8129ad9015e3bda45bdad9030122860578f148dff02bc21e4309a0260c2437f887580b650c4821411f90d6225408f46ff86121bfc3fc90248dff021c48190468613404c18486ff2066608c4eb46ffa0265e6c24488b71f450c26809887511420c24a7886fe8613010424488b706123ebcaeb88f325ba0fb426085d32a050c2624488b7035e3ebc2d695d711e623c496e88e906121be42e98cf707aa4a4467d48b7895e03e2184c3091f7d22860438903091203e47d94875a06621d42578fa290eb0fa42448a0c9063050c450482d815e3c9237fca1d1e090b362578fc682af3c4c2578eee81b3098c0ab80d91072286c4e34103851a5704081418193ce3bea06cd01303020b3481b9ad91e12036427986bb0086452c856961d08625c140b196852e3a23c426491af26da522c0bd97750d1f0cd415644f393fa5c1206cc09d2e0a23c48d780d8859b404c81b9ad91f6a3c220c0c18110720b32186d59700761a3a166c4890d7603e40c1d5971f450606bcd903682af411c03dc26313d201ec0c0815700b6060c0259937131e40cca0b8f108307016c87c8f15008664dc4c7418182ae419c4e58f0882af01bc4fd407b84c627a45108157204a0104809805b1dee010cc9b85bd2e0a01ec47988f911e24b7448091af11b62dfc1f691b52ba213cc37f8cf71059055e13190370082404c02d809d0a5e0f745158043326e33dc2de99d530f601ec0be8183030223cc47888fb13ae4b748d788db11060fb48da95d10986091427a84f32312073c495893110ea20c445b8157105e0b34103830c9457122406449fda9ba648a4f4c9e9145627f47ed80af1e0d28ae81a89e993d240924ebc0412e1e577236dc6db13ad27a64f48a2494533f9ca0b8ff6944b286c77b49e9a02653c4512904505520f5401c806f091227a42e981050b7a03ec9c78beb078e414a512d01329e2411481d804b0c2e2144af896f30992503c9d549e980de122481d80c913d2284a510d4f12025284e0438a058a36120c22d49e98c2e275ea7295f0937f25249b446f98fb20aa4c9b816d006a61f2289c7d902da072a131c6f904c6144c04e98ea8a271be41318f7f0df2098c79789d70a2610c48098a050b6e27a437c826308be0f7424494d511e623c444a89bf14263e0c7b5921b055e07e435397911b320a2415985cd064a5da2509cf6b24365184a218f7d056666224dfc45f29aa23cc1ee8f530a225202289ca0513d21be413190130a263cc44df8f348a27122437c82630a25275e80986f904c6275a502c6f904c63dea4f4c6f904c63e0214ec0eb0279098e8098263140a411c14e8a2113d216dc14983e093d3636481984312c3a425c2f4971d00b616dc35389e113d2409c0b091012de666c414699c7142644124f4c6a7052e27a2510ca1b04c528760578fd8943702bc7d2429da08e404c502826308be286c8129a0d143a288481c829d0e761f242db967911e624244cb93829443058467c81f90d4e278488e96db143f23cc4788895235e5584a458325306528768098a1b00b61afc84f4a1b942a02bc7e789bf8bfe26fa50ac489142a43e250cc4c72f91285607c8fa29427284c0bd9ada9427182c24488bf09021adc1f3943a941f02bc7e64a0d9f9a03e48854a0584c6404c502907920f6283487f873b2c3a17a414986a70d9624f447c9704941b41ec817873b14175e4c88d48a1b24605f44504a0584c602bc7d649fdb5b2404a131c26313f712244f5c09d019127a63e4804b2e3a0fec26085e9243e5f224f0c45f139f0f7428788ef30b1098e80989cf0b6e117c1ee89e113d227ac0f5962d11e623c477a8ef1112a0f74785946127fa3c74286848304c527de29389f387b265a435c845a93d7404c22f8ef52b1227ac79149ed8f924a024f5c89508be0f740fc82930d4e5e44ab094b12afe0acc1928eed1e165da478e49e9a0263c1c4f0dad920491a3e02d96330e5e23c4a9591af0d1e522a4eec019294d267609f84c1133926feb9380412e1d26ee24088c7134126de5bf883e8df326dc37c89bf1376637c4f08f429377404c4dd89dd202602bc7ec898ba90663644c549dd8d5e117c39f941729aa23c44ee89e7815e3f3a4eed4832812120488e49bb8912277421e911f23fa5c744dd89e58c426aba4eec087202616dc357845f0e7e5354479890913ba012c30b94e931c2501c1ff82a90f7a143428784c133a2530c0a8905293bb404c87c9ad91e2926fe4db89bf139f43fc8099ad91e011be64db90130df2273c4eb89dd13c3505c7bf49dda02626dc37c89cf1ee9275e79e9ad91dd1273e22f9013138e40eca0b94d511e246bc8a580af28f63f624e5d417210d271e809902513876b6477b46f99ef61be44dfd11b282e44f237cc489227a446c02586170b7a1be415498cf020a))) (q (ReplayFast.packedGroup 6 0x1bde05d86f6938f40ec4e1d41720891bde0dc86f6933b06e44ce46f79dee117c4ce86f7091e037c81246f788be1bda4cec45f2ae2063481248fd91fa41024c7c6af0d6e1204376845b071a1f5429190af047523f647e901308be53544c588f3121216dc4c780af31c63e7a4c7c08d080223f40d5901308be5354a5788f3121255f4779498bb1b23ff24c2c39f2ab524c635d892b8912244e07c8fa48ff3409482487f9208523f682097d10d7b02ec77b456788be4322015c03b00b20f742b395cd2a460fbc8d786bd0055238e35188c291c3240c8a1479d811a10040d580b10d1f1a3c0dc845f07ba238477d879d28f60adc35688552afe52c444a90f9223a427c9cd815b032e0a347b99a8091c35f4477b48b980b2475c4208885296d22de2db87390c5122867e28ef129a23f6a418c50d08b520b62fd89d687d717d41f547c18d6e1f7a3ced6db031a43e235bc4810d6d1dae292845a8c733c44778805b09ed181602c84f68b0344148a082bb85763f720d8c1b12d0e012410290131232411c3ce9685051a3bdc1f4845f07ba4124397963311c652eca8a88f311e21dac81c863911b618143e0955f12261604a4047c9890662ea3cecef7209258cc479889520723ff414b832933e253ca0d8c4890dfe06c406446ffa0265774b438cf7283a04fc47d88830b7a073c0f5c0fb1ded06ae0ab81ab03d63cfa35fc157035607acc6f450b8b7a142a0f5d041202607ac37f904513f65b6ccc1903b11e246bca45817b11e6242435389e10b6e016c35f879d143240e23cec26f0c1a0a8c7fe81612086552cd40833501aa5dcc9fa46ffa02641040f586ff208a117ca6a88f3121216dc30f95f109825df4be490392e6e3ff237fca1b03d61aec81d848905951bee14b88308d2b00ecb264581895622e20f5c581210a160480981eb13161a548c0805b286245f448f84f3217d1ade29286b708b5114e357941d0c4a4f444ce96a083d707ac7d896291f6507ae80981eb0b6e117c2298581210a1abc49382a7283a4f44d8e850d027e13043949ab48b0358a48234453a02607ac37d80af2026117ca6a88f3121216dc378820508a61abc49382a7283a143409f85410f7a1bac3948f0511e2236cb76858120c51beeb1484538912693a0f5c1eb1fe258a47f741eb815e07ac244869508a6460234ad62920f507ae34a80af03d51a56c8e915e83d758a40f58f2a8c5318a437d97c88d1f3ea4be88eec835706ac820901320925c9c47891af28f63e920f5d4f122b906ae0ab83dd202606ac0f5868f0b6e1a547a7962d11e251847a5469582ae06ac0f586951efe1224c738f808d2b404c3478157035607ac7a58f7508be5c9c47888db313e5572347c15703563d240f5d013208216dc0f5868f0e5e58b447890430a1e629488a468fa0264104b01972711e2236c96d904283d741040f5868f0d2a1bfc8a44695b3061a54790468f83d6404c82083dd091201bcb9388f10d1e1e749b5946123051e76b9388f111b61a5496d90808d2b187c74884c1283a04fc91590428d1f404cb9388f111b601bc244868f26d6461a347c68f25b64612347c61f1d221304a0e813f2456420a0f5d041202607ac34781eb114202bcb9388f133ee3c0a347d01307ba1224b9388f10d2a1a3ca3094f122c11a561ee80f928c2458a347c45f20265c9c479890907ba0a9ca0e8619027e1a3cb6487bd2c165a8439486a329b51a3ea78906083d7580c0f598d12e4d160601d845f2c96090c30141eba9e245920d5c15703563cfa0d8c48901f240ea0d5c1ab202606c40f581b1015e3c7a0f5d78d08be0f74244806f128a23cc48489970b0241e42db949d0bd218a4843905503d65cdc80546298f926ba44f641b18b02187c748845f0b7a1234479890909821aec241808920825df41ec99690d72116c28685270362403a2c0c6bb323a40ea0d5c4890c5206ac83185810d1e23822c0d0130c5206ac831848900de03ec21e93f30e921604b0a41aba02618a40d5845f1142187ccc1927f1d223c1c2608489054e507409f8f0129861ef4b50960b0d661a542ea823507a61e24cbe41aba02616f424180890f3a187c74884c1035641ecb9388f312125df44fb900c8357187c74884c10b7a0a9ca0e813f105a125439486e90dde1acc35887810c3e12243b184b3116e069c0d481ab02e608f4c0148b78baa2d42416c0fb0b7a120c22f848911e223d447d88db108623b4441955f2dda01dc28581cd09b218d412c878d02f64cbc34d80ad0baa66aa3ced01301f641940378489086e0a9c30c905f2e4e23c447a88db10865bb403b863504b21a7ca0c82348dff1224347c6ff27e518a6057901329e23bda184c60b0c366c0a0c0c6af0e7e060449342638112240c07c41818c5256a44c241579e7e0366131901301b20c2445b8157059a1e740c0948335b23c0ca4191432e0a23c48d7948b02f6648ca41804b0d762144218961d2e3a182c26490a70ec65a1434797768f3b520c81842cd9436404c4e188b7202626a42de845f091a23c446d8ef525b640c20abc8b70612404c0ab8181290642048099483059a41fa0c0d48320c1055e45b83092026055c0c0882d0f3a460c7fa949911c302bc796479d9f621224057879c905b404c18488b702ae0604d6c82cd1f6602bc78382cd891212bca0b80c8830306047f291612932) (q (ReplayFast.packedGroup 6 0x1a8c39d845f091e23cc4cb97808c1b114c05d88752025145e22984010176404c04681570a2e1834881882d2241183628b80df08a602ec200808d02ae196c809802b02c6010c04d805b010e16f4a4191450c1a453446f99c526f5183646193170d6a0ab41ff857ba8c65baa28bc0df08a602ec200808d02ae016c58688f3132e404ca1895170056058c021809b051a021c81290492086238c43b44f38aba157c3c09875284d114e82381ab0749111ec9785c5032e552c07599908357037c015809d091203240438401035664bc46185c5032e03ac5a841aba5d2410a06fd04109e6037c046845f08021bdc0578453202606aca6a88f1235e236c7d298592cca111a229c0bb01bf114c046845f0802037c80986bf0b6e123481d94af1ded037e06f86f702b65074279845320ca5f4478344f381be1bdcb9b84f288a7023420085170af602ec0d5901301be286c22f85b7091a23c446d9665208e114c824458181aa04f22bdc51701be15ec37b85810912032477b845f2a32411c4f490488a2f023420080df0a2e02ec0d58b0d11e624248098997116e183228bc401011a145c35f8b0d11e624248098997116e037c306c6f72e6e40e2302c50f0b3e598cb1d457b8af6037c015808d080206ac2c0c15b13f915ee04684010356145e06f816709e7117c81c873b0f21037e82080df14364094279845f0a2e404ca6a88f51086278228bd0250a2e13cc06f802b01623ecc77695190af6247c824457ba84a210c47a96d11fad145e27980df08be145c80985b72c4a13cc06f89a90a2e404c06c8f108a2f1aec05880bb114113ce06f808d0802262c0d5418d923e41da06fc18d01be404c02d802b2862100404681ab00b6545c223d049208e0f8648f9042857740dc81a891f20610636046840101be06ac8098739031a0aec505902e857716dc22f962520490636046840101be06ac8208b0d11e6265c4849013005622dc0c681612071063680985b72de60a341f040df831a037c58688f3132e21bc05d87f881bf1af40c68447208206e481282bb01be58ca15dc1b9013a0aea223c6bd20821bc44ce43a5907241220c6c18d074a111ca8c9048888f0e940c6805b0176545c79143a5831a00ac0ad81b9074a111cb79828d013a16043029024888f145c1d2c18d0056056c04e844701765bcc14686391e450636015815b031a1af41d296f3051a409402d845f0072475c12f8f5503f252fa1d2c06f0af5063630683a5208e012c378802b02b606e448f87c109e641e48199143031a5b42306c3a50a2f4104037879c874b00ac0ad8447009602ec7908f1f0d5e1f041d244f38d5e0e9639f804b0c2e63841ff8781074a1342223c09d01761a3c780411d9446183430f9b0307fd00ae7fe84f3005606e408e88f701b25a1c81c81430df65a1c81c806f0d76117c24483dd08023e9407c84472076145c82188b90cb6546434990489173012404389ed208903660dc808d08020364437d4d120491fe678886a7052621da279ca2509e600aa37fc3df220900ae47b90130176047435d898b00b600aca8b8b0d0e726b4447a9a1902f6061c42184d911fa50944e596872092410c186c169010e1bfa015c05b11ee404c0b480bb023a0f7477b802b20920c3435296332076548c47996f32086265c1469811155900ae80988f7010e00ac81d93b320864c5caa0402b8de223dc05d8ef702d2047435d808700561fe482196870dff5504240896515590476823886f009623dcc9b90391172246437f8087204a16f408e904312064124399849511e6225448b486fa08e21bc37f88b9015e23dc0438fa500b650c4a8b8a0e943317ecbaa4a0da076409402097010bf64124baa8a0c90df411c47b88b90dfe15ecb4390390286021c81d8ef700760ca443795192e9e283e8248a0d9206410a2bdd03b1dee15ec81246ff8dfe22e40dc8401011a055c47b89f79232411a37fc48913ee27ec50d88b90372100404681570dfe23da4fbc4f3117323dc809816913ee28344fe8489080202ec32d949d0bd205a4b79828d0d7a22e48124a0d91ee404c0b489fd11ee27dc0258a0d207264dc8234a0da02602c47d2805b11ee27dc0258087208a409482388510c2e0ffc9d984c90572410cce1904893fb507482349fbb49e3f6a4fbd013131623dc80986bd207600ec22f93b32086550428d84c12c42556c4679ac916fe120482449ed8362187c98b83fe939740dc9b0903091fb3c249b08f0291ef1bdc820416782ce219246fc7390e664532437c05908be21b4437884311be23dc03a96ed0cca123a3e0c167319d1efe3c395f08def1bdc7fe8a1b31b202ec80946f78dee23f422f83dd139640ec7fe8ef70a22546482487bf1f4a27a43e047bf93963bdca8c90491ffa144447e903b0dee117c1ee87bf0f83411c586948111e51efec6c90130092021ca0e82a70c4a1abc09f816727625a843df87c1208527a622980b12025272e37b88fd08be40ec7fe90450a22187c74885af2ae2130447989090a7e04fcb3a827e8def023420086f71396404c0d58a1b08be535447a8843204a2786a128ef693af02d47d249cb8dee262e0588fa48def1bdc4c590128def1bdc05d89ca8f7f1efcb6849cb93964094a688ef69397016ca8b845f204a3ff477b9047209200e412f8f5523ae1abcadd8729107e061ca0484812085) (ReplayFast.packedGroup 6 0x3eea299c6e70dda1ca414681ac88076af464642458d5e189415286ed0f7a4f4402293b10982404c35e8fad09a212d449341118222419408882448597027424484028223411c088853301be227c44880df113e027c22f90390a6e3f7414a82cb147514de30c93c3051a1832088c11120ca0444122c5330cb6271a088d04701be00fc04f853304de196c022820508be0f7430c868f00b62daca34813f051a4fd411b81f70a6e46bc46d882f236a522cab982b3048a05ec08886350c061ca4a8393c7026e5b9c856453781be2dac46788f1260214dcc3d468f916e275c8094533a07614cc347904701be227c448c58d28d11a3e299848913f6037c44f88910d1e3f648a59039011202d424289270d5e404c1ea89510aa233dc0a696728d1f037c44f90390e7a0a54cc34533a0761a3c82290410e7a037c5b5803f08be0f744a295a7330e556c4788533050222c2347c8b920261a3c05a8fa88d1f02d406f845f007e1a3a45cd03b116f037cab7904091431f64d8a4879854a616a3fcc7f9207121de511804d07fe5f34a7048758f1e3af2439c089059921be2fa84c72b2920e605a8ee8905b167cc1047f98a22239a3d0c15d066a04e23cec4c927a11e4628d99328ed70064aec46fb8d661daa37bc6b12f991bd625c84e68db71cf493d46bfb2d2194204fc09f01bd17ce240859908aa1c9a2f5c8f3132e6bca202c28d012507ee22f83dd0e722c3414c86a711e623c4a5988b5132e046446d8001242a1b2c20287a10be617ac0fd409f813e4092201c1b9018d027e04f873d08be100a15dc2bb1ff51af60a794c28c7317a4181457b904a37c228bc0cd2ad50a6e8d6922e813f037c812809f0af60a6c01f845f0c72145c01f845f2aba539c78d44539fae240c7ee429b813e15ec35e9469053640e401f845f2aba227c22946bd8af6027c35e90130d7e55bc015845f0b82696c51d46bf88be22443ec90390536610a35ec57b013e00fc22f8639016a1a3a349c03f2f9d1a3eaae8fd48c73117c44887d920720a6c306c5bb147515ee04f883507d200ac24489fb243651a22b4c6af10f1145eaae84538056696a04fc02b1e7e027c2299048880700f42014453a04a117c01e873508070a44a5941578806117c2d7848d11e20f74599409f8056117c06f809f02ae43e488f8453223606042b4912088a743e4184c03d0af5055e2428089204a00f428b8453061215a48a486af12064fec8a1851f0a3a055ca36828d0536616c81c4309808e10c41844453811200ac2b484530302240c4f744538056114c7904569807a0a7c39d94b48a2f409401e845f0a2e15a489e857b8b5e5a622b4c03d016a505c80985bd142e123414f88f3227e2124a7b4517a08a00f422f85171e3616bc50b828d053e53a479045178522539a229d21b29cd027e06f809f08be3f3c7e28fd9007a114c2dd8a1688a70a3414f94e91fb50c26242808907f20c241fd42cb8b7a06c605a901282af117c4bd40df80563cfa04fd045013e00ac06f81b10596114c87c912125d200f4357873f223a055c4bb4453813e037c0d882cb277e4ba487c911d007a25f4c7f42cb8862011c1fc84c92c3a186c97482cb202605d4ce190428597132420090430a3612042e2936d0fe225744ff858e8363037c04f802b1eea10c402383f90992587430d941700564ba47be99c3243a0abc52041ab805663b20abc28d2d2e245204fc09f227a027c0ab80df2236505c89f90ff053e00f4c0d409f82ae117c04f9033007a4ba48a185af2db6285c479829f10924524c828988813f055c06f845f013e43e401e85af142e0a7c4e39120813f505c823809f2049055e06f805b0056117c20081571eea3dfc7bd94171f024ba47be84810b5e5b6c47988f911e2265c48091af11b60284ab982b30c6a695c39d82cb0e4e06c43f881ab03de255a165c6a324361b320d8c8db2ae618d4ae884d9090210c4a0b94090e4e1f943f88829035613ec4ab81b12b962ff20d8c43107fa4db434489dd097d06ae291936d2c39037e244802b01b30274062409fadba547203dc521274500ae04f8a1b0356037c0158163011a100416580b101b21aeca0e807b20923bdc8e2902481b30b2c05890130356037c82390491dee0364a8c81b0835706ac05782cb813e3e920d5c09f01be00ac29084530356122428b82cb2075145e04f898a8357027c06f802b0a4206ac229c9271f4906ae06f802b02c65bcc025809f0a42021c2448401131603240d5977b090a288c22d84530cb6527410e803301aa4c2a229c087090a012c22942cd890a0b343634453823a4112223c7c103ba1bd21d2c1630a4262242af86dd1ee6509a166c11d087906ae06f802b0a42021c24481630192121422d86b52de6027c20082cd055a196ca4e93910af5027e22981ab01be00ac0b183a5283a1aec043808d0802027c8098a0d00f5027e20080df00560e9404f904302c65ca4223409f8356027406f802b0a42021c24484010aca16ac243845b0d4661ec02d845f07ba23cc47891af11b6027c2b495d088a706ac06f802b02c60e94a0e86bb013a023424484012de6114c14680bb00f64094439904883570e940d5802b0176404c48f94832085114e2908163009664dcb7980870db6032422d8447090d0e9682383a501be145cb4390390056058c229804301360a34043860d1186)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3fa24b1c96300f520b647989091059271eb9880df0ff6274a4e1c06101a600ca299c5230a660ffa03dc15f00f526a615297349343231c927499d8f9e14b24c5c6ef2a0e53224c4c80d199925f62908926922f057c29089170dcd25de0a58f5692af190c2ec494b8d6e4aa49e1494590423242269c785310a134a498c2a92d2d24a60c29282922f1f4c3e6984d284d23f60a3900490fb016c43e48f788966a5439148e7811a031a471d3ff0301237eb558ae2917347041749526916f03c4276489f8342248a448c6811199223635b89a090fb60249eb4873807a50b2430d90529ee3fe2417c96b2941098635793b104c21bb235ec7c101911a4e0a799968d1f068c0d281fd269e5e74b9a45878e26161c2f1463dae6218f2342d48f349519a629685e5097a00ca0fdc1fb275e4f4231fc38f2fcd18f6cf1852d0eb618ba30ec081119917ce3d487de8bb365cc3904567b61257c22a1c5290a6f1144af88533ac0a1b9a04fc2a7013d12b6373849f918e127c3ef44ab9d8e128474a4451811651bc22d430784be440a15ec0830469055e0ab95f084fb312462286691895098646387de848b17940fbc033035712f406b4157b5621b9a08bc48501121c4c17f83c106390456493888b13a103f6cb495f081bf0bbc9229232819f004c81f409f8c4a4732009c0df048a1a14823845f048a037c009827d022a49b42478729051a06ac04f93d1363a539404f81ab27a2091406f801304fa49b4146862508be045424787290dde1e04d8e86b30d5e12342cd848909a212cc1e9908a8027411c04f81ab01fa187c32d8157048a037c009872920820a0481c829529cd004e06f8245006e016404f81ab009a081422f83dd26aa252c24795152966096447988f111ea090c146823711b6210c0fb955f00e6004c18380dd095a09844468929019e045c45893fd0bb218f207ec0fd0579100646f914881fb055c0d580fd013e1224200845102ae027c0d580fd091262dcb5c804d0912100483d82cd1f651146255804d20f621cc7d941fb8d5e0a94d8e4157848a117c29983dd08be037c122803703f6055a15ec401035603f404f848926d6091484495192109055e06f845102a6052409f82bd048a117ca7d9013006e06ac04f9049208e3e947fe90390c4a064c152815720865cac2b39a808a63172c0fa42bd87ba117c06f8245006e0af40fdc1fb05321a9cbd88a170a62211a15ec24508be0af4299c27d022a55c2255c1ab048a12ac06f42bd857a06ac12280df208e12aea74828d29cd11460fd8244857b0af43948450857b027c06f81ab048a12ac297845f208e4f4435784c1363a0a34152926d2822213494b8fb123b60af2255c625208d114606f8245006e027c0d5804d08be4d544a594b304b205241468ffd208e3e94045862527a21abc49384850a5211421d5cef902a63c0215ec6af124e150c29942818c4a228213ec0df00b2027c102845f108e212c42488db108623ccb0b9243091e199415e411581be49b4994803700b2117c1ee88f311e223d48d788db108646d4a45955f248601cc12080db07560c1c140827d116a20bc2558115299506ae81d81ab048a117c30e80df006e2124bd841ab8a6e027407e81aa8a6f091422f861d048a037c01b809f040a18fc2f988492b5e5c4c12280df25ba0c0c2f488492b5e0a3439485372a0e601c2cd97d330f5187642088dd11e61874ad845f381be14dc44f848913f5159e12c93f487c31cf489e424581fa3bda0fdd99301bd06b688f80f91fb103f607e802b0d76037c24490450e722c3447c88f1120246bc46d81ad1f4a46d4a459599343255cc97482b302f6412426c8635208617ccca087e516a2166c3c788290f8607ea0d6d0450056091406f81ad161a23cc42480df03f65ec40008566848b091407ec0fd2806027a122c02b048a21244798b0d2089091606f81118532024a07ed03b01fa00ac06f829928d103f681d89310057411c04f80fd282e4f4431283e90056044437880df08be12244e387332a2e53940009af727f103f601581112076037c44f858d10f900ae29b9417048a044401583e1203e02d407e43e181be091408883e1202656644eb4537a08240ec34980de87c3053c82040fda0f203f47d84245848a04441f089c2848b091481d43e181be545ca8d80012989091606f818d873e4b42088c111031a411a0d6c14f036106361229049013e505c9e88625008a037c3578537031a6c3c81c81ad028e3ff497483e0835b037c22f85330ab2154c822878f0b7632da0c6c53701be40e40d68153028e4294974818c835b14dc81c941701be117c347913d052a1cf40d6468f8d5e027c06f868f0e526c7414696dd01251a3e04f93d1098225144798909132514de357809f27a2189402282a510f26c7437693b10e521ef44a288f1235e522c0bd84c101be134425a84b70a6e04fc09b8ffd0292410229bc94511e624244309040848b027c122862527a2412406f809f0056117c357887913ae1abc24490130a6e180e49380c68a6f14842a68fff0a650916824809f27a2130431280df08be091481c8603202602d47ea853702a616bc3de92228c0740e435793d1098218940a685330f7a1af48204245813e037c22f89d7048914de35780df08be1b9c37685330e520a344a294b311e2000446d8a9d1f4e054c0a38fed123e) (q (ReplayFast.packedGroup 6 0x21a44818861223653dc42488f3038121a641e911d213e5fd4adb476d8a2205243b6483d8d5e4fecd8889e48c1b098caa181bb028a022441e860d10da240c7bd8041037216dc434972311aa476cabe8f5290db183441e82632a863d34b9188d311ea5e62434cf67211918361318145011218344308f748c1b05141319543090a0224357860d1ee921860238a36907b051405a8f5e8c1b474421293fb04aa0b3c25a89dc84c706ec0a280cf0c1a21844e8883d04c6404c020912705a221b2430c1450c1a06ec04480cf1e8a00f441e89032026445c89382d1008e52442db886107fe4b5484e483d819e18348098f45007a44a4bd185ad13da285a306c0b5028906ee0a280b512fa051c0dd860d034e4ae41598f3f107a696cad7884f1132625a306c1bb0082051c0a2897d0c1a21a4aa18f7f341644f2436c5b7211921a602093b911b2234c96a88f5242e53dcbcc460d828a25f430681ba907b16dc0209a088c1b033c02091272f4655720ddc6af117e051c0a284850d5e06ec50e897d223a446c5128f748377033c4be91271eee5e8cc5f41b18522683a0a3c1b1028b051487e81450f76550c89a88690f7605140a38a090c1a28348518043326e021c481904f22665f5cbda886c828f051c0a29070828f220402188690c1a05140a38961107a259c84d81bb1f9120f609f98cf1079259e43480410f761abc440808726e21434a4a860c92c3051487e860d028a220448a904f02a21eec357808726e21434a4b8868910321a40a287bb2a8622048868f8f145a45da440c8690c1a05143dd954311025b0c7c9488190d218340a2888112c24c647b74881828a22024b0c8690bf650840a28f469103053c7a34869828a1eec50689e120b9168e42691db1102211c474814f030a11bc2d193c08c1b05140a39018828b1eecaa18147141a021c4b0860d028a240c7e088691fb1051630689610f761abc506808726e21434aa181471f82259c8198fef008226447de81450ed92646aa1903300821abc04393710a1a24547ef81510ed9259e0a389610c1a3f044b38fc51faa3edc0208a0e92cf247c434cfc514423f5a306c7bb141a021c0219543132264dc481899910d2282485491430c1a40e2434c9990f7626445048a0d010e240c021993712c21abc9b8850d08ca40e44b390a7220205f40a19723119e46bc434958292cf575c47988f125ba5c8c84b814312cd26660a387bb13222834043890312c22664aa190d49333430cd0b90d2932325843dd9543132240cc02096f720f126464c889611332119450f85bd13fa43fa50fd8d91676298484b4999932225843dd86af141a021c9b8850d122a247c81c89992276288487f499996760544a42499188ca25843dd9543028e2644819979f21e126464b087bb0d5e283404393710a1a051c4c88ff921a2430c0209a5f0ed926464b08147123e43448618a1f21a525863dd8a0d12c227847d449618f761abc506808726e2051c4b09b1121961abc04393713622240c02199371412447481c860d213d258650687bb2a86278488f81470f76283451a89e11322245439e905f0b6e25848004991828e1eec5068a3513c226444cc911a932328340a387bb13c228d4357808726e2010c23e8063123e17349068a3911e246bc474911d08ca143404386af030a56842b882b30fca1c9c67b83d519f604bc4c84a39adb6446a4f0c087008628dc4f04a35810e010c51a90cb146f10944ba4a35a1962786357808726e2550c03191d1084a12d44f091ec94670a44ad74a31807e682a516c04130e64ee250fc041143d289601e84612a2528860208a1893cb11f435791d12de227949fd4a1fabfa4ee250ec4512de1283e2db8145211928360a380c693fb0104ad993b893db0a447bb49158086198a334c3d519ee0264646460d8286259c6c245a3a8ba168a0a3c0bb028d0c26334852d09725f6210dd17723ba45ea0a3d03f1f4a1eec10d954306121abc0a3972902d61f64306891513da450c4fe803f0b765c34bf7974509820a34c2f49fd8d5e1ca4a0a49ed807e119439e8a0f2e165c5a48ad11f21f21cf414898fe8c1b24547ba41478f76086c2328a092a860c240a3891513da40cc148860c93db283481249159efe119439e848f11e64b74b918f3c828f24547ba89ed223e245488e873d31fe441c0a3909893df066c079421b9f4a27f43dd89ef0435282e8549143029257fcaac49efaa865be489e803f21fe1194505421b93fa0c2488d821b052243e210dc21b21f1051e0a389ee9437054cb9f4a0f807e1cf4c094a0d88ca00fc505c5fb0e7a5c5a4ffc2d3083d27f61848f751ed63cccd068f7a93df11942d5896729a5272e15586ee92bb0a44ba547bb819e40f210dc46504350c26a0b830913961094031847d23a248c4d8891ed059e2824264941b13ba5ca4c8687cd0d5e0aaca94870d0f762b1c19c895d2d21272e18480cf224a3d14a0b89ef2e52272c81549efa82e3d148158291139627b648185c5055616ec52349cb807a0a444e5912b13d31cf4a5943098612109403191d12de247b4310947093c30b3c4eeca2f329e09d44ebc2ed09d1224e2cf850f263e58ea184c309019e41a2184c0cf224e033c18490fb1eee247c01e8fd12142224cb6d430993a2033c87d80cf13960c224e8c0cf1eed14ce35793fb292214ca4e5c46108ca) (ReplayFast.packedGroup 6 0xce41b4820d051a19a48478d690bf6527a105c087283601a410583c788fa191c3a8841f0f666b4a1b4c6e924d65d92106c3d504ee083412f90a9207243541e380992f95083614683d5041a17a4a4f809907aa318c61e420d8dce1f7c3bb8099189230f44118c4a8417021ca0d847d0d5e062631e84ac828f05140a3873f04ee1ca40c08087283614a429380390312082c2f386e30dc20834af886692116172c26884951ac21e2447a8d2310860da47508fa68bcf5bcc0ad80c8841b1b84af8908b0b9613443c48099188632c41068c6c841706040c4804b028a051c39f8277010e506c295852708fa1abc05884510ba257c413093af2c9e0264845820b0cd2179c6b0466984be41122f3c3d51a6a33dc1b19014841719a486d90d48313051c39f8181010e506c0a2820b0e5206242a1d11f1eaa3f3a0c4c7290a4e043c01c818933d214eeb268fd4831300e410985fb0311084e2da9744841705140a3873f04ee1ca40c08087283614ac29380390d5e02c430682130a7617441ea82770e5200e410086e3249e082ccf490790bce17ec69b8d5906be437a105c5b52e8a345c2fd820b0a85080610086ec8c1b17441ea883d1782318c69a4213830202c40a38729010e506c2938039042614ee2f497452e2e17042da846121dd084e0c080872836149c0a380b10ba20f540a2873f04ee1ca4295803904265d0c3de924f0a7667a42f3913d0bf634dc6928d5906b2437a2f3c5d10ea6345a29dc5b50c0a5d142fd907e842702c42938201851a17b43ba4147830208043578087283614a42958527021e05140a382130bd24aa413b860d10ae1dfc3c286eb051a179c41e911b087e352c29d8d3e90af18340c080872836084c9f285db010e506c293847d0d5e14a42ec876d85e613a4bec460d8302021ca0d852b0d5e14a410992a90bd208040a38527016218343bf86eb051a1dd482f903902a2432a306c181028a021ca0d852b0a52084c95482012c5e4f92109c1810402051c23e86af010e506c293810f028a541c146821332e240ec2f385ed8bf64112109c6af03021b9c043941b0a4e11f40a280b104261e0c42b85d107aa09dc822825f0e7a34e46ae8d2906b6437a2a1c9a50b6a4384691835b1a69080623e86af010e150ca0d414788fa1abc0c08087283614a42958527021e05140a386e92eca17a4954877f0f7a4f942ed8721056658bc3b6860d0bce4edc7ea41478302021ca0d8527021e05141468147040217a42f685e7207520f612f911e8bcf527c12f949f031267aa100c147030211f435780872836149c0a286e704024f943c19971021e09dc04c8cbf0e7a0f8488f873d03133f640c49142840311f432685e7040217620a3c181010e506c293847d028a02640a386e504261e0c41e8857a3f6191c160933d0ea120f613b8cbf0f8f1cf482242138a561f7a0a3c181010e506c058828d0d5e149c37385e90bda1dd488d8527016217a43ba8039223a5b44479888520c6097c10981468eeb00e4a4f825f03665d5486a476d8d5e114429493e52552176c39082b30eda119402980a110aa215c484884323ae45843ba915c8edb3f847f199bf0ee9183601c83ef11aa476c3de877520fe66b47d745f98782549a2f6c6150c1215a69f2941a898b01a49f380ca830340fc0c0902489631034919969c83030604195c1451ded06060c08f3e85a316acd724181828a06040624207a15257347ec41b1852225ea0c0c1b1040e11841418181052200e44f441818522249c28e851f030200e435794b30e520b4437387d90ad10b46a36911e85070a44bf74207852206c40c080891206450c936884911e61b6a0d8d025028a06c478d8f3f040e11840d8803d0b4a696c50b421188c25bf424642079e7e06c43dd82070422098e39e8f548423084489e99752235084689e91fb0566098a103c1b1028a081c89d80c504be3cfc0d8803d0f7611f40a286af011266741599a5b24da4fac0fc8e8b05a2213c423884b0012015402b88872236222444c88430bf217b49fd82110506631c45f850d05fa429427f84f909620caa103c1450f763cfc0d885bb040e18347ea4207a2fa081c8fd41b1828a06c40624263a3864edc5ac41b184c6167c23081b11e7d098e79f87bb028a098c2628f1f12b2257478a44c58b5e1eec79f8145098a1836103999c8a7b162c20f44c58f763cfc1318207028a46dc8fd80cb03ba07440c98277036643040a48c4284c73cfc3dd814504c616bc78e999d05660b46148803d0122213c44c939b0886285a131c5af04be3cfc32d87bb08fa051413b80cb04c6081e159803d040d098e034999d279e4f9cb1e8c430292429a103c1f9052249b450b8207109d096e26c856c840f110c9d441bb8f8e18120c5c05323ad06261ed803900a6167cb6894d911e623d40c4818b25ba210cb1083ef1d42131412e825b040e53320a3c53d23ad051681f8145015e051c0a280cf011243ec7b581bb212e098c87c82d11206440405a90c3028255ecaeb42d1a1f200fc84b876d21fd098e2428089107906ee24286af016a25f450e90c321fe28c487c4147828a02bc0a281bb04c618340a388612a86022401e82d10bf642a40a095e90b7a212484688f3227a575c47042d183725084baa82d10282240c85348618c1a051c0a2826303760224242883d2a86447c01e84850112))) (q (ReplayFast.packedGroup 6 0xf041de872282ab468c0aa45e58f0248e22a1ca4b18e6319c40c8c748a7f42ec4bb8f8e8a774f9409b4533845249ac463802904650d561aa8c5d189e314227dc43f08a7326c643882319390eeec89920b1d8e203472c427d877609f2208d0530b56103e65a83c7996e202465d43bb877619bcbf143bb999219ac660436f98fa315c1a38c8c86c3414c2d5840286572d94619850118710c264ed89c909f625b2109c43f083108361b08ca6840f081c6c1836f1bea0d3471041d3b29a654c77181d3102a39a2105cc6906ce327a103c3c53346360a0c4d72d286647b20c0c1810682060417483af246e0e6a0c0c399072e0c3c91b415981ae00ca036c06d207d051642980a080db033c81e8181010e01b4481941b031240940a28ef7030201b404386af2e22240c378815905525704498985b00961ca42f48207208a097c01c820b335a5c5c2308452840f1abc154985b0bd224c439495c1009600e40438903016240ecb8b974508c21704869415982b241140c080870d5e01b4b888903041a097c01c9039040e082a106c181010e506c357806d028a11f428e851f1206012ca3683ff09966ab4986854d269a0324373864d321e008cad1918d05a613a445681f505da17f4393420b9f9e656423295ba840f097c2fd828f293d05660c0808728361abc036971100d2051413b851d0a3e240c0ac80b1009651b41ff85d33566132c2a6964f07aa4d3437395a3115a081c12f8d3a840f0f5481c90a9228643542d583ba82b30604043941b0d5e01b4b88877d028a09dc481820704be1cf41059039213e44742d583291a5e05640588c631a59082e12f80390bf6527cb8b8461051e414a103c181010e1abc0369711120640e4854914308c216ac24688f310d65f5c05890d482af1f5437641478f720cea036d025028a033c0a38efd028e060403682a902ae082c24080cf0d5e081c02587c12026449c2db808708b6148c895873d16ba23cc48490e30bdd081e8938207202602c4822873d1eaa3eaa103d06f0e7a2d7447992dd2e42416a0ddc7d50ec5051e0dd81451e0205140c0806d0552055c10582070376051c35e80351e0a1cf477d85fb0425051e0c0806d02ae081c0dd82a90416051a0ddc06d02ae081c0c082a90376082e35780870902116c291894a840f060435780870902116c29186b70552012c9d8946d31e106ee0dd83e120f2446c01c85fb0b765d120ddc0390376411412f873d2c9a3ea401c97d4837705140c0806d02ae1abc043848108b6148c35b82a900d25cf432687630faa1bac38791b70b0a09420abc1451dee1eec0c0806d0552021c0a286af2836062413b815700964ec43e085d121161e4c0dd99e91abe08063c7913c8377021ca0d81890a1a0aa435785b52de604fc02593b1208a097cafd88f311ea242442187930a7e2cc4c6341578302021ca0d8189028a055c1f099e9037602c401c853a8377417c01c913b227a286486841578302021ca0d8157031311f4357873f0c8e65ba0abd03b0b6a00e43e385ed2e89052e41696d080db033c036903c828f060405881451e2a3c7c78780410bf616dc39e974480db01b419540ed92d65abc19d4075899e0e7c736406d8302021ca0d8147040201b423e81450d5e052c0259981292225d406495f10a6665a40dd97d9040619a4bec80872836148c01c847d0d5e055c0c482c300ea164c39380ed0822035cd2540758e5211f4386841f00a201d442188f524f506ee23e840f081a160cc8186850e4d055e39480390b36125447a88431d423e920a5c181010e051c100941b0a1a05140ab873f04ee052c267843f073e34fa0c4c1a10fea164a0abc147040201b40c080872836143423e81450d5e083413b843f029668046a48d4707c216d44048d410afa35320a5d9eb04be42a481c814b0f463f62036c14503020624cc08669028e021ca0d827700da01ac2e59981037614b4274875707b2055a0ddc75b097212d40abc7931aa101b60a28181028e08040c4804b019201b4394998104ee021ca0d820b0eae6b2c37096f303d2422c3c9847d093e082c3d9849511e246bc0dd825f02ad06ee0ab82070365055e6b18d611002357a036c181028e08040c4804b0d5e021ca0d847d02ae1884cc081bb00da17642089aaf2e3906ee23e820b0f66231cd8f872305860ba41d887990b9648220c4c201028e0604043941b08fa05140c487290e7e127c31e9743061267ac12f90a92072052c0dd4309851a00e42a1949f2c9a17ec7ec41898402051c0c08087283611f4357820d08fa1abc0a38181010e0624a0d4251887e47b2106d1fb0c8e0f1c12885d8840305140c080872836051c03483c704ee11f435782010096083405897852922148caf8853309a204143c4877b07aa0c8c122841f03c6160cc81824d0e4d0916bc2847d0c9e1c3c341420d830208040258069028e021ca0d820b041a6b2c37096f3016205ca106c181010e506c0a380690096082c23e88c70f661d5c1e386af363e1b9c2f2824505da56d407880b12bce0fcc2e698c8841711f41844201828a0604043941b028e01a41e3820b041a05140c080872836051c03483c704ee11f4357863d093e02c410044ad8e1e5cf2100c2010c190836b9e870f236e1614d5041bbb3d606cc0dd9038841705140c080872836051c03483c70d5e082c05897851116) (q (ReplayFast.packedGroup 6 0x4cc24f82450b0a15d40fa80c682670854017847d00da06740cf826b010659443878267123e580406381330a61067e23e80cb018a480c04489c9124e07d40cf8193093d08560ce802f08fa01b416e826b010608542f683d0842b01b41359287042a40e418a933287c34a5c7a64315862a411210ac06d008a11f4b2880630d5e1ba403691ed254e0854c81928d04450856036821523da022c48f892085bb00bc0ce92a700da1abc06580c509b6480c03483e1135e0b74d8e84fa87c36b9c97f92032ec6064c29385308437086c7a68093109a21248ed88f30a820f8424a43158e7a37ec1ad8e4685bb02244f28222833b00bc23e806d033a1b8c11a924f118e005c0148236833b00bcb5b806d005e067402293d500c60214267847d0d5e0b74943924f05d60ba43d487230e3a0b0c20680b50baa233216ec06d033a4f54022802f041626bc4298234841711f404589a1011611f4357876b284e2ae446380ed026a0ef445186ab0e4506760628089019600bc23e88c709aa022423e88c70d5e01b4cbf89e125fe03440ce81fb087d0676044847d118e1abc9b889af00d247b425c852d0b06687a068c1932ec604d429487ad0ede1daa017c47d00da0674a86802f02f205dc97081d103d2082c13580832ca21c3c38680d1347a1e6c436420b82ee04fc394806300da4f5410593f10f361e4c11a82e90eae0a3419d8991123e2352105c4cf02ee01b4055820b2e864fd409e896b347a21b2105c08b0d5e0074095c12b26e102ae045997f0d5e1e2c9f29370805f0674031806d008a11f4357802f27e202ac4d782dd010a082c1ea81f303b60c3c1e885fd076a1c9c18a9a3285bb018c02282dd042e020cd2091ed041b640c019420b935e01b49ea84cf2072082c1cf820d1911214e146820b899e0e7c3d18ca3194a19b4620411796de322c64840ab805e4fc405583d503e6076cb4d830f24b6075c1e8875b2a960bc4ade40ab805e4fc4a86819d08fa02ac08b81f508ba0c743898860822f257441e88612116065c22e40ab8d5e22fc2e5402f833a018c036802f022e26bc10581f303b602ac0419299249247b4c818853044668f41aa9a37192d214e4f189de815700bc10581f3022e26bc036950d0d5e08d493a80ab26e247fc3be8c85110e221481c4315a11610342c9420b822e26bc0ce802f00da543423e806313fa09ac04182672ca247b4387870d320622ec0fa88532f3a0f0c19f8757062a2b0c11190390416365245dc1dd117606241a581a1346e621a4fec9af00da0114394823504720a34014941b0efa0d2c4c8d04f0b761254479884901263d0208bc19d022e00ba2c3c9911c5237741ab8dfc826706540c440d18116018c111941b026603441e1979c822f022c03693d532fe506c48f84cf21164f942e5878b23fe07d47a8835d207100be036819d2a1a11f41ea845d018e045c017826b01065944387870d048a0c742e888bb0696413c86e9886805f11741ea806d27aa08d414689270baa1df41a5904f21ba621c2c3802e822f031c22e83d5123e175408b908b310d27b641088271ccd27a623e8ab9027a25ac0768723066e0b0a417c47d026e04ec55c92b3105d25f61b7897c93c311f41de9782805f32e46368c7d06a200ba1b7c96b2d5e0ce2017d04f20a6118424688f31092024c0178f84833b01b423e80cb018a01a4a8689c9033a4f44b27836f02ee4b849e7891f12eb1c4c436436f80da06749e8950d018a11f4357808927f612d4cbf83d90ec61e24b27804d04c2032c4e489d103b6480c05596690ed604d44d78888833b032c062950d00d211f44f0836f12ea06721b7c30f03b617f48db419da7e2032c062950d139201b403481f502f6067c0ce8193033226bc45d89e910c21fec1b7875727a52186443988686df1ca4034847d0fca1c3420f8c4709b20dbc430913493d3022400e89e58356249a4f0c0cb018a5434034847d12ea032c062950d13922744256c1db095a46da4e8c1f5032626bc45d897c939301a4044847d0d5e58f438798fb083e10fc2e5857527f52696d8989a51d9a208c72e457b9c1e15ec70149a5903a206c40a8e5a9333200c40d8e5e9323327c63d835118d126364d7897da0720d2e5258c6518ea0d2c633497b818a0754bc14415882a2fd24bbcaf1164a14044c64975895a4f3a4aec06312b9259e45d81a1033621a417a876309be5f624b0d08b03b620f44aec47d0e1a479420f494b87820bfa470cb6918b631522b9c47d09be148c20f870d0b310dbe470836f0a7e15cc99f48e1a09e414c2b9c49508c215ca46ad08b06b92226d198887b476334c6674885a59631b2440d04f0b7620f2436d08b107921a629297c690c316ac2da913a90af11f43869a75083d214e07985ca8a7b11f4386853c880717541ea908b080520f6767941f1d9a201c72d436186c2413a416c82d107a0d447288bef09ea395241ecbc51bd213d46f5482d9c2e2f5427a8e188f8f37cc1a68e1e8f4744f47bf974b223d0d761ae99e71c750d763d1835d06a2386a3d1cde1069637b23bace811cda14045fb4753869a3872342db1f05861c8a1a3c359068e378a10dcf930436456a341d8dd1c220d1472046699f1268ac859814922a9193e89e8f7f223e282c7ec422184421ba229fc53f209d1836468872282ab136c0aa82788bdb17f41da94a0877b) (ReplayFast.packedGroup 6 0x1b4357802f054e021ca0d941d01da056c3be81e1016258ac0f3862308fa085417082ed05d204ac161933d082a1c9a10ac207207107de03686af005e0a9c043941b283a03b4058847d0092034431186eb118e58fc25e8ab9096a12e40f0962b119a1d5439182c305d21e62076c06d01a2188c017941d32fe03b20cec71331824cf2076c1fb02e503460178087283601b402482a7283a11f435796a10dd209843de88c703124b843ef924f35ce47dc3b2954525fe215c068962b087e162481c82151016596a068c6af0dd24b84394806d027e081406786bb0de203240b98129117e46dc2e8870f01a207dc0ce80ed08920d6472b41f783ee20944058d971bee0d3471141f783ee1f1c67b914e83ef364c6c583451b0103b60ce80ed03ee175c32f86012f7e18ea0fbce35069a3802076ce39069a3812068d04f20a61814828402f80da03b4022802f0c4665fc068925b03ee1b8436f825707aa4b840fd81ed03e626bc1188083046600a40eb941b0efa0d5482785bb346508c6036997f0c4601140fd806323da0214c8182191dad07de068806d005e188cc20806d005e03b406881f7016a08c44d781f303ce189461383150d5e11f4671862332fe0b0c44688f728350c562679a2c85bb018c02280330dfa506a118c62332fe07ea0fbc3d501a303b4031806d008a00bc311997f01a24fc4170822715960bb40429a6f03f605dc4d7812b0357276c4e2850112d904ae46581ab28350346076806300da0114017862332fe034437086df03f605dcc8a812b03ee08cc16e802903de506c118877d18a507de23e8045322a65fc31181fb0dbe018c10c80832ca247b4386990303ed0b7636f86e100da188ccbf86af064608cc16e802912ce15cc128c6b72c7d07de561803281a311f4076806d005e188ccbf86af062a03448c88d5300fe02040f781d5059e09441228533235a14ecbb2892306de07da128c62332fe1b940fd89af344103460768315016a01b4017862332fe0944036862508fa018c35783c306c20ef41358083115259448f683010976034458499032c7e149c19b8138877b01b4022847d0d5e09142999765105e0ef21e1c06d0c4665fc23e86af0dca07ec1dec9af12f90d86267808b135e0e7c4e24315818e05e422e802f23ce1abc4f0806d124e045499e84028603018c022808523da0864078979c85bb172c4b081f4846326e40eb888083ef235481c412b80da65fc31181fb0dc2031c5038089124e04540eb877d0ba2314c1b040ed80da00bc311997f01da07ec0bb89af0256496c1ea825700da65fc31181fb0dbe1b8406281f303b601a44938115233a215c19c8355346e68ca095c02f00da188c09582e1043e08c417680c5011201a40fb8926825700bc07686df0196031409589c913a103b6017806d32fe188c076825183f605da122c0192f0d0556d73831702a903b6128806d005e189406580c5011201a407682dd048a232a16ec06d005e094406580c501da26bc357847d0112188ccbf82dd060225cc4dd849e860307cc03686233082688216ec06d005e094406580c501da1abc23e836f0afd03b6044847d0d5e188ccbf93e503265d8c4b99649026e25ac0768019005a0b749f8925b03a50b76119831f062e074a128c06d32fe00bc311862503f608bc10e80c5011201a40198245b2060942105c8011d9507ee045856883af018c23e870d115a107a0cfd333209d062637189a1046903b607687b5066e6c7c17a4133826e04e40eb876a81a30ef48f740ab859e0622017c06d005e0344095807f01561b8ca988234815700bc068812b00c602048f68d571b5211f4b28870d0e1e0b3c03693d5232204cc0f681d5020246b426783c3015626bc3be9a331246422a055c0e70d5e02ac170875b10c504ce01780d1025602046ab8da908fa5944386919108ba0f54430412ba32211f403686af019603144bd81ed03de075403491b70e1e1c4cc7d841f087e0c0490993d1062628bc1ec88bf275e0cec4d7834b11010346017919100da5434068804500fe020410589af157e04ac0f68452825700bc068807f00da54348c88045041626bc0408abf07aa114a068d50d08fa00bc8c8806d32fe032c062897b03da075404492ff236e0afc49980d11aae26bc229843f118e07ea017c47d00da1abc01787bd026604fc0bc817703ce07a4045812b0dc6247c9b888c70a1a04b4d478235033e086e041903921160856d6f819c833f1ca4845903f092a23cc42489090a823dec9948ef6833b361c6be83451b2104ae0998177011605e40f481d1005e01b4357819d008a018c05a819f025609aca839287047600b44f4419f80c601b402293d502ee022c23e80851342133c0368177011611f4357876b15726804c0a85d8833b11f4357813302f207440bb813f005e01b406284c500d2278415f92ff033a136ccd4812b13160064be2412b81161abc0958222833b11f404589a100da11f4357808b0f7a65fc11a876b051a602c09e891f118e1ddc286996f03f6084c2068e892116086c81c4133805e11f4036819d042a1b8c94e819f008a09ac04192872ca208ec386802d0052231c9d7813307aa5fa40f981db026a26bc4708c85048a0d34c888c73101631da122d04f0b76325a099c6af005e0854371806d033a067c022826b250e08ec014937100c6020c8f6847d2ca2)))) (q (q (ReplayFast.packedGroup 6 0x25d418e419b80da00bc15280d303110646036806b005e0a9406993d532fe0644267818906c2085c0cd847d0fea06840eb876309be618a0ebc6af0f9e0ccc434419b854a07f423e8063235a0bd40cd84e501e6106404193f4832306440eb806d00d6034c01782a527aa07f413583cb2116172c8ff91ad004a133c3ba41918b96064210bc2db0faa1e2a0c8c06d32fe00bc03580d303ae0644845821e83230a94045815d03220b6c10b93e5120a0cc40ca81388323057402282a504760e6c1c8802d0faa0cc429d81912f39087e11881d700da034c035821f0106085c031804508fa1abcb2891ed320600cc110870d23e9087e035806d005e0a94069804508fa018c0eb823104d606e41a1997f010659448f682570faa1f3c3b184e3048e0e7410f42578dde1c3441e4231a3ee075a10fce7d1bf2391417c87731b3108466d08bb283f7133c327839f2769075e036806b27aa034c0178045099e172c1528237005208d44a682db08fa018ccbf86af0dda506c3e787630972187420c41159d12193a069c21101a601b4357811504a204ac9b840d3842201b4035847d0d5e034c0eb826b04322e441eb83b507661c9cbc180c704ce09ac031892f004a10620ebc06d0422188c069984100d601149ea847d0d5e075c17882e9076a0ec43938063099e041c042840d053505fe0bf8fe321ce05f485c417f92523f0c0bf8fb883af01b401782a500d6188c0699841042217449ea8a9907ae5a2c18c80292836075cb1f84b9096a23320ebc75f23e256f2069c06d005e0a94108806b01a6089c10c81d703f64bd416e41fb8f9e0ccc1c941d780da086423e86af03ae1f3c36f95270c1a0b720ebc06d054a0864113839325ea1052095c087018d034e036802f04221744cbf806b0c4601140fd847d0d5e479c12b80d305e204ac3e786df2c7e48cc58f941b080e12d410f412b80da00bc152806b042265fc31181fb23ce034c17882570ba2018ca94823103ae04ac1c941d788fa01b401782a5283601aca9481d705e2479c022821132fe1abc1db83330e4e58fc20384b50537174410fc1071199034e036997f0c4607ec12b82a508fa018c357821f0f9e1b7ca93963f363e1c8c17a80d306820a6c46888cb2e5d0a6e35780af0d09087e036997f0c4601140fd8257054a174403193d52a520f0c118821f025603c426780e51199095e0318045054a11f4174968b05ae00a419183c328361f3c29684b918010846036806b0c4600bc1b487950422095c1e5847d27aa1abc1289371099e33140ed8027289a2e3c2ca425780da4f54357825126e2009c267944d2c7e1f3c3f88ac2842301b4017862300d60da43ca82110b9601b423e80b50796095c36f82a50536089c1aa81d711562f921aac06d054a422c10c822708fa0f2c05a82570dbe2f8420a8b29164a2004596429b879601b4022847d00c602d415293d50d5e0d5484584cf03ce076c12b86df053625dc10f9b1900650a6e02283bd08fa018c05a9645048a0e6414d82c315ce55e212bc2a50d5e095c37542118b96100c1084415a8361ee416e44038dbe01b401782a500d6422c31183690f2a08c40eb883c87870a94119839300520d043dc941a877b018c16791ad0109084601786af00da0a9437587cf00d6422c31183690f2a02d405d997f03f617a49ea8b1f0776506c16e87e515ce143410f8391027e08421b4d1e706c309ac16b83cd02020c8a1acc4e501a627c21aac0ff345259148d6420b9d8e082c7644261899e0e7c7528ea880d700bc03582610d5e01b415286ed0f9e1f54cbf87630a46067219bc6ef05c31f54d4f426180d601b401782e104c10c5623e84df0a4616449b8858f003e14f2170c06d0092045435e4261822a0312128c5231359085618b89a8842705c41cb4189929a47dc11a4155903627b2035c06b00da00bc15286af02aa50741c396a12a5217a43128729211640fc77b99d320750556035806d005e0a9423e86af02aa1bb43e78381240e062411a415580da00bc03582a532fe11f435786250c4608543e782290dbe0e04903815504661c743b180230052101c109421580da1894017806b054a54a406284ad0195062618b818880d7172c0354211842a4464cac821122390856a108f3e833b1abc9b8892702af021c062406b80d601b401782a532fe1abc045941b0a5214ac9f2963f02ad01ae036802f054a1abc0ce86ed0faa1f3c10a8251283614b425c84b527a210fc8f680152a8a01ac99782d735ce091a128c017005247d411b9ae72a4d0676036802f0c4a06743e786df04a258fca0d84b9354201b411486bd0189095ea938684833b01b401782a52a5208c4a0d862304ae0674436894d0f2a0e4c17487b90681095e03680c931f20312128d6ab163d08c600b802912f226e210dc21b046233244128c8e8463209c4a2421b996e32d44118c8c842b2534607823483ef0ee4bc14189b5ce136c13c91a304921c9a096d08b134903b6906914e81a33b2c76488071cb100be036802f283a034405d80ed123e05ca076c02f00da034405d941d010e506c153997f08fa1abc0b992e10ba207ec295812d0c460da4b5081890f06086a068c02f010e506c03680d101da148c12840ed81a201b4312843f01a207dc36f806d005e0a9c043941b283a03b40ad877d03ce08c49f8821484630b3c06881f70dbe) (q (ReplayFast.packedGroup 6 0x422c753802b226104b6152801d0dde188c1b182e90f2a074c53281e902590d8e00e87fd03a60a9437786230f25077ec7c82a50dde188cbb283632d2e05acc358459281e1acc2af84b706d20f341e581df311a50cc1a088cb07310da61cd88cb00c603121b1c2a50dde188c31283633082422c2e5826086c70a9437786230f260d8684585cb1349033e067906a842b08548b485a122d50d76bee836e86b3112ccb74357af1a10021aac29120490d2e25788e28693056c22342fb8cb60bea19bc51d10bd0cce0b28374865f11a431b4189a3ce0622191c81d13310c76d6e801c862b148ca26430f91560cba17cc6110ded0b863049ac0856b118c15a42dd8bb61c9216dc6bb24350b662119b0485af649cb29429b8f1a68c2135c44d0e2d099e212993c84af481c0554247a82e031211ed419238209b411a40cfa0063d1200ec0cf003a40f211dd883193108c6829922b209d009618b8024833726540cd42218eb21d743ef421f8aae174210bc5890776644c4098e46842b16d42d5916c842710d466d41fd935e0c220fbc04504d608644e1979c83c7253421a91f71aae50f2095c76b0255075e7318c8f06ae38720d0d1251eee5fcc88b419d832240e20cdc0452b1e0214187932c83230a547bb412b826a26ba091c587207101b6d268d9c80d7139c466402f929a6104103401d80da0074017847d0c8e1d443d4873f0d5e48cc30c997f00d6078c11e869b28321ddcaf09ac50ec501ae39f847d0d5e191c33e402f803a1cfc357806d0c321b9a00ec02f003a240c0438089018e1abc23e801d005e01ac3e687d300da65fc3b184df0a36240c013944d0aa60c542c896ab01a7076c58f406b805e00744818089010e031c017806d003a240c014802700d64f54504997f0d5e5ca4a2b833910d2146c2e2855b155a515c02281e103a227bc9b0979d01e60f9c11c401d88fa01ac036802f32fe1abc00e80d30fa61f343ec9347269a1d8c1ea802900c601140f381f30aba12cc9448419010608e4372823281a70074069806d005e65fc35783d510f25a1c311934d0c05034e017801d01a603860f38ce681a71abc017806d0a3e01ac28e963f0dce1ca4376828d141221e405d93d500f303bc03c401d803a022404380c700d60384036801d0052034c02281230dbe1b8c11d823706224a1a091c06b005e03843e9806d32fe1f343b180d3003a115c014802701121abcb55812b163e154c0f784bf0322020c09190448323018c022847d04720214943840d02af0bac2ec412b805e01b403580452d5640e45048d3d0fa6115c013808900c611f435786e5163e155c2a981ef18a612fc11388d7010a10342ec40f3ad46156a070c01d00da00bc03593d50112021c06386af01c21b9cb55847d00c62b0c386841f00da5aac4dc8ac309ae115c0f492110ac103860368623003a034c3c980e10dc229d2070c06d0c461e4c0178a0901c226e40f489a3207103868cf8ac2803b01b4035847d005e1abccbf934726e24d340698a090a3e018c28e963f0dda1df43738729051a5a849ea80f32072055c3c4801d01c2640c03c859b119901e681f849511e6212403c812b1ee901e603c8f3e82af1e2c2a785470a860d742dd88fd0b4e3e42079c77d01e504ae698809281e714743cd82ed09d2355cb27894d207220b4077835d0a960d2c1d4834906c6379a077c5a70b7644ca069c06d005e65fc35782a510f21f64b4396970c464d34a0d8927018e64546c68ae7158501ae017806b01e6240a055cce30d0901ae055802f00d601b4178812b054e03bc3ad8156815701b4035812b054e00bccbf80ab09b6034c28e934d02af13a4511843f2bce0312069c06d054e034a055c06d00d604ac01786af054e11f407787d314461b9c21f8157286602ac0629a0723f1055e3ad82ed05b213a4af0841881df01b4153802f32fe03ba095c06d005e1abccbf847d0dda4d1c079c08902ad03be9a680d3924e0312035c06d0c4600bccbf934d033900be036997f08fa1abc01782a500d6018c069819101de1754079821507ae0ed41d98ce303ae68f42b981ba81e701b42ea847d32fe03cc3fa81d702561d8c26f967e82570a9416d87d507260ee4d1e40f380da1754079826b054a07f423e93d532fe0bd427281e302561f543e787630a460d62095d74333321bba079c06d008a0a940fe89a927ea08dc014812b08fa018c063978528b60bd407984e5180104ae152898f283903be357806d005e034c077819b042a064484585d100d611f4d31812b03420ecc18e419ba83a0e1cb50412b842a0a94357823527ea2534944836d06fe5a84ba1813b249a3ce4d1940ef805e034c0c8806b01de066c031847d010659448f681f70972506c493812a83ef01b4152997f066e1c3c170806d054a11f435796a1018e0c7434781f70425066e036802f01de034c17482f10336064403593d5042e133c14d421780da0a94022823700520bc435784e909724dc2077c02f01a6064403580ef034301b4152847d00c65e74135997f0d5e020cb2891ed0156138c19b870f063a021cb9b96a1133a506a077c06d005e0a9403580d303fa11f403189a905ea03bc0738c0081df01b403593d501a600bc15284cf03fa26a417a819b0322174446680d300da00bc152819b03221744035804508fa65fc35780ef09c60cdc45987cf2d42) (ReplayFast.packedGroup 6 0xa3c0fc86ad10f64e7c44b817b030e20cc28b90a282b30f6c898850f1fa611b405d8f1900a613bc05086ad11dd037603e802b21fa3de47e981c3350e446203ec01d0056037403e8159017604ac829914722023f5c0fd8f1c82b30074015807d228e118c39a911d2202497489d407d9f4a00ac06e807d038604ac81c80bb0e6a11842d5849111e246bc0ac93c91e21060615b80a0825705a43ec82a912625d9437786b30abe0d240c0407d838601f40958fce82b31ab415b89bf10f501f601580dd0386056439a84610b561244479889500fa084643d903883f7014c15c407d8fd21cd42d5801d0552651c03e4159a1fe43e41ed81588387007482440dd8056007406e9147223a44047eb9a871ef9067e76583271cb1037679f81c3003a00ac0cf87e90e6a11842d580dd1f9e124447988491465037639a80dc838700ac812419f833e44120dbc4c10bd261b20cfd12305063e0a095c73507b604ac7ea41598e6a04ae35697408203299403e40efadee450206ec6ad056e50144a4870480ff573448e956c80fb172c765407b803a074c53a80c50ffa67e43fb82ef05d21b9c3af87b323d209d49fd8487084a653c8c6982e805f20ec108402b805e63e4015941d003a05a492881e7054e58ac94a815f0eee503430c91e680f33b2c684856b1d7101d603a8c591afe0d3c6c4407580ea0d941a98de280eb31fc1a68c70805f00ac03a87d30fb2031400e9295037204ac017826f010601fc03e819b00f65fa40f981e703b64b7cbba926905e2037403c82233492035c25b855c80f31ba44d8940d29fe12cc03c40dd803a4a5493497750dca22a44d8990300f101ee00e819b034100be03a812b00561f4c3ec80c5003a00bc30c9417344a1a6c215807b051a040203dc8d70dd21ac432c402f80ea04ac01587d30fb21f340628045003a4a540dc802f2fd207cc0f381db03da309c944897105f24d343b1855d0966066c03c89b10dca359481c807b0b7641ca03dccb51c6e0d3c701407981de3ae46848ecb182e32d471b856b01ba1e941a9895e805f01d4095801d00564a540af81ef003a00ac94a80750256057c0ac802f051a1b7400e80750056154c9e8819b03ba1f6406280450202018c042807901165fac4a8821508165f32017c01d252a057c2ab855327a2066c01787d927ea01ec69e819e82bf644c1dd815f104a204c770415f8776644c732880b1cc1056603a812b00561f6400e92950c4a057c0ac855703ba5dd40cd802f0336067e81c807906be0d4c70e419b8432089c89a4159805601d40af86110dca1b64312812b0fb21f340628045003a4a549349913077626c4d1b819f250e258c9a381b7090e07d40318559010a1024466412b80561f6406293f1025609bc953412b818a0114015801d0256186411e82390dba00a40ff821727bd04ae3e9879280eb05640f681db03ce07cc01597e9018a01d492896bd02564b7c04182f127e66bb4ade412ba5125af400e92952116066c095840e83374a2400e92950dca49ac4d882450f5a04d40cd89af3222104203ac15903e603140e1808327e6422c03a41c3805605640f982a5079a4a2406281c3247a076c0f397e9046a09143128135211607ea0acc01d00564a540ac80c5008a00ac00e8777048e1864137823d054a68549f887df04721eb4014845b042f085c2434247ad6e00aa10bcabf35ad08563ec89171a79078e39a904883bf0574c3c41d782ba04e20afc7d90f9a34f40af852112fd06867238e95101a3a620cfc57b068e1d4a0cdc1f303b6079c09c853f18f20f1c410880f19a1056684585cb077500be6648989191d00ae015960b054e091c00e802b0c32582c153828d32d60314017810182b2004c0804159a22e3ddc7e8980d225d040688c8f79227260347e9402f8856018c544804504de0214d1281012e0e4632015c02b005e05a4a0e402f805600bc31293d10992288ca0786e6805f00bc01580e10267115428f851d2c7e1b9a017c02b003a00bc0e98a750fee1d7c3ab875d1192121c00e81d3328e67e4373821d045e1ff43fb875f0ffe0f04bf582f114ea03140318158825b1a0c0eb402f805e479c0f180c4805f007409680c4805700bc01581e7283900ae017819b0056007419381f3018a076c0f391ff033e18949f986e70106115409981de833f00741938889033e004c10a819d034107de74a8e9910023a5a017c19b005600740fb941d2c5602ec15399470dd6056c37786b3067e18943118439005e085a113c7312271086639e8735229507de0cd801d03ee1ff4cfc87f705d21d5c3d98795003a121c109ca7508b507de0e980c50336017c8f381e2833700ac00e819b283a0a9cca386eb03ce056c37797dd0c46074c017c02f2071066e0cd80c527aa47fc84581f304c1077e444853f267e19a42d5873d0415066e00e80c5025a0d820a3c1470672022c22d412da3ce65ac8fb894d008a018c11c862d0f261e6c20f875b13ad01863fe87f705d21d5c3ca405fac9e4f42015c1df31f20a9437786230c4a0074015969702d661acca38459281e593c21a81d3079603140fb819a805704b41e582a531f2077c06280612f3a0114377821900be089c31198410c4a0f2c00e83270dde079c1cc83410ebe4e740f9802a80c304b41e682a531f2077c06283cb00c21bbc0228625042500ae35d9a21019e))) (q (ReplayFast.packedGroup 6 0x91e0098f44848b018c25b84b3070600ca121cb3709ce574c0ebc75b0c5506560ca833103ad089e34c824b0d41088e346961c843f39e420d8084842f002c142420b945e0ff2104c4230c8e11f4cb0892c833f108c8fe971d2bce182c0c3c3d907cd056627482ed05e20664096d479139904aeaa1914681b74c6cb4640c58862011ccc283e280c349e4b46402b81ba04b4030802b0ba6007494a819f002603143f481e903e6333473285cb0fb21f4c2a993d1315a0b94709835b2099031600980dd025a0184015801d0256154cc56912e80c3067c00e812d252a018203cc2d9315a11fcc994061803a16ac76587e92091017eb0298ac805704b406e802b00be018437296f303d2087a030c04b07fe154c2e5405f8056174c015801d025a4a540cf805f0fd207bc61782470b95017e0158013003a04b406e805f00c2154c8e8912e80c3172c015405f80560774009801d025a037406280890b961f4c2a985490f264f4413b912f236e11fc4a8897322961c546b2402b803a04b494a819f0b56037403087e900f200ac0ac804b0b561f6415498cf1b4e0e1c02f402b803a02c405d802b04ee35748a58f2304be441203cc01d0b56067c03087e9025a4a5406e80790196036c0acc15921b1036e3ec87d50f26057c1c38381070a32d47018da701b6061c1048d5d062e69a20c3d0c7221e053c7b840db8c4a0af49f94079803a16ac0cf80610fd21fb43f38013025a4a5406e83e90416036c3e98217016a1e4c763815f044e076c03c8d091612061cab5900e842f5adc10b8ec702be183c9018ebf1aba19b484340db803a16ac0cf812d252a004c03087e70fd2082c0dc87ed0442085c03780b52d6e3b1c0af81db03da309cb848d09182e194c6e880db061613847614217ad6e3b1c0af81db03da309c9018d09182e194c6ae80db06163b0c3338243278a1902105c7d50f260d0c763815f070e0e041b981db03da32d47018e371a12305c17e8769060904b606e812d31c2007410b8617033e082c2e985cb29ca4f44af8986b02d6272a105c01331c21a8c30b86ef282e16ac00e8b2101a2082c76597410fd2088c1ea82a90195088e18d98e108aa03848b89901315904b600e85ab033e096c3f480610026088c14085d301ba007409682450b9504b611e87fd0ffe67e4193994705d21b9c04c8261025a40e2140c5d301ba00742e58245047a1ff43ff99f9064e1fdc17782e90dce29d43d991e904c218940f481fb0ac201ec13a812d08fe0fcc6a2915084b7067c2d5801d05a2174c00e80dd0b56067c11182d104b6021c025962b0b9605a405d9b0f03e609dc11e87fd0ffe67e43fb81fb05de1b9c3ab98bd05ca47a41f9812d1a8a455a12dc01d01ba16ac0cf822305a2004c12d823d0ffa1ffccfc832705d21b9c53a82610c4a07ec0f4812d00f611fc8a94223833e16ac06e801d05be0a042e98ec900c2088c400828f1d8d0a0606e8281033e16ac00e82d102d6096c11e87fd0ffe67e419382e90dce48dc1ca42df833e16ac00e85cb05a33b240308223100247fc763428f893a610431097588507188437342618c4a0b7a12dc0dd003a593c8f39a010f361e4cd8795d332d60fdc17682eb0eb6005421e84e93186107a030cecb064e4a5403042478fa6154c3c98eaf0a023b82122d64f340207a4c35423d83e6074a113c78f1451088e068806180c2269210bd9f9252a63820e3c323334e397202fc5ab1d96396406883bb100e1f5402f92a7129a1e546ae8e030642082460b90c7221e071c30240dd81ba410a0dbc0dd22660374113801d228e06dc829911d1efa053411141b7803a03741139147042e1f6411e98a911e6212496e81b71e9508f606e911c844f037403e901c844700fc19e421781ba3d2c06e8223003a085c830803f31220cf2111c07d01ba00747b290f721da43bc873803f2bb5085e8b28f9b146245fa06ec0dd207d0856d3183b1266907eecfc87f70f66116a0dbc03f2b5e555c146813f0dde5d94b5240dd80fa00740cf81c30fd2174c2d580dc833f00740f1415987aa33dc72c410188fe01a43f484610b5623c4080870711d20acc31a91b72b0e107a03ed04300fa40fa080c47f00d21cd42d5846d0fd223e44788707128e23a431a9369083e111412d407d83861cd400e810102b201f4020812b033e67e494a82d10dcd067e02087350fd23bdc05d819f20720814155828f1b69067e3ec816b2b3a23cc96e83ef036e0fb203ec15900fa02d478a41598202070c39a85ab08da1fa403e801d00de00e481d959d11e623e496e894707de17a40fd8ecb1d3210dc034847f0e0e58f431a82b3083e1c1426c84452a5904060cf810102b201f20cfc06f0202070c39a807d003a02c47ba803b2b3a23cc96e962107de17a40cf81fbb3f24a54373419f8ee21cd47ba959d11f2251c2d587e91d963a6421b843f00d211fc261865b2c7a1aa4c184159816220e2080c10100fa070c05a87e908da16ac39a8ef7006e1244b9f88f311f22124480809120720dac1af882a8203409481d803f03861cd42d582a5020205acd3384c12e8d040681d81c3054a00fc39a85ab08da1fa400e973f027e0402095c1c30e6a16ac3f4801d0b9603760cf8ecb078a4a54aa889a480fb01f489981c301ba01f488c8fd300560f6c87e804102b202ec0958f192072014c7e9846d09de) (q (ReplayFast.packedGroup 6 0x1a49f3819302ba51e4121954f23d6094cbc4813500321faa121c47f00d2107c09bcb0909d214a409b4167a6523cfa07fd039208611842cf8f3f006e286a008c0111f4a122406498ed04ce1194121873b091e03fc4798167132e35cc81c42438912056e00e904682971cec07fc317208900462448011019101fe2db87ca80233e94c76852f002203fc0a58423318a47f4b8e85e90c16186c260807f08f6056c146904934fe411a0add6f303d207441ec84d107ce148c2c8407f80fe42b48a691472b9a2154484832c80ff014c03f8263228901fe2cf807f21561cbc191414b81c20d5c24788f31212052c856914d07be44142d781670ff1052e24788f1235e090a07fc01100a663b429784890bce056c07f8423318a052c8a2914704c7088c880414ba3fa17a414690490b3e014cce384f7220503fe14680ff0295056e0ad9939136a1edc35c85dd01f9052e8a29835228d03fe1ab828d04c603fc8a687c30295098e8a5983522910046c76804b33021f0481c8263067e004407f9048802300448a5433fa15a03fc8544263b1da012c3e09039330212242f382a7067e03fc1319104867f0cfc8a5436ba35e23a4050856d0566517a1b4cd712049038623280e086cb0e4c17482e286c7226c43d40b58f6e02d21afd46f2a0d0c2e310830a846311fc044852f028e04ec9fd801901aa1acca07946d07fe13043c496052b2608c20a3c33b0f6e051a016c02d0c5a27fc460434785da0bacc4e433f80a603fc15c90328617503c22842d188c2167cb7f4267884647f4305971d010e24b410486b707cd07962db873903ca23cc48489970c51048623198188023144423186ad0486215443588b500220482121c053056e56b2111c29309ed0806287998a83c70a54cbb40ffa7965374a8d40b58f72116a03ed90117e900ae3dd807d016a505caa180b500561d2405d994f01fe066c33996f083371094031982f2952474205dc6892de102d605a903b01763cfc0cd820103c61f6481f802b003a1ca401f80ef0b763b4424a4201a07e01f401582f92a861d2a0f1cf3f207e00ac39481e334863f520f1c03f207e078c015419b9e7e088c100801d005600fc81c87290335088e7bc82011fa640e400e98d72271080681f8f3f00561ca401f82011fb656e4c094201807e1ca414c98131f49078e39484651309066e14a80efb02652cc070c4631fb901f601e802a80f7118419f4075802641aa01ec74f003a1d32015c03d0f7601d40239417017602d49ea91d1084a5bc4310860f00fa6c44d8784c900f600acb9482ab04ce2dcc3b1402b803a066c015995f228501ee3078621003a066c89a87630f1e1f345a6807b08f6438a03ec0e100eb00f400e807d016a03bc05d851b2e52171481c820103c60b1c03a82231f063ccc2dd99d88447088c1214075858e01d2121d123052a605a111d8073075080681c911922723f4cc6b8f7881df02ec79f903f007a02d400e80ef207602d481f9a431faa0e7cb8640ef8e6a03ba070c7bb069e00f203dc0e100f501d663785bb1ba100f682380bb007a0d8c02382012806288cd8787bb36225bc48e88613099240fc39d807502d61f442af80e103de08f4ca79225044a363203ad0390f8a474426496f10c26011ca019b0f1446088c3ee85530ab217943d7815f03da4a24ca7822500e9088e8e884c92de2184cd88804728066c3c5118edf01c2074c73182b1244a20946d9835e840340fc2dd873b06c600f4121801304461f0c1009127084a0b4473f4223a07e16ec39d8363007a090c185842504465adc39d995f2089088e21280631d9207bc111430b80261cec7bb912b13061b6a111d94f0446172c11e847b0af21062168ce9503de088cca74243886209bc30f8b550d425064d48943c807b02ec1b1903f0e7600f41688243016a3ccc23296f10bd216ec7b5873b0bd61242121c5bb008e3ddc18585c51efa56341a3843104863dfa185c0471cfe10c47bf9b0f301d0b461b1903f06164094b7885e90e7654744278849127a23ccb098492807b40fc1b285bb007a3dec05a8f3308ca3dac39d849111e6265c16d87c30e7660d43688f830bee0b4201ed03f0b76409405a873b053e00f47478fd50f8600f414f951d24aa55921b2d03f048e0c2e81f830b207e16ec39d829f007a3a3c00980b51fa1090ed87824310e90d1e1a383f88447011c11143638176411c81d8f3f01f240fc7d2873b007e0a64c09436188be5eca1afcccb03d23b22077c0ef22450bd61e683cb05e9083620c965704190d6e17791e886a74e841ff42238446483a1a7c047282e10948e896f100c6188426884b3048a113c20c434da7b61fac328434985e627721a3c4dd166e39da19fc4651fe503be01f80ef1fb90cf61ca8397054a0b8a182d1370b5a0c144fd4339aa864122191d9c70646224a193c03b2869052eb6888f3132e24242cf850f0a82052c09f84c12de657c4146936286470a34ce643179eaa4092185c01321f50c160c294d88497053c2d684612dbe5cfc30286c104950bf6b788425008e65240df844f0bb648c217cc01320790b7e39592188503118439c828085a3550c7bf42bda27a550c8a04217842e23ca147cb2128b10a161379ad68503562cccf426182c60cd4bbb94ed072a03a4d70425bae221ad423e8521010e5a1c511947f36060cda125c0072e81) (ReplayFast.packedGroup 6 0x11fc0348a23009a02249e8879d29ca23249fd97e534920bb417880e9025906668a68357228a04049e6415db18a11fc0348a230112122428d999d27f61c5420f84df281e411a065c01b318a052cbc680cb02ba3e0c00696328197032c0aed04901ff00dcc5940cb8296001c00d98c509126674159978d1f06118cb1988f9128e4d943f28079b506032a00dc00702960be403c801b2092118c79f803701fe1ccc1aa997681ff40cc0d8914280f3006c0cc8489208e01a423f999d0112146c9fd8715083e137c871940f01961f4cb94874d1395006e0cc80890912108c16c822300f263ec53883e502ba453431a801b011211fc9fd86a3228a122407f95b7056623aa0ccc0130332081c7bb4199849a066439d81b504a64f3408081d10bee4402129cf83235244120e8c73b279a15bc080800d053e44020ccc489049a0f9400d8035084663ec31a82d901fe0acc39d983f1f0644148a3829f34f103fe23f84c5236e032c0cc81dd03a203fc2ae424d88fe0224244851b333a4fec1118715049906d68a58f7f036a40ca126c2770d7612243a4835705b60abcc3b8d191b5e36b4d238661006e5cec8a54223b33a108cc7d864b01960b141df9a82829763b40038fa50912088c00e9047002640f40a5968708ca088c126873b091e23c48d790432b9a096c7fe424da072021c46186a3046211948228739049a5bd20a5c013029643ec39d83de8297088c118814a84473e9417c80e104465a1c81c89f70e761a9c247824d91e61f144cb82970d99088e0258253091209dc111824d09120d5c3a4914922061e3c12f9b0f1add094e02598ef208e6314111c0530e761bfc1119024849b1af481c90490487014c15c9024800f001c8204231918a108c00a801f07f24c5c1044207a25e06d487d4203a42210620f2cbcf17da0d145f141cd8d4e588a050d7a70141067e17284cb0f7d065601c902883275c740b19777039653b475a80212bc5059e01b82992f6249f442487bd11e64b0c98a402d8e6600b20aec4632f5504de07d8f3a825f03ec01640ff80d2022426480d709d200cc1fa95e681fb1cccb3898c680bf2ff44018bfe805b59bcc6340118b4a16f487a40079dee0be481d8011000e2564244801d00be01fc016823d01fa05ec07f9047208a1ce424a88f511f6210c44198c7204a219409f81cd202503fe097903881fb017c11e802d000e03fc445804b00fe2564244801d08fe022429791b7025e40e482390450e72125447a884301fa01dc1518259026e148c26f81598e36166209bd37f116503f68db82bf00d2012c23f808901fa00cc09b841f0e3217542c94137a36e0224c8185270e361754384412fa026411c0f2904481ff017c03f800712b2122400e852f0b9a041411e803d182e1cec39e914881fb080c2ef80fc80bf02c4016c00712b2122400e90452bf623cc4248f3f006e5ec4823400d9f0604047be4007800e14bc0cf84890196001c21195e709b263ec31a8069001a4124231802d2f2e0acc02f9570805b412401682b301fe017e47c89472ea6411a016d1b702f603fc47888e905a2410a006c00d0a5e067c21198fb0c96579c23f8069315a412426083d909661344b028789005a0564bcb84e505ea5ad409f8167109223cca88402da07268e44c9891125aa059a006c52f033e108cc7d864b2bce11fc034819327ce003402f903902ba00b4bc489d480bf017c0b3884911e603fe53892b680bf054c79f400d8846064c23f806927ce067caf398ef315a185c9f9801907b212ccc90805f001a0574b74802da8f204da006c47f00d24f9c0c98489139616eccab800d350207a4384400d89d2172c17685fd1079001e07f802d00fe412411e8463091a23cc47a8843025e001c0068072825f118c35694b11ff900b607f847f00d214bc244802d034e46dc0659939020a08f438a841f09b2137c03f812f06ae1d242ea8c16825f01fc18595f1098204ba03fc52f091201fa097d0132e9a597ca6a402d81fe14bc24480ed005a0d5c3a485d1020a08f460b402d891211fc121804b0cc640e429780ff01da01a404485cd05be00b4126812f032a0edc11881a5040e63341af423188fe012c3318069011214bc39480a9319a12544798909040e1154a3785ee840f4fec09e87150f4d0656a3c847f00d2022416282eb04a60652097c105283a2ddc62180fb024b411412f90c2805b14bc2e6804b0cc611fc0348089236e06940d1814704c600b4c668125025200cc316841f09d212ccaf893d112e60d1cc4983cf040d00b6044806908fe46dc0d2802d046204bc01942df82a2404a131c04b04c60494094803327f618b4369841f144e57c2131c04b0cc6026c01686d7006604bc9fd424381fe637a11ec0fb202503fe0588263091203fc35d874908fe01a4297819327ce090c293904505be40e44ea87a1049a5e24175825328ea1e6c3848d65305a08f216fcf3f209200dc16f4243832611fc03493e709121aec3a4978d0a5e16d43e183170fc20574a3c82432a9e1d6492943178b963b2207fc0ff04c74114824951b11e621247fe99251e7d0936d73930e83c70ba419e4195883e2c2412640ffa08e11fc03493e70a5e122407f852732721c5420f84df061641140f190392dd2065400c930f07fe64843a68d6483c741243998f3f2e9a078a07fc52f04c6086407f426388fe))))) (q (q (q (ReplayFast.packedGroup 6 0x1c2128489015e63ec31a803314e2015c08d80ed0922003403091472282092c86c4061800e1224076849111e62124a8e85d111f2251c4cb86a502020a84381828f21a644ec880903905661444b469827236e429c14685e90d1d00ce00380af019a11042318f832282436414c8007015e3e0c2de814f084a63ec031804701261a4c030884f09825e3444c8b550065033606690410e5e1a94003842531f618d4057806300fe58b447988f91092251c38182b30bc61f240bd811d10ce044208ecf5f26fa3d4a066c007015e3e0c8a090d90532001c0578f830b7a095426c842531f6018c02396df2d1a1ca4bc6884f109622644768033084a011c137861f16aa0a1435084c1271500ce044910528ce5e4401982b3019a178c3e4817b25a642b205dc007084a5c748fe806309121d2405d8673246a28bcc17411b800e1094c7d825500c612243a4867f0ce6082c91a40ff884a018c23d841909be47f4cca971c81fb63ec10691eb0f9103be1ec84d10d7212d422d40e98a4e116a06ed63d186a057a065c2d303e902c6b42990280ef191c23e9397180e13a2024c86f092900f6c2891d8806352e48ef400b865205f408f885529ae002c00488710511003e194817d001d00b60bd82b4801f1ab415b841710aa21ac44a800f0235006e23d8202800f3bdc003803b07d2122400d80cb00ee00b4058873b2b566bc424785ff11e246bc018892a805b001c1f4801b019601dc24480f9007a00ec0168169208e1cecad59af1091e17fc47988f1132e46bc024803180a61a5401891f32a56090434340499f8a0124b43809b20720a3444e40cb800e006c065848901f2411c39d823d00623e92065c03d0a361224003801b01f2032c240802d010e05a4aa0830d155a116c26087d72616588425988cf26c246bc0bd95751f49032e01e8489000e006c07c803b01c229c4aad84c12a8264fa058d0d7060a4512016c489000e64fc00dc03d016200b4003801b019600ec244801d00ae0fa406e87292ab61304d7885e902d250741d390390912007482482431f49032e0168a2a8163006c003802d0912007402b83e9036e1d3432d8f3f0e52123c47a884311e246bc01d8489003a03bc14895631f4900b601682f880ab05343ec9038805b122400e904900361cd4bae81012085006e02a8007007a02c424480c9091200748248007007a0154231802d142602c401d823d020a032c1ea8cf70b8262a439a88fb2ab62fb444184c100365862065d0130163122400e954101621304070962111a6587a02ad8df09120074824803d000e0154b9490390076032cc6b8f3e8197122400e8f33052a1cd4077405588c600f4b9490390026001c2449a8300aa3ddc0c887352eb5015624180890df60074caa999c807b00f4003803b0912015407c80cb21a253bc7ea4055a082001c01d8489003a015201ed041000e00f4065c03b2d5212241f4846511fe27ea01ec03d09120074003803b01620384aae40778912119423083c880af118c2309146807b4104244803d003a001c01d8055ae9a557201ec007091264fa016c5130df2166cad94007800e3bda00dc13f02da33dc0e74007a07612240a580890036012c0168007007a0b3401e80b1202603ec00990fb0072122400e912d0de2027406597a30e76123ca7e88f311ea015c02a8895108617c412e80768197022498b95f10bd21cec2f5947c807b122400e9047007a5a1c81c895901621cec11e904520261a9c14b85bd092a23cc47a8997108623b403b80cb0d9500f64ac80b10912007401e981d2206435c8a498c7108623d40e0403d92b2012c058803d0e7603a4ae0828d047a03f482285bd092a23d442188ed00ee06cc06581cc81fb435449f90c281d300f439d80b1202608f44ac804b091200742de849511ea23ec421888300ee06cc15690452de65a14c63813f2646425a01ec9590912007405880890a36284c98b86b52be2518c2b08105047a05b401e873b185a1f1481c40cb8bd219b42b3402d8036052c0038013207a00b448c98c506ae12243a480b1047a0414b43901300f30f5467b8bec805b0be402580b100f20f9411e9049208a409401685a5208501e6065804b0162122428d8a1300f203a4c9b94e52072067c11e8105328a1d3410c83d502c65f740f240e9b03a453488190d701fa4522065c04b08fe02c404484890d76032c1f28749361e07ec2e9815f15320f54ae08215070a46dcbfe9a3481971aec058807906ae032c86c9105229616f409740cb891201e435d83570e9209dc50980b12c6608f408288f5175223b4c3b95f1183e1304822825f0cda142c86140799426012c03480b10112108c8fe971d31f6579c30584c928ce0f9c27280330f561edc0c980d68037052c003801b0196288c0268079090a122400e808900263ddc896811d225662e439c8613269a0a640b398da8197122400d801d0296001c03c80cb002644b487d97fb2a39032e123807989120074823848501123cfc03c82990e76288c01b926d2966213c221893d0d9617a40b384550a3e4d34326887680f33cfc244895905b649b44278849127a23cc03c873b091e110c23086cb220217dc8a140798112146ccce871b00f1006e003801b0196288c0098f77225e00dc23180ff225a18943ce98a1033a1cd4a5940cb8296001c00d80e9318a032c0ae819881d3) (q (ReplayFast.packedGroup 6 0x6c024c013006312240e1401b81ca06e404e848911ce006c0189025008211943cf9040803700c400d80e508ca004c006800722363dd45ba96790086427c4798663112a0842018d02501ca00c4016403387aa074a018c013000e010cc9b8465207216f41b1848a805b0b2c072401b801a40a2009d0470026026c0198489011a694a009c0130912244c04d40138062006c39d800701b600b4072807500920ce4232801b0e7603942448007005601d4076849111e2004c05d9126809311942448007005603b424888f1235e012489d8b75214e0484b9b905280eb0394009803100361cec00380db005a5a1c81c807500fe566c47989970e76481203fc12b225101d606d80ff006301d4018801b0e761224003802b01b600b400680ed079201fc05783db01f20d847ea8fd10a1e550ca2c8fdc80eb006c01680db0e7600c403a800d000e12241e485ad00fe025c05780f906c267cc29c40af801a279c0034097800e036c02181030912006c00683c90e761a9404d85ff2c4501fe0068a1480eb1224003802b015e3f02018c031013a1cec003802d002603940c2959b11e623c44cb91af2b42012403a807f0bfe6bca03fd7f721f501d6006800718de550c88b4049830a105a01ec521020100c600d873b0062119424788f325ba47648804031801a4472016c0e50036026c821848901f241141408fa480370394244801b007a012407c85bd00ea01fc17c8fa508f6001c54484d9008600b414280f500622cea016c007091203e4aa180e1005a409203ac65b000e01d415e8fd500c611ec215872f23f218d415b983e80ff001c01e84890056006cd298049809201fc003800d015e3dd203fc0070b5e0034009911700c611ecaa1842b23f2448c31a962d11f2251c04b4049801a446a01ec489013603e400d804900fe00f4822407f80364102024c489000e00ac868807f1f8243541f584650e725a9a01ec5b70e720122018c8f511da131c282402daf1e535200dc03300363cfc009809b00625a1c016848901f200340038fd11f8a550c30381ac805b021c461800724960a3400986a308ca00b4b438007019a550c86a803d20650336b439013007a43ea018c09b010e230c3518031091203e4009800d000e40e47e88fc12a860a5c0d685bd0e724992018c4650136021c46186a3000e40e417c9543208a0a5c016c7390061006e01980db01fa5a1c244802d019a03e486c80e12072004c89786a7003616f414b83572296122c49b91de81fb00b4066848901f2436488280e1267103360069122805b00b404d8489001a044407e801b019a15bc2fa81ac8037021c28d847b08b6001c031968700860034244828508562a24b2885e10d721d5c46381130036156a089c5790e960f54b7081d2822300b404d848901f2004c7e880ff819a03f6b4381128137003481d402d800e021c28d800d01fa492c0b6828d015e00b407f806308f6116c04d96510832178426f87d10d7215843ab801a8137001c215809a805b146c0068c6f0026003487c91171f9e11ec9c49439112a00b207ec48901fa03e40c180cd000e010c08190248203058c2af40ff8026565c87d40fd800e02bc006903921f2432c7e785bd06c658b206dc033001a3dd42449a52819b0adc39786a52c66085ca95409bb04615ba006c00d0912056c04d800705f20034aa180e52f16033414c80da81cb122400380c58056404a04dc489000e0be4006809b003a031482040cd800e5e8404d40c5884a550c02386c705f9026e00382f9001a026c244802b018e11f4918864d00c610948f69543008e021c8fe971d07ce091435b8a2f2d220c0205dc01322521a9c100409b801a001c23e92310c9a550c2128489003a011c0df400d801a4122008d1d12de2653c3098056801b004c008903d000e505c0068047091210940319b1123a25bc49ea807b0992183cc86802b018e024e049805700c3653c33c982f0692066a02bc425008e018402b8a8101ce0bac329819a80af018cc17841923d2113c02b4011a07a1224003802b001a011c212806336224744b7884cb09920044a01937f0e9201ec063968701260f543c985d302be09ec3fe835b305d024e043847b118e083422d87b7032501ee044847f01fa5dfa008c007001a4744b78848900560bf404980c700f61324212806326da011c10f80cd20ae0ab404d85590aaa031439a80110176369c70183671d910336003800d23a25bc4244802b05fa024c06384c926da182c0b687d1361a174c062c0873622018c212804708f648c420c845b28ce1edcb3081933205024eb789b1100c61094023808908fe0954c7d80c508b61394a3386790c965984ca79903020e4cec3e4407b801a001c21280632de217a417e91d100f6024c0578047043e0b1c156809b0ab23e943529039056e0a5c6ba87671aee0d441434093800e492c0b6828d35aa6c3203dc0072de24744264842500c61224015936d0bd26c4402380c7011211fc12a98fb018a116ca3382db0f625984ce399030b361c22030d65729560e0a006c2f900660034823834f000d015e17580e48067001c244802a801b0034019807b0d76122439d80ed092223cc4848997018e02ec02b914122763f5486885d10fd2061468495c51d95015e00384252e3a130402b832d228d015e003842523fa17a4c134033800e03fcc75800d8d76) (ReplayFast.packedGroup 6 0x16cc0828049036206f40e7c72b208d06f6819912b007206f2089c053022507360298113009610b41fc9aa50f0a182c07d800d00de041404386f10b662fdc24d80ee838701bc04e800d0185002e04e800a822744fc08990fe819301bc04e800d01910446037809d001a0234061410d8de2044408641c189422fca050c42d354a0fe4305861b09a212dcc05400588e20adc4aa8299000a000405041bf9832129461540458842582402283fa837b26dc9a941b78a5214acb1f9506836b21648f941b1835a2fe42508c16835b1ca425197fe81772dc42508b76801b003405d819b2946233c8d793ca833f030477b40a5a77a4e52006d041033606e402180a5040a0034007819f0cb61d1430c826511421634936419f833606e402180bb10b641120cdc0571ded02ee04e81b9008602340cd400da08e00340dc990b0085003600680ba819b172425340bb837202740cd400d817e036c006401b811a010a006c01b019a003200dc1b9013a006c05d419d8bee00e412f822a819b642c066419b803640ea0ccc46f06d5038623a80e0832b6074783411b8842046a0c9c45506b1064601d8194831f14a40ef4187817a007204fc09f0039015602a94a0830701543a84169936600720b3d1cd0039057617b801c82b7475400e414b8e8200720a2c4cb3605047e23382e681ab0b848e34093809a1b1a031c05527d9006e0528f3f001e006c37895eb022200c200dd5eb0de2006c297811f0063018c822401babd600c49f98421025a57ac9e893f30c4a11d42e386f11446146c3ce940f09461b9c3e6801b0cae21da018d5eb025e1bc42e384750e8e129c21080d501820b1c049904100a61bc43a38471028a42a48a492e302321cb401841458e621e3c15b8dd88127024c78f4143918e1f6a097d64f23ce3a42096d06b01da41e2015c02b00e9047eaf5811e81ab065c29380d4822711c408940f981f243fa086d1432cca44a2081d2a9238d03e688d913d27d23c6a072c4a715aa3a0c46392a10fb61e041fb40d5aad203e42ca40afa28644ac43e90a8814b02bc05240c5a5b640f2057c0c50182404a052c04306d23bda047cf171e3a21f47854057818200aa02ac4770039002e0218f3f00aa0184005808f00ae058c0dc8105204a029401c80fb0de240ec19390432c4e11d42e181cb02f64af416481bc814b015c8128163014a05ec0c287e31e0603542e1934119aa072a052c1632872029414683252d0a0064a76408f80c2023a052c4710d5a0adc0fc828b0145015e23880bb025601d2005c1b90096015ccb6800b2d0a0ab401ec163085a5c74264804b354a182c428936d0fa20cd401e97750b866bfc17182608017012ccb6800b204a40e4ae0828d08e20294785805328e502960be94388017012c8128ffd208e11c435281030015015602a8fa500c2004481d8471015d023e81d8ffd037205f477b803b047a589a008d0450de20044047806281273c5c9bc8f208023004402bc1b90191004682286f10372004405e809b12324de406640559f4a015c030805508e21bc478f911f25c6048202ac1b900ae032404980a508e20154057c12b1ded015623880871e2a03ec01c91c530ca4e9c88b911d02fa170c02a83a5213d02962388f11025643e2049c093021a09dc23880a5015e04b40958f20815f17ec0dc810505263c84c0e825f174902963788f152242097c39585f71a86063c6b34093a2063c4407e90f880c302f4007405783721bc402b80c9011e0184031c0ed207901868198f1f225603ec01c949926ba68148a14057817a0394052804b010e06e4378805702c61484ca284c900c2018c21296f1321a52b4049406181da026a02bc04b010e06e437880af00c61094b7891d1048a52b4106805708f60182057c09b2d2602ba072d02505fa02f4052809b019a1cac2fb878f01c904b63958041127104ae15b812180a60514b92411f809a08fc210960909be66549a2411da82e030a08dc47323f2658c00a960882270adc8e599ba822311cc2109345009a08fcb048613096613a4083c2f30ca6301a080c8b7119903fe0c2817d1eb5002e0a1800a81fb3d648f040f9a8ea0a72078c5c3039503b6b3292c528f5039633888372cc903862e1934112ca072a06dc0bf001d006e00d8590800f001c82740cd800e44da05dc00720b902c60039132815f001c85140a5800e44d204dc0072249025e00390fc8087010c809408f88e6021cd3e804b047e1084b049657099203c4274805533721b4c3a3407faca64744b7886790bb6015cca74043801e02fc79f401180c6010c04396f1084a0044309822511524654058982e80eb001c77f405588f6146c22d4049b4fa08fc0259609008b65a40c3403188e221544a180a526ca05ec3f297f08037320c2c74013800e41c2007c007207d00367a38007802600c400780e50b7a001c04d84630019003e072809b000e118c00d4007800e5e840078fa4805b5b0c8a0400d801a29aa00dc03f002616f4c21848d051a23cc424976100aa023a007c049013a03940dc848911ce3cfc00d8013001e1864003826f054e08d4a0e80e50372011417c8285062654cc083973301ce2a22006c00d073d003e04d800f208a546c47891af0e66119400682b72b5a00044c2400f800e006c0228013005a5074153924b2d0a04fc0729039001e3ff200dc0490e6a))) (q (ReplayFast.packedGroup 6 0x11dc22d85290a42038429b80a281d3581414184d08147038407480030d5e0074045847708b6148448f812d01de028c830992b1e05028e0a885b30d5e0074045847708b614340c294370146522477d4041a92a010415d412d825a03be0c3800281c303a400186af003a022c23b845b0a1a058c077815101c205b40c581810d5e007423b814b123e424c79384512812059c423840483031abc00e808b08ee116c2908529061606020c5c003123e1abc00e808b08ee116c28685290a42058c07780e902a203840b685b302963bac22886e70f7a06047c69409107e241c9a98545006a229a0c0c14b003a1abc37396052c3505b6001943700023b9a0b1c003123e1abc00e808b08ee116c28680e901de058c0a8816d290e41820b6c0031efa058e0a88163000306142d9946b0b46028ca7b887f0002517459f416382a23dd40c285b3264e241c051c46f029646bc47480a30ae20acc3f2805481fb5bbc16a862109a103a600180e901fa058c2d99039020a1abc00e808b08ee116c2908529123e052c15481612de654a41cf80310b9e6bb460141638d5e0074045847708b6148482886af003a022c23b845b0a42247c15481612de604b678d913b064e446a07ec0e9009103be00186af003a022c23b845b0a424102074c0030d5e0074045847708b6148448f80e101d2245481c40e9a0820e7c821946b1e7d0386357801d08ee1144b77407fb2d203ba030d341336a03c201ec5c30a364c44b3d40398b8604aa001c005209200e403f803d0006018481d800f085a64a2030c03900fe00f4001817511861ad435b84810a3640ec00781452be25144096935680070fa401e8003007201fc018810500c2003c2e1874332ca038477b8ffd207a00ec0be988081c3170c0ba88c30d6a058c070934101e251dc3c084b7335e280c318833306f216fc5e48bb318261b14107910280c3000c77b904701fa411201ec16d00fe000c4f58039013a00c4082803d035e018404e81af020a00c4821818519ee0f545c4406182ea5a1c0c08061208616a40c28b8c80c311dc250930d2e3900f6001803102da01fc4f5847700720274074968700c200f481d40e982c605d481d96f3055a288c290845b0d6a051419b930a80c35a1c0c0806101d1060678a911d032261920b6c0031dee0c9c821412d82da5a1ca318560822316fc4d240c981f63b9a030c4770116148422d86b508420514b75960907ee1f4402681d68073410401c80038006018479f4039807264ac77b4039a082003c03f80bd00fe032478a80fb007103268238005020a00c406490490302044409680e8830311dc0258175085a099cd52861b2e3a134425a845b0d4640f423589cf2085032600280c9209104462d9812f208a1cdc3c781be81930324088412d809669f43889608822304142d990450e6e00c40d840c982ea1adc025842d354a186c3ed87c3020a00c45fe407f80063cfa016cec72d6e3b22001d047000600b44a09044805b003c001807f005a10cc08995430e8666e4074402d805a5b0c4a0913c805b00b49649040805b00b4aa1903c805b00140164003a076003c08984770222032402396ef05aa10bc3c281751ffa04b4af58613028a05d42689041048a000c81e412d801e044408980c91ffa05f40a08175085e0b5423b809d025a16fc0c0994332124fec0d785470a9e30da0c0c2d508ee4c34095412d85aa1304096818b0b6606020c5d0ff10e6449a0c0c14100061444ac090fa825b550c16b40c9822203240968ef681930324779417ba5d6211a0a6d0931e1904b60a0803730d104ae21993128223003c03f811320765bbc16a878508ee022c08885213601044682096ef0bd216cc0a782990221044e002904882231f0c9c040c981f62a42050c019014101fe0468049813a030a018c23d1ded002ed54934b03150016024800b000a032479f4005806211c4002800d2aae211c8d782b70222028a006c1411ff90016002803107d2003403f84c1073e5c0cc6b9038801b0adc378809d058e003c00680050062002c09f814d20723bdc82098892e0660342e1828d14ca410c3f4818519be3ad4b6c80e8801b002c00680c98192003a063c14f1e7d003601883e90a5e133c26382b70de20274163800d018e16cc6e684a11b9104460be8ffc821b129444440e1ad0e058c0704005800a003c00580c9817a3bda03fd2d10061010e2199524806340ec00780c9017a010c04e8005001a04740184043813a0014021800d023a1bc403f80c2800b3cfc002904681d3410ca41903c8193002c77b4043801a63a200dc47501d1002e005801b0385002e00584710255002e088800b0085012600690128017002c81d40398b6604141cf84cf00230704601400b8192044c01c996d013a002c9f9941d0c4a4f4415380110842125c25184a1027e130437795070f7a04b4a1b80fb08e216cc0da854502f6241c48588db11da0434b72850480170324089803932da0444378800b030244f487f91c50092449a0c0d96d00de09dc07d800d0de216cc0828049036206f4812825f174603b62508b9c8073044c0648111030200d401c92a31ed63dfc9f9842101da3dda0c0c47100a6508c41f91af0301044e06481c302260274af58011208257ac07d806f001a16cc08281b1039e4112089c1c30192044400580fb00de003437881cd0226) (q (ReplayFast.packedGroup 6 0x5c1a06ac5c90187659405e88d923c2411205ec03b2ff1027e213809f00ee028e3ad9398813f109c16786470e8609a48df86988133128c7634085810a3bda02dc03f000244b489f846b00b6131c9c385b1119e6a8c46d89532155021e773808580020304015c02b00de0362015c02b0001020e04581b712e501aec00901680ab03d426084ff12ed012e045852108b500060009012808736746c7881d1b35010638e840d2be500160a586af02ce0e3c3734003803a11dc0a586af02da271c15295288003044c0018001000a0104357801d08ee021c22d814b0a3600e4a4895f08083012c0c38105003a65b404f86af08ee021c22d814b03260c74a338921008200e42e788cc80830074cb6831d00961abc23b808708b6052c28f806b0dce03bc21096090a8e057201cc4b501d1001600186af003a11dc000808708b6028c01c851b0746133c0028173055202f408280d5029654a400e81670d5e11dc043845b063a011c38e82510091001600186af003a11dc000808708b600e428d84cf07461adc051809d017a0414002804100861ddc3ef82a90205010e00e80bd283a1abc04383a30d6e11dc22d814b013a011c02a9b1f0e3a4aa432382c305e209cc2759a850d41010600e86af010e0e8c35b8042800b007405e8105283a1abc23b808708b6146c267814b063a0104023871d0092059c15480ab000901263bf85db0c5d011e2bb80468083007405e86af08ee021c22d851b029654a415483d5000b33dc13f800480730004001801d08ee00e405e81050d5e021c22d814b0082133c2e7819302c6057434086f511990106357801d08ee021c22d814b0a3a064c0b184e7008225442a6889102b90106043814b0d5e0544373403980061abc00e84770002021c22d814b014600e4267804102e60aa40b380bd2a52173c18e819302da041407040418072028c00186af003a11dc000808708b6052ca0e863d02ce1b9c154849e8073000c357801d08ee0004043845b029600e42a880992a5100e60018001030e0414357801d08ee021c051831d00722544096843b02b900e6357814b1262007423b808708b650740c9835d0dce176c317940b0f0a158c2508122800b04140188b6e8003000c051809d007205c479c8005023a000402080c2808f160c4664041803a1abc07e842f13820e8a000c09d014606bc00280391e7205c4001801d08ee1abc020810501fe269c5b2845b01f603242868f0100023c0a020c01d08ee052c357834f01fa011cb77842f1af20b543af89d301be12d4903952708b654a41558341003e087c1ca4005813a000c01c80a302e23ce40028041018600740a586af0866550c02480830dce2afc8e0877704e21a74321888d003e005c0424083803a11dc0a586af0103185492381570f2d012600e8477086604ac357814b1382116c35b83a30afa15d438e864300924aa40b386a103b209bc2cb8117037633da024c6af0087052c95486e68083012402180030146001418e80391e7205c40a5804102ce02040ec821a8103000c01c80a302e23ce4002809d063a01040b38043003a11dc0a586af0942270422d857d0aea0154d8f871d2db2195411082a5256a08ec8224043800602740518005063a00e479c817102961abc37380c30083133c00e847702961abc020815d0de602044e988cd0b0668b422d404188ee12844e0845b0afa15d438e96d905b9001601c84cf0006007423b809d0b9e001402080430185010600180390b9e057404e80a3035e3ce40b8801d08ee052c357831d00821bcc040808302da0cac13e8d6a8083027405181af1e7205c408280ff0655001600180390b9e057400e847702961abc373804100860012020c0030d5e00740a586e72a5200e42e7815d013a133c18e8175018608bc112821d0de602040c08100800b041404e80a3035e00e42678f3902e2000c00e847702961abc3458677000a0cac390844102fa06140bf82b302423c32002c0030c32027405181af099e1aec002868b065605f40c2817f008242f20a6c2ab2a5103fe0be818501fe053485e4181813a028c0d784cf1e7205c44ec89c5134e26acc4d817f14b635aa0bac0a30072000c00e84770d5e18f40ba845a82db274c06f952680d7007423b86af27f62544096851d0a9a01aa01cc03900910546357801d08ee05420b1c42703e104b600e847702961abc22d895103261534070d81502b900e600186af003a11dc0a580a3013a00e421782d502ba66e42aa8547035e05b201cc003003a052c05180e10072240c2e19267025a05bc1ea81cb00c25adc67b8309156a07244c0412d803a052c35787d92d2e514437382a509a5038600186af003a11dc0a580a3013a06bc070816f02c60f5467b812d08b6060409589512a522dec37341818a3a139c28f801d08ee052c357831d01de1b9c2a4854d0c3a0572077c0ef13a5058e0b7809d035e1abc00e84770296550cb6c96530de6193418e83d519ee04b422d8951269a135c0e9412d937a3e844fa40e1813a000c0a586af0fb21b9c0708163025905b622d89c11f4227e20b1c6af003a11dc0ba8151ab52116a096c6af02965a5c152801d0fb21b9c23b89c681df1fec0c982ef24890386357814b2d2e0a9400e87d90dce550cb6c84292ca60b3c379864d0c5e1d6c26b84e91ca60152051c1130116000c357801d0296) (ReplayFast.packedGroup 6 0x1da043c05b0002002c00e80c1063a004c29784cf08ee1abc04b808f013205dc045845b05fe14a404340998016004c297805b000200740a580c1063a025c04784cf08ee1abc15297310ff60bc4174923302121934317875b00c5025e372801d08ee052c357920719c65cc417f82a50051023e18e808f05561b94573814b0d5e007423b997f0c4608b4014845b27ca2632047c6e515ce0a941ca97310f0e0b8c17487fa810f0bc4174810900c707a4ade405b80c6004c297808724a2002c02d816702961abc00e8477363e05a400080c1063a133c04e82ab05860bc41749ae709d2042494395e1119a128420c408780c6002c0b4805b02ce2bd40a586af003a11dc38e864d363e0004060831d002614bc04e82a50faa1f3c13b92b305860bc417487630212063c31f84a1022900fe29784cf035620c401f405b80c6002c0a586af003a11dc38e9b1f02d20004060831d002614bc04e86e50092020c04381770156016a043c0630016004c00e847702961abc000809d0f9e023c12b8086811f002c0a586af003a11dc031871d00921b9400080c104521f3cb1f9b1f02d20c74009852f099e02741c682c305e20ba4d73810900eb08cc0ad84b900e9021e0a586af003a11dc38e80490dca03040419b1f02d20c7402d403f8a5e0214b038037007e3bea042c4cf3136325202dc52f099e4acc16182f105d26b9c08481f50b36128403b8cd7098e016cafb9a4515b2104a03bc52f187e193a031c00b013a0c74031407583d22332031c14b003a1abc23b80ab03a5016e7278eb310223aaa02bc2f3300a5ee2009c0132081014e07c8f7a8053022c0bb89af13be276440a89da8027002c00e847702961abc000809d019a00ac009802900ae1f3415581670cee014c0c1405782960532014c6af003a052c01584770182033421d80290fa6007423b814b0d5e0aac0b380490c5e17643b0876c805300740a586af00560532009c00100161abc00e814b08ee03342e4809d0026078401484270c321b9c3e685590aa2018c0ad801700ae233427682f105e61fec16181688053002c0a5801d08ee000400981e1018203342e486af08760c7401487cd0ab212c44664053a4661fea014c00b063a000400e801303ce17244dc814b003a1abc23b80528027002c00e84770d5e052c00080cd0b92027400987cd04ae016c30c8063002e00a402b8b1e80b70274005801d08ee1abc0a5800100261f3412b80c1019a172401640138b92609437380130ac5015ea0c8696805b052c357801d08ee0c740168b1f00a704cc22d402d82961abc00e847708760c74cbf8b1f268d00ae2e498f70fb205acc1286e700271474ba4400b8016036c000400b80b600ac00580010b8e659c823800100b6002c015805700ea01dc04380370026002c015805b0002015c03a808500ee021c2e384810f1e1cdc02987c30b620394251802c80a71204852912708d60f74029829924da1a9c08c88472b0a237428a40878056002c03a805b0002030404285c700ae01dc2408f1f1e163c5c78d87370f1e5dac28883dd08d61f0c2d8890f120e22c448091af11b61a8c41495d12ae61f9426c86350b26567c3934077810a01d4000805b001600ac02b80c10902021c7bf8f771ef63d4c03b873708d6695c2d885111eee0f747bf86a7291a0674a7589351ed6130436485e93439021603a800100b6002c01580570b8e108406a808f010a00dc04b8013a152004c89e40978f1e2844740408f801600ac02d80750002171c21080d51e9a1e3c74085b11e9101de06c8f7a80eb002c01580751e7e01dc01b903d02f65ec203ac02b00b6002c000842101aa41142e3878f00ea2b8c74084ff262e39c203bc19f000101d63c78bfb15c6078498b934080af171c240808b032e149cab486b7113e623402b8019008a03aa009c1490f8616c420e400ba08e410c00580131e7e016c03a865b00ee57ac8129aa9108e236c062407788de02f404d407583360002005d04300263cfc02d800f00ea014c00580c32079002e000800b227a015c057400b8002002c82085c900ee04bc81240778f1e1cdc2d3809900ed01d6007800108de03040478f1700ae0f7426e8f1b2ba2143ca4088dc80af11dc2e4809e80273cfc02d80e901c202c4104892d08fa108cd398b55118a014426c864704620384000805700ea004c04b850f0b3a6aa40cc884681d3016c79f80e90002015c23e8f1d228602c400584212202013409793450c265824cae878f11be05142529659227503a602d800f01aa108403b904481c3191c08d40d98a5e3dfcd2b878f01b209dcd238d4b2d6e352206cc12f268a237c74d862702850356b2791e72c3501decae84a500ed030e353811e817b4b6c46e88e51092211442e9aaa813f022ca82804b0d6a051203bc5a726b5016e81d802b000201dc2e380851e7e11dc04f80bd225a4ddc02d40bd813e030c05e80010b8e00ec23b88d911ca4784a519301227a449c3a1846b338220fc9af40c3a6ee40f204fd0470002171c0614077810a3cfc03b9047017a2394062904280ef021479f806f005601dc06a910327d2027c8a440d580ee00ec1ed8001106a440406a90ff098e528cba5859d0a1e233c48686c1306d03562e499653046486ca094077a08e000406a80bd11b24784a518303227a17a43a184270c8e09a403b869904da)))) (q (q (ReplayFast.packedGroup 6 0x574210814b0d5e4fec009816d02ce01563ec854d27a20aaa029c6f50072233200fc013000a002c00e847702961abc00085c90b8e00ac00f80172546018c1fd807702d900ae00e85c70b9211dc0a586af27f6231c02a802b009200e41fb4049803a11dc0a586af0c2e0122015c14b03261abc00e84770c9a00ac01c961a805718849f2946d26a212e4d534013800a002c0a586af003a11dc00095290dce6384312802b02ba030421083f32692274c06f805308ae0104319855b03c207b400999ea80a74fec3d999d70ff500ae002800b0296007435786e70c1e188431298e1000217242e38053002e018cd2e81f303de00ac00b801f08ee01de022841880c7002c02ac4a10039014e00586af003a052c23b8005000217242e393fb0dce638402481f308421b9c01c9609002a106425c946d0f66074a024c9d301be0bfa002c00b003a000405f8004808325dc0208aff0a06261a020c05509fa266a01fc691015500ae59b8ad11336260440c899e80532bd45738168804f032c46640138a6a086a002c00b003a11dc0a586af0002027400985c7336e001418e86810d161b9c0ab91c0800b002c00e80010026171c0a599b7123e11dc3578027005607840f38029099e05dc00286770306011c58f845a805300740a581e7005100ae000800b0026009c00e85c7360e052ccdb84770d5e00ac67181db03da00fc26788cd00821924ac881670dce0e141e89251260d0106005801d0002171c46684d9360e052c48f84770d5e060c39080470566116c0d5995b019d00fe030936080570274000800b0026009c00e85c70296030448f84770d5e00fc373802b099e01244d787d502be2c7c020980512ae2232024c0010016004c00e814b0b8e086a014c5c7005100fe00e814b0182171ccdb84770d5e19dc0c18721246600ac2678041300a0b0a015c01d0b8e052c014c6af163e230a013c00b0026247c013802b00ea002c0a5801d0d5e00ac3738167004e133c00080130b8e66dc060843b0052247c01f81ed070a011c4d781ab283500fe0058013000200740a585c7123e00b401f404183ea4794466403f801600ac0b380270002004c00e814b0182171c48f821b135e0a94029402b804e133c009800100161abc00e814b0b8e66dc060843b005200ac0f081e7008e2c7ca0d402b804e133c009800100161abc00e814b0b8e66dc060843b00521fc404e8477005607b402388cd2836137c20689770e424a942d886332c7e67aa015c0130002002c00e814b0b8e247c015802d94b2086a015c0270026000400586af003a052c2e399b7018210ec01484cf0fea11dc58f845b008e69d41289805126667ac6a840278026000400586af003a052c2e399b7018210ec01487f1118600ac013802d02ce1b9c15587d332fe00fc2ac83150ec500fe000800b0d5e00740a588c30b8e01840699360805b000400586af003a052c00988c30b8e00b40f38b1e805b002c00e86af0026230c00f80010296171ccdb80c10876072c03087d326c2568c31781db005900a62e384770e3a010420684cf119a075448d40138016052c357809d0052004c01f804911721b9a024c01d0d5e052c0b18477010100fe00e847702961abc0b48183363e19d43738ead2381004e000800b003a00a406086af0296058c009852f08ee027401f804902ba07cc2cd81e903de077403181670dce1a8414687bd2a4e096413982a500ee3cfc0a983ab27b2413203bc52f1382116c28696410109018e573801d0d5e052c23b86190c2a182403180770dca549c2f982e9253501de5738213267a0ba49f2833d135d018e2f484cf13820cac22d93e532b20e7c1f88f3e809300fc57380010016007401480c10d5e052c0b180130a5e133c04e804900c6007423b814b0d5e015c0f085d9119a5644cfd8075800a05da031c09d0002002c0098029007e07a4024c01d0d5e052c0b1852f099e11dc0248691240e338c3af82ff09ce022c7cb8cd7098e2c0c57d881515fd012600e80c10d5e052c0b184cf08ee128402b85d92b221b9ca9385f905e20ba4ce4403f80160074357814b08ee0274055800b029600fc0b38049001600740a5805b8942057a024c499034220444048e48807f00a40058183003a1abc0a58163002614bc23b80010c3219dc0ae81dd03d207bc01f82ab0e02494493584e70f5a231c3d7813903f900fe0058029030619dc000815d03d207cc00e86150c32052c3578477363e05a404e803f30720b0a01fc6e52d9e078c1614029802614bc005801d08ee052c3578001063a00fc01481670dce0a34024952705de0ba4919865504420a9413a80c108760bec3d140498016052c00e86af002614bc18e803f00521b9c0b38477000202740b49b1f339e088415292b5018210ec17d93ef20dd00a600e847702961abc00189d301be05b401482fe807f002c18e80130a5e133c00e814b0d5e0004060805b00921b9ca9382f105d2042401f800524a2018a01fc00b0d5e052c00e847700b60124373952724661934178800101820ba40849ae70d2217e43d487bd15ce0c74009852f013a07d42cd84a11d1200fc1f087d50ec6063c327404980b60004005801d0296030418e80130a5e133c3578477013a021ca9487a92a4e17e4348877f05e20ba49199ae70212193402487630452020c03b9a8f00e901de0fa84a114b2) (q (ReplayFast.packedGroup 6 0x1d8a05ed479144d005e000808908f2170c28d801681770a6cd119a651991026e35a809a816f0bb4a2340a183ee028474f88091d35028640188151d3902764d28155013a207c40b8e60813b055473188251dbd00ae01b802a8133071c0684095813202545d3866b183902666128ba90cc2307a04ac65d0cca2e92046c6250c2e09da043c4f1174101ae5d584fd1745010e06183928037015c79f80d5011a027c820801b02e2007c77b814f0b66027c03780fb020a02ea00dc001208202dc77b801b289e40f200dc001208202dc77b803100a20234035848300d2006c25084a30842103421380bf20c5006e00080310036037ccd280870002149c0d3813d0142010a043c001034e63ec00d91b70c965e22035c0d52d864102021c001006201442bc84a50b36010c26c8527018202dc04f81051dee069c062954b327604f409f8343004203ac3e4801b00d6063400081a7021e027c2b29017099e03ec1cf8b8b180a302c5ec83ad0f4a54fc45e89690fde1cb4890406b8002022409f84cf0062120c04f86fb281e4aa410a87d50dde0a341c480950f16212c3c688ed00d603ec1cf850680d7133c0358e4c80a3000429380c1034e120c2cc809928ea5d9a00dc00100d2006cc7d40438002626c26780b7013e041477b80510942010c7bd4051826e2fca021c0bd1e7500c60448001013e003c05b803100a2010c0d385270906030404c80eb027a629c0f58105013a039438d87090e16128404340a3976e2eec40e8bac810f2fa45fc881d17f9014604480010a4e0144c7d84a10e361c22028c00100d2256c00d40438112000401881a70a4e010c02880eb027a629c046800f010e02dc48f809f02f20ddc07a871b0e1212840828ef700e308f45d74051811200040188527034e120c0ac4043800202240188527034e120c0ac8001013e03acc53804302c23cea021c0010062069c293813d0582120c0a340318002069c24180ad0042629c00780b3010e027c0bc800109065da40d380ad0042629c04e813f001e02cc0288023002a02dc48f809f06620ddc1bd8105139a028c021921b2cfa0624bed82591e7e3bdc01b803100e1010e000800f034e120ca6084a509425da40568021314e027402140a38002069c24185272ed20cc44e6800f015a0084c53837b06ee030435a809d0166019c0118015236e247c05187090942129438f86552cfa486c02140a3811200040d38483015a01948db84eb0eb64b3429397690662273401098a706f60ddc007809d027e02cc0118015010e02dc48f809f0af222bccd280e1085a59f490d80a301d203dc7b490f3263243a207bc1051dee08f45da40e9820a3bdc07d80e881c31e4c070811101eb408414c8f5e81d32ecc5c081c51759021e04480010a4e069c24185c32cf6230ca6089230e361ad4bb48087015d03961bd93dc81c3041401740df8112000403485270f9212944a799bd0e11036e3ec8745111d036600080b71ded035604f901281a702e4000408981120002067d1f90c9a0512066c1d314ea0bfa065c03701935d449d69352818b069c2c040c3816a0d02023c04709550306044847908b502fe20f84d929f2212c47688430b6603ec99285092d9619bc76140bd8a5e16cc064989b1805006e044801b0e2a1f22058c25f21f5027e04f8000815f4d042599476803b097c882801d21f502ae259808901d64b340329a9c813f02e4007409d875e0dc40a3409b8caa1c7a04cc47901121154135800b0b31025eb0d84b309d265a40834055924e1abc0a5808900c601240b380550dcd024e23c80892d62156a047d9a50001022eb4f828d2b5e4b1c425845511a618e4373408782ca051a042c479011207ea022c093008901ee2108069009a01ec9a2408380de0412040c3bf05fd01de24186fa80eb5acc1a083b90159018e007805781660002029c7810285011e25184a51d01010627384ed0eb60bb43cc403f82965432016d64f2d6e5142015d94b278100a63c299a0804f0224502401f816e00060008fa4802f005c22d401d8d4a1cac197401787a6002c2c740138ebe149400584cd0b1d002e29287b108b500163e185b92701000608980010016007405f800b0026007423b80050002005c96c831c802f00740a586af34024a8cc7080170055004e002800b003a11dc0a586af0002004c00f815d25b210840298029004e005c01f816707fe249400b814b003a11dc0ae92d9007e0ffc0b386af0842014c01693af070a2c7a01fc3f3008207b458f402d88ae227c00e815d084211dc0a597292df6132401e802d2e3669dc27580f72c8500b622b80d30b21009e48f86af3212524403a801d0d5e642423b93fb029600e40ae801d018252440b386af32120e8c23b93fb123e108496c814b27a209dc0138221339e160c0238d5103da00b2013c01d018209dc48f814b070a009caf28d51005b00b4cf5402980161abc0a5801d08ee004c002801f25b205742108053000205b4014803f02ce0784492804080a71d743d499ce807f002c00f80010052078400e800502ba108423b814b0d5e4fec03180528053002c00e84770296007c00986af013a00a401f8b1e8053002c009801d08ee052c002801f02ba108496c86af02da059c014800101824fec0c986f500c600e41ff88cd00ae00640ea8655026a678a031c00b003a11dc002801f25b2) (ReplayFast.packedGroup 6 0x53c00240198002005c02b95eb085a035400f8ef70016007400c99b90ce61d0cc7d91051f064f8c8974019802e41240008089002e007421680570016185c30d860b2bd603540dc85e908f2591c9a6814508b60fe4351930b055e486c00c80351e7e024425f884f09da24f417682f115321b3c3cb82ff0f7a365200ec00100ae002c30b842d01aa007c77b8f81229a1d0cb2399b9225a672c8a240178016185c82380571e7e1cb4352800b0bd257ac00b884f127a0a643654017aa3a409200ac001009a108402295e68027513c06591408017000400580b92dde041400984c11d220fdcb0d82770942005400b801d008200e402184f51aa90076016801a802f2cc403540158002004c26083ff006a586c748800b0172008cb778ef7024a0054058825f0192441200ac00b2089004e00080b92dde04140058ef7002a005c2e180131d2209dc00e823d024a16fc601401d847a2e7a009c001004a005400b85c308f202e4b778105001602cc0118ef7099200f43f2801d002609dc044879124360abc11e8b968027000404484cb0992170c23c80130046013405594e300a2542405381a901ae5f9200ec0010112132c0098027003a013405583d2803b022477b879100aa007482240258002005400b80270016008c210961b337253943a340178002002c0118017047e586c05d960f28f246da00bc00101725bbc00580b300463bdc79f903d006e005c86990490196450a00bd38f2025005600080b31e7e000400d804b01725bbc77b8037002a005c809401580025bbc77b8037003602e401280150b5216cc89d402580025bbc77b80370036012c05c81050016008c018804d268a0d34250805301f630540d88c130cba0092029c037002900c600096ef1dee00dc00d804b017200c400a404b8002002c01184790842025c11f403180025bbc77b80fb001609dc059801b017204140d68031094206c46098ba30cd603a2018c001001602e401196ef07ee1afc0828094802f053cc48938f20d5005686880a521a5002e04480012dde10b4af59aa5002a11e400580ad0172041401a801907ee02cc011801703f600c4025960f00a6154c5fa40538112000421683f7354a005423c800b015a005cb7780b3017257ac00c8035004607ec018804b0996132403a806d00a6486c3a286ee80eb000421683f70062132c26495eb01660abc3a2940f31c101b6044800108f202d403a80bf0772051c03f84a52ff9014e6ca83d5253e6b1c05b404b81125064c80831b05d202dc02594e524360abc0299ac729da25942aa80c280a7012ca7286a30996132408280bf028e01fc1be81270e521ef40298bad177a204c5d940539dee065491381368063000423c8023002e02e421683f70b9e54940188001011210b400b80b90b9e11e41fb952500466a9400a800b015a5bbc08280b300da014c0b8812913e501b600085cf1e72068c5138bf480a702240008479085a0fdc00b80b90b9e549402999a5004607ec0864017802e006a029c08900a5005e0009aa5002a11e400580ad035210b41fb95eb0166008c00b85c33372009c2c592cd29525494322867b015e486c157855900d9002e0008089004611e4054808100fa59ec005995480fb00040448479085a02041fb8087013601f42528547309601fa03ec001010e02e4b778105085a0fdc59b80232f5a01f204dc42d07ee008c8cb807f0e8a129404d82eb0492640434f409b8002022423c842d01020fdc26584c901526a9400c95eb017202cc011876312de02d446397e1055e08541b282c4810f008ca3c80ba8103000405c801b0b9e000400d842d07ee57ac01196ef08f25494cd2808100631dec0184081800265a405e99db232e034434f407f8d3a1a6418f9900804b0094a27802b22e50096012913a80ab0c1c8a4403980722e8a021c4ff09f2353a01cc087173d00c6044807e805f022409380428047000405c8022804b4e3c8b7402380ae00c4cb396ef1dee008cb278d57025e47fcb5b831d047a0fdc251921b055e028a011c09b004600040448479118e00c403484212c36033c0ae95c880470004012809b00ae00c4cb3802f2dde11e401184a301c1008e0448001118e057c4a58ae701020bfc05682e935ce005401183ff007208e411b838b056201549d74039800200541ff80c5055e249c357805500710316044878102ce25940a19aad24dd009604d80570062659c01783d515320e0407283850d220e8405d80e1094600944d88235243502ee00084212c36289caf3409b800200c4017809b084263ecb0d95e7334a1c345138a990189026e0448001007e015c0189967005e11e407084a3013a0e84012809b05fe02ec90d82af136102ee04483a101360f5c54c97c1009a3a44d7c823503fe093cb4781451aca407c05d409b87620ed404d8ce281d33bdcd2381b3024a672c89540e1806200bcb7783f7166e04145fa409584ee3bdc11e8095208900c601884a107ed00c6000802f08f2034c2e78089261900be01785c3003500be04f96ef32ce038474895f1020a006c0448031013e4d04a28890302de5adc1c7921b005d038604480e081cb059c0a586af070a1b9a070d31700350346139930e818b20f406288171016209473540c5818a204c40f8ee4818b399c4028e6880db01b46cc40c39b3e36744028d98817f022405a81313096))) (q (ReplayFast.packedGroup 6 0x27c031814b0032009c28d807701be1b5c36a8715318603cc014804105de0e84017401980960174001800f0e8a001c0a5801900820b4cb0780928033553ca3c93f6800f1294001c019001e034c00380630fb2012479d80fb0b7e0084a0c80030046023c04c830f072a57e45f58c1b103a305a011c049001e1284011801f8096005a001c021001e000c8ff84a1003d008600780d3000e018c00c80491e7616fc07d87d900422a6402380030942306c60b88151831008600780070fb202740e985c300420002011c00f3372000c010801d004613b4a32802d28f200d2011c00f0092001c3ec800333720074010809103a60014031805d0046036c322803c80476804c9a879a8043003c00387d9010e0c740124003801e66e40698007153200840118067010e000c28e84e90095008e0078021323666e400e80070fb202440504021801e034ccdc80070fb21b9c377803f08aa67e4b4799ef0141007e00387d90d160c6cc8097588033005400780070fb2022ca0a859b0b861abccfc84a1001e034c00387d90142036400b804b00a208f402f81b0800f003c06a81b9000e001402b80190b86014c03b99b901e200ac00f816f0086025ccaa807c8033001c0118019004200c4b2787950ef25d62018c021000e03540dc83d50139008606a84a119ee06e41ea80d9010600c406c401981aa008c02b801d000e0bac174807f0032128406c80210266019c04498c3009d00860dc83d51396479c0e940198046015c003808f01b20064010976480330bac176800500ce02242ad98c3144e00642544023803e021caa8802301b100c607d8be88047001c06a81b9010633dc1ea80fb00462fbc4018bf0805700142e1945101e24b5c032816e804b007406681d307820efc00087f300821abc033802b007d008609982aa800f003c00387d3003a0014069808f07aa008400f804d008601a401a8c8300a617e2010c00701b25adcd838016800f00c4012854900ce155c3e9800f003a034c044807507aa1ac436e800723825adc17582e9063e051c010804109425b8a018c0250a92019c2ab8031003a034c044807507aa1b74bd69849000d00c604f85d2804b170c0074007a78e059c04880070aae057a003c01f006600949e381670fa61f340248031000e50bc01a4031af5a5c541248036804b00c40129545265e0c4401b400782ce1ba49e380910066001c3e9803500d6008607180b6800f034c003802118a64a1c18897ad265e0252010cd3d27ba0114010805480674f1c0b3809102be4f1ca8387cd0aae40e4c518c531a7a0cec9ee94270072008401a401f80b6003c00e800501a6036400f80573372021c03084550d6200cc03a86dd0aae1a84113804b16122804bee803d07aa09b4035d2870afd00ce02d800f01a6021ccdc80010065018600e806b011256a4373405b801e0364213801680b3018c79f8299208d014607383210215013e02e8016809b128c02d40118372013400780d901f6003c06c8005099e626c0418010807b00f4028404d8b6616a47ca4029804e170c04f816f00520f4a024c0d9001d011e18c810a807b01bc027403780de09e2012c0251ded00ae22580ee800701240014029800a0182011c1b900f1007e00e952480330064011841e801b03540058029001e034c00b806f01f6007c082800d0b7e06c439b8731208e2824824401f8052003c02b801e8017002c0074029801e015c79f865b002a035407d94212aae212c42193250cda296c00785bf008e355c0d8401f818e410200bc01f001e034c02b80150076005c7bd8f7717063d7a00bc01f001e006c00f800f01a6005400b802921a214648694029802a00ecb61938f2275005e00f800f01a6005489390cd098e005a00fd03d01aa005402c8f63002a035400780570076212496e8f3f2aae4c0409f84c126824e3c8214015a07600140074013884e00f2002c0050017015c79f400581aa007c77b80370372002c00e80130c4e184c3128005208e005481e8059047a01cca2780cb339621048209049269a410c4cb80810051005600a80128053007401586a3002601342e1829906a5004e009801f1dee001412f9024800b0014822401381aa007c77b966d002600a48234015800a005403d4029803e1b0c77b401381aa001400f8ef7006e002c036904529ee02340dc8105047a00a40098b9d0842449a014c00b0c42183c00e934d005201d4042855a80db035400f966d1ded004e00999cb00da44ea042c01f001602340764001810a0002044c0c10001009e013800080f701ec0004029811200a203bc08900ee0002049c093000101260448048812f1f24000409581ba0002048c08903f5021e1a58000810302240a2407f81120bfa03ec709000101d6044897280db0224a48406b81122542034c0891275019e493800080cb5304000405db1f6000202ad3e70001014e044890280a3599c000404babce0002022c8a50001010e91d8000808346dc000403dac8e000201cc1a5000100d605680008063019c000402d80ca0002015c08908b5009602e8000804711fc000401d88f2000200cc0690001005e015944f2251001600080570016185c21680d5003e3bdc00b8019000a3e0489f914d006e53dcb23884b29ea44b2002c019002e015c00595eb01aa06e42f4800532ce173c00c801a800b44147c19141053e) (q (ReplayFast.packedGroup 3 0x3c024809f000608f404180d50b7e06b40d880170026109c5fb99b90aae000402f4005801a4112001c015000e1484001805900160014b66855c800b012404f8009047a0012004c0070a42003c001805900163a8c26085610942170c04f8049001204ec584801e80131284041837900e1001604f80490106001c290800300b2003c02b800505622ebc25084f2800f00540018059001e002c00396cd2681001e04f80490106003c06a804900060164ad7884b108600ec07d800d2e4a4d4c004800720da402483f8141084e2dc2003d4451ff9000e00180170091000e001800f0946012c02e8003001e1d140038005003a) (ReplayFast.packedGroup 0 0x3c000801b01aa005402b800300020042001c0d52d864104000c049000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40872 : (runProg 6 (evenMask 217) (s40872,get4 s40872 0) p40872).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1043 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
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
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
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
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2556 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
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
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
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
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 49, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 50, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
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
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [58] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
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
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h10 h24 h36 h38 h44 h72 h74 h85 h88 h102 h108 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6185 u10 10) u24 24) u74 74) u88 88)
  have u89 := (R (R (R (R Z6186 u10 10) u24 24) u74 74) u88 88)
  have u59 := (R (R (R (R Z6187 u10 10) u24 24) u74 74) u88 88)
  have u123 := (R (R (R (R Z6188 u10 10) u24 24) u74 74) u88 88)
  have u21 := (R (R (R (R (R Z7215 u10 10) u24 24) u74 74) u85 85) u88 88)
  have u64 := (R (R (R (R (R Z7237 u10 10) u24 24) u74 74) u88 88) u128 128)
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s40872 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u64 Z3265 64),(R (R Z7178 u10 10) u74 74),(R u1 Z3 1)⟩,⟨(R u65 Z872 65),Z4224,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1765,Z5021,Z1765,Z1765⟩,⟨Z2563,Z5633,Z2563,Z2563⟩⟩,⟨⟨(R u72 Z185 72),Z3472,(R (R Z7284 u10 10) u74 74),(R u72 Z185 72)⟩,⟨(R u21 Z1046 21),Z4446,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R u101 Z1998 101),Z5135,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2681,(R Z5771 u36 36),Z2681,Z2681⟩⟩,⟨⟨Z608,Z3727,(R (R Z7507 u24 24) u88 88),Z608⟩,⟨(R u27 Z1399 27),Z4612,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u44 Z2239 44),Z5285,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨Z2827,(R (R Z6758 u10 10) u74 74),Z2827,Z2827⟩⟩,⟨⟨Z729,Z4078,Z7837,Z729⟩,⟨Z1539,Z4922,Z1539,Z1539⟩,⟨Z2418,Z5440,Z2418,Z2418⟩,⟨(R u121 Z2978 121),(R (R Z6979 u24 24) u88 88),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u64 Z3281 64),(R (R Z7199 u10 10) u74 74),(R u65 Z25 65)⟩,⟨Z920,(R Z4276 u36 36),Z920,Z920⟩,⟨Z1845,Z5044,Z1845,Z1845⟩,⟨Z2584,Z5661,Z2584,Z2584⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3563,(R (R Z7334 u24 24) u88 88),(R (R Z323 u5 5) u8 8)⟩,⟨Z1115,Z4500,Z1115,Z1115⟩,⟨(R u72 Z2055 72),(R Z5156 u36 36),(R u72 Z2055 72),(R u72 Z2055 72)⟩,⟨Z2699,Z5789,Z2699,Z2699⟩⟩,⟨⟨(R Z643 u5 5),Z3775,(R (R Z7649 u24 24) u88 88),(R Z643 u5 5)⟩,⟨(R u91 Z1430 91),Z4659,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u101 Z2311 101),Z5337,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z2855,(R (R Z6826 u24 24) u88 88),Z2855,Z2855⟩⟩,⟨⟨Z760,Z4116,Z760,Z760⟩,⟨(R u27 Z1558 27),Z4944,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u64 Z2438 64),Z5474,(R u64 Z2438 64),(R u64 Z2438 64)⟩,⟨(R u57 Z3111 57),(R (R Z7038 u10 10) u74 74),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3352,(R (R (R (R Z7232 u10 10) u24 24) u74 74) u88 88),(R u1 Z45 1)⟩,⟨(R u27 Z941 27),(R Z4330 u36 36),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 Z1879 37),Z5079,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R Z2619 u59 59),Z5703,(R Z2619 u59 59),(R Z2619 u59 59)⟩⟩,⟨⟨(R u72 Z397 72),Z3594,Z7388,(R u72 Z397 72)⟩,⟨Z1194,Z4540,Z1194,Z1194⟩,⟨Z2117,Z5180,Z2117,Z2117⟩,⟨Z2762,Z5840,Z2762,Z2762⟩⟩,⟨⟨Z673,Z3818,(R (R Z7676 u24 24) u88 88),Z673⟩,⟨(R (R Z1499 u85 85) u89 89),Z4692,(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,⟨(R Z2353 u38 38),(R Z5375 u36 36),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z2888,(R (R Z6906 u10 10) u74 74),Z2888,Z2888⟩⟩,⟨⟨Z783,(R Z4150 u36 36),Z783,Z783⟩,⟨(R u91 Z1598 91),Z4977,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u64 Z2455 64),Z5525,(R u64 Z2455 64),(R u64 Z2455 64)⟩,⟨Z3167,(R (R Z7070 u24 24) u88 88),Z3167,Z3167⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3403,(R (R Z7252 u10 10) u74 74),(R u65 Z117 65)⟩,⟨(R Z1011 u24 24),Z4394,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R u37 Z1960 37),Z5108,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2651,Z5747,Z2651,Z2651⟩⟩,⟨⟨(R u91 Z541 91),Z3647,Z7440,(R u91 Z541 91)⟩,⟨(R (R Z1356 u74 74) u89 89),(R Z4576 u36 36),(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2209,Z5235,Z2209,Z2209⟩,⟨Z2792,Z5870,Z2792,Z2792⟩⟩,⟨⟨Z705,Z3875,Z7759,Z705⟩,⟨Z1515,Z4730,Z1515,Z1515⟩,⟨(R Z2380 u102 102),Z5401,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨(R u121 Z2942 121),Z6935,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u72 Z814 72),Z4184,(R u72 Z814 72),(R u72 Z814 72)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z4997,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u121 Z2525 121),Z5591,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨(R Z3208 u128 128),Z7131,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u64 Z3269 64),(R (R Z7183 u10 10) u74 74),(R u1 Z9 1)⟩,⟨Z894,Z4232,Z894,Z894⟩,⟨Z1796,Z5027,Z1796,Z1796⟩,⟨Z2568,Z5640,Z2568,Z2568⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3495,(R (R Z7290 u10 10) u74 74),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z4458,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨Z2011,Z5139,Z2011,Z2011⟩,⟨Z2686,(R Z5775 u36 36),Z2686,Z2686⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z3743,Z7513,(R (R Z615 u74 74) u108 108)⟩,⟨(R u27 Z1403 27),Z4622,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u44 (R Z2248 u36 36) 44),Z5294,(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,⟨Z2834,(R (R Z6762 u10 10) u74 74),Z2834,Z2834⟩⟩,⟨⟨Z742,Z4088,Z742,Z742⟩,⟨Z1543,Z4926,Z1543,Z1543⟩,⟨Z2425,Z5450,Z2425,Z2425⟩,⟨(R u121 Z2982 121),Z6988,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u64 Z3285 64),(R (R Z7205 u10 10) u74 74),(R u65 Z29 65)⟩,⟨Z925,Z4288,Z925,Z925⟩,⟨Z1851,Z5049,Z1851,Z1851⟩,⟨Z2588,(R Z5670 u36 36),Z2588,Z2588⟩⟩,⟨⟨(R u72 Z334 72),Z3569,(R (R Z7339 u24 24) u88 88),(R u72 Z334 72)⟩,⟨Z1141,Z4508,Z1141,Z1141⟩,⟨(R u57 Z2067 57),Z5165,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u37 Z2712 37),Z5800,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨Z648,Z3784,(R (R Z7655 u24 24) u88 88),Z648⟩,⟨(R u21 Z1455 21),Z4666,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R u101 Z2320 101),Z5348,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z2859,Z6857,Z2859,Z2859⟩⟩,⟨⟨Z768,Z4124,Z768,Z768⟩,⟨(R u27 Z1566 27),Z4948,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u44 Z2442 44),Z5491,(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨(R u121 Z3132 121),(R (R Z7043 u10 10) u74 74),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3373,(R (R (R (R Z7236 u10 10) u24 24) u74 74) u88 88),(R u65 Z67 65)⟩,⟨(R u91 Z967 91),Z4344,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1894 101),Z5084,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2627,(R Z5714 u36 36),Z2627,Z2627⟩⟩,⟨⟨(R (R u72 Z404 72) u88 88),Z3615,(R (R Z7423 u24 24) u88 88),(R (R u72 Z404 72) u88 88)⟩,⟨(R (R Z1198 u85 85) u88 88),Z4548,(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨Z2148,Z5187,Z2148,Z2148⟩,⟨(R Z2774 u38 38),Z5848,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z680,Z3825,(R (R Z7682 u24 24) u88 88),Z680⟩,⟨Z1503,Z4704,Z1503,Z1503⟩,⟨Z2358,(R Z5379 u36 36),Z2358,Z2358⟩,⟨(R Z2908 u88 88),(R (R Z6911 u10 10) u74 74),(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨Z790,Z4158,Z790,Z790⟩,⟨(R Z1627 u24 24),Z4984,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2476,(R Z5542 u36 36),Z2476,Z2476⟩,⟨Z3178,Z7087,Z3178,Z3178⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3441,(R (R Z7257 u10 10) u74 74),(R u65 Z127 65)⟩,⟨Z1019,Z4404,Z1019,Z1019⟩,⟨(R u37 Z1970 37),(R Z5117 u36 36),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2658,Z5751,Z2658,Z2658⟩⟩,⟨⟨(R u91 Z550 91),Z3663,Z7450,(R u91 Z550 91)⟩,⟨(R u91 Z1379 91),(R Z4584 u36 36),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R (R Z2219 u108 108) u123 123),Z5242,(R (R Z2219 u108 108) u123 123),(R (R Z2219 u108 108) u123 123)⟩,⟨(R Z2802 u102 102),(R (R Z6719 u24 24) u88 88),(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨Z712,Z3882,Z7770,Z712⟩,⟨Z1519,Z4906,Z1519,Z1519⟩,⟨Z2395,Z5405,Z2395,Z2395⟩,⟨(R u57 Z2950 57),Z6943,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u72 Z818 72),Z4196,(R u72 Z818 72),(R u72 Z818 72)⟩,⟨Z1712,(R Z5002 u36 36),Z1712,Z1712⟩,⟨Z2541,Z5599,Z2541,Z2541⟩,⟨(R u64 Z3219 64),Z7140,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u64 Z3273 64),(R (R Z7188 u10 10) u74 74),(R u1 Z16 1)⟩,⟨Z904,Z4242,Z904,Z904⟩,⟨Z1801,Z5034,Z1801,Z1801⟩,⟨Z2574,Z5648,Z2574,Z2574⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z3512,Z7299,(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u21 Z1101 21),Z4470,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R (R Z2035 u8 8) u38 38),Z5145,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨Z2690,(R Z5780 u36 36),Z2690,Z2690⟩⟩,⟨⟨Z619,Z3749,Z7558,Z619⟩,⟨(R u91 Z1422 91),Z4640,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u37 Z2285 37),Z5304,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z2840,(R (R Z6794 u24 24) u88 88),Z2840,Z2840⟩⟩,⟨⟨Z751,Z4098,Z751,Z751⟩,⟨Z1547,Z4932,Z1547,Z1547⟩,⟨Z2430,Z5457,Z2430,Z2430⟩,⟨Z3093,Z7011,Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3319,(R (R Z7210 u10 10) u74 74),(R u65 Z33 65)⟩,⟨Z929,Z4304,Z929,Z929⟩,⟨Z1860,Z5054,Z1860,Z1860⟩,⟨Z2592,Z5684,Z2592,Z2592⟩⟩,⟨⟨(R u72 Z381 72),Z3575,Z7347,(R u72 Z381 72)⟩,⟨(R (R Z1145 u85 85) u88 88),Z4520,(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨Z2086,Z5172,Z2086,Z2086⟩,⟨(R u101 Z2732 101),Z5814,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z660,Z3792,(R (R Z7661 u24 24) u88 88),Z660⟩,⟨Z1476,Z4676,Z1476,Z1476⟩,⟨Z2333,Z5358,Z2333,Z2333⟩,⟨(R u64 Z2864 64),Z6887,(R u64 Z2864 64),(R u64 Z2864 64)⟩⟩,⟨⟨Z773,Z4134,Z773,Z773⟩,⟨(R u91 Z1584 91),Z4957,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u64 (R u44 Z2447 44) 64),Z5503,(R u64 (R u44 Z2447 44) 64),(R u64 (R u44 Z2447 44) 64)⟩,⟨(R u121 Z3142 121),(R (R Z7049 u10 10) u74 74),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩⟩,⟨⟨⟨Z88,Z3380,(R (R Z7242 u10 10) u74 74),Z88⟩,⟨(R u91 Z979 91),Z4360,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1898 101),Z5090,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R Z2641 u123 123),Z5723,(R Z2641 u123 123),(R Z2641 u123 123)⟩⟩,⟨⟨(R u65 Z443 65),Z3633,(R (R Z7428 u24 24) u88 88),(R u65 Z443 65)⟩,⟨(R (R Z1330 u10 10) u25 25),(R Z4558 u36 36),(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,⟨(R (R Z2166 u74 74) u108 108),Z5191,(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,⟨(R Z2779 u38 38),Z5852,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨Z687,Z3839,Z7701,Z687⟩,⟨Z1507,Z4714,Z1507,Z1507⟩,⟨Z2365,Z5383,Z2365,Z2365⟩,⟨(R u57 Z2916 57),Z6917,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u72 Z805 72),Z4166,(R u72 Z805 72),(R u72 Z805 72)⟩,⟨(R (R Z1654 u88 88) u128 128),Z4988,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R Z2485 u128 128),Z5568,(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨Z3194,(R (R Z7109 u24 24) u88 88),Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3447,(R (R Z7266 u10 10) u74 74),(R Z162 u8 8)⟩,⟨Z1035,Z4414,Z1035,Z1035⟩,⟨(R u37 Z1974 37),Z5123,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R Z2668 u36 36),(R Z5758 u36 36),(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨(R u91 Z558 91),Z3689,Z7475,(R u91 Z558 91)⟩,⟨(R u91 Z1388 91),Z4594,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u44 Z2224 44),Z5249,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨Z2806,(R (R Z6736 u24 24) u88 88),Z2806,Z2806⟩⟩,⟨⟨(R Z719 u74 74),Z4054,Z7785,(R Z719 u74 74)⟩,⟨Z1529,(R Z4911 u36 36),Z1529,Z1529⟩,⟨Z2406,Z5415,Z2406,Z2406⟩,⟨(R u57 Z2954 57),Z6957,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z822,Z4206,Z822,Z822⟩,⟨(R Z1737 u38 38),Z5011,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2548,Z5604,Z2548,Z2548⟩,⟨Z3251,Z7160,Z3251,Z3251⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u64 Z3277 64),(R (R Z7194 u10 10) u74 74),(R u65 Z21 65)⟩,⟨Z913,Z4252,Z913,Z913⟩,⟨Z1813,Z5039,Z1813,Z1813⟩,⟨Z2580,Z5655,Z2580,Z2580⟩⟩,⟨⟨(R u72 Z287 72),Z3524,Z7310,(R u72 Z287 72)⟩,⟨(R u21 Z1105 21),Z4486,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z2045,(R Z5151 u36 36),Z2045,Z2045⟩,⟨Z2694,(R Z5785 u36 36),Z2694,Z2694⟩⟩,⟨⟨Z628,Z3754,(R (R Z7644 u24 24) u88 88),Z628⟩,⟨(R u91 Z1426 91),Z4650,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2299,Z5323,Z2299,Z2299⟩,⟨Z2850,(R (R Z6821 u24 24) u88 88),Z2850,Z2850⟩⟩,⟨⟨Z755,Z4108,Z755,Z755⟩,⟨Z1551,Z4939,Z1551,Z1551⟩,⟨Z2434,(R Z5466 u36 36),Z2434,Z2434⟩,⟨(R (R Z3102 u108 108) u123 123),Z7027,(R (R Z3102 u108 108) u123 123),(R (R Z3102 u108 108) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3337,(R (R (R (R Z7227 u10 10) u24 24) u74 74) u88 88),(R u1 Z38 1)⟩,⟨Z933,Z4320,Z933,Z933⟩,⟨Z1867,Z5070,Z1867,Z1867⟩,⟨Z2606,Z5690,Z2606,Z2606⟩⟩,⟨⟨(R u72 Z388 72),Z3587,Z7357,(R u72 Z388 72)⟩,⟨Z1167,Z4530,Z1167,Z1167⟩,⟨(R u121 Z2102 121),Z5176,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R Z2748 u85 85),Z5819,(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨Z668,Z3813,(R (R Z7665 u24 24) u88 88),Z668⟩,⟨(R (R Z1494 u85 85) u89 89),Z4684,(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,⟨Z2345,Z5369,Z2345,Z2345⟩,⟨Z2871,(R (R Z6901 u10 10) u74 74),Z2871,Z2871⟩⟩,⟨⟨Z777,Z4142,Z777,Z777⟩,⟨(R u91 Z1591 91),Z4963,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u64 Z2451 64),Z5507,(R u64 Z2451 64),(R u64 Z2451 64)⟩,⟨(R u121 Z3150 121),Z7058,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3386,(R (R Z7246 u10 10) u74 74),(R u1 Z92 1)⟩,⟨Z989,Z4374,Z989,Z989⟩,⟨(R u101 Z1903 101),Z5098,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R Z2646 u123 123),Z5734,(R Z2646 u123 123),(R Z2646 u123 123)⟩⟩,⟨⟨Z512,Z3641,(R (R Z7432 u24 24) u88 88),Z512⟩,⟨Z1348,(R Z4566 u36 36),Z1348,Z1348⟩,⟨Z2170,Z5205,Z2170,Z2170⟩,⟨Z2784,Z5860,Z2784,Z2784⟩⟩,⟨⟨(R Z697 u10 10),Z3861,Z7742,(R Z697 u10 10)⟩,⟨Z1511,Z4722,Z1511,Z1511⟩,⟨Z2374,Z5397,Z2374,Z2374⟩,⟨(R u121 Z2932 121),Z6926,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z810,Z4174,Z810,Z810⟩,⟨(R (R Z1658 u88 88) u128 128),Z4993,(R (R Z1658 u88 88) u128 128),(R (R Z1658 u88 88) u128 128)⟩,⟨(R u57 Z2499 57),Z5581,(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3204,(R (R Z7114 u24 24) u88 88),Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3460,(R (R Z7279 u10 10) u74 74),(R (R Z167 u8 8) u36 36)⟩,⟨(R Z1040 u88 88),Z4428,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u101 Z1988 101),Z5127,(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨Z2677,(R Z5765 u36 36),Z2677,Z2677⟩⟩,⟨⟨Z582,Z3694,(R (R Z7502 u24 24) u88 88),Z582⟩,⟨(R u27 Z1395 27),Z4604,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u44 Z2230 44),Z5255,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨Z2813,(R (R Z6753 u10 10) u74 74),Z2813,Z2813⟩⟩,⟨⟨(R Z723 u74 74),Z4070,Z7806,(R Z723 u74 74)⟩,⟨Z1535,Z4916,Z1535,Z1535⟩,⟨Z2414,Z5431,Z2414,Z2414⟩,⟨(R u121 Z2974 121),(R (R Z6974 u24 24) u88 88),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R Z4214 u36 36),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R Z1760 u102 102),(R Z5017 u36 36),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2556,(R Z5610 u36 36),Z2556,Z2556⟩,⟨(R (R Z3259 u123 123) u128 128),(R (R Z7173 u10 10) u74 74),(R (R Z3259 u123 123) u128 128),(R (R Z3259 u123 123) u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u64 Z3266 64),(R (R Z7179 u10 10) u74 74),(R u1 Z5 1)⟩,⟨(R (R Z878 u85 85) u89 89),Z4226,(R (R Z878 u85 85) u89 89),(R (R Z878 u85 85) u89 89)⟩,⟨(R Z1786 u36 36),Z5022,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2564,Z5634,Z2564,Z2564⟩⟩,⟨⟨(R u72 Z186 72),Z3475,(R (R Z7285 u10 10) u74 74),(R u72 Z186 72)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z4448,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u101 Z1999 101),Z5136,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2682,(R Z5772 u36 36),Z2682,Z2682⟩⟩,⟨⟨(R Z612 u74 74),Z3729,(R (R Z7509 u24 24) u88 88),(R Z612 u74 74)⟩,⟨(R u27 Z1400 27),Z4614,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u44 Z2242 44),Z5290,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨Z2829,(R (R Z6759 u10 10) u74 74),Z2829,Z2829⟩⟩,⟨⟨Z732,Z4080,Z7843,Z732⟩,⟨Z1540,Z4923,Z1540,Z1540⟩,⟨Z2420,Z5441,Z2420,Z2420⟩,⟨(R u121 Z2979 121),(R (R Z6980 u24 24) u88 88),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u64 Z3282 64),(R (R Z7200 u10 10) u74 74),(R u65 Z26 65)⟩,⟨Z921,Z4278,Z921,Z921⟩,⟨Z1847,Z5045,Z1847,Z1847⟩,⟨Z2585,Z5662,Z2585,Z2585⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3564,(R (R Z7335 u24 24) u88 88),(R (R Z324 u5 5) u8 8)⟩,⟨Z1138,Z4502,Z1138,Z1138⟩,⟨(R u72 Z2056 72),Z5159,(R u72 Z2056 72),(R u72 Z2056 72)⟩,⟨Z2700,Z5793,Z2700,Z2700⟩⟩,⟨⟨(R Z644 u5 5),Z3776,(R (R Z7650 u24 24) u88 88),(R Z644 u5 5)⟩,⟨Z1446,Z4660,Z1446,Z1446⟩,⟨(R u101 Z2313 101),Z5345,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z2856,(R (R Z6827 u24 24) u88 88),Z2856,Z2856⟩⟩,⟨⟨Z761,Z4118,Z761,Z761⟩,⟨(R u27 Z1559 27),Z4945,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2439,Z5478,Z2439,Z2439⟩,⟨(R u57 Z3112 57),(R (R Z7039 u10 10) u74 74),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3353,(R (R (R (R Z7233 u10 10) u24 24) u74 74) u88 88),(R u65 Z62 65)⟩,⟨(R u27 Z945 27),(R Z4332 u36 36),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 Z1880 37),Z5081,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2621,Z5705,Z2621,Z2621⟩⟩,⟨⟨(R (R u72 Z400 72) u88 88),Z3595,(R (R Z7399 u24 24) u88 88),(R (R u72 Z400 72) u88 88)⟩,⟨(R (R Z1195 u85 85) u88 88),Z4542,(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨(R u44 Z2119 44),Z5181,(R u44 Z2119 44),(R u44 Z2119 44)⟩,⟨Z2764,Z5843,Z2764,Z2764⟩⟩,⟨⟨Z674,Z3820,(R (R Z7678 u24 24) u88 88),Z674⟩,⟨Z1500,Z4696,Z1500,Z1500⟩,⟨(R Z2354 u38 38),(R Z5376 u36 36),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z2891,(R (R Z6907 u10 10) u74 74),Z2891,Z2891⟩⟩,⟨⟨Z784,(R Z4152 u36 36),Z784,Z784⟩,⟨Z1603,Z4979,Z1603,Z1603⟩,⟨Z2463,Z5526,Z2463,Z2463⟩,⟨(R u64 Z3172 64),Z7072,(R u64 Z3172 64),(R u64 Z3172 64)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3432,(R (R Z7253 u10 10) u74 74),(R u65 Z118 65)⟩,⟨Z1013,Z4396,Z1013,Z1013⟩,⟨(R u37 Z1961 37),Z5112,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2652,Z5748,Z2652,Z2652⟩⟩,⟨⟨(R u91 Z544 91),Z3649,Z7445,(R u91 Z544 91)⟩,⟨(R (R Z1357 u74 74) u89 89),(R Z4578 u36 36),(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨Z2211,Z5239,Z2211,Z2211⟩,⟨Z2794,Z5871,Z2794,Z2794⟩⟩,⟨⟨Z706,Z3879,Z7760,Z706⟩,⟨Z1516,Z4732,Z1516,Z1516⟩,⟨(R Z2381 u102 102),Z5402,(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨(R (R u121 (R Z2945 u89 89) 121) u123 123),Z6940,(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩⟩,⟨⟨Z815,Z4186,Z815,Z815⟩,⟨(R u101 (R u65 Z1698 65) 101),Z4998,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u121 Z2529 121),Z5594,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨(R Z3210 u128 128),Z7132,(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u64 Z3270 64),(R (R Z7184 u10 10) u74 74),(R u1 Z10 1)⟩,⟨Z896,Z4236,Z896,Z896⟩,⟨Z1797,Z5028,Z1797,Z1797⟩,⟨Z2570,Z5642,Z2570,Z2570⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3496,(R (R Z7295 u24 24) u88 88),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z4460,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R (R Z2032 u36 36) u38 38),Z5140,(R (R Z2032 u36 36) u38 38),(R (R Z2032 u36 36) u38 38)⟩,⟨Z2687,(R Z5776 u36 36),Z2687,Z2687⟩⟩,⟨⟨(R Z616 u108 108),Z3745,Z7528,(R Z616 u108 108)⟩,⟨(R u27 Z1404 27),Z4624,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u44 (R Z2249 u36 36) 44),Z5295,(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,⟨Z2836,(R (R Z6767 u24 24) u88 88),Z2836,Z2836⟩⟩,⟨⟨Z744,Z4092,Z744,Z744⟩,⟨Z1544,Z4928,Z1544,Z1544⟩,⟨Z2427,Z5451,Z2427,Z2427⟩,⟨Z2998,Z6997,Z2998,Z2998⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u64 Z3288 64),(R (R Z7206 u10 10) u74 74),(R u65 Z30 65)⟩,⟨Z926,Z4292,Z926,Z926⟩,⟨Z1854,Z5051,Z1854,Z1854⟩,⟨Z2589,(R Z5671 u36 36),Z2589,Z2589⟩⟩,⟨⟨(R u72 Z335 72),Z3570,(R (R Z7340 u24 24) u88 88),(R u72 Z335 72)⟩,⟨(R (R Z1142 u85 85) u88 88),Z4512,(R (R Z1142 u85 85) u88 88),(R (R Z1142 u85 85) u88 88)⟩,⟨(R u57 Z2076 57),Z5166,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u37 Z2714 37),Z5811,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z651,Z3786,(R (R Z7656 u24 24) u88 88),Z651⟩,⟨(R u21 Z1461 21),Z4668,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R u101 Z2322 101),Z5349,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z2860,Z6870,Z2860,Z2860⟩⟩,⟨⟨Z770,Z4126,Z770,Z770⟩,⟨(R u27 Z1570 27),Z4949,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u64 Z2443 64),Z5493,(R u64 Z2443 64),(R u64 Z2443 64)⟩,⟨(R u121 Z3136 121),(R (R Z7044 u10 10) u74 74),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3375,(R (R Z7238 u10 10) u74 74),(R u65 Z68 65)⟩,⟨(R u91 Z971 91),Z4346,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1895 101),Z5085,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2630,(R Z5716 u36 36),Z2630,Z2630⟩⟩,⟨⟨(R (R u72 Z405 72) u88 88),Z3616,(R (R Z7424 u24 24) u88 88),(R (R u72 Z405 72) u88 88)⟩,⟨(R Z1199 u88 88),Z4550,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2160,Z5188,Z2160,Z2160⟩,⟨(R Z2776 u38 38),Z5849,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z681,Z3830,(R (R Z7683 u24 24) u88 88),Z681⟩,⟨Z1504,Z4708,Z1504,Z1504⟩,⟨Z2359,(R Z5380 u36 36),Z2359,Z2359⟩,⟨(R (R Z2909 u88 88) u128 128),(R (R Z6912 u10 10) u74 74),(R (R Z2909 u88 88) u128 128),(R (R Z2909 u88 88) u128 128)⟩⟩,⟨⟨Z796,Z4160,Z796,Z796⟩,⟨Z1635,Z4985,Z1635,Z1635⟩,⟨(R (R Z2482 u108 108) u128 128),(R Z5550 u36 36),(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨Z3183,Z7090,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3443,(R (R Z7259 u10 10) u74 74),(R u65 Z129 65)⟩,⟨Z1029,Z4406,Z1029,Z1029⟩,⟨(R u37 Z1971 37),Z5119,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2660,Z5752,Z2660,Z2660⟩⟩,⟨⟨(R u91 Z554 91),Z3666,Z7462,(R u91 Z554 91)⟩,⟨(R u91 Z1380 91),(R Z4586 u36 36),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R (R Z2220 u108 108) u123 123),Z5244,(R (R Z2220 u108 108) u123 123),(R (R Z2220 u108 108) u123 123)⟩,⟨(R Z2803 u102 102),Z6726,(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨Z713,Z3891,Z7771,Z713⟩,⟨Z1520,Z4907,Z1520,Z1520⟩,⟨Z2401,Z5408,Z2401,Z2401⟩,⟨(R u57 Z2951 57),(R (R Z6947 u24 24) u88 88),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z819,Z4198,Z819,Z819⟩,⟨(R (R Z1733 u36 36) u38 38),Z5005,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2542,Z5600,Z2542,Z2542⟩,⟨(R u64 Z3220 64),Z7141,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u64 Z3274 64),(R (R (R (R Z7190 u10 10) u24 24) u74 74) u88 88),(R (R u1 Z18 1) u5 5)⟩,⟨Z906,Z4244,Z906,Z906⟩,⟨Z1808,Z5036,Z1808,Z1808⟩,⟨Z2577,Z5649,Z2577,Z2577⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3515,Z7301,(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u21 Z1102 21),Z4472,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R (R Z2036 u8 8) u36 36),Z5146,(R (R Z2036 u8 8) u36 36),(R (R Z2036 u8 8) u36 36)⟩,⟨Z2691,(R Z5782 u36 36),Z2691,Z2691⟩⟩,⟨⟨Z621,Z3750,(R (R Z7633 u24 24) u88 88),Z621⟩,⟨(R u91 Z1423 91),Z4642,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u37 Z2287 37),Z5305,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨Z2841,Z6803,Z2841,Z2841⟩⟩,⟨⟨Z752,Z4100,Z752,Z752⟩,⟨Z1548,Z4934,Z1548,Z1548⟩,⟨Z2431,Z5461,Z2431,Z2431⟩,⟨(R (R (R Z3099 u108 108) u123 123) u128 128),Z7012,(R (R (R Z3099 u108 108) u123 123) u128 128),(R (R (R Z3099 u108 108) u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3321,(R (R Z7211 u10 10) u74 74),(R u65 Z34 65)⟩,⟨Z930,Z4308,Z930,Z930⟩,⟨Z1863,Z5064,Z1863,Z1863⟩,⟨Z2593,Z5687,Z2593,Z2593⟩⟩,⟨⟨(R u72 Z383 72),Z3577,Z7349,(R u72 Z383 72)⟩,⟨Z1148,Z4524,Z1148,Z1148⟩,⟨(R u121 Z2093 121),Z5173,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u101 Z2734 101),Z5815,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z663,Z3799,(R (R Z7662 u24 24) u88 88),Z663⟩,⟨Z1477,Z4678,Z1477,Z1477⟩,⟨Z2336,Z5360,Z2336,Z2336⟩,⟨Z2865,(R (R Z6889 u24 24) u88 88),Z2865,Z2865⟩⟩,⟨⟨Z774,Z4136,Z774,Z774⟩,⟨(R u91 Z1585 91),Z4959,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u44 Z2448 44),Z5504,(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨(R u121 Z3143 121),(R (R Z7050 u10 10) u74 74),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3382,(R (R Z7243 u10 10) u74 74),(R u1 Z89 1)⟩,⟨(R u91 Z980 91),Z4362,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1899 101),Z5091,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R Z2642 u123 123),Z5724,(R Z2642 u123 123),(R Z2642 u123 123)⟩⟩,⟨⟨(R u65 Z447 65),Z3635,(R (R Z7429 u24 24) u88 88),(R u65 Z447 65)⟩,⟨(R (R Z1331 u10 10) u25 25),(R Z4560 u36 36),(R (R Z1331 u10 10) u25 25),(R (R Z1331 u10 10) u25 25)⟩,⟨(R (R Z2167 u74 74) u108 108),Z5192,(R (R Z2167 u74 74) u108 108),(R (R Z2167 u74 74) u108 108)⟩,⟨Z2780,Z5853,Z2780,Z2780⟩⟩,⟨⟨Z691,Z3840,Z7703,Z691⟩,⟨Z1508,Z4716,Z1508,Z1508⟩,⟨Z2367,Z5387,Z2367,Z2367⟩,⟨(R u57 Z2923 57),(R (R Z6920 u24 24) u88 88),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z807,Z4168,Z807,Z807⟩,⟨(R Z1655 u128 128),Z4989,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R (R Z2486 u108 108) u128 128),Z5572,(R (R Z2486 u108 108) u128 128),(R (R Z2486 u108 108) u128 128)⟩,⟨Z3201,(R (R Z7110 u24 24) u88 88),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3451,(R (R Z7268 u10 10) u74 74),(R (R Z163 u8 8) u36 36)⟩,⟨(R Z1036 u88 88),Z4416,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u101 Z1985 101),Z5124,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨Z2674,(R Z5760 u36 36),Z2674,Z2674⟩⟩,⟨⟨Z560,Z3690,Z7476,Z560⟩,⟨(R u91 Z1390 91),Z4596,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u44 Z2226 44),Z5251,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨Z2807,(R (R Z6748 u10 10) u74 74),Z2807,Z2807⟩⟩,⟨⟨(R Z720 u74 74),Z4056,Z7787,(R Z720 u74 74)⟩,⟨Z1530,Z4912,Z1530,Z1530⟩,⟨Z2407,Z5417,Z2407,Z2407⟩,⟨(R u57 Z2955 57),(R (R Z6971 u24 24) u88 88),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u72 Z823 72),Z4208,(R u72 Z823 72),(R u72 Z823 72)⟩,⟨Z1752,(R Z5012 u36 36),Z1752,Z1752⟩,⟨Z2552,Z5605,Z2552,Z2552⟩,⟨Z3252,Z7165,Z3252,Z3252⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u64 Z3278 64),(R (R Z7196 u10 10) u74 74),(R u65 Z22 65)⟩,⟨Z914,Z4256,Z914,Z914⟩,⟨Z1814,Z5040,Z1814,Z1814⟩,⟨Z2581,Z5656,Z2581,Z2581⟩⟩,⟨⟨(R Z298 u102 102),Z3525,Z7312,(R Z298 u102 102)⟩,⟨Z1112,Z4488,Z1112,Z1112⟩,⟨(R u72 Z2046 72),(R Z5153 u36 36),(R u72 Z2046 72),(R u72 Z2046 72)⟩,⟨Z2695,(R Z5786 u36 36),Z2695,Z2695⟩⟩,⟨⟨(R Z639 u5 5),Z3756,(R (R Z7646 u24 24) u88 88),(R Z639 u5 5)⟩,⟨(R u91 Z1427 91),Z4652,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u101 Z2304 101),Z5327,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z2852,(R (R Z6823 u24 24) u88 88),Z2852,Z2852⟩⟩,⟨⟨Z757,Z4110,Z757,Z757⟩,⟨Z1552,Z4940,Z1552,Z1552⟩,⟨Z2435,(R Z5469 u36 36),Z2435,Z2435⟩,⟨(R (R (R Z3103 u108 108) u123 123) u128 128),Z7029,(R (R (R Z3103 u108 108) u123 123) u128 128),(R (R (R Z3103 u108 108) u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3339,(R (R (R (R Z7228 u10 10) u24 24) u74 74) u88 88),(R u1 Z39 1)⟩,⟨Z934,Z4322,Z934,Z934⟩,⟨(R Z1868 u108 108),Z5075,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R Z2615 u59 59),Z5691,(R Z2615 u59 59),(R Z2615 u59 59)⟩⟩,⟨⟨(R u72 Z390 72),Z3589,Z7371,(R u72 Z390 72)⟩,⟨Z1168,Z4532,Z1168,Z1168⟩,⟨(R u121 Z2106 121),Z5177,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2753,Z5820,Z2753,Z2753⟩⟩,⟨⟨Z669,Z3814,(R (R Z7673 u24 24) u88 88),Z669⟩,⟨(R (R Z1495 u85 85) u89 89),Z4686,(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,⟨Z2348,Z5370,Z2348,Z2348⟩,⟨(R u64 Z2873 64),(R (R Z6902 u10 10) u74 74),(R u64 Z2873 64),(R u64 Z2873 64)⟩⟩,⟨⟨Z778,Z4144,Z778,Z778⟩,⟨(R u91 Z1592 91),Z4964,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u64 (R u44 Z2452 44) 64),Z5508,(R u64 (R u44 Z2452 44) 64),(R u64 (R u44 Z2452 44) 64)⟩,⟨Z3155,Z7062,Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3388,(R (R Z7248 u10 10) u74 74),(R u1 Z101 1)⟩,⟨Z992,Z4378,Z992,Z992⟩,⟨(R (R u101 Z1904 101) u102 102),Z5099,(R (R u101 Z1904 101) u102 102),(R (R u101 Z1904 101) u102 102)⟩,⟨Z2647,Z5735,Z2647,Z2647⟩⟩,⟨⟨(R u27 Z518 27),Z3642,Z7434,(R u27 Z518 27)⟩,⟨Z1351,(R Z4568 u36 36),Z1351,Z1351⟩,⟨(R u44 Z2172 44),Z5227,(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨Z2786,Z5863,Z2786,Z2786⟩⟩,⟨⟨Z699,Z3866,Z7744,Z699⟩,⟨Z1512,Z4724,Z1512,Z1512⟩,⟨(R Z2376 u102 102),Z5398,(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨(R u121 Z2933 121),Z6927,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u72 Z811 72),Z4178,(R u72 Z811 72),(R u72 Z811 72)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z4994,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u121 Z2516 121),Z5587,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨(R Z3205 u128 128),(R (R Z7115 u24 24) u88 88),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),Z3463,(R (R Z7280 u10 10) u74 74),(R u72 Z172 72)⟩,⟨(R Z1041 u88 88),(R Z4432 u36 36),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u101 Z1995 101),(R Z5128 u36 36),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2678,(R Z5767 u36 36),Z2678,Z2678⟩⟩,⟨⟨(R u44 Z583 44),Z3696,(R (R Z7503 u24 24) u88 88),(R u44 Z583 44)⟩,⟨(R u27 Z1396 27),Z4606,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u44 Z2233 44),Z5261,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨Z2817,(R (R Z6754 u10 10) u74 74),Z2817,Z2817⟩⟩,⟨⟨Z724,Z4072,Z7808,Z724⟩,⟨Z1536,Z4918,Z1536,Z1536⟩,⟨Z2415,Z5432,Z2415,Z2415⟩,⟨(R u121 Z2975 121),(R (R Z6976 u24 24) u88 88),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R Z4216 u36 36),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R Z1761 u102 102),(R Z5018 u36 36),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2557,(R Z5613 u36 36),Z2557,Z2557⟩,⟨(R (R Z3260 u123 123) u128 128),(R (R Z7174 u10 10) u74 74),(R (R Z3260 u123 123) u128 128),(R (R Z3260 u123 123) u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u64 Z3267 64),(R (R Z7180 u10 10) u74 74),(R u1 Z6 1)⟩,⟨Z883,Z4228,Z883,Z883⟩,⟨(R Z1787 u36 36),Z5025,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2565,Z5635,Z2565,Z2565⟩⟩,⟨⟨Z191,Z3489,(R (R Z7287 u10 10) u74 74),Z191⟩,⟨(R u21 (R Z1065 u5 5) 21),Z4452,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u101 Z2000 101),Z5137,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2684,(R Z5773 u36 36),Z2684,Z2684⟩⟩,⟨⟨(R (R Z613 u74 74) u108 108),Z3739,(R (R Z7510 u24 24) u88 88),(R (R Z613 u74 74) u108 108)⟩,⟨(R u27 Z1401 27),Z4616,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u44 (R Z2245 u36 36) 44),Z5292,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨Z2830,(R (R Z6760 u10 10) u74 74),Z2830,Z2830⟩⟩,⟨⟨Z733,(R Z4084 u36 36),Z7846,Z733⟩,⟨Z1541,Z4924,Z1541,Z1541⟩,⟨Z2421,Z5443,Z2421,Z2421⟩,⟨(R u121 Z2980 121),Z6982,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u64 Z3283 64),(R (R (R (R Z7203 u10 10) u24 24) u74 74) u88 88),(R u65 Z27 65)⟩,⟨Z922,Z4280,Z922,Z922⟩,⟨Z1848,Z5047,Z1848,Z1848⟩,⟨Z2586,(R Z5665 u36 36),Z2586,Z2586⟩⟩,⟨⟨(R Z326 u5 5),Z3566,(R (R Z7337 u24 24) u88 88),(R Z326 u5 5)⟩,⟨Z1139,Z4504,Z1139,Z1139⟩,⟨(R u72 Z2057 72),Z5162,(R u72 Z2057 72),(R u72 Z2057 72)⟩,⟨(R u37 Z2703 37),Z5798,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z645,Z3780,(R (R Z7652 u24 24) u88 88),Z645⟩,⟨Z1447,Z4662,Z1447,Z1447⟩,⟨(R u101 Z2316 101),Z5346,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z2857,Z6844,Z2857,Z2857⟩⟩,⟨⟨Z764,Z4120,Z764,Z764⟩,⟨(R u27 Z1564 27),Z4946,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u44 Z2440 44),Z5488,(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨(R u57 Z3118 57),(R (R (R (R Z7041 u10 10) u24 24) u74 74) u88 88),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3359,(R (R (R (R Z7234 u10 10) u24 24) u74 74) u88 88),(R u65 Z64 65)⟩,⟨(R u27 Z954 27),Z4336,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 Z1885 37),Z5082,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2623,(R Z5710 u36 36),Z2623,Z2623⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z3613,Z7400,(R (R u72 Z402 72) u88 88)⟩,⟨(R (R Z1196 u85 85) u88 88),Z4544,(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨Z2122,Z5184,Z2122,Z2122⟩,⟨Z2766,Z5844,Z2766,Z2766⟩⟩,⟨⟨Z675,Z3823,(R (R Z7679 u24 24) u88 88),Z675⟩,⟨Z1501,Z4700,Z1501,Z1501⟩,⟨(R Z2355 u38 38),(R Z5377 u36 36),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z2897,(R (R Z6908 u10 10) u74 74),Z2897,Z2897⟩⟩,⟨⟨Z787,Z4154,Z787,Z787⟩,⟨Z1606,Z4980,Z1606,Z1606⟩,⟨Z2465,Z5527,Z2465,Z2465⟩,⟨(R u64 Z3173 64),(R (R Z7083 u24 24) u88 88),(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3433,(R (R Z7254 u10 10) u74 74),(R u65 Z125 65)⟩,⟨(R Z1014 u24 24),Z4398,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u37 Z1962 37),Z5115,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2654,Z5749,Z2654,Z2654⟩⟩,⟨⟨(R u91 Z546 91),Z3651,Z7447,(R u91 Z546 91)⟩,⟨(R (R Z1358 u74 74) u89 89),(R Z4580 u36 36),(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨Z2214,Z5240,Z2214,Z2214⟩,⟨Z2797,Z5872,Z2797,Z2797⟩⟩,⟨⟨Z707,Z3880,Z7761,Z707⟩,⟨Z1517,Z4904,Z1517,Z1517⟩,⟨Z2382,Z5403,Z2382,Z2382⟩,⟨Z2946,Z6941,Z2946,Z2946⟩⟩,⟨⟨Z816,Z4188,Z816,Z816⟩,⟨(R u101 (R u65 Z1703 65) 101),Z4999,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u121 Z2532 121),Z5595,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3211,Z7133,Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u64 Z3271 64),(R (R Z7185 u10 10) u74 74),(R u1 Z11 1)⟩,⟨Z898,Z4238,Z898,Z898⟩,⟨Z1799,Z5029,Z1799,Z1799⟩,⟨Z2571,Z5644,Z2571,Z2571⟩⟩,⟨⟨Z247,Z3508,Z7296,Z247⟩,⟨Z1095,Z4464,Z1095,Z1095⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z5141,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨Z2688,(R Z5778 u36 36),Z2688,Z2688⟩⟩,⟨⟨(R (R Z617 u74 74) u108 108),Z3746,Z7540,(R (R Z617 u74 74) u108 108)⟩,⟨Z1420,Z4626,Z1420,Z1420⟩,⟨Z2276,Z5296,Z2276,Z2276⟩,⟨Z2837,Z6774,Z2837,Z2837⟩⟩,⟨⟨Z747,Z4094,Z747,Z747⟩,⟨Z1545,Z4930,Z1545,Z1545⟩,⟨Z2428,Z5452,Z2428,Z2428⟩,⟨Z3052,Z7004,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u64 Z3289 64),(R (R Z7207 u10 10) u74 74),(R u65 Z31 65)⟩,⟨Z927,Z4300,Z927,Z927⟩,⟨Z1856,Z5052,Z1856,Z1856⟩,⟨Z2590,Z5675,Z2590,Z2590⟩⟩,⟨⟨Z352,Z3572,(R (R Z7341 u24 24) u88 88),Z352⟩,⟨(R (R Z1143 u85 85) u88 88),(R Z4514 u36 36),(R (R Z1143 u85 85) u88 88),(R (R Z1143 u85 85) u88 88)⟩,⟨(R u57 Z2080 57),Z5167,(R u57 Z2080 57),(R u57 Z2080 57)⟩,⟨(R u37 (R u21 Z2716 21) 37),Z5812,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨Z654,Z3787,(R (R Z7657 u24 24) u88 88),Z654⟩,⟨(R u21 Z1467 21),Z4670,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z2325,Z5352,Z2325,Z2325⟩,⟨(R u64 Z2861 64),Z6878,(R u64 Z2861 64),(R u64 Z2861 64)⟩⟩,⟨⟨Z771,Z4128,Z771,Z771⟩,⟨(R u27 Z1572 27),Z4955,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2444,Z5495,Z2444,Z2444⟩,⟨(R u121 Z3137 121),(R (R Z7047 u10 10) u74 74),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3376,(R (R Z7239 u10 10) u74 74),(R u65 Z71 65)⟩,⟨(R u91 Z973 91),Z4348,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1896 101),Z5086,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2632,Z5721,Z2632,Z2632⟩⟩,⟨⟨Z406,Z3620,(R (R Z7425 u24 24) u88 88),Z406⟩,⟨Z1318,Z4552,Z1318,Z1318⟩,⟨(R Z2164 u108 108),Z5189,(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R Z2777 u38 38),Z5850,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z685,Z3833,(R (R Z7685 u24 24) u88 88),Z685⟩,⟨Z1505,Z4710,Z1505,Z1505⟩,⟨Z2361,(R Z5381 u36 36),Z2361,Z2361⟩,⟨(R (R Z2910 u88 88) u128 128),(R (R Z6913 u10 10) u74 74),(R (R Z2910 u88 88) u128 128),(R (R Z2910 u88 88) u128 128)⟩⟩,⟨⟨(R Z799 u8 8),Z4162,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1644,Z4986,Z1644,Z1644⟩,⟨(R Z2483 u108 108),Z5552,(R Z2483 u108 108),(R Z2483 u108 108)⟩,⟨Z3192,Z7092,Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3445,(R (R Z7260 u10 10) u74 74),(R u65 Z130 65)⟩,⟨Z1030,Z4408,Z1030,Z1030⟩,⟨(R u37 Z1972 37),Z5120,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2662,(R Z5754 u36 36),Z2662,Z2662⟩⟩,⟨⟨(R u91 Z555 91),Z3668,Z7463,(R u91 Z555 91)⟩,⟨(R u91 Z1381 91),(R Z4588 u36 36),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R (R Z2221 u108 108) u123 123),Z5245,(R (R Z2221 u108 108) u123 123),(R (R Z2221 u108 108) u123 123)⟩,⟨(R Z2804 u102 102),(R (R Z6731 u10 10) u74 74),(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨Z717,Z4050,Z7782,Z717⟩,⟨Z1527,Z4908,Z1527,Z1527⟩,⟨Z2403,Z5409,Z2403,Z2403⟩,⟨(R u57 Z2952 57),Z6948,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u72 Z820 72),Z4200,(R u72 Z820 72),(R u72 Z820 72)⟩,⟨(R (R Z1734 u36 36) u38 38),Z5008,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2545,Z5601,Z2545,Z2545⟩,⟨(R u64 Z3221 64),Z7158,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u64 Z3275 64),(R (R Z7191 u10 10) u74 74),(R u65 Z19 65)⟩,⟨Z910,Z4246,Z910,Z910⟩,⟨Z1811,Z5037,Z1811,Z1811⟩,⟨Z2578,Z5650,Z2578,Z2578⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z3519,Z7303,(R (R Z272 u5 5) u38 38)⟩,⟨(R u21 Z1103 21),(R Z4476 u36 36),(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R (R (R Z2037 u8 8) u36 36) u38 38),(R Z5148 u36 36),(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R (R Z2037 u8 8) u36 36) u38 38)⟩,⟨Z2692,(R Z5783 u36 36),Z2692,Z2692⟩⟩,⟨⟨Z622,Z3752,(R (R Z7637 u24 24) u88 88),Z622⟩,⟨(R u91 Z1424 91),Z4644,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u37 Z2290 37),Z5310,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z2845,(R (R Z6819 u24 24) u88 88),Z2845,Z2845⟩⟩,⟨⟨Z753,Z4104,Z753,Z753⟩,⟨Z1549,Z4935,Z1549,Z1549⟩,⟨Z2432,Z5462,Z2432,Z2432⟩,⟨(R (R Z3100 u123 123) u128 128),Z7022,(R (R Z3100 u123 123) u128 128),(R (R Z3100 u123 123) u128 128)⟩⟩⟩,⟨⟨⟨Z35,Z3322,(R (R Z7212 u10 10) u74 74),Z35⟩,⟨Z931,Z4312,Z931,Z931⟩,⟨(R Z1865 u108 108),Z5065,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2594,Z5688,Z2594,Z2594⟩⟩,⟨⟨(R u72 Z384 72),Z3578,Z7353,(R u72 Z384 72)⟩,⟨(R u21 Z1160 21),Z4526,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u121 Z2096 121),Z5174,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u101 Z2738 101),Z5816,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z665,Z3810,(R (R Z7663 u24 24) u88 88),Z665⟩,⟨Z1483,Z4680,Z1483,Z1483⟩,⟨Z2341,Z5366,Z2341,Z2341⟩,⟨(R u64 Z2867 64),Z6891,(R u64 Z2867 64),(R u64 Z2867 64)⟩⟩,⟨⟨Z775,Z4138,Z775,Z775⟩,⟨(R u91 Z1586 91),Z4960,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u64 Z2449 64),Z5505,(R u64 Z2449 64),(R u64 Z2449 64)⟩,⟨(R u121 Z3144 121),(R (R Z7051 u10 10) u74 74),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3384,(R (R Z7244 u10 10) u74 74),(R u1 Z90 1)⟩,⟨(R u91 Z982 91),Z4364,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1901 101),Z5093,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R Z2644 u123 123),Z5730,(R Z2644 u123 123),(R Z2644 u123 123)⟩⟩,⟨⟨(R u65 Z450 65),Z3637,(R (R Z7430 u24 24) u88 88),(R u65 Z450 65)⟩,⟨(R (R Z1332 u10 10) u25 25),(R Z4562 u36 36),(R (R Z1332 u10 10) u25 25),(R (R Z1332 u10 10) u25 25)⟩,⟨(R Z2168 u74 74),Z5196,(R Z2168 u74 74),(R Z2168 u74 74)⟩,⟨Z2781,Z5854,Z2781,Z2781⟩⟩,⟨⟨(R Z694 u10 10),Z3841,Z7719,(R Z694 u10 10)⟩,⟨Z1509,Z4718,Z1509,Z1509⟩,⟨Z2368,Z5390,Z2368,Z2368⟩,⟨(R (R u57 (R Z2929 u25 25) 57) u59 59),Z6921,(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩⟩,⟨⟨(R u72 Z808 72),Z4170,(R u72 Z808 72),(R u72 Z808 72)⟩,⟨(R (R Z1656 u88 88) u128 128),Z4991,(R (R Z1656 u88 88) u128 128),(R (R Z1656 u88 88) u128 128)⟩,⟨(R (R Z2487 u108 108) u128 128),Z5578,(R (R Z2487 u108 108) u128 128),(R (R Z2487 u108 108) u128 128)⟩,⟨Z3202,(R (R Z7112 u24 24) u88 88),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3452,(R (R Z7269 u10 10) u74 74),(R (R Z164 u8 8) u36 36)⟩,⟨(R Z1037 u88 88),Z4418,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u101 Z1986 101),Z5125,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨Z2675,(R Z5761 u36 36),Z2675,Z2675⟩⟩,⟨⟨Z565,Z3691,Z7480,Z565⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z4598,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨(R u44 Z2227 44),Z5252,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨Z2808,(R (R Z6750 u10 10) u74 74),Z2808,Z2808⟩⟩,⟨⟨Z721,Z4060,Z7803,Z721⟩,⟨Z1533,Z4913,Z1533,Z1533⟩,⟨Z2409,Z5418,Z2409,Z2409⟩,⟨(R u57 Z2956 57),(R (R Z6972 u24 24) u88 88),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z826,Z4210,Z826,Z826⟩,⟨Z1753,(R Z5013 u36 36),Z1753,Z1753⟩,⟨Z2553,Z5606,Z2553,Z2553⟩,⟨Z3257,Z7167,Z3257,Z3257⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u64 Z3279 64),(R (R Z7197 u10 10) u74 74),(R u65 Z23 65)⟩,⟨Z916,Z4264,Z916,Z916⟩,⟨Z1815,Z5042,Z1815,Z1815⟩,⟨Z2582,Z5659,Z2582,Z2582⟩⟩,⟨⟨Z300,Z3539,(R (R Z7332 u24 24) u88 88),Z300⟩,⟨Z1113,Z4490,Z1113,Z1113⟩,⟨(R u72 Z2047 72),(R Z5154 u36 36),(R u72 Z2047 72),(R u72 Z2047 72)⟩,⟨Z2696,(R Z5787 u36 36),Z2696,Z2696⟩⟩,⟨⟨(R Z640 u5 5),Z3757,(R (R Z7647 u24 24) u88 88),(R Z640 u5 5)⟩,⟨(R u91 Z1428 91),Z4656,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u101 Z2307 101),Z5328,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z2853,(R (R Z6824 u24 24) u88 88),Z2853,Z2853⟩⟩,⟨⟨Z758,Z4112,Z758,Z758⟩,⟨Z1553,(R Z4942 u36 36),Z1553,Z1553⟩,⟨(R u44 Z2436 44),(R Z5471 u36 36),(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3105,Z7032,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3341,(R (R (R (R Z7229 u10 10) u24 24) u74 74) u88 88),(R u1 Z41 1)⟩,⟨Z935,Z4324,Z935,Z935⟩,⟨(R Z1869 u108 108),Z5077,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R Z2616 u59 59),Z5695,(R Z2616 u59 59),(R Z2616 u59 59)⟩⟩,⟨⟨(R u72 Z392 72),Z3591,Z7383,(R u72 Z392 72)⟩,⟨(R Z1173 u24 24),Z4536,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u121 Z2109 121),Z5178,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2754,Z5832,Z2754,Z2754⟩⟩,⟨⟨Z670,Z3816,(R (R Z7674 u24 24) u88 88),Z670⟩,⟨(R Z1496 u89 89),Z4688,(R Z1496 u89 89),(R Z1496 u89 89)⟩,⟨(R Z2350 u38 38),Z5372,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u64 Z2876 64),(R (R Z6903 u10 10) u74 74),(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨Z780,Z4146,Z780,Z780⟩,⟨(R u91 Z1596 91),Z4965,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u44 Z2453 44),Z5516,(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨Z3158,Z7064,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3390,(R (R Z7249 u10 10) u74 74),(R u65 Z115 65)⟩,⟨Z1003,Z4380,Z1003,Z1003⟩,⟨Z1958,Z5100,Z1958,Z1958⟩,⟨Z2648,Z5736,Z2648,Z2648⟩⟩,⟨⟨(R u27 Z522 27),Z3644,Z7438,(R u27 Z522 27)⟩,⟨(R (R Z1354 u74 74) u89 89),(R Z4572 u36 36),(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R u44 Z2175 44),Z5228,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨Z2788,Z5866,Z2788,Z2788⟩⟩,⟨⟨Z700,Z3868,Z7755,Z700⟩,⟨Z1513,Z4726,Z1513,Z1513⟩,⟨(R Z2377 u102 102),Z5399,(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨(R u121 Z2939 121),Z6928,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u72 Z812 72),Z4180,(R u72 Z812 72),(R u72 Z812 72)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z4995,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u121 Z2519 121),(R Z5588 u36 36),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨(R Z3206 u128 128),(R (R Z7116 u24 24) u88 88),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3465,(R (R Z7281 u10 10) u74 74),(R u72 Z173 72)⟩,⟨(R u21 Z1043 21),Z4436,(R u21 Z1043 21),(R u21 Z1043 21)⟩,⟨(R u101 Z1996 101),Z5131,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2679,(R Z5768 u36 36),Z2679,Z2679⟩⟩,⟨⟨(R Z586 u10 10),Z3697,(R (R Z7504 u24 24) u88 88),(R Z586 u10 10)⟩,⟨(R u27 Z1397 27),Z4608,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u44 Z2235 44),(R Z5276 u36 36),(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨Z2819,(R (R Z6755 u10 10) u74 74),Z2819,Z2819⟩⟩,⟨⟨Z726,Z4074,Z7833,Z726⟩,⟨Z1537,Z4919,Z1537,Z1537⟩,⟨Z2416,Z5436,Z2416,Z2416⟩,⟨(R u121 Z2976 121),(R (R Z6977 u24 24) u88 88),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u65 Z859 65),Z4220,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1762,(R Z5019 u36 36),Z1762,Z1762⟩,⟨Z2558,(R Z5615 u36 36),Z2558,Z2558⟩,⟨(R (R Z3262 u123 123) u128 128),(R (R (R (R Z7176 u10 10) u24 24) u74 74) u88 88),(R (R Z3262 u123 123) u128 128),(R (R Z3262 u123 123) u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u64 Z3268 64),(R (R Z7182 u10 10) u74 74),(R u1 Z7 1)⟩,⟨Z887,Z4230,Z887,Z887⟩,⟨(R Z1788 u36 36),Z5026,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2567,Z5636,Z2567,Z2567⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3491,(R (R Z7288 u10 10) u74 74),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z4456,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨Z2009,(R Z5138 u36 36),Z2009,Z2009⟩,⟨Z2685,(R Z5774 u36 36),Z2685,Z2685⟩⟩,⟨⟨(R (R Z614 u74 74) u108 108),Z3742,Z7512,(R (R Z614 u74 74) u108 108)⟩,⟨(R u27 Z1402 27),Z4620,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u44 Z2246 44),Z5293,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z2831,(R (R Z6761 u10 10) u74 74),Z2831,Z2831⟩⟩,⟨⟨Z739,Z4086,Z7849,Z739⟩,⟨Z1542,Z4925,Z1542,Z1542⟩,⟨Z2424,Z5447,Z2424,Z2424⟩,⟨(R u121 Z2981 121),Z6986,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u64 Z3284 64),(R (R Z7204 u10 10) u74 74),(R u65 Z28 65)⟩,⟨Z924,Z4286,Z924,Z924⟩,⟨Z1850,Z5048,Z1850,Z1850⟩,⟨Z2587,(R Z5669 u36 36),Z2587,Z2587⟩⟩,⟨⟨(R u72 Z331 72),Z3568,(R (R Z7338 u24 24) u88 88),(R u72 Z331 72)⟩,⟨Z1140,Z4506,Z1140,Z1140⟩,⟨(R Z2058 u102 102),Z5163,(R Z2058 u102 102),(R Z2058 u102 102)⟩,⟨(R u37 (R u21 Z2710 21) 37),Z5799,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨Z647,Z3783,(R (R Z7654 u24 24) u88 88),Z647⟩,⟨(R u21 Z1449 21),Z4664,(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨(R u101 Z2317 101),Z5347,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z2858,Z6851,Z2858,Z2858⟩⟩,⟨⟨Z765,Z4122,Z765,Z765⟩,⟨(R u27 Z1565 27),Z4947,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u64 (R u44 Z2441 44) 64),Z5490,(R u64 (R u44 Z2441 44) 64),(R u64 (R u44 Z2441 44) 64)⟩,⟨(R u57 Z3124 57),(R (R Z7042 u10 10) u74 74),(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3372,(R (R (R (R Z7235 u10 10) u24 24) u74 74) u88 88),(R u65 Z65 65)⟩,⟨(R u91 Z964 91),Z4342,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z5083,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2626,(R Z5713 u36 36),Z2626,Z2626⟩⟩,⟨⟨(R (R u72 Z403 72) u88 88),Z3614,Z7409,(R (R u72 Z403 72) u88 88)⟩,⟨(R (R Z1197 u85 85) u88 88),Z4546,(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨(R u44 Z2128 44),Z5185,(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨Z2771,Z5847,Z2771,Z2771⟩⟩,⟨⟨Z679,Z3824,(R (R Z7680 u24 24) u88 88),Z679⟩,⟨Z1502,Z4702,Z1502,Z1502⟩,⟨Z2356,(R Z5378 u36 36),Z2356,Z2356⟩,⟨(R (R Z2907 u88 88) u128 128),(R (R Z6909 u10 10) u74 74),(R (R Z2907 u88 88) u128 128),(R (R Z2907 u88 88) u128 128)⟩⟩,⟨⟨Z789,Z4156,Z789,Z789⟩,⟨(R u64 Z1622 64),Z4983,(R u64 Z1622 64),(R u64 Z1622 64)⟩,⟨Z2470,Z5529,Z2470,Z2470⟩,⟨(R u64 Z3174 64),Z7085,(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3437,(R (R Z7255 u10 10) u74 74),(R u65 Z126 65)⟩,⟨Z1018,Z4400,Z1018,Z1018⟩,⟨(R u37 Z1969 37),Z5116,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2656,Z5750,Z2656,Z2656⟩⟩,⟨⟨(R u91 Z548 91),Z3661,Z7448,(R u91 Z548 91)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),(R Z4582 u36 36),(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨(R (R Z2217 u108 108) u123 123),Z5241,(R (R Z2217 u108 108) u123 123),(R (R Z2217 u108 108) u123 123)⟩,⟨(R Z2800 u102 102),(R (R Z6714 u10 10) u74 74),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨Z711,Z3881,Z7764,Z711⟩,⟨Z1518,Z4905,Z1518,Z1518⟩,⟨Z2389,Z5404,Z2389,Z2389⟩,⟨(R u57 Z2949 57),Z6942,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u72 Z817 72),Z4194,(R u72 Z817 72),(R u72 Z817 72)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5000,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2537,Z5596,Z2537,Z2537⟩,⟨(R u64 Z3214 64),Z7135,(R u64 Z3214 64),(R u64 Z3214 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u64 Z3272 64),(R (R Z7186 u10 10) u74 74),(R u1 Z15 1)⟩,⟨Z901,Z4240,Z901,Z901⟩,⟨Z1800,Z5033,Z1800,Z1800⟩,⟨Z2573,Z5647,Z2573,Z2573⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3509,Z7297,(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u21 Z1100 21),Z4468,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R (R (R Z2034 u8 8) u36 36) u38 38),Z5144,(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R (R Z2034 u8 8) u36 36) u38 38)⟩,⟨Z2689,(R Z5779 u36 36),Z2689,Z2689⟩⟩,⟨⟨Z618,Z3747,Z7555,Z618⟩,⟨(R u91 Z1421 91),Z4636,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u37 Z2278 37),Z5300,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z2839,(R (R Z6781 u24 24) u88 88),Z2839,Z2839⟩⟩,⟨⟨Z749,Z4096,Z749,Z749⟩,⟨Z1546,Z4931,Z1546,Z1546⟩,⟨Z2429,(R Z5454 u36 36),Z2429,Z2429⟩,⟨(R u64 (R u44 Z3069 44) 64),Z7010,(R u64 (R u44 Z3069 44) 64),(R u64 (R u44 Z3069 44) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3317,(R (R Z7209 u10 10) u74 74),(R u65 Z32 65)⟩,⟨Z928,Z4302,Z928,Z928⟩,⟨Z1857,Z5053,Z1857,Z1857⟩,⟨Z2591,Z5680,Z2591,Z2591⟩⟩,⟨⟨(R u72 Z380 72),Z3574,Z7343,(R u72 Z380 72)⟩,⟨(R (R Z1144 u85 85) u88 88),(R Z4516 u36 36),(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,⟨(R u57 Z2083 57),Z5169,(R u57 Z2083 57),(R u57 Z2083 57)⟩,⟨(R u101 Z2729 101),Z5813,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z657,Z3789,(R (R Z7658 u24 24) u88 88),Z657⟩,⟨(R Z1470 u25 25),Z4672,(R Z1470 u25 25),(R Z1470 u25 25)⟩,⟨Z2329,Z5356,Z2329,Z2329⟩,⟨Z2862,(R (R Z6884 u10 10) u74 74),Z2862,Z2862⟩⟩,⟨⟨Z772,Z4130,Z772,Z772⟩,⟨(R u91 Z1580 91),(R Z4956 u36 36),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u44 Z2446 44),Z5499,(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨(R u121 Z3138 121),(R (R Z7048 u10 10) u74 74),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3378,(R (R Z7240 u10 10) u74 74),(R Z87 u74 74)⟩,⟨(R u91 Z977 91),Z4356,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1897 101),Z5089,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2639,Z5722,Z2639,Z2639⟩⟩,⟨⟨(R (R Z429 u10 10) u25 25),Z3632,(R (R Z7426 u24 24) u88 88),(R (R Z429 u10 10) u25 25)⟩,⟨(R Z1329 u25 25),(R Z4556 u36 36),(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R (R Z2165 u74 74) u108 108),Z5190,(R (R Z2165 u74 74) u108 108),(R (R Z2165 u74 74) u108 108)⟩,⟨(R Z2778 u38 38),Z5851,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z686,Z3835,Z7691,Z686⟩,⟨Z1506,Z4712,Z1506,Z1506⟩,⟨Z2362,Z5382,Z2362,Z2362⟩,⟨(R (R Z2911 u88 88) u128 128),(R (R Z6915 u10 10) u74 74),(R (R Z2911 u88 88) u128 128),(R (R Z2911 u88 88) u128 128)⟩⟩,⟨⟨(R Z803 u8 8),Z4164,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R Z1653 u88 88),Z4987,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R (R Z2484 u108 108) u128 128),Z5567,(R (R Z2484 u108 108) u128 128),(R (R Z2484 u108 108) u128 128)⟩,⟨Z3193,(R (R Z7108 u24 24) u88 88),Z3193,Z3193⟩⟩⟩,⟨⟨⟨Z141,Z3446,(R (R Z7261 u10 10) u74 74),Z141⟩,⟨Z1031,Z4412,Z1031,Z1031⟩,⟨(R u37 Z1973 37),Z5122,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2665,(R Z5757 u36 36),Z2665,Z2665⟩⟩,⟨⟨(R u91 Z557 91),Z3670,Z7474,(R u91 Z557 91)⟩,⟨(R u91 Z1387 91),Z4592,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2222 u123 123),(R Z5248 u36 36),(R Z2222 u123 123),(R Z2222 u123 123)⟩,⟨(R Z2805 u102 102),Z6734,(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨(R Z718 u74 74),Z4052,Z7783,(R Z718 u74 74)⟩,⟨Z1528,Z4910,Z1528,Z1528⟩,⟨Z2404,Z5412,Z2404,Z2404⟩,⟨(R u57 Z2953 57),Z6951,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u72 Z821 72),Z4204,(R u72 Z821 72),(R u72 Z821 72)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5010,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2547,Z5602,Z2547,Z2547⟩,⟨(R Z3237 u59 59),Z7159,(R Z3237 u59 59),(R Z3237 u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u64 Z3276 64),(R (R Z7192 u10 10) u74 74),(R u65 Z20 65)⟩,⟨Z911,Z4250,Z911,Z911⟩,⟨Z1812,Z5038,Z1812,Z1812⟩,⟨Z2579,Z5654,Z2579,Z2579⟩⟩,⟨⟨(R u72 Z285 72),Z3521,(R (R Z7308 u24 24) u88 88),(R u72 Z285 72)⟩,⟨(R u21 Z1104 21),Z4484,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u72 Z2044 72),(R Z5150 u36 36),(R u72 Z2044 72),(R u72 Z2044 72)⟩,⟨Z2693,(R Z5784 u36 36),Z2693,Z2693⟩⟩,⟨⟨Z625,Z3753,(R (R Z7643 u24 24) u88 88),Z625⟩,⟨(R u91 Z1425 91),Z4648,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u37 Z2291 37),Z5320,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z2847,(R (R Z6820 u24 24) u88 88),Z2847,Z2847⟩⟩,⟨⟨Z754,Z4106,Z754,Z754⟩,⟨Z1550,Z4937,Z1550,Z1550⟩,⟨Z2433,Z5463,Z2433,Z2433⟩,⟨(R (R (R Z3101 u108 108) u123 123) u128 128),Z7023,(R (R (R Z3101 u108 108) u123 123) u128 128),(R (R (R Z3101 u108 108) u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3326,(R (R Z7213 u10 10) u74 74),(R u1 Z36 1)⟩,⟨Z932,Z4316,Z932,Z932⟩,⟨(R Z1866 u108 108),Z5066,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2600,Z5689,Z2600,Z2600⟩⟩,⟨⟨(R u72 Z386 72),Z3579,Z7356,(R u72 Z386 72)⟩,⟨(R u21 Z1164 21),Z4528,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u121 Z2100 121),Z5175,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u101 Z2740 101),Z5817,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z666,Z3811,(R (R Z7664 u24 24) u88 88),Z666⟩,⟨Z1489,Z4682,Z1489,Z1489⟩,⟨Z2342,Z5367,Z2342,Z2342⟩,⟨(R u64 Z2870 64),Z6897,(R u64 Z2870 64),(R u64 Z2870 64)⟩⟩,⟨⟨Z776,Z4140,Z776,Z776⟩,⟨(R u91 Z1590 91),Z4962,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2450,Z5506,Z2450,Z2450⟩,⟨(R u121 Z3149 121),(R (R Z7056 u24 24) u88 88),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3385,(R (R Z7245 u10 10) u74 74),(R u1 Z91 1)⟩,⟨Z985,Z4368,Z985,Z985⟩,⟨(R u101 Z1902 101),Z5095,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R Z2645 u123 123),Z5732,(R Z2645 u123 123),(R Z2645 u123 123)⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z3639,(R (R Z7431 u24 24) u88 88),(R (R Z455 u74 74) u89 89)⟩,⟨Z1344,(R Z4564 u36 36),Z1344,Z1344⟩,⟨(R (R Z2169 u74 74) u108 108),Z5201,(R (R Z2169 u74 74) u108 108),(R (R Z2169 u74 74) u108 108)⟩,⟨Z2783,Z5857,Z2783,Z2783⟩⟩,⟨⟨(R Z696 u10 10),Z3854,Z7728,(R Z696 u10 10)⟩,⟨Z1510,Z4720,Z1510,Z1510⟩,⟨Z2371,Z5394,Z2371,Z2371⟩,⟨(R u121 Z2931 121),Z6924,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z809,Z4172,Z809,Z809⟩,⟨(R (R Z1657 u88 88) u128 128),(R Z4992 u36 36),(R (R Z1657 u88 88) u128 128),(R (R Z1657 u88 88) u128 128)⟩,⟨(R u57 Z2490 57),Z5579,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3203,(R (R Z7113 u24 24) u88 88),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3456,(R (R Z7278 u10 10) u74 74),(R (R Z166 u8 8) u36 36)⟩,⟨(R Z1038 u88 88),Z4424,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u101 Z1987 101),Z5126,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨Z2676,(R Z5764 u36 36),Z2676,Z2676⟩⟩,⟨⟨(R u44 Z574 44),Z3692,Z7481,(R u44 Z574 44)⟩,⟨Z1394,Z4600,Z1394,Z1394⟩,⟨(R u44 Z2229 44),Z5253,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨Z2811,(R (R (R (R Z6752 u10 10) u24 24) u74 74) u88 88),Z2811,Z2811⟩⟩,⟨⟨(R Z722 u74 74),Z4064,Z7804,(R Z722 u74 74)⟩,⟨Z1534,Z4914,Z1534,Z1534⟩,⟨Z2411,Z5429,Z2411,Z2411⟩,⟨(R u121 Z2973 121),(R (R Z6973 u24 24) u88 88),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z830,Z4212,Z830,Z830⟩,⟨(R Z1759 u102 102),(R Z5014 u36 36),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2554,Z5607,Z2554,Z2554⟩,⟨(R (R Z3258 u123 123) u128 128),Z7168,(R (R Z3258 u123 123) u128 128),(R (R Z3258 u123 123) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u64 Z3280 64),(R (R Z7198 u10 10) u74 74),(R u65 Z24 65)⟩,⟨Z918,Z4272,Z918,Z918⟩,⟨Z1817,Z5043,Z1817,Z1817⟩,⟨Z2583,Z5660,Z2583,Z2583⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3540,(R (R Z7333 u24 24) u88 88),(R (R Z322 u5 5) u8 8)⟩,⟨Z1114,Z4496,Z1114,Z1114⟩,⟨Z2054,(R Z5155 u36 36),Z2054,Z2054⟩,⟨Z2697,(R Z5788 u36 36),Z2697,Z2697⟩⟩,⟨⟨(R Z642 u5 5),Z3763,(R (R Z7648 u24 24) u88 88),(R Z642 u5 5)⟩,⟨(R u91 Z1429 91),Z4658,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u101 Z2310 101),Z5333,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z2854,(R (R Z6825 u24 24) u88 88),Z2854,Z2854⟩⟩,⟨⟨Z759,Z4114,Z759,Z759⟩,⟨(R u27 Z1554 27),Z4943,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2437,(R Z5472 u36 36),Z2437,Z2437⟩,⟨(R u57 Z3106 57),(R (R Z7037 u10 10) u74 74),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3351,(R (R (R (R Z7230 u10 10) u24 24) u74 74) u88 88),(R u1 Z42 1)⟩,⟨Z936,Z4328,Z936,Z936⟩,⟨(R Z1870 u108 108),(R Z5078 u36 36),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R Z2618 u59 59),Z5699,(R Z2618 u59 59),(R Z2618 u59 59)⟩⟩,⟨⟨(R u72 Z394 72),Z3593,Z7384,(R u72 Z394 72)⟩,⟨Z1193,Z4538,Z1193,Z1193⟩,⟨Z2112,Z5179,Z2112,Z2112⟩,⟨Z2755,Z5839,Z2755,Z2755⟩⟩,⟨⟨Z671,Z3817,(R (R Z7675 u24 24) u88 88),Z671⟩,⟨(R (R Z1498 u85 85) u89 89),Z4690,(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,⟨(R Z2351 u38 38),(R Z5373 u36 36),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z2886,(R (R (R (R Z6905 u10 10) u24 24) u74 74) u88 88),Z2886,Z2886⟩⟩,⟨⟨Z781,Z4148,Z781,Z781⟩,⟨(R u91 Z1597 91),Z4967,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u64 (R u44 Z2454 44) 64),Z5523,(R u64 (R u44 Z2454 44) 64),(R u64 (R u44 Z2454 44) 64)⟩,⟨(R u64 Z3160 64),Z7065,(R u64 Z3160 64),(R u64 Z3160 64)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3401,(R (R Z7251 u10 10) u74 74),(R u65 Z116 65)⟩,⟨Z1005,(R Z4384 u36 36),Z1005,Z1005⟩,⟨(R u37 Z1959 37),Z5107,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2649,Z5737,Z2649,Z2649⟩⟩,⟨⟨(R u27 Z531 27),Z3645,Z7439,(R u27 Z531 27)⟩,⟨(R Z1355 u89 89),(R Z4574 u36 36),(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2207,Z5234,Z2207,Z2207⟩,⟨Z2790,Z5869,Z2790,Z2790⟩⟩,⟨⟨Z701,Z3873,Z7756,Z701⟩,⟨Z1514,Z4728,Z1514,Z1514⟩,⟨(R Z2379 u102 102),Z5400,(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨(R u121 Z2940 121),(R (R Z6934 u24 24) u88 88),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z813,Z4182,Z813,Z813⟩,⟨(R u37 (R u1 Z1677 1) 37),Z4996,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u121 Z2523 121),Z5589,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨(R Z3207 u128 128),Z7124,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u72 Z184 72),Z3469,(R (R Z7283 u10 10) u74 74),(R u72 Z184 72)⟩,⟨(R u21 Z1044 21),Z4444,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u101 Z1997 101),Z5134,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2680,(R Z5770 u36 36),Z2680,Z2680⟩⟩,⟨⟨Z596,Z3726,(R (R Z7506 u24 24) u88 88),Z596⟩,⟨(R u27 Z1398 27),Z4610,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u44 Z2236 44),Z5278,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨Z2824,(R (R Z6756 u10 10) u74 74),Z2824,Z2824⟩⟩,⟨⟨Z728,Z4076,Z7835,Z728⟩,⟨Z1538,Z4921,Z1538,Z1538⟩,⟨Z2417,Z5439,Z2417,Z2417⟩,⟨(R u121 Z2977 121),(R (R Z6978 u24 24) u88 88),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u65 Z866 65),Z4222,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R Z1763 u102 102),(R Z5020 u36 36),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2560,(R Z5616 u36 36),Z2560,Z2560⟩,⟨(R Z3263 u123 123),(R (R Z7177 u10 10) u74 74),(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40872 ok40872)
