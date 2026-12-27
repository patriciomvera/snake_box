import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H4_R1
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
private def s29433 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16107405340) (lf 57349) (lf 57349)) (node (lf 130304812884109) (lf 13289021510) (lf 130304812884109) (lf 130304812884109)) (node (lf 6107603027) (lf 8117459189826991996954) (lf 6107603027) (lf 6107603027)) (lf 2056439)) (node (node (lf 112161730035853) (lf 9150539907251877609496) (lf 112161730035853) (lf 112161730035853)) (node (lf 1466535) (lf 135804450734160) (lf 1466535) (lf 1466535)) (node (lf 139103053766813) (lf 9445732852826087604256) (lf 139103053766813) (lf 139103053766813)) (lf 139105067049149)) (node (node (lf 10404369013426501148690) (lf 1144046258291195948) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 106115557187765) (lf 122054918258696) (lf 106115557187765) (lf 106115557187765)) (node (lf 1099008067021611234) (lf 8191237171017337569328) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 3260685)) (node (node (lf 106113677910169) (lf 806232303625043980) (lf 106113677910169) (lf 106113677910169)) (node (lf 1630403) (lf 8707655913298387664908) (lf 1630403) (lf 1630403)) (node (lf 1639378441399517284) (lf 8781641079862801956934) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3178833))) (node (node (node (lf 1597575) (lf 138550008840236) (lf 1597575) (lf 1597575)) (node (lf 1071961176731410598) (lf 16577822828) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14832804037) (lf 9445804907121590779930) (lf 14832804037) (lf 14832804037)) (lf 16712114405)) (node (node (lf 12147990675) (lf 7822257242551085383708) (lf 12147990675) (lf 12147990675)) (node (lf 12416622745) (lf 140749501890640) (lf 12416622745) (lf 12416622745)) (node (lf 139652943790294) (lf 108864268189756) (lf 139652943790294) (lf 139652943790294)) (lf 9445872510601273245884)) (node (node (lf 51131384569883) (lf 1035953272043389028) (lf 51131384569883) (lf 51131384569883)) (node (lf 9298010295745849426076) (lf 9445624753240890982408) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 128108608413863) (lf 882808886426894396) (lf 128108608413863) (lf 128108608413863)) (lf 3162411)) (node (node (lf 11342766215) (lf 806232304564568090) (lf 11342766215) (lf 11342766215)) (node (lf 12027736550504854511682) (lf 9445624755439914237964) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 9298240007368016167084) (lf 1062971565098647632) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3211625))) (node (node (node (lf 4764803079) (lf 116561118134336) (lf 4764803079) (lf 4764803079)) (node (lf 8855301943827497320616) (lf 103366106153020) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 5839167513) (lf 7231970441589584003104) (lf 5839167513) (lf 5839167513)) (lf 2039929)) (node (node (lf 5838675991) (lf 7084387486198430908456) (lf 5838675991) (lf 5838675991)) (node (lf 105016045559963) (lf 7305541231908302716936) (lf 105016045559963) (lf 105016045559963)) (node (lf 761889) (lf 13288210502) (lf 761889) (lf 761889)) (lf 70927023841401)) (node (node (lf 10805813389) (lf 1144050660901109880) (lf 10805813389) (lf 10805813389)) (node (lf 17114325167) (lf 5903651734897633214476) (lf 17114325167) (lf 17114325167)) (node (lf 1621361843598295080) (lf 1153024867290447932) (lf 1621361843598295080) (lf 1621361843598295080)) (lf 3359031)) (node (node (lf 97318121824393) (lf 1071941381091909658) (lf 97318121824393) (lf 97318121824393)) (node (lf 110514207752328) (lf 9445804899425009385484) (lf 110514207752328) (lf 110514207752328)) (node (lf 131407411994799) (lf 8781713150650979549278) (lf 131407411994799) (lf 131407411994799)) (lf 3506547))) (node (node (node (lf 110512261111941) (lf 138553901154406) (lf 110512261111941) (lf 110512261111941)) (node (lf 11363716799950966136882) (lf 1153029268759904324) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 14967087323) (lf 8781541979780278698016) (lf 14967087323) (lf 14967087323)) (lf 17114816747)) (node (node (lf 3825410057) (lf 9297996777246626889772) (lf 3825410057) (lf 3825410057)) (node (lf 68723570860077) (lf 6936696422425988169736) (lf 68723570860077) (lf 68723570860077)) (node (lf 1876069) (lf 130856648556636) (lf 1876069) (lf 1876069)) (lf 1157564759124345024)) (node (node (lf 10805829783) (lf 1112492471180820488) (lf 10805829783) (lf 10805829783)) (node (lf 106115557171377) (lf 8707583855704349605900) (lf 106115557171377) (lf 106115557171377)) (node (lf 9150666052579047833768) (lf 8707854102468317904964) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3195205)) (node (node (lf 1342130966965354530) (lf 98417028759584) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 1925339) (lf 130852219371546) (lf 1925339) (lf 1925339)) (lf 141303419347121) (lf 11543273516)))) (node (node (node (node (lf 155655) (lf 102265856147496) (lf 155655) (lf 155655)) (node (lf 1062952877965025420) (lf 974928) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 14698602707) (lf 9445624763136495632410) (lf 14698602707) (lf 14698602707)) (lf 2056403)) (node (node (lf 1294470) (lf 1117024659184746520) (lf 1294470) (lf 1294470)) (node (lf 2023615) (lf 135804584968272) (lf 2023615) (lf 2023615)) (node (lf 139103053652125) (lf 9445804910420125663264) (lf 139103053652125) (lf 139103053652125)) (lf 141304224653533)) (node (node (lf 120409073901723) (lf 7084387492795500675124) (lf 120409073901723) (lf 120409073901723)) (node (lf 103916399599773) (lf 140746616209416) (lf 103916399599773) (lf 103916399599773)) (node (lf 1099008067021611204) (lf 8707755012281399296048) (lf 1099008067021611204) (lf 1099008067021611204)) (lf 3195163)) (node (node (lf 105563922088092) (lf 806241099718197260) (lf 105563922088092) (lf 105563922088092)) (node (lf 1459212463387459588) (lf 8117414146134136815628) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 1639378441399468076) (lf 8781650087062056714310) (lf 1639378441399468076) (lf 1639378441399468076)) (lf 3342673))) (node (node (node (lf 872488965) (lf 125356405981236) (lf 872488965) (lf 872488965)) (node (lf 1369121227842879528) (lf 17181335680) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 1761367) (lf 108862389141536) (lf 1761367) (lf 1761367)) (lf 16980549845)) (node (node (lf 12147990681) (lf 963880281889751068) (lf 12147990681) (lf 12147990681)) (node (lf 16711688377) (lf 999920075568562268) (lf 16711688377) (lf 16711688377)) (node (lf 1144036915530088606) (lf 127555966140476) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 115457138711704186097745982)) (node (node (lf 51131384569869) (lf 136355549610104) (lf 51131384569869) (lf 51131384569869)) (node (lf 4362592287) (lf 1071931485487497224) (lf 4362592287) (lf 4362592287)) (node (lf 9076870068535266394278) (lf 891816085681651772) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3309867)) (node (node (lf 11745419399) (lf 16577151002) (lf 11745419399) (lf 11745419399)) (node (lf 127008023060679) (lf 1062926485121794060) (lf 127008023060679) (lf 127008023060679)) (node (lf 9298240007367613317292) (lf 1071984262045827152) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3244397))) (node (node (node (lf 13355786375) (lf 136352327729216) (lf 13355786375) (lf 13355786375)) (node (lf 1080969475564863656) (lf 1112510066856788028) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 991317) (lf 7305793446681575456800) (lf 991317) (lf 991317)) (lf 1153058410315284712)) (node (node (lf 10268893319) (lf 9371810772940340330536) (lf 10268893319) (lf 10268893319)) (node (lf 1126004373065261210) (lf 8559919828922833928200) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 1056849) (lf 129755660517446) (lf 1056849) (lf 1056849)) (lf 8658083905)) (node (node (lf 121506840682637) (lf 135800423866400) (lf 121506840682637) (lf 121506840682637)) (node (lf 35738222010417) (lf 8117261023746805940236) (lf 35738222010417) (lf 35738222010417)) (node (lf 128108608659625) (lf 8191246189211708604484) (lf 128108608659625) (lf 128108608659625)) (lf 3359035)) (node (node (lf 128105521225897) (lf 12013797408) (lf 128105521225897) (lf 128105521225897)) (node (lf 647235) (lf 7305631313796454940698) (lf 647235) (lf 647235)) (lf 1080995317913796782) (lf 3449251))) (node (node (node (lf 900812293645844612) (lf 138555109113976) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 466995) (lf 135802974240838) (lf 466995) (lf 466995)) (node (lf 14967070931) (lf 1044923081460154400) (lf 14967070931) (lf 14967070931)) (lf 16846119099)) (node (node (lf 10805780617) (lf 963880282963492908) (lf 10805780617) (lf 10805780617)) (node (lf 68723839311925) (lf 8117288043145546956808) (lf 68723839311925) (lf 68723839311925)) (node (lf 59930430971973) (lf 130856782774366) (lf 59930430971973) (lf 59930430971973)) (lf 3227907)) (node (node (lf 10671579287) (lf 74772159815688) (lf 10671579287) (lf 10671579287)) (node (lf 141300197728417) (lf 107761535320076) (lf 141300197728417) (lf 141300197728417)) (node (lf 893035) (lf 8781650085962545086532) (lf 893035) (lf 893035)) (lf 3342661)) (node (node (lf 3288702989) (lf 990890335050367008) (lf 3288702989) (lf 3288702989)) (node (lf 13758931085) (lf 7305757414586021543962) (lf 13758931085) (lf 13758931085)) (lf 1153054011731837104) (lf 14362894422)))) (node (node (node (node (lf 548899) (lf 16107503656) (lf 548899) (lf 548899)) (node (lf 4228259887) (lf 16577691740) (lf 4228259887) (lf 4228259887)) (node (lf 1744981) (lf 1062934181703188506) (lf 1744981) (lf 1744981)) (lf 1728691)) (node (node (lf 1204243) (lf 6641602571436743295004) (lf 1204243) (lf 1204243)) (node (lf 9076653869361316282518) (lf 129749620490291) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1135028616763637916) (lf 11811815472) (lf 1135028616763637916) (lf 1135028616763637916)) (lf 139104664527037)) (node (node (lf 981886983818403986) (lf 9298023806540972556346) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 106115557138589) (lf 8117450172732132589576) (lf 106115557138589) (lf 106115557138589)) (node (lf 61029808136231) (lf 1044931877553176624) (lf 61029808136231) (lf 61029808136231)) (lf 3375389)) (node (node (lf 319523) (lf 135799081926668) (lf 319523) (lf 319523)) (node (lf 125908377215173) (lf 8191237151226128269324) (lf 125908377215173) (lf 125908377215173)) (node (lf 130307900350637) (lf 9445795924111591833670) (lf 130307900350637) (lf 130307900350637)) (lf 3514795))) (node (node (node (lf 1122437) (lf 13423296570) (lf 1122437) (lf 1122437)) (node (lf 106114751783085) (lf 1112496871911751728) (lf 106114751783085) (lf 106114751783085)) (node (lf 118211661586583) (lf 127554087092256) (lf 118211661586583) (lf 118211661586583)) (lf 16443416757)) (node (node (lf 14295670941) (lf 131954818400286) (lf 14295670941) (lf 14295670941)) (node (lf 1531963) (lf 1071977669606621276) (lf 1531963) (lf 1531963)) (node (lf 778321) (lf 108864805060676) (lf 778321) (lf 778321)) (lf 141304358887615)) (node (node (lf 103914654638235) (lf 1080990368634028116) (lf 103914654638235) (lf 103914654638235)) (node (lf 12953575611) (lf 8781641045777941495816) (lf 12953575611) (lf 12953575611)) (node (lf 1908841) (lf 8707755018878469062716) (lf 1908841) (lf 1908841)) (lf 3178801)) (node (node (lf 26940786663433) (lf 882803943590625306) (lf 26940786663433) (lf 26940786663433)) (node (lf 1035937878814244998) (lf 8560280119092047478796) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 13503516619794991923246) (lf 1153052355081388112) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3211631))) (node (node (node (lf 13355901063) (lf 15302459492) (lf 13355901063) (lf 13355901063)) (node (lf 417827) (lf 990899676335603763) (lf 417827) (lf 417827)) (node (lf 1794139) (lf 8560172043696106668064) (lf 1794139) (lf 1794139)) (lf 8523849851)) (node (node (lf 10671546503) (lf 1117024660258488360) (lf 10671546503) (lf 10671546503)) (node (lf 35738222026805) (lf 5903651732698609958920) (lf 35738222026805) (lf 35738222026805)) (node (lf 6913040483) (lf 14898937936) (lf 6913040483) (lf 6913040483)) (lf 8658034753)) (node (node (lf 14832607389) (lf 135805658841139) (lf 14832607389) (lf 14832607389)) (node (lf 70922862469153) (lf 87970325725196) (lf 70922862469153) (lf 70922862469153)) (node (lf 132506789388457) (lf 9445624786226239815748) (lf 132506789388457) (lf 132506789388457)) (lf 3309885)) (node (node (lf 1044936280432255142) (lf 846764694902824992) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 876611) (lf 96767358402586) (lf 876611) (lf 876611)) (lf 132507192107241) (lf 3375485))) (node (node (node (lf 1155085) (lf 6346436649659320827928) (lf 1155085) (lf 1155085)) (node (lf 417815) (lf 1062958375723958342) (lf 417815) (lf 417815)) (node (lf 16846119067) (lf 8191345248612301635616) (lf 16846119067) (lf 16846119067)) (lf 70926889361469)) (node (node (lf 828750302635278472) (lf 1144024268058640428) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 68723570810925) (lf 8781370829800298774536) (lf 68723570810925) (lf 68723570810925)) (node (lf 130307766132963) (lf 140753058660456) (lf 130307766132963) (lf 130307766132963)) (lf 3383707)) (node (node (lf 14966841503) (lf 999897532694511624) (lf 14966841503) (lf 14966841503)) (node (lf 141300197630113) (lf 122055186694156) (lf 141300197630113) (lf 141300197630113)) (node (lf 16040960235) (lf 999907975236288582) (lf 16040960235) (lf 16040960235)) (lf 3293511)) (node (node (lf 7315234829) (lf 1071944679626792992) (lf 7315234829) (lf 7315234829)) (node (lf 1062970472097415308) (lf 7305793443383040573466) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 958515) (lf 1135023667417153620)))) (node (node (node (node (lf 1335429) (lf 105564659515436) (lf 1335429) (lf 1335429)) (node (lf 12819243183) (lf 15570722920) (lf 12819243183) (lf 12819243183)) (node (lf 121510330785989) (lf 8560280126788628873242) (lf 121510330785989) (lf 121510330785989)) (lf 8389566517)) (node (node (lf 10403111059) (lf 6862999529118679597084) (lf 10403111059) (lf 10403111059)) (node (lf 3825541145) (lf 130849266335795) (lf 3825541145) (lf 3825541145)) (node (lf 140202699612375) (lf 129754184122416) (lf 140202699612375) (lf 140202699612375)) (lf 9445872513900345131196)) (node (node (lf 33537319477275) (lf 1117024661869101120) (lf 33537319477275) (lf 33537319477275)) (node (lf 7084401006900703232156) (lf 8117459179931387346952) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 131407277777123) (lf 8707863098672456384560) (lf 131407277777123) (lf 131407277777123)) (lf 3277089)) (node (node (lf 6912548903) (lf 1112511163147206668) (lf 6912548903) (lf 6912548903)) (node (lf 8412634141899923931268) (lf 8191246158425383026700) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 139104396091565) (lf 1062970465587003472) (lf 139104396091565) (lf 139104396091565)) (lf 3408231))) (node (node (node (lf 1613957) (lf 136351925076026) (lf 1613957) (lf 1613957)) (node (lf 132504104607919) (lf 990888681219186736) (lf 132504104607919) (lf 132504104607919)) (node (lf 1108007568553853078) (lf 7231916398394055458848) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 2040055)) (node (node (lf 954862087250788484) (lf 8486276985408123666472) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 4228341787) (lf 5682227753418909384712) (lf 4228341787) (lf 4228341787)) (node (lf 6376005665) (lf 127556503011396) (lf 6376005665) (lf 6376005665)) (lf 9445881521099733975230)) (node (node (lf 14832345243) (lf 1080990369707769956) (lf 14832345243) (lf 14832345243)) (node (lf 12819325103) (lf 8781695088973470040072) (lf 12819325103) (lf 12819325103)) (node (lf 66527500738601) (lf 999902477678149692) (lf 66527500738601) (lf 66527500738601)) (lf 3309873)) (node (node (lf 57728185999369) (lf 84670381948954) (lf 57728185999369) (lf 57728185999369)) (node (lf 110514274869385) (lf 8781650055176219508748) (lf 110514274869385) (lf 110514274869385)) (node (lf 132507192090799) (lf 9445732885811436437596) (lf 132507192090799) (lf 132507192090799)) (lf 3482023))) (node (node (node (lf 1188963496369373188) (lf 126458199326806) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1466531) (lf 1112511166905303108) (lf 1466531) (lf 1466531)) (node (lf 6376087579) (lf 8117459193125526880288) (lf 6376087579) (lf 6376087579)) (lf 17114833147)) (node (node (lf 1253401) (lf 7084360466799689891884) (lf 1253401) (lf 1253401)) (node (lf 33539064504365) (lf 8117261021547782684680) (lf 33539064504365) (lf 33539064504365)) (node (lf 15772475619) (lf 17180917840) (lf 15772475619) (lf 15772475619)) (lf 141304224686273)) (node (node (lf 52229017165851) (lf 720650710592782344) (lf 52229017165851) (lf 52229017165851)) (node (lf 106115691421857) (lf 720652911562194956) (lf 106115691421857) (lf 106115691421857)) (node (lf 132506789159081) (lf 1062957271447371844) (lf 132506789159081) (lf 132506789159081)) (lf 3440961)) (node (node (lf 1044936280432255112) (lf 1112496870838009888) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 1794253) (lf 120956614574106) (lf 1794253) (lf 1794253)) (lf 132507192074417) (lf 3383707))) (node (node (node (lf 1206988891270258692) (lf 9150359763266782461976) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 1515687) (lf 1153030368271532102) (lf 1515687) (lf 1515687)) (node (lf 68725718605853) (lf 9445723845626832846880) (lf 68725718605853) (lf 68725718605853)) (lf 141304224768221)) (node (node (lf 10404224882845128286226) (lf 9150548925446248644652) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 95509714830349899919687724) (lf 107761266884616) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 130307766132933) (lf 7305757426680649449520) (lf 130307766132933) (lf 130307766132933)) (lf 3326217)) (node (node (lf 35736342749209) (lf 1071955126732570632) (lf 35736342749209) (lf 35736342749209)) (node (lf 9445602263833815416992) (lf 140746884644876) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 16846282987) (lf 1153030364848586822) (lf 16846282987) (lf 16846282987)) (lf 3244363)) (node (node (lf 59927477723149) (lf 12616958003) (lf 59927477723149) (lf 59927477723149)) (node (lf 6375989319) (lf 8707745992987516633114) (lf 6375989319) (lf 6375989319)) (lf 2056437) (lf 94568469331996))))) (node (node (node (node (node (lf 155653) (lf 94568603549726) (lf 155653) (lf 155653)) (node (lf 103365905588364) (lf 16577511494) (lf 103365905588364) (lf 103365905588364)) (node (lf 6107619411) (lf 8191246166121964421146) (lf 6107619411) (lf 6107619411)) (lf 2023651)) (node (node (lf 918828892453707908) (lf 1080981568514342936) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1466519) (lf 122052099571763) (lf 1466519) (lf 1466519)) (node (lf 139103053717709) (lf 8707908125872637149216) (lf 139103053717709) (lf 139103053717709)) (lf 141304224719085)) (node (node (lf 87421711769747) (lf 9372062976718496792620) (lf 87421711769747) (lf 87421711769747)) (node (lf 139101174472891) (lf 127552476479496) (lf 139101174472891) (lf 139101174472891)) (node (lf 1062977070778040516) (lf 891809488611885104) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3293453)) (node (node (lf 864779649745649816) (lf 1112477078286237708) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 1728707) (lf 7231970430594467725324) (lf 1728707) (lf 1728707)) (node (lf 1639370194860933164) (lf 9445723866517553774662) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 3211601))) (node (node (node (lf 1597603) (lf 102266258800686) (lf 1597603) (lf 1597603)) (node (lf 1450033) (lf 15972810803) (lf 1450033) (lf 1450033)) (node (lf 16443482325) (lf 96767761055776) (lf 16443482325) (lf 16443482325)) (lf 16712114389)) (node (node (lf 14295474323) (lf 1080966175619760156) (lf 14295474323) (lf 14295474323)) (node (lf 16711622837) (lf 140746079264848) (lf 16711622837) (lf 16711622837)) (node (lf 122610177982622) (lf 12617121852) (lf 122610177982622) (lf 122610177982622)) (lf 2089087)) (node (node (lf 33537319477261) (lf 131956697792612) (lf 33537319477261) (lf 33537319477261)) (node (lf 9298023808193998979228) (lf 990866690986868744) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 131407143526599) (lf 8117450201319434911804) (lf 131407143526599) (lf 131407143526599)) (lf 3195179)) (node (node (lf 15503532199) (lf 1112477079225761818) (lf 15503532199) (lf 15503532199)) (node (lf 12027664488512300269574) (lf 990868890010124300) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 8855504637150434525356) (lf 1071978764487606352) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3309929))) (node (node (node (lf 1122439) (lf 117660629778496) (lf 1122439) (lf 1122439)) (node (lf 1080961229026328744) (lf 135802303152188) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 991319) (lf 7305757417884556427296) (lf 991319) (lf 991319)) (lf 8658034793)) (node (node (lf 2080563219) (lf 900822191330246696) (lf 2080563219) (lf 2080563219)) (node (lf 855787295844221082) (lf 630578719991365640) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 8657805393) (lf 120959567364166) (lf 8657805393) (lf 8657805393)) (lf 70927023841345)) (node (node (lf 12684894365) (lf 1144052859924365436) (lf 12684894365) (lf 12684894365)) (node (lf 17114325151) (lf 84671790792716) (lf 17114325151) (lf 17114325151)) (node (lf 132506789404901) (lf 8781713131959281877052) (lf 132506789404901) (lf 132506789404901)) (lf 3408183)) (node (node (lf 128104984289447) (lf 1071955127940530202) (lf 128104984289447) (lf 128104984289447)) (node (lf 1044945627757707400) (lf 87971265249306) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 140203773485231) (lf 9445804944504986124382) (lf 140203773485231) (lf 140203773485231)) (lf 3539315))) (node (node (node (lf 110512261243017) (lf 16644964472) (lf 110512261243017) (lf 110512261243017)) (node (lf 1387172460663054386) (lf 108857020432435) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 14832853203) (lf 9445624766435030515744) (lf 14832853203) (lf 14832853203)) (lf 17114816731)) (node (node (lf 10805780631) (lf 1080969475228434476) (lf 10805780631) (lf 10805780631)) (node (lf 68723570860061) (lf 7231844327605877866504) (lf 68723570860061) (lf 68723570860061)) (node (lf 59930430972003) (lf 140752253354076) (lf 59930430972003) (lf 59930430972003)) (lf 1157564758855909568)) (node (node (lf 12819112095) (lf 882803942382665736) (lf 12819112095) (lf 12819112095)) (node (lf 106115557171361) (lf 9445453618654073847820) (lf 106115557171361) (lf 106115557171361)) (node (lf 9150666052578913616040) (lf 8781641078763290329156) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3227973)) (node (node (lf 1342130966965370914) (lf 87968916832288) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 128657491853506) (lf 140747824168986) (lf 128657491853506) (lf 128657491853506)) (lf 141303419314353) (lf 13087637548)))) (node (node (node (node (lf 286727) (lf 105564391079976) (lf 286727) (lf 286727)) (node (lf 129754989961356) (lf 2023504) (lf 129754989961356) (lf 129754989961356)) (node (lf 14430134419) (lf 990876586591518746) (lf 14430134419) (lf 14430134419)) (lf 2056371)) (node (node (lf 1425542) (lf 6346391615862070296604) (lf 1425542) (lf 1425542)) (node (lf 1368215) (lf 127550328799283) (lf 1368215) (lf 1368215)) (node (lf 1135028616763703500) (lf 103365904662576) (lf 1135028616763703500) (lf 1135028616763703500)) (lf 141304224653501)) (node (node (lf 837756402579759250) (lf 9297996781644673400884) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 139100906021037) (lf 7305757404690416893960) (lf 139100906021037) (lf 139100906021037)) (node (lf 1892455) (lf 8781541988576371720240) (lf 1892455) (lf 1892455)) (lf 3277083)) (node (node (lf 105563922088088) (lf 882803942651101196) (lf 105563922088088) (lf 105563922088088)) (node (lf 1459221259480481796) (lf 8191201122429109239820) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 132507057873125) (lf 9445732873716808532038) (lf 132507057873125) (lf 132507057873125)) (lf 3490139))) (node (node (node (lf 4630585349) (lf 16107601972) (lf 4630585349) (lf 4630585349)) (node (lf 1369129474381430828) (lf 846773490995847216) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 5839151175) (lf 10738073632) (lf 5839151175) (lf 5839151175)) (lf 16980549813)) (node (node (lf 14295474329) (lf 1117024659453181980) (lf 14295474329) (lf 14295474329)) (node (lf 12416524441) (lf 999920071542030428) (lf 12416524441) (lf 12416524441)) (node (lf 778333) (lf 129754989428796) (lf 778333) (lf 778333)) (lf 115457138711701987074490430)) (node (node (lf 10478164998020239958042) (lf 139654084493438) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 8523358271) (lf 1152996279988125704) (lf 8523358271) (lf 8523358271)) (node (lf 9076843046387410583718) (lf 8117459208518689669180) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3326251)) (node (node (lf 15503581351) (lf 792718200235491354) (lf 15503581351) (lf 15503581351)) (node (lf 127008023044231) (lf 1071933684510752780) (lf 127008023044231) (lf 127008023044231)) (node (lf 1957999) (lf 1153049056546455632) (lf 1957999) (lf 1957999)) (lf 3260781))) (node (node (node (lf 1237127) (lf 138551351017536) (lf 1237127) (lf 1237127)) (node (lf 1466419) (lf 999902477677985843) (lf 1466419) (lf 1466419)) (node (lf 696345) (lf 882793493264105504) (lf 696345) (lf 696345)) (lf 9445854497302812360888)) (node (node (lf 14429659287) (lf 131954818482216) (lf 14429659287) (lf 14429659287)) (node (lf 1126003273486450842) (lf 8707493781512778776584) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 663585) (lf 130855172161606) (lf 663585) (lf 663585)) (lf 8658067577)) (node (node (lf 121508719763613) (lf 2023475) (lf 121508719763613) (lf 121508719763613)) (node (lf 35738221944865) (lf 8559982881516640485388) (lf 35738221944865) (lf 35738221944865)) (node (lf 132506789404873) (lf 8560181070686570725444) (lf 132506789404873) (lf 132506789404873)) (lf 3178813)) (node (node (lf 128104984289417) (lf 10738393120) (lf 128104984289417) (lf 128104984289417)) (node (lf 745551) (lf 720660608143589402) (lf 745551) (lf 745551)) (lf 1144046262788374702) (lf 3539321))) (node (node (node (lf 7379454317793297612932) (lf 139654620758136) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 466983) (lf 990900781685899334) (lf 466983) (lf 466983)) (node (lf 16846151899) (lf 1062937480238071840) (lf 16846151899) (lf 16846151899)) (lf 2072701)) (node (node (lf 12416458905) (lf 1035937877001551916) (lf 12416458905) (lf 12416458905)) (node (lf 35738221912093) (lf 8191075019440519381000) (lf 35738221912093) (lf 35738221912093)) (node (lf 64328745918533) (lf 140752387571806) (lf 64328745918533) (lf 64328745918533)) (lf 3252619)) (node (node (lf 12819095707) (lf 98415418146824) (lf 12819095707) (lf 12819095707)) (node (lf 106115288670369) (lf 108861046964236) (lf 106115288670369) (lf 106115288670369)) (node (lf 7449960547) (lf 9445732872617296904260) (lf 7449960547) (lf 7449960547)) (lf 3162439)) (node (node (lf 7315267629) (lf 1112510064977739808) (lf 7315267629) (lf 7315267629)) (node (lf 15906611405) (lf 846761397710192666) (lf 15906611405) (lf 15906611405)) (lf 1153054011731804336) (lf 1966275)))) (node (node (node (node (lf 9518817198302440767492) (lf 138549740404776) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 7449485359) (lf 14899634270) (lf 7449485359) (lf 7449485359)) (node (lf 5704933445) (lf 1071941381092147226) (lf 5704933445) (lf 5704933445)) (lf 9224480056518695862450)) (node (node (lf 1237139) (lf 6862963500321660567580) (lf 1237139) (lf 1237139)) (node (lf 4362543157) (lf 129754385449040) (lf 4362543157) (lf 4362543157)) (node (lf 9298154428528259072156) (lf 120958090969136) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 139104664395965)) (node (node (lf 981886983952621714) (lf 131954818629690) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 139101174472885) (lf 8191237149027105013768) (lf 139101174472885) (lf 139101174472885)) (node (lf 108203214782563847118798886) (lf 1062946276331094064) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3408159)) (node (node (lf 124256760676515) (lf 990890333708189708) (lf 124256760676515) (lf 124256760676515)) (node (lf 125907571875973) (lf 8781532961585907662860) (lf 125907571875973) (lf 125907571875973)) (node (lf 139104127639725) (lf 9445804931310846591046) (lf 139104127639725) (lf 139104127639725)) (lf 3391845))) (node (node (node (lf 13221568645) (lf 125356808634426) (lf 13221568645) (lf 13221568645)) (node (lf 132503030849709) (lf 1112497971423395888) (lf 132503030849709) (lf 132503030849709)) (node (lf 1108007568553951430) (lf 129753110380576) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 991351)) (node (node (lf 810733705035399300) (lf 1135017067864358942) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 4228358203) (lf 1153042459476590643) (lf 4228358203) (lf 4228358203)) (node (lf 1056863) (lf 13153992772) (lf 1056863) (lf 1056863)) (lf 141304358756543)) (node (node (lf 121506840682651) (lf 1117024663211278420) (lf 121506840682651) (lf 121506840682651)) (node (lf 12953575599) (lf 9445723832432693313544) (lf 12953575599) (lf 12953575599)) (node (lf 66527500755045) (lf 8781541995173441486908) (lf 66527500755045) (lf 66527500755045)) (lf 3211569)) (node (node (lf 57727112241161) (lf 891811142845382682) (lf 57727112241161) (lf 57727112241161)) (node (lf 8486466154191170060422) (lf 8707854071681992327180) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13503584176538449985582) (lf 8560289170271767347292) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3244399))) (node (node (node (lf 13356032135) (lf 1966280) (lf 13356032135) (lf 13356032135)) (node (lf 417811) (lf 990899682174271556) (lf 417811) (lf 417811)) (node (lf 6376104027) (lf 8781532972581023940640) (lf 6376104027) (lf 6376104027)) (lf 8389615707)) (node (node (lf 14429708439) (lf 9298275998224501112872) (lf 14429708439) (lf 14429708439)) (node (lf 35738222026797) (lf 84671522357256) (lf 35738222026797) (lf 35738222026797)) (node (lf 15504023779) (lf 15570108496) (lf 15504023779) (lf 15504023779)) (lf 141304359002361)) (node (node (lf 121508719730829) (lf 806221308240166920) (lf 121508719730829) (lf 121508719730829)) (node (lf 96718788228421268288241712) (lf 6936696424625011425292) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 136904835899561) (lf 990899676335702084) (lf 136904835899561) (lf 136904835899561)) (lf 3350935)) (node (node (lf 1044931881915957384) (lf 846775146974248992) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 876635) (lf 107762474844186) (lf 876635) (lf 876635)) (lf 141303419363565) (lf 3391869))) (node (node (node (lf 147336437276676) (lf 7822194189957278826520) (lf 147336437276676) (lf 147336437276676)) (node (lf 93696104730989123072213014) (lf 1112518863621029958) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 9224371956933029675162) (lf 8560280130087163756576) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 68726792364093)) (node (node (lf 1269787) (lf 7896161321232462676012) (lf 1269787) (lf 1269787)) (node (lf 68723570810909) (lf 9445453616455050592264) (lf 68723570810909) (lf 68723570810909)) (node (lf 128108474425541) (lf 130857722298476) (lf 128108474425541) (lf 128108474425541)) (lf 3178761)) (node (node (lf 8191210140627843104918) (lf 1044933528968298504) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 7121298999747529801888) (lf 127552744914956) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 15906726115) (lf 1044943972181082182) (lf 15906726115) (lf 15906726115)) (lf 3342663)) (node (node (lf 33538393350157) (lf 11811577904) (lf 33538393350157) (lf 33538393350157)) (node (lf 5436465223) (lf 882790194729222170) (lf 5436465223) (lf 5436465223)) (lf 1007667) (lf 1035953271707844708)))) (node (node (node (node (lf 1597573) (lf 13423181868) (lf 1597573) (lf 1597573)) (node (lf 16040468655) (lf 15570231400) (lf 16040468655) (lf 16040468655)) (node (lf 14832804051) (lf 8781641055673546145818) (lf 14832804051) (lf 14832804051)) (lf 7852564565)) (node (node (lf 14161240211) (lf 7084360458003596869660) (lf 14161240211) (lf 14161240211)) (node (lf 8120639529) (lf 130853897093200) (lf 8120639529) (lf 8120639529)) (node (lf 122610245099679) (lf 130853695766576) (lf 122610245099679) (lf 122610245099679)) (lf 9445872513900345000124)) (node (node (lf 51129505521691) (lf 1135039060378615872) (lf 51129505521691) (lf 51129505521691)) (node (lf 9298023808194401697964) (lf 8191246156226359771144) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 128108608643271) (lf 8781650074967428808752) (lf 128108608643271) (lf 128108608643271)) (lf 3375401)) (node (node (lf 6912598055) (lf 1044933529236733964) (lf 6912598055) (lf 6912598055)) (node (lf 8412670170696942895236) (lf 8560181039900245147660) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 139104127590605) (lf 1071977664975962192) (lf 139104127590605) (lf 139104127590605)) (lf 3424615))) (node (node (node (lf 1105927) (lf 138550948364346) (lf 1105927) (lf 1105927)) (node (lf 106114751766697) (lf 990890336124108848) (lf 106114751766697) (lf 106114751766697)) (node (lf 9076798001593970114710) (lf 792721500716531744) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2089207)) (node (node (lf 954862087519223940) (lf 1080958479843557416) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 8254906427) (lf 5903588682303826657288) (lf 8254906427) (lf 8254906427)) (node (lf 8657821729) (lf 129755526299716) (lf 8657821729) (lf 8657821729)) (lf 9445881518900173848766)) (node (node (lf 103914386186381) (lf 1117024664285020260) (lf 103914386186381) (lf 103914386186381)) (node (lf 12819325087) (lf 8781713103371979554824) (lf 12819325087) (lf 12819325087)) (node (lf 1621361843598311524) (lf 1044938474622943292) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3326257)) (node (node (lf 10920724719606218145800) (lf 135800021450778) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 128106595147913) (lf 9445732841830971326476) (lf 128106595147913) (lf 128106595147913)) (node (lf 140203907735783) (lf 8781713149551467921500) (lf 140203907735783) (lf 140203907735783)) (lf 3359091))) (node (node (node (lf 1188972292462395396) (lf 16107995236) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 1466515) (lf 1062957276212330564) (lf 1466515) (lf 1466515)) (node (lf 6107586587) (lf 8191246169420499304480) (lf 6107586587) (lf 6107586587)) (lf 16980599019)) (node (node (lf 18143619768329) (lf 9297969755648862617644) (lf 18143619768329) (lf 18143619768329)) (node (lf 33539064504349) (lf 8707556831907562078216) (lf 33539064504349) (lf 33539064504349)) (node (lf 15504007331) (lf 122060555403356) (lf 15504007331) (lf 15504007331)) (lf 1157564759124410608)) (node (node (lf 10551960982613844549654) (lf 12013600776) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 106115691323553) (lf 8117288045344570212364) (lf 106115691323553) (lf 106115691323553)) (node (lf 9150666052579048063176) (lf 1071964470836330564) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3522881)) (node (node (lf 1342104577880981538) (lf 891800691847618592) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 1925325) (lf 122056126218266) (lf 1925325) (lf 1925325)) (lf 141303419363505) (lf 3441023))) (node (node (node (lf 94568470126724) (lf 963880281621315608) (lf 94568470126724) (lf 94568470126724)) (node (lf 1515671) (lf 1153030364848906310) (lf 1515671) (lf 1515671)) (node (lf 8389369941) (lf 8560289137286418513952) (lf 8389369941) (lf 8389369941)) (lf 141304224768189)) (node (node (lf 10404368998033204142098) (lf 1080989266438029356) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 95509714830349899919622172) (lf 108860778528776) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 134705812644037) (lf 8117414165925346115632) (lf 134705812644037) (lf 134705812644037)) (lf 3178765)) (node (node (lf 2214846489) (lf 1112519958971924488) (lf 2214846489) (lf 2214846489)) (node (lf 565315) (lf 6936768482219049484300) (lf 565315) (lf 565315)) (node (lf 1126030764565946594) (lf 8191345269503022563398) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 3260747)) (node (node (lf 103915728511117) (lf 12617932860) (lf 103915728511117) (lf 103915728511117)) (node (lf 7449731143) (lf 8781532969282489057306) (lf 7449731143) (lf 7449731143)) (lf 2007267) (lf 13423050780))))) (node (node (node (node (node (lf 286725) (lf 94569274638376) (lf 286725) (lf 286725)) (node (lf 129754989985965) (lf 655411) (lf 129754989985965) (lf 129754989985965)) (node (lf 14430150867) (lf 8560181047596826542106) (lf 14430150867) (lf 14430150867)) (lf 2023603)) (node (node (lf 11745353863) (lf 9150548914451132366872) (lf 11745353863) (lf 11745353863)) (node (lf 1564839) (lf 122057803939920) (lf 1564839) (lf 1564839)) (node (lf 121510330736797) (lf 8781695102167609573408) (lf 121510330736797) (lf 121510330736797)) (lf 141304224719069)) (node (node (lf 102815008792731) (lf 1026930677881012270) (lf 102815008792731) (lf 102815008792731)) (node (lf 103916399665309) (lf 129751499767816) (lf 103916399665309) (lf 103916399665309)) (node (lf 1099005867797004484) (lf 8117459201921619902512) (lf 1099005867797004484) (lf 1099005867797004484)) (lf 3326221)) (node (node (lf 88521290514584) (lf 12013633548) (lf 88521290514584) (lf 88521290514584)) (node (lf 1859779) (lf 7305757406889440149516) (lf 1859779) (lf 1859779)) (node (lf 1639378441399517228) (lf 8560289158177139441734) (lf 1639378441399517228) (lf 1639378441399517228)) (lf 3244369))) (node (node (node (lf 873787397950718084) (lf 102266661453876) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 35737416622121) (lf 15973376110) (lf 35737416622121) (lf 35737416622121)) (node (lf 16443416773) (lf 103364830920736) (lf 16443416773) (lf 16443416773)) (lf 16712114357)) (node (node (lf 14295670931) (lf 9150422815860589019164) (lf 14295670931) (lf 14295670931)) (node (lf 12953526441) (lf 140754065293392) (lf 12953526441) (lf 12953526441)) (node (lf 139652943790238) (lf 120958896275516) (lf 139652943790238) (lf 139652943790238)) (lf 70927023726687)) (node (node (lf 51129505521677) (lf 1144039663100477540) (lf 51129505521677) (lf 51129505521677)) (node (lf 4362592315) (lf 999873890375827464) (lf 4362592315) (lf 4362592315)) (node (lf 131407143297191) (lf 8191237177614407335996) (lf 131407143297191) (lf 131407143297191)) (lf 3244331)) (node (node (lf 11745419427) (lf 10335182874) (lf 11745419427) (lf 11745419427)) (node (lf 12027736546106338197510) (lf 999876089399083020) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 9298240007368015970476) (lf 1153043558988234832) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3178861))) (node (node (node (lf 10134560903) (lf 125357211287616) (lf 10134560903) (lf 10134560903)) (node (lf 1080969475564880044) (lf 990895278289027123) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 712729) (lf 8117414157129253093408) (lf 712729) (lf 712729)) (lf 113643749955258445950943288)) (node (node (lf 10268893331) (lf 9150449844055423057960) (lf 10268893331) (lf 10268893331)) (node (lf 1126004373065261234) (lf 8117197971152999383048) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 6241787937) (lf 122059079008326) (lf 6241787937) (lf 6241787937)) (lf 8658083961)) (node (node (lf 14832378013) (lf 98415686901772) (lf 14832378013) (lf 14832378013)) (node (lf 1581121) (lf 7305604284502109274124) (lf 1581121) (lf 1581121)) (node (lf 136904835916005) (lf 891820483728162884) (lf 136904835916005) (lf 136904835916005)) (lf 3424567)) (node (node (lf 128104447402121) (lf 1153006175592538138) (lf 128104447402121) (lf 128104447402121)) (node (lf 127556839325832) (lf 6936696432321592819738) (lf 127556839325832) (lf 127556839325832)) (node (lf 140203773452463) (lf 8781713156148537688168) (lf 140203773452463) (lf 140203773452463)) (lf 3252619))) (node (node (node (lf 756688309476966532) (lf 16913399932) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 12685090997) (lf 108863664291910) (lf 12685090997) (lf 12685090997)) (node (lf 16846135515) (lf 990879885126402080) (lf 16846135515) (lf 16846135515)) (lf 17114816699)) (node (node (lf 10268893321) (lf 9298023798844391161900) (lf 10268893321) (lf 10268893321)) (node (lf 35738221977645) (lf 7305631303900850290696) (lf 35738221977645) (lf 35738221977645)) (node (lf 59930162520133) (lf 127558247841886) (lf 59930162520133) (lf 59930162520133)) (lf 1157563659344281792)) (node (node (lf 14966595743) (lf 891811141637423112) (lf 14966595743) (lf 14966595743)) (node (lf 106115557105825) (lf 96766418878476) (lf 106115557105825) (lf 106115557105825)) (node (lf 1925227) (lf 9445723865418042146884) (lf 1925227) (lf 1925227)) (lf 3260741)) (node (node (lf 1417261) (lf 135800424103968) (lf 1417261) (lf 1417261)) (node (lf 14832738501) (lf 792718202181648410) (lf 14832738501) (lf 14832738501)) (lf 1153054011731837160) (lf 1638595)))) (node (node (node (node (lf 286739) (lf 13423149096) (lf 286739) (lf 286739)) (node (lf 1062952877965025420) (lf 14764703795) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 14698569875) (lf 999883785980477466) (lf 14698569875) (lf 14698569875)) (lf 1859795)) (node (node (lf 1425566) (lf 6346436651858344083484) (lf 1425566) (lf 1425566)) (node (lf 2023591) (lf 127555362160720) (lf 2023591) (lf 2023591)) (node (lf 995415378645057692) (lf 107763951239216) (lf 995415378645057692) (lf 995415378645057692)) (lf 141304224522429)) (node (node (lf 981871590655615122) (lf 9298023803242437673012) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 139100906021021) (lf 846751502105542664) (lf 139100906021021) (lf 139100906021021)) (node (lf 61029942616135) (lf 990888681219424304) (lf 61029942616135) (lf 61029942616135)) (lf 3293467)) (node (node (lf 105563922071704) (lf 891811141905858572) (lf 105563922071704) (lf 105563922071704)) (node (lf 11953940565910645915652) (lf 7305793435686459179020) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 139104396091627) (lf 8707908146763358076998) (lf 139104396091627) (lf 139104396091627)) (lf 3277149))) (node (node (node (lf 4630618117) (lf 136351522422836) (lf 4630618117) (lf 4630618117)) (node (lf 1369129474381414440) (lf 846775148047990832) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 6376054855) (lf 120957017227296) (lf 6376054855) (lf 6376054855)) (lf 16443547861)) (node (node (lf 12147957893) (lf 1144046257217454108) (lf 12147957893) (lf 12147957893)) (node (lf 16711622825) (lf 1112511168515915868) (lf 16711622825) (lf 16711622825)) (node (lf 6376104017) (lf 130854501072956) (lf 6376104017) (lf 6376104017)) (lf 141304358985951)) (node (node (lf 10805813403) (lf 1080981572540874836) (lf 10805813403) (lf 10805813403)) (node (lf 4228341807) (lf 8191345235418162102280) (lf 4228341807) (lf 4228341807)) (node (lf 9076870068535266164902) (lf 8191246184813662093372) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3408175)) (node (node (lf 15503515783) (lf 806241100657721370) (lf 15503515783) (lf 15503515783)) (node (lf 1035945575462789314) (lf 1152998479011381260) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 69826438291503) (lf 1071986461069115472) (lf 69826438291503) (lf 69826438291503)) (lf 3309933))) (node (node (node (lf 1368199) (lf 139650862661696) (lf 1368199) (lf 1368199)) (node (lf 434227) (lf 891820490371940420) (lf 434227) (lf 434227)) (node (lf 8120868889) (lf 8117450185926272122912) (lf 8120868889) (lf 8120868889)) (lf 1153058410315284664)) (node (node (lf 10671546515) (lf 1080989266169593896) (lf 10671546515) (lf 10671546515)) (node (lf 1126004372998078618) (lf 8781280757807751200776) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1056801) (lf 140750776959046) (lf 1056801) (lf 1056801)) (lf 70926889590849)) (node (node (lf 12684861581) (lf 135802302988339) (lf 12684861581) (lf 12684861581)) (node (lf 70922862567473) (lf 8781343810401557757964) (lf 70922862567473) (lf 70922862567473)) (node (lf 136904835915977) (lf 8707755023276515573828) (lf 136904835915977) (lf 136904835915977)) (lf 3195197)) (node (node (lf 128105521160329) (lf 16577200160) (lf 128105521160329) (lf 128105521160329)) (node (lf 876623) (lf 8117288053041151606810) (lf 876623) (lf 876623)) (lf 1144046262788341934) (lf 3187075))) (node (node (node (lf 900812294652502150) (lf 139654889193596) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 516147) (lf 1112510067527876678) (lf 516147) (lf 516147)) (node (lf 14967070875) (lf 1071944679627030560) (lf 14967070875) (lf 14967070875)) (lf 70926889492573)) (node (node (lf 12416393353) (lf 131954818514988) (lf 12416393353) (lf 12416393353)) (node (lf 68723839311917) (lf 8560009900915381501960) (lf 68723839311917) (lf 68723839311917)) (node (lf 13134604257418583777378) (lf 129757942218856) (lf 13134604257418583777378) (lf 13134604257418583777378)) (lf 3318163)) (node (node (lf 14966579355) (lf 135798813491208) (lf 14966579355) (lf 14966579355)) (node (lf 141300197695665) (lf 9395896332) (lf 141300197695665) (lf 141300197695665)) (node (lf 8255299691) (lf 9445804930211334963268) (lf 8255299691) (lf 8255299691)) (lf 3211591)) (node (node (lf 4094009357) (lf 999887084515123232) (lf 4094009357) (lf 4094009357)) (node (lf 14832738445) (lf 8117414153830718210074) (lf 14832738445) (lf 14832738445)) (lf 1153054011597586608) (lf 16644595832)))) (node (node (node (node (lf 1106053) (lf 95669054717996) (lf 1106053) (lf 1106053)) (node (lf 11142328850567662002214) (lf 16577708126) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 51132995625029) (lf 1153006175592775706) (lf 51132995625029) (lf 51132995625029)) (lf 8121131109)) (node (node (lf 1269907) (lf 7084324429206577840156) (lf 1269907) (lf 1269907)) (node (lf 3825639465) (lf 129750358917200) (lf 3825639465) (lf 3825639465)) (node (lf 1135028616360984732) (lf 122057602613296) (lf 1135028616360984732) (lf 1135028616360984732)) (lf 139104127525053)) (node (node (lf 1286173) (lf 1135017069743407162) (lf 1286173) (lf 1286173)) (node (lf 139101174472861) (lf 8781532959386884407304) (lf 139101174472861) (lf 139101174472861)) (node (lf 108203214782563847118569510) (lf 8191345257408394657840) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3440927)) (node (node (lf 1368103) (lf 999897532962947084) (lf 1368103) (lf 1368103)) (node (lf 8412670172896167502018) (lf 891789697402585100) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 139104396091621) (lf 999920069864292432) (lf 139104396091621) (lf 139104396091621)) (lf 3457381))) (node (node (node (lf 1155205) (lf 126456320278586) (lf 1155205) (lf 1155205)) (node (lf 106114751783081) (lf 96762392371248) (lf 106114751783081) (lf 106114751783081)) (node (lf 1108007568553951382) (lf 130852622024736) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 1040503)) (node (node (lf 954848893111255172) (lf 7084324435803647606824) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 4094124059) (lf 1071978764487606323) (lf 4094124059) (lf 4094124059)) (node (lf 778273) (lf 120959433146436) (lf 778273) (lf 778273)) (lf 9445881521099734106334)) (node (node (lf 10537361549) (lf 1080990368768245846) (lf 10537361549) (lf 10537361549)) (node (lf 12953575583) (lf 8707863076682223829000) (lf 12953575583) (lf 12953575583)) (node (lf 57731273498665) (lf 9445624781828193304636) (lf 57731273498665) (lf 57731273498665)) (lf 3244337)) (node (node (lf 31339370061833) (lf 84667764465690) (lf 31339370061833) (lf 31339370061833)) (node (lf 1035945575395639430) (lf 8781641047976964751372) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13503584176538181550126) (lf 8707863122861712195676) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3285391))) (node (node (node (lf 1122313) (lf 16644636792) (lf 1122313) (lf 1122313)) (node (lf 1482931) (lf 990899678147739716) (lf 1482931) (lf 1482931)) (node (lf 6241869851) (lf 9445615759235775758368) (lf 6241869851) (lf 6241869851)) (lf 8389615675)) (node (node (lf 14429642887) (lf 9372080988917983051816) (lf 14429642887) (lf 14429642887)) (node (lf 35738222026781) (lf 7305604282303086018568) (lf 35738222026781) (lf 35738222026781)) (node (lf 15772459235) (lf 15838576720) (lf 15772459235) (lf 15772459235)) (lf 141304359002353)) (node (node (lf 8117414157133615939724) (lf 1112466082901360648) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 96718788228421268288241696) (lf 7231844329804901122060) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 128108474212521) (lf 999906875724660804) (lf 128108474212521) (lf 128108474212521)) (lf 3375425)) (node (node (lf 1044936279962468488) (lf 1112492472791433248) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1486246157188972610) (lf 108861986488346) (lf 1486246157188972610) (lf 1486246157188972610)) (lf 132507192107185) (lf 3416479))) (node (node (node (lf 147337511018500) (lf 7895981166252251250712) (lf 147337511018500) (lf 147337511018500)) (node (lf 1515699) (lf 1071965574978715718) (lf 1515699) (lf 1515699)) (node (lf 1810525) (lf 8707854082677108604960) (lf 1810525) (lf 1810525)) (lf 114852675792889672658419804)) (node (node (lf 32437673631771) (lf 9150539918246993887276) (lf 32437673631771) (lf 32437673631771)) (node (lf 68723570745373) (lf 96766150443016) (lf 68723570745373) (lf 68723570745373)) (node (lf 130307497681093) (lf 140753327095916) (lf 130307497681093) (lf 130307497681093)) (lf 3211529)) (node (node (lf 1318945) (lf 1112516660436992008) (lf 1318945) (lf 1318945)) (node (lf 9445602264933595545760) (lf 129751768203276) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16846266603) (lf 1062958370958999622) (lf 16846266603) (lf 16846266603)) (lf 3162443)) (node (node (lf 59927477755949) (lf 12013928496) (lf 59927477755949) (lf 59927477755949)) (node (lf 6376005711) (lf 8117450182627737239578) (lf 6376005711) (lf 6376005711)) (lf 111830139851395718072385586) (lf 138554572243011)))) (node (node (node (node (lf 1204359) (lf 125355869110316) (lf 1204359) (lf 1204359)) (node (lf 16040452263) (lf 16577790056) (lf 16040452263) (lf 16040452263)) (node (lf 14295916741) (lf 8781650062872800903194) (lf 14295916741) (lf 14295916741)) (lf 7852433461)) (node (node (lf 10537345171) (lf 7084387479601361141788) (lf 10537345171) (lf 10537345171)) (node (lf 12953526453) (lf 135805658841168) (lf 12953526453) (lf 12953526453)) (node (lf 140202699612319) (lf 140749300564016) (lf 140202699612319) (lf 140202699612319)) (lf 9445872513899808129212)) (node (node (lf 33537051025421) (lf 1144046259633373248) (lf 33537051025421) (lf 33537051025421)) (node (lf 9298023808194401697948) (lf 8707754990291166740488) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 131407277777095) (lf 8781695110963702595632) (lf 131407277777095) (lf 131407277777095)) (lf 3408169)) (node (node (lf 11342766243) (lf 1153019920293822476) (lf 11342766243) (lf 11342766243)) (node (lf 8412670172895966150788) (lf 8707754992490189996044) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 139104127590573) (lf 1153042459476590672) (lf 139104127590573) (lf 139104127590573)) (lf 3539303))) (node (node (node (lf 1543577607) (lf 139650460008506) (lf 1543577607) (lf 1543577607)) (node (lf 132504104607917) (lf 999895880608145456) (lf 132504104607917) (lf 132504104607917)) (node (lf 712789) (lf 8117360113933724549152) (lf 712789) (lf 712789)) (lf 2023655)) (node (node (lf 954862087519273092) (lf 9150359772062875484200) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 8254873627) (lf 76974940848136) (lf 8254873627) (lf 8254873627)) (node (lf 761937) (lf 130855037943876) (lf 761937) (lf 761937)) (lf 9408965512754617893054)) (node (node (lf 121506572230797) (lf 1117024664419237990) (lf 121506572230797) (lf 121506572230797)) (node (lf 17114325179) (lf 9445795890026731372552) (lf 17114325179) (lf 17114325179)) (node (lf 1621353597059760168) (lf 1062952873400860732) (lf 1621353597059760168) (lf 1621353597059760168)) (lf 3391797)) (node (node (lf 10920940896786848227366) (lf 990876586591281178) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 128106595131529) (lf 8707908114877520871436) (lf 128106595131529) (lf 128106595131529)) (node (lf 132507192058031) (lf 8781695136252470034526) (lf 132507192058031) (lf 132507192058031)) (lf 3391859))) (node (node (node (lf 1188972293469052934) (lf 136354743648356) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 1482805) (lf 1071964475467087940) (lf 1482805) (lf 1482805)) (node (lf 8255135771) (lf 8560181050895361425440) (lf 8255135771) (lf 8255135771)) (lf 16980599003)) (node (node (lf 31338296188937) (lf 7084387488397454164012) (lf 31338296188937) (lf 31338296188937)) (node (lf 68723570860085) (lf 8781343808202534502408) (lf 68723570860085) (lf 68723570860085)) (node (lf 15772442787) (lf 127558113624156) (lf 15772442787) (lf 15772442787)) (lf 9482770506747171700928)) (node (node (lf 10805829787) (lf 16577003528) (lf 10805829787) (lf 10805829787)) (node (lf 141300197744817) (lf 8191075021639542636556) (lf 141300197744817) (lf 141300197744817)) (node (lf 9150666052579048063144) (lf 1153029265336959044) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3547567)) (node (node (lf 1342130966160048162) (lf 1112497970349654048) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 1794243) (lf 127553684439066) (lf 1794243) (lf 1794243)) (lf 141303419347177) (lf 13087473688))) (node (node (node (lf 112160656171140) (lf 1117002668952191000) (lf 112160656171140) (lf 112160656171140)) (node (lf 2023609) (lf 120952453726259) (lf 2023609) (lf 2023609)) (node (lf 12839492372788973043740) (lf 8707863089876363362336) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 139105067180253)) (node (node (lf 10404369013426501156891) (lf 1080990365949673516) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 95509714816837451367415836) (lf 9127460872) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 134706081079493) (lf 882802289357127728) (lf 134706081079493) (lf 134706081079493)) (lf 3195149)) (node (node (lf 10625612834976808796184) (lf 1153019920025387016) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 581699) (lf 7305703363693911605260) (lf 581699) (lf 581699)) (node (lf 1941613) (lf 8560280150977884684358) (lf 1941613) (lf 1941613)) (lf 3293515)) (node (node (lf 130304812916909) (lf 13154803780) (lf 130304812916909) (lf 130304812916909)) (node (lf 7449862223) (lf 9445615755937240875034) (lf 7449862223) (lf 7449862223)) (lf 2007251) (lf 116558702215196))))) (node (node (node (node (node (lf 548869) (lf 98967321215016) (lf 548869) (lf 548869)) (node (lf 129754184654988) (lf 1466448) (lf 129754184654988) (lf 129754184654988)) (node (lf 14698586323) (lf 8707755000186771390490) (lf 14698586323) (lf 14698586323)) (lf 2056419)) (node (node (lf 11678236806) (lf 1080990364607496216) (lf 11678236806) (lf 11678236806)) (node (lf 1564823) (lf 122053777408080) (lf 1564823) (lf 1564823)) (node (lf 139103053717661) (lf 9445777888822361391136) (lf 139103053717661) (lf 139103053717661)) (lf 141304224719037)) (node (node (lf 120407194837147) (lf 131954818531374) (lf 120407194837147) (lf 120407194837147)) (node (lf 139100906021045) (lf 130851011411976) (lf 139100906021045) (lf 139100906021045)) (node (lf 1099008066820260036) (lf 8191246178216592326704) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3162395)) (node (node (lf 864779649745649816) (lf 16577036300) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 1613893) (lf 846753701128798220) (lf 1613893) (lf 1613893)) (node (lf 13429788191944845590572) (lf 8707863110767084290118) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3293521))) (node (node (node (lf 1089541) (lf 13423247412) (lf 1089541) (lf 1089541)) (node (lf 11215908654132681343016) (lf 16577839214) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1098999269653364932) (lf 107762877497376) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 16980549861)) (node (node (lf 10537345157) (lf 1080969474154692636) (lf 10537345157) (lf 10537345157)) (node (lf 12953526425) (lf 999920069864292403) (lf 12953526425) (lf 12953526425)) (node (lf 139652943757470) (lf 122058407919676) (lf 139652943757470) (lf 139652943757470)) (lf 115457138711704186634616894)) (node (node (lf 51131384602653) (lf 131956832010342) (lf 51131384602653) (lf 51131384602653)) (node (lf 4362592303) (lf 1062924286098538504) (lf 4362592303) (lf 4362592303)) (node (lf 9076870068535266394310) (lf 8781532987974186729532) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3260715)) (node (node (lf 15503515811) (lf 12013748250) (lf 15503515811) (lf 15503515811)) (node (lf 12027736550504384708614) (lf 1044912086343876620) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 9298226494919463764140) (lf 1062977062656868432) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3195245))) (node (node (node (lf 11208302727) (lf 16107700288) (lf 11208302727) (lf 11208302727)) (node (lf 1080969475564880040) (lf 990895284127760444) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 8120885273) (lf 8560136014899087638560) (lf 8120885273) (lf 8120885273)) (lf 141303956185273)) (node (node (lf 10671562903) (lf 9298023796645367906344) (lf 10671562903) (lf 10671562903)) (node (lf 9224227824150620029082) (lf 8190984947447971807240) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8657805345) (lf 127556637229126) (lf 8657805345) (lf 8657805345)) (lf 70927023808577)) (node (node (lf 103914654638221) (lf 135800021213210) (lf 103914654638221) (lf 103914654638221)) (node (lf 35738356260913) (lf 693631313797922828) (lf 35738356260913) (lf 35738356260913)) (node (lf 128108608659657) (lf 8117459212916736180292) (lf 128108608659657) (lf 128108608659657)) (lf 3522871)) (node (node (lf 101716705222793) (lf 10737836064) (lf 101716705222793) (lf 101716705222793)) (node (lf 127556839309448) (lf 7231844337501482516506) (lf 127556839309448) (lf 127556839309448)) (node (lf 1144046262788374758) (lf 9445804952201567518828) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 3424633))) (node (node (node (lf 900803497552822404) (lf 17047617662) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1098981675520925874) (lf 108859637760070) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 14832853147) (lf 999887084515360800) (lf 14832853147) (lf 14832853147)) (lf 16846250171)) (node (node (lf 88520954929289) (lf 9371810775139363586092) (lf 88520954929289) (lf 88520954929289)) (node (lf 35738221977629) (lf 720650712538939400) (lf 35738221977629) (lf 35738221977629)) (node (lf 64328745951333) (lf 129757271130206) (lf 64328745951333) (lf 64328745951333)) (lf 3162371)) (node (node (lf 122608365609119) (lf 1112497968739041288) (lf 122608365609119) (lf 122608365609119)) (node (lf 141300197728433) (lf 103363488743436) (lf 141300197728433) (lf 141300197728433)) (node (lf 7449976939) (lf 8707863109667572662340) (lf 7449976939) (lf 7449976939)) (lf 3293509)) (node (node (lf 4094042157) (lf 990879885126164512) (lf 4094042157) (lf 4094042157)) (node (lf 15906480325) (lf 8191147086930162090010) (lf 15906480325) (lf 15906480325)) (lf 1085498367919587504) (lf 14228676692)))) (node (node (node (node (lf 548883) (lf 125355600674856) (lf 548883) (lf 548883)) (node (lf 1433647) (lf 14765416540) (lf 1433647) (lf 1433647)) (node (lf 8043744303020015894674) (lf 1044919782925271066) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 1859763)) (node (node (lf 11678236806) (lf 1080956280014962716) (lf 11678236806) (lf 11678236806)) (node (lf 2023575) (lf 135805256138832) (lf 2023575) (lf 2023575)) (node (lf 1135028616763703452) (lf 108863462883376) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 139104664527069)) (node (node (lf 981886983952629915) (lf 1080969476167958586) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 106115557138605) (lf 8781496930589865377800) (lf 106115557138605) (lf 106115557138605)) (node (lf 61029808365639) (lf 999895880608383024) (lf 61029808365639) (lf 61029808365639)) (lf 3326235)) (node (node (lf 1335331) (lf 98415686582284) (lf 1335331) (lf 1335331)) (node (lf 117111747322053) (lf 882782498147827724) (lf 117111747322053) (lf 117111747322053)) (node (lf 139104127639781) (lf 8781713137456840015942) (lf 139104127639781) (lf 139104127639781)) (lf 3318163))) (node (node (node (lf 9463472261) (lf 105565599039546) (lf 9463472261) (lf 9463472261)) (node (lf 97318524526761) (lf 882803945067020336) (lf 97318524526761) (lf 97318524526761)) (node (lf 122609976631495) (lf 122056528871456) (lf 122609976631495) (lf 122609976631495)) (lf 16443547829)) (node (node (lf 14295670937) (lf 6346436652957855711262) (lf 14295670937) (lf 14295670937)) (node (lf 16711622809) (lf 1071977664975962163) (lf 16711622809) (lf 16711622809)) (node (lf 6376103969) (lf 140750105870396) (lf 6376103969) (lf 6376103969)) (lf 141304358887647)) (node (node (lf 88521223397517) (lf 9150548947436481200212) (lf 88521223397517) (lf 88521223397517)) (node (lf 8523341855) (lf 8707854069482969071624) (lf 8523341855) (lf 8523341855)) (node (lf 9076870067985174806694) (lf 8560181066288524214332) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3440943)) (node (node (lf 1384489) (lf 846761396367941658) (lf 1384489) (lf 1384489)) (node (lf 963880284776317062) (lf 8191345237617185357836) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 13503584176538450182222) (lf 1153051255569743952) (lf 13503584176538450182222) (lf 13503584176538450182222)) (lf 3342701))) (node (node (node (lf 1630343) (lf 14362935382) (lf 1630343) (lf 1630343)) (node (lf 483379) (lf 107764152664132) (lf 483379) (lf 483379)) (node (lf 991257) (lf 8191237162221244547104) (lf 991257) (lf 991257)) (lf 1121531563521933496)) (node (node (lf 14429642899) (lf 1080990365681238056) (lf 14429642899) (lf 14429642899)) (node (lf 1548349) (lf 9445363544462503018504) (lf 1548349) (lf 1548349)) (node (lf 8657707041) (lf 14764703824) (lf 8657707041) (lf 8657707041)) (lf 8658067521)) (node (node (lf 14832345229) (lf 135804450734131) (lf 14832345229) (lf 14832345229)) (node (lf 70922862567457) (lf 9445426597056309575692) (lf 70922862567457) (lf 70922862567457)) (node (lf 136904835915945) (lf 8781541999571487998020) (lf 136904835915945) (lf 136904835915945)) (lf 3277117)) (node (node (lf 828759099802173576) (lf 792721498770374688) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 745539) (lf 8560009910810986151962) (lf 745539) (lf 745539)) (lf 1144045712696983726) (lf 3219847))) (node (node (node (lf 900812294652502148) (lf 6346382606463792283672) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 417831) (lf 999907980940656710) (lf 417831) (lf 417831)) (node (lf 14698569883) (lf 1153009474127659040) (lf 14698569883) (lf 14698569883)) (lf 70926889492541)) (node (node (lf 101715631349897) (lf 1117002670294368300) (lf 101715631349897) (lf 101715631349897)) (node (lf 33538661785629) (lf 8707583853505326350344) (lf 33538661785629) (lf 33538661785629)) (node (lf 13134604255219359170628) (lf 130857453863016) (lf 13134604255219359170628) (lf 13134604255219359170628)) (lf 3547567)) (node (node (lf 14966579351) (lf 990890333439754248) (lf 14966579351) (lf 14966579351)) (node (lf 141300197695649) (lf 120955675049996) (lf 141300197695649) (lf 141300197695649)) (node (lf 909419) (lf 990900775847329862) (lf 909419) (lf 909419)) (lf 3227975)) (node (node (lf 7315365933) (lf 1044923081459916832) (lf 7315365933) (lf 7315365933)) (node (lf 15906480269) (lf 8191201130125690634266) (lf 15906480269) (lf 15906480269)) (lf 974965) (lf 878296495806578716)))) (node (node (node (node (lf 1204357) (lf 102266124582956) (lf 1204357) (lf 1204357)) (node (lf 11879702695) (lf 15570108467) (lf 11879702695) (lf 11879702695)) (node (lf 6241820741) (lf 8191345245313766752282) (lf 6241820741) (lf 6241820741)) (lf 8389566565)) (node (node (lf 1728659) (lf 9297933718055750565916) (lf 1728659) (lf 1728659)) (node (lf 4362543145) (lf 135805524607056) (lf 4362543145) (lf 4362543145)) (node (lf 1826911) (lf 127555160834096) (lf 1826911) (lf 1826911)) (lf 9445872513900345131228)) (node (node (lf 18143888236557) (lf 1080980471687053376) (lf 18143888236557) (lf 18143888236557)) (node (lf 103915996946589) (lf 891787498379329544) (lf 103915996946589) (lf 103915996946589)) (node (lf 108203214782563297027211302) (lf 8560289146082511536176) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3211553)) (node (node (lf 3154452519) (lf 999876091076919308) (lf 3154452519) (lf 3154452519)) (node (lf 7822338331541218279556) (lf 8117459182130410602508) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 132507057823917) (lf 1044956066809086032) (lf 132507057823917) (lf 132507057823917)) (lf 3359079))) (node (node (node (lf 13221601413) (lf 16107651130) (lf 13221601413) (lf 13221601413)) (node (lf 132503030849705) (lf 98418102501424) (lf 132503030849705) (lf 132503030849705)) (node (lf 1108003719927611542) (lf 140748226822176) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 974951)) (node (node (lf 954862087519273106) (lf 8412490009113151242280) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 8254890043) (lf 1153043562411065438) (lf 8254890043) (lf 8254890043)) (node (lf 8657821777) (lf 122058944790596) (lf 8657821777) (lf 8657821777)) (lf 9445881521099734106302)) (node (node (lf 12684861595) (lf 1117024663345496150) (lf 12684861595) (lf 12684861595)) (node (lf 17114341567) (lf 8781650052977196253192) (lf 17114341567) (lf 17114341567)) (node (lf 66527500754985) (lf 990895278289190972) (lf 66527500754985) (lf 66527500754985)) (lf 3260721)) (node (node (lf 57727649128457) (lf 98416626106394) (lf 57727649128457) (lf 57727649128457)) (node (lf 128106595147973) (lf 9445723834631716569100) (lf 128106595147973) (lf 128106595147973)) (node (lf 140203907735787) (lf 8781650099156684619868) (lf 140203907735787) (lf 140203907735787)) (lf 3309935))) (node (node (node (lf 9740061028098481635332) (lf 17047289982) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1532083) (lf 999906881429028932) (lf 1532083) (lf 1532083)) (node (lf 6376087635) (lf 891800692518862880) (lf 6376087635) (lf 6376087635)) (lf 8523833435)) (node (node (lf 7895918115861830975622) (lf 6862999537914772619308) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 68723839311931) (lf 693629114774667272) (lf 68723839311931) (lf 68723839311931)) (node (lf 15369789603) (lf 15972810832) (lf 15369789603) (lf 15369789603)) (lf 141304224751809)) (node (node (lf 1302559) (lf 806229004821676040) (lf 1302559) (lf 1302559)) (node (lf 106115691421873) (lf 7305631306099873546252) (lf 106115691421873) (lf 106115691421873)) (node (lf 136905372803273) (lf 1044942872669454404) (lf 136905372803273) (lf 136905372803273)) (lf 3408193)) (node (node (lf 8560118009301034123400) (lf 882803943993278496) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1679555) (lf 10335420442) (lf 1679555) (lf 1679555)) (lf 141303419363561) (lf 3359103))) (node (node (node (lf 147337511141389) (lf 1080958478769815576) (lf 147337511141389) (lf 147337511141389)) (node (lf 1564857) (lf 1112519963132674118) (lf 1564857) (lf 1564857)) (node (lf 8389369947) (lf 8781641058972081029152) (lf 8389369947) (lf 8389369947)) (lf 114852675792889672658288700)) (node (node (lf 50031738724379) (lf 1080981569856520236) (lf 50031738724379) (lf 50031738724379)) (node (lf 95507501207548606221221916) (lf 103363220307976) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 134706081112293) (lf 140753461313646) (lf 134706081112293) (lf 134706081112293)) (lf 3227913)) (node (node (lf 35736342749213) (lf 1112518859460280328) (lf 35736342749213) (lf 35736342749213)) (node (lf 9445602264933595480224) (lf 130851279847436) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 16040943843) (lf 1071965570347958342) (lf 16040943843) (lf 16040943843)) (lf 3195211)) (node (node (lf 59926672416781) (lf 16577331248) (lf 59926672416781) (lf 59926672416781)) (node (lf 7449747535) (lf 8191237158922709663770) (lf 7449747535) (lf 7449747535)) (lf 2023669) (lf 13423018008)))) (node (node (node (node (lf 1335431) (lf 16107536428) (lf 1335431) (lf 1335431)) (node (lf 16040583343) (lf 15839158380) (lf 16040583343) (lf 16040583343)) (node (lf 134705007206597) (lf 8781713113267584204826) (lf 134705007206597) (lf 134705007206597)) (lf 16980582645)) (node (node (lf 12147957907) (lf 900822190524940316) (lf 12147957907) (lf 12147957907)) (node (lf 12416622761) (lf 140746078945331) (lf 12416622761) (lf 12416622761)) (node (lf 140202699579551) (lf 107764756545596) (lf 140202699579551) (lf 140202699579551)) (lf 9335178535360133824700)) (node (node (lf 51129237069837) (lf 1117010368754810966) (lf 51129237069837) (lf 51129237069837)) (node (lf 9298023808194401632412) (lf 8781541966586139164680) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 131407277777063) (lf 7305793462074738245692) (lf 131407277777063) (lf 131407277777063)) (lf 3522857)) (node (node (lf 11745435815) (lf 720660606197432346) (lf 11745435815) (lf 11745435815)) (node (lf 1630279) (lf 8781541968785162420236) (lf 1630279) (lf 1630279)) (node (lf 9298240007368016167116) (lf 1044957166320730192) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3178857))) (node (node (node (lf 2617319431) (lf 13423345728) (lf 2617319431) (lf 2617319431)) (node (lf 864788446912544936) (lf 1112497972228702268) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 8120885333) (lf 8781442900588476366880) (lf 8120885333) (lf 8120885333)) (lf 2023639)) (node (node (lf 1677910023) (lf 7084360464600666636328) (lf 1677910023) (lf 1677910023)) (node (lf 94905178124558541550665754) (lf 6936606350433440595976) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1056861) (lf 140750642741316) (lf 1056861) (lf 1056861)) (lf 2105473)) (node (node (lf 121508719730843) (lf 1135043461646352504) (lf 121508719730843) (lf 121508719730843)) (node (lf 12819226783) (lf 9445804897225986129928) (lf 12819226783) (lf 12819226783)) (node (lf 1621361843598311464) (lf 1071960072789819452) (lf 1621361843598311464) (lf 1621361843598311464)) (lf 3424565)) (node (node (lf 10920940896786378440712) (lf 990876588403556378) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 127556839325892) (lf 8781713105571002810380) (lf 127556839325892) (lf 127556839325892)) (node (lf 140203907735727) (lf 9445777922907221852254) (lf 140203907735727) (lf 140203907735727)) (lf 3473779))) (node (node (node (lf 1188972293469052932) (lf 138553766936676) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 1387141674337476658) (lf 1112519962998456388) (lf 1387141674337476658) (lf 1387141674337476658)) (node (lf 104576584825608357357961242) (lf 8707755003485306273824) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 16980598971)) (node (node (lf 2214797321) (lf 1080966176693501996) (lf 2214797321) (lf 2214797321)) (node (lf 33539064438813) (lf 87970057289736) (lf 33539064438813) (lf 33539064438813)) (node (lf 8634112179769926238370) (lf 129757136912476) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 1157564759124410560)) (node (node (lf 122606352326811) (lf 806241099449761800) (lf 122606352326811) (lf 122606352326811)) (node (lf 141300197744801) (lf 8560009903114404757516) (lf 141300197744801) (lf 141300197744801)) (node (lf 9150634525732254580904) (lf 8191345268403510935620) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3178821)) (node (node (lf 1342130966965370924) (lf 87966299349024) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 1925315) (lf 129752707727386) (lf 1925315) (lf 1925315)) (lf 132507057856689) (lf 10469531676))) (node (node (node (lf 112161729912964) (lf 7896161310237346398232) (lf 112161729912964) (lf 112161729912964)) (node (lf 1564851) (lf 120958292295760) (lf 1564851) (lf 1564851)) (node (lf 139103053766869) (lf 8781650066171335786528) (lf 139103053766869) (lf 139103053766869)) (lf 139105067180221)) (node (node (lf 10404369013426366930962) (lf 1117024660526923820) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 95509714830349899516968988) (lf 120955406614536) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 9003074085041039229124) (lf 8117450194722365145136) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3244301)) (node (node (lf 88521357631641) (lf 806229005090111500) (lf 88521357631641) (lf 88521357631641)) (node (lf 1614019) (lf 8191147079233580695564) (lf 1614019) (lf 1614019)) (node (lf 68726792478821) (lf 8707854103567829532742) (lf 68726792478821) (lf 68726792478821)) (lf 3342667)) (node (node (lf 130304007577741) (lf 16577495108) (lf 130304007577741) (lf 130304007577741)) (node (lf 22549241934) (lf 891797393983979546) (lf 22549241934) (lf 22549241934)) (lf 2007219) (lf 125354795368476))))))
set_option maxRecDepth 524288 in
private def p29433 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3aac7534eaf98be3a645ab4eab897a3aaa756c16502da2f22755c3e507e60fdc1ec8d810d5e12940b28ea989963162753c3a905860fcc1fb83d91a9e1abc252816509963122385c7b50e152e4e02780888e2b08ac16b81de818703f407f80c30e2a056a1d4c3a917253a9603b8ea38df63a7e3e68e8d8e0e314e15a80fc97270b0c1fb83d918a60f941f68b930d5e12940b284cb16a9314e16183d918a60fa474686af094a059425e8c7589963132629c3f707b212f45da84cb0d5e2d6c0b284a48f471abc25246878cf61a1c309474780920ee41d843a985863a1425e83d918a61abc25284a102ca132c750804f00e23a7c613804f07ca31d43d183a90e8d1d563aa83548f470f9402783db0762173c1dc820f04362ba43d18c3c9d3f3a7c1f28c509d430f6c2eb851d0b8d3a7e1f88d2518e5314e02783f7058612f462983e509963a7463b4c5385860fdc2658c531d3b05940444e678f4a1eb43e6878f0e0e1c0c7334e9b9d1201d2161ce85017e0b0a74cc67303f204a474bc585014e01da74ac35f06de0a42749c3d71d23096c12c80249d13029c2c247a383ee38223cece7f011d1d1e04585bd10a502fe1f283f5017e145e25e84cb18e102fe1fa83e907ca0c9c74a8e93009e3494744808b0112086c10e8e91009e0fd425e80bf155a2aa45968e7f00660ee40778066864f12f45d740bf805206dc1f983f507ee0f3425e8db5154e2aac0fb80751c121c0c37e878f0f9e1eb439c87a30dea160c116805b00be138c19380bf007e038422782730a7e1d1c3ce85169d2b0fcc1fa84bd1af53a4e1fa83f7097a36da748c4bd1a29382601481b71c113a2625e8db29a4b14741db83b085870fcc1fa8d49009e02241fa83f31a92013c161808a94b319ac2c242c387ea3a241f683f71ad23a1416184cb189d0b0e10d821d067e295c52c815d1cfe0dbc161868d0296063415786e50b7e1b7a161cbf71ace2e4468081f714ae082469282c31d0f0ad440b4e859d0e3a141f583e71d1a174c4294e8787d60f9c25e84c91ac93a161f583e707ea3a147434e8f8f1e1ce2742c3eb07ce0fcc1ed83d91d0a3a342e986af094a171c1d48d4702ca13146244e8d87ee12f46b14e8b8d5e1b6a744c3f51d0f12f46af4e8587d60f9c1fb83d9094612843578d63098a05946294e8382ca128a6dcce831d0a12c425e8db89d0b3a0c6ce84ab1b493a0e25984c9097e3652740c03907ca10841cb4e7f82c2058c1484e7d8332372273dc78f0f5939e61f480829cef0f8425145b78b6e0f8a73ac0cf0869392e31d833d1c951ae631d86b886170c2c32f86988e23095c3884e7380ea39c638287530f120ffa737c41107111dfe3bf83d48fb31d843c147498e0a1d4c3c4471186760b0a326c6390c9904ae3a487d90e2204aa736c0750dfe016c735c7c50ded37a63e787a68eaf18e46f442618eae0982734c2af1bd10afe12782be8eab1d543ebc7d90fad399e039800301f51d863e787609ccb387c1c54e639bb61bea730c37b1cb700b472d80729cbf101421b4e5d86f601d472dc3891cb31c143a9876895a3047c5684e5789e2184a70cc3410b91165631385948e8306f413987410e351c561398e190e29098612682609cab18ec32c86b48f8f1f243e34e538c4e1a6a728c6590d3116562ca86988eb730940f68b508ddf1bbc3ad4c1998322ec408b8c728f7718e431282a30c951bc637887bb0be9393e269852a8eaf1d5c726c7d50e79392e33286b88f2f1f643cb4e498c160a423cec6ef0f39099e12a82669c8f32640f88b649c8b1e5c3ec871a9c8707c42b485849c83196435b4e3f90f2112443946a188ce043234ec6a10bf21a7271ec2570cbe0b2a71dc63f0196101421a4e398c7218844424e378c4e1a7c30385009c6b095c1614e118c7238d2464c6290d3d142631c8e108a0718f40d384db0a510de628185fb0a110dde1bc827706ed231646486c5118938d615686230c9d38ce13b828503a938c648c893f0d862502717c14508421232716c095021938ae0a48e29806e01f2713c0f11c4b05041b6c03500f90d761b6835d0521388e3b3853d0ddb1bb43d14e219bfe380470fc7a91c3b1f143b14e1b87da00d40a7807c9bab00dc6ea472f842a09cc3978e198f921d121d8c3810761385e01b83e900fd385631f85b707c6102424c8663086a0a1c35c4e138bf21824213452d819603c20ecc1a30a59074e0e9827903b12216156864e910321fc440843d11093846157864e90ff110c224887e9c1f06ac26985289c1b18843244e0b81a6127c1a184350c121ae2704c0750452381e37e87cf0e653816044808b00d2019c069833f05563762701c7cd0e4138061bd84e900560e2a375c0750dfe1bac3b1838a9bff13a42c14dfd8f6a1e326fdc5710326069c0d285c89bf31bb43944df78ae20f8a6fac0e9016537ce23486129be31f3c3914def88da0f8a6f6c04100b537ae2b7821303b937a630f864c9bcf072c0344de580d2019c6f1c2ab03a137863ea87bc8ed71f343b54ddf8ad2160a3a0c7d90e81377639087cd0df523ae28688ea81cf039c1484ddb8f9a1c1a053c7ad0f1e1c0a04ec09d014e00926ecc63d03460a426ebc33d0cca0b1a6eac3e90731374e0d5852e9ba324f429a88d09b9f068c2944dcd819610d26e5c1c903860a421a9c29305a20d4a6e4c4d10a25) (ReplayFast.packedGroup 6 0x1ce438b822b041e315c045808d0086055c2f78b1685931cdc39f8c5f099e0b2239fc1b50cde1cdc164cc0509960fdc2308ed116ae318c6308ead05921abc37d84a10f9a361239bc737115a330239bccc10e7e301411183cb07ee1cdc62f8b9d1b1e0d2c03b8c490df6055c0b687cd1d1a301a39bc1b50cde0f941ed8c0509961cda624ced306ee082440c473787ee3b445ab8c611d5a055c03b87370e0631243c787291db53c461078f0f82ae023a786cf091e17315c25a8d709e130fd42658c5a9e0f31746bb83fd1ae131761fb83f51b1131261e68c4918c637fc3578c5d0bae172a471c5bf0412238a782c1eb0b0939462308ed31ca21292781c1b700b53c0606c80b49dff17ec303869e9dfb361c74c8d7a97430f345d08d911d32360a77dc3cd15822c7474c8b189df31abc2e54ef789020f8a717c3e51c5d3bd632f82c49de70e143094ef181b2015a772c12f1dca01f2777cee91dce1612776c2a706e53bae1e587a50f5a1f343c787070e0603ec00180789dd30f3476c4ee79c061e92772c3d902193b8e07480669dbf2e6408e8c029d77083c1a2822a9d730f346c78b9f1d32360275bc0eb0522184421b4e9f840a02020dac1b51981399e5ff8ec91add3636208847c979305b4764473f9b1a05b439f8bc9023a2d5a6c6c1151b1a2d5c760873e9b1b04540918129023a31647648bc898131ed43a74c0583ea07cc5ce4b21856a0bea28ac7530e090b2608e8076836b14540ab83f5079606d40b2815d1a5a3ae460187a50f9a1c1c59082c917312c861e582b501fa048470d8d7a836b14540ab8ecd07ea0f340da8d2d1a62310c0b6816f0b0a2fa45908b8d8796045c7334b21970a28fc1fb8d3307ea34b42628d2b13ba29ee2678d3493bb1abc23083ed029e123459084a0836b06d4456c3f5198917be06f817c836b14540ab8ecd02da17bc0da88ad13ba046453d49dd93ba29ee2678c088e331ed438c49dd879a0f2c4ee86a98d5216124eec4cf1b2122b62f781b50992318a2f7c4cb0bdd1f6e399822a8e9b083c76d822b0e8b1c843e687308e7f048c08c8b448e6f0f2c354ce9f0f4917be76685151d762b9475687a500861f343908edb01150b2608e8e66836b14540b681b5059217bc08c8127180117be76683cd0bde161476e45ef86961eac3da874f05f6131415a8c00859314540ab83cb1d763ab462c87a502423a7a0dac51502da29ec1fb8ecd02ae2774357817107ea0f341e581b50b0a3aec603834b02320b2439987370f9e1ed4384874d0e3203ec17f817d0122097406c814f006a02ca164cc07045608b410781b71b1a175c2e5857905920ade15a8836836b0fb43578461094218fc0b7816d02ae1e943d387ab0f9a1f3c3da87170e661d3c6c2834b045608b40cb81b5036e2e3435f817d05f60bfc06d824f065a17bc3e487db056a0adc60286a90bae053c45645ef8e8a1cfc13985ef04c53616383863f08c205bc0ab83cb1d5a0ad407e8b8d822a1234590c41b086d29ee7668cc91d8e2daa4eec3f7099631824b3c4e1073914561fb84c907ea14546968a3f1d7e277228ac3f709920fd4762851516362c7c4b38b210d5e27762528861894e11a4044804b086d14564ee83f71d9a0fd41e68515171a361c6c48eb91d8e1e943d38b990f9a1f3c3908733011a083c1158229036e077c6c282d5056a175c601812f100114561fb83f51d9a132476f8223079a364c6c88a7b0d3a16143d3808d10ca1f3c10785ed0b7a16fc399853110c221b411582290332145419586ab0f361f243ed4b8d87ee0fd476684c913ba3b7c5c68089009a012c75b86af094a3b8625384691dab18fc21b483b856a20ea75bca7714ea3a540a08188971b0fdc75b8ed50f9e1abc37a84a5094e0f741ec83e108da18fc5c68b9d180e00a403a87030f1e1ca45cdcedb011e172c01d85d700b606dc6c64b8d879a0f2c2c28ec70f4a1ea43d58b97168a1f343e287b502421c843b1878d08fa104476d808f0b96173c00a804d0bae2e6c7278e01073a2e3276fcecb1daa3b7c7698d871d8e2e6276fcd911d8e2e8276acd8f1d8e2e7a765cebd002a02224eec3f709920fd476289dd1d963b542628b1893bb132c4ee4edd898a35fa4eec3f71d9a13241fa8c6318be3aec62d8c610d5e1e943d487ab0f9a1f143da87210ec61e3425283f518b60fdc63086af1d9e31644ee83cb07ba0f641f0846d1792048423e84111db6023c2e585cf002a01342eb8c5d1c9e38041ce8c489db70f341078ed9856a077a76bc20f01193b5658d8b1f16423b4e23087a29da30fd41fb83cd18c6316c6308eaf0d5e3164767c46109493b360f381eb1a613b2e7628ae49d9302543504ec780523ac275bceb71d8b010c0444ec3824601da760c09508da043275fcd350d5e34ca75cc3cd1b0e3ae46964ebd87da052403e4ebb879a317c6218eb983ea161275bc6fd0f4e0f342c28b1d173a3ad601480749d673a3c3c34eb1879a3a6a753c63f0c7612a2742c3d91c4718fc31d84a09ad70a04307852898ab388c1c542c380e61bec37e87cd0f9e1c1c37a80fb0012016a05fc4cb017e31541f284bd1d4e0b0c0278e9d099231e205fcc551d0a02fa62ac4c91d4e0b0c1fa8d6b1d56132c62a4eab809e3a72753c4bd05860fcc75384c91aa13a9e16183f307ca13246c143a98052016a161c2c30752)) (q (ReplayFast.packedGroup 6 0xf346358c651d322d625abcec9182929ee00681e093bb00140f0474d82322d1a2f7c1b50bde1d323a5c2fb01fa376c3a5474d9c3627741fc83f3079a2e946d28da103ee19bc744874c93bb0fcc23089dd0696238c539cba903e63b0c381878f0e7208ac107808d02ae05b438a8c1091c70d2c1f983cd03ea238c0ab816d14e619bc2c287ab0f5a1ed43c7874f0e063b0c5a38119164129ce5d687151829238e0fa834b04460fec1f983cd011a129410788e30cde16143d387cf0fb5238e1bb88e31b6127761e68c6b18de2d640fa866f0b0a1eb43c7870300ee045408e8bc91795229e1bf83bd1d0117be0da83fb07f20fcc2f78a971b4236b46358ed302ae05b40b78c110e2a27745d4471582320f2c0f98ea31d8517be0da85ef07f20fcc66883fb07e6118466b86af1da612840b7863f13b917be1e681f50bde16143d6878f0e0606d438a874d87f20fcc5d28ec318cd1c560da81f5079a17bc2c287ad0f1e1c0c38a87a50f9a1c1c1f983cb1da6055c0b6874d1d862d1c08c8c5290c30f2c7618b47023203ec17f817d0122097406c80b68e9b2d645e5811d1dd51c561fd83f318da3b0c5d545ef90c219ac0da871507e60fe41f685ef1aaa053c5ab45ef87e60fe46338a7307da29ec1a583fb1b4607d411183cd0bde0f842338c0d0e9a36145928e21029e367c2eb85cb0d6205cc13d8373114d29ce0fa8a7294f7045408c849108ce3032539c3f907e60d2c2f78467181a1d340464861836a218433581f507f60fe41f98cd108c212442458a731756104408a83cb079231b41a58ec30e061c1437d878f0ea61f3439c87690e0e08ac107808d02ae05b460980fb0842000c1c48d5a90c30f9433581f507f20fcc1e48861174a3554633802d0696048c03a87030dfa1e3c3e787390e2e08ac107808d02ae05f42258e5a90c30f940fa83fb07e6088c1e683cb079221845ac8bab171e3b4c51f815702da175c5a38ba7023213a46ff87a50f521f343e287070ec603ec001838a90c30f941ec83fb07e6088c43086af1da628fc250815702da175c21481f507e60f341e583c914f6312c5f98d570696048c7618b8d0e061c1437d85830f1e1d4c3e687390ee61c1c11680fb0a6a00241d34a7b83ea0f341e5802d00ea1c0c37d878f0f9a1eb43838dff18d2303c0918c52947f1abc602486183ea0f2c636834b02463b0c38186fb0f1e1f3439c87070456083c046815702da314c60946f7805a13a437542c981be01720dac2c91a520fdc1fa8d2d1a6206d437b8d2b0cda3afc69a8d33147e29ec0b2886114cd399e0b68ec09a5f1e9c3e78782980b1b8436d82a906e605c410f84a507c2172a5f4c20f0076023a5cdc6e11d76172a53dcd2b098a310a37bc2c91a520fd469683f71a6606d433582230dee29c453d4b858822124a53dcc4307da29ec539ced302de301237bc2c91a522e141fa8d2d07ee34cc7668d31036a19ac11186f7099234d239ac3e517351bde23083cd14ce1abc7698c4302ae05c40b6816f17d230145c683e51a3e37fc69785d714e5017e0db834b01be08b439a87c50dee017602f800100b9399620b8e609cbf1bdc3e287349b0737fc2748e6497370dfc5cd848a98c7107c20c8b9c98bf0dfc01c839c9737107c20c8c0694e71b8436d82a906e51e763e6875e8e7f067c11042c584ae0b12164c1b50cd6088c164879d0e7e1c547858a7187da318a3cec1b507ee0fd45cd8e5f18be1e743358165011a0224026804b1b0619cc5398a711b1e399c6c84d8382ca29ac5368d811b06399e74a821f0d5e1b7c0c582af0521397e6bd86731b0d3616021808a98bf06d45cd8d851dba317a6c2c6731d5135f608a8e2c97370b2411183ed1736318e0a48e9e98c311842484b9b97363c22624c4670921301e5ce83e2980b1184357848b09422e8631f8e5e973b15e42bb861297370b240da866b0e2b11842f7c3ed029e1242164c1b5079a301416487150e7e0fdc1fa85ef1d721e745d08b9d02ca1abc5338ec507c211b477d802900ea1c0c37e878f0f9e1ca437a8c491d322e6c6034c4998023b6c04785cb0076175c7818d7c973b0f3477e4a6782ca1e8a3cec66f0ce235fa39fcd750ce635ba2f7c1b505921c5460283cb0bde0d2c0918ec30e061bec3c787cd0e721c1c115820f1e1a02340ab816d098a314c6004715973a19cc5cb45ef879a3abc62c42c9980a06d416485ef0f3a3c1c5338d750e2a2e52393cee9056a1c9c38580fc8e2b19ac39f83e10e2a35140a28b5788421252533c66b07920fd45cc873f08ce3b7c0a284950822108472d8d488e7f19ac39f479d8cd6118439fc145092117be1648c05036a0f641ed83e50bde3c1c39f8d75172a351438ac66f1af200b45328a690cd60f3403a87030f1e1eb439c87291bfe35cc2eb87150b961724358851f115a09ec025879c915b3a5414886470dc91c561e6820f0e291cfe60281b50cd60fd45cc8d49005a01d438287530ed20f241c487378822051424745ef859230140da85ef1aea2e543378d7907ca35140168a651d0a125c0b28ec50112023458b804d0096083c03a8e950e061bec0c4878f0f9a045439c870714ce298c0ba8475079608ac114834905ae0d1c0d880c317fe04cc73345ef99920fdc0da866f02ca332c7698ccc85933c3460282c9172a315c761812306961c0c37e878f0f9e) (ReplayFast.packedGroup 6 0x11a421b4541869a0d143d287a70f9a1f3c3908733045206dc77489b71376305460782910d5e175c32386e286930b5c102881685ff1f243cd42fb8112005400e8ee5011a083c76583cd1b5a366c60981f5018719cc7774057800606d41fc83f300ae055c0b2815d181a079c5d2811d07963a9202bc1b505f60fe41f98ec500ae045417f80c3158604747648ad685ff0bfc6ca812917490bfe08a82ff174604847608b4685ff045408e81290f59030e08a80c3174a04747648c0c81870d2476982ff01850d2608a8ba9023a3b2460842ff83ce19bc17f43478ea61cea061c115175a04745ab40579d8a06d41f982fb03ce0fe41e6805715862c9459380c31d322c8a061cec5079a3b4c595866f1d2d015e02b81b507e6000c0f383f901860d1c6ca8ba51b4219cc7634347836a0fcc66a81b50006015c06183f305f6079c17f83f303ce0f341e5866f0ce62e8c6ce807714ce1c0c37d846d0f1e1f34605888b0e521872061c3f305f6079c1fc80c3174a2a145448da11d8e01dc335866f0e0636943c78739045608b410781b7011e367c026804b0bae3a5437086b11159030e1f982fb1da633541f981e701860bfe7638b6c81870fcc3378cd880af000c76281b507e60bec0f383cd00ae030c5618b231d322c9a061c1b500060bec1f981e71d8a015c1fc83cd0e2a06d400182fb07e6079c7628057068e0d241a6834502ea0fe41e582ff0a822a4454a8ba91b5e00a4533807708da1bec37e8c110f9a1f3c15a87070dea030c0d88dec8a83000c0da83f3079a0f2c2c287a70f521eac3e787c50f6a1bd43d087630f1a3b1c5d1847d08222eb43578a6707ba0f6423585410d3e189c30f86e30bae2e9c0db8e011bda2e3c013839c8a831b8436f85d70c822e9c0db8e011bda15045c7802712cd0bfe1f9866b0bde19cc5d48daf00521abc03b86e10dfa175c3e782ff1b4d17be1f98ba31b3a00a435780770dc21bf42eb87cf1b2e0bfe37a817a80af0d341fc83f300ae2c947698b2a80af0d1c1a4834507f20fcc17f8ba51b423b1c014807705ae1bec37e87cd0f9e1c1c37a8057181a04cc764405787e60fe45438a83008205d41e5805685ff01041a38349069a05d41fc83f307960f242308ed31d4e36bc5d68aa3153e2a84763802900ee19ac16b87050df61bf439a87530f9a1f3c6ae87690e0e1bd41c4805b082206c424780c30266305217dc3f307f6335a0c3c4050c25015e06181b100ae03640a28186852b081470b426381da019212ec5d71a7505ee0db8dec800706d41f98003194502463de85f4800706d41fc83f3079a0f2c2f7817b000636546d08c670ce6049c0fa834b0b0a1eac3da874f0f1a0bfc17d847d04ba104415a80911819000e2f781b507e6000c6cc8c6b024e0d2c0f3829502ae05b46088263056a0f2c3a54263836a0fcc00185ef052a05b460881e718d60d2c6cc81270cd619c46d782b507e60fec6d6822300be36145938263036e28fc6d3429587e6079c635834b1b32088c14a846d0e120ddc34e8daf0ce2212a384c3f307f61e8c6d6461d8e0e065a14ac3f318220ad4635834b00be0232131c3cd079608b439987cf0e121c8c0cbca7b01fd017e1e6820f04561ccc6f881de800705ec2f781b500be000a048c035026a025405d405f80be0fcc0b680910232049c605409180be05b40ab834b03ea0fcc1e683cb012229cc2c287a70f561f3c3da87170e661d3c3c682fb111611f41a582ff0c3a0bec1f9822b045a05f41078d85032e2c8456b4197852a0cb40cb824d01b6098c39e87d50e8609cc15a89b894e70d2c0fa8223079619ac33786731b3a302c44580fd0e0e1f343988a731b2e28fe2eb8a3e94e708ac116820f036e36145914091869607d41fd83f3079a0f2c6cd8c130ce616143d287a70f561f343e787b50e0e1c5c3a7878d01f60bfc23e80350122097420880b901b205f202fc3f300be045408c81270f5b3b04605405f869607d41e687ad08da29cc1f983fb0f5a11b402f834b03ea0f346cd867314e716143d387ab0f9e1ed4399874f04560bec10782b111c7023c00e811280bf3b141f98673164619bc6ce866b00bd1eb6762834b03ea0fec1f983cd19ae1eb42c287a70f561f3c3da87330e9e0bec44584c711c6278e15a8c1491c70d2c35784a507c20ad456b822b045a083c0db85cb0bae303a445c2b518151eb61f98673199d017e0fa83f3044628fc2eb805f1b2d000e0fa85ef036a0fcc1e683cb18ca19cc2c287a50f4e1eac3e687cf0f6a1c1c37a874f0f1a000c0ab816d179604846294003836a0fcc2f78c650f5a000c17d82b1056a2f2c236886f8226218600e80888f5b04540908ec11795000e0da83f307f631b41a68c6f0d5e17bc632817b079611f420884a508da0fcc5e5834706923b14573804113be278c1fc83cb006a0ad417e80c301fe09740d8809100063bc405c417b8bde06d41fc83f3079a05ec38acd95174a3a646d0417b836a0fcc2f78b8d069629cc0da83f30bde2e34437834b079a0f2c0fa817b02ae05b40aa87150ce616143d287a70f561eb43e687cf0f6a1e3c38387170e9e1e343818d8d10c11c565d18715181505ee0da85ef04460fcc1fd8b8d17920234104821f03ea21bc1a5817b02aa11b43d188e290df048c0938ba282f72254445837302f60a9c4374bc9879a366c74c8baa971b))) (q (q (ReplayFast.packedGroup 6 0x926ebc66d0b093756379876b0745374e00283889b9f1ba43d24dc99b9207726e6c04700c93726395877e9b1b0fa47144d6b828201ea6abc3e10b8d350604887989a7f04b47164d3d8c123b5269dc02d082e0e3269cc219058934de0278d35841e023a698c02d1a57105c1c44d2988aa03f2690c41d0c2531761b885db048d1f5609687d48ddf11b43d145f58dde17d262ac3bd073530163db85b08c6318c41334bed9bb6115407f800f0dd12fae28683a4979b0ac40f04bc9805201ca5e2c3e5007210841ce4b9b8436022a5c6c02d07112e1e2b486e896af0edc3cd4b418a3a1722595c1f71d69038e07180eb05212c8610d808c90ff013c04747d5812a02d23e9c665067a0b123e7c51d07611f360278d24838307040e382908f8b002c0ee474180521d021e4c25707911f0e1bd8c548f83010c70247bf81963ada3dcc3f30f391e561f983fe8def0dec37b47938c6e39f23c8c44f10fd191631b8dc88a2718dc289438986f60e221c6c37b07190e2e1bd838a8c6718cc32246a78c6a1a9a355c6350d550e861be83a0874f0df41d343a586fa0e9212fc24d04bd0e8e1be83a286a70c941a94707825a1c1a3aec2571de91cde39b875387e6317238fc75d0e3d1cae3a9872a8e1f1d4c38747758f9e1dd222fc79108bd1e3e3dc879481231f54048478b8faa1f4a3bec7d50f251d463c7875080271f14009476f8f8a1dba374c7cd0dd11b9e3e686e68beb1f0c2fa477b8f8217d23bcc7bf0be9117e3c5845e87ab1dec1ea47778ef20f523bac77707a91d0e3be83d48dd31dd41ea42738e8609ca009c6e900251b9e3738012961b00cc1cc4ae78c7239a2551c40b1ce92a7e31d8e40952b18f47274a918c76382a543c6391c19221631c888494f718f470741d98c7a07621dac38107690eb61c083ac8d6b18ec35a42cd84ae0b32165c25705951af631d86bc8d6f18ec35b440f8706103a327c6390c9d192e31c864a8c9318e4324439786fe0e5a35dc63b0d7514ae31e852a94e718f46e945278c7a149a538c63d1b9d14a631e852887670e041d943af87020eba26fc38509bd0e561bf8394873b0dfc1ce439b86fe0e6a1ccc37f0731064e12c8192948718fc6e644338c7e10ca21dc63f087510d631f8434887318fc21c4a418c0a35aa2a9c5531c7128fe1bf8dd493731044246473b88ca1cea11ac0e90a82071c0e08e7f046a060a4b3c66b091d24560ae86a10312007404c835b06d6021c46fc21705211ede3c787b691ab13cc27d861291a70dfc1e2839891671a942d947bd86fe1ef2445c4611d0508d673f835b046a0a44025808690970514074818c8dfb1f3c37e87c8808f011402347c983e201d23dec3c51d01011e02382908f6b159c2d947418752016414c87408f5b07c403c47ab9c8a06f23d4ce1f0b051e9e1f681490f4300bc03e406f805a01ba3cec02900dd1e6e1bf8e808df31d4c37c478d87ca38aa037ce7100e501b6036801500dd1d8e02083a88e9f010412e474d84e617d46f087428e4f0f2c393474b809a0874045473d82d20a4239dc4630c251ce600680fe8dd700b437547379e0e0fe41fd8da28e53073414845638ac6048c3a6456396b204745e541278ac604840938bca8ac7319408c8c0a8a5f158c2b084d30a5d1c8e3918117024a2fb2391cc45023e2f1202ec1b700b91c8637a87178f9e1bf238ac38307c505ee014817a85f7010417d4349869201ca384c2571bad1c1e0ae8ec88e0b198c35c46b18ce61612161c02905851aa646986c511a918763ce87208bdf0d041104541808600c403244378d62087c2e543c99dea1242163c25706760b1a1a4c6fd0f9e1bd412e42fb8052097606f8058836b06d40918119024e2d220dac1b5025204845a041b596b604745e640f5909a1b1442440c3856a237a02fc00503b9015e1a5822a800706d41fd83f907e6088c00180571a7234f469f81651d8a017c08a825d170e29c4044808d018634dc00e8015043e350434e8ee500fa38d43368beb07d20f0445980f51229097608a83f307f234e40b28ec5161a07dc0148ec700ea19ac38287530ed2097469b811f1d822faa12ec3f307f234e41fd8d3f148629041e484610e6a123c7378d2080bf06d41f9805700060fe469c83fb1a7e34f4111805f170e29c469b80c3097e3502061c1650a81017e1f983f91a7205947628b0d00820fec69f81f700523b1c03b866b0e061bf43c787cf0e721bd402f8d370cda35043578a6700b60f840db825d1735017e33583f307f234e41fd8d3f148629041e484610e6a348439b8e5a80af000c0da83f907e6088c02b80c300be05940ae8c0d14e204846ca40c38006015c0da83f907e6088c1e683cb00be055c0b2815d1b42303453881e71b2a19cc354405f8006015c0da83fb07f20fcc1e68ecb1d8a0224046801d002a083c77282fb03ce030c21b805f164e3bbc56b40c3879a36846ca80c31819017e0da83f30006015c1fd82fb0692017a21bc5ef1b3219c421b405f836a0fcc0f380570006022400a801d1dca02341078ecb079a08ac39987cf0f4e017c2f7858480bf079c02f82b5182117be33786730a8236721a4c0570006022400a801d1dca023410f81b507e6079c025804d069a0d2421b45418112012c3578ee114cd0d2671a820f04460f341a485410b0910de044804b152e36bc3578a67094e) (ReplayFast.packedGroup 6 0x77a7f9c3bb00921f3a7f8c37f07ca0f8a7f7c5531c220e6a370c6e30dc2187c44246eb86f61baa7f6c04f01151b5636a83410b7e2a7a1aac6c306560d52194c32906a93fae7008e211c3a0f343c283fe9fd315c42d246598cb21ae23c9c6ff0e2e38743c9838a9fcf11841f145c98baa17227f2c3ff079a160a7f1c3f707fd3f261be8fc89fc301047c6cbeb0edf1dbc3ca4a47948e0e1c1e04e779cee12841a186b6833706440cd81dc8f27010437a876d00b2016c1d282990f251df67c68e2c89db06f43be84ec9fbf05940c54ee18bb23b8248ac1331229128e23084a29fbb0f842d1477d8efa1c727e5c3e10919291e5238af69a4300d40a7808296a710946904a47948e3f2c5a94fdb88aa3e7a7e5cfcb1945291e1e08ca3078a291c6504c4380522f360928072948f0fcc5238b66971305247994b8388ce04425a9cb531c4a30925a9cb5315ed27766f887170ad207c43ba807508a200145e6811081ef37c438b856903e21dd403b807501ee27725a9cca11946310c5c18b8916a52e2e096815f1c592e2625e84b117122e2c67dc4611c5d310e6518c43078a0f04523c0291f9e01d40f281f1097a291a524c6390ab9291e01c8cab09f22f141ce8cfb1492291c212841d0bbe3c7e2d485a30cb63c7a7ecc0130dfd39f627c8e7c9faf05940c44fd58d1212441f0859e9fa718342bd4fd18aea15cc20f84190c253f3e02086fb0dfe1dac7358059088a0e8a7e6ce7b0b053f2e70d84c519493f265f585670eed1e2637c87889f8f1abc2534fb59f6a0e927e2c68909151dbe3b787849e0f15c42ea821b0e963c1c2d14fc38ad23f062c18fbf9a5e1e527decebf17393eee73d878707fd3ee60148d338f2a1d2403a4cf988aa1dd2621c3f307ea0fdc6218d3319f234b47dbc16516413ed629a8dec9f67134c1d84c078702301a6c1c37b1b053ec60158d2a9f5f15c42e54fad8c5e099a7d5cf7d045e031c2a04c05980a1d0a7d4c57d04093e9e1e28a3e81f715a43bf870f0e5603ea6ffc1eb1bfd3c361fd8f0c9f4b237c7d1c16f01113e56269861281f73e5407d4fa188d611a47c24e139c260b123bbc76f0eed3c06015838900b210447804e8b8bb63a2a7cfc5690ee93cc61de8f309f3b1abc2e34f9b9d8a0cfc6c24f9982e23b127cbc56903d6077279fc56903b904360888f3f02191f0602483b10f820eba7cac00d03b93e4e1f6813d00f93e4614582208c3b18741c54f639ec61a827c7c491091a18a432d86129f1b0cec0884f8b82da3b127c4c1ff00fd3e1e238846f1f093d7e0b6846d011202341f1801d04323d7c0894f8589ea13f430944db834e136c0c94f8387721e6a7bec04311be07047be4f81806210845e280b5017618bc07682669eff0a447bec0ed0a813dee06984388e5307143944f798c4e14026ffc5691bfd3dde22c8f7587fa1ba246fc08911be022a7b9cf2300f13dc6238833905893dbe0928f2c9edb087410f82909ed7106c79048df867e237a7b4c40b1da93d9e09c8f65812a044215ec2bd03c13d767ae874e9bab1d3c02083f9085a37527b1c16b1ec30f8c0888f5f8cce0b127aec6f50e2e2f227adc1f10a2a01d27acc097085e103a7abc1f10b053d560ac845901f53d4e025804d05212fae1fd8bea8e7b05ac39e4f41812a3d0471647ab9e420f8a3c9c1990f561e4a7a8c5830aca0f8a796c37d1e593d3e390874e9e9b0e046fb4f4b81ca0a427a4c05305213d1e2b385829e8b0fac347842309253d0e2b88dee9e83124c0888f3f86761d7279ecebf0c253cee1dc8039084202d405d80c7054203c279ccf2300e53cde0f886f68e9b138471442bd85720af43a64f3587de3892799c3ef03fe0202781c6251e053cc61f384f916193c9e2168f269e5f0a940e84f2d882e396a795c1651d893ca63a58e7f1d893c9e1fd850d07413c9603a8f239cb20e2a790c5751e3f15cc3094631816618c405a4f1d885a0e8a78dc1e90ade3ad428a877e9e331cec309857507c53c5e27c8bc4817b00a405e4f1589c20e2a789c37f07ce0f8a786c56f0ee93c2e2948f098c1a10d2783ca950b912d062b885d116813c0e151864c9d7f025c20747639d7e1d8a05ec41707121da428a8ec0816f02f400b80b69dfb3ad439083a89df71c5c77ac1e900e93bc61098e089ddf05740474eeb87ce13d427e83910e76124c2c783e29dd311bc3094ee19642086c3a5816302c239fc6e5836b048d3b7e26881990a26186c76ec7990efa13b276dc3eb0b3e1c56347867d0e761c543094ed182ba34fa766c3390eb93b0e75f817a9d8307a475a4ebf8e423ad2427c42d109d1ece2d887b10f6637c43b78deb00160e9275dc04302fe058c0b08eb98382019275bc3eb1d5f1a242cf4ead9bba37aa754c1ff1c2d3a96335859e9d471bec03c4ea188820e9a74fc50b0749199637286e30cb21af219ec33d0cca1af272bc4f71cad3a6626985288f1f13b43bcc78f0ef13a5e10782289d1b39fc044808d009608641484e858112012c1484e83880a10d2740c5710baa168a73ec5710ba2168a077c45501fd039e07780e69ceb0e8c1c4876b0ebd39be3b586f29cd31abc7504e4f806a02ea6abc5d70f461abc6ab4e458d5e1282720c669058d38e606680d1004938ae1f48e249c5319ac2c34e0f835e08a2706c66d0b11382e28e83ac9c0b18b42804de18092)) (q (ReplayFast.packedGroup 6 0x94c128802d1fb23e2270cce190b8d4456269854914e1444e230848ca0eb2e3483a8f88a22303fc4e04e79806e39e2764c1391d912c361dc8b0ca21b093c12681232219443e2328f84a21b0d2c17b510b80824152884c3f320f9441e233813f092544160a687a09dc700c4771510382c61ca2880c50d0f8543fe01983bd1bcd43f60168ef4980b0ff460250fb87d6123287cc09f004943de2088e5ca1eb00ec12e47d1824a399233bc1e91c11115e22b86f10fa219da779c3831de542a60db8f63a1521bfa00bc01700363d8a879c1351ccd19263118648a1e30fdc37ec3ff0dfa1e0a877c1f11f711c86014817b0e4241e269cc471011a34e486c50ed8072234a5c5c46d171543ae1f38c5e9e3b010478e50e99e1a1db2873c0410df643963b58f1ca1c700cc1dc83969c83042472050e1880a10ca86fc4531ee943760218b9aa1b713845e2408387de020a86cc09502153c761fc8f1ca1af1aec7258337063d170e2e183e28537185429c829b0c65435614e862b8c56099a36bc6d705521d5a869c1f11865433e0a590ce857f195415f46a786821aea328c6c30ca21a9a868c33905991ce67018ddb03be076c1e98738a19f1a3424847498e9201da312c4e11e710a8e31282a30c9d433608e82b5219701e417e8c0998121c02864cd2f0b091f5e3eb871aa18f1a542d24ee587020e0c5c0486182ba21847725023867e019c034902301da067c14850bf8f6e42fa359c6230a11059e3598167094943161558290a1871e0c3ca50c1824a01da85fc56f0b6142f61148297045542ee0f9812900ed42e6033855900c942de3ca8efb9df61e0a85ac029216701d4858c7170f063f8a857c6930c2542b60278024a15704d41b6459188aa0ad484c800d0b213d860b580951ec13fd62b78ff4a15339ac164478980821e243ca50a78db20632852c1651d95428e0c98024a1430f341ff509f84363fb25f6c2b50ade2fb284ec01500f539be00f8503076137b636485b28a4f134c29347898f12016a386c0411bda39bc5f543d1828606321e7c3cf001e0f4484c82b50e1a426e6fc81e0a1330ad409080fea12f0fb409e87a08f9f013c3e75095826e399a849c09301ca02e22d7c56f0b5d02fe05f83fea1230fdc1fa8d689fbb0f647ee508f80660e6a846c6730ace3a22355c32f0d55422e027852307613ed601587830f021e143b0876b1cd63ed41c550898ad238822b6c5670ada1e3a843c57107d63f9c38283e2a083410482550858ad207bc15a83d50e861c2c6fc80ff001a401a841c3ef0402020276bc12300f116466ed8e0301fa076c0ab8ed68b17162c2c888baa10300ac1c4507f877a2c32322c19b0c8916361f583e10b1a124a83ec041074941ee3358580a0f307dc03a507789ea13f439d848aa0eb04544dc507383ee3ac23fbc0df0fed41c6044818b0096013474a506f81a610d2207c09b081d41b60db83a8a0d7398c0395069841e078a833cdcb052241961b082409f8b1a2c2d04f4988c23f12028c0511e91418e1f48396a0c305b408945af8d4a16ba82fc4610941417601b839ca0b713342598c7ca0b305ac162504f87020f8a826c04f075d0dd615383749703032c76a48e187ca0e7246dc3e511b300cc1ce489787da0524040489582a202da448c3ed02a6020a177c3b11da90bae415884705a220da173c2eb05de0b7c48442db85ce0b5444882d111290b5617382d505b62362179c25505e6225c46d82e31121235e28e804f112710d41da42e79126235c17388dc912f0bcc16e82db112d0bce12b825511c2235c179889296f7095c12a904e91cb239443ed04d10f9239647281f103de2dea472c91f17010ba617488e511b60b4447042e985d2237416e88d885d30b5c17488d6818b03240628024a0af05142108039017541560158058a0a700b403a4e4f84aa096c727505182961a34247504f82960da4346831ca09b07dc48f504b89d20e2a824c5d31fd1411e278873a9e7300b479c5045819e0092821c523076940f60fc8c8a923f32640f98caa90fb40f45ba487b819a0092222c87b088a110c43e487b90f6113c48f50418fb20ffa81fc1b7160940f60fb81f516cd39760168e5ca07718f431d85c6925f01441d8488189d227f23c8c8810f221114225892e808f011c0355039898a30c281bc56707ee1ba2813d02719a540d60fb8584a0671e0c1ff502b898a130c6188a6719e1409e81584bd19ba05148135031897230c2817c4bd19a540ae81584bd19b940b62608c30a057334c1f58ced07ca32e41f68b7303e2259a24ac6ff1c3a0e24208848f891e0f6424a5029867e0882813c4cb1861409608b81f700ed408e06880c700cd2f360168bcc9bc7019c034819f1bc53d7e0b68f5f00420222810c02f0b51407e0a981fb010140763868df903bd3a267448078a03704cc350501980660ee43e050178ce611f280ac2b50efe1cac0ef501381d60dac0c64eb981d200c41ad836506d618c402380931d7140460b581691ef9403e1f7836ca01b03b4805c265016540260f481daa00f15a40f04967805a01d438b87830dfe38741ec838907fe10444b38eb0a00b01041d150038fb20e22800c11f1f1300b403945a987de3e222d0c5a107b616a27ffc5bd1ffb06ac2944ffb804a3a440d282908cb7196c32e83e29ff314cc3224ff7843e058c0464ff58426) (ReplayFast.packedGroup 6 0x38cc0098175104e01340438e9d02ba1aec32f883d104616b441a40139c6618740098279009a042418240139c66004a0f1c1bb01a21754392835706c20d9430e81e3009a022a392c0d10bc217542ef81bb046e085c10c82392282004c30e824f049a252c3dd865f0e491eee125813102ba253a32fc2cd134a199c32f80ef0b4e0fac5064725904a20cc40487bb107214e450b40139446094c128802d06f61c94044801d0076004a392c94b0496055c43589a5149205a4392829090d7094c127802d022e41ac07c472584ca2aba30ec02d06f627c44ac89df21ae15bc55a83f70f060fac34a87170ec21dd4039908108a22e12009c0131fb21e1408a8117024a44ec3508a0c860b078c0268f0f134a292418f813f1565042678789a50212023c4d28a49155d04261838305011e04248908ab283c7092c4a5829100963c3c4d28169011d034612589690c3a276c0f18243048a0a94129824b04a200b41bd808d01160cd4068803b009a0a44009872512a1078e4ed861d049625a4016820f042e08644a484e103c621ac124836b1afa093c41b486b837621ac4a48219042e276c7424d7d9afa0b12742c387049e09340ea8505053e0b14412494993b625242d04d7d8c0227ba0f1c24f04a2078c4f845058bf2181c28249ef9cfe3a124edc61d049625a443581bb005a35f47f68243048a06bc1b289f113de256438689da9afb06ec435861d042e271c1b2906704912ad655a89de92a3092c4f889511cfd187630e824b12d2251a4a4c24f129125a610d857121262e6c2e58243048a02340688343054a376230ecf4b09c2092c6be886b037618747f68243035e25a45115067849a075414f882a8c3b092c6be8f4b041e1384016861d14453d2e2d0824b149235f610d857121262e6c1218245011a034415283571bb12ad64f380ef133e04dc73389ed895a27b20f1c56f03c52a2e31f80d30521298e09f8c4892d300b489e896915161c345314ab395662812524ca23005a1a548a48a48955f0c6c08283228c3b15bc30e4a4980e61c5c3c18fe31409253631e8a488e4b1c94898894c90d721ac1298251005a0dec4fc81ed00ea1bec373803b011600b40f680750e0637e412782511533083c0ed4949843245124a3c02d156921ae435894902ae2a644a3494990d6092c5578243048a021c0e1835706ca012c4a49066955f21ac12582170432271c4a583651383050c4a7c0e30305251e1258947048609141ab83651292279c6e580ef02d2267a4a3c24b0432271c1b2816102ba09246e5894701de253a435c24f04a227041f58695218e16842b283e109c244d4435803b20d127061bd89c1155e3f6401d80889383092c4e0821b0ae240ec5cd85cb0486023406883431b952ad64fc81ed22552abe1258d7d1e9604942388fdd08de253c72b4a9987d61a5486383e10922094c127802d022a04fc03986fb1bb603e44d249c182ae094c127802d229201cc37d8ddb01f2450c54c8aaf138205b42568ab4a29304945065147898a26d28a1d143140935f66be8f4a956713142678ab2a2870fdc0374827849a271c1b2823f03aa0a7c4134f0f84a6093c016811700e61bec6ed8f0f01f144b64cf80ef13cd3d2e0928117137937367a58dcca0eb0fac34a814b18c122ce1fe88b2a0230dd4124487b80860704030887a8c3b093c12881e38c3a078a3a1c0e50a8109a6091806e8377450c8a385e10bbe010c83a901100aa088c134826f049e0934044808b067e08dc11c912d0e8619f42ca86d50eba20cc412883d101220bc3dd81bb10721c7c36387cb053544b6016912d1945451e86e8a22a287404483a8043049e0224045833f041e450c8a2c75d106d450e1f5824f04a216942d0856507c2138489a81e2a0eb010c80886950116450c5028743841e0fac127825106f60fdc83a85a709c215bc0f18df9226a11443a15075841e0fac83a5143a28617545115075849e09442b283e103c61c946fc8e1d0e0641d28a1d0110d2a0fac2d285a107c2138489a886b00761a541f585a50aca093c1289069a0d2022a808d01114194506270913f9446281489ec02d222d4046077824f04a2010c80880890116083c2b781e31bf21c0c3c38bcd21ae057489dcfe31369435e7f189dea023010c04490dd0496254480889c0a19b07b48664bed82422fb2846c1f921193cee79d879a8b5f395486b42e787fa16ba16ac2e705a93f561f58fd4a27300ac12e47bf8c7e1efa84cc45521310f3e00883ce9daf00a476b508983d6422281ec1f720794036018900ca127086c2e446518062424a195c32b0ca1407e1f6901e8ddf057c37747a98f520e2a86ac1710682023a690c3ed1a410c4e18990d4a0c700dc831505d87d2417289bc0cb17412a8e31f8aa2a26b00b43928df91c3a1c0c1c68f89170b04545c25133944621b612782510ade0782435c02d06f6094c12886e71fb21d7c08a8b8507192136435884d0d9a21b23ecc7d907fd431e1f590c6a26315bc893512f88ce413a896c24f04a207b42b780751bbb37740f047d98fb20e2a84dc7030ade426a895c07514461c0c2b78df9224d44a62b29127849e09440f681e0a24b045c08e89d0a2471a24890c3eb0921447e2338133092144761a8822aa23707a472e51198d2a441a88bc38b0fb23f8a886c1f3221903be08f90011cc6094c12780ee9fb3)))) (q (q (q (ReplayFast.packedGroup 6 0x237a4a8c04f1726058446f494f8c7a18fc02783b492970fac2d0858d0b4d252603c8e590711251e016811d056a426c03c487b8432058c043483d87ee0fd46db483587ee0fcc58f482586d60724124482381d215023ddc3f307ea2c6a3c5c21b02123fdc2b885d50b9625a4122860b06e21ae23a8c1fd0e5b1a542d0472595e6130c57446e787d61a544a785f28ceb12b42618c808cbf01847f68219042e2e4c1c0804300621d0c2a08e9101da3df4545863d076901867f682191726437402181cb038e197c03083b1075e29040698dd88cbf071c0e58fed0432085c5c9838121ba010c74887c115160ed431e850310f518760218031077e01a22f9c1fd218d17c61f58f18892b0fac2cf83e109150f261f980411f690bf62f0821b0ae23be217cc3f505ef1164374426f88a615bc7ba426d80822faa129c45508a63032128c0431f49056622c815901f9093602180311bcd085612a82570641078e12d82570221076e616811f178503fe044816911bd03460168e728027078c068801303ca094c127802d00ea1c0c37d8df91bb603fc0ed87bb19461c1c4da811d0cbd076e00981e5005a01d438b878305f103fe00980d103c603fc1e4802d06f6094412981e500ea1bec373803b1736004c0f2802d00ea1c0c6fc913281ff004c0f2802d00ea094438187511bf2078c06883eb08ea09bc136824f049a15f40f081db10da0f4c10a872d0f160bdc72e80ff082219ac344849505fa433408a8123091a119c4cf449593a2133c65742f78be617c4127824d13be328c09182fd05ee0d3c33a40ff805a01d412986fb1bb6093c72e84110916123c233811501fe132c4cf41e383c6034400981e504a6093c01680750df6376c41e83d3092a03fc4d282f5827e0bd224ac01303ca00b403a80d10d2a0c1608a849485eb1a541f58c4883c7004c0fe89f281df105c72e40d181a2004c0f287251295034617a8223060a078c07787bb0c3a44b406889ae8f77277c0688ca28c3b088c0f1802d06f60944129801303ca01d437d86e700761c0c6fc824f03b6083c047816d10450c1600981e505ea0c144a5882514090c1601680750e2e1e0c53e82f9a14220f217ac2f5060a0be430e8a3485f300b41bd825104a6004c0f280750df61b9c01d8ddb0e0637e41278b9b13f21c9417c912722620f4c8884725805a0dec128825300ea1bec373803b0e2705740444305805a0dec12882530026079403a86fb0dce00ec3818df9049e07f44a4815d0f750bd600981e5005a01d438182f5129244b40fe830501de451a17ac2f50026079401680750e060c141bd825104a61bec373803b06ae12f441a89de86af05b404443058ea237e40f285f304de09b42f8824f04a209342be8a4513ce048c17e82f72262076c1a782150cea1e2c39642f5802607f417a40d1805a034217cc2f901de04a44d742f9948a04744de42f59472252409b8e67095628f20adc4711dd104060218ee2802704042708013005a056a009c01313e5056e79190fc8203004c392815b05ea0f241f5802d0e2604040f980750e0637e43a882f92252169a17cc1f3049e0934335868905fa0be408e834d13890406009825304a200b41bd89af06ae1c0c37d8df91bb61b9c01d83050202093c12887bb9a6a076a080c253049e055c0b2810108b2292a389c15b0e0e0bd21abc013005a0d5a1e4c253049e00b451583c91356047403987030df637e46ed865f81fe0f4c89343c981e6119c32f42f582b61c94009802d05ea28d465180d113bd0bd60098253049e00b417a83c90e2607cc03a87030df61c5c3a88ddb0f0644344cf912501fe0f2c1ff4713899627421e4c46707d6025409c8ec9022205ac1e44357860a01d217ac4cb139d09c60b68ec882b71c9400982f502b628d46518a7d06ae03bc33589b5104e3b420adc2f50e4a004c30e84bd02ea09c412985f304da17c4127824d0afa00b452281f300ea1c0c37d87511bb61eec4de811d01f203fc17e82f708b20d340ad86750f161c4a3ddc15d005a0dec1288253148a07cc03a86fb0dce00ec768812d07b20f8486c808f1d9a169a30eca3912922e2c3dd42f58e4a004c0f182f5146a328c4ef8bcd1812443217ac0130e4a078c077861d128e0bd4381875112a226bc886899e92a31c9417a87031bf2004c1278251060a208c0b68a9901190bd6016807500e62f3417a89d0928f13144e747258e4a251c1f586950296169c4a7c3e10921251e392801304a6093c128802d06f6251c51a8a7d01de26d40ae81e91dea1c0c37d8df90dce2fa40ed4947928e252e50680ef134925264d580ef1471251e0098253049e0944016837b02ba251c87e87030df637e4373803b011e083c8044947897a28e2435c411016d1c9639283eb0d2a169c1f0869507d60544248483d849e094401681e91bba3bd2392c72514fa277c07789b5026e399c41ac4af1505209e1ec83e10b4d1c9639280ef104a13144cf4825826e399c411c4c513d91eee2568a3c8e4b132c4f34357849e093401683568cbf3b444d5461d849e093401681e3098a273c4e8835783e604a4865430583d207b4515423f9d9204e47b041e3805a291451c89e701a307cc8868c0900e9004e06885d50026251a0ddc3c7076104260b2808c802703442ef81bb070e1c947f683c30bc217541278a23227e13840f1823f03b2) (ReplayFast.packedGroup 6 0x23a774c7830ec2420420887851cd6007400a803b20aa03640a280b49dcf2dc404f81651da613245bc4edf8f063bbc1bd8eb316993b765a28eb388b23e7a4cbc9971bba2ee270fce1f15793a360ae901a9c3f027c192cf2b019b12c45b840c395460ed204fc09f018603341928c908b0f0e2c70f8586864b0c946154e85869a31ba192c3251cb312d46684a59880a290c059432598562bf466a8325137313046674325805626e43b387691cf637e437c874f04ba330400583ed08c20e041f185651a4207945058a071bd6335c52c841b064926e60a7846107da00ac4dc83889bff151c1da4c3d8ace0fec3744c078ace0fec3ba42639d1e098a066cb6d0187027c06180cc939715a417b477b8852401222fc45f0ef5271e01590408187030c559472f897a30f22c8c1210b210ace159872e864b0fb423083250846301a3cbc66705950c961f68461180e0c946908693040905661d783b50a3a0f1a08cc119056a056202dc04107e600ac3c187810f0a0f243b0876b1cd642041c5907d1dbe016a061c4cb1b1e1e5c55a84cb01860dec4e589c7005630d47f187830ec20e2c27290810f0e1edc3c08de91be23a3c1fb84eb01f5030e1f689c9139a377c6148381099212c461b8c2f0d5e3b4c2308a3d1fce417c0b685790aee10bc5e182cd1f1e07ac84481531862309410285d70185377e3ca8dc98f061d8484087851cd61e043b583f31b9137760f5886d01f5372680284412215350604a81728a7f113429f452d954602ec05a82a10a592966690832503ca296269bc1af0f1134ae2b48f04939f079469047cb856a046444e47c1880635023cbc4cb15bd0f5e1eb84a48e3f12b457546558a3a0ed22fac1f50ce6144e2b3858487af1a8c10785b286ab0e0411f432587da053c24942738696098e10981e70455066e09a8f6482df134476e8512819b2d945a88b75013e2af4015816f019a2dda0b7c09f157a081c0f59089103e2dcc2eb84cf16f103ee2b381eb04263fd43748585045642f42d9865505ae10042fa8354819b0fdc7f187830f0e1e143b08e8f0f6e39ac840838b0c3613942b38761210237c46f4837b03d6084c4368f9703be276c3ba8585217a08ac0cd800b0caa0c9431b840120aa024406d8272813f027c505809f13ee2884066828d051208846c240cd9b0a083c2d5894f00aa03341f98a02819b0ffc3c187870f0237a46f88e8f0ed6280c5258796813f027c648809f0f8239640b780cd1a6e36141078c2b19ae159c0f58ccf06f603ec66883fd08a6437c6e4875f000a34aa07dc1eb1f163b144e7815707760dec66b8ccf19822f5c1fd80fa832b1164842416f9d1a3612066c38702de06547cd874b1d8a00bc0218e1b1bba0f5c74980cd0e3e1ca413140cd805e09ec06687cb214537760178ddc832b36141078e8502de1d2c762802f032a04d404a873d00f6403410241959bbe37fc3a1416f9b0a3a345038ec502de3e6c3a5802f00860a440ca82629d1b083c5258cd2939f281c4e74e8594962a3272cc09f16d9374e6e4875f1ba51f0666a809f8f822a6404f8ab49c9b115481b409f813e38ce70d8d8f897a30b25f4c4b1185d1f2e30685fb084e19445c2814d04cd1c7e0178173052204d474987a08e3b0a1c7c8429b89d230c204fc09f1c66027c14d802f00863e2c7cc89af1d8a36140ab871d1c36083c11081a50e3e079403d807f07ae027238fc37b191e2f4464983f301f7115408d80fa8e3b00bc021874b01da0a447498ddc8537027c0178043070e019c1df8043005e01944fa8e33032b3e644d78728813f027c69b8a48813f0e1c72c809f07e612f470d8cc2813f010c0178f99135e363c6c2820f17d201541ff87830f0e37a47478057099e3a3404f81951455097e0178e84832b083c110819503d614c411490bd037e1c7438f8e4d0f96097c14d882b0aae20b2746c02f00861d2c07682911d0b3a4c88289fa813f03b401780a9013e1e841eb8ffa9b1f019485c8d8f0e5139661df8be89c6712e464a4dff9b0a377c0cf827b03a1379e12d82550171377e7cd81731d89377603f91050409363e3f58e909afb0fdc1f98d8e9a6f00bc1f687a100fe34d60a9820498930ffc75982289813053403d4be9805e010c4e787e51d212e1601880e5012602d244ac0ed04ca225258fc28502e51e5e2b481eb14563e5c11490bd001606440df83a50e361e5c3224af3818e0a4202bc1f500ad0be617c878081af039404980d6955f054424647c1953236140218381005e3a443e083bb155e2ad62658c32955f2abc559c4cb18452abe265820f1862292e274856903d6292c00287a89533132c5a84a8388aa04848424a7d88aa27b2525cdff1dce3e5a524c4b90a2d0ce619c82208e63079c39849db8ade276a522c1571a6d28f60b8821f10fd28e60b6886e946b2a8c0124a2b83d6377a511c20f1fd9283673d8e0c93f340dc3c049f38132044a4f8c467092527b608c90848e630d2c08c82b504561ce4398410f88ce043a4f3cf8f07c5277e5c990291fd9276e10985b093a304fc24749cf808600bc76290231b0927161f6912e847f119c11f49bd88ce3d9a391c219011a0cd412241b580e206d439149a1822a047c0928e67134126d6091812918c926be0258fa2935718ec31f8165095126961b28322933f0f641f085a492d33a341458959809a)) (q (ReplayFast.packedGroup 6 0x28140fb8055042637ac7fa903500ae06fc1158229031e0ac43358ca319820d140d7838107760c6c87c806a8b8b06bc74b445783ee1baa197c68d13a1016e22b809f005a016c19781f7097a3974739841107ee41cc670866b06210cbe02d809f08ae12f4197891f19e6337c7f187830ec22e342089051099233d2197c02d097a39742588e7308220fdc26484490d55016e04f845700b600b419781f7097a39742588e731a66104483984c90cd63acc28e85c50daa0c4466d46d582ca355a2e2c31119c50cbe04f845703d200b425e80751cba12c47398d330e061bfc1e684c9089637e47358ce71e56059419785c510fe415410787c48da7083c79f46ab9b8236ec6be8dc702ca2e2c0a2848f20a23b3c43f8c1f1a861b54369811d115517166bf8b451b210cbe5978b451679016e04f802d00b60cbc0fb86f71ce60fdc677432f80b6179c1c3832f03a60f1c465903f19d90cbe02d8457013e00b47958efb1809016e22b809f005a016c0fb86f7097a39cc66e83f5099233945a28cf080b7027c02d802d03d239cc1fa8ce680b7027c22b83871e560f1c0b28f2b092e16ac0ba805b009e422c43f83b1041e17147ff88b1125607a4197802d00e201d447687030992082474786ab059e42f43aa822a80b700b425e85ab1ba6016c6bf8ed30992364222bc09f005a2ad483c87170f063f8c2658c35013e00b455a84c9099607dc73990730cd6397423d841107ea34cc22b8c29185e30b44018c36902b04e4247480388c239a42454457813e2ad401690790dfe387482587170f061bec6ed81f71ce639747f183cb07ea41cc208847b0cd6132c2648c8518e631ec643848f1da6045409c815102ae2f3c6298c46821f04cc087431781263502181c33106061d72188c145091d06fe0fb802d20f21c0c73d8f4709ca13ac2b3903506f61bec61e86531d1e44740df805721be115a112c66d1d1105e6025803b002a007404f802d20f21bfc70e8e6b0e9607dc0388e5d075201647808411140e282c06c80b9062e0894042821f10060a440bc829d1031089640a8225103e20642eb831106ed3b9e19586ea9dc70fe417b470d836e1c324dfc73d10fd1f5e66b89bf17ad144608b906b1dc50cae2748cd2837f00b483c87030f6e3a3c73d81f70ace0fec2d99035217a08ac2d88229065614443eb81be862f0c5c1064ee3822e3d5276fc66b1c8503ee1fb80fa9d7b0fdc068479387e61e4a759c003198637760a5848e8adb00ec1eb456b8ad615b26ebcefb1fc5374e85b8b1c98370a741484c059fc60ffc555c3f51b811efe22c8c048ecb013c1d880e79fda06ac4ef409f8eca039c04f87bf17ae218676f88608ecb1efc01a809f0f7e039c75e8aab1bba2e4c3b28ccf08aa32441bd8cd70ace105c66083fb187a07ac1098dd28ecb3af466784551d8a0dec20b8c1b0ece1d7c3b28e7b1bfa375c6518121202d375e5c9814700f601f40f283d90ad21ba46eb8cc107f233645338cd09bbb027c07387bf1d7a05946678db58956334260dcfb115f92aae0738cd4954f002c79f49bf8ace3dda3dfc0e716d91ed615a8ff487af059404740fb8ace16c2073c09f07ae039c01a8ebd10b600d425e87bf183626fc3df8ebd183600ac0ba837b028201ec0f28ce107ee159c7f187a90f061e1c3c084eb09ca37a46f887611d1e1edc84087b5154e2aac07d47b587ee0dec0b28109041e1ed481b86a308a212923dfc4bd09621efc75e8cda8f7f1d2c7fb8055070e05947558e9d135e04241e0801d10a616fc712814107b212a476a87bf080a02d260dc03509623af460d84bd1b6a36ec7558fe31b9235fa60dcebd097a16ac6da8eab00b635fa4dfc02b07ea0ffc3c1876107161394840861b0f021e1c3db8e8f02ea0dec4308ebd095a37c46f48c1b0ace0bdc4df8ddc98373acc60d4edf802a1c4a713c5690f512aa6044801d01660a740c1405b80b61e52073c09f07ae00d425e8ebd1552039c2588b2c81cf039c55481651d3a26bc084804d044209dc1a08333031612941ec8e269dbb12f4556c4b11a292aa625e84b10f4e3cac66d4a4b897a12c46da40e781ce2bd43d3885b897a324a073c85b01ce292c00a8e9d09622c02525c0e7097a3af457f40e789623fdc3a580431e5600bc3d38d85041e3b140b084bd155a2aa452580e70e52019242dcb050f4e337c256885a9c3f010c1df8ee290b73cac673479f86f2216a29ec79f0a79129e31f863b094d36ce0008fc89497292c6d9406d87622e4c290816302c21ca4073806c973f1dd43d84b4d839a3ca21ebc3d716c92d160b28ed2939712f45da43d7932e0f5c1fb8b7707ae0fd477343d787ae265e25e8b6e87af2dd470f809f07ae3b744cb804f07fe1e0c3b0837b00561e046f48df10f0e3a3c3db90810716186c2728175168a083c4e587b50c6a37724e5c3ff0f020dec38389cb16992d161ff878106f63bbc76f85671df1265e04f8e1f16ea0f5c76e83ff0f020dec4cb8b9f0ace0bdc3838b44932f265c70f4edd87fe3ba424b83ff0f061e0402a838706f6265c76e815915463a342b48ef985ee2d0a76ec37b0e0e3b724cbcdc907fd0f5e5ba8e1f00560ffc3c1876107161394840861b0f0e1edc7478df11bd21e0404f817506f637247748ee707ae265c0b2846110fe129410786a30f6a2dda1ebcb99173e0594230856707ae) (ReplayFast.packedGroup 6 0xaf202cca09140a00b403a86ff1cd61c0c6fc86eb09ca13ac72e8223041e15a40ef8f3f0562002c0c883a900b2037406d81bd0e821c6c15c82bb0de22f5c20a89bd199d156e3b586fa8a5f0abc04c8c2a855f132c29782af03e202640bc8ae48a5f132c157802d03e201d4111853121661e4c04c8c28837f1bfc73587031bf2083c0df42af899607c401690b30132013c1c38c350436176428e808f02b21734258849f185d091e1f9802d0df9070e2658af08133026486e81c3005a07c43eb883e838733d404c411382ba044a04cc1c301322e6c01d821b048e31740f881af0ad200b47368d831605091e0e18099043604243d881f10ad200b43d484e91b5612c46df41c3813217640f88b9b0076086c7f6874b164215f40168387038631740d781c90a5e39b44ad41c38132176410d81091fee1ec46a185790d72173431e8ee1154212c455b4099838602640f8892283870abc7f6809903e21ec42be802d070e33dc51283710bc6091c0d781c3039214bc043803b1cda2c1a297c3c10ab50abe10c8531013207c4111802d144a335c5138b07055e372c0b080750f262e4c66542af81321ec467b85e3144a086410b8387055e14bc2b089ee855f01c42be83710bc609241058219042e253c4a88eab04ea0aba04cc8ad01323fb408481f10f620e1c442886b06e2091c0e181c90782181404649679eee1e02302c57d070e156c30289671cfd156e0b181611cfe37642fb86030c72141c2ad49679672284a473c129023a302a435c7b110d522162f1886a8dc3199437088850bf21af204cc099115b07c43eb481b88e60f8a3ebc6eb005a42cc19545618c7a18e41e085608a5f09f4297467b84de04a475142af954e27bc13d8647115a1b8c33d86bc8133206c118822f04661f5c10c821703e21ec41c3886b13e2281c5058afd19820fec15788e701320a42473ca0b070e14be32383c10a5d0abe10c82171fbe27bc1e082af0a5d21ae75e8cd890371f5c0f887b1070e21ac0258e9d1036178c1e088ec81333af44b38c85199e0264746486b8432085c3d88ebd140e282c66c82910bc620923ebc219042e07c42be80711d56253c5c9815d02c2239c1058ebd005a0dec5038cd105221f5c3af838901c6050c132886a91cf253c7558219042e1ec440d85e3104a239c4a88b398962281a40dcceb096233623d8c7b1103607c4773481b93e207c440d90dd0f62248e016883f983e389a40dc7b103e2206c4f8802d107e086c7f681090f7639ca481c459023a421241fc387078e1afc2be85e5167213a43218923150e24a240dc02d070e01540688903078e3ac440d823d0d9e20fa1e4c3c90f2927c601690f0920701544f840fb81f624063db88f18f0e3f8a473ca13142a27ba3d8ccf511e20e1c3d883c103e2239c4818c8691cf19b4016837b0ace144c74487a5022a047c86f8d410986399c5eb47b19fda086c0f889010f62239a6a1c21b02123fdc81d8d430b9523c61c388f1043643747f683c11205350e770860b0d71240e2ec885291e333d40f888f1190e0e1c3d883c112061cdc0688ccf15fa1c1c6424903821208cc42947b18ace1afc7558b931fda35040b1820f046608c435286bb116624743d88de90d9e144a478c8f1190d240675589010962335a480c4c91b4523c60f8838711ce0f0440d48e78ace1afc7558b931fda058c10786bb1a821a9445988f112021ec411c85571bd2239c48186cd0a25350675e8cd099eb072c4114c878992335a642ccf506f632146438f1d17ae1db422c8c0699eb33446628c879b923f8a642ccc519822f5422c89f898a713a48134c1f89d233ba4bac14b0639157e283855e92e725d44b98290980b18ec2e64b8d84ca0a424fcc9f91fc52d3628580fa967b063436b848e956713847924aa78c7218ec3714a6d8ace38824f8c3c710a5259e2b3802d06f6105c1c4875f0dd2437c22a8cd117162f5a495c4111163400c1ff48ab805a105c0948948903304a48464793805a1e4a39cc2b5023a1ce47514803805a122c2488411022a2522369c13908ce3d0204fc13913e1016e4a78a6c80af016c02b8c9880b7027c0f8805b013e015c72e84b10822105c64a8c9308c2200c0a286d29007016c02b8ab28f8b1c1c5e84755822e2f42369c967091905e60168d3280b7324402bc05b19aa05e402b805b013e07dc57e8eb51cba1c0c20884171cf6333c76f831082f305e402d8cd488af035c0c7c4330bfa10145c286510286099a0bcc057013e016c0fb86eb005a41e437d81f71e560dec72e84170656281c5058cd1199e1c1c4118b4d0fad015e02d8cd5013e07dc375805b031e015c274809f005a41e437f8e6b0e0637e40fb845719a62bf412e817900161b4c04541bf954e097202bc09f005a016c0c790790dfe387473587031cf607dc22b8afd19ae1d3c72e8fb10ace1044667903500ae19ac6518151091d015e83c87010e321bfc73587031d1e048c02b81bf041e055c7f6808721ea2c5a22bc05b1855063e02d809f031e115c66a46ab82a22e120c7c05b19aa027c016805b185641e438087190dfe38743818df91416281c19584e903ee010c03882070ad2063c66b8d311cba333c20886ab194605445c288951eda3612355c123037e055c0478ec9041e3b645eb41bf8696112c0be418f8ad200c401690790e0637e47478e7b1412))) (q (q (ReplayFast.packedGroup 6 0x1d44000825f11be26a450e8a03142211547e4425f9c36269c12f89c914fa283a14dc7f107ee1fcc2628c29185e0a6c2298db28fe740c467247f1985a12e466d47ef846e018470d871b00861fc43f78a0b139a131450847f19c3600c41c386110bfe182c12f8e91141e109c1678673082e1a7c3f847ef83961f0e2a080ed0e86010c46f47bf8f7e334466784af18551efe52487a9899230da3aec50d0fe508de0308e1b0e36337c61984c519a9018611b806116da018454c47519b0a00bc02181af038e08bc03f90271d26314c46f87c30a1a280a14dc29b18524404618471b8cbe3614107902100c20dec02190dd0e36071c0e58b77130e26145b58b7301fe09442b7850d16861efc5b8471ba042018438d474196a212e45b8471b8e86361410c8987130a3df2373c689092119d615487908c070fdc1fa8bb88c032e84246406180c208de411865f070e19d411b438983da32a21b3c6111482224a189c42d0741018632f80611b0a086410b8237037a0e1c1df8a21143e072c126c7431efd036e01687170ec201cc1c58389022a1d02030c06101b606d626589b881b706d4021808902da26bc06d81e51b0a086410b8237070e0fac230865f077e072c2ef8541049203b430082cd049a1a540a88321015e124a126c1e50e360dd20dac061046e0e1c0da865f077e177c1268a4919a212bc667424d82a21b9a0dac0db00c2361410c8217046e0e1c02186f70cbe00c41df81cb00ca1d0c0768601058a093452440db81b608dc1c3865f077d036e6c28219005a0e1c0e585df01b606d40fe875d04920d845598312836b036c021808902da26bc2ef81cb1b0a086410b802d00e200c42a080ed06ce09241ba860302aa06d43f780791d221bfc1488e1d1e2a25321b3c031008602240b685df046e0eec0e58d85043200b40388e5d00ea104437f8e1d071613844a68fab04b6095405d81550c06437410c8217135e072c2a080ed0c021adc2308043011200b403a86ff1c3a0e2c270894d1f56184476a84a081b7177c0e580611b0a0864016838706ce07f412484cb06c221ac18984e107161da428a80db199d0d9e0e580611b0a086410b804306ce1d0c2a080ed0c020b141264367805a2924651812300f21bfc70e8d31199d09364de88ac80c308dc1c38061070e093406e42af8aea1ada126c2af0e5a07946c28219042e177c1248361049a26bc4e48884849b0abc39685df21ba30ac0be824d0e5a00b41bd83eb0be61d443d4856509c20e2c3af8c35185e3ddc5e142af846e0e1c157806180c219d2157cd85070e0d9c157875d01ba07f4021808902da26bc10c802d070e177c1248361062613841c587690a2a30b403c89a1023e268c7be475d87d6118434a8802855f0e1c06e8367135e361410c875d055e22ac7be475d8bbe0d9c6c282190a82180c80890dd0432085c4d7854101da180430186b708c220fc77284a08c0711841f5860286cf0e1c1b380dc82fb07f40be43679b0a0864016838706f643742ef87430a8203b449181fd04920d9c435831309c20e2c3af824d0eb9248e10c82170c02010c16288ad137a0abc07f88ab93d622ac4ea48ad82e60222442c9cd052121ae1f58695133e200a41fc3eb07c6164c40147d7899612d46d0467583960efa126c67518e212dc63c42379b0a093411b885282fb17840be40e581ca019a126c24d0f630e1c06e47a98d2a298a301c689100517de34090ae8abf18e431e85f70c06157a3c9c1f119911d766328c6704de31b2300c6011c911d5e0f8875687a7106c04b80b487530ea4092811715b103f649489270a6e232a07cc0f901fa00341e981e08eaf07b4655474f87160e243a0c4e10822252a396c1ed18491c6e34485a68e333fec0d482908dfb1a2424a45a787d616844cf85a709211bde0f68ca28de3047403c46d783fa0aea121c5df0b42168c7408249048615cc36b8a730ab91a4657386d703190f2e1f58f45092619f479e431587960f340cb4313806225342d0869106261b5c18a855d03561bc421386111b991bc60188b850176096c14846eb83fa16843488f1e86770fac4de8ec906761d44162875d0aea167a312c3f31f9d18760fe8fc48c0b0f8424945a7822a18922b0c095025a02ca297c5df03ca0af434a83eb0be613c427b8215133e0f7c249841b141617c2183c307017513ae61684c3186d13962678b3288bf06f4655442b8d2a0fac2d343a995a22ba2164caff023e2b4a15ec5df0e590aee34a894a857310ac22f42af93d222ac4e941bd83e206f41578ee6837b0abc0de800b039615040768a071416094472c42af837a002c0f8802d216612e486e8a27144a33a414bc25104f609dc7be41bd801643740f88099005a30d48598c2a832304dc716417d86ce092206ec65f0c39036e092807880b3372c121403f8eae19343118492807b095460d400b9e6e002c01e8cd2801700f400581f10dee2c0a005c03d03e200b403a82231d7a1bdc3c986eb09ca13ac04c8cef0536286c50b8cc7097233942b4821b10fe055c0b6800b17b900f601e82af15f900f629882af0a5e07c402c802d00ea1bfc735803d10fe1d3c660403d8a5e0abc0f8803d19a212d4297403d8ad2055c5048a050dd61394275816d17ae002e08b802d00ea1c0438c86ff1cd61c0c6fc8e5d01be44e4164841302fa002c01e803f052e) (ReplayFast.packedGroup 6 0x574098810a8e8b37ac1098745045127a60f489f4860b00b479c830500e92756308828313a927761f384f90b3d275628e8f9d11ad274e1f581510d2a118424949a9836e1e221a9c42106a5268e1bf80371d2126860f880291ce5260e01c84211bcd08560a882149303132c4e4494b8072009238dc3e7076e1c6a10ac6950429251e1f58f4c869307b44fd40098052144408b80090691172610d85710b9124a612c825b070237821a9c14f1c9d0b461c0804912510a4e2368a38832b010c0ca426185260b44130835283c7119c0f1492980623a42006c02d03da01e44a386fb001a376c84c4927816a0a8405d467b83da19ea491c3eb1e3e1a3c2d048df809e0e0482683b11546148485144f789ee17c2053c0a71e8d22b65e2846111571d447f84893809e0e044494895809e0e041e38893a09a39bc51a475b89961d6a442c02921e120fe2708e2909150cae381832b17891d6e3ad883e90d710845e283e502a211847ac8ff1092613542fb475b96da1d6c01489b910d63d6c3d7486b978a13842b38f568eb706f465947439fe210d4396c6091fa513ae26c852881bb0f7c01a85a9001630cc43583df006a037470d800b185a13ac612867303de144a275ce1b185a0df43d28e4d095a30bc8798bc287bf01840058adf00160f7c4358fe118610f7e1ef800b06fa1d6c4358fb90e861cb48778c330bbe13e430e84ea8e8710845e283e509c213e4619872d02a21d0a257cfbf0a250f7e005886b07be2d447f08c51037a320c25784bd18e512be7f08c511f720fec1be81e50ade07b42578c4687bf21ac00583df1b1d105637d861b082a15ac374475b80162d421efc88510d6002c3ad88931f72079461981510bbe1a542d3821513b20f7a449c98113060f7c5b0475b90d6002c3ad8fb916a12216435800b110a07c45a84885a16a2d42435c00b18551fbe0308afe8017132c005474f89ee411a375c0611609002e005883e8a4f159c7e0400b8dd600d42d480dd0016132c65181c71c360fec1be8cd50a4e333a005c6eb1c36002c3a784c519691d3e0058cb28e87159c7f189f90f0611446f4907b09251bae265800b0e9e32cc5b6874303fa1bac505886b19a61fbc667486b82a21a5410a87d08dd71d0c5058a070dd51d0e0148ca30dee1d0a375c3e7007213e42ef839d083a1baa3e8c37f02a21e6c7758bc48e9f2db466a80291e9e1f22005c86b001614be01a80dc8017132c00544af805605441f586950e9e1d7c37484510921002e5b6800b0fa2333a005c86b16da00ac0a8800b03fa1a5406d876d04da1d3c3b4851500ea14bc669400b870e0184257800b19a912be2578ba890d7132c43580350b520e1c2578cd490d7132c0208ca316da048c7c488598dfe39ac89c483f80c22bf23f9c16d011d1fbe136855b18851f0e270907a8f63118c887477788c2122a3a1cf4f1dad1c6e27c839485cf1edc17343df8d2a05440fe83eb0bbe0af42f9899f09e213dc1ef8493083617c232fc3ef03fe00d403f44af99660fec1be8c2b037a2db401a8e1b01ba333c65184af19a243cc293ca7d17ad145e020849787f63f2222bc37d08a60a5e3bb8f1c846b0df478e845321d1005e1f68f9308ce04f400b41c189aa15ea072c09513b90186072806121ba289a030c0e5129e280c0e083f70086018487f80e5143a14346c28795041e42fc3c341c194160392030c0e500c227fa072c0610086437407281c1032a29720e3c1351b19070614b80e521ba33a40e381c101ca437425c8c34838f437466b80e580c2010c07289fd032b0dfc0198e9081cb018486e865f00620a5c0e081c71c36408406e80e50e6e32c46c68e17026a07940ca823518b635ec6c38c031a5a11541e789ec846b12e42568c58832b315c6b884af1add03960e390211c36070414b80e507d236348828115026a06540e5c4b10a2d06561fd837d194606546338da1181a29f46ca419599460fec1be84b51796065463540ab9b1a00c403380ab20c5071e0e081cb052e197c66281c10396197c0e384b91851071e03081c103961c6a0e0c2970062197c021887b104608d40e081c71d76115a0e5c49703960a5c5b841cb852e125c61782970e86010c0e590ff092e33943d88fe30f061e0438b876b17d600040398117024a048c60b852717dd1ec624b829719a1149e21088950fdd125e0e587f3096a125c25883fb06fa3194793856f08a61dda24bc1cb0fe6143424b804321fe197c86e8421178a149c3e181c70fde3eb432884390f611fce02190ff096a30c23f7c043084205445c288de8e87010c3f7854101da1d0c46f47f18996309a3f7c1c7008603fa0e5c061184e132c65940e58086022c018865f0086085c10c824d039607041df80e48f6310b442c475d8a06064c78483b48ea313542bd85f90a011c6e6599019198114f673980011f190cae2708fcc853707c45b4426f8c121a62065c0cb0871097e0f68c9e846f34bc7a340dd83f63022030c061046e037470d90dd19ae094661a84c519c108de018882302823614117807a81bb00c432f871b070e010c86e82370fde0de406e825f1416094212fca411432280474884e90eb9094606e8061046e1fbc70d865f0f6206bc0e3825106f60cac6698ccf19823344286826f0a79037603082370fde0e1c70d865f06f6010c1fb80dd035e071c14d89af06ae)) (q (ReplayFast.packedGroup 6 0x11842b6838902a214122b6c0f316e600b45a28e728a0b409c1c48695092110565ee8b8b20710b1e016837b08aa0b1a1c6c45508290b1e37486fb156d03ce0799027056f05341b640f39c363374813836d026a2f7401a807f03ca04540408cef01e6013c663837d08aa32a45a2856f056a04f60cb877e81e7409c01a807f03ca0db409a8bdd022a386c66e8ca9010233bc044808b02ae083c2b782b5203a34a2040d02701020454079836d16e503ce04080f31862045c5ee81151ccd03ce0798cdd08c2020408a902718c204f4654869519da0e347178cb8827b047460440f3810203cc5b98125181630c2079c115204e0db2040ccd301e62dcc1638c97204e287450c813d19da15c42d481ff0baa006c74080811fd215b432d83e30c4e1e8c0a6869a827b03cc5b982c7192e409c2828cf10bb61fac400857f19ba407c7f3813d19522f743cb82b68aff15a45a2814d195219cc0f78fbb0b09141628284c319b914165f780f381e633b40f880770e2e1e0c669847b968a0ffa1c6c2c7037a325a079c2c7192e409c2b885d508f6167c27080f317ba11b47898f39197103ce1638c970ae2409c2ea847b0b3e0e3450e8a1901e615fc66e856d15ce1414779457fa04e01dc37f8e1d0b6e1a4c1f140f3858e325c2b890270baa16940fe8ca9056a03cc2fc82cb106d11ee1638c970baa11ec0fe8ca90afe2f7471e82b68aff0b1c64b90271ebd11ee1c682c7192e175440f438d858e325c2ea902703ca3fa41c68cf107121a5425f8cdc871b1a2c1c442c7a04e287450c8bcb18620b1c66e868116e60e34605847b0b122f7422a857f0ae23c4c7d0859500ee079441045958ae2409c3808dfd08fa1f84752457f858e33742c48bdd08aa16545e58c310d022dcc605847b0ffa1f7c1118b4519da07dc03b87f90df61c0410686e91bfa11f4335857f0cda1ffc678862d0d5e0da40c685090dbd16265e58c31058e33743408b7318160e341bf85950446409c601447b979630c41638cdd0d022dcc60585890ebe11ec6044c0b823e30265c58bdc8b130e341bf868116e6165411190270b122f74601cdef0ae2081c0f487f88b1310441c682c719ba1a045b9902708f61bec03b8ab703ee009c676839d0ae21a4c789447b858e337422a85950fbe0e341bf868116e62d148138a1d14321ba42b283e3180613847d08ced03ee01dc3818e7b08f61622601c411204e317a1c6c2c719ba1a045b98bcb18622d1465c837b005a2e2c5ee8455023e400437d86ff0e021ba470e8dfd082e1594813838d08fa1384335857f19da1f842cf46818b2a2f2c618902700fa005474e4595979630c481386810b291a4e50e8a1909c23e8469d8cb88d0301c43408451022a2f2c618822303d201dc37d86931806050c10147e18ba61f82601c681058e33748138a1d143220863d187e199e2130c66947a388d211ac1f086af0ba641242d185c70d063e52349cb4519da081c2b487e10dd11a0666982c7205633722dbc38106fe0efc3f245959c4a2dca163cbcb186242945e58c3108c2088c8138b7303d216dc65482030fc60f8c2b685650af233b42ca8cf10f461bbc1638e8717b9165665486bf0cde208474d881f005a16545e28cb88b6f2f2c61884610446409c50e8a190296318424686950d021a4c1038ef3103e0f8c2db85771f1e10142504bef9c362dca5f5c66b0e692e166318ae6968b2e145a28c311797132c6694b4599a60fdc67784c919e212f45a28cdc970b33941fa8cd29673047c5e4489d8fa2337244dc3eb1e912266021808e860f054404a83071379105608f837b2002396c20a8f38831f063c21c42db991a07cc64f42d585b60b5444e889905a6226a44ec2e505b22272064c0c701920222573c37f07ca3f9a572c08b067e0222568c3eb0d12412255bc11f00e51cae08e81f300f11c3e311864c832f1c3c395819695332604527476f8ede442207bc7a5000a380c80340078e2e1f2400380f6949b013c1d849f9806a386c0a08a1e816702cc4fc89fc943f17fc308825504b6109c05d49e99fc61e0c7398df113ab00146f54349806237d218acfb9149902ce50f80b313aa27a418a834901dd0c5650f80b313d227ec50f80b313aa07b450789d5005a01d44c081e30df6376c3818df9134e0ad408e831501a127a64c0814304ae09541b281fd063127564c0898502823cca2b6c5711fcd073e34a8ddc816702cc50f895b039e13840158a99071626143b48515156d073e2b685ff050209d40e78a1912b600ac54c898513d239cc69983f7140228942b885d10a3a2754326855c956f27a403a4a999e6a26022b6c9811e6a26044fa898512b627a40db8e0909623bf4107856d142529f61fb8a7494e7051c841425984b2096c1c090ac816700c405941e38266078a52ec57107d63f9a059c9f9130217fc308825504b603a40598de7028a109a51cc1d100c928d6030805693db095c12a81fb13d928864c08a0584aa096c82b49f993f228124f8c3e713e1281601c8a1f14420dfc12c825b004a013c51a89e9140928d60ca895a94430f9c4c08e25130927e601c8a1f1d520dfc12c825b004a013c03089f903ca26144ad8a059f7228024fcc3e713023aa41bf825904b6009402780610f1626144ad8a01144a00a47f08a1909f234dc12149f189f20edc1cc49ed86ca0c624f5c25704b6) (ReplayFast.packedGroup 6 0x16fc38688eb216a2592386c23d00c20f1236cc283009e3aac1b346cd91020202354c5bf047a17844b58a8d14da2a4a2f4ce2b130916fe0488a248aff231436786a88a73088408442f380521c32053c0a71d6908f65038981047a05144c08091016615f42f4823d16f60bcc6908fa901650bce04880b30afa17a412b8255041a27ec16a86d905e50d2612a825b069108f625e8a0e82ff39ec478412f84ae095445f82dd118102463f18a930cda024413a85ff025e176c32585bf02fe183c305828113da1a640ea8501010208f429c8a2913f619bc409423d84ae09544148833103a217c42e823d05ba1b34422453984ae095429c8839105a21a416e89fa825f024404085bf12b605fc2df8091025e09d414081d7036e201450381b70c1e17fc4c081750a02203c2bf8204825f182c2ff825712be28dc4c08feb145e36343c68147025e28ec34f8a2d135a19cc41d46cd8d9a32ba336c981140d16fe0bf85bf0fc619b22dfc79913010be6003903282ff05fc4a285bf02fe281c4fa89810122183c305828104fe176c10d8fb716423fb435c815d0a56173c2b289c9131a265417c897e939327244b2897112ae0be61be82f90f2927260148fb914de26261fa8e72928b15f42ea80b3146d05fe0bf87e38afa1f3e0598a0682ff088c0488a9300ae05fc021819518e619b454c87131e56022c4d88a57041e0fd400387331c1e208a0bfc2750502088c0eb817f040e20122dfc0610b7d1e6671589f88cdb28d40ca8a4e8b7f28d40ca8a2e8aff22044e48315828e36320bfc6a312b502462ec85d102fe175c0488a07130217442eb85d900ae0c54715838c880715fc1da438d94c212dc52b4315930218441418eab02ca04242df8ed509520f64712424b84ae096c228845520c226da048ca930b56015c04887cf076e293c2648a6081230c540488a37131e2a844b580291d6a15a474d87030cda39ec1c68a7e812314c412587e3131226344a2895306fa0fcc020876f0f2a15a43c187811f8237a46f88f9f0ed619142688d2b0ca60e8c3cc8617080602423f1c7e3144212f44b747e39d6a1c5c3c18795099229e218ac96313160c54527417f8ba21f8c0178a3500863b140ca8a991d2642e40bf87a08fc717442ec8031040e010c3f18e9098f3132464e4c73946a06544c547ab89fa1eaa638c81b0049306629b90c6979f2dbc0f48c92866f0cdc35c433583d6391a199c335066622621eec3dd00492d2e0f48e4692b330644ac8b4b024a2f3a4accc7118310a36146895898e3046c08f8b5e978f0f9c1ce493b809a0222452c3c110a51ce61f7859e835307b439c418183020cd40b9403d866606a401e48a1876e020231dc8a108922292302c123023a2f1a29bc3db0c0910f631c863b0db502be29b8dd11275021e0268217010d02b605780ad0fce3b940d0c43d0fd102b605690f8833b06840ce4c638b7e0882630c57907c502ae1de8043015508de11b8fe298bb11942318c5b9f0a2f1262cc3171e75314e3528cae98a3386432c4c4780563c8c75a4c3d805e01fa033c0430e96019c0348ae5019243120cec19d0049135e26b80249863198435a42bb82a20aea605c3eb08c21a2444d84910822302a60fc689091d24e61ed8fca807f0aa401f48cf99261a8c57f48cd993e0ad45e9481b89ae064a2fdc60d0c0e11ca26ec56908af0fe422b40238046064c306860709ba206a213c60d0bf6109a29bc537119a14cc46745378a7214dc49c43ab954600941d580d5087105360a690829837065c3d747ab86fe3e843d54c179f423f72605c1151cc130262b88f1292170514484ca1d178916560148dd485e32e7457342e5843e023a170c2f105c22422169c2d305da0b9448545898b2a38c42c4891c980709e414580f097df00cc1dc804900d52f7657b86a3836e02022cac6a30b2910561f28414801705d400542bd83fa0af25e5c37d1dc529260ba8a4892a3253c4a84b7386fa3c324f6c14713d91df604a877c968b11a47ac461d832a406206bc5e10c39011602280d6960700547c940cf819e3da24f0c98113c12a4e0598a92943b0dfc775477187c23e3a173c26d0a1a0b9c3b84a1b8cc20f8a50cc15d17251c4e0218712942f1d2c7fb89ee9287159c1fe85b0925f0df461e47e188f21f8248fc1e91ce513de10781e5045113c627884f68dcf1784344899f0dcd01665cd804b043617643918058913b2e6c0278f069043349400a89f09003183428047ff8b8e386438247fd807227c23fcc351195d1f862b390348fbf2a1c3248c5e8f2f083c33b4749925e3a0a374c673195d1b1e20b911a8d2740f448f468195ca08822e0c6111da9165671885950b131b1c2c445958d82246a2c4c6cd128515fe1418611086915b60fb8c8c8103020466945058b8206ac2754081810212c467243cb8e760f2a23dc0951e7510560198095027210847c08307860e441a1efc21b18b90e3686d8a2a8713080444840f39fa23fc2040ccd301e62dcc1ef8b0300520e3465c808119de287450c90f119da11ec3c18717179201d408a83891cce2f7455b889c87bf03cc5b9838d1972105466983b9198e02046778f2b00860f7c6188357192e2f740f48fe3022e1d2220ac38d197240bc3cd8cdc871b334c0798b73010233bc5a28a171436141466e838d082914160798b73005a020467790f119da))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a8c68b8619836e325230ac3690dc9156e884855b1d6915662568d008aaf048c0fc807684c3186413045338446015a06cc0d922150e0626484bf199d0dfe0938ca2834318542998632804307b4645401b8ab2006c010837f00ca3b940d08559003600841bf806500d21fac1c085570d661f9a23bc4770ee916de0168f728ab315643f544a59daa034c25245598b6e15643f248e987c239da469c3491d711ed61a08c6285db079c3da41d586fa0752170c2ed05c10e2e016838a88870f9c73e41138226110a24dc409093523260758aa88b23376c2c847a387b21e8a3b8c3db0ee101be1f9806e8dcf0fac373400d823a00323f6c37d180d078e0f189148fd315f402b47dd853632ea131c2630f0d18ae13d862a85b70b6c5b4444381e22a621c1cf4f00e903e615a80f887030e0c1c087ed089e110c3ee8b810fd123160f48178917f00a485b437f86fe0e041e087e4910311ac630486991d2110c477485d88ce251a137c5fd04dd21360f48ef0905320a454a85c681fb18f431c80fc908b32bc0f98c9c89af182c1f38398870b0e1426b483b998a12b46614839876e382a3bfcabd037a2c12155c37b0efd095e1558256906703c408980af13ad0c3e71f844b089e23d202fc1f100be1f22184c487119104161848104854b0a9411d8372853b0a741878372857f39c403b412b82560afa028c051076920b67a9808e9053171c0d585ca903b0f9c1cb41818ae217442e340c7818e0602407c3e9056d1fde27480808feb0cd45a58b748fc7183c6fb4257833e095a3cec6950f391ec61c685368f57119432d84928f3b431c1c68c188f33036c861470d89c2035a36fc5e30dc91aa689185dd0d511b66321884d10d21b0c42446cd87ca438c20c841f161a01241dc803308ca0eb44948fb30c2516ee2dd86de8d7b07dc73946b1950e192447046a98e9e3f5234fc16122051a5e39d89e6875b18fc31e83ac8cdb1ec4413439587ca118c23288d5072a107c1f0873b0a36137c00f83b08c9f1e0c0f280da8c2317547f4459b8e7610645ce8ff08b1f163c2cd83e2860f00e41f28421060d183e23184f08c173e8460445ff8aa201a22f4c02b0fb116fe0168695218e167c0f28ab28937126c83745ad88c2433a295cca31c3612f4652452587da389228bc4cf0986311227fc15d025a3b447b890d889333b440ae812d1a71125e204849908e511168698b50872704fc5c1438d87c23d147b5436795ca05ca029c0530a4a0ec219fc4e11d6d0ca60f68e72852715a40f786b084ff07fc690427583d2275477a426d87ce00e45e38b450f5505de0bb832884af0cfc5794105820a1c4206ac0d52089095670b8d351b1908f6057811301e2275c12b8125022e294c4de89b081e302bc08989f504aa296c078823d1315096e2b3845684ab044c057857d0166293a089c1130f9d07562b783fb0efd044e50389f5130202644c2898101e327e4057c9f500c202bc0408a0701660c6c038825513ea0c6c0788a07130201d438187b703aa280408990b3134e2894125c15d16410756059804f1fda0edc5cd83b1041e2d3451241138166260403a86fb0ad22f2c50990b31f6e2892078c02912b502be29889f50122183c305828104fe09d4057821b01e23edc7f6852b0b9a1ae40ea83de81e3086c4c080f11fda2992078c531073e0a0c13a80f10c223b542ff864f078a1112057c9f5022626042988a41012217fc1408275153603745328259149a0e4c0ea80ae82270d9c29886d9022615f4059896b14ca2a6c53f826d04962dcc3b6411389fe14c436c836706362a4c1c685170b5a044c12d811f052616fc24b879d12c9125e3dc8497007612b474e89708b7f29d43dc897885270fcc53e41139526024430585ff04ae0a4c4f581130e6e1a7c1ec8a4703f219cc2b485850fea373a2d6c45108aa044c12d451794d625bc7f08ab084b7255c4d98fe11385044e12b825b02250e3653f838d0497092c2298a8489ff0244429438d92d6299428b8a9a86cf27d41b3838d1d5619b21c6c53104ea18441418ed5078a222c4c089e101e21fdc4b543678a620d9c2988091078a214a1b3c283009e2e6c1b3431b940e17a44c040af8c9e02ba048c7e301220c6c50381e51302385c4fc431b9526024412ac1f1130908f604c89fc8377013c0dd40918f9e08f427f85bf0bc60244503898100c209544be90b51c56267212ac98100c2130c510896f216a38ac4c9423982ca3b3a048c23d09fe178c03085bf0122280406e8239149e29842d684c314a642941c6423981ba02644fc8984812308f427f85e30afa0244307860b0bfe095c12a83811fda08e4119857b0d520c6c18c869709123bda354c57d0c1617fc12b82550d3220722f2c04f0a9741342a583b48b5b1e6452744ff940e13fc2be823d0e1a08cc7f680610b7e16b44ad90b5130916b630785ff07d200dc28088d289ff15f404885e5047a1c341198fed148201842df860f0c1617fc13f84ff0d520f0c4c081090d7a1b3449289210b5a2412386c57d047a01842df80910c1617fc12b82550bca1c34354880f130227b444b83710d3e207617489fa901f159c3cc81bd12a638844cd4799931642d44b146a9847a01843548a4e8e1b08f470b80610b7e0a0413f82750506281c3868973216a266a386c091140e260436c8e17130a0244520823d00c2) (ReplayFast.packedGroup 6 0xbda22ec1e50b890bde22d89e7073e27542b3857d07e60df47f1878110c2015c4f08b1105ee3cac6af445b873e27540a0803507e60df44eb89e708b614bc03d81e508ba3384430852b15062f82257cd2715062fea22ec39f00aa12bc22e84ef09861ba2277c56712f214aa22ec5e31149116e29887e913ae279c22d84bd1bbe358a22dc39f13aa050401a886100ae01ec0f28527095e185c25e876f0a1e18dc7f1878313c229443f684ef08b611743bc49d78fd20e7c4ea814113ce27ac4308e2512ca14bc4eb8caa8f8304843e049d780aa0e7c1e087fb19be04845ef496593ae015c5fc8965017d27ae3f484bd1b75279e1cf8e2b13a91fa61cf8f3513a919162d583f306fa1fa452a8a511622191467f49e180ae2fd24ebc0571ac1275626580e48dc731743f0460f87d615c42e884ed0fc240ec307874f0dc526564ca8af88e9b1e0c6f48565029e34842108bc50a6e07943a649cd83f21e0a4e4c5711d5d270e5818b9a8fc715c42e8903b0fc526ce0408cbd1e622c1a3fcc9b30f350d3e3fc8c9d069e322a4d9cf17078926c613c8718935b12c465b49a787da0f8a361c6c310cd1ec62c987b0933b133c25c8cea9337083c6c2499580c232324c9c7290499263651a8cb6931728d45e9497f87d2018461e880f040902ae51a80ab196925f61c387f706f20f0c42849798ab6338a44ec47912dd01661f781ff00b222724b2c9650f051fe61a587f892e700bc0218de31b0925be81d8df3053125ae5b8909516cd259622a8b7281cb039461446e38d2a167a33fcded045512762ea849c81cb25ac072449d83fa19fc7f4424788f211ca0edc49d0dc50396611824712ca03940f483f303b612c43ca82bf185e1e0c08a8e67000e2f0a0edc1db03d21e6c5e283f313020afc08a89cd143a30ca0edc1e907e630cc25883e70fc20afc617846d03b5006e00d8c709103006c440458f8036163a3d5c01b0f551a5e00d869692b3006c71c471980361c6206ac01b01a9067600d819c818b006c06247e1803637da1d5c01b07551cbe00d8f428cb7006c52e44f1803613c211fc01b047d17c600d85f08b87006c2e146058036421a29ec01b1d2111e600d865a87c7006c7f342ab8036385214cc01b07c5027600d809c804b006c01242479846091c4b280e507e638cc0f4829908f20aac7f182bf0f0604542588de918f63d1c73384e1178a256223cc01b0a7a1e541f287831bd212c463f8bc508c213847a84299848e259414c80e515be0ef423c453d897a31da23ccc350f3607a41f98fe3057e1e0c6168de90fc21fb2155cf8d000242da123c96501ca0a6456f8c2318663cc40f483f3186a14f404041f99bd23e7c695845117d5039614c82ab12ca03940de806115c50396155896501ca091c61c81e9059e0fcc1be87951ce60afc3c180051be237a469580071f3e3cfc8038479042204aa072c3f306fa091c62081f90f2a0afc3c1811501ca1812155c2990e5e25bc61389650556363c3ccc6950f311cbe61982ab12ca1cbc34a8c270f331e640f281788e5f0fcc3978c39189a07a415f811f178612c484a8c4e92e33f8c3c182758e2e37c413a472f805a0fcc48f872e8f67079c109856f0f65252e10185a28c1f006c2e883eb1bee183c4a5496f80c22bba155c2ab12d70a640308ade92cb38cc5a842ab9c660fcc6118b51184e25940684197832e0aaa4b2c1e71849258e00d83e91bee1f8c23184651f0a3e9a4afcf8521d9255e00d90971f36010c0178ec50e9629740b9827b051e03243f18a388f43006c76283ef1bee041c3d049458cd20b2a494c3cf150524862ee8eb68fc7006c2b883ef1bee174452e87e30c1e146439c8eb718a206023e0c56f08aa0ad40cb81d48ab719bc864879480ff18f46024059973600542ec805900fe0f6c81d44ed8ae2177c2e4903b0a321f8a14ccc290ab6020402084ed16a23e3461a8fb903ca273414c8921130224542224789878a418a2adc4ed16a200a414c8921185222cc61a855b0c4a111475a455b8b92110c28581e50ab513b614c89211852251461987950f061e046f4876b0f8230b470b81fb052614aa14cc929185106661f987d911621e541e4876f0f12134430d8785033239ac2768299221524864908c2292a711847224921985222fc5a88c290f2a1e043b58d8f124224a43e0c01b07ca30cc78e8d21178a30bc0f284e11fce15947e046458f2a1dbc3c187811bd237c43b581eb0ad234ac5158f9f0c8a4014329861709a21f024a5c2031fb924961a6822c9243308c4a289251852363c4a28921135242dc78b8b5e924324843ca90b71b922d524a2cd8f1852260449489cd12131e6c0a7890892531e546e48c26924b00a45a84921805200ac5aa491580360f9c7408611043617246fb860b0cb62a547c2828b04f20a1423787e68fc7006c2b883eb0fc63b6a482c3ff11e31e0c6f482929167037461447c7803602544a5412d825a4362316c56f04262e7c45941a38346152454a43058d120fac2d381e510060c1419fc3e1067d0bfe2b98f13084d061e316818684d735bc2558d7083431f1c17f81a104d63fe2369c3eb22321b4a477c2b517b523ae23390fa835b106424641a78036069c0d680248fd7006c3828a1b0d711f9e0b9882c8dcb40fc2748af88b7716ec37247e5809e3fb41078b4d07691ace1dc904c8c67)) (q (ReplayFast.packedGroup 6 0xe941d1865309ce138c127863705710e8603783f30a1a3f8c3c0876b074210a444580dc8aaf01845834179897a05e2196cb071e5633a20bcc06f073e0cb40bc8af5192612c464a865b1e56326c0728fe31f1a1e0c000871700e609c43aa41798afa02cc1f9839f0f2a07a47398179057e1e0c00281151be237ac258855715fe336c7338f2b0f662f622abc3eb0aae1f8432d846508c632dc50a8c5a8aaf0fac65e8ce908422f14230858f09250cb605583f30fea03441968af51926326464687950f06001c20a8bd0865b02ac3fa83f30f2a39cc15f8783000a1c5c6f48df10962191466f8e43200e001c79f855705c60cb4095464581561fd41f987e901a21fb43228b048fdb0fcc03780ab0fea39cc3ca87810ed600041d184290962009c3c187e9040e14c41be87ed12a617b440f47ed808614f4673898d142a07e23f4c0ab040e1fd403785310bce207a322c64515f11f164458ba111351ece08b80e4879713f427a83ca8e4713841c5460183d232320ccc34305c901be055819900de0e7c4ea8601130e088c078816502123a7449d8219002a27bc25e8b6f028a2322300c0ab03320332157c4611f6e042411c8f1304320aba2b6c4611f6e26bc445823905323b543308fd28537177c11180f1028a0bda121ccf917162ae20ccc24300de088c0de829b005a066214dc08100de090c03081bd160a177c1c3839f1149090e2658242848b01845804243848a01bc1118833073e0394040829b096215b47dc81e503e212f45088cdf19b6177c27c83e7135e1c8c6e582428adb01842e2429b873e0f9425888a7053600a47dc8625179204540f8856d1e2e339a2b6c461111626bc300429b99f62c02122c08100de27fc1118833073e039405589950ada32d47dc81e5053632ec2ef825f06ca12b41228249196e08644d78dca8adb088c1cf80e5132a02ac7dc829b197615b44d6450f8bb2143a3ccc4c9167d1dee21090508dfb13e42ef822301e20dc437e8921154e3f422b6d07504bd143e10d807f1dc101be055856d16ca1dec2b6850f10b60e7c3cc8c8b00de048c08e87c501c915b6287856d01561ecc6ef8abc8fab3cac2568b708f670e7c4ea80ab06491df62568b6e8ef7015c287477993322eec3b7c1450d511b962ee86fc8b0b15c44a5456d918a143a2adcbcf1ce5143e2ad850f10b5156e2b6850f073e12c464a84cb0ab515b6646850f8ada143c2c28971197916162b6850f12e202042c28cf3117e26ca2c2c585160e0ef43cd859b897a33822b6c39f13aa143c0558b7701022da425e8b6f114e2af47f187810ed602ac78e8cfb16e1143e287856d191a27d4055808113ee12f464986e50c2e2bd401983bd0b35185e05587f51f7116a61cf84cb09622ce40728c9517162f422b6c50f0c2e02ac1f9839f01021ba42d486e5197615b415f84b1196e3cac13880e5022e262a374c4bd1969166e1f283970732107c279859a8c2f02ac04086170dca229c32288bf160919161f9837d0b0a1e544ad895d1399185e1cf86450c2e27522abc1f70aae40948608ca519b642545ec4645917e171625e8afe8a1f143c040839f13aa02ac30b86450b891b962be80b30c1d19161f98abd0f2a12c43c08b710ed61dec4454617877a04022e2c0ab132d16a657c89fd0b0a183c65d458587e600a435e455b99f603922acc20711d9149e0fb82be8a1f02ac5b444ef82a60db2257c50d0f6511de34585ea88bb0c5414a440d87862032055ce1b01550bde344843d0d5102ae206806101560bdc206845d006a0e7c23b83e921da138470b85a903ca3f0c66f447781560bdc206847708ba00d41cf83c3162216a42978d611a4615a40f78fe10ab6214c6b185db1ac911761cf845d0cbe14bc29583f3095d10364f382f7196a11dc17b80ab09de10341cf845d9c5605fa206c40d191a0e7c3ca87871d1e05fc01a81411046361422e807a881b32341cf83c303a60de4428880d036e1b921eec40d07b913be1cf900f028205fa257c90519750d2630590ec85ef0bdc51a834905ee0e7c1f78e2501ca05348108c93194a42ac5ec899b0e610d2617b8349146911de055808086930fbc71284c51c650bde1cf89d50fd202ac1cf82f712fa337a17bc1410fd202ac1c3839f07860bdc297897d0ff632ac0908bdf171612b467342f78fd2015a0bfc4c501c902ae1cf89d5015602cc17b817f0bb238941ed845a85ef0e7c4ea814105ee403c02b42f781560e7c4ea8e2b1e6a32ea0e6c881113a1a6c28c8f9c815705fc1cf89d50282073471280e907b602ac2ec903b11a60632055c57d00ae02ac1cf89d5039a38ac0a0834902fe0fcc1be82f707fe1e0c6f4856908ee34aa055c1cd0afa02aa0e6c39f13aa05fc0e68e2507b6088c07885d908b740ec77042f7828200d45188a17119205942ac41cd897a05fc4f385310c89066e235829882ff0e7c4ea817f033638941f78cf2833705fc22d839f13aa05040cd8f330dd5066e1cf89d51c4a279c0bf83ef10c225920bfc1cd073e27540bf857d08b60fcc1be8ce1033628d4583419b806a050471283d91c5614bc58a84af01d21f540cd877d1c2507360bf857d08b60e7c4ea8141006a279c50f8057162a297c0e2c8231f3607340e289ee82ff0e7c4ea8141006a0bdc297807b03ca13bc0bf85670b0a19cc29544ef85ee116c3f742f7897a) (ReplayFast.packedGroup 6 0xfac3f084631e560e7c762816108761d2c0d181b303720654795816f104609f40e841b980020e7c1df884f1aa906ce1cf83871c3d068e02180710c1e00c429e417b800201dc09283eb0ae20f8c72c8c2a82df00cc074814507a610845e2843307950466731811880ef10dc0008afd00ee0f741f580010ae2068c0b78041010205ec1f186f321ca33420b7c04107d600042b8857d0b5614c42e885bf194607cc0b741a380ee0f741cf87f90b2d01de0008afd03661b1c000847500ee068c01485d10ae23bd437f87011cd637f40dc83e713ba317c789866b08221144263847c83730104000825d189506ce363800115fa00a4000847500ee068c2e880710ae23bd437d87010ed637f465983e713ba317c2218f131e3a19ac208820308a2334423e868b1716047c25f8c1483630574096412587ba020c0008f31036233f4796811f024a2f943898c3a8363020c79885a882df414c3b18c471cba1bec37f81b10c361dac735816f1d42442a0d1c4f91965051e440896e8183051c651408387ba01de16e8077015e0f9c1cf8083018243b4097c5d504363ebc2b8903b07ce1f842e4860b025e139c0d18a950e0a0a2c13c83df0fcd0306030808385ba10da03bc0810afa020c16e85ab00020e7c2398ca3025215d42ea8061043617241e18faf0a161bdc3e98cb300ee1bfc73586fb0ed600040098a0915fa01043b1910b074e06e40d989071226030415945758afa020c0008473194604a416e8f2d19f911ce2be808305ba10dc0fe80010f1632cc0008f6f185510de0008c9087bb000466742dd810215f404182dd0ae90c4e1fc831285bb0e7c000857d010610dc2fd83e70fc201c4111857107ba23642d1859f080e080c34584790c4a0b721eec195008600cc1f387e109ea11cc6fd83dc8bf715f404185a9800207a466780ef0b2f00046594575800207a47618afc88e70f9c2b887e1032a40ec41486631f423e1c23944378102174c2be84370105131e0928c2a886f00040f48ec315fa0b7418dcf2b1b710b7666c8ccf098e30aa011c47300460f7214ec5fb0531076e04a8024825f3e1c14c40838106000466a40838b52020c09781ff0aad04be000839f0636185a07acbdd1915020e2ab814d07de1f8479a857100020e7c65180f503a60b940ed90ed025e174c21b88290fa6020c2ce829d0b3a05341cf857110521f4c0008ca31026202c16b8808853b0a7416e40838d5e198c01a8083026a11cc20e8788825f328c2b88377054a22d42cb859d09ce231c0978574854b18f465141db8002155c07a82e503a60e7c20640f5829a0fbc3f08f35006a15c40218c3d1b0a25cc7628f9b0a7a0874855868101ea174c81d824d03a20a9413d82ad03b605ca07ac3ef21561f840a68ec51c82361410e820f006a010c29e8f9b0002328c79a839f0fbe15d407a86528aeb0fbc3f08571207615d4414860b0e0903d60a68f3506ee0fbc8558c3d194616643da869b0c8a0d3c07a8c9c8c8b0d2c32280f51b391a6e36c8c6e8d030e7c1df46539a22303c3988c688c8b0d2c26389e3105d18f61a78e8518750b7616e88128aeb0fbc82e87390c5211e434d42dd900e0b7440442e58aea2bf2085c72f0d7205ac172801d021518963898f2b08e516a62d481e500020e7c18d8cd50c2f088c000811300b22db22d4c00119aa00042ab814d1946079c64845758d4632422abc00116d90c6e18d8e17175217243c5863d1229139e1428a951c31138e25c8b34885307a401043f387d615c456887ff0fc10b8e38c882c82570b8c09543c983d227a21d0c3a119550e9602183a38d02022a1d0c1ed057d0d6e1f591188647108c7b543219d9241644de42b988421cec7de8ff084872b1c08c8ab8847b0c841918331059907e62b885d30b8d066e1f585d3139105e623080f2815715d40cd406f8ade090a000c0ab000205e455e806f05720f245b48531073e13143de8b6e82f308f4055800102f22dd43ca8783130e26141f9837d146a01845b48b6503f2131415c41f983f22dba15cc0ab000205e43ca87810ed61e0c1f9839f01ca0ae455e9005085212c45b88b7507e60df44458b6f17163f6c5a142458fc21194231895e82f30004055824502f10c9625c80e482f30004055832500de0fcc5bb850d1fc61e1c3db80dd02f10916122834916dd0c960558001048a2dbc1928b770693196c066432580de000405582b91fc22af215cc0ab00020c92122c0ab000201bc11e84ad16e2091402a8987130a14c41cf83c916d20f9c1a44245873e00040558abd02fe02ac00087d4847b000403780ab07e62ddc2868fe11fc62af43c387b700c205e64ed8b64800301bc00087b9022a3ee40f2802913523f841cf8179098a047c072823d057212c431282450f163252122cfb70b5108f65f084b11cce33a20bcc001005201bc4d487b9047a04541cf8fe102f2132c072824505723edc32d8c928573000430b8245073e0004037802913521ee411e8fe1022a05e4127c4cb1f6e0392122c39f000201bc7dc802913521ee411e8fe1022a05e426580e50962079464a878b03e2339a0bcc39f1936289c26584b101ca33a40b28fd7010e0d6c1b589ee800312f40bc806f0fde12c4122846100021bac1f583a10fc2155a000c3f306fa1e540f885690f061e0473987751bd237c4003876b000a00047218583200e))) (q (q (ReplayFast.packedGroup 6 0x41c5c940bd898a1c7a004c00916da008c03b8cc1017a0fac505857d0f9e15c416d87e103461f4465983c7209a293420385be83470024011832900ee330405e82db05ca2db457e8c9110ba2f5c0148ca30e5604740f9870305a23a3c6598925034502f60118329001201dc66080bd196620840408c9116da10ec57e40bd80120ca46488ccf00462bf405e8b6c86870d0c32c4329801201dc84f8cc085b71474027860f0cb6100a168c023213e074c1f587e108c611944a782d10122316a168d09f040622ea122c3c7101900262be80b305a2183c03b82db0046280c16883eb0afa02cc00482451961002603b802305b62bec16883870786002464781d30d46232c2e9865b04bb333425b8cc480132dac093825d0cb62f54072800919890b6e168834905a215f4059860f05a2008c2b882db213e2bd41d6832915f225741f5857d01661b8a1d6c3f50cb62c02194c02d01a21f640f281f309c210ac57b42db85a2427c194802907d615f4059894f0fc2196c2328463075a174c1f981e505b61a54336860085b715f40598c5b05b50fce01484731ce50eb61f587e108c6119432d894f0afa02cc1d68f85191a07a41f943ad87d615c41d643f3931232da194c2d1213e0204014857d016615c432d83290ba60fcc22d81e5085613843ec847387ea1324675445b805239cc1fa8c9508771e5c7f643f38cb60fcc42284b7192a07cc65343f380523ad4739870307ea3a3c64a8633194e249467543298cb6253c1f585710b7e0ca4270838b0ed2145482981e50b4a0fcc2918714886f15c42e8903b07d60a64302874f0335101e2de849b10fd0eb62cf869506530fac2c242d180460b442e242fd895a2c02168c4bd16de00a403b8cc305a20fd484f855a85a312f45b780771986336c1688c931fda083c5e78e09010214740c086af0992338a168c4bd19b60bf47db8ce3099e30b2161c4c31999095e2628c2e849b130c2628c3682ab127c1da4125823e1154161402380c2008c0aa83ef024a0db40a089b918550556011825705a2049c32d824d02aa101c66884bb0347068c66c42d1849a055401182d10d8e333a168c02300c23242126c02316d9055612b8175049a008c65982d102a9095e01183291856093416882568653008c6158ccf1e5636d2126c02300ee3302011c04300c201dc2be80b306520fbc3d0802f06da30f47628d851f36008c3f081410402083c10e824d1c66323c5ea873119410ca62be80b3086e0eb419481270cb6095c21d8be909722f6c08b81a3133910ee2be80b304ae196c3a04329886e0eb421d844300c23cac25e832888772dbc3ea843a8887132c6c7432999b60fd4194443b898a2d421d6c57d01660eb44a3865b0d9a32dc12b84b9184d095e093894f1fe6010c0308256875b10ec265857d0166309c61683ad095a30ba21dcf2b0c3a32dc2568cb4886f01dc25e8cc30cb612c4662442781ca130466143cb8972308a12bcff71d8a3ca41e5808a849b253c126849b04ae074415690430107064c01280a30f21008e6c2821d00c204947cd802f0f420fbc02185710ba240ec1268083135e008a0aac3ad02a90d9e1b380888797251c232849b059a109a0aac5711e261b341e58154875b00cc1d64427928e118c1f5857120860ed42f887151ffe167c7f4862f04060d8c4ba440d974e190c5d6440797ae045c5b643df884e064a1d6c3b9075a135a1eec4db076905f60be85530db90f2e7f9804907ce438c58683b909ea0ebc02983ad080a061c24e82b282ab01242b883e70066438c58683b91e260ebc1d684071f0e2a8c521843502aa09ec31843a7991e079c6504329979e0342189c02d06510b762588d8a856738ec0dccbef03a209ec21a41a383362b4427081e50b6d05be2b887a3053104be870843308c6124a089ccfb02dd020e0218031037101de041807701e3088c05780588107155c03b85710baa03c42f9808303fa110c0008113025e1bfc70e800107ba34c4659412f996630ac5e68cce822701dc07885710baa17cc0418223015e116a078c00116da04bc04180f100ee088c05785d50ae2044c1f384f913ba086c2e487e100fe11e428c846f0c2618a48754113825e000465182b3136a03c403b85c900c2068c28586f702261bec3b582dd062639946aa41a38baa086c0b681a285bb01dc0008d9516460fe40208e9f0b910ace0978083056601da0d1c46d1f5e1f4c437412f81e2049e1f581a281e300045eb80f105ba05540008ca3024e01dc2ea821b1f5e1c2409742dd80ee03c404182b3844602bc2ea857108b504be15a88a281e3196c0784113a0a632ca078c001194603c42b182b3073e01dc11180af07d600042ea85710436172403087e1025e40ec7d78709022612042cf84e7152a0a2c13c87e6856701dc11180af09d904be2ea821b1f5e0fac3f08571025e066c2cf87eb08fe0d0c5e38015011d044e65183c3056a227a057c0af022503c603b839f01e209762ea821b0b921d2c7fb8faf152a066c30240f180ee088c07884ec82f704845a3407782f601dc1ee80011e6a130461541b98a7a264a03bc0770aad008e2e885710532008c32e86630b3e15242e341a388ce1f820bdc07700020e7c0bd8557140e282c3f18963034506ce1e188c28347074c172840c82f701dc2ab8125805e1e9c021853d12ad01de03b812502f6) (ReplayFast.packedGroup 6 0x2db2031c063110e110422389311c2224f2169c207117506fe16981bf066a0202169c1bf05c20b4c1898cb685c3334401982e100920ee43a3834f875e136c1d5433583a60cd44084349947e418c52684d31c090cd630c8b008653132c63e43138fee1e7a17ec7530792362216dc42308361a5a0dfc1bf19290b4e02b8d66837f06fc02b8cb6837f0b6c668800105a60b6c0df878d19a206fc16d88a700022d5c5cc8d8b163600a435e877b00050ba61db851d0e9220e216dccd1097a336a0dfc057196e33440df82e105af0edc02783b10a3600dc46f41bf992a06fc67342d396ae361a0dfccd105a6015c6278b9103ee00046a482d716263fb401481bf16550b5e0008d4917223fcc16342d399a20b4c16b82db00020b646c48b99163607dc85a42db85b60b860008cc485b70f941de803320fe13cc46f42d78f9a00045cc81a383ee068a169ccd100020b5c16982d9876e1d9216bc7cd00020b4e0bf8d7a8347081c40f40f3834603cc38d42c38002323a141c93b13dd0a061a88263842607a413a87da83ff164c76d41f983f2016426484cd18cd03e60f680f883f312ec02c84b7185504c64a78a76824f0e3414c40c782462f2202cc4b319a204c438384b3001201640638127194e0d3416c8ca704c63f8a093c4b300b2049c79a8b7e824f12cc098805917122dc2063ca7316e10166259800900b2329c063834d03e60004163802d20a61c0c747822b041e42cc09340c7994e031c01682db183a06a41078001024f3fb46c440c7994e2fdc680811d00c22c4c15a87b9106e0a0c6a44059826212cc004814b05020b1c161802d02961a5435f8ef50dfe38740fc8b3702c607fc762812700b209e4063870f167907e634a81f921010b1e84883c91ad10a060988009050212cc6808d1b02960b0e1fb802d0d2a07e445841318966334416184b3026221841694131801212cc65b8131194e130c41e83128263002425982c3196e04c425e82c71a2904c6098815d06ca0622161c4b319a212cc00482c305ae130c79a8bae85b33cd45dc42d7994e0b5c16c82db87ee0c4a16cc4c31b6d0b5e2618d5e858712cc53982c305a7130c5d742c7805a07a477a87031d1e1edc16383f70ade084c33f42c781de36da161c2c307ee12cc2b78cb717b60b1c66d42c38966002467442ab88a60dec1fe862c851b25440fe882485071c445c941638d761a9c0b1889883f307e4208853685031afc34a85f3029607f41b289a518623c0c2c4427f84fe1b44364894084ff247436289188217042c14c42578d761ad413b85f90c9509360148988842b218c36288668403253c4df416f88ea05ba0ffc0610749073610a81cc830f18fc0c34181850206020fcc3eb0b7d07360a8879c836715f419a405f8ad2017a0d1c3b70729066e1b886de83030a2c146417b81ca315a0a3cd03096e341a093c86310ce1b044324077908e20dc16b886480b3211c3618864804f00b44a440239946239c0bd8ba28033006417482e1121a0b644884019868a0b4c1744009804e01dc660800907de15c47a680190cb6118c01185d10a3a060470c8059086d041e1a98908803300240a6800900460fbc7a68019009e07e200cc3ef1e9a11b4237801900b30a0c46b402380120534013805900460b940e9800907de3d340838bd71946251415a8808820f0024078c3ef215501660788008804f00242be80b300b21f8c083800900b2196c03b8571198a0fd409382011122054c2158e79004e13843ec8cb0824f01dc083802315f6002402c827f191e1a8c0e98ca1140615f405983ef024e1f844b18bd5128a0ad40d941078012016432d857d01660fbc2b88f4d08c6041c2e88147207613c40cd41078012053400480590cb6008c08382571601041e00483ef1e9a15c402c89c5128a253c02780230afa02cc08381d308c6119432d81a30d4607340ff824d0f1a00dc7c288e10336107c23f864906ee1cec39c904309360aac43f857f041e32bc5f18731186d0936466880883ff0fd432d857d0166041c0d1804f00560ffc3ec878709c23a3c0cd81ff011613dc44b41ff897212dc61b41cd994e23bc40441a3992a3cd41e5410787de3d3432d85710baa07fc308903b15a21c5429187fe80b300240a6800900ee041c02c85d11986280c2be80b307de15c43f0883b110211a472b8739039a1a0c161405980ee041c661802300122bec2be80b300b2323c0e986a3098633342e98810821719a416241078afa02cc0048019001215f405981a302160fbc3978f4d00463aac4a2810706ee09345848aff15ee2b4c57a8671069a0ad40f3891111ba1664487424d83460024755857d0166041c1f78f4d0e5e042c01181d3128a0ddc16d824d0d4632945ec8c2d056a0d2c46042db86ee322c6118bd1069e0ad441742d185fa2bfa12bcf3509722b7a00cc3ef1e9a013c00c81f88347002412b80091e6a068a12bccdb09723cd461641a3895a095a0b7c4c50e49051e2b885d10a3a1ffa085c3ef0ae20a6444085d503fe40ec0b741078ba6051a00cc3ef1e9a11bc238894f0ae22d042e8851d1cae087c7ee873903020b14083810b07de3d3408385d30ae21674341801882df05bc0d141f98a3a06041da8663092d068e2d18e53133d051e00483ef0ae21abc0fc8523028e1a0c39c86210db5006681d815b0a46137c00c807c820f)) (q (ReplayFast.packedGroup 6 0xe4296841d086902e601c90eb10363eb460180b8852b09ec13c875c84fb10745a2415b82b634fa133c0e320e109960b28109127608644e041d9949a013c1f4803720c601f426d81d884bf00e4875881d09f20f120b1c37d02c508562ef828c841b0fa423c83091c6e4172104ccaf096e329a0e2c009186506be1db8a3f09e6418c1f4883905d222040c341638ad20a5a0aac1ef125103a62ec851d02aa173204eca1921a23fb2048c6690531018e35f85d70181011602183ef1f3236141b682210e7e15040d2809c80430834010804500b20da4031408387ca16b2036cb870df61eb2022c06d00660084021804507ca020c1de85ff20fd020e0368045004201640748145214e0242022c02102c601b404181c5035e3cac5568f2b1c561c4c645861d04be07b42568d1b008a341a0e2c06d1c560714036861d1e56020c39b820900023282104c61d0e26082410a825f9e5612b4193421580022e5a104c1f300020afc094811d18010716651806d0c3a3cac0418737041207145d58ba7095e2e520e2cca303e60712104cd6f1b2e12bc6cd41c580da18747958713194612ac6b88da30f823032041cf2b00da187404181c5035f3cac68684ab1a1d020e004806d052a21f430e80030086022c1078823010606bc6248ca28107002403680e91c56208c1048f2b00da18747628f7b1fee1c4c71a874b0012010c01981d11e5e0ab414f801905aa3bfc04141d9814600920e2c0010626341a089c3f505f10246210831080f7044c458406d80f61e9c10a8b69042a071403d87a7004202440368b9303b21c4c388820304be233440b4215838a01ec024802101223cac02b8fed00da2e4c00483eb0e3a01640738689076a10d424d8405091508360b1802083b300841f9805880f7076479a81d9004201ec0b185e6834f0094080c60d032501ee0108d850b7a1d2c7958043005e0504080882302c601ec0e883bf040a09940d341d9804202440e28fed00da2e4c106800903b1083602183f10bce16f42dc83b50936413a0ecc04315ca3fb439f8822838b00840b18e1e834700046614163808600c407490b880b317b400485ea8043068c02c8f31038a00cc01086bf0d6200247958163042907160ec802080b3068c0108f2b00b1068e0e2861d041a068c1ca420d99aa068e0e2845d038a068c7c18266834708340d180210986324a133c20d03460b0a106cc910347068c10681c50c3a0eba106c0e9038a09f41de803300421afc13383b9199e1ac4106814b08421afc35883e511c20d4c88984330566190c4448933088224da159c38d1b3d0836170820d10ee113c47f427d85c21562133c4bf0041076635f831a838b07142648020838b008451a8f2b096635520cfc36306b20a42010cf2b0041063e1428e98830b0f9441f88e082271044188406381d20f42028c417004d00860608f35004101163e084b117cd00860608009004201440228063022600045cc411389620112028c0e900a1018e0608021001203a4028804500c6323c000804480c712c4000800901d2014417e4045818200840228bc501d210847c18983028a13f408980b704fa18e455283a504cd011606080211e6200240748051031e01146d18d711b3e1434080854103b2018c49a40458182008400480e900a2063c79880450a8207642558d971ade1434216893480a30f9c79883b921c62c345f78049083a13d453883b305de0a2c1594045801212ac6cd402180a200840608045030a15f405984b10ef106160108b7100421df4022405180420304004819f16f10086060857d008a02cc0288185193a00845188d01095a1dbc67f40218afa02cc76e82f7022a052c010833e830712c46a4406d80860eec4a7806c80a303040048183030a014464e418581820114004818509620b1a0c2c0450182002402a818507ee0fd41964185805a247c0224183818200240cf8db8808b03041fc8185008600c407481010a8205141e9853d077615542198fd5154a1a7c0c1804506661ca20c2c3f9030a2a1454481c4830b0fe4021803101d2150429e8ec50d3e12ac54040518d1210f4021803101d204042a08145109614f41df91231faa06141af836f0936445402843f981823364004819f808600c407481010a8214f41df894f1fda2e4c572819f02c23a5437042279c0e089a19fc68907d6200c19f85b6837f054462c40c1818206fc2588c90862700042568d0481830c4c06043f386d2212a1e5c00119950ebe0008b6a852f0fe414b41a7834e0ed21d6c00119610446204840b02210306060805719650e560008cc8866b11ec76440c181820c4e25881be8183030466a42d383a620120dcc7271251069e5518a59017503060d3831303a60b941ca81b9018222ec18a820483730c4c0d382e503a60b8416941a786260cd41dc804900660ebc3a38aa3034e06e42028353211d06e652181b8866b0e547158395037e0b840c78334874b1a3430a4335840e0cd447b438d9ae610b44418937089a24b21a9c5fd10010c4e1a982d706a60c4c0df839515fa1e341c64395837e12d4615438d9982137466740c183ca07d40608e7886a72db41a981bf071a2cac38187b7076e29343e6850b19ae013c4a1820f01150e361898afc86a70c4c0df8afd19822db41a8d0e716550cd62168cc0831f10e413d818e86270ef442942e183ee) (ReplayFast.packedGroup 6 0x3a45d881bb138e3804274850b079a1d9c73d86ed099e160429d8bb70cd61904745414b8296022c057818d132d068e1c3825c831b12f466f8ce1031a30b40d184e11fc61e0c38b905303da329406b84cf19c5068e0159116831b000466183871d56097475583870bbe07e40758ce28297022c0a581bd000212f45cb414b8116052c0de89ca829706f41bd85670eb63f8c3c084bd16b63aac50c8baf1eee2d22045c08b02962bd20afc42f0ee1052e0458c8d0116068c0af814b001209520afc1a30116052c000818d1a160004519815f020e34220c6c18d129e041c64c41a38116052c0d982c3001208340d184b11a3108365b281f11d6a1c5c3c187031cf62f142708fe483471f3400481a28367052c04581b305850766485879a836707644a7804f036602bc3cd8421178a326427e84f5143a1cec2f88139028a3afc218836683b32d5c05781a30143253c05041b38002323c0d98b570afa179c06084b7192906ce2308fed1fe20b6428281d30afa179c0d982070ea222ec47e88fb16ca14d401490b31a39068e2308ff108422f1426a82ee831b057c64d414b8116216a04ec14b2225022e04e808b15f1060e1e3832d2099045618b82bc8117027404582b281e707bc295408b811612f404e8e1b15fd022e84f808a817337e46ed80f8814303cc1f284611fe23f4414e408b815e027425e8aff011604540c180a101720bf2050c4210142253c13640a181422cec4bb8adb15de0fdc08b886b0741060e2108955159609b405c411581162f143cd814519f604544a78a1c822b12c459a408b8afa022c0828183178a13845ab818d022a07c411b82bf07ea2cda0c1c4610afa2f145ab88aa820b0a84566408b8afa2f145ab8cfb009e2544045808904f629ec18983b4814304e419a409d813a12f40508e1b0345028604e84bd0142386c65a40a19c3607641db8d8d1fda385c1198b93020a08c40fd8ea9042e013c715820d014220dc43282eb108e20ac28b826082bf2f1469084e103ca08da089c0351ad502760898001013a057c127818282bf427c04e4113813a0a5425e80af0226057c4ea41c588c20004004808f1d4e00545c287931d6a1c0c73d818482bf02bc25e809d052a044c0af84cb0389057e04e80af097a0a54089815f1342132c1fa8c2e82bf253c188846115ce15940af81f117d63b1a0afc15f07fd044e0008009213e143c7db83c5022612c46c34113964205747db909f0f3600046bd811318010a5604e909f075d095e21083e508ce04e41838f40813b12f4057809d16d232d415783290002353c7f187830e2e2f2408a802907ee39cc0f283c3067a35344ea8d4b1a9e0a543738d491aa2190c352885504ae215a19ec001110a353a194c3290fe10cb61f5846106570a642b9832304990ca60008029052a09761e3825c855f2da465a82af0fe10c5e02784f1085e37fc82642af800200a414a82af1a9e35a407584b71ad90abe0148001052a060c0148001052a28647f6820f01d60abc2ef821503f208240d48bfc855f42c43ee8eb4852b3aac0e581090e0e347c10781a917e109764a88a4d209a09ec13c8f0a8397052c1b28fd681d70dc42f1804f1d56254443d86470cc9027625e809d03460ebc4ea81cb01d61ef400086fd04b9072e00083e50ada072c2588d88839700043c990b481d726bc3e282ae819b12c44cc409d897a02bc0e580cd16ae0c5c14a809d01d602e20c7c28b163d03ae4a780ea813b00a404e82fc831b013c01c8421178a14b40c683b514f621fa0c6c039084214b479d818f07690276194804f12a23fb45c9827b06d60c4c1da8e731ffa181c04e818c86530fdc555418d83ca1d5c0a5818c852b02bc5ba8329062e02e64a7804f007210845e287d109fa13d42f88097004a0a5405c4329929e02bc075c95107ca00e42108bc5028a03ac1e987ab1f090c5e5ab894f08c23fc44568fd104d90936230824c853b15cc230894f009e3fb428283b5049b10bc2f8868f091503360e580af019a0c5c126829d186a12e4674424d8afa25445c9827b06260c9c0f8824d19d10c9e48087e4862f00a42308ff10aca1f240f8832a85df11841f2848b1ef22f120c7cbc5031e0c5a066c2ef01990c6e3ad8b768627126c3a142ef96ee3aac3ad8b50853b00a42be83f70eb6111473941cb815e0bbc18981cb12a22864189804f053a337a189ceab0623132c61642ef85de0c442588db686233aac2658c7685df22145da875b16b63aac177415f8f061c5c6f48bc9022a0c42087c15f021d0c461f28421178a1f0c2494309867a16bc345831e85ff108436942fd89620ca2177c4b1064d0b560278b931fda277c5728169020626c2058c03905a9028601b80b10142006c82e42b787d2385c15b820485d30da4343831e85c3039c1da42c78e3a013c4a782c685ab013c4a78fed17262b940b082c793be039c13c83b515461c6209ec11f08aa04f2159c00115f50a86565875b15750a563fe804f05290a7601c89f1053904f62b781ed056a0f3c09e429d84f209ec1f382c705390a5e0048b068123199c0484137809e2b945c98039062e009409b836701a60aca09bc137052d063618c82a103190b1e01c8aa3034e10d214bc169009e399c3e38297056741341da83b70a050a761da852909d60a72085c2c50cce042a14fc3e7015609b417f8b52852f)))) (q (q (q (ReplayFast.packedGroup 6 0x6dc02e81bb0a1614fa009c61b002615f41bd841301b7036c2b587750b6616c432b84d10f1d036e31a86370b6902e67d88ce08133026401e80eb00b6022c05c81150efe036c55d895503fa133c56785e10399036e34a81fd026a002406d878309723f8c59b413589622baa08ac05b013202e408a84c509722cb208ac4bd15d102e601e80eb00b6022c05780b90efe0e1c4a781150305046e0b68b928173016c04c808b01d600f405c84bd031902e684a80b907522aec562811b157102e625e8ae9158a133c79c870d1665026601e80eb0a5e02e401e80eb00b6022c09a8099001207f434a883507fe00043c180db158102660008ac101322c7206bc1fd06121a2c2f0817d01ad04d600084bd163102e601e80eb0a5e03ac84f80eb00b6022c05c877e820b050c80940b9807a03ac04580af070e3aac10a825c807b06cc01e8017017100f600080eb00b6022c082800901ee041405c803d01d6016c045804f04361fcc0a3813509722b1a09ac009037a138a082c001007a016c045810501ca20d4560826916150416045805b01d600f40d980b9026a2b7c0cb8105035606f459d41ab8eb6138a0cbc3eb06a904d605c8271036502e60d98e1b017103a61f6846102fe0a6205cc001007a03ac02d808b06f604d400480e901722b545608b1b16161eec4818b1c817300240cb800906f602e455c8abb04862b1c56584590e1615a41fa83d48173086c43f8157001202e2074c009000203a407bcac1037a2c72074c21b001221fc0748157032e02e455c8ac915960ad42b484e903de360c07b8582817306ac7c481bd0e061bec05c8ada832f117c55f4135807a016c045813509962aec5788ae117862bac0d583f7032d04d600081b3007a03ac02d808b070e02bc0e48ae116162c3c3ad81351955072600081b3007a03ac02d808b015e0724072883504d22b020e4c387026a04140de84cb15dd06ce01e805b034712f42658ae8831b2b140de8b2e828f002455d81bd15dd00f60d18707034614940d180eb00b602bc01e8961031900f601e80eb00b6022c0a384b1158d051e04c81ab160a2c04569800907ea11640a38b0683570474569403d807a068e02d85c4832f11640a3c2b503da15bc0cb4131895a2b1a07fc4bd166103ae02d8af4809b3a7411c8109009a17ba03dc2390262222a02dc05b011601ec02b40cd819a177444a40cd829e1a241f58387129e05fc14c8eb70e9e123c16d84d3037501ee02d80ff000203ac045807b1a0e0c940048001019a05140d181471939068e01586891256123a03dc05b00f631e47f6804f129e03fc00480eb00b602bc34481270e3a0d9a093c3eb08ce04e4093809e80f7016c00480ff019a03ac045802b18f21a2403d40ff81d603fc4d3805b000202bc0d18a3302fd068e07580ff134e02bc4a7817f829e1ec469040ff80b603fc075808b0012000405780e716fa039460584cf1939039e23083eb053215cc4a7804f01ce0c8c12683b481ff03ac02d80fe826311841f582990ae602ac0048fed085e0d0479086b70e7e088444d81ab0c46061c0dd85dd0ab903fe2308145224631e2075c05b10b503361fb83f51a35016e02d8e1b00b6022c0578131099605fc004838701d60394066800101fe068c1e18ccb00121cdc07f83ff01a21e0c0f2871701b63e2434a867d1caa1c1c165885710620b7c6298ca683470e1c2ef81f9199903360bf80eb01ca03340c6c145202625a2075c00902fe03ac0c680ff03461ea20c6c3870bbe07e40c681b3096232020d9c5df0056254441281c903ca397482984110dfe387478a81b283b70fdc1fa8dc28367253c1f584950b263b6c14c851b09021a442ae418d8bbe0c12075c17f01d600241c3825d16a103ae0bf837b070e177c0fc80eb0bbe00243018b6317762f0450c8951051a15bc7f68b4f104a082410781e501e503ae00480eb09622d720bfc4cb08c20fac004817f01ca222c11c8109135e2e84245821911362a7a0bfc387026b253c0c183170bbe253c1f5846105320c8c5a289230b261252098c0af0116016c09a84cb02620e5425881bd16e104c6098817f05f904c60de813102ff25440a5c145202504d62658134826304c45b0413580b6022c01e80bb826230ca01ec4611116059475589ab028a04244d78e9d019e06245d08015007a02ea098c1bd16a103fe2f0830481e7116480a407780122dda02dc05b029612f432f8cde80b7022c057805b00ee427c0bf909f0a1e03ca03bc00100ed03ce2be897c80ef427c661405b829614bc045814b031a083402d8001070e02bc03b813101e60f2c0278fed01fe085c0278035026a025449383df03b503ce00080351996034e0278b9306ce034c1ee895880ef3f8c478852a80b714bc015883d2082000402d80af19c206cc2b38fe30a56330c66d80810f0603cc7f68b93096e37a46f88513041e085c0b48ce30cd6077c1ae85e3056201da106c4bd029614bc0008ce10ace3f8c2958cc30f0603cc0278fed1be20d5c10781df056a2f620c6c0af0116052c0c684bd10c206ce1bd8ce10ace3f8c5ec896719b5063674e8015021208640b28e2502820f6446489ab0505052e045814b031a12f400481bd19bd0636045814b031a2dbc84f8001095a2e620c6c4bd031903a610d804f01d221fa0c6cfb70002086c004838717662d6c5cb804f10fe) (ReplayFast.packedGroup 6 0x1bc0278655014202e41f68ecb0292058424d8435209e101449c40a380de0334037805b014602841f6803d0afa02e4765832702c2126c21a872d05310286058806f80b60b5c009808b044600f42be84cb08ba039202dc05b00de013602683b700063fb43e68a4d041e142c01e80fb16ed01be02d80a100dd02e600987f08143016c5ab80a10163004c37440a3802632f2050c05b1d5626044a7804f0026022c01e82230afa00dc1f481af076e0e5c1cc827d0762138427988d50a4211ac23c8193053200942b28667014a028c73c81e5040a160c18e87af068a0d1c11582130b35016e001800116d6016c85289d480b7016c000842680b7016c00980011c5612f46a3405b875e000e0018013011600f40fb802900ea1c5c3c1807100b6088c2be84c9018202842eb875307fd028600082dc800701c405c805b009a275401e80130116059400180a107ca118411c888b07c6170c2b283d7038a012c2e040a1800212f4661400396561c5c3c180010afa12f42648003017e36042d68d9280b7004c0458223009a1f3416c404d8026000465880130fe201340098cbd0a3a12c42648cb70daa32fa026c01301160fdc02d403d800202840268afa8007000c01e40a18002013466480a10162004c0458001009a088c07480cd1f4e00dc1c486a303a60e9c2c580010f1a269c07284b9198903a6058804d1e2e0332058c001009a00246658001009a20ec050804d0002330c02680b0819b004c1d640b187ee00047f18781029a43cc6508bed17a9028602680cd0026022c026800112e22daa04cc505053101de00989710115013603b804d160901de04c804d00ee253c08385c480ef013403b4099809a02cc5828077013202844a7803905fe0764069409981d2026403b8009026e0024009808b044602c2074c00901d6004c045822301b601dc04c894f053e42547d080e903ca209c23b8c1681d32af416482be8133004c04580e901d600247f6820f013103a611184291579026606d80130116088c0748099000a2cc4467874481d71ff403b40e9813239cc56240db87ee2c1a04cc0130116088c1ff8c490f0603d438b90bb157901de0098af8809b01dc026809901b6039e009808b0446095206dc077149601dc7558ab4813301dc027804d0026022c04c8d25017b088c3fa82070d460b4a04cc01301163fb40268077041e013c1118ae50eca1cfc1db85e7017a20440db8098817b2efc33b8dc481332ef40148dd680ef01dc02680b30026022c1118009009e3fb45728039058d01de03b8eab009a253c25e8107062101de004804d016602842cd80a10026022c1fb84bd07922dba037c0131d561fc2026c0130166013465d806f002626b2037c94f002612f40748cb4809b004c0598cbb0026022c004804d212232f402dc3c916d1013600480130116088c07380130116013425e8fe31ac501363c187171d822da201ec029123d004e02680eb007a14bc000805b01d6026400980f680b7004c299805a809b14cc009c001009a004c57d404d809a004c14b404d809a053405e804d07de08fc0378013007a084c56f8ad30e622bda037c04d017a01dc01e83f700260dec00b821315a601bc57b4077809a02f4004857d016601dc0098b00817b004c57f80db002602f479a804c81b73aac00981a2809b013400480130386004c06d8abc80f71c940b784e4809b02641118009009a004c077897b0afa02cc1c3807b09622cda077c04d0026002407f406f83ce15bc079404d80262af4037804d0d2a00b47f1864f21650136009804d0afa02cc1c3809904462554037807b158e2afc1f58fe30f0612dc6f88acf0d12447c1768ab8809b013404c406f8026036c562813101b6004c1bd8ac51fc61e0c1fb806e81b725c404c404d844600b421490b28027013400980cd800202ae0048cca80ef0fac23082990ae602ac0a4912311d2388c0af401380ee053400940778026253c026811500b601dc1f582230afa02cc0048f35047e053c0bf8377053225146568cf7186a2f841a687ca80ef15f40598115002601dc08a8013006a15f40598009070e033203bc94f01d1004e0098077009b016c1fb85e909c2045401588b10822036c2be804d03ca0aea026cfe30f0e1edc747878300560fdc458804d0bd1036e02d811501de273c06d40ef80b6004c07781e716cd01361bd804c822b04d40a684bd00b604541118bce826b016c08a84bd03ce329208ac009022a03bc128411581de12f400980091e6a2ed2077c05b01b700ac2be837b07ee3f8c2f488b10f061e1c74787b7009b186c2b7804d08021dd2026cdf1042621b44ed82290a6a036a009c05b03d203bc0098115009a039208ac02b2166000400484b91b12302c2678d92809b004c004804d0e6e0342026c05b001203bc111804c81df016c0f4805b002625c4000800901de3602009c05b03d2016c72e84110172013c00983eb0446002408a8fed026a1a541ad88030e3a11841b3413581a20fd4264802b001204d42658c7e826b3fb4107804f18160d5c65781a91841045602d8eb50dfe39ac72e8411188e138405c894f0026088c2be80b300120e1c03d80d107ea132422581db00ba1b946de40b992e2016a009c01300b607a40048eb50dfe387405c401380b63fb4107802b070e0fdc7f185e911621e0c3c387850f6e1bb473580130a62)) (q (ReplayFast.packedGroup 6 0x1ff415280811c1229140924129825203ec0ae812d03d20ac475a87031bf23fd2094c11f1cca022a08ac2bf04a204a408a8e2b0009045602b817f02a601140e4818710c217d408a87a508aa24bc0c184ab1d5605f2094c2510d26017c03b8021000600a40948819039904a6094802900f21c0c73d82c280a307b402842bf80be0afc79a8004857f0944010807700fa000c109822d005206a415f808284d703ac5c5826a845b07a401483fd08a63c6c77a80111d5907d60fa822c85d7055407d42d38ad20b4a172c5f713a106be3378673035d0b7e03b84ab01050b763fb808a85b3050c80542d788ce0a62123c24705310b56233829906461b4a065c43301960f4a114c73304510ab601880ed055a01920d6c4b5098206b2169c1ef0cde161a168c3db0af215dc5a9839c8593045c07d42c7899a13040d742bb88560c8c15d42c38bea07aa15fcb8b01f5018e004806281f3047407c418184f2060215ec46f081d0ace2ee82f6855f395435a86630915041e27e842521d5008e02481068003000401142a580020b92150c0010549094e0008252853f0004206426b800209aa14ec00106fd0a5e00086f6852b00042b1428d8002278a141c0011b5909ce0008da884df00045464269800225b2130c001137509760008a9684ab000454042518002328a127c001131d09360008baa848b00045d44243800231b211fc001154108de0008ac2846300045ac422b80022d1a110c001175908560008aa48423000454e420d80022a22104c00113c908160008da683fb000459341eb800233520f3c0011ae907860008da083bf00046d741db800231aa0e6c0011a2507260008cfc838b000468641c3800236620ddc00114fd06ce0008d96835f00046ce41ad800236520d5c0011749068e0008da4832f0004633418d80022c920c3c0011ab1060e0008d4482ff00046a9417d800235520b7c0011ab9057e0008a4e82a700046ad414f8002368a0a6c001165105260008db0828f00046874137800230ea09ac001181d04c60008c6e82570004632411580022fca087c001182103fe0008c1281f700045eb40f7800226da07ac001181903ce0008c1481df000456b40eb80022ffa074c00117c9039e0008d1081cb00046cf40db800231a2069c0011b5503460008a8e819b00046bb40c5800235c205fc001162d02f60008cc0817300046b940b380022e52058c0011add02ae0008d028147000453440a1800235e2045c0011965020e0008cd080fb0004648407b8002336203bc001199d017e0008cd6809b000450340498002282a022c001171d00f60008ba6805f00044c84007800230aa002c00116d9000e57e8001800a0004026800300c2132c001802100be002461f81e901a239741fa841118fe12f42648c7711363222000c005000201dc00180610042017c0048b77005e0fbc02290ab01a50016002803d005a375c003403d8092001c01e80030446017c004807b008a292203dc049000e00f4002837b07ee3f8c2b787830f0e1dd45b78e8f08aa114c139896b1685012670d805f07d6001c01e8001000a0dec1fb857d01662dac7f1894f0ade1e0c3c387751d1e1144139829916ce0c8c34a81510a6d00f6003822300060084072805f0afa02cc0048b51005e020a002c00512e2001a002c03d000e088c03d80030042017c2be80b30012001407289d916aa011401783ef01a60b5403e403d9c360122003c4cb000e00f2041c0451b0a3e6c163407b82ea00142628c7480ef02ac02f40758326009202fc075009b013426580030446017a03aca3500050136003804c80bf008402f406f8a5e14aa02fc005184d01360028c8c809300145b440478e8e00cc02483b9069d00f600180378042308a009c04710360312002c0050006018401089d4800f018400140058c3a000e002801300062be2002c04d000a0fd40018b0100de33ec00185c4800b00040018afb00de05d403b80831ce211d4009808b006e00f40fb8075000a0ffc3c18df11bd207dc2b4800700bd01de0378077006e000c01e82d1097a132417c8b330dde2b62037c0770f9a253c01e857d130201bc03d8b8515ce15dc177405f80be078472182110255020e050803680ef000c06d808300ee00da050c0130116149c01e4083806e000c01e80a10f3212c425e8b371662059476780830fa6043c17c8adc806f00dc026c00100062bea01bc003006e2af4026878d00df000c25884cb15d5013600182d0806f00dc0018abd007a15f402680a3129e013c4d18b8520ba11841f48735091a189c0a9806e8147013c74e807b8006068a026c04f1d3a00f402689a70e9a01ea050c003038501ee0018fe30385013600184bd1662004c045803d1fc61e1c3db87831bd20fdc0f58a2b0426276c29a8c48806f2284001803d0afa00dc3e68349159100de001804d157a00dc16b8892809b000c009808b0446013416c8ac8809b013c0018e9d009a132c576404da09a013c4d18a3f1f66418c0c383e908d60a6433084791d3a29340018b570a86151436d807a8007000c009808b009a00f42be80bc80b70f9421a849b03590136026805b0026022c0db80030446074c122406f88c20bc439a842f12a609ba026c04d007a15f4073405b80060202026c03d0afa004c045822308ba110a001c00300b600045b5804d00b701bc066805b0146) (ReplayFast.packedGroup 6 0x3ec0078082804f001470d800d003b004c004801b946a022a009c01b032a00cc021800d006e0e5c1cd83db0026019c0138068802700cc01b839707b6018400d800d0012418c3fa82070736007476281950086019403580130b9e172c02386b3211628f4029805915163de418782a70b75004e019801b001a00dc021839b00ca00241a9806120c61fd410380131daa21a2035c04300c208746f2406580663fbc310850900d500de030801b00260034004897f0fea081c1dc81950066010c3a58ae5006e0194024829101da021c43a88f9089a23ca043c08710e6111c47a4087888210fc43c40658c720ab4148401d8036003416f86af00c2008400e82c7097e04aa01bc0cf034e3b52013c5512075004e4d780c9051609ec0198061008e00dc3c880130aa631540e840138066011c01b80c90f22004c1de8026806f0a2c06a81010865004e147828b050e09ec0ca803300260e6a013c2a30ca1006e00d86ab003609ec46d8fad0ca1006e01983e5072e0ef487188db032a018402180370512006c21c80650d7e021c013868920ed021e1f290e300660e5c1de88db050a2a5414481950086087c0cc85cf07c213542458685057101961f290e300660e5c1de88db006e0a1454a804300c20164032821f03321732032c03307ca0e5c1de86b100c20164871804311b600dc00d8021055e0ccc13f80c10261006e142846121aa05c425480cf003500de0308021016a00dc032841502e5019601983e5072e0ef446d846111363fc424584d50d0a140201bc0b507ca438c46d803708c23b4c44d808703823fc201bc3e521c610e401b806100420194003825100c20d2c25a8146817f0184010800680cb00cc1f28397077a236c03080210086035c05f85530c42142403240d79dda19d41b940c1896a068a05ac06100660f941cb83bd0d620164010803705420ddc48b8449123100de01983e5072e0ef403080211d8a00dc05a805901ae05b41ad80c081af01840108ec502e611841f28aae816b1a34883877702e500de1f284ef00660e5c1de806101ae00dc05a864301cd02d6030803307ca0e5c1de88db09c2065401080b50c8609cc06880db01de1f4410240ef83ee3d1c3d7851509664094072816d026902d62708009016a190c10240b580c2008432180db14561ebc28a9025060e04d201bc3e500660e5c1de84ef0d7e035c26680330d62018402c83e509de06540108209006e07a405a88fe81af018401084cd046102fe4208849087e210a05ac7d1040d02b60cb875b029d024e3a581651fee099a044c0090019021e304846b010e1294250408788d6198414c406d816a02dc0498b8c806b07c40e640278bce030200ec2c70261003603b80ad001a01b432f801d10c2009a00ec0270a5e094401a80611c56050408983c103ca021c00e81650e6e0baa00ec223015e022404688c9003a012c10c8233045e0b8c2af80fd01a1021e141810f0f82079a036c4c11fda083c5c981570cbe14bc03681db010e046c16f408784a207bc5e1829d037101b611180af12a20504809405184620c6c122400d801a02b2017c24d01ba02ca013c4c1002322cc121400d801a0452005c197029e002c062400d844602bc0308011004e0d940068a1902ba2e2c09682c1010e2704108825d04d2083412d80a2801b00341c38011004e0d9411180af00c201440368245049a00bc11b856704ca05f2036c14306ca01847eb873700da0534141814f09ba0332036c06d09560632036c0bf0ace01b408f80eb08ae03d2036c0bf0052094c06b80c506fa01b206bc125017f078411a81e680a304144a8402789320944030802702123aac1078051048a093411580b307f60552028c25100a200a40fe814d01de07c43e080be80a301440d48819021d009e1288027048a093411581ab07fa0552013c25100c2009c0a680ef031a0ff409e40278052009c39b815301ae0a0c0aa80fe82a707840aa80f481af15bc09e845701d5009e7f6820f0956009a028c1a901fd009e0d480f48023003401c801102860d940288143044602bc0848165135e0604464821900920a42008c499001a00e411180af002200bc25581ab0212059474e89af0302086400e871901c60dac0c5401180c2000c12880290022042410781a901f50046014800104a207b403c86fb0022164407f401184a207b403c85150df6094c0ea80110b2203d2008c56f04a207b403c87031bf20ff433d813d002209ac51181dc801b009c006405181ae36e2013c4ab02860d947eb8082801b094424c8001001a09340288152801b01840458417001a3ec43af802703da0012013c0270b2208aa006c237001a03ba056c0ad00ed05fe0f98ed6801f14440078f76815b02b408a412584b602f208ac4c1000d02b603b8115024a02b40bf417d833e38ac0c1845702f9067e0598457035505fe02b808b062a0012056c125022a0084001805f00fa02b484a822d010502b603887f51d6a14540a1802102fe02b407d80bd08aa0752056c0710fea081c09480390286013c4a78259076e293482684db0a42146c06a83ab004a067c13e8fed06720c6417480a5015a3c0c187417f8bce0a940e9888f023e03ea094c0570115049608a812514e60012092c05f00fa04540108003024a08b407d90950105049609480290042115455b8515024a075405e412583d2))) (q (q (ReplayFast.packedGroup 6 0xfc0288b9b027607ec84e405180a2001201fc03f203e003203ac00b013a0184001801510c2057450c81ab044200f40598b2105ce0932028c0510496014403f827100e901fe04e90950f7d01d604e800904ae022c0de81e10966077a028c071007f01d401f815d00a2016c25980a280a30bd4006403f801a119c0c8400b844602bc005850f001a1c1c005c03f00a201fc03a84b3001501fe04e80c10291016e04e813101520522028c04f007e0234052809d044602bc03a801700b6179482683b5076e151c28d85210a9a022c05a807f010a049c02881bd20b6077a042c08d044602bc243848305b501fe03a809d0d76005c0468223015e1e4415e82e506760dd4051827f096a04c202dc0a5013a01d400b803f00fe177c5c9805102d210d474185fd0c12205434c813f00b6029c045407f80ea2a8c04e803f011a029411180af0122086404b8815010a10d46e5809311d6044403f83030491024e09c80a4810b119c0b48093010a1a8204bcaa308ce3a0c0b480930d4204fc242810a812301d4551803f011a029411180af012e21fc21a8e8302d6372c04885210402027c04d8814813f1b4c052409b8c1217f404e869900fe4192048c03f011a088c057809710fe05ac6e5860d0bfa02942338a4d076e024440a858f0a0d02462fe80a5013a00fc0468223015e157432682a90482205430681ff00ff18242fe869906160e4a01fc09d0436176401f804f0a3a21fc32a8a910b9900fe05289bd007e176410d809d014a119c03a8091013e270c0308003060609fc050403f8bb2086c04e80a508ce01d4048809f0b9615e41ed85cd00fe002411180af0c3e153c5ce8699013604fc1c9803f0616090204fce4b0686238a048c07504361764052809d0192030c04880a5013a027c387827714c6042c4de40c380ea02944e1809d00c2000c050c131034608842ca80a0812301d410d85d900fe029404e8223015e030c06782d70af20cdc2e6851f01a20cc41628361012103464de80a4819f01d410d85d9014a0274064c3db0b96392c4de40c38bb2030c36786cb1231030e48d86d1127d029603a80a48183037405040b5844602bc13b8219040102a63ad81de814b1efc04ec075013a029405440ada05a06ca054c1ad025612ac0cb40a7837a07aa052c09d002e02940048257011602ec12b808b014a002403a80a7037a1f5a053c0610006095c045802b002e029411180af0bb6086c03f809700ea06ac6ea80b3009e056421a8e830c120cbc19040a5802e119c04e8075044602bc09c912300a20294104801103b6013c0de808b07ca3fc4248848d0d1a19e434284190c261364061810c814b01d404e801708ce04e489184b5014702b40f0409d82ba0dc4590800d0266062200bd01f002d025e13d828702d220b2049c16913e5024639e882c811b009c06e8210810f081c3fa888c810b0c34766407584e200340b68b2080d707dc05340698242006e0f7801a80cb1fac2c4405d836e017472f81f48097024416640378d1200da00fc1e90426007a019d0a91885007e13a8228803300ac73a40159d560054006801f1116006400a89af1a7a00ca00fc0150472003200cc04d00320054006846102ce00540b2893b0a7100660b28015001a3b3c3568ecb08c2007c2538eab06e2072c0f18fd7135e41c476a913704a21c24054860d113615ec105829909120062023c07d000a0204179805e803f0594251800d002b011c715801500d20f64533838100f500560028f2b1d3a005403480470012007c4d58fb70fea0a645338003171600a402582d109c201ec75a870300ee28340f5404b81ee2a4c0dd823f023e01aa00fcfb700fa001479580690006002423483e11102011c74e804f003e005403a804b04aa06ec0e180b10e4201940d94075801211a41f08b8b01ee03ac08782610e42019409a404b9e56000c0148e9d00762adc37f8e6b20da002423483e11102011c74e801f002a3cac025825d15260194102404b9e56000c0148ab70e0639ec23483e11102011c74e801f002a05940fb804b00ea3f1c0428065097e08fa042c4bf0429019646a839d07322d4c03284de80eb011c74e804f1e5609bc87680d109c2383404980d280973a74025804f1da901ae2b4822480d33edc32d80570116222c32d84611d3a012c027816507ca3b545d085fd013a394424540678c1a025c03a40658a4614641e240479f6e002409440438d7e016445d40378b4e079482988030dfe0f8470e87230b3d00ce35b817100650086030802080370ad400d40359c360222011c00900460032012c71d010a0d9c1d18103034a0092019c341011900c602782e0803b00c4001801d04a200cc0048a350116203c0024033801a386c002403180060184007801d04a200cc0188421001a00240f48034806300c4021800f011628d40f28049001200341f584230a7a0aec34a815105ea1244232873b070a029411e40338006003c20880330006003c21081b480673974045402d8f36022a00ec003003a06d2013c94f0145007670d806100fa0d2c007801d0842022a00ec00500c201f451a800904c6017a00dc5690526115460d400f803a0184007807c802706a478880f8801f01840108007001e009c02f828100f5003e009801b001a1b4c013800d00260184010801b1136001c045805f05923e2437d802d0ade) (ReplayFast.packedGroup 6 0x247f68b93002e009c01c8bc50f36108412c8a1d04da009200cc02b0052003c0ba801d1fda083c0278ae51726005c0138057011600d401e82510696010400c824480830d2c0f4822702fd00f601c825910d606fa01ac01d007a08147b18b2a8057003c351801c801f02fc0158075001d00ae0148017016605ec00a80210e0e031400180eb08b20f143cd818306f6015c00487371e360332007c029002e009c00780350042010450283e50842076403f802b20a201643ef88d1053e07dc0f540418052003c01a8021008e00f4022804100ad011e014800f006a00840fb808d0082020201ac1e90461003e0078f830072096401a400f8052011c010800f046243dc04540478102023c020c00300520024002884d00bd00d60158029100a005c01380110fa200d2014ce1b011201dc0478e2b0229008e26080608033037c02e4017802e006401180788033006400240178116015c00b80198052006400380130082022c00e8049009a011c37a871702fe2cac12887d103d5011e00c800705f60072020c01d00822164760801c8053003400c8007003a00a40388383001201f200cc0210006011c0a280630116014478e842d0ee61be403580190822036405b4019802a0e7c02b80090e6e00840018041003101ae031808b00ae0e7c028842d004200540048737000601040358411003101ae031808b00ae011c0e7839f008e018c045805707d6051400a806b087218ac097406b84a20e7c02380630116015c0a28c1f00420f0470d870700d6014421680fb023a22a2035c015035612cc110406380c6011c5e284e10072386c0a28021000600541cf801300920134002872100d6020402f84f309f6032c15c4063808e012402681d903d5011e041808b0042000c031805700123cd4023406380260054028807b00c6003203dc083011e0024045807b00ee0aac02f408f80ae022a046c057030d020e7158005010602240f5408782ba056a041c021000600540098351010500b60ce802c8017002c043402580160092018c00b006101fe00588e4808f002c02340438016010a03ec00b0fe9018e005806280f3002c15b407580160a92039c00b1939015e005805680df002c38e40698016277a032c00b03990166005805880c3002c0e2403f801604da01dc00b01d100d60058202805f002c055402d8016075a015c00b03a5004e005807c8023081c005c02f001200b400a808d001a088c057800b02f20184136825e801700bc004802d002a0034015800b011600445e18c0b099a03ca008c02f001200b400a808b011a003411180af002200d41284011805a0054015807100160a54017800900c2000c01481ed00f21c0c37d86ff1bf2376c73580130076013c89c8010806b0fac1f1832313a500b60178009001a00b42ef80350d1201a40178009001a3c5c0164035807e00bc01685df001200341f58223015e00d403784f90b4201cc4a682890c72085411d806480e727741f58fd1091501be01a802f005a177c034c1f900f500d601a802f005a002414d800c80cf0514159403f806a00bc01685df001200341f58223015e0f84231803f13ba167c0fc84f10c72066c10a403f805e00b42ef8009001a0f842f98251001600d423282cb010600ac344847f09021a4425980f3051a047431d4035805e00b42ef8009001a0fac11180af011a00d41f0874f007e167a01ac02f001200341f58299005e0024046800d044602bc01f8323006900fe01780830012003400586950d120944259803e806b00bc004800d07d6122a016c02d129e00bc004800d07d6088c0578061006a076402dc3c700b500d60178009001a00b44a7804f006a088c057800b01162f142108107007213d439d85f11d7e019c2188279050a085c3f3402d806a00bc004800d00c20f140164035801603ec0308387078e00bc004800d07d6016c01780090106003439b8035028a02f40308003005e00240158083001a00a40208f1d085a39d43b684110e2e1d841c584e10dae094414b86f080b741345268fed1726126c04c403f81e600fc0984035805e002425a8010805f00bc01a8051802a020a01ac007006a00ac0f580710eb6017a01ac4c100ee00ac0f58061000600a401a811700e606f404587031cf601440138223015e016c037803900d101be017808280d30f9423083e3170a15940c2405b83d607c40154051801603ec0038061000600ac0148050805f016c05e8035005e07aa02dc223015e016c84f89510296003202dc4b5000d014608b8f5c807f00ac03080030232031a01ac00b01f500be22c806102c6000a015c017000a07ac70d800b01f601dc034806e802f00d4002400b802e016c03a800b001200bc5c9805b00ea005c04e8221046205b425d81aa80170184001801700a2016c022802b001600f404e8221007e094412284e905a5016e0288017013a016c004824b011602ec03f816d037a077c25d81e080ff00fc128805b0012092c00b8051011602ec0918061000600a403986ff1cd6086c87a808e80b7005c11180af00fe0574046800d0122021402d4091801a014403f815d011602340b68017044602bc04280a3097602ea042c3eb05a901fe764800c80a301440ae8b210e0e0032028c2570149005e0e380f1007e0944005809d00fe005c34e805080ff03c40f54051835e0de416e885e807f)) (q (ReplayFast.packedGroup 4 0x3a0c21a858d08120a62001c14500022d5c00a800703f2000c03980af0565000e79a8009001a0fac001823f006e093a001cf35001200340a2870706f6008400180150002005c01386a90346052411080f307fa116478d400780021ff400a81f90012057c0b780670019001600087cd16ae0032000c001001e001400b8007017200bc058817b00660072003c0130002003c0028029000e3fb4107807d0016008c70480ac801700fc70480da800f000400e80068003004c02b808b0052003c00685ab002601f40108003002e009c01c801904b2007c00082cf0286006c10f821d01c601b4212838f07220094025815d012a021c2b082d9005a148c03a801105460c0443888b51172002c45b88bd008622bc07081a10eb205da012c017004e006401c82590052003c006801b043a087c0718001028601b420e801f071e10945ce8015002606c4123802506d236e2012c011063d006e7f68018800300647f682510052004c03e80210006003c002820f09fe00040128e0900c2019400d803a804b00540d984ab01c9007e01c8019001e003400a8a4d209a422c02981930755006600b80bc800b00a400240138112003e009800f003a015400c87bd001e007400b8019017206dc01480b30306015c004801f019900660078175003a015400c83eb00b6) (q (ReplayFast.packedGroup 1 0xc40c7849b0655000e002808b0112015a000c001000600243e6808e800700340008b57011e05140008015009e000c2a5800702c201bc43f400787d6) (ReplayFast.packedGroup 0 0x19009a00045c980050116015c00183eb0012005c013808500d2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29433 : (runProg 6 (evenMask 217) (s29433,get4 s29433 0) p29433).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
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
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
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
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 42, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [24, 58] 1 0 (by decide))
  have Z5890 := (m.poolC false [12] [24, 58] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [24, 58] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [24, 58] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [24, 58] 0 1 (by decide))
  have Z5930 := (m.poolC false [45] [24, 58] 0 1 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 46] [58] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [58] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 45] [58] 0 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 51] [58] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [58] 0 0 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6653 := (m.poolC false [45, 46] [24] 0 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6655 := (m.poolC false [45, 46] [58] 0 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6669 := (m.poolC false [45, 63] [24] 0 0 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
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
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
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
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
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
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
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
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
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
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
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
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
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
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h18 h21 h36 h38 h44 h48 h56 h71 h72 h74 h82 h85 h103 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u10 := (R u74 Z459 74)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have good : Claims4 f s29433 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z4764 u8 8) u56 56) u72 72),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1141,(R (R Z6366 u18 18) u82 82),Z1141,Z1141⟩,⟨(R u57 Z2070 57),Z7364,(R u57 Z2070 57),(R u57 Z2070 57)⟩,(R u121 Z2935 121)⟩,⟨⟨(R (R Z297 u69 69) u72 72),Z5026,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R u91 Z1384 91),(R Z6608 u104 104),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2365,Z7482,Z2365,Z2365⟩,Z3194⟩,⟨⟨(R Z644 u5 5),(R Z5505 u56 56),(R Z644 u5 5),(R Z644 u5 5)⟩,⟨Z1527,(R (R Z6801 u18 18) u82 82),Z1527,Z1527⟩,⟨(R Z2589 u82 82),Z7647,(R Z2589 u82 82),(R Z2589 u82 82)⟩,Z3376⟩,⟨⟨Z809,Z6042,Z809,Z809⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6979,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R (R Z2774 u38 38) u56 56),Z7785,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4811 u8 8) u72 72),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1196 u85 85),(R (R Z6392 u18 18) u82 82),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u74 Z2161 74),Z7397,(R u74 Z2161 74),(R u74 Z2161 74)⟩,(R u121 Z2974 121)⟩,⟨⟨(R u74 Z491 74),Z5129,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u91 Z1423 91),(R Z6626 u104 104),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R (R Z2429 u103 103) u112 112),(R (R Z7513 u18 18) u82 82),(R (R Z2429 u103 103) u112 112),(R (R Z2429 u103 103) u112 112)⟩,Z3210⟩,⟨⟨Z681,(R Z5774 u36 36),Z681,Z681⟩,⟨Z1551,Z6855,Z1551,Z1551⟩,⟨Z2630,(R Z7689 u104 104),Z2630,Z2630⟩,Z3517⟩,⟨⟨(R u91 Z970 91),Z6234,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R Z1786 u36 36),Z7008,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2801,(R Z7809 u104 104),Z2801,Z2801⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4850 u8 8) u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1249,(R Z6502 u104 104),Z1249,Z1249⟩,⟨(R u44 Z2227 44),Z7434,(R u44 Z2227 44),(R u44 Z2227 44)⟩,Z3052⟩,⟨⟨(R u27 Z522 27),Z5352,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1476,Z6722,Z1476,Z1476⟩,⟨(R u48 (R u44 Z2448 44) 48),(R (R (R Z7531 u18 18) u82 82) u104 104),(R u48 (R u44 Z2448 44) 48),(R u48 (R u44 Z2448 44) 48)⟩,Z3265⟩,⟨⟨(R u74 Z708 74),(R Z5870 u56 56),(R u74 Z708 74),(R u74 Z708 74)⟩,⟨(R u91 Z1597 91),Z6917,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R (R Z2673 u36 36) u56 56),(R Z7711 u104 104),(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩,Z3572⟩,⟨⟨Z1021,Z6285,Z1021,Z1021⟩,⟨(R (R Z1866 u104 104) u108 108),Z7036,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨Z2845,Z7846,Z2845,Z2845⟩,Z3840⟩⟩,⟨⟨⟨Z183,(R (R Z4896 u8 8) u72 72),Z183,Z183⟩,⟨(R Z1330 u10 10),Z6566,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u101 Z2304 101),Z7459,(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R u121 Z3142 121)⟩,⟨⟨(R u44 Z585 44),Z5452,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1509,Z6782,Z1509,Z1509⟩,⟨Z2541,(R (R Z7555 u18 18) u82 82),Z2541,Z2541⟩,(R Z3314 u112 112)⟩,⟨⟨(R u71 Z755 71),Z5988,(R u71 Z755 71),(R u71 Z755 71)⟩,⟨Z1643,Z6943,Z1643,Z1643⟩,⟨Z2698,Z7756,Z2698,Z2698⟩,Z3633⟩,⟨⟨(R u21 (R Z1067 u5 5) 21),(R Z6318 u104 104),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u101 Z1901 101),(R (R Z7318 u18 18) u82 82),(R u101 Z1901 101),(R u101 Z1901 101)⟩,Z2900,(R (R Z3991 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4787 u8 8) u72 72),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1145 u85 85),(R (R (R Z6371 u18 18) u82 82) u104 104),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u121 Z2102 121),Z7369,(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u121 Z2940 121)⟩,⟨⟨(R (R (R u71 (R Z348 u69 69) 71) u72 72) u103 103),(R Z5051 u56 56),(R (R (R u71 (R Z348 u69 69) 71) u72 72) u103 103),(R (R (R u71 (R Z348 u69 69) 71) u72 72) u103 103)⟩,⟨(R u91 Z1389 91),(R Z6612 u104 104),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2375,Z7488,Z2375,Z2375⟩,Z3198⟩,⟨⟨Z660,Z5587,Z660,Z660⟩,⟨Z1534,(R (R Z6805 u18 18) u82 82),Z1534,Z1534⟩,⟨(R Z2593 u82 82),Z7657,(R Z2593 u82 82),(R Z2593 u82 82)⟩,Z3443⟩,⟨⟨(R (R Z827 u72 72) u112 112),Z6054,(R (R Z827 u72 72) u112 112),(R (R Z827 u72 72) u112 112)⟩,⟨(R (R Z1734 u36 36) u38 38),Z6986,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R (R Z2779 u38 38) u56 56),Z7789,(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩,Z3696⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4832 u8 8) u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1224 u8 8) u56 56),(R (R Z6398 u18 18) u82 82),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨Z2170,(R (R Z7402 u18 18) u82 82),Z2170,Z2170⟩,(R u121 Z2978 121)⟩,⟨⟨(R u74 Z497 74),(R Z5149 u36 36),(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u91 Z1427 91),Z6654,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2434 u103 103),(R (R Z7518 u18 18) u82 82),(R Z2434 u103 103),(R Z2434 u103 103)⟩,Z3235⟩,⟨⟨Z691,(R (R Z5783 u36 36) u56 56),Z691,Z691⟩,⟨(R u27 Z1559 27),(R Z6861 u104 104),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2642,(R Z7697 u104 104),Z2642,Z2642⟩,Z3524⟩,⟨⟨(R u91 Z979 91),(R (R Z6240 u18 18) u82 82),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1799,(R Z7013 u104 104),Z1799,Z1799⟩,⟨Z2805,(R Z7813 u104 104),Z2805,Z2805⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4856 u8 8) u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1253 u72 72),Z6512,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u48 (R u44 Z2235 44) 48),Z7444,(R u48 (R u44 Z2235 44) 48),(R u48 (R u44 Z2235 44) 48)⟩,(R Z3099 u108 108)⟩,⟨⟨(R u91 Z546 91),Z5372,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R Z1497 u85 85),Z6727,(R Z1497 u85 85),(R Z1497 u85 85)⟩,⟨(R u48 (R u44 Z2452 44) 48),(R (R Z7536 u18 18) u82 82),(R u48 (R u44 Z2452 44) 48),(R u48 (R u44 Z2452 44) 48)⟩,(R u48 Z3274 48)⟩,⟨⟨Z712,Z5894,Z712,Z712⟩,⟨Z1617,Z6926,Z1617,Z1617⟩,⟨Z2677,Z7736,Z2677,Z2677⟩,Z3589⟩,⟨⟨Z1033,(R (R Z6294 u18 18) u82 82),Z1033,Z1033⟩,⟨(R u37 Z1878 37),Z7298,(R u37 Z1878 37),(R u37 Z1878 37)⟩,(R Z2855 u103 103),Z3861⟩⟩,⟨⟨⟨(R Z190 u72 72),(R (R Z4901 u8 8) u72 72),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u27 Z1362 27),(R Z6572 u104 104),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u101 Z2313 101),(R Z7464 u104 104),(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u121 Z3150 121)⟩,⟨⟨(R u74 Z602 74),(R Z5465 u36 36),(R u74 Z602 74),(R u74 Z602 74)⟩,⟨Z1513,Z6787,Z1513,Z1513⟩,⟨Z2553,(R (R Z7559 u18 18) u82 82),Z2553,Z2553⟩,Z3321⟩,⟨⟨(R u71 Z761 71),(R Z5997 u104 104),(R u71 Z761 71),(R u71 Z761 71)⟩,⟨Z1648,(R (R Z6949 u18 18) u82 82),Z1648,Z1648⟩,⟨(R u37 (R u21 Z2710 21) 37),Z7761,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3641⟩,⟨⟨(R u21 Z1098 21),Z6326,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u101 Z1938 101),Z7344,(R u101 Z1938 101),(R u101 Z1938 101)⟩,(R Z2909 u104 104),(R (R Z4020 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4795 u8 8) u56 56) u72 72),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u21 Z1150 21),(R (R Z6380 u18 18) u82 82),(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨Z2117,(R Z7374 u104 104),Z2117,Z2117⟩,(R u121 Z2944 121)⟩,⟨⟨Z406,Z5089,Z406,Z406⟩,⟨(R u91 Z1393 91),(R Z6617 u104 104),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2379 u112 112),(R (R (R Z7504 u18 18) u82 82) u104 104),(R Z2379 u112 112),(R Z2379 u112 112)⟩,Z3202⟩,⟨⟨(R Z669 u69 69),Z5661,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1538,Z6842,Z1538,Z1538⟩,⟨Z2613,(R Z7663 u104 104),Z2613,Z2613⟩,Z3451⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R Z6072 u104 104),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1752,Z6996,Z1752,Z1752⟩,⟨Z2786,Z7795,Z2786,Z2786⟩,Z3763⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R (R (R Z4839 u8 8) u36 36) u72 72),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1229,Z6456,Z1229,Z1229⟩,⟨Z2211,(R (R Z7407 u18 18) u82 82),Z2211,Z2211⟩,(R u121 Z2982 121)⟩,⟨⟨(R u74 Z504 74),(R (R Z5273 u36 36) u56 56),(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1447,Z6666,Z1447,Z1447⟩,⟨(R u48 (R u44 Z2440 44) 48),(R (R Z7522 u18 18) u82 82),(R u48 (R u44 Z2440 44) 48),(R u48 (R u44 Z2440 44) 48)⟩,Z3246⟩,⟨⟨Z700,(R Z5807 u56 56),Z700,Z700⟩,⟨(R u91 Z1580 91),Z6872,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2647,Z7702,Z2647,Z2647⟩,Z3545⟩,⟨⟨Z995,Z6254,Z995,Z995⟩,⟨(R Z1814 u103 103),Z7023,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R Z2829 u56 56),(R Z7817 u104 104),(R Z2829 u56 56),(R Z2829 u56 56)⟩,Z3820⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z4862 u8 8) u36 36) u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z6545,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2276,Z7449,Z2276,Z2276⟩,(R u57 Z3106 57)⟩,⟨⟨(R u91 Z555 91),(R Z5412 u56 56),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1501,Z6764,Z1501,Z1501⟩,⟨(R u57 Z2490 57),(R (R (R Z7541 u18 18) u82 82) u104 104),(R u57 Z2490 57),(R u57 Z2490 57)⟩,(R u48 Z3283 48)⟩,⟨⟨(R u74 Z716 74),Z5946,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨Z1626,(R (R Z6932 u18 18) u82 82),Z1626,Z1626⟩,⟨Z2686,Z7740,Z2686,Z2686⟩,Z3603⟩,⟨⟨(R Z1037 u82 82),Z6305,(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨(R u37 Z1883 37),(R (R Z7308 u18 18) u82 82),(R u37 Z1883 37),(R u37 Z1883 37)⟩,Z2886,Z3873⟩⟩,⟨⟨⟨Z247,Z4937,Z247,Z247⟩,⟨(R u27 Z1369 27),Z6590,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u101 Z2322 101),Z7474,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3174⟩,⟨⟨(R Z616 u108 108),(R Z5472 u36 36),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1518,Z6791,Z1518,Z1518⟩,⟨Z2568,(R (R Z7563 u18 18) u82 82),Z2568,Z2568⟩,Z3341⟩,⟨⟨(R u71 Z770 71),Z6010,(R u71 Z770 71),(R u71 Z770 71)⟩,⟨Z1652,(R (R Z6954 u18 18) u82 82),Z1652,Z1652⟩,⟨(R u101 Z2729 101),(R Z7771 u104 104),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3649⟩,⟨⟨(R u21 Z1105 21),Z6341,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R Z1957 u104 104),Z7353,(R Z1957 u104 104),(R Z1957 u104 104)⟩,(R u57 Z2918 57),Z4616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4802 u8 8) u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u71 Z1182 71),(R (R Z6386 u18 18) u82 82),(R u71 Z1182 71),(R u71 Z1182 71)⟩,⟨Z2148,Z7384,Z2148,Z2148⟩,(R u57 Z2953 57)⟩,⟨⟨(R u65 Z443 65),Z5115,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u27 Z1402 27),(R Z6621 u104 104),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2420,(R (R Z7509 u18 18) u82 82),Z2420,Z2420⟩,Z3206⟩,⟨⟨Z674,(R Z5747 u56 56),Z674,Z674⟩,⟨Z1547,Z6850,Z1547,Z1547⟩,⟨Z2621,Z7679,Z2621,Z2621⟩,Z3472⟩,⟨⟨(R u27 Z945 27),Z6084,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1761,Z7004,Z1761,Z1761⟩,⟨Z2794,(R Z7805 u104 104),Z2794,Z2794⟩,Z3786⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R (R Z4846 u8 8) u72 72),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1236,Z6469,Z1236,Z1236⟩,⟨(R Z2221 u108 108),Z7424,(R Z2221 u108 108),(R Z2221 u108 108)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R u74 Z509 74),Z5322,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R u21 Z1461 21),Z6715,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R u48 Z2444 48),(R (R Z7527 u18 18) u82 82),(R u48 Z2444 48),(R u48 Z2444 48)⟩,Z3260⟩,⟨⟨(R u74 Z704 74),(R Z5853 u56 56),(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u91 Z1590 91),Z6879,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2662,(R Z7707 u104 104),Z2662,Z2662⟩,Z3550⟩,⟨⟨Z1009,(R Z6263 u104 104),Z1009,Z1009⟩,⟨Z1848,Z7029,Z1848,Z1848⟩,⟨Z2836,Z7836,Z2836,Z2836⟩,Z3830⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R (R Z4878 u8 8) u72 72),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6552,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u37 Z2291 37),Z7455,(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u121 Z3132 121)⟩,⟨⟨Z565,Z5432,Z565,Z565⟩,⟨Z1505,Z6773,Z1505,Z1505⟩,⟨(R u121 Z2525 121),(R (R (R Z7545 u18 18) u82 82) u104 104),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3305⟩,⟨⟨Z728,Z5969,Z728,Z728⟩,⟨Z1635,(R Z6938 u104 104),Z1635,Z1635⟩,⟨Z2692,(R Z7745 u104 104),Z2692,Z2692⟩,Z3616⟩,⟨⟨(R Z1041 u82 82),Z6312,(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨(R u101 Z1891 101),(R (R Z7314 u18 18) u82 82),(R u101 Z1891 101),(R u101 Z1891 101)⟩,Z2892,Z3881⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u38 38),Z4963,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R u91 Z1380 91),Z6598,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2339,Z7478,Z2339,Z2339⟩,Z3187⟩,⟨⟨(R Z639 u5 5),Z5485,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1522,(R (R Z6796 u18 18) u82 82),Z1522,Z1522⟩,⟨Z2579,Z7634,Z2579,Z2579⟩,Z3359⟩,⟨⟨Z783,Z6022,Z783,Z783⟩,⟨Z1658,(R (R Z6958 u18 18) u82 82),Z1658,Z1658⟩,⟨(R u101 Z2740 101),(R Z7775 u104 104),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3665⟩,⟨⟨Z1115,(R (R Z6357 u18 18) u82 82),Z1115,Z1115⟩,⟨(R u37 Z1969 37),Z7359,(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u121 Z2931 121),(R (R Z4753 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4769 u8 8) u72 72),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1142 u82 82) u85 85),(R (R Z6368 u18 18) u82 82),(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨(R u57 Z2076 57),Z7365,(R u57 Z2076 57),(R u57 Z2076 57)⟩,(R u121 Z2936 121)⟩,⟨⟨(R Z298 u69 69),(R Z5032 u56 56),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u91 Z1385 91),(R Z6609 u104 104),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2372,Z7483,Z2372,Z2372⟩,Z3195⟩,⟨⟨Z645,Z5507,Z645,Z645⟩,⟨Z1530,(R (R Z6802 u18 18) u82 82),Z1530,Z1530⟩,⟨(R Z2590 u82 82),(R Z7652 u104 104),(R Z2590 u82 82),(R Z2590 u82 82)⟩,Z3378⟩,⟨⟨(R Z824 u72 72),Z6044,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6982,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R (R Z2776 u38 38) u56 56),Z7786,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4814 u8 8) u72 72),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1201,(R (R Z6393 u18 18) u82 82),Z1201,Z1201⟩,⟨(R u74 Z2162 74),(R (R Z7399 u18 18) u82 82),(R u74 Z2162 74),(R u74 Z2162 74)⟩,(R u121 Z2975 121)⟩,⟨⟨(R u74 Z492 74),(R Z5134 u56 56),(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R u91 Z1424 91),(R Z6627 u104 104),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R (R Z2430 u103 103) u112 112),(R (R (R Z7514 u18 18) u82 82) u104 104),(R (R Z2430 u103 103) u112 112),(R (R Z2430 u103 103) u112 112)⟩,Z3211⟩,⟨⟨Z685,(R (R Z5775 u36 36) u56 56),Z685,Z685⟩,⟨Z1552,(R Z6857 u104 104),Z1552,Z1552⟩,⟨Z2632,Z7691,Z2632,Z2632⟩,Z3519⟩,⟨⟨(R u91 Z971 91),Z6236,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z1787 u36 36),(R Z7010 u104 104),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2802,(R Z7810 u104 104),Z2802,Z2802⟩,Z3799⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4851 u8 8) u72 72),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1250 u72 72),(R Z6504 u104 104),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u48 (R u44 Z2229 44) 48),Z7435,(R u48 (R u44 Z2229 44) 48),(R u48 (R u44 Z2229 44) 48)⟩,(R u44 Z3069 44)⟩,⟨⟨(R u27 Z524 27),(R Z5353 u36 36),(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R Z1494 u85 85),(R Z6723 u104 104),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u48 Z2449 48),(R (R Z7533 u18 18) u82 82),(R u48 Z2449 48),(R u48 Z2449 48)⟩,Z3268⟩,⟨⟨(R u74 Z709 74),(R Z5871 u56 56),(R u74 Z709 74),(R u74 Z709 74)⟩,⟨(R u91 Z1598 91),(R (R Z6918 u18 18) u82 82),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2674,Z7730,Z2674,Z2674⟩,Z3574⟩,⟨⟨Z1022,Z6286,Z1022,Z1022⟩,⟨(R Z1867 u104 104),(R (R Z7293 u18 18) u82 82),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2847,Z7848,Z2847,Z2847⟩,Z3841⟩⟩,⟨⟨⟨Z187,(R (R (R Z4898 u8 8) u56 56) u72 72),Z187,Z187⟩,⟨(R (R Z1331 u10 10) u18 18),(R Z6569 u104 104),(R (R Z1331 u10 10) u18 18),(R (R Z1331 u10 10) u18 18)⟩,⟨(R u101 Z2307 101),Z7460,(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R u121 Z3143 121)⟩,⟨⟨(R u74 Z592 74),(R Z5460 u56 56),(R u74 Z592 74),(R u74 Z592 74)⟩,⟨Z1510,Z6783,Z1510,Z1510⟩,⟨Z2542,(R (R Z7556 u18 18) u82 82),Z2542,Z2542⟩,(R Z3315 u112 112)⟩,⟨⟨(R u71 Z758 71),Z5990,(R u71 Z758 71),(R u71 Z758 71)⟩,⟨Z1644,Z6945,Z1644,Z1644⟩,⟨Z2699,Z7757,Z2699,Z2699⟩,Z3635⟩,⟨⟨(R u21 (R Z1068 u5 5) 21),(R Z6319 u104 104),(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R (R u101 (R Z1904 u69 69) 101) u103 103),(R (R Z7319 u18 18) u82 82),(R (R u101 (R Z1904 u69 69) 101) u103 103),(R (R u101 (R Z1904 u69 69) 101) u103 103)⟩,Z2903,(R (R Z3992 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4788 u8 8) u72 72),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R (R Z1146 u82 82) u85 85),(R (R (R Z6372 u18 18) u82 82) u104 104),(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨(R u121 Z2106 121),(R Z7371 u104 104),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 Z2941 121)⟩,⟨⟨(R (R (R u71 (R Z349 u69 69) 71) u72 72) u103 103),Z5058,(R (R (R u71 (R Z349 u69 69) 71) u72 72) u103 103),(R (R (R u71 (R Z349 u69 69) 71) u72 72) u103 103)⟩,⟨(R u91 Z1390 91),(R Z6613 u104 104),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2376 u112 112),(R (R Z7501 u18 18) u82 82),(R Z2376 u112 112),(R Z2376 u112 112)⟩,Z3199⟩,⟨⟨(R Z665 u69 69),Z5596,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1535,Z6830,Z1535,Z1535⟩,⟨Z2594,Z7658,Z2594,Z2594⟩,Z3446⟩,⟨⟨(R (R Z828 u72 72) u112 112),Z6062,(R (R Z828 u72 72) u112 112),(R (R Z828 u72 72) u112 112)⟩,⟨(R (R Z1735 u36 36) u38 38),Z6987,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2780,Z7790,Z2780,Z2780⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4834 u8 8) u56 56) u72 72),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1225 u8 8) u56 56),Z6449,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u44 Z2172 44),(R (R (R Z7403 u18 18) u82 82) u104 104),(R u44 Z2172 44),(R u44 Z2172 44)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u74 Z498 74),(R Z5187 u56 56),(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u91 Z1428 91),Z6655,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u48 (R u44 Z2436 44) 48),(R (R Z7519 u18 18) u82 82),(R u48 (R u44 Z2436 44) 48),(R u48 (R u44 Z2436 44) 48)⟩,Z3236⟩,⟨⟨(R Z694 u10 10),(R (R Z5785 u36 36) u56 56),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u27 Z1560 27),(R Z6862 u104 104),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2644,Z7699,Z2644,Z2644⟩,Z3525⟩,⟨⟨(R u91 Z980 91),Z6245,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1811,(R Z7014 u104 104),Z1811,Z1811⟩,⟨Z2806,(R Z7814 u104 104),Z2806,Z2806⟩,Z3814⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4857 u8 8) u72 72),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1254,Z6513,Z1254,Z1254⟩,⟨(R u48 (R u44 Z2236 44) 48),(R Z7445 u104 104),(R u48 (R u44 Z2236 44) 48),(R u48 (R u44 Z2236 44) 48)⟩,Z3100⟩,⟨⟨(R u91 Z548 91),(R (R Z5378 u36 36) u56 56),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R Z1498 u85 85),Z6728,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u48 (R u44 Z2453 44) 48),(R (R Z7537 u18 18) u82 82),(R u48 (R u44 Z2453 44) 48),(R u48 (R u44 Z2453 44) 48)⟩,(R u48 Z3276 48)⟩,⟨⟨Z713,(R (R Z5898 u18 18) u82 82),Z713,Z713⟩,⟨Z1620,Z6928,Z1620,Z1620⟩,⟨Z2679,Z7737,Z2679,Z2679⟩,Z3598⟩,⟨⟨Z1034,(R (R Z6295 u18 18) u82 82),Z1034,Z1034⟩,⟨(R u37 Z1879 37),(R Z7299 u104 104),(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R Z2856 u103 103),Z3864⟩⟩,⟨⟨⟨Z191,(R (R Z4902 u8 8) u72 72),Z191,Z191⟩,⟨(R u27 Z1364 27),Z6578,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u101 Z2316 101),(R Z7465 u104 104),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3158⟩,⟨⟨(R u74 Z603 74),(R Z5468 u36 36),(R u74 Z603 74),(R u74 Z603 74)⟩,⟨Z1514,Z6788,Z1514,Z1514⟩,⟨Z2558,(R (R Z7560 u18 18) u82 82),Z2558,Z2558⟩,Z3322⟩,⟨⟨(R u71 Z764 71),(R Z5998 u104 104),(R u71 Z764 71),(R u71 Z764 71)⟩,⟨Z1649,(R (R Z6950 u18 18) u82 82),Z1649,Z1649⟩,⟨(R u37 Z2712 37),Z7762,(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3642⟩,⟨⟨(R u21 Z1099 21),Z6328,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u101 Z1939 101),(R Z7345 u104 104),(R u101 Z1939 101),(R u101 Z1939 101)⟩,(R Z2910 u104 104),(R (R (R Z4036 u8 8) u56 56) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z4797 u8 8) u72 72),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u21 Z1152 21),(R (R Z6382 u18 18) u82 82),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u44 Z2119 44),(R Z7375 u104 104),(R u44 Z2119 44),(R u44 Z2119 44)⟩,(R u121 Z2945 121)⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z5090,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u27 Z1395 27),(R Z6618 u104 104),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2380,(R (R Z7506 u18 18) u82 82),Z2380,Z2380⟩,Z3203⟩,⟨⟨(R Z670 u69 69),(R (R Z5668 u36 36) u56 56),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1539,Z6843,Z1539,Z1539⟩,⟨Z2616,(R Z7664 u104 104),Z2616,Z2616⟩,Z3462⟩,⟨⟨(R (R Z878 u82 82) u85 85),Z6078,(R (R Z878 u82 82) u85 85),(R (R Z878 u82 82) u85 85)⟩,⟨Z1754,Z6999,Z1754,Z1754⟩,⟨Z2788,Z7796,Z2788,Z2788⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4843 u8 8) u72 72),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1231,Z6460,Z1231,Z1231⟩,⟨(R Z2217 u108 108),(R (R Z7408 u18 18) u82 82),(R Z2217 u108 108),(R Z2217 u108 108)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R u74 Z506 74),(R Z5275 u36 36),(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R u21 Z1449 21),Z6669,(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨(R u48 (R u44 Z2441 44) 48),(R (R (R Z7523 u18 18) u82 82) u104 104),(R u48 (R u44 Z2441 44) 48),(R u48 (R u44 Z2441 44) 48)⟩,Z3247⟩,⟨⟨Z701,(R Z5811 u56 56),Z701,Z701⟩,⟨(R u91 Z1584 91),Z6873,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2649,Z7703,Z2649,Z2649⟩,Z3546⟩,⟨⟨Z999,Z6258,Z999,Z999⟩,⟨Z1815,Z7024,Z1815,Z1815⟩,⟨(R Z2830 u56 56),Z7833,(R Z2830 u56 56),(R Z2830 u56 56)⟩,Z3821⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R (R Z4864 u8 8) u36 36) u56 56) u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z6546,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u37 Z2278 37),Z7451,(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u57 Z3111 57)⟩,⟨⟨(R u91 Z557 91),Z5415,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1502,(R (R Z6765 u18 18) u82 82),Z1502,Z1502⟩,⟨(R u121 Z2516 121),(R (R (R Z7542 u18 18) u82 82) u104 104),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3291⟩,⟨⟨Z717,Z5954,Z717,Z717⟩,⟨Z1628,Z6935,Z1628,Z1628⟩,⟨Z2688,(R Z7742 u104 104),Z2688,Z2688⟩,Z3613⟩,⟨⟨(R Z1038 u82 82),Z6306,(R Z1038 u82 82),(R Z1038 u82 82)⟩,⟨(R u37 Z1885 37),(R (R Z7310 u18 18) u82 82),(R u37 Z1885 37),(R u37 Z1885 37)⟩,Z2887,Z3874⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z4957,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u27 Z1377 27),Z6592,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2325,Z7475,Z2325,Z2325⟩,Z3178⟩,⟨⟨Z618,Z5473,Z618,Z618⟩,⟨Z1519,Z6792,Z1519,Z1519⟩,⟨Z2570,(R (R Z7564 u18 18) u82 82),Z2570,Z2570⟩,Z3351⟩,⟨⟨Z773,Z6014,Z773,Z773⟩,⟨Z1653,(R (R Z6955 u18 18) u82 82),Z1653,Z1653⟩,⟨(R u101 Z2732 101),(R Z7772 u104 104),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3651⟩,⟨⟨Z1109,(R (R Z6353 u18 18) u82 82),Z1109,Z1109⟩,⟨(R u37 Z1959 37),(R Z7354 u104 104),(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u57 Z2925 57),Z4676⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4803 u8 8) u36 36) u72 72),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u71 Z1184 71),(R (R Z6387 u18 18) u82 82),(R u71 Z1184 71),(R u71 Z1184 71)⟩,⟨(R u74 Z2150 74),Z7386,(R u74 Z2150 74),(R u74 Z2150 74)⟩,(R u57 Z2954 57)⟩,⟨⟨(R u65 Z450 65),Z5116,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u27 Z1403 27),(R Z6622 u104 104),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2421,(R (R Z7510 u18 18) u82 82),Z2421,Z2421⟩,Z3207⟩,⟨⟨Z675,(R Z5748 u56 56),Z675,Z675⟩,⟨Z1548,Z6851,Z1548,Z1548⟩,⟨Z2623,Z7680,Z2623,Z2623⟩,Z3508⟩,⟨⟨(R u27 Z954 27),Z6086,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1762,Z7005,Z1762,Z1762⟩,⟨Z2796,(R Z7806 u104 104),Z2796,Z2796⟩,Z3787⟩⟩,⟨⟨⟨Z88,(R (R Z4847 u8 8) u72 72),Z88,Z88⟩,⟨Z1238,Z6470,Z1238,Z1238⟩,⟨Z2222,(R Z7426 u104 104),Z2222,Z2222⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u74 Z510 74),(R Z5323 u56 56),(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R u21 Z1462 21),Z6716,(R u21 Z1462 21),(R u21 Z1462 21)⟩,⟨(R u48 Z2445 48),(R (R Z7528 u18 18) u82 82),(R u48 Z2445 48),(R u48 Z2445 48)⟩,Z3262⟩,⟨⟨Z705,(R Z5857 u56 56),Z705,Z705⟩,⟨(R u91 Z1591 91),Z6881,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R (R Z2668 u36 36) u56 56),(R Z7708 u104 104),(R (R Z2668 u36 36) u56 56),(R (R Z2668 u36 36) u56 56)⟩,Z3551⟩,⟨⟨(R Z1010 u18 18),(R Z6264 u104 104),(R Z1010 u18 18),(R Z1010 u18 18)⟩,⟨Z1854,Z7030,Z1854,Z1854⟩,⟨Z2837,Z7840,Z2837,Z2837⟩,Z3833⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R (R (R Z4890 u8 8) u56 56) u72 72),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6558,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u37 Z2294 37),Z7456,(R u37 Z2294 37),(R u37 Z2294 37)⟩,(R u121 Z3136 121)⟩,⟨⟨Z570,Z5441,Z570,Z570⟩,⟨Z1506,Z6776,Z1506,Z1506⟩,⟨(R u121 Z2529 121),(R (R Z7552 u18 18) u82 82),(R u121 Z2529 121),(R u121 Z2529 121)⟩,(R Z3311 u112 112)⟩,⟨⟨(R Z749 u7 7),(R (R Z5974 u18 18) u82 82),(R Z749 u7 7),(R Z749 u7 7)⟩,⟨Z1640,Z6940,Z1640,Z1640⟩,⟨Z2694,(R Z7746 u104 104),Z2694,Z2694⟩,Z3619⟩,⟨⟨(R u21 (R Z1063 u5 5) 21),Z6313,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u101 Z1892 101),(R (R Z7315 u18 18) u82 82),(R u101 Z1892 101),(R u101 Z1892 101)⟩,Z2894,Z3883⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R Z5013 u36 36),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u91 Z1381 91),Z6599,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u48 Z2341 48),Z7479,(R u48 Z2341 48),(R u48 Z2341 48)⟩,Z3188⟩,⟨⟨(R Z640 u5 5),(R Z5495 u56 56),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1524,(R (R Z6797 u18 18) u82 82),Z1524,Z1524⟩,⟨Z2581,Z7637,Z2581,Z2581⟩,Z3372⟩,⟨⟨(R u48 Z784 48),Z6024,(R u48 Z784 48),(R u48 Z784 48)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6971,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R Z2748 u85 85),Z7782,(R Z2748 u85 85),(R Z2748 u85 85)⟩,Z3666⟩,⟨⟨Z1135,(R (R Z6358 u18 18) u82 82),Z1135,Z1135⟩,⟨(R u37 Z1970 37),Z7360,(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u121 Z2932 121),(R (R (R Z4758 u8 8) u36 36) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4784 u8 8) u72 72),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z1143 u82 82) u85 85),(R (R (R Z6369 u18 18) u82 82) u104 104),(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨(R u121 Z2093 121),Z7366,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 Z2938 121)⟩,⟨⟨(R u71 Z343 71),Z5033,(R u71 Z343 71),(R u71 Z343 71)⟩,⟨(R u91 Z1387 91),(R Z6610 u104 104),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2373,Z7484,Z2373,Z2373⟩,Z3196⟩,⟨⟨Z647,(R Z5545 u36 36),Z647,Z647⟩,⟨Z1532,(R (R Z6803 u18 18) u82 82),Z1532,Z1532⟩,⟨(R Z2591 u82 82),Z7654,(R Z2591 u82 82),(R Z2591 u82 82)⟩,Z3380⟩,⟨⟨(R (R Z825 u72 72) u112 112),(R (R Z6046 u18 18) u82 82),(R (R Z825 u72 72) u112 112),(R (R Z825 u72 72) u112 112)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6983,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R (R Z2777 u38 38) u56 56),Z7787,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩,Z3691⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z4826 u8 8) u72 72),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1206,(R (R Z6394 u18 18) u82 82),Z1206,Z1206⟩,⟨(R u74 Z2163 74),(R (R Z7400 u18 18) u82 82),(R u74 Z2163 74),(R u74 Z2163 74)⟩,(R u121 Z2976 121)⟩,⟨⟨(R u74 Z495 74),Z5135,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R u91 Z1425 91),(R Z6628 u104 104),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R (R Z2432 u103 103) u112 112),(R (R Z7516 u18 18) u82 82),(R (R Z2432 u103 103) u112 112),(R (R Z2432 u103 103) u112 112)⟩,Z3219⟩,⟨⟨Z686,(R Z5778 u36 36),Z686,Z686⟩,⟨(R u27 Z1554 27),(R Z6858 u104 104),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2639,Z7692,Z2639,Z2639⟩,Z3521⟩,⟨⟨(R u91 Z973 91),(R (R Z6237 u18 18) u82 82),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R Z1788 u36 36),(R Z7011 u104 104),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2803,(R Z7811 u104 104),Z2803,Z2803⟩,Z3810⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4853 u8 8) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1251 u72 72),Z6509,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u48 (R u44 Z2230 44) 48),Z7438,(R u48 (R u44 Z2230 44) 48),(R u48 (R u44 Z2230 44) 48)⟩,Z3074⟩,⟨⟨(R u91 Z541 91),Z5370,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R Z1495 u85 85),Z6725,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u48 Z2450 48),(R (R Z7534 u18 18) u82 82),(R u48 Z2450 48),(R u48 Z2450 48)⟩,(R u48 Z3270 48)⟩,⟨⟨(R u74 Z710 74),Z5879,(R u74 Z710 74),(R u74 Z710 74)⟩,⟨Z1606,Z6923,Z1606,Z1606⟩,⟨Z2675,(R Z7733 u104 104),Z2675,Z2675⟩,Z3575⟩,⟨⟨Z1025,Z6289,Z1025,Z1025⟩,⟨(R (R Z1869 u104 104) u108 108),Z7296,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨Z2850,Z7849,Z2850,Z2850⟩,Z3854⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (R (R Z4899 u8 8) u56 56) u72 72),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u74 Z1345 74),(R Z6570 u104 104),(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R u101 Z2310 101),(R Z7462 u104 104),(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u121 Z3144 121)⟩,⟨⟨(R u74 Z593 74),Z5462,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨Z1511,Z6784,Z1511,Z1511⟩,⟨Z2547,(R (R Z7557 u18 18) u82 82),Z2547,Z2547⟩,(R Z3316 u112 112)⟩,⟨⟨(R u71 Z759 71),Z5994,(R u71 Z759 71),(R u71 Z759 71)⟩,⟨Z1646,(R (R Z6947 u18 18) u82 82),Z1646,Z1646⟩,⟨Z2700,Z7758,Z2700,Z2700⟩,Z3637⟩,⟨⟨Z1095,(R Z6320 u104 104),Z1095,Z1095⟩,⟨(R u101 Z1936 101),(R Z7335 u104 104),(R u101 Z1936 101),(R u101 Z1936 101)⟩,(R Z2906 u104 104),(R (R (R Z4012 u8 8) u36 36) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4789 u8 8) u36 36) u72 72),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1147 u82 82),(R (R Z6377 u18 18) u82 82),(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨(R u121 Z2109 121),(R Z7372 u104 104),(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u121 Z2942 121)⟩,⟨⟨(R (R (R u71 (R Z350 u69 69) 71) u72 72) u103 103),Z5073,(R (R (R u71 (R Z350 u69 69) 71) u72 72) u103 103),(R (R (R u71 (R Z350 u69 69) 71) u72 72) u103 103)⟩,⟨(R u91 Z1391 91),(R Z6614 u104 104),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2377 u112 112),(R (R Z7502 u18 18) u82 82),(R Z2377 u112 112),(R Z2377 u112 112)⟩,Z3200⟩,⟨⟨(R Z666 u69 69),Z5606,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1536,(R Z6831 u104 104),Z1536,Z1536⟩,⟨Z2600,(R Z7661 u104 104),Z2600,Z2600⟩,Z3447⟩,⟨⟨(R (R Z829 u72 72) u112 112),Z6066,(R (R Z829 u72 72) u112 112),(R (R Z829 u72 72) u112 112)⟩,⟨(R Z1737 u38 38),Z6992,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2781,Z7791,Z2781,Z2781⟩,Z3746⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4835 u8 8) u72 72),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1227 u8 8) u56 56),Z6450,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u44 Z2175 44),(R (R Z7405 u18 18) u82 82),(R u44 Z2175 44),(R u44 Z2175 44)⟩,(R u121 Z2980 121)⟩,⟨⟨(R u74 Z499 74),(R Z5189 u56 56),(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R u91 Z1429 91),Z6656,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u48 Z2437 48),(R (R Z7520 u18 18) u82 82),(R u48 Z2437 48),(R u48 Z2437 48)⟩,Z3240⟩,⟨⟨(R u74 Z698 74),(R Z5792 u56 56),(R u74 Z698 74),(R u74 Z698 74)⟩,⟨(R u27 Z1564 27),Z6869,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2645,Z7700,Z2645,Z2645⟩,Z3538⟩,⟨⟨(R u91 Z982 91),Z6246,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R Z1812 u103 103),(R Z7015 u104 104),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2824,(R Z7815 u104 104),Z2824,Z2824⟩,Z3816⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4858 u8 8) u72 72),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6534,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u44 Z2239 44),Z7447,(R u44 Z2239 44),(R u44 Z2239 44)⟩,(R Z3101 u108 108)⟩,⟨⟨(R u91 Z550 91),(R Z5404 u56 56),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R Z1499 u85 85),Z6729,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u48 (R u44 Z2454 44) 48),(R (R Z7538 u18 18) u82 82),(R u48 (R u44 Z2454 44) 48),(R u48 (R u44 Z2454 44) 48)⟩,Z3277⟩,⟨⟨(R u74 Z714 74),Z5910,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1621,Z6930,Z1621,Z1621⟩,⟨Z2681,Z7738,Z2681,Z2681⟩,Z3599⟩,⟨⟨Z1035,(R (R Z6296 u18 18) u82 82),Z1035,Z1035⟩,⟨(R u37 Z1880 37),Z7301,(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R Z2857 u103 103),Z3866⟩⟩,⟨⟨⟨(R Z192 u72 72),(R (R Z4903 u8 8) u72 72),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u27 Z1367 27),Z6580,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u101 Z2317 101),(R Z7466 u104 104),(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3172⟩,⟨⟨(R u74 Z605 74),(R (R Z5469 u36 36) u56 56),(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1515,Z6789,Z1515,Z1515⟩,⟨(R Z2563 u18 18),(R (R Z7561 u18 18) u82 82),(R Z2563 u18 18),(R Z2563 u18 18)⟩,Z3326⟩,⟨⟨(R u71 Z765 71),(R Z6000 u104 104),(R u71 Z765 71),(R u71 Z765 71)⟩,⟨Z1650,(R (R (R Z6951 u18 18) u82 82) u104 104),Z1650,Z1650⟩,⟨(R u37 Z2714 37),Z7768,(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3644⟩,⟨⟨(R u21 Z1103 21),Z6329,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u101 Z1940 101),Z7347,(R u101 Z1940 101),(R u101 Z1940 101)⟩,(R Z2911 u104 104),(R (R Z4040 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4799 u8 8) u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1173 u7 7),(R (R Z6384 u18 18) u82 82),(R Z1173 u7 7),(R Z1173 u7 7)⟩,⟨Z2122,(R Z7376 u104 104),Z2122,Z2122⟩,(R u57 Z2948 57)⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z5091,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u27 Z1396 27),(R Z6619 u104 104),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R Z2381 u112 112),(R (R Z7507 u18 18) u82 82),(R Z2381 u112 112),(R Z2381 u112 112)⟩,Z3204⟩,⟨⟨Z671,(R Z5670 u36 36),Z671,Z671⟩,⟨Z1542,Z6846,Z1542,Z1542⟩,⟨Z2619,Z7673,Z2619,Z2619⟩,Z3463⟩,⟨⟨Z936,Z6082,Z936,Z936⟩,⟨Z1759,(R Z7001 u104 104),Z1759,Z1759⟩,⟨Z2790,(R Z7803 u104 104),Z2790,Z2790⟩,Z3780⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R (R Z4844 u8 8) u72 72),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1232,(R Z6461 u104 104),Z1232,Z1232⟩,⟨(R Z2219 u108 108),(R (R Z7409 u18 18) u82 82),(R Z2219 u108 108),(R Z2219 u108 108)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u74 Z507 74),Z5316,(R u74 Z507 74),(R u74 Z507 74)⟩,⟨(R u21 Z1455 21),Z6681,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R u48 (R u44 Z2442 44) 48),(R (R Z7525 u18 18) u82 82),(R u48 (R u44 Z2442 44) 48),(R u48 (R u44 Z2442 44) 48)⟩,Z3258⟩,⟨⟨(R u74 Z702 74),(R Z5828 u56 56),(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u91 Z1585 91),Z6875,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2651,Z7704,Z2651,Z2651⟩,Z3547⟩,⟨⟨Z1006,(R Z6261 u104 104),Z1006,Z1006⟩,⟨(R Z1817 u103 103),Z7025,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z2831 u56 56),Z7834,(R Z2831 u56 56),(R Z2831 u56 56)⟩,Z3823⟩⟩,⟨⟨⟨Z141,(R (R (R Z4865 u8 8) u36 36) u72 72),Z141,Z141⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6547,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u37 Z2285 37),Z7452,(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u57 Z3112 57)⟩,⟨⟨(R u91 Z558 91),Z5417,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1503,Z6770,Z1503,Z1503⟩,⟨(R u121 Z2519 121),(R (R (R Z7543 u18 18) u82 82) u104 104),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3292⟩,⟨⟨Z721,Z5956,Z721,Z721⟩,⟨Z1629,Z6936,Z1629,Z1629⟩,⟨Z2689,(R Z7743 u104 104),Z2689,Z2689⟩,Z3614⟩,⟨⟨(R Z1039 u82 82),Z6308,(R Z1039 u82 82),(R Z1039 u82 82)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R Z7311 u18 18) u82 82),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,Z2889,Z3875⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z4958,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u91 Z1378 91),Z6594,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2329,Z7476,Z2329,Z2329⟩,Z3179⟩,⟨⟨Z621,Z5478,Z621,Z621⟩,⟨Z1520,(R (R Z6794 u18 18) u82 82),Z1520,Z1520⟩,⟨Z2573,(R (R Z7565 u18 18) u82 82),Z2573,Z2573⟩,Z3352⟩,⟨⟨Z777,Z6016,Z777,Z777⟩,⟨Z1655,(R (R Z6956 u18 18) u82 82),Z1655,Z1655⟩,⟨(R u101 Z2734 101),(R Z7773 u104 104),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3661⟩,⟨⟨Z1110,(R (R Z6354 u18 18) u82 82),Z1110,Z1110⟩,⟨(R u37 Z1960 37),Z7356,(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u57 Z2929 57),(R Z4715 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4807 u8 8) u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u71 Z1193 71),(R (R Z6388 u18 18) u82 82),(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨(R u74 Z2152 74),Z7390,(R u74 Z2152 74),(R u74 Z2152 74)⟩,(R u57 Z2956 57)⟩,⟨⟨(R u74 Z486 74),Z5127,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u91 Z1421 91),(R Z6624 u104 104),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2424,(R (R Z7511 u18 18) u82 82),Z2424,Z2424⟩,Z3208⟩,⟨⟨Z679,(R Z5749 u56 56),Z679,Z679⟩,⟨Z1549,Z6853,Z1549,Z1549⟩,⟨Z2626,Z7683,Z2626,Z2626⟩,Z3509⟩,⟨⟨(R u91 Z964 91),Z6098,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1763,Z7006,Z1763,Z1763⟩,⟨Z2797,(R Z7807 u104 104),Z2797,Z2797⟩,Z3792⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4848 u8 8) u72 72),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1242,Z6473,Z1242,Z1242⟩,⟨(R u48 (R u44 Z2224 44) 48),Z7428,(R u48 (R u44 Z2224 44) 48),(R u48 (R u44 Z2224 44) 48)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u74 Z511 74),Z5324,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R u21 Z1467 21),(R (R Z6717 u18 18) u82 82),(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨(R u48 (R u44 Z2446 44) 48),(R (R Z7529 u18 18) u82 82),(R u48 (R u44 Z2446 44) 48),(R u48 (R u44 Z2446 44) 48)⟩,Z3263⟩,⟨⟨Z706,(R Z5863 u56 56),Z706,Z706⟩,⟨(R u91 Z1592 91),Z6882,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R (R Z2670 u36 36) u56 56),(R Z7709 u104 104),(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩,Z3564⟩,⟨⟨(R Z1011 u18 18),Z6269,(R Z1011 u18 18),(R Z1011 u18 18)⟩,⟨Z1860,Z7031,Z1860,Z1860⟩,⟨Z2839,Z7844,Z2839,Z2839⟩,Z3835⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),(R (R Z4891 u8 8) u72 72),(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨Z1307,Z6562,Z1307,Z1307⟩,⟨(R u37 Z2296 37),Z7457,(R u37 Z2296 37),(R u37 Z2296 37)⟩,(R u121 Z3137 121)⟩,⟨⟨Z582,Z5443,Z582,Z582⟩,⟨Z1507,Z6777,Z1507,Z1507⟩,⟨(R u121 Z2532 121),(R (R Z7553 u18 18) u82 82),(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3312⟩,⟨⟨(R u71 Z752 71),(R (R Z5976 u18 18) u82 82),(R u71 Z752 71),(R u71 Z752 71)⟩,⟨Z1641,Z6941,Z1641,Z1641⟩,⟨Z2695,(R Z7747 u104 104),Z2695,Z2695⟩,Z3620⟩,⟨⟨(R u21 (R Z1065 u5 5) 21),Z6316,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u101 Z1898 101),(R (R Z7316 u18 18) u82 82),(R u101 Z1898 101),(R u101 Z1898 101)⟩,Z2896,(R (R Z3976 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),(R Z5018 u36 36),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R u91 Z1382 91),(R Z6605 u104 104),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2354 u38 38),Z7480,(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3192⟩,⟨⟨(R Z642 u5 5),(R Z5499 u56 56),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1525,(R (R (R Z6798 u18 18) u82 82) u104 104),Z1525,Z1525⟩,⟨Z2584,(R Z7644 u104 104),Z2584,Z2584⟩,Z3373⟩,⟨⟨(R Z798 u8 8),Z6026,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6973,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2753,Z7783,Z2753,Z2753⟩,Z3668⟩,⟨⟨Z1136,(R (R Z6362 u18 18) u82 82),Z1136,Z1136⟩,⟨(R u37 Z1972 37),Z7361,(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u121 Z2933 121),(R (R Z4759 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4786 u8 8) u72 72),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z1144 u82 82) u85 85),(R (R (R Z6370 u18 18) u82 82) u104 104),(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨(R u121 Z2096 121),Z7367,(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u121 Z2939 121)⟩,⟨⟨(R (R u71 (R Z347 u69 69) 71) u72 72),(R Z5047 u56 56),(R (R u71 (R Z347 u69 69) 71) u72 72),(R (R u71 (R Z347 u69 69) 71) u72 72)⟩,⟨(R u91 Z1388 91),(R Z6611 u104 104),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2374,Z7485,Z2374,Z2374⟩,Z3197⟩,⟨⟨Z648,(R (R Z5547 u36 36) u56 56),Z648,Z648⟩,⟨Z1533,(R (R Z6804 u18 18) u82 82),Z1533,Z1533⟩,⟨(R Z2592 u82 82),Z7655,(R Z2592 u82 82),(R Z2592 u82 82)⟩,Z3441⟩,⟨⟨(R Z826 u112 112),(R (R Z6048 u18 18) u82 82),(R Z826 u112 112),(R Z826 u112 112)⟩,⟨Z1712,(R Z6984 u104 104),Z1712,Z1712⟩,⟨(R Z2778 u38 38),Z7788,(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3694⟩⟩,⟨⟨⟨Z35,(R (R (R Z4828 u8 8) u36 36) u72 72),Z35,Z35⟩,⟨(R Z1222 u8 8),(R (R Z6396 u18 18) u82 82),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R Z2164 u108 108),(R (R Z7401 u18 18) u82 82),(R Z2164 u108 108),(R Z2164 u108 108)⟩,(R u121 Z2977 121)⟩,⟨⟨(R u74 Z496 74),(R Z5144 u56 56),(R u74 Z496 74),(R u74 Z496 74)⟩,⟨(R u91 Z1426 91),Z6653,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R (R Z2433 u103 103) u112 112),(R (R Z7517 u18 18) u82 82),(R (R Z2433 u103 103) u112 112),(R (R Z2433 u103 103) u112 112)⟩,Z3234⟩,⟨⟨Z687,(R (R Z5779 u36 36) u56 56),Z687,Z687⟩,⟨(R u27 Z1558 27),(R Z6860 u104 104),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2641,Z7695,Z2641,Z2641⟩,Z3522⟩,⟨⟨(R u91 Z977 91),(R (R Z6238 u18 18) u82 82),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R Z1789 u36 36),(R Z7012 u104 104),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2804,(R Z7812 u104 104),Z2804,Z2804⟩,Z3811⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z4855 u8 8) u56 56) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1252 u72 72),Z6510,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u44 Z2233 44),Z7440,(R u44 Z2233 44),(R u44 Z2233 44)⟩,Z3096⟩,⟨⟨(R u91 Z544 91),Z5371,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1496,Z6726,Z1496,Z1496⟩,⟨(R u48 Z2451 48),(R (R Z7535 u18 18) u82 82),(R u48 Z2451 48),(R u48 Z2451 48)⟩,Z3271⟩,⟨⟨Z711,Z5890,Z711,Z711⟩,⟨Z1608,(R Z6924 u104 104),Z1608,Z1608⟩,⟨Z2676,Z7735,Z2676,Z2676⟩,Z3579⟩,⟨⟨Z1032,(R (R Z6293 u18 18) u82 82),Z1032,Z1032⟩,⟨(R (R Z1870 u104 104) u108 108),Z7297,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R Z2853 u103 103),Z7852,(R Z2853 u103 103),(R Z2853 u103 103)⟩,Z3860⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R (R Z4900 u8 8) u56 56) u72 72),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R Z1355 u82 82),(R Z6571 u104 104),(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨(R u101 Z2311 101),(R Z7463 u104 104),(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R u121 Z3149 121)⟩,⟨⟨Z596,Z5463,Z596,Z596⟩,⟨Z1512,(R Z6785 u104 104),Z1512,Z1512⟩,⟨Z2552,(R (R Z7558 u18 18) u82 82),Z2552,Z2552⟩,Z3317⟩,⟨⟨Z760,Z5996,Z760,Z760⟩,⟨Z1647,(R (R Z6948 u18 18) u82 82),Z1647,Z1647⟩,⟨(R u37 Z2703 37),Z7760,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3639⟩,⟨⟨(R u21 Z1097 21),Z6325,(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R u101 Z1937 101),Z7338,(R u101 Z1937 101),(R u101 Z1937 101)⟩,(R Z2908 u104 104),(R (R Z4016 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4793 u8 8) u72 72),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1148,(R (R Z6378 u18 18) u82 82),Z1148,Z1148⟩,⟨Z2112,(R Z7373 u104 104),Z2112,Z2112⟩,(R u121 Z2943 121)⟩,⟨⟨(R (R u71 (R Z352 u69 69) 71) u103 103),(R Z5084 u56 56),(R (R u71 (R Z352 u69 69) 71) u103 103),(R (R u71 (R Z352 u69 69) 71) u103 103)⟩,⟨(R u91 Z1392 91),(R Z6616 u104 104),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2378 u112 112),(R (R Z7503 u18 18) u82 82),(R Z2378 u112 112),(R Z2378 u112 112)⟩,Z3201⟩,⟨⟨(R Z668 u69 69),(R Z5659 u56 56),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1537,Z6837,Z1537,Z1537⟩,⟨Z2606,(R Z7662 u104 104),Z2606,Z2606⟩,Z3449⟩,⟨⟨Z830,(R Z6070 u104 104),Z830,Z830⟩,⟨Z1749,(R Z6993 u104 104),Z1749,Z1749⟩,⟨Z2784,Z7794,Z2784,Z2784⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4838 u8 8) u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1228,Z6454,Z1228,Z1228⟩,⟨Z2207,(R (R Z7406 u18 18) u82 82),Z2207,Z2207⟩,(R u121 Z2981 121)⟩,⟨⟨(R u74 Z501 74),Z5193,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u91 Z1430 91),Z6665,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u48 Z2439 48),(R (R Z7521 u18 18) u82 82),(R u48 Z2439 48),(R u48 Z2439 48)⟩,Z3245⟩,⟨⟨Z699,Z5793,Z699,Z699⟩,⟨(R u27 Z1572 27),Z6871,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2646,Z7701,Z2646,Z2646⟩,Z3539⟩,⟨⟨Z989,Z6249,Z989,Z989⟩,⟨(R Z1813 u103 103),Z7022,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R Z2827 u56 56),(R Z7816 u104 104),(R Z2827 u56 56),(R Z2827 u56 56)⟩,Z3817⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z4860 u8 8) u36 36) u72 72),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z6538 u104 104),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u48 (R u44 Z2242 44) 48),Z7448,(R u48 (R u44 Z2242 44) 48),(R u48 (R u44 Z2242 44) 48)⟩,(R Z3102 u108 108)⟩,⟨⟨(R u91 Z554 91),(R Z5408 u56 56),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1500,Z6730,Z1500,Z1500⟩,⟨(R u48 Z2455 48),(R (R (R Z7540 u18 18) u82 82) u104 104),(R u48 Z2455 48),(R u48 Z2455 48)⟩,(R u48 Z3280 48)⟩,⟨⟨(R u74 Z715 74),Z5930,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z1622,Z6931,Z1622,Z1622⟩,⟨Z2682,Z7739,Z2682,Z2682⟩,Z3602⟩,⟨⟨(R Z1036 u82 82),Z6301,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨(R u37 Z1882 37),Z7303,(R u37 Z1882 37),(R u37 Z1882 37)⟩,(R Z2858 u103 103),Z3868⟩⟩,⟨⟨⟨(R Z193 u72 72),Z4906,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u27 Z1368 27),Z6582,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u101 Z2320 101),(R Z7467 u104 104),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3173⟩,⟨⟨Z608,(R Z5470 u36 36),Z608,Z608⟩,⟨Z1517,Z6790,Z1517,Z1517⟩,⟨(R Z2565 u18 18),(R (R Z7562 u18 18) u82 82),(R Z2565 u18 18),(R Z2565 u18 18)⟩,Z3339⟩,⟨⟨(R u71 Z768 71),Z6006,(R u71 Z768 71),(R u71 Z768 71)⟩,⟨Z1651,(R (R Z6953 u18 18) u82 82),Z1651,Z1651⟩,⟨(R u37 (R u21 Z2716 21) 37),(R Z7770 u104 104),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3645⟩,⟨⟨(R u21 Z1104 21),Z6333,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u101 Z1941 101),Z7348,(R u101 Z1941 101),(R u101 Z1941 101)⟩,(R u57 Z2914 57),Z4132⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4801 u8 8) u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u71 Z1180 71),(R (R Z6385 u18 18) u82 82),(R u71 Z1180 71),(R u71 Z1180 71)⟩,⟨(R u44 Z2128 44),Z7383,(R u44 Z2128 44),(R u44 Z2128 44)⟩,(R u57 Z2951 57)⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z5100,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u27 Z1399 27),(R Z6620 u104 104),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2382,(R (R Z7508 u18 18) u82 82),Z2382,Z2382⟩,Z3205⟩,⟨⟨Z673,(R Z5721 u56 56),Z673,Z673⟩,⟨Z1543,(R Z6848 u104 104),Z1543,Z1543⟩,⟨Z2620,Z7678,Z2620,Z2620⟩,Z3470⟩,⟨⟨(R u27 Z941 27),Z6083,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1760,Z7003,Z1760,Z1760⟩,⟨Z2792,(R Z7804 u104 104),Z2792,Z2792⟩,Z3784⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4845 u8 8) u56 56) u72 72),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1234,(R Z6462 u104 104),Z1234,Z1234⟩,⟨(R Z2220 u108 108),(R (R Z7410 u18 18) u82 82),(R Z2220 u108 108),(R Z2220 u108 108)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R u74 Z508 74),Z5321,(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R u21 Z1456 21),Z6686,(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨(R u48 Z2443 48),(R (R Z7526 u18 18) u82 82),(R u48 Z2443 48),(R u48 Z2443 48)⟩,Z3259⟩,⟨⟨(R u74 Z703 74),(R Z5832 u56 56),(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u91 Z1586 91),Z6876,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2656,(R Z7706 u104 104),Z2656,Z2656⟩,Z3548⟩,⟨⟨Z1008,(R Z6262 u104 104),Z1008,Z1008⟩,⟨Z1847,Z7026,Z1847,Z1847⟩,⟨Z2834,Z7835,Z2834,Z2834⟩,Z3824⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R (R Z4867 u8 8) u36 36) u72 72),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6550,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u37 Z2287 37),(R Z7453 u104 104),(R u37 Z2287 37),(R u37 Z2287 37)⟩,(R u57 Z3117 57)⟩,⟨⟨Z560,Z5431,Z560,Z560⟩,⟨Z1504,(R Z6771 u104 104),Z1504,Z1504⟩,⟨(R u121 Z2523 121),(R (R (R Z7544 u18 18) u82 82) u104 104),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3303⟩,⟨⟨Z724,Z5966,Z724,Z724⟩,⟨Z1634,Z6937,Z1634,Z1634⟩,⟨Z2690,(R Z7744 u104 104),Z2690,Z2690⟩,Z3615⟩,⟨⟨Z1040,Z6310,Z1040,Z1040⟩,⟨(R u101 Z1890 101),(R (R (R Z7312 u18 18) u82 82) u104 104),(R u101 Z1890 101),(R u101 Z1890 101)⟩,Z2890,Z3880⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),(R Z4962 u56 56),(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u91 Z1379 91),Z6596,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u48 Z2332 48),Z7477,(R u48 Z2332 48),(R u48 Z2332 48)⟩,Z3181⟩,⟨⟨Z628,(R Z5484 u56 56),Z628,Z628⟩,⟨Z1521,(R (R Z6795 u18 18) u82 82),Z1521,Z1521⟩,⟨Z2578,(R (R Z7566 u18 18) u82 82),Z2578,Z2578⟩,Z3353⟩,⟨⟨Z780,Z6020,Z780,Z780⟩,⟨Z1656,(R (R Z6957 u18 18) u82 82),Z1656,Z1656⟩,⟨(R u101 Z2738 101),(R Z7774 u104 104),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3663⟩,⟨⟨Z1111,(R (R Z6356 u18 18) u82 82),Z1111,Z1111⟩,⟨(R u37 Z1961 37),Z7357,(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u121 Z2930 121),(R (R (R Z4741 u8 8) u36 36) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z4809 u8 8) u56 56) u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u71 Z1194 71),(R (R Z6390 u18 18) u82 82),(R u71 Z1194 71),(R u71 Z1194 71)⟩,⟨Z2160,Z7395,Z2160,Z2160⟩,(R u121 Z2973 121)⟩,⟨⟨(R u74 Z488 74),(R Z5128 u36 36),(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u91 Z1422 91),(R Z6625 u104 104),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2427,(R (R Z7512 u18 18) u82 82),Z2427,Z2427⟩,Z3209⟩,⟨⟨Z680,(R Z5765 u36 36),Z680,Z680⟩,⟨Z1550,Z6854,Z1550,Z1550⟩,⟨Z2627,Z7688,Z2627,Z2627⟩,Z3515⟩,⟨⟨(R u91 Z967 91),Z6233,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1765,Z7007,Z1765,Z1765⟩,⟨Z2800,(R Z7808 u104 104),Z2800,Z2800⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z4849 u8 8) u36 36) u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1248 u72 72),Z6500,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u44 Z2226 44),Z7432,(R u44 Z2226 44),(R u44 Z2226 44)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u27 Z520 27),Z5341,(R u27 Z520 27),(R u27 Z520 27)⟩,⟨Z1470,Z6720,Z1470,Z1470⟩,⟨(R u48 (R u44 Z2447 44) 48),(R (R Z7530 u18 18) u82 82),(R u48 (R u44 Z2447 44) 48),(R u48 (R u44 Z2447 44) 48)⟩,Z3264⟩,⟨⟨Z707,(R Z5869 u56 56),Z707,Z707⟩,⟨(R u91 Z1596 91),Z6883,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R (R Z2672 u36 36) u56 56),(R Z7710 u104 104),(R (R Z2672 u36 36) u56 56),(R (R Z2672 u36 36) u56 56)⟩,Z3566⟩,⟨⟨(R Z1013 u18 18),Z6271,(R Z1013 u18 18),(R Z1013 u18 18)⟩,⟨(R (R Z1865 u104 104) u108 108),Z7034,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨Z2841,Z7845,Z2841,Z2841⟩,Z3839⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R (R Z4892 u8 8) u72 72),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R (R Z1328 u10 10) u18 18),Z6564,(R (R Z1328 u10 10) u18 18),(R (R Z1328 u10 10) u18 18)⟩,⟨Z2299,Z7458,Z2299,Z2299⟩,(R u121 Z3138 121)⟩,⟨⟨(R u44 Z583 44),(R Z5450 u56 56),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1508,(R (R Z6779 u18 18) u82 82),Z1508,Z1508⟩,⟨Z2537,(R (R Z7554 u18 18) u82 82),Z2537,Z2537⟩,(R Z3313 u112 112)⟩,⟨⟨Z754,Z5982,Z754,Z754⟩,⟨Z1642,Z6942,Z1642,Z1642⟩,⟨Z2697,Z7754,Z2697,Z2697⟩,Z3632⟩,⟨⟨(R u21 (R Z1066 u5 5) 21),(R Z6317 u104 104),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u101 Z1899 101),(R (R Z7317 u18 18) u82 82),(R u101 Z1899 101),(R u101 Z1899 101)⟩,Z2898,(R (R Z3979 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),Z5021,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R u91 Z1383 91),(R Z6606 u104 104),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2361,Z7481,Z2361,Z2361⟩,Z3193⟩,⟨⟨(R Z643 u5 5),(R Z5503 u56 56),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1526,(R (R Z6800 u18 18) u82 82),Z1526,Z1526⟩,⟨Z2588,Z7646,Z2588,Z2588⟩,Z3375⟩,⟨⟨Z804,Z6038,Z804,Z804⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6977,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2758,Z7784,Z2758,Z2758⟩,Z3670⟩,⟨⟨Z1137,(R (R Z6364 u18 18) u82 82),Z1137,Z1137⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R Z7362 u104 104),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,(R u121 Z2934 121),(R (R Z4762 u8 8) u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29433 ok29433)
