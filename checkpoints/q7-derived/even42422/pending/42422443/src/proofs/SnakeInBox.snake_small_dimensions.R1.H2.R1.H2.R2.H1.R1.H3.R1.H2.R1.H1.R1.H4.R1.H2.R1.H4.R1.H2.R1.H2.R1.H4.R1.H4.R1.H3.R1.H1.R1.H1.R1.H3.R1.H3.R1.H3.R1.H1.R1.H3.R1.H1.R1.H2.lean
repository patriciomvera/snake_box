import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s27709 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244337) (lf 57349) (lf 57349)) (node (lf 3154452519) (lf 774711504548495400) (lf 3154452519) (lf 3154452519)) (node (lf 96716463925156082222497824) (lf 98415418146824) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (lf 16846266603)) (node (node (lf 110512261111941) (lf 3408231) (lf 110512261111941) (lf 110512261111941)) (node (lf 11879702671) (lf 8486258962213521129496) (lf 11879702671) (lf 11879702671)) (node (lf 13490487432) (lf 9127460872) (lf 13490487432) (lf 13490487432)) (lf 2007267)) (node (node (lf 10671562903) (lf 878307490654584856) (lf 10671562903) (lf 10671562903)) (node (lf 1564857) (lf 1008901984646184990) (lf 1564857) (lf 1564857)) (node (lf 14430134471) (lf 130855037943876) (lf 14430134471) (lf 14430134471)) (lf 16846119099)) (node (node (lf 10805829787) (lf 1135014320964337722) (lf 10805829787) (lf 10805829787)) (node (lf 68723839311901) (lf 7084387492795500675124) (lf 68723839311901) (lf 68723839311901)) (lf 17248821469) (lf 141304358904033))) (node (node (node (lf 1597573) (lf 3391803) (lf 1597573) (lf 1597573)) (node (lf 57727112241161) (lf 864785696119324716) (lf 57727112241161) (lf 57727112241161)) (node (lf 106115288670369) (lf 13154803780) (lf 106115288670369) (lf 106115288670369)) (lf 139104127639781)) (node (node (lf 9961593105863866925062) (lf 3285391) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 35737416605737) (lf 1135030261601239064) (lf 35737416605737) (lf 35737416605737)) (node (lf 1925339) (lf 120955809267726) (lf 1925339) (lf 1925339)) (lf 8389566549)) (node (node (lf 10268893321) (lf 1135014318951071772) (lf 10268893321) (lf 10268893321)) (node (lf 3825639465) (lf 6862972514117985091624) (lf 3825639465) (lf 3825639465)) (node (lf 1810651) (lf 140752253354076) (lf 1810651) (lf 1810651)) (lf 141304224768237)) (node (node (lf 35736342749213) (lf 126457260564582) (lf 35736342749213) (lf 35736342749213)) (node (lf 139100906021021) (lf 1135030263882940474) (lf 139100906021021) (lf 139100906021021)) (lf 7315693667) (lf 3195139))) (node (node (node (lf 1006706695) (lf 3260741) (lf 1006706695) (lf 1006706695)) (node (lf 12550791341) (lf 131953878761530) (lf 12550791341) (lf 12550791341)) (node (lf 1728707) (lf 1466472) (lf 1728707) (lf 1728707)) (lf 69826438324271)) (node (node (lf 792721505079378056) (lf 3416479) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 97318390276241) (lf 9297933718055750565916) (lf 97318390276241) (lf 97318390276241)) (node (lf 1958095) (lf 96767761055776) (lf 1958095) (lf 1958095)) (lf 974951)) (node (node (lf 981871590655615122) (lf 1144021519011135528) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 16711688377) (lf 9150611973642008690728) (lf 16711688377) (lf 16711688377)) (node (lf 139103053766813) (lf 1071934784022380558) (lf 139103053766813) (lf 139103053766813)) (lf 9445872513900345131228)) (node (node (lf 123705863938201) (lf 136354475827320) (lf 123705863938201) (lf 123705863938201)) (node (lf 4362592315) (lf 139653010751614) (lf 4362592315) (lf 4362592315)) (lf 1892455) (lf 3260687))) (node (node (node (lf 13355901063) (lf 3293521) (lf 13355901063) (lf 13355901063)) (node (lf 15906250925) (lf 126458870759526) (lf 15906250925) (lf 15906250925)) (node (lf 1630279) (lf 98417028759584) (lf 1630279) (lf 1630279)) (lf 9372026984762365821102)) (node (node (lf 14295474329) (lf 107213659177000) (lf 14295474329) (lf 14295474329)) (node (lf 417827) (lf 9298023790048298139676) (lf 417827) (lf 417827)) (node (lf 6241820755) (lf 129754184122416) (lf 6241820755) (lf 6241820755)) (lf 140754200477880)) (node (node (lf 12684894365) (lf 1116999921649516590) (lf 12684894365) (lf 12684894365)) (node (lf 1548349) (lf 1008922876306948140) (lf 1548349) (lf 1548349)) (node (lf 15101255839) (lf 96764003221552) (lf 15101255839) (lf 15101255839)) (lf 17114718399)) (node (node (lf 1368227) (lf 1144050657881211000) (lf 1368227) (lf 1368227)) (node (lf 17114325179) (lf 136355549806712) (lf 17114325179) (lf 17114325179)) (lf 57731273498665) (lf 3178785)))) (node (node (node (node (lf 548869) (lf 3375413) (lf 548869) (lf 548869)) (node (lf 11342766243) (lf 864783497096069160) (lf 11342766243) (lf 11342766243)) (node (lf 96718788228421268019740704) (lf 16577052686) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 1958123)) (node (node (lf 110512261243017) (lf 3178857) (lf 110512261243017) (lf 110512261243017)) (node (lf 131403519221903) (lf 6862999526919656341528) (lf 131403519221903) (lf 131403519221903)) (node (lf 647179) (lf 130851011411976) (lf 647179) (lf 647179)) (lf 2023603)) (node (node (lf 10671546503) (lf 131954482806808) (lf 10671546503) (lf 10671546503)) (node (lf 1564851) (lf 9150422816960100646942) (lf 1564851) (lf 1564851)) (node (lf 5839167513) (lf 13288407110) (lf 5839167513) (lf 5839167513)) (lf 68727731888189)) (node (node (lf 10805829775) (lf 123158390112320) (lf 10805829775) (lf 10805829775)) (node (lf 68723570745373) (lf 9297996781644673400884) (lf 68723570745373) (lf 68723570745373)) (lf 140752589652128) (lf 141304224555201))) (node (node (node (lf 1335443) (lf 3522875) (lf 1335443) (lf 1335443)) (node (lf 3825541129) (lf 1135001673762045996) (lf 3825541129) (lf 3825541129)) (node (lf 7121298999747529801888) (lf 13289021510) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 132507057627309)) (node (node (lf 783713206245908614) (lf 3391859) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 1369129474381430828) (lf 900812294920142876) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 15906611405) (lf 140747018862606) (lf 15906611405) (lf 15906611405)) (lf 16712114405)) (node (node (lf 12416393353) (lf 131951999082526) (lf 12416393353) (lf 12416393353)) (node (lf 4362543129) (lf 8486340035802906968104) (lf 4362543129) (lf 4362543129)) (node (lf 1794259) (lf 130857722298476) (lf 1794259) (lf 1794259)) (lf 139105067180221)) (node (node (lf 1297054836638056472) (lf 139651400097918) (lf 1297054836638056472) (lf 1297054836638056472)) (node (lf 139101174472861) (lf 131954818678848) (lf 139101174472861) (lf 139101174472861)) (lf 7315726437) (lf 3514795))) (node (node (node (lf 1543626759) (lf 3211591) (lf 1543626759) (lf 1543626759)) (node (lf 102266259734690) (lf 131954281414720) (lf 102266259734690) (lf 102266259734690)) (node (lf 1459212463387459588) (lf 15839158380) (lf 1459212463387459588) (lf 1459212463387459588)) (lf 13503584176538449985582)) (node (node (lf 10109185075051814371347) (lf 3383707) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 132503030833297) (lf 1008905283046899740) (lf 132503030833297) (lf 132503030833297)) (node (lf 22549241934) (lf 10738073632) (lf 22549241934) (lf 22549241934)) (lf 2023655)) (node (node (lf 1286173) (lf 109964250415148) (lf 1286173) (lf 1286173)) (node (lf 1531963) (lf 9372062974519473537064) (lf 1531963) (lf 1531963)) (node (lf 139103322218653) (lf 7231916398394055458848) (lf 139103322218653) (lf 139103322218653)) (lf 9335178535360133824700)) (node (node (lf 106113677861009) (lf 131956697751652) (lf 106113677861009) (lf 106113677861009)) (node (lf 4228341807) (lf 131956832010342) (lf 4228341807) (lf 4228341807)) (lf 61029942616103) (lf 3375385))) (node (node (node (lf 9740061028098481635332) (lf 3539287) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1433647) (lf 131956697333860) (lf 1433647) (lf 1433647)) (node (lf 127008023060679) (lf 1112519962998456388) (lf 127008023060679) (lf 127008023060679)) (lf 132507192107185)) (node (node (lf 14295670941) (lf 13423370384) (lf 14295670941) (lf 14295670941)) (node (lf 1466531) (lf 1035951070067343388) (lf 1466531) (lf 1466531)) (node (lf 121510330785989) (lf 108864268189756) (lf 121510330785989) (lf 121510330785989)) (lf 8389615707)) (node (node (lf 990895282853224602) (lf 123158390014004) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 68723839311931) (lf 8486529189186280128556) (lf 68723839311931) (lf 68723839311931)) (node (lf 14698602655) (lf 8781532987974186729532) (lf 14698602655) (lf 14698602655)) (lf 70927023841345)) (node (node (lf 6778429475) (lf 109961364504600) (lf 6778429475) (lf 6778429475)) (node (lf 1581121) (lf 1080990369707769956) (lf 1581121) (lf 1581121)) (lf 1621353597059760168) (lf 3326241)))) (node (node (node (node (lf 548871) (lf 3506485) (lf 548871) (lf 548871)) (node (lf 11745419427) (lf 123156577779752) (lf 11745419427) (lf 11745419427)) (node (lf 141300197744817) (lf 10738393120) (lf 141300197744817) (lf 141300197744817)) (lf 68726792478821)) (node (node (lf 7379454317793297612932) (lf 3441003) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 16040583343) (lf 9150422813661565763608) (lf 16040583343) (lf 16040583343)) (node (lf 1679555) (lf 74773770665992) (lf 1679555) (lf 1679555)) (lf 1859795)) (node (node (lf 1253401) (lf 878304192388087836) (lf 1253401) (lf 1253401)) (node (lf 1564823) (lf 1035951070201561118) (lf 1564823) (lf 1564823)) (node (lf 189121772027928) (lf 14764703824) (lf 189121772027928) (lf 189121772027928)) (lf 70926889492541)) (node (node (lf 105014032031887) (lf 131954483134528) (lf 105014032031887) (lf 105014032031887)) (node (lf 106115557187757) (lf 1135039059573309492) (lf 106115557187757) (lf 106115557187757)) (lf 15504023779) (lf 141303419248833))) (node (node (node (lf 1089541) (lf 3408193) (lf 1089541) (lf 1089541)) (node (lf 57727649128457) (lf 123156980432942) (lf 57727649128457) (lf 57727649128457)) (node (lf 9445602264933327044768) (lf 1466448) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 9298240007368016167116)) (node (node (lf 927837191354310790) (lf 3375481) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 97318524526737) (lf 1080956280014962716) (lf 97318524526737) (lf 97318524526737)) (node (lf 7449747535) (lf 107762474844186) (lf 7449747535) (lf 7449747535)) (lf 16980549845)) (node (node (lf 50029859676187) (lf 878307491728326696) (lf 50029859676187) (lf 50029859676187)) (node (lf 8120639513) (lf 1035937876733116456) (lf 8120639513) (lf 8120639513)) (node (lf 16846119067) (lf 720654012684435470) (lf 16846119067) (lf 16846119067)) (lf 141304224719037)) (node (node (lf 88521357631633) (lf 123159665205334) (lf 88521357631633) (lf 88521357631633)) (node (lf 139100905906333) (lf 1135039060378615872) (lf 139100905906333) (lf 139100905906333)) (lf 130307497681093) (lf 3211529))) (node (node (node (lf 4765048839) (lf 3162443) (lf 4765048839) (lf 4765048839)) (node (lf 128655344124066) (lf 15034024080) (lf 128655344124066) (lf 128655344124066)) (node (lf 125908377215173) (lf 15973376110) (lf 125908377215173) (lf 125908377215173)) (lf 140203907735783)) (node (node (lf 10403111059) (lf 3539327) (lf 10403111059) (lf 10403111059)) (node (lf 132504104607889) (lf 7084387479601361141788) (lf 132504104607889) (lf 132504104607889)) (node (lf 2752593) (lf 130852622024736) (lf 2752593) (lf 2752593)) (lf 8658034793)) (node (node (lf 51131384602653) (lf 131954482970668) (lf 51131384602653) (lf 51131384602653)) (node (lf 12819341499) (lf 1080962878158569516) (lf 12819341499) (lf 12819341499)) (node (lf 9298167940976811344028) (lf 8707745996286051516448) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 115457138711704186634747966)) (node (node (lf 7084274890716363292816) (lf 131956831969382) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 8523341871) (lf 1080990368634028116) (lf 8523341871) (lf 8523341871)) (lf 131407143526599) (lf 3244315))) (node (node (node (lf 1188972293469052934) (lf 3244381) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 61026184060943) (lf 1117019161089736806) (lf 61026184060943) (lf 61026184060943)) (node (lf 8486430125394151096454) (lf 140754065293392) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 132507124990128)) (node (node (lf 954862087250788484) (lf 126456924602470) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 12685090997) (lf 8486529180390187106332) (lf 12685090997) (lf 12685090997)) (node (lf 14832804037) (lf 129754989428796) (lf 14832804037) (lf 14832804037)) (lf 8523833403)) (node (node (lf 18144022421519) (lf 1116999922052169780) (lf 18144022421519) (lf 18144022421519)) (node (lf 33539064438813) (lf 1117024660526923820) (lf 33539064438813) (lf 33539064438813)) (node (lf 17114521759) (lf 990899677141106756) (lf 17114521759) (lf 17114521759)) (lf 1729453183866994752)) (node (node (lf 6778429485) (lf 783712106733486108) (lf 6778429485) (lf 6778429485)) (node (lf 35738222010401) (lf 1135043461646352504) (lf 35738222010401) (lf 35738222010401)) (lf 7449976939) (lf 3375405)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506487) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15503515783) (lf 1134999474738790440) (lf 15503515783) (lf 15503515783)) (node (lf 141300197728441) (lf 11812134960) (lf 141300197728441) (lf 141300197728441)) (lf 1639378441399517228)) (node (node (lf 221195) (lf 3260781) (lf 221195) (lf 221195)) (node (lf 8781505959783715618958) (lf 131954818351128) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1794255) (lf 103363622961166) (lf 1794255) (lf 1794255)) (lf 8389599349)) (node (node (lf 3825475609) (lf 963877533110681628) (lf 3825475609) (lf 3825475609)) (node (lf 2023575) (lf 1135039058096914462) (lf 2023575) (lf 2023575)) (node (lf 6241869907) (lf 17180917840) (lf 6241869907) (lf 6241869907)) (lf 68726792364093)) (node (node (lf 12819095695) (lf 116561655914580) (lf 12819095695) (lf 12819095695)) (node (lf 103916399665309) (lf 123158725607482) (lf 103916399665309) (lf 103916399665309)) (lf 15504007331) (lf 9482770506746634698944))) (node (node (node (lf 1122437) (lf 3547567) (lf 1122437) (lf 1122437)) (node (lf 101166882300070) (lf 131953476108340) (lf 101166882300070) (lf 101166882300070)) (node (lf 680003) (lf 14765416540) (lf 680003) (lf 680003)) (lf 9298226494919463764140)) (node (node (lf 97317584773257) (lf 3187075) (lf 97317584773257) (lf 97317584773257)) (node (lf 132503030849705) (lf 7084324429206577840156) (lf 132503030849705) (lf 132503030849705)) (node (lf 7449731087) (lf 10335617050) (lf 7449731087) (lf 7449731087)) (lf 16443416757)) (node (node (lf 85232590957989897410068490) (lf 1035935127954047016) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12416622745) (lf 1035951070872649768) (lf 12416622745) (lf 12416622745)) (node (lf 1567303803656110108) (lf 891790798524825614) (lf 1567303803656110108) (lf 1567303803656110108)) (lf 139104664527069)) (node (node (lf 106113677910161) (lf 125359359549540) (lf 106113677910161) (lf 106113677910161)) (node (lf 9298023808194401632412) (lf 1035945575461994582) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 129757741859012) (lf 3326217))) (node (node (node (lf 13355786375) (lf 3178833) (lf 13355786375) (lf 13355786375)) (node (lf 59927477755949) (lf 1035944472192270420) (lf 59927477755949) (lf 59927477755949)) (node (lf 7822338331541218279556) (lf 17181335680) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 131407411994799)) (node (node (lf 14295474323) (lf 107212585435160) (lf 14295474323) (lf 14295474323)) (node (lf 8855301943827497320592) (lf 9297996768450533867548) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14698586323) (lf 108863462883376) (lf 14698586323) (lf 14698586323)) (lf 140754200477940)) (node (node (lf 121506840682651) (lf 109964250431534) (lf 121506840682651) (lf 121506840682651)) (node (lf 12819325083) (lf 9297996777246626889772) (lf 12819325083) (lf 12819325083)) (node (lf 17114603739) (lf 1071944679627227168) (lf 17114603739) (lf 17114603739)) (lf 17249067247)) (node (node (lf 8265006124671490523280) (lf 136355549569144) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 12953575583) (lf 1117018066946818148) (lf 12953575583) (lf 12953575583)) (lf 1108012517094375590) (lf 3490077))) (node (node (node (lf 110511187370119) (lf 3318163) (lf 110511187370119) (lf 110511187370119)) (node (lf 11142328850567662002214) (lf 1144052853481914492) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 13490503876) (lf 96766150443016) (lf 13490503876) (lf 13490503876)) (lf 1007715)) (node (node (lf 2080579607) (lf 138551552508028) (lf 2080579607) (lf 2080579607)) (node (lf 516153) (lf 1135039057962696732) (lf 516153) (lf 516153)) (node (lf 1761367) (lf 13153992772) (lf 1761367) (lf 1761367)) (lf 16980598971)) (node (node (lf 10551816850933027127318) (lf 963877535123947578) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 35738221977629) (lf 8486340039101441851438) (lf 35738221977629) (lf 35738221977629)) (node (lf 1144037465285902494) (lf 120953259130960) (lf 1144037465285902494) (lf 1144037465285902494)) (lf 141304359002353)) (node (node (lf 10773348927599102148612) (lf 123155772473372) (lf 10773348927599102148612) (lf 10773348927599102148612)) (node (lf 35737953509409) (lf 12013600776) (lf 35737953509409) (lf 35737953509409)) (lf 8255299691) (lf 3457327))))) (node (node (node (node (node (lf 90117) (lf 3260721) (lf 90117) (lf 90117)) (node (lf 6912548903) (lf 783718703803252776) (lf 6912548903) (lf 6912548903)) (node (lf 96718788228421268288241712) (lf 9529876494) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 1941739)) (node (node (lf 92919001391241) (lf 3424615) (lf 92919001391241) (lf 92919001391241)) (node (lf 16040468655) (lf 1080956279746527256) (lf 16040468655) (lf 16040468655)) (node (lf 647235) (lf 120955406614536) (lf 647235) (lf 647235)) (lf 2007251)) (node (node (lf 14429659287) (lf 109964250251288) (lf 14429659287) (lf 14429659287)) (node (lf 1515687) (lf 1008905283181117470) (lf 1515687) (lf 1515687)) (node (lf 14430036119) (lf 140750642741316) (lf 14430036119) (lf 14430036119)) (lf 2072701)) (node (node (lf 88521357582479) (lf 109964250579008) (lf 88521357582479) (lf 88521357582479)) (node (lf 33538661785629) (lf 1008908583192444980) (lf 33538661785629) (lf 33538661785629)) (lf 15101304993) (lf 141304358904001))) (node (node (node (lf 1204359) (lf 3440955) (lf 1204359) (lf 1204359)) (node (lf 3825606697) (lf 123156846215212) (lf 3825606697) (lf 3825606697)) (node (lf 141300197695665) (lf 13154312260) (lf 141300197695665) (lf 141300197695665)) (lf 139104396091621)) (node (node (lf 9961593105864873598986) (lf 3309935) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 11215908654132681343016) (lf 1117024659184746520) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1053962173398220994) (lf 9530310670) (lf 1053962173398220994) (lf 1053962173398220994)) (lf 8389566517)) (node (node (lf 88520954929289) (lf 1144021518205829148) (lf 88520954929289) (lf 88520954929289)) (node (lf 3825639449) (lf 1008901985317273640) (lf 3825639449) (lf 3825639449)) (node (lf 14832853203) (lf 15838576744) (lf 14832853203) (lf 14832853203)) (lf 141304224768221)) (node (node (lf 35736342749209) (lf 16107765955) (lf 35736342749209) (lf 35736342749209)) (node (lf 106115557138605) (lf 9150620990736868098106) (lf 106115557138605) (lf 106115557138605)) (lf 6778806341) (lf 3318163))) (node (node (node (lf 1543577607) (lf 3293509) (lf 1543577607) (lf 1543577607)) (node (lf 12550791331) (lf 109964048859200) (lf 12550791331) (lf 12550791331)) (node (lf 1859779) (lf 974952) (lf 1859779) (lf 1859779)) (lf 69826438291503)) (node (node (lf 96767761850504) (lf 3441021) (lf 96767761850504) (lf 96767761850504)) (node (lf 132503030833321) (lf 6862999529118679597084) (lf 132503030833321) (lf 132503030833321)) (node (lf 1695887) (lf 103364830920736) (lf 1695887) (lf 1695887)) (lf 974935)) (node (node (lf 981886983952629915) (lf 878300894926897196) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12416524441) (lf 1080990365681238056) (lf 12416524441) (lf 12416524441)) (node (lf 123709890928845) (lf 7231970438291049119770) (lf 123709890928845) (lf 123709890928845)) (lf 9445872513900345131196)) (node (node (lf 106113677893777) (lf 138553499082876) (lf 106113677893777) (lf 106113677893777)) (node (lf 4362592303) (lf 1035953272043389028) (lf 4362592303) (lf 4362592303)) (lf 61029942616163) (lf 3293455))) (node (node (node (lf 13356032135) (lf 3342673) (lf 13356032135) (lf 13356032135)) (node (lf 15906349229) (lf 16107962512) (lf 15906349229) (lf 15906349229)) (node (lf 12027736550504854511682) (lf 1112497972765573188) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 9372026984762097385646)) (node (node (lf 12147957893) (lf 94567664214060) (lf 12147957893) (lf 12147957893)) (node (lf 417811) (lf 131954818383900) (lf 417811) (lf 417811)) (node (lf 5704933445) (lf 130853695766576) (lf 5704933445) (lf 5704933445)) (lf 2056315)) (node (node (lf 14832378013) (lf 1135014320159031342) (lf 14832378013) (lf 14832378013)) (node (lf 35738222026805) (lf 1080980470344876076) (lf 35738222026805) (lf 35738222026805)) (node (lf 17114603727) (lf 7305793462074738245692) (lf 17114603727) (lf 17114603727)) (lf 9445881521099734106302)) (node (node (lf 15235080355) (lf 1144052856904466556) (lf 15235080355) (lf 15235080355)) (node (lf 12819226783) (lf 138554573062268) (lf 12819226783) (lf 12819226783)) (lf 66527500754985) (lf 3211553)))) (node (node (node (node (lf 90119) (lf 3391797) (lf 90119) (lf 90119)) (node (lf 11745435815) (lf 109962438246440) (lf 11745435815) (lf 11745435815)) (node (lf 96718788228420168508112928) (lf 12013748250) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (lf 1925347)) (node (node (lf 6198790635083801870468) (lf 3211625) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 11745419407) (lf 1008905282778464280) (lf 11745419407) (lf 11745419407)) (node (lf 876635) (lf 140746616209416) (lf 876635) (lf 876635)) (lf 2056419)) (node (node (lf 14429708439) (lf 1116999920173121560) (lf 14429708439) (lf 14429708439)) (node (lf 1466535) (lf 123158725378078) (lf 1466535) (lf 1466535)) (node (lf 8120885273) (lf 129755660517446) (lf 8120885273) (lf 8120885273)) (lf 70926889558125)) (node (node (lf 12819112095) (lf 1026927930309902400) (lf 12819112095) (lf 12819112095)) (node (lf 95509714830349899919622172) (lf 1080969475765305396) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 6913040483) (lf 141303956250849))) (node (node (node (lf 1597587) (lf 3277117) (lf 1597587) (lf 1597587)) (node (lf 7046897705) (lf 864786795630952494) (lf 7046897705) (lf 7046897705)) (node (lf 9445602264933595545776) (lf 13288529990) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 139104127590605)) (node (node (lf 927828394321764486) (lf 3424627) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 1369129474381430824) (lf 1008898685977034780) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 129757137707204) (lf 87971265249306) (lf 129757137707204) (lf 129757137707204)) (lf 16712114389)) (node (node (lf 101715631349897) (lf 131954482855966) (lf 101715631349897) (lf 101715631349897)) (node (lf 8120705081) (lf 1080969474959999016) (lf 8120705081) (lf 8120705081)) (node (lf 2056411) (lf 140753327095916) (lf 2056411) (lf 2056411)) (lf 139105067049149)) (node (node (lf 1297071879269629980) (lf 123159530987604) (lf 1297071879269629980) (lf 1297071879269629980)) (node (lf 103915996946589) (lf 1080980471687053376) (lf 103915996946589) (lf 103915996946589)) (lf 7852597349) (lf 3547567))) (node (node (node (lf 2617368583) (lf 3227975) (lf 2617368583) (lf 2617368583)) (node (lf 128654538801314) (lf 1116998270368809024) (lf 128654538801314) (lf 128654538801314)) (node (lf 1459221259480481796) (lf 15838666860) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 13503584176538181550126)) (node (node (lf 1237139) (lf 3408255) (lf 1237139) (lf 1237139)) (node (lf 106114751733905) (lf 1080962877084827676) (lf 106114751733905) (lf 106114751733905)) (node (lf 22549241934) (lf 120957017227296) (lf 22549241934) (lf 22549241934)) (lf 2023639)) (node (node (lf 33537319477275) (lf 123158389948460) (lf 33537319477275) (lf 33537319477275)) (node (lf 11584834534455804051482) (lf 6862999537914772619308) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 139103053717661) (lf 792721500716531744) (lf 139103053717661) (lf 139103053717661)) (lf 9445872510601273245884)) (node (node (lf 123705863905425) (lf 1117018065000661092) (lf 123705863905425) (lf 123705863905425)) (node (lf 4228341791) (lf 1117019164847833190) (lf 4228341791) (lf 4228341791)) (lf 57731273252903) (lf 3490073))) (node (node (node (lf 1188963496369373188) (lf 3227993) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 26941189316623) (lf 1117018061578109028) (lf 26941189316623) (lf 26941189316623)) (node (lf 118210990497927) (lf 108863664291910) (lf 118210990497927) (lf 118210990497927)) (lf 141303419363505)) (node (node (lf 810733705035399300) (lf 15033565251) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 1466515) (lf 131956428996636) (lf 1466515) (lf 1466515)) (node (lf 14832804051) (lf 12617121852) (lf 14832804051) (lf 14832804051)) (lf 8389615675)) (node (node (lf 1302559) (lf 1026927929504596020) (lf 1302559) (lf 1302559)) (node (lf 33539064504365) (lf 1080989266438029356) (lf 33539064504365) (lf 33539064504365)) (node (lf 17114554527) (lf 9445615774628938547260) (lf 17114554527) (lf 17114554527)) (lf 70927023808577)) (node (node (lf 3557138473) (lf 123155504037912) (lf 3557138473) (lf 3557138473)) (node (lf 35738356260913) (lf 1117024664285020260) (lf 35738356260913) (lf 35738356260913)) (lf 1621361843598311464) (lf 3195173)))) (node (node (node (node (lf 286739) (lf 3359031) (lf 286739) (lf 286739)) (node (lf 15503515811) (lf 1035920282936459304) (lf 15503515811) (lf 15503515811)) (node (lf 141300197744801) (lf 16577200160) (lf 141300197744801) (lf 141300197744801)) (lf 68726792429613)) (node (node (lf 7379454317793767399558) (lf 3178861) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 16040452239) (lf 1080969473886257176) (lf 16040452239) (lf 16040452239)) (node (lf 1794253) (lf 84671925010446) (lf 1794253) (lf 1794253)) (lf 1859763)) (node (node (lf 2214797335) (lf 878307490923020316) (lf 2214797335) (lf 2214797335)) (node (lf 2023615) (lf 131956429013022) (lf 2023615) (lf 2023615)) (node (lf 189124053745688) (lf 852048) (lf 189124053745688) (lf 189124053745688)) (lf 70926889361469)) (node (node (lf 10671579279) (lf 1116999922857476160) (lf 10671579279) (lf 10671579279)) (node (lf 106115557187741) (lf 9298276004821570879540) (lf 106115557187741) (lf 106115557187741)) (lf 15772459235) (lf 9482770506747171700960))) (node (node (node (lf 73733) (lf 3473729) (lf 73733) (lf 73733)) (node (lf 97318121824393) (lf 1116988374764159022) (lf 97318121824393) (lf 97318121824393)) (node (lf 9445602263833815416992) (lf 974928) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 9298240007368016167084)) (node (node (lf 88520417992841) (lf 3408249) (lf 88520417992841) (lf 88520417992841)) (node (lf 132503030849709) (lf 9150341751067296202780) (lf 132503030849709) (lf 132503030849709)) (node (lf 5436465167) (lf 108861986488346) (lf 5436465167) (lf 5436465167)) (lf 16980549813)) (node (node (lf 85232590831888008332066826) (lf 109964250382376) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 94300641436780481642561560) (lf 131954818482216) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 1810525) (lf 7305703364793423233038) (lf 1810525) (lf 1810525)) (lf 141304224653533)) (node (node (lf 123705863954589) (lf 1035945575126450262) (lf 123705863954589) (lf 123705863954589)) (node (lf 7084401006900703232156) (lf 1144046259633373248) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 134706081079493) (lf 3227913))) (node (node (node (lf 9597689991) (lf 3195211) (lf 9597689991) (lf 9597689991)) (node (lf 1417261) (lf 125357748519012) (lf 1417261) (lf 1417261)) (node (lf 125907571875973) (lf 15972884590) (lf 125907571875973) (lf 125907571875973)) (lf 132507192058031)) (node (node (lf 10537345171) (lf 3211649) (lf 10537345171) (lf 10537345171)) (node (lf 7084346957107568115856) (lf 1008908581581832220) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 5839167571) (lf 140748226822176) (lf 5839167571) (lf 5839167571)) (lf 8658034745)) (node (node (lf 10478164998020239958042) (lf 1116999921515298860) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 12685107355) (lf 9297969755648862617644) (lf 12685107355) (lf 12685107355)) (node (lf 9298167940976811278492) (lf 87967910199328) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 14093889002893577470014)) (node (node (lf 8265006124671624773784) (lf 1117019164512288870) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 8523341855) (lf 1117024663211278420) (lf 8523341855) (lf 8523341855)) (lf 131407143297191) (lf 3277083))) (node (node (node (lf 1188972293469052932) (lf 3277149) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 61026049777679) (lf 136355549151352) (lf 61026049777679) (lf 61026049777679)) (node (lf 8486466154191170060422) (lf 78074452492296) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1153054011731837104)) (node (node (lf 954862087519223940) (lf 16107307075) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 16443187381) (lf 1080989265364287516) (lf 16443187381) (lf 16443187381)) (node (lf 16443482325) (lf 130854501072956) (lf 16443482325) (lf 16443482325)) (lf 17114833147)) (node (node (lf 34636831121423) (lf 1135014320561684532) (lf 34636831121423) (lf 34636831121423)) (node (lf 68723570860077) (lf 1135039059036438572) (lf 68723570860077) (lf 68723570860077)) (node (lf 17114456223) (lf 8707854102468317904964) (lf 17114456223) (lf 17114456223)) (lf 1729453183866961984)) (node (node (lf 10773132750418941853700) (lf 810733704497758236) (lf 10773132750418941853700) (lf 10773132750418941853700)) (node (lf 35738221944865) (lf 1144050660901109880) (lf 35738221944865) (lf 35738221944865)) (lf 7315742819) (lf 3440941)))) (node (node (node (node (lf 1106053) (lf 3522871) (lf 1106053) (lf 1106053)) (node (lf 8486285992611741450374) (lf 1144006673993547816) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 106115557105825) (lf 16577331248) (lf 106115557105825) (lf 106115557105825)) (lf 13429788191944845590572)) (node (node (lf 1171471) (lf 3309933) (lf 1171471) (lf 1171471)) (node (lf 1450033) (lf 1035951069798907928) (lf 1450033) (lf 1450033)) (node (lf 1925327) (lf 107761669537806) (lf 1925327) (lf 1925327)) (lf 8121131109)) (node (node (lf 3825410057) (lf 123158389817372) (lf 3825410057) (lf 3825410057)) (node (lf 9076653869361316282518) (lf 900814494748737576) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 8255152219) (lf 14764802140) (lf 8255152219) (lf 8255152219)) (lf 114852675792889672658419804)) (node (node (lf 7010483411371519295630) (lf 117661167542358) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 139100906021045) (lf 1008923976758116410) (lf 139100906021045) (lf 139100906021045)) (lf 8634112179769926238370) (lf 9482770504547611443392))) (node (node (node (lf 13221568645) (lf 3178821) (lf 13221568645) (lf 13221568645)) (node (lf 96768366002312) (lf 864793392700719162) (lf 96768366002312) (lf 96768366002312)) (node (lf 811075) (lf 14764925020) (lf 811075) (lf 811075)) (lf 9298240007367613317292)) (node (node (lf 87970662170760) (lf 3219847) (lf 87970662170760) (lf 87970662170760)) (node (lf 106114751783057) (lf 1008900885000323100) (lf 106114751783057) (lf 106114751783057)) (node (lf 1695943) (lf 129752707727386) (lf 1695943) (lf 1695943)) (lf 9298276040562678857908)) (node (node (lf 120407194837147) (lf 131954482937896) (lf 120407194837147) (lf 120407194837147)) (node (lf 16711622837) (lf 131956429094952) (lf 16711622837) (lf 16711622837)) (node (lf 1567320846287716380) (lf 8707754993589701623822) (lf 1567320846287716380) (lf 1567320846287716380)) (lf 139104664527037)) (node (node (lf 123705863954577) (lf 126458871177318) (lf 123705863954577) (lf 123705863954577)) (node (lf 9298010295745849426076) (lf 126458871218278) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 134155788370116) (lf 3162383))) (node (node (node (lf 10134610055) (lf 3211601) (lf 10134610055) (lf 10134610055)) (node (lf 7315365933) (lf 123159664787542) (lf 7315365933) (lf 7315365933)) (node (lf 8412634141899923931268) (lf 17181892736) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 140203773485231)) (node (node (lf 14295670931) (lf 85771571191836) (lf 14295670931) (lf 14295670931)) (node (lf 8855301943827363070096) (lf 900825489059872796) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 14430134419) (lf 11811815472) (lf 14430134419) (lf 14430134419)) (lf 1153058410315284664)) (node (node (lf 12684861595) (lf 123156979802158) (lf 12684861595) (lf 12684861595)) (node (lf 16845889723) (lf 1080969475228434476) (lf 16845889723) (lf 16845889723)) (node (lf 15101288607) (lf 7231970450385677025328) (lf 15101288607) (lf 15101288607)) (lf 141304358887615)) (node (node (lf 1335331) (lf 138554572824700) (lf 1335331) (lf 1335331)) (node (lf 17114341567) (lf 1135032465456332900) (lf 17114341567) (lf 17114341567)) (lf 1108016365720617126) (lf 3359007))) (node (node (node (lf 110512261111943) (lf 3514795) (lf 110512261111943) (lf 110512261111943)) (node (lf 11142328850567594819598) (lf 1008892088638734360) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 110514207752328) (lf 103363220307976) (lf 110514207752328) (lf 110514207752328)) (lf 1007667)) (node (node (lf 5838675991) (lf 139651064135806) (lf 5838675991) (lf 5838675991)) (node (lf 516135) (lf 6862945487022662680606) (lf 516135) (lf 516135)) (node (lf 5839151175) (lf 120959433146436) (lf 5839151175) (lf 5839151175)) (lf 17114816747)) (node (node (lf 10551816850933027094542) (lf 123158390063162) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 68723839311925) (lf 9150422825756193669166) (lf 68723839311925) (lf 68723839311925)) (node (lf 1144037465285836958) (lf 1153052355081388112) (lf 1144037465285836958) (lf 1144037465285836958)) (lf 141304359002337)) (node (node (lf 10773348927599370584068) (lf 131951865495580) (lf 10773348927599370584068) (lf 10773348927599370584068)) (node (lf 70922862534705) (lf 9127780360) (lf 70922862534705) (lf 70922862534705)) (lf 13355992209000642732130) (lf 3522863))))) (node (node (node (node (node (lf 155653) (lf 3309873) (lf 155653) (lf 155653)) (node (lf 3154436103) (lf 810740301567524904) (lf 3154436103) (lf 3154436103)) (node (lf 96718788228421268288241696) (lf 12013649934) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 16040943843)) (node (node (lf 110511187435657) (lf 3457383) (lf 110511187435657) (lf 110511187435657)) (node (lf 97318524477583) (lf 1008900884731887640) (lf 97318524477583) (lf 97318524477583)) (node (lf 745551) (lf 9127657480) (lf 745551) (lf 745551)) (lf 2007219)) (node (node (lf 10671546515) (lf 123158389784600) (lf 10671546515) (lf 10671546515)) (node (lf 1515671) (lf 1008908581716049950) (lf 1515671) (lf 1515671)) (node (lf 1108003719927611542) (lf 13288210502) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 70926889607261)) (node (node (lf 10805829783) (lf 954870336271843392) (lf 10805829783) (lf 10805829783)) (node (lf 68723570810925) (lf 1080966177230372916) (lf 68723570810925) (lf 68723570810925)) (lf 17248821409) (lf 141304224751841))) (node (node (node (lf 1335431) (lf 3473723) (lf 1335431) (lf 1335431)) (node (lf 3288670217) (lf 131952939237420) (lf 3288670217) (lf 3288670217)) (node (lf 141300197695649) (lf 16577495108) (lf 141300197695649) (lf 141300197695649)) (lf 132507057823917)) (node (node (lf 81605370723245044522893318) (lf 3482023) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 11215908654132681343016) (lf 1135039057694261272) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14832738501) (lf 129751902421006) (lf 14832738501) (lf 14832738501)) (lf 7852564533)) (node (node (lf 10805780617) (lf 878307491057238046) (lf 10805780617) (lf 10805780617)) (node (lf 8120639541) (lf 9150395800859894513704) (lf 8120639541) (lf 8120639541)) (node (lf 16846135515) (lf 15972810856) (lf 16846135515) (lf 16846135515)) (lf 141304224768189)) (node (node (lf 35736342732825) (lf 136352865214584) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115557073053) (lf 1135039059975962682) (lf 106115557073053) (lf 106115557073053)) (lf 64328745951333) (lf 3416479))) (node (node (node (lf 2617319431) (lf 3342661) (lf 2617319431) (lf 2617319431)) (node (lf 15772016803) (lf 123158188392512) (lf 15772016803) (lf 15772016803)) (node (lf 1613893) (lf 2023528) (lf 1613893) (lf 1613893)) (lf 13503584176538450182222)) (node (node (lf 1204243) (lf 3539325) (lf 1204243) (lf 1204243)) (node (lf 106114751766673) (lf 7084360458003596869660) (lf 106114751766673) (lf 106114751766673)) (node (lf 16040714383) (lf 107762877497376) (lf 16040714383) (lf 16040714383)) (lf 2040055)) (node (node (lf 981886983818403986) (lf 864785690951942188) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 16711622825) (lf 1117024660258488360) (lf 16711622825) (lf 16711622825)) (node (lf 139103322218709) (lf 8781496940485470027802) (lf 139103322218709) (lf 139103322218709)) (lf 9445872513900345000124)) (node (node (lf 123705863938193) (lf 139653010710654) (lf 123705863938193) (lf 123705863938193)) (node (lf 4362592287) (lf 131956697792612) (lf 4362592287) (lf 4362592287)) (lf 57731273482311) (lf 3326223))) (node (node (node (lf 7305658333200028598407) (lf 3162451) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 130304812916909) (lf 136354475409528) (lf 130304812916909) (lf 130304812916909)) (node (lf 12027664488512300269574) (lf 107764152664132) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 9372022478413690945710)) (node (node (lf 14295441541) (lf 107214867136570) (lf 14295441541) (lf 14295441541)) (node (lf 1482931) (lf 1135017067730141212) (lf 1482931) (lf 1482931)) (node (lf 6241820741) (lf 140749300564016) (lf 6241820741) (lf 6241820741)) (lf 8523849851)) (node (node (lf 121508719763613) (lf 878307492533633076) (lf 121508719763613) (lf 121508719763613)) (node (lf 35738222026797) (lf 131956429127724) (lf 35738222026797) (lf 35738222026797)) (node (lf 15101190303) (lf 8117450201319434911804) (lf 15101190303) (lf 15101190303)) (lf 2105473)) (node (node (lf 1859747) (lf 756688309945958424) (lf 1859747) (lf 1859747)) (node (lf 17114325167) (lf 139654084690046) (lf 17114325167) (lf 17114325167)) (lf 66527500738601) (lf 3244321)))) (node (node (node (node (lf 155655) (lf 3424565) (lf 155655) (lf 155655)) (node (lf 11342766215) (lf 954855489643642920) (lf 11342766215) (lf 11342766215)) (node (lf 106115691421857) (lf 10737836064) (lf 106115691421857) (lf 106115691421857)) (lf 2056427)) (node (node (lf 7379382255801213173892) (lf 3228009) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 16040452263) (lf 9297969744653746339864) (lf 16040452263) (lf 16040452263)) (node (lf 12175328519692063621130) (lf 792708306576998408) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 2056403)) (node (node (lf 14429642887) (lf 878288799225069596) (lf 14429642887) (lf 14429642887)) (node (lf 1466519) (lf 131954818400286) (lf 1466519) (lf 1466519)) (node (lf 8120868889) (lf 130855172161606) (lf 8120868889) (lf 8120868889)) (lf 70926889558109)) (node (node (lf 87421577519247) (lf 1035935129564659776) (lf 87421577519247) (lf 87421577519247)) (node (lf 95509714830349899516968988) (lf 9298023803242437673012) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 7181492323) (lf 141303956250817))) (node (node (node (lf 1597603) (lf 3350935) (lf 1597603) (lf 1597603)) (node (lf 7046766601) (lf 954858788178526254) (lf 7046766601) (lf 7046766601)) (node (lf 9445602264933595545760) (lf 16577511494) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 139104127590573)) (node (node (lf 927837190414786694) (lf 3539315) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 1369129474381414440) (lf 8412471988117571960860) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 1695823) (lf 96767358402586) (lf 1695823) (lf 1695823)) (lf 16712114357)) (node (node (lf 828750302635278472) (lf 1116999920575774750) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 3825541145) (lf 123158725460008) (lf 3825541145) (lf 3825541145)) (node (lf 1794203) (lf 140753461313646) (lf 1794203) (lf 1794203)) (lf 141304224719085)) (node (node (lf 1297071879269629976) (lf 1035944475614822484) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 139100905971885) (lf 131956429291584) (lf 139100905971885) (lf 139100905971885)) (lf 7047258181) (lf 3383707))) (node (node (node (lf 4764852231) (lf 3293511) (lf 4764852231) (lf 4764852231)) (node (lf 128655344124076) (lf 1135012668878323776) (lf 128655344124076) (lf 128655344124076)) (node (lf 11953940565910645915652) (lf 16577822828) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 132507192090855)) (node (node (lf 1269907) (lf 3441023) (lf 1269907) (lf 1269907)) (node (lf 132504104607913) (lf 9150395794262824747036) (lf 132504104607913) (lf 132504104607913)) (node (lf 22549241934) (lf 10738270240) (lf 22549241934) (lf 22549241934)) (lf 2039929)) (node (node (lf 51129505521691) (lf 1026927928967725100) (lf 51129505521691) (lf 51129505521691)) (node (lf 11585104751533025091634) (lf 7084360466799689891884) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 9298167940976811344076) (lf 7231970441589584003104) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 2089087)) (node (node (lf 123708011454617) (lf 1135032463510175844) (lf 123708011454617) (lf 123708011454617)) (node (lf 8523341883) (lf 136355549610104) (lf 8523341883) (lf 8523341883)) (lf 108203214782563847118798886) (lf 3162395))) (node (node (node (lf 1188972292462395396) (lf 3178845) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 61026184060967) (lf 1135032460087623780) (lf 61026184060967) (lf 61026184060967)) (node (lf 8486466157489772093634) (lf 12013338704) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 141303419347121)) (node (node (lf 954848893111255172) (lf 15033983120) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 1482805) (lf 1117015863360159772) (lf 1482805) (lf 1482805)) (node (lf 14295916741) (lf 120958896275516) (lf 14295916741) (lf 14295916741)) (lf 8523833451)) (node (node (lf 18144022454287) (lf 1035935128759353396) (lf 18144022454287) (lf 18144022454287)) (node (lf 33539064504349) (lf 9150611975841031946284) (lf 33539064504349) (lf 33539064504349)) (node (lf 17114521807) (lf 8707755018878469062716) (lf 17114521807) (lf 17114521807)) (lf 70926889590849)) (node (node (lf 6778363945) (lf 1035911486843437080) (lf 6778363945) (lf 6778363945)) (node (lf 35738356162593) (lf 1135039062794535012) (lf 35738356162593) (lf 35738356162593)) (lf 1621361843598295080) (lf 3227941)))) (node (node (node (node (lf 548883) (lf 3408183) (lf 548883) (lf 548883)) (node (lf 11745419399) (lf 131952670801960) (lf 11745419399) (lf 11745419399)) (node (lf 106115557171377) (lf 11811577904) (lf 106115557171377) (lf 106115557171377)) (lf 1639378441399517284)) (node (node (lf 7379454317793767399556) (lf 3195245) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 131403384938639) (lf 123158725328920) (lf 131403384938639) (lf 131403384938639)) (node (lf 1925325) (lf 87970459942926) (lf 1925325) (lf 1925325)) (lf 1728691)) (node (node (lf 1677910025) (lf 109964250284060) (lf 1677910025) (lf 1677910025)) (node (lf 1368215) (lf 1117015863494377502) (lf 1368215) (lf 1368215)) (node (lf 189124053729304) (lf 15838576720) (lf 189124053729304) (lf 189124053729304)) (lf 68727329366109)) (node (node (lf 12819095707) (lf 1135014321366990912) (lf 12819095707) (lf 12819095707)) (node (lf 139101174472891) (lf 1080969476167958586) (lf 139101174472891) (lf 139101174472891)) (lf 15369789603) (lf 9482770506747171700928))) (node (node (node (lf 4630585349) (lf 3506497) (lf 4630585349) (lf 4630585349)) (node (lf 101716705222793) (lf 837768496401563700) (lf 101716705222793) (lf 101716705222793)) (node (lf 565315) (lf 2023504) (lf 565315) (lf 565315)) (lf 8855504637150434525356)) (node (node (lf 97316511015049) (lf 3449251) (lf 97316511015049) (lf 97316511015049)) (node (lf 106114751783081) (lf 6641602571436743295004) (lf 106114751783081) (lf 106114751783081)) (node (lf 7449731143) (lf 10335420442) (lf 7449731143) (lf 7449731143)) (lf 16443547861)) (node (node (lf 85232590957989897477251082) (lf 123158389915688) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12953526453) (lf 1117002670025932840) (lf 12953526453) (lf 12953526453)) (node (lf 68725718556701) (lf 7231970431693979353102) (lf 68725718556701) (lf 68725718556701)) (lf 141304224653501)) (node (node (lf 88521357598865) (lf 131955758227542) (lf 88521357598865) (lf 88521357598865)) (node (lf 9298023808194401697964) (lf 123159531028564) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 1099008066820260036) (lf 3260681))) (node (node (node (lf 10134560903) (lf 3244363) (lf 10134560903) (lf 10134560903)) (node (lf 4094042157) (lf 16107765904) (lf 4094042157) (lf 4094042157)) (node (lf 125908377247941) (lf 16577839214) (lf 125908377247941) (lf 125908377247941)) (lf 140203907735759)) (node (node (lf 12147957907) (lf 3277185) (lf 12147957907) (lf 12147957907)) (node (lf 8855301943827497320616) (lf 1080966175619760156) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 102157552558725185994768402) (lf 103365904662576) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 8121032761)) (node (node (lf 10805813403) (lf 1135014320024813612) (lf 10805813403) (lf 10805813403)) (node (lf 16845873339) (lf 7084387488397454164012) (lf 16845873339) (lf 16845873339)) (node (lf 9298154428528259072156) (lf 1153009474127659040) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 14093889002893308969022)) (node (node (lf 8265006124671624773776) (lf 1135033563021803622) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 12953575611) (lf 1080990368768245846) (lf 12953575611) (lf 12953575611)) (lf 1108016365720846534) (lf 3293467))) (node (node (node (lf 84122371432583) (lf 3293533) (lf 84122371432583) (lf 84122371432583)) (node (lf 61027123585039) (lf 138554572406908) (lf 61027123585039) (lf 61027123585039)) (node (lf 8486466157489704943750) (lf 84671522357256) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 140753663541424)) (node (node (lf 954862087519273092) (lf 16107724944) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 16443220149) (lf 9150611967044938924060) (lf 16443220149) (lf 16443220149)) (node (lf 16443416773) (lf 140750105870396) (lf 16443416773) (lf 16443416773)) (lf 16980599019)) (node (node (lf 17044242358287) (lf 878307492936286266) (lf 17044242358287) (lf 17044242358287)) (node (lf 68723570860061) (lf 9298276000423524368428) (lf 68723570860061) (lf 68723570860061)) (node (lf 1144037465285902542) (lf 108858631127110) (lf 1144037465285902542) (lf 1144037465285902542)) (lf 1729453183732744256)) (node (node (lf 10773348927599370633250) (lf 837755302262030364) (lf 10773348927599370633250) (lf 10773348927599370633250)) (node (lf 70922862567473) (lf 1144052859924365436) (lf 70922862567473) (lf 70922862567473)) (lf 8255283307) (lf 3408175)))) (node (node (node (node (lf 1204357) (lf 3309881) (lf 1204357) (lf 1204357)) (node (lf 1384489) (lf 810742500590780460) (lf 1384489) (lf 1384489)) (node (lf 141300197728433) (lf 12617932860) (lf 141300197728433) (lf 141300197728433)) (lf 1639378441399468076)) (node (node (lf 9961448981879698046982) (lf 3342701) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 35737416622125) (lf 131956428963864) (lf 35737416622125) (lf 35737416622125)) (node (lf 1794243) (lf 108861181181966) (lf 1794243) (lf 1794243)) (lf 8121131061)) (node (node (lf 10330428900450345598984) (lf 131954482839580) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1515577) (lf 8412490009113151242280) (lf 1515577) (lf 1515577)) (node (lf 6241869851) (lf 129757136912476) (lf 6241869851) (lf 6241869851)) (lf 114852675792889672658419772)) (node (node (lf 1318945) (lf 15034024131) (lf 1318945) (lf 1318945)) (node (lf 103916399599773) (lf 1035951072080609338) (lf 103916399599773) (lf 103916399599773)) (lf 1876069) (lf 9482761497348356702400))) (node (node (node (lf 1613957) (lf 3195205) (lf 1613957) (lf 1613957)) (node (lf 101166412513416) (lf 109963646206010) (lf 101166412513416) (lf 101166412513416)) (node (lf 1614019) (lf 16577691740) (lf 1614019) (lf 1614019)) (lf 1957999)) (node (node (lf 96766755192968) (lf 3375485) (lf 96766755192968) (lf 96766755192968)) (node (lf 132504104607919) (lf 1080958479038251036) (lf 132504104607919) (lf 132504104607919)) (node (lf 16040714439) (lf 130852219371546) (lf 16040714439) (lf 16040714439)) (lf 991351)) (node (node (lf 120409073901723) (lf 1116999921246863400) (lf 120409073901723) (lf 120409073901723)) (node (lf 12953526441) (lf 1117015864165466152) (lf 12953526441) (lf 12953526441)) (node (lf 12839492372788973043740) (lf 8781541969884674048014) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 139104664395965)) (node (node (lf 123708011454623) (lf 16107962435) (lf 123708011454623) (lf 123708011454623)) (node (lf 9298023808193998979228) (lf 16107962568) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 1099008066820260036) (lf 3211535))) (node (node (node (lf 11208351879) (lf 3244369) (lf 11208351879) (lf 11208351879)) (node (lf 1351139265865973805) (lf 1035945571703898198) (lf 1351139265865973805) (lf 1351139265865973805)) (node (lf 8412670170696942895236) (lf 1112497969141694478) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 9372026984762366017742)) (node (node (lf 10537345157) (lf 107212853870620) (lf 10537345157) (lf 10537345157)) (node (lf 434227) (lf 1008911880116764700) (lf 434227) (lf 434227)) (node (lf 8043744303020015894674) (lf 120958090969136) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 1153058410315284664)) (node (node (lf 14832345243) (lf 131953072824366) (lf 14832345243) (lf 14832345243)) (node (lf 16845856923) (lf 9298023798844391161900) (lf 16845856923) (lf 16845856923)) (node (lf 15101255887) (lf 8117450194722365145136) (lf 15101255887) (lf 15101255887)) (lf 17249067199)) (node (node (lf 319523) (lf 139654084452478) (lf 319523) (lf 319523)) (node (lf 12819325103) (lf 131956832206950) (lf 12819325103) (lf 12819325103)) (lf 9076870067985174806694) (lf 3440927))) (node (node (node (lf 110510650499205) (lf 3195235) (lf 110510650499205) (lf 110510650499205)) (node (lf 11879702695) (lf 1008893188150378520) (lf 11879702695) (lf 11879702695)) (node (lf 110514207752328) (lf 107761266884616) (lf 110514207752328) (lf 110514207752328)) (lf 111830139851395718072385586)) (node (node (lf 2080563207) (lf 878287699444989976) (lf 2080563207) (lf 2080563207)) (node (lf 93696104730989123072213014) (lf 1008898686111252510) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 5839052823) (lf 13154189380) (lf 5839052823) (lf 5839052823)) (lf 17114816731)) (node (node (lf 88521357615247) (lf 131954483085370) (lf 88521357615247) (lf 88521357615247)) (node (lf 35738221912093) (lf 131954818531374) (lf 35738221912093) (lf 35738221912093)) (node (lf 1144037465017401502) (lf 8781713149551467921500) (lf 1144037465017401502) (lf 1144037465017401502)) (lf 141304359002305)) (node (node (lf 10773348927599370633220) (lf 109961767157790) (lf 10773348927599370633220) (lf 10773348927599370633220)) (node (lf 70922862534689) (lf 16577003528) (lf 70922862534689) (lf 70922862534689)) (lf 16040960235) (lf 3178801))))) (node (node (node (node (node (lf 286725) (lf 3326257) (lf 286725) (lf 286725)) (node (lf 6912598055) (lf 837761899331797032) (lf 6912598055) (lf 6912598055)) (node (lf 96718788228421268288176160) (lf 9530433550) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (lf 16846282987)) (node (node (lf 110512261177481) (lf 3539303) (lf 110512261177481) (lf 110512261177481)) (node (lf 131404458762415) (lf 1080958478769815576) (lf 131404458762415) (lf 131404458762415)) (node (lf 876623) (lf 129751499767816) (lf 876623) (lf 876623)) (lf 2056439)) (node (node (lf 14429642899) (lf 1035935126880305176) (lf 14429642899) (lf 14429642899)) (node (lf 2023609) (lf 8486340030305348829214) (lf 2023609) (lf 2023609)) (node (lf 8120885333) (lf 120959567364166) (lf 8120885333) (lf 8120885333)) (lf 68727732019293)) (node (node (lf 105014166282383) (lf 963877535526600768) (lf 105014166282383) (lf 105014166282383)) (node (lf 68723570810909) (lf 9150422829054728552500) (lf 68723570810909) (lf 68723570810909)) (lf 141302345474209) (lf 141304224686305))) (node (node (node (lf 1597575) (lf 3506491) (lf 1597575) (lf 1597575)) (node (lf 7046832169) (lf 1116987275252531244) (lf 7046832169) (lf 7046832169)) (node (lf 141300197630113) (lf 13288128563) (lf 141300197630113) (lf 141300197630113)) (lf 139104396091565)) (node (node (lf 96217938927759) (lf 3359091) (lf 96217938927759) (lf 96217938927759)) (node (lf 1369121227842879528) (lf 1008893188418813980) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 15906480325) (lf 130851414065166) (lf 15906480325) (lf 15906480325)) (lf 16980582645)) (node (node (lf 12416458905) (lf 123158389833758) (lf 12416458905) (lf 12416458905)) (node (lf 4362543145) (lf 1008908582387138600) (lf 4362543145) (lf 4362543145)) (node (lf 14832853147) (lf 17180917864) (lf 14832853147) (lf 14832853147)) (lf 139105067180253)) (node (node (lf 10625612834976808796184) (lf 138551888470140) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 139101174472877) (lf 9298276008120105762874) (lf 139101174472877) (lf 139101174472877)) (lf 59930430971973) (lf 3449251))) (node (node (node (lf 4764803079) (lf 3162439) (lf 4764803079) (lf 4764803079)) (node (lf 15772115119) (lf 1026926277821235264) (lf 15772115119) (lf 15772115119)) (node (lf 1459221260487139394) (lf 15838576691) (lf 1459221260487139394) (lf 1459221260487139394)) (lf 13503516619794991923246)) (node (node (lf 1812127763) (lf 3359103) (lf 1812127763) (lf 1812127763)) (node (lf 132504104607917) (lf 900818891990007836) (lf 132504104607917) (lf 132504104607917)) (node (lf 22549241934) (lf 108862389141536) (lf 22549241934) (lf 22549241934)) (lf 2089207)) (node (node (lf 981886983952621714) (lf 878307491996762156) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 16711622809) (lf 1144046258022760488) (lf 16711622809) (lf 16711622809)) (node (lf 123709890928797) (lf 891797393983979546) (lf 123709890928797) (lf 123709890928797)) (lf 9445872513899808129212)) (node (node (lf 123708011454621) (lf 1035953271707844708) (lf 123708011454621) (lf 123708011454621)) (node (lf 8523358271) (lf 1117018065336205412) (lf 8523358271) (lf 8523358271)) (lf 61029942616135) (lf 3391763))) (node (node (node (lf 1122313) (lf 3424599) (lf 1122313) (lf 1122313)) (node (lf 129754989985965) (lf 139653010292862) (lf 129754989985965) (lf 129754989985965)) (node (lf 12027736546106338197510) (lf 135802840219716) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 141303419363565)) (node (node (lf 14295670937) (lf 107215269789760) (lf 14295670937) (lf 14295670937)) (node (lf 1532083) (lf 1008923974744850460) (lf 1532083) (lf 1532083)) (node (lf 7852499029) (lf 107764756545596) (lf 7852499029) (lf 7852499029)) (lf 8389615723)) (node (node (lf 14832607389) (lf 109964250480692) (lf 14832607389) (lf 14832607389)) (node (lf 35738222026781) (lf 1117015864433901612) (lf 35738222026781) (lf 35738222026781)) (node (lf 17114603679) (lf 882808888037507132) (lf 17114603679) (lf 17114603679)) (lf 70927023841401)) (node (node (lf 6778331171) (lf 783709907710230552) (lf 6778331171) (lf 6778331171)) (node (lf 17114325151) (lf 1135043460572610680) (lf 17114325151) (lf 17114325151)) (lf 1621361843598311524) (lf 3277089)))) (node (node (node (node (lf 286727) (lf 3473717) (lf 286727) (lf 286727)) (node (lf 15503532199) (lf 963862688898400296) (lf 15503532199) (lf 15503532199)) (node (lf 106115691323553) (lf 12013797408) (lf 106115691323553) (lf 106115691323553)) (lf 1941613)) (node (node (lf 7379454313395251101828) (lf 3309929) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 12819226767) (lf 1008908581313396760) (lf 12819226767) (lf 12819226767)) (node (lf 1695949) (lf 8117450172732132589576) (lf 1695949) (lf 1695949)) (lf 2056371)) (node (node (lf 7895918115861830975622) (lf 878300893853155356) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1564839) (lf 1008923974879068190) (lf 1564839) (lf 1564839)) (node (lf 189124053745748) (lf 140750776959046) (lf 189124053745748) (lf 189124053745748)) (lf 70926889492573)) (node (node (lf 10671579287) (lf 131954280783936) (lf 10671579287) (lf 10671579287)) (node (lf 106115557187765) (lf 1135030263480287284) (lf 106115557187765) (lf 106115557187765)) (lf 106993846205060452603936802) (lf 141303956119745))) (node (node (node (lf 873787397950718084) (lf 3375425) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 57728186064937) (lf 963865987433283630) (lf 57728186064937) (lf 57728186064937)) (node (lf 9445602264933595480224) (lf 655411) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 139104127393965)) (node (node (lf 927837191354318991) (lf 3252619) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 97318524526761) (lf 8486258964412544385052) (lf 97318524526761) (lf 97318524526761)) (node (lf 5436465223) (lf 103364428267546) (lf 5436465223) (lf 5436465223)) (lf 16980549861)) (node (node (lf 32437673631771) (lf 878296496611885096) (lf 32437673631771) (lf 32437673631771)) (node (lf 8120639529) (lf 1026930677478359080) (lf 8120639529) (lf 8120639529)) (node (lf 14698569883) (lf 6936669404126758780942) (lf 14698569883) (lf 14698569883)) (lf 141304224719069)) (node (node (lf 1297071879269613592) (lf 1117009268907638868) (lf 1297071879269613592) (lf 1297071879269613592)) (node (lf 139100905971869) (lf 1117024661869101120) (lf 139100905971869) (lf 139100905971869)) (lf 7315693637) (lf 3178761))) (node (node (node (lf 4764917767) (lf 3342663) (lf 4764917767) (lf 4764917767)) (node (lf 128655344107682) (lf 1144019868133081152) (lf 128655344107682) (lf 128655344107682)) (node (lf 117111747322053) (lf 15972810803) (lf 117111747322053) (lf 117111747322053)) (lf 140203907735787)) (node (node (lf 1728659) (lf 3473791) (lf 1728659) (lf 1728659)) (node (lf 132503030800529) (lf 9297969746852769595420) (lf 132503030800529) (lf 132503030800529)) (node (lf 22549241934) (lf 129753110380576) (lf 22549241934) (lf 22549241934)) (lf 8121131113)) (node (node (lf 51131384569883) (lf 1035935128222482476) (lf 51131384569883) (lf 51131384569883)) (node (lf 94905178124558541550665754) (lf 8486313016404165951532) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8265136760400524181660) (lf 8117450185926272122912) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 14093889002893577470062)) (node (node (lf 123708011454609) (lf 1144039662764933220) (lf 123708011454609) (lf 123708011454609)) (node (lf 4228243487) (lf 1135043458961997944) (lf 4228243487) (lf 4228243487)) (lf 108203214782563297027211302) (lf 3195163))) (node (node (node (lf 9740061028098481635332) (lf 3195229) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 34637904994319) (lf 131956831551590) (lf 34637904994319) (lf 34637904994319)) (node (lf 7896134315035445444742) (lf 129754385449040) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 140753663541484)) (node (node (lf 954862087519273106) (lf 125357412974692) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 11363716799950966136882) (lf 1135030261869674524) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 134705007206597) (lf 12617318460) (lf 134705007206597) (lf 134705007206597)) (lf 8523833435)) (node (node (lf 34636831121435) (lf 131954483036212) (lf 34636831121435) (lf 34636831121435)) (node (lf 68723570860085) (lf 9150620983040286703660) (lf 68723570860085) (lf 68723570860085)) (node (lf 14430101663) (lf 1062957271447371844) (lf 14430101663) (lf 14430101663)) (lf 1729453183866994808)) (node (node (lf 6778429481) (lf 1116976280136253464) (lf 6778429481) (lf 6778429481)) (node (lf 35738222010417) (lf 1117024664419237990) (lf 35738222010417) (lf 35738222010417)) (lf 1925227) (lf 3309861)))) (node (node (node (node (lf 548899) (lf 3424567) (lf 548899) (lf 548899)) (node (lf 15503581351) (lf 1116985076229275688) (lf 15503581351) (lf 15503581351)) (node (lf 106115557171361) (lf 12013928496) (lf 106115557171361) (lf 106115557171361)) (lf 1639370194860933164)) (node (node (lf 122891) (lf 3244397) (lf 122891) (lf 122891)) (node (lf 131404458745999) (lf 1035937875659374616) (lf 131404458745999) (lf 131404458745999)) (node (lf 1695939) (lf 96766553096206) (lf 1695939) (lf 1695939)) (lf 9224480056518695862450)) (node (node (lf 2214797321) (lf 954870333855924252) (lf 2214797321) (lf 2214797321)) (node (lf 2023591) (lf 1135030262003892254) (lf 2023591) (lf 2023591)) (node (lf 1794139) (lf 15972810832) (lf 1794139) (lf 1794139)) (lf 68727329235005)) (node (node (lf 10671546511) (lf 1144021520621748288) (lf 10671546511) (lf 10671546511)) (node (lf 103916399665325) (lf 9298023806540972556346) (lf 103916399665325) (lf 103916399665325)) (lf 15772475619) (lf 9482770506747171569856))) (node (node (node (lf 565253) (lf 3522881) (lf 565253) (lf 565253)) (node (lf 828759099802173576) (lf 864790094165835828) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 581699) (lf 14764703795) (lf 581699) (lf 581699)) (lf 9298240007368015970476)) (node (node (lf 97317584773263) (lf 3539321) (lf 97317584773263) (lf 97317584773263)) (node (lf 97318524493969) (lf 6862963500321660567580) (lf 97318524493969) (lf 97318524493969)) (node (lf 5302181903) (lf 120956614574106) (lf 5302181903) (lf 5302181903)) (lf 16443547829)) (node (node (lf 85232590957988797898440714) (lf 1026927928699289640) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 12416622761) (lf 8486457129393218813992) (lf 12416622761) (lf 12416622761)) (node (lf 1567320846287716436) (lf 7305757407988951777294) (lf 1567320846287716436) (lf 1567320846287716436)) (lf 141304224522429)) (node (node (lf 123705863954585) (lf 1117010368419266646) (lf 123705863954585) (lf 123705863954585)) (node (lf 9298023808194401697948) (lf 1026938376207237206) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 134156258156770) (lf 3293449))) (node (node (node (lf 11208302727) (lf 3293515) (lf 11208302727) (lf 11208302727)) (node (lf 7315267629) (lf 139651399680126) (lf 7315267629) (lf 7315267629)) (node (lf 8412670172896167502018) (lf 17180917811) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 140203907735727)) (node (node (lf 14295441555) (lf 3309953) (lf 14295441555) (lf 14295441555)) (node (lf 8855234388183685070992) (lf 9150422815860589019164) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14430150867) (lf 107763951239216) (lf 14430150867) (lf 14430150867)) (lf 113643749955258445950943288)) (node (node (lf 103914654638235) (lf 878307492130979886) (lf 103914654638235) (lf 103914654638235)) (node (lf 138001394393243) (lf 1080966176693501996) (lf 138001394393243) (lf 138001394393243)) (node (lf 9298167940976408625308) (lf 990879885931806752) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 14093884496544902529086)) (node (node (lf 8265006124671624741008) (lf 1144040762276560998) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 12953575599) (lf 1117024663345496150) (lf 12953575599) (lf 12953575599)) (lf 1108016365720846502) (lf 3326235))) (node (node (node (lf 110510650499207) (lf 3342685) (lf 110510650499207) (lf 110510650499207)) (node (lf 11142112670088899641358) (lf 1135043455203901560) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 110514274869385) (lf 87970057289736) (lf 110514274869385) (lf 110514274869385)) (lf 140753663525040)) (node (node (lf 1237015) (lf 136352529252472) (lf 1237015) (lf 1237015)) (node (lf 1098981675520925874) (lf 1117024659453181980) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 1098999269653364932) (lf 108864805060676) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 16980599003)) (node (node (lf 34636696870927) (lf 109964250529850) (lf 34636696870927) (lf 34636696870927)) (node (lf 35738221977645) (lf 1008908582789791790) (lf 35738221977645) (lf 35738221977645)) (node (lf 1008926177661403294) (lf 8781713137456840015942) (lf 1008926177661403294) (lf 1008926177661403294)) (lf 141304359002361)) (node (node (lf 10773348923201055637508) (lf 864776900026302492) (lf 10773348923201055637508) (lf 10773348923201055637508)) (node (lf 70922862567457) (lf 9127223304) (lf 70922862567457) (lf 70922862567457)) (lf 7449960547) (lf 3440943)))) (node (node (node (node (lf 1335429) (lf 3359035) (lf 1335429) (lf 1335429)) (node (lf 2751782921) (lf 837764098355052588) (lf 2751782921) (lf 2751782921)) (node (lf 141300197728417) (lf 13153894451) (lf 141300197728417) (lf 141300197728417)) (lf 132507057873125)) (node (node (lf 9961593097067773902854) (lf 3162479) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 35737416622121) (lf 1117015863091724312) (lf 35737416622121) (lf 35737416622121)) (node (lf 1925315) (lf 9530114062) (lf 1925315) (lf 1925315)) (lf 8389566565)) (node (node (lf 10805780631) (lf 1116999920441557020) (lf 10805780631) (lf 10805780631)) (node (lf 4362543157) (lf 9150359772062875484200) (lf 4362543157) (lf 4362543157)) (node (lf 6107586587) (lf 130856648556636) (lf 6107586587) (lf 6107586587)) (lf 114852675792889672658288700)) (node (node (lf 18144022470681) (lf 125357748936804) (lf 18144022470681) (lf 18144022470681)) (node (lf 139100906021037) (lf 1117015865373425722) (lf 139100906021037) (lf 139100906021037)) (lf 7047258211) (lf 3162371))) (node (node (node (lf 1105927) (lf 3227973) (lf 1105927) (lf 1105927)) (node (lf 101166882300040) (lf 123157785739322) (lf 101166882300040) (lf 101166882300040)) (node (lf 1630403) (lf 852019) (lf 1630403) (lf 1630403)) (lf 61030076833839)) (node (node (lf 96767761850510) (lf 3391869) (lf 96767761850510) (lf 96767761850510)) (node (lf 132503030849681) (lf 9150359765465805717532) (lf 132503030849681) (lf 132503030849681)) (node (lf 13893165199) (lf 140747824168986) (lf 13893165199) (lf 13893165199)) (lf 1040503)) (node (node (lf 837756402579759250) (lf 1135014319756378152) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12953526425) (lf 1080989266169593896) (lf 12953526425) (lf 12953526425)) (node (lf 1567320846287667228) (lf 9445624756539425865742) (lf 1567320846287667228) (lf 1567320846287667228)) (lf 139104127525053)) (node (node (lf 88521223381137) (lf 16107962563) (lf 88521223381137) (lf 88521223381137)) (node (lf 1564735) (lf 136354475868280) (lf 1564735) (lf 1564735)) (lf 134156258156740) (lf 3244303))) (node (node (node (lf 13355835527) (lf 3260753) (lf 13355835527) (lf 13355835527)) (node (lf 12685025453) (lf 125359359131748) (lf 12685025453) (lf 12685025453)) (node (lf 8412670172895966150788) (lf 135799216144398) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 8855513644349823500462)) (node (node (lf 12147990681) (lf 107212988088350) (lf 12147990681) (lf 12147990681)) (node (lf 483379) (lf 1080969474154692636) (lf 483379) (lf 483379)) (node (lf 1744981) (lf 11812012080) (lf 1744981) (lf 1744981)) (lf 136905708437688)) (node (node (lf 121508719730843) (lf 131954482987054) (lf 121508719730843) (lf 121508719730843)) (node (lf 9224227824150620029082) (lf 1117002670294368300) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 17114603735) (lf 8707746005082144538672) (lf 17114603735) (lf 17114603735)) (lf 17114816751)) (node (node (lf 811043) (lf 1135043458626453624) (lf 811043) (lf 811043)) (node (lf 12819325087) (lf 1117019166458445926) (lf 12819325087) (lf 12819325087)) (lf 66527500755045) (lf 3490079))) (node (node (node (lf 110511187370117) (lf 3359079) (lf 110511187370117) (lf 110511187370117)) (node (lf 12819243183) (lf 1008898685708599320) (lf 12819243183) (lf 12819243183)) (node (lf 13490503816) (lf 108860778528776) (lf 13490503816) (lf 13490503816)) (lf 2056437)) (node (node (lf 5838725143) (lf 878304192119652376) (lf 5838725143) (lf 5838725143)) (node (lf 1515699) (lf 1080956280149180446) (lf 1515699) (lf 1515699)) (node (lf 12618104419007622332438) (lf 129755526299716) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 17114816699)) (node (node (lf 105014166282395) (lf 1116999922454822970) (lf 105014166282395) (lf 105014166282395)) (node (lf 68723839311917) (lf 1035951071275302958) (lf 68723839311917) (lf 68723839311917)) (lf 1144034166482518174) (lf 141304358969537)) (node (node (lf 1368103) (lf 131951999713310) (lf 1368103) (lf 1368103)) (node (lf 70922862469153) (lf 1112497968739041288) (lf 70922862469153) (lf 70922862469153)) (lf 15906726115) (lf 3211569))))))
set_option maxRecDepth 524288 in
private def p27709 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18347324e7b8d2e110c0f2802e9ccb182c34b4e3d85263a6a70fc5211c791fa641687e89aef14842c087590a9a15d46b6c6cb1c3d181630386050d2d31766b68c5d1aed39260c48e549aef342c38c8d069a7f0fcc0d54c5d9ada317469f87030a42160c0b185529a7f317468284ad096612c469f8e491a7635dc0c48e7a9c9312cc7248c9c9a7f342c25884b30b0639942498d6d0e0612b43888e491a7a34fc72a8759036206142ba8e1f0aa139266b687110962124c25681891a1e39546864c5d9a0a342c25984b10a4239246b68703095a1c4474c8c5d1a7a34fc2c08ea19d061d642a68e210ae93a662588d6d0e0612b42908c2d1a1e34342c08e830eb215340cb8e989c9339242598d049c9339246828ea31d42342a751cea319393a8664e84b1094a3aa414d84ad090e343473d816b03263a847654ecd84ce2882724cd051a1612c414d80bf1d46030c02984a51d523434724816b03263a842438ecb8c2e16bc67b4e49895a3922764c1630a9d366e6cd88949d8f14b40a14ec583ca094272ac5851ca93b0e3b0857a9d831d643304ebf8d4e1d2275ec5831bf312946fc4ebb88861a5a75cc5211d193ade01480ea9d6b045c0d74eb3867a10aa758c12906353abe092808c9d433a846594ead89be14f2751cead03263a8c6634ead8292331c7388ea29adb35b46824eab914220aa754c2591a153a6674c85749d4f22843f34ea58ffe0aa2751c14b19653a862448485112622e43e6813505260d2474fc60904ce0932437c8bb10dd3a76112806c9d3718243304e9989d6141274bc60904a200b42514e77804a39da74ac14f0a753a4e2ce845e9cf70a4c0574d6d9ada39ea748c8991d1f371429d4e8d8c12128a745c22505593a26290857a9d0f02bc0588e8580a6030a741c5210eb216042bd4d6d84aa095c6b64e8182a214ea73fc0cd0e9539f602980b3015539ee2438d0b0c32225445d8e7990b6134273bc38b1ceb0d24739c60904a139c60668e6f8a5a0502736c4d11cd70ab4734c80510c1399e36586c70afd3996249848f0d961b1c2ba4e6383320f940584e6186161a4c2eb4e5f806a16b4116888f911e112a72ec0b7051202b272dc1891c9139661a981428fa722843e94e578cd619826f0cde102f539563ac857a9ca700ec04847258e4a1cc434b4e5180b211dc2384e4f844a0a9a726c57d10e9104e20984250635392e17582e9005d392614980b09c8f0a4c056480590f22012722c1890aed390e6c68e41897611c26dec03d094a13c422c489b895236f20c1c183030e0c6a2bec879113515e62be84990af138fe32a864f09451eee3dd88b90f5d38f62c185529c7720f442d4e39867603aa71bc3db085538d61d180ea9c6722bc3d94de78d8a379a370c6c50dc138c645d88948dbb0d1c36e4e2f87b61e0c218434f85be04bc1a74e2d85be0d3a715c3050602066a463c8c9118d1b6e36283450db538a618884309c4f070c217483d917620f2712c8471125388e6f6844a9c43042c70fc4d70a09231642588af0f7d20de41b88391189203645a880c903f232440f47a7901a0d343d388229017083c2ec47a58f4a202c1774e1d8d8a0d1436e4e1b8d8a1b6a70cc6c50db9384616f83cb025e1af419880f91c21385e35786230e8138561ec84309c270cf41ed82cd085538460bc8de185fa37843ee42ef85ba0bba707c6af0e8938363798742914b0b2433b47ab8f5620da442c8a51109229e36286ad06761b6a3d6c7ad114e19f2705c5910bb13826460880a90271eb440982fc905f20bc43fc8c910fd381e10b86530bb51a3e347831a9c0b20bc20047cb821e0c6a3d4c7a90f95357e17386c70dfe1a5a17bc2e505ed35766af870f1ab9380e375834d85be0d32700c6f30ec51d2e29381408e8f1d2c33f87469bff1b143548dd69ba71b146ff44098812366617e8d99105d16fe3628dd28b731b2410985990bad10ce2dc86810b7d10be2198301085d37fe1a286ab0dbd37f61a1812d062a08f26fdc301061e08f25f9cbaf17e21da45f94df982c613c42a74df7830237d606681409be71ad42da4df1825a062c18d44238846104418d488f908617a43d1c7a3111d37be6e38dc91bdb225c6f5c8af107d37a6187842a9bcf0d043704de585fa378e3fb8de1916a205a238c43f08e1377e36283450dc137762d38bea9bb7225445d888a9bb319fc34684f6919f233c3fcc8a50ff108fe10785da847708ec181823e9baf0d1436f4dd5868e1b826e9c3470dbd374610b85910bad373e35486d89b9b02ac056808f011a042c1f183431b19372e141865e9b9310d42d380350895371e2d386169b8b22844394dc3886a16bc01b844a9b83136434b4dbf806608b40364dbd8c06128a6ddc5fd094536e60f286969b6f04940754db590861fbe43c87ee9b6714a434b4db1809a36be13880a09b5b14b42514dab806e36a61128da7808e01b236ec6a70db9028604b80a09b4b00dc11385ad03ed368e14080ac9b43023c0468d9f868608e219fc33f0861367646088a8908f22e44234d9b91761ec26ccc8c91025365e02680a09b2b22e43dd4d9382460c6a6c8c8b90f991fb645787ec9b1f16a430b40dd81a6037401746638982198a6c6c6c9041e0c6a6c5c3e10dfe0d7a6c4c4c50161361e10b85dc9b0b2fbc2f08b449b07083c2eb4d818582099a6bfc58b0b99) (q (ReplayFast.packedGroup 6 0x1f1641687c48b1f22ec2c748199176206200cc8bb00311fae45d87ea8fb321ec3ec40c79182031a064c8c1019121ae46088be9043230441047db91921f6a199c8790665219643c88d690af228446a4855915e2232429c8af10d5212e457884a89ab22e426a4815917220523cfc8b90f3d214645c889e8cfb22b433e481d915619f22fdc8910bf5163e43e858e89ab219426a448d90aa123240cc8530919205e42b848c902b21442464333903a0cca17ec81905f91f1e40b82fc8f43205417e40c98f8e032200cc7a100311e7e3cf80189b2f12dc04b8d969df700ec22d46dd8d8a1b72750c78d1bcd202e364880a9c031b1c7004e078d92381a705c6c91c15384e3c18e129bab1b146ea4dcf8d8a373a6ebc6c51bad37463648dd0847f1b2411f4475887e11d2236c43f08d91d8e363876289bb110426e46df8d8a1b7a36cc6c50db1116621e84588bb31b242ec4d878d92361a2eec6c90bb9175636485d49b071b246c145d78d92175a2edc6c90bb511ce21f847288df10fc237459b8886166a22bc43d08ad117e21e845e88bb10f422e445b887a116a730c4c51d411a263448e609df302dc77bc05f097e368a77ac6d10bd93bce41e87b09de312f42514e918a4a3a42777c6d114e50a16142831a914721e44514eed887a11fc22d4dbd887a36f2722c4c30a42160c7224eeb8b521872774c163024a0762773c2690c8d3b660928ed89dcb10847704ee38df2093a770c0551dc136f623f8dbc9dc3015c18d4ed99db203b276fc5c70bcd3b7617e8817116a1fdc13c4edb898214842c185769db3008c0454ed7887a36f23dcc82d0f712efe3688bbe812b05643a540938126006c04a4ec58c120a0c1254ebf890a1c6429d4ead808e20fa752c3e90f35367617e867d1b3a2052750c05d052a02b2749c18d06353a46291869686430c84664481b85fa20e440d4e8b8f323afc3cd47cf91761f3a743c0710fcf3b5c3f34e778c163b12738c31b00ba0a2c05848739dae21ca727ccc3195e05346764d6b846201c26b2cd650e1e35aa6c5c2e71b15392643988a11081378e38c86189b8f0a3c18d4d7b80a632de01c808a9107011c44148d391a61dd21afc2e707be0d7a62ecc5d0296054465b4d418526362262ecccb029e32aa241c487090a1c642414b5b8d16181c2ec866495bf0b9c1af48a98526182412545058d96141244ac6970c0a110c251488b87e60aa2441c7b1107f045c035482b8c1a1a5a018cb5b095e33ac5ad84b7095e00c464f47df84d2393a039c8b5110500c60398189006112b6304824c80632d6c0398c5d095e12b473e803110561f7c640482b829234440a78e7119691f7e3ef8d15095a3a0c68c8255090e1c4430c889d1056201e41688069057095474547df87ea12b43ef8d111a32053c724852d196900c65ad84af1a2a2d6c018883f18ba0954256848715be20aa41fc4af18ba12b47418d1504aa12b4243883f1057186444a8899117622843ff882b055209a473b80b0907f12bc3888d18806312b40398e7d16b612bc6408b5b18ba12bc12a88a907ea0fa456f8d1500e62d6c25784ad090e121430c8895112e226445d88af11421ec4445883f10e6344429e84df1a3216143ac8e49093a124c2958d410e921abc68982311b92369c67c803108bd35063cb86cd1a2608c46e48da70bda33e40188e9295bf12bc56f87191a292b7e2578d1091530fd425787df895a3a0c68c47cd89ae1a5a244c59d0bd9120e7488618834f08c46d3407396b612bc0398cea818f22a433e407396b612dc2578c9f16b612bc68a8b5b095e01cc66480c707e6121c2428259090605ac0c981691a221c6430c8893112a226445c88bb11421f343f1882b10e63ab40d3448396b612bc25a8d17053612b41498e86871b21ec3ef40c782a23442039cb5b00e612dc2578c9f095e345425784b50b0233241f9829b095a121c12c80c702d6064c68c87110c32225445d87e31a7e0c860a58cb4818f10bc74380c70292052c73f8cb4818f0a4c6bd86730e222b7c2a48bb080e72d6c24184b7095e327c2578521199234541f984af090e0964039816b0326346438886191126225444c88b9117622843e687ff10560ab41548c33196a052c10084b5096e1224242838b071a0b7c19083c90266031c6a0407384b20fcc14d84b5095e12b42438e870af609a403987110c32225445d8ea480e710bc6bd865700e5120e5ad84af090634526a0c2fd1bc609ea62fce990d2d120e5ad84b7095e327c5ad8259090e317c30c8c5d112a22ec3ff84af053612b42418e830e4606640c98cc907e60aa4618826906be3a7a0d3c489090a32d40a58133071a069c06282ed022203ba62ec4b5095e345a241cb5b096a12bc2418c5c98bf1c0c5ad84b5096e12bc2568dc71db2317c6a085211d413b665ad8dc70e0612d42578c5d895a317468b4dc7896e12bc64f8483894a096425a84af095a122424384850906332468b8cf91d0605ac0c98cb51a26052c2d38dc71126225c45c88af0f9a20fc099800508953b5e45087b49dab045c0384ed3822e06a2768c5391d9f21bc42d4ecb832639c26bbc8951176216a62ece83032e35da5adcc5d19d101ce1338b5a80e301cc00080708f671ecc45788009c47371c2d38e229d5313c4751c43d007a117a710c6cb1c41219e45a88669d33110c30584a29ccb) (ReplayFast.packedGroup 6 0x1de41f286571c01417635986f915be0c0417b505b8ed20f1c2025059878a101282bc48710ba132a815c4b3099640ac05050558bfa18da829c5210982128a828c4b109953fae21b8feaa09f22448158d96a09b171c824504b8eb2198a822d0451d0541262f490478f462132822d01b11213f6e7ed8df4a087148480b5041894218d281fc2691b2d40f62c08f36a07740ac2644f0b89ea3c2a81cce331d5940de81084c89e6f130479b4f359e6a1eba6fbc1551bed40d62618189015540ce39985870aa61284318503190b61322817c6010bfe13bc2748696a05b3cd442c502b8f8a218a814c81510b1409e0b6809e9fd73a0c2f88feaa04b2164263502380663e9c44890218f72218a80fc7330a9914be29784dca03b131c80dc84b10b94066767853ea02f130c2bb501590c2132a809c51d103140460c48b5aa01f1ae434b500d9b2a1ff2720c5911c81388e21a8e22a017008c0484f0f806a3c3a804c7bd107a1122803c5fd0cc1401635b82f6a00718247c15001801e01b27efc51d022e06a43f187e50f9e38cc09980051fbd3ffe08880f09b4b00dc6d24ffd9b6a07da7fdc0351ff313947fbcfcb1c9211227fac7b900d93fce0cb80aa9fe3164434b4fcf8a563f3a7f7c52b0a523f5240bc57d102d113601b85af08993fb602684b7013d3fae425848c9fd300dc2244fe784e2028a450c4bf00b211c4450846e9b5f12e46d74fe5864a1b5a7f1c16b026536967a38db51b493f862a9854f0d621bd434b4fdf801a01aa7eec6ff07c21d8a7edc3df02893f66435871c9faf14c42978fd58b6216cc34b4fd38a3636727e8c7c510ed3f3e30684a29f9b05b46f84fcb89ca14e27e4c5af1f593f1e23b8ed69f8b00e42788e1101da03cc35b812905ed3f0e0b58df4816b014c05a4fc18cda18da7dfc6af0b6d3ef6290889a850b02ac14280ac9b8f0a2c6e34fbb8a1206a27dcc19703320c6a142c3e30509136e26d8504816b02d46d14fa382ba03340a2418d81e606347d14fb7819e140426e4e9380b6017418d4e83896a3a0a0c8c1911d253ed67c784a28fa714740b687d302653ece0948ee09f631d642c448c182ba23027d7c06306353eb62f886169f5712a439c84f30aa93ea62fe8dac9f4f08b46d34fa588ee00f427880ed01e604047d1c3390259235e08b88d69f4318246d647bb8f7601b22cdc1e50b353e7e19e82389f3b09f412546b981d61ae40764f9b8df20d7a73ec189098639f27ccc0b300a63e5e2628e469f2b161c2a94f93866e0bda72ec4c51cb93e4625a85c708c53e3e30085ff0d2d3dfe2548f7e9f1b03ac77e80ec9f1719b439986369f13119c13485c10cbd3e1e3d185ec9f0b0a3c0584e5f886a397a7c1c29304a13e0621e84a709453dfe31a86390e6619d27a2c4b51e893df6368876e9ef714c41ae81449ef3098431a40699e361eec0344f77819e13727b9c0bd1ee53dd61188f738476282a7b8c467118a365a07ac2ed01df03d400e80ee9edf180c130824a9edb05f40584f6b894e16c42d984511d22155431084a29ed314bc34b4f25807a3c927b3c6e71ecb20742fd4f3980763ce27b1c8b501153d8639686969ebf12a439986309ebb00ec0928f389eb701040364f59815a06c40584f578b22175a7aac7770e893d4e13482a69ea302ac02d831a9e9f17f433486349e3712e478d4f4d8b3a18d27a5c0c5026d364e28e8136825704ac6c94f498a06043a7a2c5ad1e893d1e2d6844a9e8b112c2e3883b108e119a1eec3dd15bd3d0e25385b30c721ac422f4f418bd607b42f34f3f8d621d1279ec8470f5d3cee30b88971bd6112a79cc47700b2023279bc7590ae90426380835e820b0c6c0828109005d3cd66ca809e8fa71f4c3e0809e9e6738c4798c70f0c393cbe1f481d29b5b13046d64f2d81421f0c40282a69e572b7c73b4f2988b23c9e35a85b69e4b137c22f4f2380b200ba790c70f0c313a760198e9c9e3f3bcc2254f1d86720bda78dc0411b5d3c6605c842703a13c5e21380b903ad3c560aa8df49e271a34282482f905e1012788c4bf00be09a40584f0f89ca1122786c51d02693c2e2768696905320a44684f098c323c1e245853a9e0b0554460487d8a5a21f2781c7ab0cf93c063ac87988247048c45a4eff8076016423b808e9d53364428e8ea902653bf635c82f69dcb137c29c4ec39b22147409b8ea9802a2052741c5c708cd3956451884c9c7b103c7724cb7824a32da708c4a51d5137c6020809e9b9b047c093831a9aff12f42374b5b816e0a2426280ae91af010403548d5897e017c72348c9897e017c05848c1819a03b245fc2711b2d22ee006809e91733adc73948b5846608d418d48af809a1192456c4bf00be02aa447c435111d22ae0808df09143014c6e6489f8d0e2d6a448c4af099522360cf8e1090fb130472a487b89823b0a43cc6c11afd173e36085ce8b9b1b042e64449886a1122226c4350899111e21a8446889710d4225434b85be0d2a27fc6c309fd1b5e35e86d68ea71afc3a947558d7e1d523a7c6bf0e9d1d5e35f87568ea31afc3a84139813204e209bc099026d04d604c813488c710dc2314467886e119a099c0990265028e04b80a2813b025c04e40a5812e029204fc097013d119621b84649073131471e482d89823a0a414c83910511fee41c87fa903b22d440e47c7916a1f1a3ebc82d0fad))) (q (q (ReplayFast.packedGroup 6 0x98c75750ff807243fa8abc3c722ad155e25b85568d5b0f3435650b38b0e42ca82ec39b20b9419e262906690fb060443e4e638986398a2cdc60b0b35466e0818d6ca3331aa436d5197893618da8cace3b21190b6e05c841b05b5154e25d843f1f79056629381590aa5464e71d9050a3230d4c83a813e8b6b1adc2da4e3d807203346d8812502aa02e404880eb066e08e20bfc0391b6204940aa80551c7a05fa8c7c28321e946362599070a31700e40928f04a31316446c1507b9b9a41ea89cc0cd2271461e290854f8b06153a73fc15d1cfd1e1623b8efa8dbb1e1436e50eb8a4a3f5285cc04721713f2625790ea8247095c7e4408d8a4e057c2aa405580aa0234091808e80ab015c02a812b116a024a757c60306a209326d8c0391d5d231602684b7118a36c21a3c3471c3546162e3888e94df171c53751838976128a8c0c4c922ff216c8bec83d1b85035606a802e8a2713e42894ebb88823aea8bdc03520e145e611d8a14a2ef00cc8bac225204127ae4f5850b14b545ce35586d8a2e3003c0fb4eed807a3bb26fbc52d1bed45be2538ea2a2db14842c184c1115d45ae301824aa26700ec23b8458827b08b48994109827a04227fecffd089545a6129824aa2cf03340a34ff59fea21127f5c097009a3faa82dc59d1c21227e44f8ade90530f34378834d10521d4241bc6e5106e416a352c6a505dd393e62e8e4ea2cb0dfc309871ca2c71a6c2f29161865e1b5a8afc81f1c05457635182ee906f20dc38e515182ca45428adc6a70db145663758e2ca2af1da48aac6e50ea53d8e0c2818b1ec5446625c9118a2a7160c0e951518e6e154a356c6f10ea50cee356833b0dbd3e2625b8f88a29f19b439a8636a1af37ac24648ed887e110486b446b91da00ba086c10d08d635b271bc3410efe38da8a6c6d114c9452e10b8298a2931d740c5857a918b2314741500d8146403415451479cd20aa28a2c3f50e261dc28a1c255111545066ca8859112144fe78d913d9b2a44ee42c9050a0d7149c835473d8e7a1a5a3ddc7bb1e353966293815f1cb144e61a9813ea0db056c836513780be00ba89ac25521dd44ce01991089d7310fc75c46058d2e18142219052a263127c3324f4b86923d2a897c3f31d6944b642e8e331da93ab60198eaca043011c8108890a257089488447a58d4a1e92894c6090cc9446688c80a0a24f013474151258e26448e2638ecf0a754486144905ea23f171c598511d809205c404f4f359e6a01aa88dc22d00e144663e188a30c91445e01285b908e13e9e0198fa6a22b12d4875511380b211c2888c5910ba93cf679e806ea21f09240148144a21b43d41a980cd09420512885c03300dd4426259804109964086810806c826b14740b68134a20f051c01482489b4f011c6d38f3d1d0544160b081d882ff05fc0e84d3f82a234fa881c15b1d9544060b0841f077943fe065812101e143f626180aa836707140d988aca1f702c40dd80aca083124c82050f98076117287bc4c500be174423850f586a60932457c4b7115d43ce08b90d0a1e317f42549052a15342548544f89809a36544238f89014143be1f982aca1db14740a68132a10f00d422448af908e365402688af013e13e484350eb808e119a874c7030c2939262248e490a6d435608b90d4a1cf062445650e590e2438e6f58446a1c31cd4319501f8a42160480f4a958ac22a527d7c0611f5d437e356833b05ed3ace1658eb2a1bb00a400f80f096c32d9c2868b60a1b70aec1254ef1887e3bc22c5c58b1b39436602f84bf08dd435e0818504a1ab01c4869ce3310ba1342868c041096640dc03550cf894a117a80ed01d08cd4336162842ea1970d9451b50c9894a431e01d845ea18b12dc45750c382ce03ba860c2d1017d039635e833101f21f1a06bc0e501ae00ba5aac08908fd2d2e1be838306e22e0255bcab706ce2ad41b18ab886cf2adc1b3836d16992ade55b8b4b06f22d525acd0c116ba2d4c1b18b58a18343045aa836f169943061b4837b169520ce3fc8832a17f09ec3fd8886a17b058c278803d01e542ee84a844aa17300d403550b7a076028a85ac4b3014142ce0b290b18e6e1542857c227167d42b60b18550a15716bc2d48cfca153169c22550a78cce4152852c44b1b6b36d40fe50a38d921b1c33250a18b5e348a04ec0410139427e1f183df1ce5427638f886b1195426e25980a2a13316a45975097807202f2052c04d096e029284ace3b0995424e71d84469fcb1a747f250918d921b1c32e508f80663d6a846c4b30995422e41e87fea02b201480a50898be212c440a4e578eb2395a83cc15720f140a681484cca10f05ac2bb5085917604ca2abc04d08cd15462a884930aad0d0e1a1823c914300ec23b88a0a10704ac7b1453d86de14f2840c603049d41fe724853c8faf1f5c43b4421824a00e4207841b08423e3477080cb1ec541f6094907b85e203aa7b1c0b91ec541e624a849306a641de0a290758052093a839c04708c941c6272906f899238ec224506d819a41ae1a981448c773b3c26646338c66125431d50698ca61bde10b85d6842300bc725821106351bd637a86f70945419e14b8187015d419621e84a5094537fe6ff8dd308b9375e3cd87990d4e375a3bdc6f30ef61d02831c3d515bd418635085350e3d417e02f84bf0159354637287509a9f353c3878d508ef3) (ReplayFast.packedGroup 6 0x2aa6e5c6091b9541ae0af906aa53f097c948529d9c32386c3558554a5370524765529984d21982928c2e524a14a5e1418e72a52b1d6474dc2831d354a4e76280251b114a4683684a121e94a3e14088c8a51b107416c528b85ce0ba41285289843a0b4a943c86120a148ee2d7923aa50b02dc8d1c28123454a0e3879222a50307dc0ed927f84be3b1293ec39b049d4846908844aa4f73ebc2818474a4f317c430a4f3580823cd293bc2f1063547768ee9050a4eb122c29b527384be0b4a76cc1631db149c62d792111b8549be2d787110c3949b642d8e31244549ae725812aa4d3016423c51398302055c89c5267891e15da052c16b01491d6e143875b0cc5499602f846ea4c71c3c29d52618d7e1b04322525f8eba1e6a8ecc15d23b120ae1288e77105549768c98f46a163059c858525b8186235292cc3ff035d495e35785bca47f12c491f525582ca1542929c60d0495494619a831a9fd716b47f5500185ce0ba47394e5f85e203ba14ac4e520fe3c3a091c29519b6345472f829519b634540918293234602cc8008c80a49f033c27b524989860624058523f8be2191a726ce4d0c3944ee90a913aa4733fa442d51ad9aee131a7f4c83d1fd145fe2198a68a1731b2c36385789e5f096491f429582460a5479784b1095e338c3b88cd89e5f0a54264917f19c1133e2e385e8852b492409184cf096212bc82b80351a52342c0c4829711920a549178d1c852b00d42c184d1235a218426f886502c648e414a44cfa0ae133a3b8c18905262322267d249024600d48388d1d1892313426181891c8a160c290857b0e9a133c42d8861217220f445188651a16421c225805f1192140426f859d1cc609a40b185510e061bcc14a8d291c02192c39785c124650a560b181890986160c290857b0e9a3124626882d052a34ac6e68f2f0ee13a5638c8e94a49b00d48ba5249a492415c6434e5b8986396a3bec77d1c01492e0be8094a49339f40915247877a09041db5245841608e2921cd770c3949061eb842aa47f1c6430e523d801a20fa91dc44b1bda186a6aac3f51aa948e63818550a46f1c1c6ce52358be212d440a512d8be212d440c5001806a370c2d78257044a21147f587b92001048e8968d1519b6048c72fd2131a2d391e7538802824744b40918c81199200d40618e47225a370c68a4e47908a1ee441f84c5007e391a391c5c11cbd1816391872f0c0948ce2cd8696a463174c23a522f89ca46b285cc4af10b6216442e883d108e38cc85c9086a45b1204238522b89a2216c914c83d1e1d3b5610e8ed4a42b026490a522784b2489638c92238be21862910c5810a99487e12c87191e130544784521d8a12118a09bc14d026d44b609180c3225a48746e18deb10ba487c8288ce2a43f370c6f5885d1122235466c521da0ae44b290cd05110b620f4843885d1c66216442384b1217341cc28490b8a25b048c0618ccf190e338411292191a5244b48285219990e00d467082252042235468551eb806a40e6448903910b93ffe0628ffea253131436386c9052644a2091d1f319b647cc90c8dc3108615f40918d1700a60a4c6c4816b199247ac6894e758052031473a51eb9b86210c2be81231a2e201412b82271b4a47ac15681db196a0fcc739835319d547ae6e1883b1b22095c01b8e231b4a122c8f5521b800a36448765219a3e6345290bc4e50a3a05347fb52158a3a4222909c5f1241d4846421857d0c3947c62d791f0a41f00dc2d782571e75483617582e501e1482e01b9070a413132c903ce69054d481601c8121019603b2901c0531a8148064488e3b9c763d1a8ffc15b02890406080831a9117096444551fd806e42a28fdcdc3212b12bc84a51f9a2222f228f9d1f31a4647de01b85ad23eb46ac22551f3a2fe134282bcdc3006e16bc12b8deb20ae3cea8f8c5f11e7547be113888ea3db137c2234f1182d63c4214bc199052e23228e2c4bf2389378e12c8de2a3d7004c0ed8e759cea04e28f3c51d23cd475e1ff91d71e6147a68eb861ca3cf053429c51e5852e06646c451e387fe06aa8f0c01f1ce5477e04c851d099247768448858a3b713245a58858a3b3149c2aa51d7855a38c43ff51678a5a459a8eac3530771474e2d782570c2d47468768cb4a39f0ffc1564fa38a4e3e8a8e6c3f70355472e8b381689fe7016c7f951c98d8e1b2c0c4857ea38f106c1de428580ba0a128e2c6c90d96017c23a4d7b824a35ea7bcc6031ef1470e3648474a38311e404751bf895218c4250854ca32f123c8cb51bd8cda130c14485fd1d8146ee3018281049946e63018630a36f171c88a51b582ce15528d9c52720d93f0e0ad8fc2a363014c0598db087bb093c1ee824aa35f064c73f51ad889246ae71d84d0a323180c8c8413f805204fa8d4c16102fa44e28d3c493094218e28d2c6d10a29468e2618189015d3d4626180b08307060c7a851a18d96042c18d519f85ae0b6419e823c8847108c16a516589521cfc0b28e1e9ffb1abc2dd417f817205fa02ac0b900a93fae01b8ffc9f4b12d47f548378ed220da3e9c14d0fa53b0e7d28ed69d5302647614b4b81323aa234fc69f22c90d9e5a58366a06712a48194f45806e3d128cec035107d04d60a68134a29316148a4507d807241f27a3c0371e8d3d260198f4680c301847a4458f8876163a064c2e30191135621c84d49d5f)) (q (ReplayFast.packedGroup 6 0x27dc6078c0b180930e67198dbe98173f341738c0b1e463e8c259903b187212cc04f8df1007e00045fc92d1231a3082844d089227b21648464fcd82da12cc8ff8c51227a3f347f68bf90d5a30a28ffc2e905ce4a5a844cd951b2222ea791c16b05ce0bac605852d028d3ab601a918c9d530ba41738261210127de4fb8c0e9d0f00f401749f7982e0ba41738e871892000c4fb4e8785d23ff2570c289098a17f4334865e93ef31441448e7293eb0ba4175843f1e451ab621f80590d5927ce02992d0903b2b841b78ad080fb0164968407780ee01f4725472385ce0b944fa89f306c627da356c0391c950636076833901e5000e09b818d0d5a1c8c05a8c7f0962207468384c910ba38cc42c8dc919d2440c0018cb29b9312c4936481d896217c42788e11094a46bc290859d1966132c42d88631c621fa430a8fad0e0615540b381171d0e33a2391d19319ed1ab60c684b10be202d48e284bf1b922fdc5fd872320a2216c430885910de38c44518ead19064ba463a92150a3a053421d84390a72498c29d8ea91696139c383816b103a232446682690d5a1922756cbf9087e13c470884a50a422bdc7db859d20ca31ec30a85930e224a0c6454dc9831a3724828885d1c663ab48ff905110ba38cc42c8d1b000714740014eada5d2414442e8e3323fe32e26e4c43f00be06346e4803d1c9612fc8e284b10be2183c31e84f11c2212942908af71f6e167483284cb0b26216c9418e310cde18547d6870304a6153475684750ac24a3a756cdd123123d5c16a8303061e10b26e4c05f097e02d475692e90902414423885c110b620f4969908919f6372468d4ead80be12fc21f84b10c1e18f405a91af0902499423891170b82132c42d8861107a228c91f8269119215849699193022e3ab45de92e1029619bc06b90b119cd4b4e6588dc9197147fe08b911aa3b74b4c68d5089829a12c42f88ed323be3ab40b581a3115a23247a282bb131d3b4e0a691da9d0f052c1bf81ae8e4712c49714003801620fc00180092111002e00580112111063609b8d05016a320425f91c518621c8c08b818d1a26440c65a8af71a2205341168281119205ac5f84af789e2384425281670a423edc83285550b261caa190c89310da185c29c859d09be11720c6c7230c7a33ac689818d1a22054438c92e9196a147429d88750afa16a493c418d99d600f461884bf238a10fc05a84f11c2212940c6832115ee14847db90650b264a0a5f8ce871da52bde689860f1a3219bc6e787110da22fc45f0854915ed20d63f4883486af03341ab91fe8e47017c25f80b519f2344c240872308e1443e0a8910ea5e70ac446452838a4216042a6872f25054ba60c9928e9e8b3d1445652e1953227a454a8f45857e232254ac4bf152a4992289c5c10bc6144c23a4eada0a2218443187e9114606a4788923e9183165c2eb4835835205ac947452f871a20d2293c25f0a4d04de09b80b518ee04dc66691b7109621744488cc8831b033473f815d031a230209bcf451d5a4b8423080b517fa2fe464285c725e6320c828885b10c221643e788a3108e3a0c7c8800b001a13e49748c87094e46ec7fe8eed069200a42978c750a3a04da297c35d0a5e13b47ea452f86ba14bc7ea52e9896a10dc2f8912d242a191428b92e8a5c33ab497051ed8b3a47b27a2cead016a3d1463e92f7a4ba3212971c0b5230231f294fc281253d49b612d926ca07300cc81c4eada5c6414442e8e331d594b8e689803325c54bd60b58f0ca5e7118405a8dbca5e3129c21e81670e7e3b5c2788e111ed612642aa485f8eea215c42f52efa54a3eb2936c71924da131a976c1930161405e2968193202d43a62ce90e8a5071bd434b50eba0a235dc94145238a4643aa910c52124414bae3018f80a5d31d3463a84c3032615fa973c66d0b114b962618fbc9e8b33e4970804725ca3d146a952e5806e344c971c1171e794b8605a8c80a5bf064c8b34da78066369a96ec0cd23fd4b6e28e814d24c5369e1168da6a5b31c3c93c52d784be43d288ac5c7045a16a482491149e7b011c1168f3d1d054b567418e250c2d443e38c853e8a4f149c0af910ea5a716a47d652d1887a00ec72551bb84c246ea773c8a31dcd4b3e3368f789f17142c4f64b1d8936123c7c5494d8b522c724a1c94303de2532939c5e923e3215442e4ff389863fca8c9d1931b85461601b91f09ffb0a047b74b6d8886124424f86371ffa18d205ac4c301692da62d69184963b2da458e85e316d936d67a385ad1b6949ae140927280ff01fc93552cd884e161c0ec52cb8c021d8a946c2650cda4a32964c5bb0d6e1ad486e473d908e3e42395c72b0e791a3e12f824a8d0f1a1c3474ac186f62b02963c4eb019e03b2764c4a91d9105162968144a58b0eac07852c3809a3d12960c4b91e6922ee0b688bb21d94afe8ca8f46a57b0bb40fc42158422085418d51bf8e66161c8df510f86a6443a771cee307b92b1e1bd8ac6a577098431b454f8a42058c2a750e184ca438276cc03901723b6295cc1e104a14ade389853ea56b00a400f80eaa5670334958c15501d549a61cd80f28127049401c809324d2022a957c27f1d5d4ab6296906ca5571ee441f52a98e7e12a431c505d8c0603bc82e824f0052007c0764fb38072023c7d98092a54f119402887a0a54b35dc82852a382b637d2950c4c30326) (ReplayFast.packedGroup 6 0x1e4a6b2d3191aca33c298cc7130e2235ca0a2c3d9028a066a6c2c9d90bca24ea59fcb3f1b0a2faa747c15104b61c6474751c18436174c8e0420d88d21412071ccff04b2339a06ac0e301a9082610682088feb20843fa501b9122406c86253178c124a1a98ac11726271344988c85d1c66446a987c70324452fbe3688bee96bb01345ae8e829ee3013425b8f70a5071b646e786a70c6144f6259816d2033027c6ca913c880f207c2034fe5850612b2104c209005d1a961b686a49fb3139494190708417082c14c4de59bca09da6ddc4c51b7522ce80c84c883fb1a747f28fd9116507d6301824c800f07f400381f48e031c041ee530d8b5e16a46b8461b90de38c430d50e589ca439429f4e8f9b8648ec420848b1d1d48ee01b923aa6171a4434084f6967f4c2c59f85df16854c2e2f285e317d13ed621e8fef1f6941067f79040a11312cc8445141a2823fb275cc4bb1d714c262fe84c11f014c1e3048e68a143129c8994bf5807a3f5422d4b5da03642325a9c029028d2d367ad87b1107a3d221bec37d169a0e241c18b8c969b0df45ae838716990df61be838106f22d4a204c6c1064e080c204440b85ca0cdc18d44078796380a17cc40b05f2101a5c0c38506e62e025f9c76b16892e261b2837f06ee2e225d9d0a117e62fd45d9530586060c54096530384ae33525f8c11717e14c0626f8536a527017c82f921ba492030a6d4c0331b513a162538e84a39300ec23b8059012142863a690a0811b12940464f9589523e525b6c43d16d9464614992929fb7098c8c8478d86821e322b1c0cd1fb50f361e685629f6f14a47db48a193e62282870c66d21c135ee0598d7aa31f18248c744db89864722083c10709b5318609d8c6098df01dc6374f6b887a3daa721cfaf1c8543060e790c09fc312847f047b78f461eda7e5c16d09ca14747e58ff7243621b279ec0331e79423e84784c8a5ff12bc81d88bea5fb00dc8c65235809a1d642608f718cc2197413485c11ee1395e21b923486b3130472b4195832a0d648b352fb8526064c783463b8c7614e297cc4cd09be3b428f8c227112216a48f884cea4cb216c9328858a30312cc8c04e3b9c76132a971c7dd02f144ae01a912aa11f21747198225211d48a601990f2902f17c440b8fac9e373c6c91487bca5c30ffc67a52d39b9e45cc7514fe789723f9a8c7c25f231d42a625990a9000240aa958c70f0e3233d2955c12502c2074294bc8a701d52f363688bcc9cab449c72a92958b8e17c425a8646a48b0e941c9824ea483195c1f28762a1432fcc8508bf58ed62fd2850c76717612fd63b68bf4856b0ad419e92409f8b16b48504ec399fe095c66b465985724912298c659042e23021abc53106ad39063c2847700b239047934ad1819a3b0a046c03b019a05742788fc515a202327cac7331f2940de81b883ea51714b4951460b80763bec22c86b50c154a1e26086650cbe1d6433b449b8c02126c02c91331d0a135c2375269816e04da8e5d1cb1d8d460e296843f23053af62908ebca4cb1f3c6ca88baa41b014c95051478976023e02c84712312023a89bc69709da1372305c60b0b6d02560c08094a17b19ac74d50b78cd23fc626092949e031614780472d8a5214ac25084c10eb2199c85386350cba1cb47f8501f887e10f423c88e8a0073c3c01a804125562112800c4c910b63e8e4378e31243d3d4639a90a69e4f1e1479391329e4712a480f4f0780a63d422ccc2130b32176276cc16d1fd9186e783861a95a3059c06692691f452ade2788ed88f1b1e3470d4367956e0d9c5688ac306ca2b12568c37706d62b42742cfd50f0938862908f371c4220b2734c43d094a414a2b1c6f1069915662b18559094537c62548733214d1f4e020816d0fa6001479a4db78d56386a624c05f097e11c234ac03905ca0bac09292b080ef1a5403b8c20948f00e46db469598923aa434a488589823b0234ac695189200dc840888504a609a45fc8c17148e089439182a718a2303e4029286948f305c8958c0485d30ba4175843f226d1a5601c807702761a1434a82e505d60494075920d02c613da51bc0b50245283e17282eb217901de6248a3700ee2fe402084b3110a09a405087bf1c6601046df8c4093cb089c1534077988200f45238ea906160bfc11c843d182e089c03b84770d2a0c34282868505fe1b7c21e82e905d6283c50b802f00f2142c4f24a479d52129c77d830b05fe08e460b8227166618948404a3793ee301401e89f3087a0ba4175802f00be2fe46149177182d27de7548c48910b180c945480f84d24002317c885101d04ee4fb829b027618bc091830b05fe308451b89f301862fe411b82250ce2285251bc62f0e470ba417390028c5f27dc17482e70c5e09a460282711ce63142317cc0f180a12cc85b8c0502da3c8a09dd26d027518b62628d891d0a02ba2a0ce6909a104ee60e813b095e27dc60783f305d2180c173825104d24a5c8a384ca827730a44fb8c0f07e64204301829b06120bfc214862d02761ab4061413b897e10fc17382e524ca28dc51d88ad0c5e0db425187230a8204ec0b4462da1020c2417f842906160b9405f92650c5a291c35682371be14a5e1299080a50712147fb526d84c6420617482e72101499617382e5146e28ec1b78a4c9f9b09c48154df1941207bc51b4c0b86f60da45c249f7982e)))) (q (q (q (ReplayFast.packedGroup 6 0x50c2b6cb99063b021c11d42178e3e230c406915c82871bec37e868b0d7a03f41c8836105a20f6c3c1934702862e745c18b05151e4d3c16e869d03fe085c1778b77265a20220a1c0fd07222c1437d86fd0d7a03f41d3839106c20b441ed8783268e2e0c593897b151e2e8416e820322ba142c4048b9b265a2ddc32b86730ada18a425140fd85a20f6c3c1934704a60fa4866842b1c26389c0e781c903720c7471f864f0de62a6c36080fd160a2e0c5698b27151e2e8416e8203070e457466a8809265a33ac2a082a881fb193c16883db0f064d1c7098e27219a07240dc8e3f039e38dc07e86f30dc606743af81428d1b00ac01080ea828719cc312814315662bd40f78acc8287050c58a932b153e195607c902c82870dd41b68b9281fb2a6c16883db0f06384c9a3842b0606193c37e86fb0de61b8c3468e27219a07240dc8e3f060a073c32a934b1c7e050c0ce8ae90ada130c14c888d14f62a3466a8a7d19d604bc8168d451a5e03f47e64a8d86ea0db4546488d911a142c573488d962222342858b0e9623080c1038b2295d315dc251843f0a09195637e86570caa4d2474b4a9b85a20f6c3c1842b0606193c34586fd0df64d3c71390cd037238fc0e78a9b0cae19549a489bb09452a6e16883db0f0638dc7098e27219a073c0e481b9085638fc181864f0d161bf437d934f173a19cc31489bb0946130c14c8bdf15362c4459c8b7f1cde2ba29a7c6510bba10fc25d934d89464d2e3148672a56b00dc837464f85a21e0c1ed8e27219a07249208763037238fc32783db0f064d1c95a8250a69318a474f515fa2be2022737c201111938fe37f8d8b0ec639bc296802b1c7e18a41335347866a0e8c21553458cba085c33050bda17a16e262fcfcf18bd2fd62538bf4a687129c22c530d8b321764221802e912b13ac27988949ae74c346b95341a35a3cc299fc2830d1d393628e814f04b6393429d489f8c1239cc3478d8b113d4cf62728e48a423169c90845258a4a155299dc18903a54ce613191a6a66f0cec13183bca66b19443cb50cf9b9e45cc86753338e6e4cc620f8f00a65f36542f88815002236ba5b4c22716d111b636586c908d9148e29191a68c5719a482a46218c4218ac25152c5a58a03b2853c73504c6429a96acfef26114b2e29085811c421532916c43d086547fe8738636a2a300d485d51478732093a873c7290e763aea840c1e1051645aa3ddc22500661eea7a6c2531e9940b61e58e2d02f20e361c68826a0330fd412a82a89f17055c7ed4f878a4245427afc4b320313b06259918d09923aa6000902c963b098458e889a9d0b00ec8a34defa05e3d7a637c293252531b67718636914302cc4504c6b8efe1d8a630c6eb069d31466e8916a86af0d4c12781e506ad310603185d308e1303e60782a68f7701043dd421fa21240ac26590d1043e08a442c8d95013e0f3c07c8edc985317c496a4c218da230767c38842980b39cc3478d8a9803129c74284ed22652fe628e8ff697d3129c01e8af11f6e3ed25e2c5fd0b122f0e26086671d8129761a08e1a8f1f0d043c78db6948f12a487892cb0ab101d603a80c2820b0f8c082410187c604024fbc6ab068d27d625984b1194d279603d845318411a4e0b591cc8d13151c27b46858a8a13da229c45313ee305a229cc31182e464c5e142db84b64612040cc4108a6305c7548c6f148e18f403d82e70d261a142d385bb0d122fa42e38c31185204ec99889f504a627945e2808105b5291e03d8c2088a72f0c60b407d94e23e2c52e407b982e01966188065027630a477c8065185201f46024065807a0194942813a80cb118403b860f05ce1a4c342830b05fe0c3452380650bb216dc62085a9178a01ec2294bc3a3fe3142523c43d1c95114e36f8b3e85cf114c1738c1688a7114c129908108a6095c63742e79d52114c63789e5186204ec173825305ca106c0b083b293cb096c60e494d80be12fc916445393ca114c4fb480f8986160c0c48e8888a7203c99789e508a60b24159905f0d12291c6208bf90c1e1a1434985b7129a30a42e38bc297f3279499780b508a60b24159905f08fd25362d48c4088a7279499780b5148e114c2f88c2117f237bc6204453a65e291c4f28453016e000c630445398824cbc229813b21ce279405a8a4717f24454614445393ca4cbc40786890d0a0bfc6368c0118d60ba482f8c490572114c36f894c9803279499780b518024454523532f98624cbc602cbf9180a04f4620532f80ee291c997807d180a30a462085a91c4b449c7128faca663461403b532f948e01dc8c28c20948f203c62842eb85ca0bac52352a58be24a946f149e5901e30c403b860f0ce1203e391932f1862310460284b3101e132c430880513c94cbe8ff8c1698cb28dc4f98c64a65b0f3c07c88129f6b16cc7da532b973e04bc58a43d787ae0aec218532987ae0af4218532787920d3296ec3db0efe10c2961c0c3146e02fa7b4ccfb1942341c9618d1e86af4b741ab8f6880eb02fc03a80b0862f0af47b74285862e0a12992cd1b19720534666532398f208b466f4af1894e117a1a7c3cb069d2abe48a802e955b2bc455685df155d2bc62f185e515e144c624b9130a643014c05447898f1210ba98fccd5029e32b298ec48f092615ea918c063097a48c298dc0b519454c6665c8cef029e346a3c9c6c50d8e) (ReplayFast.packedGroup 6 0x16ec35a86b70c4a127c01680210056092c1468d9f01e10e164d289a70ece26a21b2c1450ce90c5e2468956828b00b45738afd160e2b9c57d86230c4a10fc22183950baa05140a5843d160a0c5c56b8ae91ace0d945458385128e1db44aa4385888611041c28981132a0ddc3b589731612278a1c2c44308820e141bf876712ca25d44cb8b098d6e357a545ca8b12a52ba65748b090bc62a2a56bcad7127d2a2e4ef837f1325238654588e0862f00b418b4b09887a10fc6b185c71ad12c1e5738afb0c4610fc22183950baa00b45838f6e960b110c21e8b04960f052c221843d057a2b4c582c6a90b752bee21f8443072a175421e8b0115f62c0e23c89a0960310f467e4afd85723dba57dc49f09222bec130863895f72b9c24f843d005a10fc313824b05722bd657a8479133d2bd621e843f0bc211e44994aef8bbe2692573c26116d92a364ec89d10d8b178c49d43a9893e124470c8e1b0d5218c21cac669087a10fc23c89a2828b052c24f843d092e2a34633814518d219a48484145887a10fc63186c70d8a0c64364849d092e00ac2e389d313ae1d9c3b589d5131a106c1ca83a91cce04dc0a24a8d893e00b45468ae705721a3a569cad313a92b9e132849f09222a3417390e70c7210f422185bb0d6e10fc23c8ae695d3254c4a785e3125d2b9e4a4893315b307ac4b34ad792621db449e4ad393a61db44c64acd930626943b689a6951b49b45464ac983de25ba560c9db13b21db44c84ab591f207144e14a9b93ba1da44ed4a8f805a0084013802b08d5052e0a58d21151e139421f8a9b1a1d052e0a581670296110c2208c5b18b21cac248849d0aaa137c21f8d0f151e2a6e68c923911212a2e2f188f6829710fc687814b1a322a6c55a8ce5005a12bc54784cb195221645458d951b2e09a47b78dc31a552a6e54d8cd282972a6c68c843d087e340c6698d0f029602d48f58c8a82972a6c6698cf5004200ac672842f07e6239c4c180c3010a24044c48589235e32fc0a589130a8e2614078850d114e264a55accf515360a6c1f9842f017e239a559d17d0f790e861d0824e86e707b4499436586e60d941b4895486e7251c1b98994954f142c4c34aa182d6350254dca8f203e10fc5508ca90166322c01a8a9b1a32343c8ba8ce49543349c54792bf1a312a6e547901f017202dc6458ca91a4e2a4601a8978951f10f46814a8d893e124413291fe951710fc84a8d0e951310fc21e847894fb266c476890294f7244c4ba83751329291e2538fb492f308b45a6496382420182211c8b5084525861828e2891ff09c468f481d903a0d8c1bd8ad89187096c677460b956a2b0455c44ef892a182a274c521087a13bc2748c5e913f0a0c44f48b98b063ba2408c60306a6098c5a9824e8f1b055c0be8fda8e930d4c13190768e3f03bc92780ea8dfb4d14705865c8d7b4b54253845a8b2f17642ed85970ec2130433046a581e24b1486f468d976e382c5dc429185221824128824b06a2099a32ace3110de1c3c93a8f208c5b0cf41668e2e8adb1d9c372906089b31be43a4430186020c0c17f8307060a420a246c9630eda2582203d0e309190cc626c84f6864703e41e28812863b45640a987d9104d050e8af868c81fb04bc81640f79d2602c2031c2d107b61e0c9a380fd06c20e941d38143066215b40e7862900c629ec5538aef15921a34203880880c703f42b68417039e0cc40a182df05a20f6c3c18629074e0e941c88361268e1b1c17380ef0c5a29f45818b1711860c8c34686eb1602202470483c9103e38b46db932b0a162c3c26b865501ee0c6c28288c9161603bc26b850500c60c7410690971d6e086a32ac6bd0f422c2c100831d15f918b616883db0f0618a49a380fd0ada073c0ce8143074e0d841e5812f0c5a2a845c780f925c60c8c40682ef0d4a1a745ed8dcf17cd18b60a1812f05a20f6c3c18629268e03f41d280ef0ada073c1b08c611046203432a8a8b22ba0c943168a9e8cab050c37580fd06c215b40ce86548d1b0c8c8ae462d8d561e322b9c12f0ca915b61688783066203f405f888d0cae18b2198c33107b61e0c168934701fa0e441d286290cae478445c433187b60b443c1862901fa0e949a387630d1a0cc20a1c56d02860f6c16887830c5203f41c885728c9f00a473945738ace15c4547850b173515b61ed82d10f06050c0dc8431068203f41c88567173d0cc637d86fd05a21e0c2b9934c828703f41d383a507220d8416883db0f064d1c0a183310ada2e1c5848ad7174e0b74191819f01f2457440488110f520474033871f0d161bf437d88c316f6193c5d1934f0606086471792490179230e07e878305a2195c446c2630ce51c7e920876316f619445d1864f8d8222322b6c7831bcd0cc63c180fd07220b441ed862902863a84548414385a20f6c3c1862901fa0e449a3814324821d8c328864f039e2a3c1b083310ada1c7a327c3db0f060b4431481430ec64904327471f97061a7416e86bd05de202438f8b2915f62c84446c20726591c7e34e82ef10120b7435e871f160e2de4100932c8e3f1a74177880905ba1af45828203265a2dda327c62d017d18a60e4833e828703f41c882d107b61e0c9a38143064a0cc4544414381fa0e4416883db0f06050c0e7862911fe1624523875f0ce518a628585890abe1d7c4bc8a470ce5050e07e839105a2)) (q (ReplayFast.packedGroup 6 0x141c48288ed136112364e2876b13810eae0f682bd07561524353848d0db624d2246c3ab057a07b42a483d707410eae1d583b19512269a1d5c3a107562b241d883d783de25a21d8c0f1087a33fc1d08613057a2a244a483a711d10eae6ef8a8912650e861d08a89133d0e9e0e286a4874310f40788432858f03c421e843303da0af4071898b058e26542a48988858f03c421e82c719fe07b415e80e30296184c4a383a113261d9c4cb89890a8e26141d3893103de259406f850d12010e9e0f682bd01e2127c01682c3074e05941ce86a504a202ac105c3e50cae082a1d3c0e301e2360447343a181c607b415e83a11bbe24c21d0c16721be07bc4b241ed857a07b424f80e3074e0e844ca43a781c603c40a5843d0866262c6b9870f19fd0e8e1d59146858f038c4c841ed857a10f40a580f1074635940f683ab073a0b1c0f6843d029603c43b6870301c62b041d38d5d059223da1d3c14b01e210f43b6848d07fe189c6a742c781e20f5c16389c912de07bc6ef893a858f03c41eb814b087a33fc38782c71ae624dc078843d0042009c4528d711baa08b40458c8e858f127c16183450472196495c41ed81e2127c01683b103da0d14163865904950b1e1eb89511392184c16341ed81e20f5c21e8cff11c20e9c30981ed126d238607883d7125e229c0f643b182961db438180e3093e00b4560877b12710e8e24f83a3057a0e860788747076200b41d043a387460af40a589df0ed6278c0718ac1093e00b4362877b8496127c01692410dfe093a055c027092e159c05546a5893e00b435246c58296038c56080f1093e00b455a88f90d4b0b2413380bf0ce60e747c1443193862b041d584310d4a071447c443187fe0fdc2188cd48d4b10f46a688e108630b2447c43a38746375421e84410862124635584f68863008401586a487af110c21e83d687470af40788443087a0e9c1d183d78d5216f21d3c49f005a451c86f43a3874627344aa81f112e50e8e15e80f1093e00b43a386a70e821be41d8824e858f10f467f42bd858e243c15e88a7123d0b1e010802b05da03ac15e8dd5123d0af615e80e3122603c40a5876d0ed6248448d89230ef61ac448b850d11fa162448d81cb11b90af6071891302961274221843d0882009c24b802b056a0af448f876b1236248c48e85450d8e1de42b386f305ce245c0588141121a1cac75d8d8b0d66244448783631a8634d4286816d11fa23740e58d4c857b246c0718913056a1b7447e8545122e12742488441087e4a7418285050a12246215ac14b093a1244010802b124215543b6891f13ee4a5a0a2c021005603ac0e689be81c7038c0a282c7093e00b415e824a8393110c21f8940828b03c433b80e391ea110c21f81c901c60b144ab85d901e210f41d189d1093e00b467e83a7056a051475943a791de1b144e486a914b90e8e162867681c703c407182d10ced038e24f802d21b60724078843d12a2038c66b41c9893e00b49228b0101e2008401581c905a20b2c91683a3114e297435580f2874736144e441c987460724580849f005a0e9c218898107ae092a4c0c443087e0c0c19e85d9151910c60788676874f229c1a08e1907760f5421843a381e20b1401583a70746008445289db01d6052c6ea862913b20f6c3b389dc8393008401581c3039238d4010849f005a00ac1c780ea81e303c45804927938227143b389c2871f0e3c1274573924e246c4bd85731209250e221843f0ca6361a0f6c94303d607b44b5496d93861da44e2494f891a270a49ec3ad24f91a163588684927327843b489de920f052c246876d0ed2159c4f048f191c2356c1ff8d4c91c30fd41fb8d488c4f071447b448d8eda27021d4c90b0eda24020a2c3d504a103c607883a9091a23843138623028a110c21f89d31396254c40581ed127905161d488e10c4e0b9c0788145088610fc47885e5120e1b1c8738939128319442ea4939887a0d944a7490785ce052c4a0876b120e25b449c8981226219d24c0c33d0cb125b6221843f0d9217648738957860637a24a0c443087e275c4058940920f110c21f898d101624c2478c62305ce052c221843f138e1b242ea85d90ca2439c181830f139e10ac3b5898a91c312341d480f1028a052c221843d087e238410e88f10baa17643298651120e0e1423e89570bca27343b389ce92af0c3c181814b087a00b4010802713be27843b48993138210c40e791c0920f127c016843f088603c41d488f10baa194c312824a91e310f421f8b0291c312341d480f1028a052c47089d315a6275449c8767067a275c4dd8e2f039e23c2470c443087e1754221843f1016194449e893f0ece2502246c443087e12342ec83030dc1123645383a901e225b424686271c3a253c0f58938891b03c40a589d5091a275c3b48de71319123607889bb1baa45cc48389ad0a12157c4d943a981e2110c21f89d10bb20c0c1d4848c8d8b1b144ec40f181e2127c248928311c123be2f0893a91c303c4246c9d90da2052a146c6c70de63aea078c145051a08ec078848d0b76021c47785df11ed1ade24f84970c5a0cf499486648b772bbc4cf448d9bbe0a36078843d087e2bd2078c28d160a23841468b05088610f4010802b087e16ec35b86b5091a0e5423e808501e112360a586d112790e562f189a486cb339c12a8cd6851b05141b2843d0886) (ReplayFast.packedGroup 6 0x3ec03a814b00c618b41c2406381f601d4078893311d20b440318e2f12920cd456c40f181ca0e140a540e581f601d40d0834101ca2a244d48e2f05a223a2072c0fb068201d40d080e5085a0f6c4ee40e581f60d0403a81a1093e00b470d867f13ba0f6c96e933f18d501d603a80fd131203f403a80e501e206844cb855f130e0b944c28509120103f607280fd038e03c40158021039a03b207ec1a101fa0f6c4e240fd81fa3a8407240fd81fa03941a0842b093e00b4097824f0726127c016838f028904be07e80e5068210ac1d293470289039609780e501fb05040d080fd151d050616881cf137d039603a81eb1312039448081a100ea265c2af8aa681cb07ac03a89890342265c097819d093e00b40db81c1057a03946c5933f1fb904be0f581a100ea05044cb89890abe261c28582e51201039603a892512ea1bac4898a7b069e04bc4118827101a1f640a98535130a039448080e712ca0c948ae40e587960b7c0d08075132e052c56080f9058e03920a0c14b033a068424e802d0042009c015820b029203f449389bf08d60f6c03181b90c52252c0a0838903fe25ec375857281fb082c0a4819d093a00ac0de81cf039a050447a88df11f6236407e81ff11c903f607c86eb06ea03f2105c20b038e073c46e420b805a0084013802b1236070c23541ff83fe362a101c7a9023907ae03a899303d627020ffc49f005a1bfc1c89241049507ae0e788f6834306840a5874d15120e120d2c99d01e226620d0cde701f701d4544898280eb052c03a8769076101d603a83b081e3008401589f71b6e07fc71c4075829603c403a81a101f625b44df92410cfe1b6c0f540fb834203c403a829d160a069454489431352157c920867f0dc61bfc1a386db126626644cf8903133625dc4d0832704061a8407d86c309a60b7c1e0858a834b2c140d289c8834303c403a81a10416159c54489a8834303c403a81a10417377c0f5c1eb160a26e20f5c935114e0f5a0d0c0f100ea377c0788075041606845828a8906e624dc0f588a712d50a7621e84410d5607fc15a84f6841701d40a5844308822a6c4af892b0abe0f0c4da86c3034a27248cc86a912760d1c6af832704020a7c484897d03460b7c1b483231c0906966ef893b114e2b220d0c0f1151224545448027092e02c40d28949034223a20ffc43d0882151c24841a59512071447440df888610fc4d0880b126501d60a5876d07d2009c24b891f1582253c105890700ea25fc37f92410162037c4a9862711ee068616480be81bf127c016916880eb241c0a583e90eda1bac1b481a1075201d418f80df12e101d60a5831d129e0b7c1a483e90416069449683c5158201d42af89b701fe07fc4a982b3069a208c3e382bf07fe223466a41ff893e00b4129824e80eb0c744a781c105be24b41e283e91582110c24b843f062e23dc03a8953053a4c9c411882510421fe44188401071a07fc10385dd15a50e363e3817104ed0c764a781c1125a0f1410583e91582125c31e86510cae2b4c18b820711ee01d44a9829d264e1fd413c4075859201d20d0c3690dd60b7c1f4814b0eda253c10581a5120e24b41e28ac10652068c07c81a10f8e0b1e15f86510cae2b4c1038316857f07fc0a58ac1088610fc2ee8ad3040e080c18b8ad707ca0ae414c809b02f60e341a641a58d86157c4db41a182961db4483892d06d20f144118e0281e3052c3b68021005605241c083a1129e082c15e81a101d6242c35c80ed057e06944bf83c101e210f4220812f063a14cc27b41a18292052c1d0894f04160af41f48ac107021db421f8567125a06841d183c501ce466c4b882c7136e0b7418f915d12fe1b0c07f88091c121bfc40987db106249040bd840104d60c5a1d1c1a107020524010802b01e626bc15f853512fe0f04097831c87430524010802b074227dc45380f287430524010802b252d0b1e1c08971063e4574404881f18c203c62b3892c81c714244cd40ab81e2038c0558149004200ac07989f701d503c645380e381e2052c071843d087e11e456642bf888611046c582f51abd0af624e802b0ace0502105c9390eda1dac4f140f1874203c416380ab01c6052c10582bd0e8d082e359802b0292127c0168021057e26242a280ed04163c72172c1cb11cd0afe17286b3051a00ac0a48021091a15140768339057d0e86055814901c6052c010802b01e61ac41d08545131212344df86c70de60b9c75d43a181560524010802b01e61ac421e844109ed0b1e35986f907361d0a15fc2f7057b127c016820b875a093a0f6c443087a16d2055c1ed057a02ac105816721bd082e05582c703da0af407180f10296127c016820b0eda1dac15f8ac108621dec4f142bf829615241d783a0841702ac16381ed057a03c40a582bf041615241d0c6b31c1a123215fc49f005a0e8a105c14b01e210f40718ac1058e253c15e849f005a23dc0e283a711e20afc12540ab858e07b415e80e301e2052c221843d08820e842ce83ab0cb22b044a78cff0a8e1aec1da89df12e224e43098d5f12a60e9c05581ef15ae127c016820a876b0eac1d0859d0cb20af40f6814b058e253c2a386bb01c62b04078844308821db43b5897313c6357c35286c50769082e161820b04a11a960f781f1127e1a944aa465987560af40f685490a961962352c2c304cd19664d589c10a1a))) (q (q (ReplayFast.packedGroup 6 0x31dc2a38ccd094e00ec609813b060a429c1318cd31e860fac05f86d90da22994734858887d700841318dbb052612b48b5835503ca36ca1bfcb5f010e289a182c3b518ee151c6668cc1044e01f42538cc30a6a09b464a843d06fe334a136c0210bfa014c2628dbb052635040848e730b3215ac332407d84da330466883b518ee151c66688c5192a171c253803b044e180c13190810bb60fac11c8d9f060a0d1403e845b08b22a5c5e5859d1ada142c346407d810e01f453889ed1ada143452c43eb999a33442e384a71686284c5988675010a1cd454086390b3a11442678b371112142439e426d99860ed463b8ccd19a2330429a90510042089c25785c7118a32546068c1110b6218442c87eb100a1e8c42382ad054e17ac2f48e831f220fac1f7826904da1b3c2cf800f0002013c27d881b1e0e07cc972867d02d6064c1bc8ccb0bf22d2c65545738a5a3f0a2b6c02121e1151e66284af1c76333229ac255198113de83f844689d319ac6e544d38ec2199224fc5a9185112763358ff08937139421f4497912216a492144918e2212368d6861c88d7405480c44439b3241620d0c6090341110601481e5201d10fe768908c887b17f433381a0886312bc905442d895e00dc85d442b84e209541138c0e88431c0412743858b52089c1c244038b520c8a1edc03716d10f5e39a86388797180c63643b5998e408c66643b19b163f921d7c25b19850eae0198047086e2164170817990b205e442386c11f910ea601083731f42362a1d3cae10b323ff21d2c4af09823e248124229812e00cc257843710b621646ca88471b2e3fb47e49073204209cc31f827501fe08a41d2881882f3025c0198047095e10dc42d885910ba36544238e331b2e3fb47e4907300da081c1e780ff04521f1c40d87dd110e17342c688190a3a05e21d2c7c70a3a4b8a07bcfb901ed0e8e8ca844a8743148481e439587ea0ab21c9cf471de63e9a1c7c4a7071b4b547a743898e32186424191ac843f01042598033043d0e1630e800706f60ab21bfc4d107ea39aa1bac59d1dd90dce2608e9a869f00840668e86869b0554763434790ae200a1a0c60304a10b8e059932085c30b84171879e867f083c705433580422c72197cf291df50cae2ff8f8126150c9e35a87cc86471c64726431d89be43e218bc4cd061b3b3c29b42eb9de6370a168c7690ed629da167c3ad21850b1e01090f11fb9086619b9004842700841098219005d0afe3bb8e008567129426184e8853b16a493988908437008c14e405780ae086a150c4b7223a3fb46cb81731db90a7e99a879c853b41f4770428d982a02ae8a0901b209e03fc05541c98b524bba09fc3d11bc903a623b90d881c70d4c0ab813f04a102ae1e78edc80c709441cb824a805b107c3ce402b84b64c0a010ca8913460084055828d1346110c21f80e3101600ac14e82bf01c6268c0158443087e202c14e89a5005a26a401080ab134e1b944ce879100c6260a071c29f0056268c01080ab0eca10fc49989a5072a17944d0899f128607248888959135218f433383d101d2269c37280e31aa10a7e4d1802101560a363c5899c805b268c010802d015500ae4d18021015600ac016c781133900ae4d1802101561d9401687870f161e444d489a7134a260c34c802a83fb12bc0f6c8af20490696257901c80570cac01586d68297132c754906e804310f421f8479004103a6221843d24ad037e6838557194100b624e8497056615d2013c44d1bda474a010c99d1346008449980df01d2269401387910f0e1e044c189a713521b94016806381c6455a013c021126603a44d282e70296018c4d3802713061dac4d4828d0d620baa074c78b1bbd038e03187650d32110c21e8441119621ac0d289990d6a13dc6f985330c1e1c6a016c32b00c61d944cf802b058d009e3c38443087e202c80f82cf039e10bc2c486b70e7e19ca010d01f01c62694010829b004e00b44d38787029603a44c181cf085e162439f8123218103a63b5829f13521de44ac402d81c626944cf80630eca1e443c09163130626a4015c8b1118e455a013c2bf134e018c34c87650f221e044c189a9053e0a8437283c712b225244a18625134207b42f1896722c20dec0fe88b1241e231c2f887508043038c4d2832f005a0084013802b01d20afc4d380630f221e044c189a905a22abc175843d08821ad434442d1878e1b9403187650d32110c21e8381080620c4435856d0e3a26643078df2857f1abc16840e981c626944cf830d01d20afc4d340e9865e00b401080270056018c3b287910f02458c4c189a9116e07bc1e387ab12ce100c0748381155d0c3607189a505d726640d2c5070a1a29f2071c441087e1e2c0d28063134e1b7470c8903060a141407142e58de61a9c7aa42d1888610f431185bc858f1a6c2ef86d6857f10f42208684839b073419f42bd99e2095467042b5824635ba159c49d0882125c21f8505021615ea14ec5bb1341082e175842082830c340a041ff8196258a0f5c6030e91071e132914e838316047c341bd86fe2e020dcc4bd188106de1ed877c80c71c0c03141a1896e48d203fc4bb15ed01e603c807e82ff125424d415389261cb20a2c0371b690506182927a825f12547f040fd829a3f2a07dc5811c41000e0ce800281e3165496440e5886e44b203ac69502fd018e54489a301ca) (ReplayFast.packedGroup 6 0x1474846885b10b221bc40c80730dce4b5429a8536863b167418e47a984ce28923cfc5c1262d1e2e46687568757321468d8461000a06741d547818a8243ba3bec60f262d1da625784cb10b2211c43087a3100a216c3f582570ed11dee31a87798c721cd433a45fb83b61ada2c6c087168501ce6ca88471b2e155c135858d0b9a01cc2fd4777a09a46da3b4c5a9095e089c87785e9000e17b415682a70d82172c16e869d064a0bbc1e188091026013c27e84648ecf2ef40438b3a8ea3089c430880522691d2e21990988e934b5477642c78b4e0b1a1d5c891012e18f41d5472d8a3a3a52327c71924ea378a2eec52b09450fe626192ec866719ac825431989561772189d06d19310b1e272844680330544897400580fa0014163801903d34c1c67e41e786320c4c0cd8e6681931314252864e803347ac31e8c8500321b1465140199122216c41e80370892138c2168859108e365443084af086e025c02691411db2365c88e90c50aae0b840b986c30a12141c10388791102221c06487fb103600640f381e904f20fe419946c58ada28da2a4c56d190d0b1e002807d02760b1c8fd8d2519fa40e464284af099221646ca86c50a92328a362c4a5188a000c66f825725de167415990c6858f001403e86c5058e48a46428cfd09a221646ca85499db21cb2163c6c5009a001403e8445211a45040d2885902d605b46ca8d9704d210b42ce873d25fe190c3a482c71cfe32ea163c4a90c063dbc13080290c7207d423c8cb90e9615245e092cf058d1d2673f8cac8e7b39fc65e46c58d8a0012396c08d19711c76301826325511b1665185e51a45193e29085de88631b1467283f719a90856181821486af148426184a2828f434c74e400580fa00141ab8d1b0862013489e814719721304296860905060d642c481fc828f013489e8cb9095e14b466f9001099a33bc42c83531b2a051a218c00500fa0d5c0268d1b227a025c218829b0c9e414442d88591c6203946ca85f70a2e3fb46cb816b04d232e40fd8cee8c9f013489e8cbd211a3d7c42d885902e614b46ca88471b2e155c10382790fee01cc43c861b20da33ca30dc25b0e32054430d4431809a44f404b84af0992216c7188d2525fe039465684310c23145c83641fb84be0d4c88341479fda365c0b582690c9e051a002c4af086e01f41ab8d1b194640e464280b500a6337c80084cd10b6218c3f4871d1a8205ac97d87eb0f9e21bc12b9325197206a40d5851d0d3243b478683ed0a7618440098005028607ea38ec4af016a337c8008cef086e34948ef910319711c6e1ac926319511c068818cf28de71bcc0d446ff829a3c321abc3571a451bd61a990f5049e029c5a946f39b8e05ac783416f89a2218c3f48859108e2184402885b095e05ba36ec25b0e32132442d886f1c623c22358c4c10bbe16546e045f784b64892218c02b244a33521aec7191d010d5e03e83571a3617dc2188cfd007602d4651804d188a12bc09d908d2112216465c8d95108e14b46cb846504d213e413086031ede07d47a1802903ca0d7489b401d803a402a2fbc5f700f91a9e26085bb0d610d5e03e86dd06ae346c2fb8cfd094e1a9c65190890c2632e2353cc45095e132442d886f0276129c311851725aa184c86393251dc917de81c8c8486af183c257807d0276346c37986a70076349466f8c43188a30fc97f84d11946216c430885910c6201442387e902de32e430185f719de098c1ab46a780fa1b7468d86f30c1e12bc6808cd71846307c97f84d11936216c430885910c6201442387e902de32c42fb863fa206339a2fbcd3f0d4e450a0b7c86f086e053428e91e70d3214ec27084e70bee17e431f87ad018e22f438e83ff24b206ac08981190a1205bc95346f399be1bae8bb8c848c7f0fcc8a181af0c7e4872372c151256d1b7625780370db741c468d46d7a40a0c6c0948e5e8d8b0fcc97043eb8b660faa35dc4af0992422442c8cb11b2a14b47f6816b10211ade149824a8d6b0ffc26488630fd22a840d546b1898242446d984a28d4f05ac1348f068d4b21bc0a6851d0d323d9c29d46998132404a34accdd1b56320a1abcf4306ad1a36260859480fb01f466346738cd219ca344c66d1e4613a4342c4511bdd19663688f4116cd13a6253866d23f23bea1dacfb10afd01f603e83b50cb218f405a829b182230346668c95009a1a1466788910b5240ac0d288610b82081c3d184c109d2334c05586d1045617b2342c0b5192a0e962fe8669074919ce132872920a9196605a8cd1199a2d7464a465786aa093a316c35504990ed61da8c768c5313042ef46219e860faa010c0210c41189e0108c5e820b0084082421580420852104c0210411035601080d48c4700846dd461380423ea22f2c02125c91566010855880f3008403c40d78042035a2f1c0211f79177e0108e8c8bbb00847d045bd8042392a2ddc0210de916d6010905284230084108459580423f3a2c5c0211b59151e010889a8947008425140dd80420372017c021005d14d626f8af080fb01f429a8547192a15d6304804d0c1e413c0d282690b824a1a2a3c53500fa026c31e8cc104ae33342d482271122125c14e885b10c2172c71887eb100a1e8c0038385054e0ab42f6832507861db413dc405106609ea29accd1198201f48f88ccc860b0d44147824c80fb333c03e85fd076a)) (q (ReplayFast.packedGroup 6 0x1e8c43288470446013c14d805106b601cc02691412056406c2ab83cf04d21b0c2e5827901561fec33d88d10c120d643ab8c570e1e3df2039c0050b52224442d88610f46088c14d805106b61f3c230813f18e60a0c304807300fa186c63d825f231e09348c88c75069209de0b586fe827f00142d4889110b621bc23080b50506182409f807d0c3632648c78c930a3a053438d413f800a16a444880b50c120a0c43087a310ca02e41ac8ca90e1e1b4424b87750bda094c1f49288809f001444888610f4616a411180df10b2211c027813f2036155c36185cb051a224442c88470aae171480d84fb0d8601348159141079e21843d185a90446201442d87eb1c6212bc11382570ed24d041c285ed092e0ab400386cf0e0e101416e8f02827f013c002889110c21e8c2d4822301be09ec63c80051122216c027827b192e47ec66b87cf08c209dc01d860900a604fa13dc5a91122216c7188861100a1fac257822704ae1da49a08385053a0a9c15685cb078609ea13bc04f000a11846718ca70ed239f403e41fd991202d465340519122216442388611146216c71884af0b8e449c2f8904524f24b6494a864500a21c1c1e88753119e09da09fd203052605ac97d9287195a166428e8e75005d013e00291f1182a306402740df827e037c6438d1d016a32941598d29098214840028461112207f442d88590b0620f46ca807d1e8e3b6467f808d19750ace05a8ca5042f0134822800481bf0a6c0028461112216a443088590f46211c10b822307c2320c61b8c3b016a328415980de87c300142d4889110c21e8c111835b10b2211c8fd829b07c2406c2ab86c30b9602ac9838c1e87c347ec23083e11b7a31f21f0d1fb016a4c1c64d435b800a224442c8847053632246278c53016a329c2ab82b38b9602aa111c22b0daa17b210bc89110c21e8c451885b1c6221642d484af0b8e17c48228fad24f24a5476f86450016096c36886cf0dde0f4484e8752827f001410b822319c2337460a8c1919ae013c9838ce2809f16a44488859108e21843d188a3095e171c89385f1208a133c94a864500a2013c115813e842f001410b8d1d000a480410b8cff260e0014113920108c219c41ad8077190e31346948cff118a171c252803b194a130c29082b31d3211642ea858d14dd0d6e0028217844e22442d48257092e216c4308e310fd620143d183850c2e001c15685ed0bea1a7418f86d1042d082e05c820a85c312a42fe8669050609847bc916b0c561abc114c1e50d4d07b696f82431e0d05e6368848880e702dc17040578b723ff2002c4af08c201cc002819d00ae30fc0f68d1b099208a469281792022328a114cc3f188606741149285194507b602b8461000a01cc25785210b060d6c6929011098207b4651435b9d7a486467e42e196b639748338e61098a05f4012889e80af11840028057006e12bc36d91fb1a4614842c184af256a137c76442d1a0e2320a0f4cdb91dc5022613082e080af01cc044805708c200140398cfd190a348c65181e9211a21646ca88471b2e3fb4862826902d613e468d80b90076311414d89e504c2180c0fa8f6f1e8600a401281e106021b7c216840f07de0f84757835b1a4e1d146778713149a0b4453c442d82561f2a02bc07300ae022605a8c8480af1184002807319fa321465180571a36423442c8d951b2e211c2ab82070b82431427e8fed079e09a4430886510b638c461f8c43053610dc0448d2504f21824260866506b21fdc3a68d270f8e1c3c369876e811344ec2fb8cb9227233ba02bc4a50a4211840028583188a183c039842d0c52013405c8c450c1e3494828902b10b209a46ca88471fda43142ab816b09f217042bc805700f319bc53140579e2e1d7403c808903c2015a216c4a50b0600ec14d89e500aa11641978311031609fc6b68e7707c215e2105c163041622e21f7c5850cda0fba208c16103a50fee296881087df104492f42e1816e46ec7fe8281004a0b6405680a90836465c0be8f9a80e701cc66f4223a3f63382039c073249a321403984af006e088c36d426fa0e2347a111c073085a167444888590d2a415c23080050446094c12a826f05c217f49548cee85c31c74679426f908e365469485751fda43140b584f91db5088e039889110b2211c6ca8861100a12bc01b906f09be10b42d1859d0d2a415c2308005086e1bac04b804d1b2e3fb42ab90c505c209ac13786c10b9a03fc443881b04460ab41fd83ef0f9a1f648df90b30cce33ca3ecc71d19e91f3667890b31a551bae34a8461000a34947cc8ca28d2b01cc82b8037095e4bfc265842d22ee21742ce8e330aea1bac12a87cd18f61c7434a47cd88c200143e68e7d0f5b1c7464c46eb8f5a1baa34ad0710d291eb60398461000a1eb401b92ff0f9b12bc73e907119411eb6039905725fe15d4257803720de137c216859d08c20014651871d19de1f343d68d268f9b1ccc2c390ac8f5b12bc2658861100a0fd4156821d1af515d60918ca480e701cc66f42e39d7a01f20f4c4611d7a0012039c461000a01cc25784c910b221746ca8e331b52349445f8c851cfa328a0c3c28f030e0b8a039c07319be11840028ca3095e132442e8e331b5239f4642407383d201ca29ac1631f290eae2fe8bc280e7337c68d83ab012e18f425784370aea01dc6228d2319fa129c01d86131972) (ReplayFast.packedGroup 6 0x3654299804f0c1e01dc230816f015609e404d8d97218a155c0d280bf04d213e45e28a5114c6199c1598a11044e178460d92d514bd0ace5aa8ddf13d6299213cc461015601f40b7829d000a01cc25784c910b64804027860f00ee10dc13c8c9719ae306c26284a706b2184c656427988c205bc14e800500e612bc2648861100a480402782270566326c13c8d0305260eaa159c073095e1324230816f053a216c437804f0076129c307807705660b86894827b04d902ae0b7829d05c2069402784af0992216442385570b82431427c8d951b2e09a47f6816b053a02ac363875f094e183c03b92d5218e166c78542e182de0b8414e80052402037a170c04f053a01cc25784c910b621bc73e82b3894e184c649851d1812130430780770bbe4b5486384df0c7614dc0a78703267232620b7c29d000a01cc25784c910b2211c6ca8861100a013c21b846102de3fb46cb9127218a155c0b5826919c613e427d85c5044e0acc03e9265226a32f41fd8cf28567314c62a8c4f0992216c437860f00ee37dc65e851d0d3205e4679814f087e14ec27387091ec905e630182631d5e0aca0b7c00500e612bc2648861100a013c307846102f201f41708c03180e329c64b816f044e44d464992ad19310b86230807d000a01cc25784c910c22014900804f0c1e0b8460f8c231a02335c0b78227226a18fc65842e189860a740028073095e132442c884710c2228c42d804f0c1e01dc21b82e11836338c1ac85c71f2232b427c852d032615fc7c0874d0bde1912170c4c3053a001403984af09922184402885b009e183c03b8437044e44d41708c5506b21c0465e4359894e21bc34c91e70bde137c7c08fef218d0b860028073095e13244308805044e44d42618859108e1e8c42d886f009e171c7c884cf0bd6167428391e70c063e0428b852d0a6e32bc381933885bb180c10b4179853a001425784c910b2211c43087a308c20b746538c970b8e3e4411385eb0da2142c654858502f208fc0928a7e85bb39f414ec0052402013c307807708c22ff463e84a7053a0b743a48c8885bb001425784c910b2211c893904518e600fc09b926920690a760278005240231f4253846108fe2ff4307807718f208ec1138b2d14162ccc05e80c3053a199c3118c8b1fde1b4422b917316690a762c28674834b013c2fe804d00e6183c03b800508c20a7426892012036413c0d2886110b2309466b84f904d217044328d9509823fb4332816b0e9a1d848a28ce70d76098c03e82b3849600a401281e1085a058483e429d800a480421e8d0284f302d466b80530bfa3e64149807d0d6a44d40a68ce71962085e13190f482f32eec53080871671037e73e8c9a80e7013c0398c8301be085c2b68c8881bf01cc0278c830c1e31cc2a4807308c2001423f804f190612a45fe860f00ee32242e3925d18fa130c2908f810bfe40bc2ea84570c3e2f22039c04f000a01cc06f8179240233ea0bcc0df02f2337410b83a51a3d05e601d84a701be30f43078077000a089c4628d1f0bfa10f469086bd25aa1b442688af110c2216442e84df22e61e8c6ca88530a1e17ac7f68d9709f217040b58269015615648a680871679037e00292010c1e01dc06f82e101be0014230817904f201f426888591b2a211c7f68ed9224e05ac39e428d8b3a088c15042798076183c03b80050172160c13c90cf229a085c69642798cda1ccc7918a550f261a120bcc00516ba340206fc56d01bd03fe2c385211bf1037e002846101be3af403e84d110c221644028d95108e3fb476c912702d632f46718e59044e44d467940df99ae23146804073809e01cc05a8ca1009e02d43078077000a480464d82e1016a30243078077000a11840fe85c70d1232a436884d110c21e8c82d8ede80e70014230920101be01f407f80730bfa05e413c8e6919b909e6230807d00e6001490084d102f200ec43088050c1e01dc113913504f230f4676827b894e17f4131862084f317f473441798bfa33ec25485b480e70014900860f00ee11840398cdd1836338c66b85c70076130c2908f810bfe40bc2ea8f2319ca19d48678bee80e7001426888610f462014113913500e6129c2f28d1f19da171c26785eb0b3a1b44301826307ae3482039c005240201ca07fc00508c2037c03e84d110c21e8c4028c971942089c89a84a919321cfc0bc8ca701fe0ab41ff92cb195105e611388610f46133c2ce87ac827f1e8c43084d081ff089c12982551be21eb40bc8ca881bf00149008e7d19423af464d40738bca33ea028c6cd0f2d013e002846101be013c6438051016a329402690451a52423442c8d95108e3fb46cb90c50aae05ac07f8269079e13e427d85c10b8a172c055874d0eb234ac36880b5194a423443088651896311c3b787730e1a1c1406387a107fa01f405c8072815713042bf84a10cc901ce0b5876f0ee61c4c1f492ab19e10146670889110b236544238051194a22fc82785571a5209a43cf4051800a338444888610f46089c0398d29015617a42e0860900a102ae00285ab0b3e33844488861100a089c23084af10b201cc6948e7d00fa44d4678884710b6312c62384370c120a4c02885c10b32118c73984fb06a61a9465d4073800a22444308805044e312c62384611cfa01f40b791351976440c678405185264a1a027c0df000a22442d4886110b2))))) (q (q (q (ReplayFast.packedGroup 6 0x335c67e8cfb06ca339c6818227068d0fbe2fe866707de1d6432e85c107e90fee259814f0a3a139431d43f5806e0ec46518c970b5a47ba1f7cc9b19ae33f41b284b3044e13244308885100a3d4a1d8c037257e463468d438787d60e3c334838706e609841d84387897a17f433490910172183c03b828304c23b1416b83a50052078445a812b030201820a2c03709ca3fe47249319070e05121f5c0b9083619a4141826105b10f8603d8d0487af33dc97e8d06871f01ec682807b04520bfe64e8cf7257e3422114cebd04520e3c23b81b9079e049417f823923910f3e23b84bd08da00ec35e438f80f6341403d8d0700f600ec64e84a70c2632cc28e8c2d0c1e01dc96a8af109be13d421f838f029e33a21d3c4771e723bfc0dc8d9e8453019401d8669094e17f41308ec51e8608a431543a5850e103c16c43959e1603ba10cc1251c2213c40b18ab7043203ba11ac23504323bf457843938cce1cd4998438f95e2129c2fe8263071e08ac31a81e50ca6092a052c269014a15e21c7c4a70bfa098c7a186b086ff098c32b434184d21992172c14f196901ee2b6807a84f71c0c980905c833f05f41a64179819a05547c64153831621ea03dc179033e01ec230815304f619a42538eed0b6200f42fe84c121221bf43af8f0b08fe4d0a0a9c19f094e054c2fe800505ca09ec3348d13196a130421e8f711a324a0c3688341017215645324341999216240b68b150ad64c22172c19f094e184a0cfc0051a2609ec33481530bfa001467c819f10763d1a170c2e5167d09ee307827a82f3054c14d817882a7183c0a942b58076129c170427b82a605e604d800508c2336c6898179017a3204118823b009d05e60bc80051a22344c66d827b044e0d0467582b5068f0fd438986d1072a0d1c3ba4341894e344c85382631a324b4c368837f163d09ee253803b186230d42fe846104a63d0c96a822b0c6a1664703916a8457129c98492d50d1a14a49194179800a344c66d809b08c205e405e8c8108fa3dd20bcc00519f2344c66d85fd02f209ec675838f1992089c7a38da5108620ec0ed88051b2a211c1ca8d971fda155c68c826902d6170433383410cbe198c24c822a871f00141138f47108620148e782b5887a346213dc00519b6344c67c8f471b4a20ec0ed8d9504c640fc8b54179800a336c15a80051a2633e46188c3504f63d1c41d8d95108e365c7f690c504d205ac27c817884f700146898d1119f2094c25b8cc91e8e20ec6ca8d911b2e22ec13492911969054e0a983a484ef3f5c251415382a6001468a415384ee11841d3815284db0e4c67541a7879e0e3c64841538bfa13140028461186a336c6188d13044e054c0d38cf9094e3e041368c811dda011c74e80330b3a18947eb86fd0f621fac13d81f71b16076c1498340834f001468982271a2216b40d38feb1e8e320400981db107600e4029802f1b223e6490180cd199205ac8e84153800a344c11385fd08c20f5c67c84a702a6320477680471d3a00cc2ce87b10fd617ec0fb41538bfa13147c08005186230d40a980051a32344c01c8f430db20f84368837f1af50f866898d190b121b643688b6687af344c11385fb1fd50e4e2188d551a950e3e1e78227191909b6253846104c609b213dc4a7186230d41f5427784ee0e941298005071e02d40028cf91a260e4c6404277800a09dc64f80051a2a001413d8cda84ef09dc1d242b584aa33aa13bc00504ee0ad21e7c225045a358213bc5fd04a6001466d8cf91a26344412a80370b5a33ac22581a7052612b441d8c8121ea0d246c88f99240632d413b8cc8871f019468a8ae10d920e3a1d2c005193d09ee2fe8253186a30c412a8ceb0d6e007c13d435b806a3fd422541a7806a3c7c0d3435988f246c2166c5e70b1e0742159c0cd005d0a862fe86670cb90a7638a85a50c290a362d3823f89ca424a115cf151b15084e2c2866e834b18042ee411d89ce138406340ab84264c32039ca83010e2a62027c47f141500160029023095e013c2648859015604742fe866900e6067e2608f8880e7013c055811d053a02d400280732402326c25380b5181219a42fe84af0992216c3078077086e11840cf807d0982184c1ac8c92833f02d400280b914c616140b7cca925063bba08ec00500e612bc2648859108e06948938461009e0a740558d951fda365c1e792011a02431427e84fb0aae17142e5811d00fa499465e852d094e314c62780970536218443287a310b610dc0cf851b10320a8437686e702de1b543b7866d1a59067e629816b0992217442988610f46074411582230f42031c2738515033e22cc951871719e508ae0e8859d0b56431c06384df0f42046428a41d18daa1b3c6ce416f85360a347bc411d817206742538c5302d6313c264885d10a621843d1816f1a5a1b440e8822b10261f2408e812525a627ba0e8c0b90da217b42ce85ab218e137c8b991a5142e29cc08882cd03a2292c0a483291fa610fa0d2c29d015602d40028073095e132442c884710c21e8c9008533009e11846538c9b0b8e41147c8803f034a08fa13cd2d317bd08fe25380b5194e171c130823f195216249698658847f129c2e384610cda13a4967859d2222114476f850717a1069601d80b501720c040b78ca90dc21b44538823f196d05be336858514c502ae14e800500e612bc2648859108e) (q (ReplayFast.packedGroup 6 0x16143cd43a597ca2f843b58bac837b053c65f40ad815a2d640de8b8d06d62e5a1d1d0dd21fe3ac2056c3e917122d6203dd1a11f5e35fa030c0ad00f60184682438d9e1e3bcc74e422b943a287c1b18a2080c302b40308cf9015a129c61a8c310d1a4b5475184f51e1617441154387801e3a72189c16120f50b8602f905f1eda030a15bc05f1cb901861c38037015a01846408d131e9208b442287b9056e3d6c6378c9e856f02b40308c811a263d2441d8d91045a16b46888037056e25e464f42b780be0a2472e8d89199205ac1ad800d21da064c65a40ad8ada02b20b7c73f0a4502b6030816f190602b415acca1054304f468d416f82de02b6056806118de12f42fe86690512232433082a1090215c486c42a18ad63e020b7c06102de02f415082b519460ad41608cde856b08b411d813d142a199c65491f71936129c36892d3142d0a860308c8500c231cc259816f18f22ff405e860f00ee38ec113823b18fa2854253866719164b5479286d1141a45cc50b416f854205bc11a82b51d5a328a15ad1ab1e9108d664d813d19f905be15080ad0cd205bc25e85fd2122183c03b8ca30082423442c8d95216a09a432f86610ba21d7c7858fb71faa45ba0b7c4a7097a17f4334860f00ee08b409e823519524a0c368816f17c22d142ac82b7200d08d625e85fd0cd242441d592d504690ac617692b2854302b40308c73054212cc25e85fd0cd242443078077094e184c63a90b719160abc63d826507190abe28e814f22490a8697e8c7c846b129c2fe81c7097a19a48488f4f0c6245bc15787211e16174417082a0815b0ad4030807b18fe08d403d8c7f19b213140a3803f0526486c0564235806601ec683860f00ee404403e82b119ee3f6411a82cb829a32ca158d1bd202217f426286690512198403d8c2d094e3e0496a8f4f0ad6099415880ae858312cc84742b580c201ec63f820d993a04f468440618ada0b04030820d1a2200dc15a921719690b06160820d18620f3c67c4061841a01847cc8cc885830f84106c2b5058208342b682cb05ff47dc68d42cb806e06748fb93251fb10836160820d056a183c03b8061016a15b41e78cb119ae33ec0a684d110c61fa41499203075605ac8f18d0285830834307807700c239f42b68ccb079e0e4c662420d841a00dc03082c100fa0ad403d8cb30d8a0bfc683420d841a0182160cf9900c10ad697d8060846b4a6c7ec420d80f6183c03b82b519ed07ae68986d11a3101862b6820d00c234420a2c51d1ff101860a280610746083465a8037242d05161068d11041a344c1d181450a5a08340a4815103d633aa0a2c0610b5a14b40a2820d00b2439410b823519d6056c0f54235828a0184222820d097a016438983ef1a321d6485e82a080c308341898cf9028a016403092d107e901860a284a72266016423b8d7f09ae12f423681b90f0a01840b48235058202fc1f542c180ca291a11ac20d19d6051425e847708da01646bf84a70f0a16c4899803b00c23ce48e480bf046a0b0416580650c560d9c37c8326862717f40a284bd0626083467c431380b2129c96883131f010e8e030820d19910e4e01b922e868f1f8c3f087cf1b2a4212189c78508ee11b47eb420d8ada0e4c1a3820d1946328401b8f4709ca21046e291e7192614b47ec815106250e4e106806119290d1e0a2820d0c1e01dc6048393193508361d8820c86834afc68d421780720aca106c60f00ee08341fa8cfb07460834307807707ea17f4846908910b232c46ca928b02d6085c84d420d828a08341d28cfa841b01840a2860f00ee0e8c1e784b3097a339c846815110b2218c9328d950fd232c42968405085a140c2808341041a294405f866917790d0630985fd06824c743ac83470cd2372a1a0c16b0ae20d0484d442d9e6e15dc3498d02880b12cc1d18145211a499465888591b2a01640308bc504d2426c0b580390566090c8b343a3896601841d183fda5fa38ec6ab43f5828a12f402c8061094e44cc3c284770b6235fc0dc846d064e19cc05f8f3907d7367c77f43a380c20e8c0a243a58c1e01dc1e743a38c1e01dc6628c130727129c96a878484ef129c13b878485ff05347ec42b180f633a468783f71a0e05442fe82b1058a1304309866102d2156456e42d7806e0e8a0a2c3e100f63424030807d028a01ec2fe80bf0452098c17f84a700763d0c7a886d91a1e45342b68588845308a466c825519d108a666c82270f0233a20a2c66905063dbc2cc84c11b9501862b68061028a08a41c982d71a26336c1c7cd111a3216b411384e50da2307422342d787d60182114c145045233e2030c14519d60e3c02c822907de0a6c4f284bd0bfa19a484880b9050609847f28e9b1b963dbc16b83a51b16174c0c08029116a04ac03043ef9a26336c6888cf9006e16b4113825509ca112c8528feb1076210401c801303b636446e282b3196a053c28e853d1b250e1e25e85e286ff089c77a41458ada051210bc269042d05160a2838704520e3c25e85fd07de0fd4307807700b2335c67e8c251a06134411386d110c221743d18853007204940b085eb0bda17042ce84750b3613e428784df01de03b417a8029019e0dfc34b43f58762328c64b8ca90b5a3d1c1138c2087df0e4c0a2c38704520e3c25e8df707de0d1c1d88ca3192e32646508c93044e095428e8144868f) (ReplayFast.packedGroup 6 0x52e013802d00c2052c0de81770b8906f60a58027005a01843004159a4ba337a0a5c02d00c2052c0ac8177894e0d8a0acc027000a1614684851514c5052e013802d00c2161473e819d024a37dc0a58d0119fa326c6588c1f1846019c8288fcd10b2012c0248a63177a2a746ca80871fce2cec0bb822f04060bf20a5c9f50296414442d883d0bfa1084828885b107a17f495f84d6829711b4653402d805a052c75e8cdd005a33840168027029633946fb8585182e049473e80051836325c6568cd90c52025c28e85cc829700b4670802d004e39f466b8131a302325a016c027026200b40a58d2b02b212ec72885c1027e349a0d0c417081a0c6a0acc0051a1d052e0a58005024a16140b0841f03a63af40ac8d06829704942c28161083e074c0a581590b2d052e092858502c2107c0e9816b1bee39f40a5815980b212ec23b91c908de15c46eb414b800a32cc64e80990a3a12cc26685b510b234346ca84c10eb2182494c909a805b009c0168d2b20ae340a016c027026205840928e7d0b0a107c0e9816b02b200b46528cff037a3472016ce7d005a415c64d402d8b0a107c73e812502c2074c0b581c50976016425981a10e6e42cc0168f010f32137c2798dd30dbe15c418184751eae052c2918cfc8343068467d8d1b075623fc85441c5800a341c64e8cf7037b42cc25985fa82b314cc09285850262058420f81d3031605ac01c80271cfa056402c84bb03421e743cd83ab0e6215c438f8475075a0e6c2dc914b049105660028c9d1d8233da098cdf7024a009c0988cf5000a071475e8747037a34840ac8f391a1d05660ac8d2a838b04c4695813119ea09642d541598e322be40e28be2826316141338131057a2d92098c25716c9009e66d80271a3204c40a481590a423e520acc1490b0a0cbc39a841f266e1e72098cd19004e04c468c8585004e05642c280611cfa327c67582a9094e0a9468283638976394427d8784854b018468b8d13097209c402685c708ce213440288a30f46192c3a68255044e17ac15286cd1d490aa66888cf90b0a39f46fb8cb50a3a139468982a90e0616b427b42a999d6018468b8d1305520fa464f827104aa3d1c113908b05450aa63cc879d1b160cec1b141c19a2233e468280611a2e39f464f88bf09ca3fa43de41a18072049419d80ef0d561c7a098c5210a69009e66d8e7d1a2a327c68c85850c46068468b85f104e212b42e581312166070426f84a5004d04c673e8c9f097209c42f88ceb04b2148473e8c9f1bee37e465a8cf9086a0e041f48097055240343ff813110310e0609282590292454c0b583810145172e68b85f102921614688832f083e12ec73e8c9f1a2e12e40928df703a632d40b5818b01461ef434c843512ba188467c44ad9cfa327c1388d051caa344a013c02719f10e063de900d1c620e0430c432f9bee0b920d0c623098206842e5832f266634542568d128b9721f40a48c3518620b9420f8039024a0eac78086290676172a311c58502b239f464f862b1a2e12e41388d150c4612ec67582590c6234440b18267157918c62f892271126225c4288deb0c8e17047288cf9058e344a315cd150c46344c61a8c31024a18a467c85a70c5605842198af28c5734543118d13186230d40928629095b33e42d38ceb04b212b2314c75900b2161423b91c91afe06e46eb85030825188e68a8e7d193e341402685850342345c2f88271117e44643de87c30e9a38c4402862302b233aa311c58504b20aa41f4930f0f31068673e8c9f03423412310d14b1ca106060c0815703a905660b08aea812b14840c0809502b2041c933432f807611dc72884a50ba20cba30fc1252209184e0028d0c8c03335c66f85ffa4ba338a2fec7330b0e058c85691ed206517ee26f814a89af346c65184d720e1178668b85dd9a0a231468945cd937a477467145cb8e621c7a239c6c908e517160028cd886f70dec0f945b5937a47722d5d0ab0959169615e87a88b47001464e44ad886612b22cfc00519ed165e0028d0a8b1f4624728438584b20e122c6c4a51c8115de12b8d09044e16a46c78385044639b415385e90adb17cc1e1826b105e173a2b5c1250c9e1cb426f8f05196515660f28f0a8a932b4473f453d8b5245c46df402d8b0e1cdc01645238b5242ba28ac2270ecd0fbe1d983ee89fb12cc8fe44fba31204948e444e98b5e45fa09fc2270b5204fc2f444d780023f32267c8591b2a36bc000922e895f095c97744ad84ce2daa21ec4a70f0a10f48504499896245ea24bd2f3115912260308d1688db4afc6924421a41632821c1cd01194e4bf468f4371a31a320a1b6cb2b17e62d1a1b5c36b157a2d441b68b5686d70dac1c1837117090dae56a836b15950c9e365832686171284210428586160a120a0c4bb0281118e335875a88af025c9974447806e429221fc061250d0dbe0308f7e861f0c3c2cb414386de050a21ec4511d090a1618a828482ff11dc0bf443199d2053c659442d8d021a2c3a2440596c22a121fac4bd00b20f840dc812b01210fbe1b38cea86ef1d643ca422b86ee08aa1b1c363172a2e2c1b78bb080f706e403d43eb95ca2b1c56d43e7903a2b0c567836915890f8636591c286ef0ddc1b590ca86ef28d41bb8a3a86c7302c5c8836317490b961728cea879f0f9c1f18660837b33d40de8d2085cb0b9468843ab8eb2))) (q (q (ReplayFast.packedGroup 6 0x10fa028c001002601446828105002600c40288d050002012461a8061014b12f472885d10ca211dc02c8d7f083e00ec1738f270b0a1404249931d0e4a054c03d829f068a0fd2028ce7d002600c468980511a2e0004024867119b6327c2e38735094e089c30182630c721674824912680a33e6464f8031000201243ac858500c234546898cdb083e09ec11385a90c12029444988890c3a17b43818050806339f401840b3800a341a018c01301660004018810582ee19c2018c0010092004c059803100c212f47288651020a3352059c03119b61714018c013006211dc02c81830166077a0c1c0130062000403084bd00923944328865308ee01640928e53026206e471e84bd1ca217447938f9f0b0a4c7414f8f9b1d3d041623b8059024a394c09881b91c7a36c425e8e510ba2099c7938f9f0472161498e829f066e06c47cd836681ff12ec2ca40b3894e1e1409285b11ca612ec6c18e50806302cc01885a3000a33a40028d0908563432059cc9f0bc200c60008049002603fc00980610062168c01d80051a0e33a4685908d10b621bc718856a814b36544238557218a170427c80a5087d00c60308d15193e344c682804d19d60964030803104ce089c796860904d2092c2cc843e802739f40098cd7020a02cc0098cdf00c217fa082c0b30026325c66f84fd19c102ce0098cda804f04140e940138026061c059802700020b9c0e091c520be12fc14580490306161c2128ee883830d64009c001004e004c0e082030b3e154c3384203804e004c0e081df00020124399858713ea080c85641df8ce200020eed0751ef507060098027000219c464f8d170aa61772009c0130382001403080011d8633fc31e819d00921d9464d90ab19fa12cc11384cb10b6218471887eb100a1e8c6c78385055a0a9c2f482230ad9070667c801380c2004c0e08d148027415c18e85af00c212f402c84610c7a09ec6198c2f1a2600dc11392111e8e36947118447111e20ec00981dd03be122c2fa86a30b82173c23a888109f2031c27184d4863b018418e85971a290c7682b8027193e341401b85af089645b441d427b84ae3452013ce7d04f633ec000802704f6326c18e8d01009233f4846886110b216144028d951fce05ac64d8d0104e2049411382a705560d941f48410863b009c13d8c9b00c2001431e908d10b6218471887eb100a1e8c67e8cff1d8642ac79786170c3a089c11185f3054e001c2f4915d04d618bc2e742fd89ca2ed213dc27b004e0d04650427b8726009a101c4df2569070669192bf1949037e35c833101d9009e00080270eca012633b80610ce9009e67c8e7d1a2630bc6198c9f033a00dc2d682271e8e223c421883b100a1e8c6ca8223004e095c12a8d1500c2345c2e48271055636bc7f38049078a110a013cd131e8e20ec6ca8227193e3fac00780271b5e345a013cd13044e16b422382ed1e8e210c2be8037111e17046888d1900c2345493880270e0633ac20f860902c2491c21f40278b5e3cba000c0df0382009c25d85e30406009c73e800100c2335c66e822f93ea482a101ccdb0003000406fc1c1004e129c3c28061024a472425d858e8003070401384bb0bc60004117802700c20bf42588e7d0406108406f420384e2080c67d905110b6218442c886f100a1e8c6ca90191fce339c0b58f8b04c632c428e812502c209ec319859d06fe33f2101c20306810bf673e8382845f070401384bb0bc600043b28cf9071e344a0e0c1c119b2001466d81c19cfa07042d1822e8383009c0308001038208bc2538613054a09c482882270da2218440287a3054e17b43018f4c854b0014684422f845e39f464f422f804e177424441c1804e018400081c1045e39f40028c9d22ca184c13884b3000a11ac674422f9cfa327c000802703824594675848904e240643fe8d95117e3412101c4cf20a107060e080051cfa32740e0800507ad07060e08026805b22fc2729008804f00b46708001004e080c01684771a46089c5e681311665080e101802d0b2d080e0168d148297052c5f140878712120c2459122805b0004043802d004e08bc4508c970966133443087a308ee337c72086d10b52123c10185e6845f021c01685c4810f336c016c027005a3f1c0438001000a134443087a3045e3422101c5c1222500b60438001004e080c4508257005a328425984cd10c21e8c68d822f844e1b442d485ec805b11dc0168e788407021c0008257000a341c68484d10b523ccc42d402d9c6200b432a4087824a009c152803b00021d941178087219e080c0b284f1094a461a154c6d10b522faa101c25719d6099c3888a8716e22dcc2868b650a8a2d8a043c7651af21b441018ddf010d0a9611780271dae3442117c00104ae1d9468981eb044e16a42f68ddb1e61080e11385231b9e2d12098c03b1bfd00b618e8f30804f009c670802719ae00b40138a370261021e0438a72804f009c01691f319fd06f67e291f4804f00040de876519fa10cc8558026838b1b4442f84d0837b415c016414b839e2ec2016ccdb005a345204ac583012900b60008cf90eca07ac68984331bba377c29140278da2148c6ef8bea8003009c73e802d00c2052c67280050002129c6548d0f1a5a12ec23b8e510f0a09c46e88b7c800339f467280611a0627d46548d2d1f9a00048c6906f1a42137c29085831d91) (ReplayFast.packedGroup 6 0xf48b7818d200a03ca004c057007e005c04489e5019e022400b82511df2440c0018cab0a3a02642f88ef7097e017c04d84b10a6641448ee885b10c221740048011002a1f3c4518e3324c23034035806d065a045412e816b014e04e4100856108ea1704666923f044209ea100cc0d096217c48288861114649848ee895b040209ee1e48de484bb414443088a323ba17c42588f45119224a42da8269057616243248647131e1d941e9840884a3022400b910313ca3be425f91c5049212c46678cbb025a13240a6883510c50926299826517d203dc26f85171fde469c381830d20a104b608b8cce819f033c00185f1096214cc9478ef90992216409681491d96393a096c16b1696064c6554109a376042497540f7894e06945f4832b1e15033e9478ef7050214cc77c92e91c9e05a401e84bf00be471431e8199032e03dc7fe802f19e2033c13d8249025a094427a80db1e1620ac26c92530b2a0b1422783ea84a303bc80282f71d4619fc24a8adf04a10926140928f033209ec02f803d0c7a03dc01780cf1ffa3bdc25f91c50606175c62484750ad20974124427b8d163caa124ccf1007a14cc2b0857104f620ac12882490cfe0bcc24a82c9058a3a2c1f38e0f08bd09ee1af925305922baa07bc199007a12fc02f91c5005207842dc911701ee11d42b48501031a097627a844f0c4d0836066803d1ef63c2c0c641f58c7218d43368f3e80f335dc30a4017841a022400b80a904ba0104258908d10b236540508269017612ec03c84a704c2180c0fa81a52306418c56f8dfb05a5083600b820d04ba372464c425d9b92038a11ec4ed1f6d083600b808913ca083465282611812180c25384bb1bee2fa40d2855907b9083603c84a7008212c409e8c45211a21646ca80a104d23dbc0f284bb17d2069478540e3827a33ba03cc13d1a45005e00b80bb01c602a430784b10c7a14cc020827b0992216442e8d951c660284134825f00f2107476a82d280f3162403c40e3802e02ec04480e30153328c0548c9481c70d8423084b10c7a14cc04b804101c6099482888591b2a02841348275251a162413d9089223a288c4758a5104ba1fcc3f88867103e0d2c51f8fdd14ce190c3208a61205211a428c84ff14b5038e0208ccf1ebe42240b5928b1975005e20d820d01c6328c12f905110b61fac71885f1096200cc2d4822d25b249e4654870303a6324c34c9101002e4af20e9c15723a9038e09e84b10082414442c8d95013e05ac81582690c1e106c31e80e304be44ec0b0800921a24424088821d03a6084c16a40e381c632e2106c08913ca08346528c091946129c13290510c0621840e387a3045a32a436885ed0bd616742e0859b0c721ca439d8697097614a47c0420d8962010482888591b2a0284134813d1a46311413292af1ede07d401e8161005207840f2835501d902264f2820d0112000c942807c8113022493491a3026d02266858d09011201f4054c11703d9022668484a7016e11fc11e8ce905023ff404491bb004a007c33680a908b6343c6e7817d1f361b443898bce847b02dc616841b04ca3ff48dd926b210207941aa8343047a0cdc0b08394843f0d54785420d800a083201fc21f250a00fc14fccd1022e434c88d8d24847305240a68ecb197900fe10f9285051208e401f88c902d60a7c0c993150a6632e49928fde853f333426888610f4608b42d485ed093a1b44669403f843e08e4942807d05ce00141658cb30a3a001414484c500660c740b580b1007e0a7c1588ce8863b045c0d487e30fca1f3c719923d02650b9e03e8005051213140c9852d016237d4951803f029233a401982b1a06e20fc4398ebe853f009493f4239851201849428239199e348c464816b045a064c65d814d17e108e60308596843f087c11c40ed9b9a03b210fc13d043d08e602b8239053e329c4f28ca30066134442d886f10ba38cc01e8c090562324c3968c9902c249fc12f802903ca3f9488d8355022203b678580ec8563134442d885d1c6600f43f58dbf045a16a488d800f02220ac40fc423984720a7c020922905ce423442e8e331b7e3562173c061199d0a7e6538061194908e611c922904f704f4666421f987e310c10f4239994e08e405d8c9504f6326414f8ca3006613442d4822d10b61fac940429f84a60a0c93f81e109a2467c42d866b10de4b6c6544239994e324c11c827b8e3232540a8808784b6021a11cd18f1931071638983f70389080e69e80611a7507ee2fb88991b8a1cb20f6d31120a1015e63e81ed00ae08d2071c1fb0942038a02bc00519ee3be4662800319fe18f402b894c83db31f46808235000a33dc0308cff18fa077e67e90ab129a134411685c124e5070613482dc8363218c3f4885b0f9e21bc0a691e721da06a426f8ffe83230d4c066815b1d8e41f40c84187a41a14b437a4183a44e09c444e8807111505de029819303da085a0a9c2591a2902961ea83d922cd014629691ca8063089c2d491e8800300c40b081250002012420f80130b0a074c028805908ee12ec8e4846f026215c43cb8735014a19c2028c05100020124018800502c2049420f858503a605ac73e8cd9193a12cc0a980611a1a40ec7f341538002012402880051cfa32742598cd90eca06743388d0b0c7a132c42d88611c621fac40287a30aed029602c84bd07c20292082c2690b82)) (q (ReplayFast.packedGroup 6 0x320c639908918ed02c6130844509860a048dd8ffd210200a4012801f016206640cb835f0d0e37640c641cb83be37dc0e541df802231ea0e5c0090212072c00881dd84b646146e18c89108612742be926f1915072e0088c87002227940e5810904c2154c0ee8603095214840b1854f1f56387c275872703d107760028bfe839f1c440ee41cb802231ec6fb80090022042464181cf2346072a0eec25b24e1073e05b81cb98ea0fec639419f806e0dc4639410998f200460088009021233840918c970966067a0dec3d90f31042608480110aa61712084c011001233747878deb10ba42348288c9719c601840914011802200240848553023f0014030811f1a1906ce2b085710a0204bc395866105920ef2084c109001106ae254814a834300d48798cd0833f16bc8a8417b8c9a2ef2008c01100120184084c035037900460088009021205ec24c8cd1006a08e47ec417b802200140bd8ef91a1905ee0088009000a3be408fd25d1a11042668f80a9a4ba346a008c011001200d44fa826e8023002424c8ca11522346a004c0a918f200240548cd6801302a4004801102121712008c009002202a42e289e5023e017c25f92930a42419429884750a024714252902f148e3e3c79187390cea46e208fc05f097e148483292930a6211d42788e111d7a164c061817b115900460548010801302a40048cdc815302a463e80a900ae02a4004811f260e320a08fc0a90012047c64140ed81da322208fc11f0aa6321a08fce110b3a13c4252811e82df05742a4411f991217c403c87030a4215342aa858102ce322c3888c7a81c7096c97740c984b6363a054c0a900120324071800519ee01840ef8cfe81c7002405482350193038c0648d1b20224c5466540e381c60ad4084c4a51d7102a600480a9021233ec6809285198a04dc0018cf7023e33fa0a5c7330cda01b208fc4a9097e14844a684a30a6223044648cc509024c1408b8a94821308d4054c009015236f46838d1f1a3604242538d071a3608b41ba87768213445468e40a98152002408f814b13ca067c8e284bf0a8e0424130816e833f3be4096cd23025a4c4a0a5c11f13ca052a0bdc521094a15842a68fbf1c21052e77c829f097e148483285ef1df247140019051199a216c7188d8f00fe0eba08fcef91996045c9898d1a8153002405480e38166168c01990f305c502a600480e31942329c75e80a881c7047c15080e3027a3492071d05110b638c42f885211c2204542ce81671f5a096c071411f823e32842a98ca4823f0ad408f85531a51047e75e84a509e2384429084bb0aa63a64667812d1f7e00cc96091d902da32ea08ac4a509e23844874855481e71b2c23940cb8c06129c278801700520f747718524813f180c13081f48013002463c80090b8a027c0048cd6813f0024065809e80f301e426840cb81e6496c06540f38ee2032e06580f301860454338823b2646285208ac8ad097e017c8e2853313ca00f45f480f70ab615a423a85b9005e05d406c931f13f103ce065805f01864a82065c0cb1bee03cc1b0805f206a0624924860f0ce2471404d89e5022a3394387811f22b60a3c0a5823b1c02073c991836c8297062402f9249238a0a2c1478e010af20e9428181a0823f06745f1814b1632072c1e28aa501f20ca40bd852f080104560b08585083e4cec093811f1b8d03ce307867119aa1c6426880f310b216146718cad137a4852079c533263e1d1c5f181b315f1032e0798ce1022a032a0bac4a70c06098c97590411fde1de208ac05f097e129c0d29249238a279411e8be9148e3c2c13181150b35032e98f8cd500be12fc25381a5238a14cc4f2823d17d2291c785803d2492129c145828f03ca373456f802f0196036406d8dc702ea3cfc2c28413267505d61f391b9084a19d2079c4bf00be03cc7b641158a6237443bd40f3833e033e121834e813f0024008cc97027a337a004c0090022015e0028c7e8023015c00480cf01e6004402f82891b1205ac15b803d00c231d46438c770a3a0534268885b10c606c443787e906764b6c29d81ab19161c0c1f4809e81e7004402f828903263622067c0570012033c4f28011191203cc77c84bf238a12c4076823d0a6603dc1328be9148e145c8d384df0e060c5a084c4bf02124a3a079cef9191214cc72784bf238a03cc63a8c7b03f6321a079c4b10a6603dc5f4851725f103b60768c86819f015c0048011019e4a7c00840cf99123be406780ed800631da067c4bf251e0424643409f8cd60dda008c01101da027c6448c7318ee422406740ed93ca004404f8c8917fa49fc12f8fe50052007c0f081e506aa0d440b080ec819f463c63a409f813e31cc63d84b3099a216c7188c87190a1c6412d8eea813f01846444089838e43842d98f8e80d7055c20d825f06a6074c1d986b30e8218340ee401198e6025c5fb8bfb13ca01ac2588089190e033c63a851d20a2477442d886110b210ec00884391c621e8c6ca90b5013e09cc13a8175190a17c414e85a924f2088c91b40cf93ca4ab4035408997fa12ec124406b80d602242998e4f017605a446d8c75007e029e89d8c86811301ac2588c7b18ee022436e8c8681132ff429984bb0a5a03da035c06b1bee31ec0fd8c7480db180c95d406b9bee321c01fc4a709622ff463d8c750a3a053c31d84df1e4a3edc07f8fd4802f) (ReplayFast.packedGroup 6 0x36440a6800908ee016425d8e510076010c464828b1eae19c488b90f9005e0364571404380b212ec0b590ed018a445c0174015801200ec23b84bb0276016423785031ca203cc79c8eff011e04a4098867121f229a46c68a7301ae039c07083bf032a1a6c0f28a3913f63c2c1928e4f18ba1b8c1aa82ef0f4e2902008c257099a216c718801123b6347a008c0090976133443088a310b61f3c7188e510b8201640088cd10be243ac91186450c8e489c38383d10ea609a44658f0707f220840b58cab079a1a6428e80150271004600484770976133443187e910c2228c42d8e3110de016472885c1027600442f892ef0c8e167413490f907f2137c8f380359b1e32e2008c86f001200440bb8cbc8023002423b8059097611bc2818e5101e605348f384df21f24624729811102521bca004c0090022010c63e40098012010c02b40098976002425285210bbe010c64480350be201140218c730966133442d8e31014e3212004c045008631cc00484b3099a21843d1880510b638c40828c848013010c6418011001200d43078c89015201140218c8918e612cc0088009006a134442c8d9508ae3f9c28b851d02d64a8c63a40458022002414d929305260114021803502123222082c0350022002414d82570b52089c05385e9054e17bc08241098be2414442d8e31014f00440048147006901166428043808605ec15240438022002414d8045017a010c1188005006a183c11d81090ce2012431e87650eb2286c0d08653142606cc40480a6836721fc46387550e9e0bec33c85ce83430044004829b017a08ec11880350c1e042433880490eb2286c3b2863d14060f443aa88cb1c12029e0088009053600d408480490eca183c338863d047608c405382571401029e13383611052281c1cf8397072228645028a09063e4572022c0430022002414d929304d20044004803504ae0044004823101f1010e02180a71945010e61f8c43097e017c0d0801100120a6c11d8225006600d4008800904ae134442d886110ba39b43f588051c660a9c74e807104d20f0c0078043008a046c7ac90fb03ee07cc3d08aab06f21e920d0c01100120a6c06180350c1e042433888d50066089488490d51a61067e3048293087e1664454418d9e220a9a0bdc011001200d4268885d1c66216c3f5823104ae00cc29e414784ae363a09ec38703ed04be2b0812e806b001401a411f8c4a2d0a01ac11f006a31fa08fc11f000a00d4685412d985a4bc208fc061000a00d46868011001244fc0028035193a130c08f92eb0a52047c25384c3034a00d403b847f000a30b45fa411f8022001401a8cf6807f14c42514035807e00d4643403f8aa600d403b8c8300c2047c5fe8c89094e180c8c184bb0022002414d806102ea00fa08fc01118f903e690384d0806b00d469180f9027a329207cc0350022002414d823b0136348c1188c4b188e4a4c1348293025a13443388d29033a062443081ed028e2bfc402811b01f2011415583c51bc1042614d822522f100d601a80a780220b04004403580c200440048077053600d405380bd044a08ec50a867521aa32542c28a10814f12fc8e280110012018414d81750022002430184bf1f0208948e28061094e0a6c94980ff23063fbc29482690a820a9c1299041061618e433a81e51ec100d60088c9b0022002467e823100c23404258829b0aa625349498cfb0b8209a4828920910b6218442e886f100a228c3d18e330556192c32385e90bd601c41e3848b0bf21dac3a988cb10d61a7c28685368023029c82b80350022321a07ac28d09a1029e00280a700230044895801120ae00d4008829b0ae9029e0538c7e8153321c64192a518f500d601a806119124bdc01ac11f01ea00d40548061194e465484384df00c212a42a781a081eb17940544035806a004489f80b1a4ba328a01ac011096245442ce80a9053600d4129860306dd02a603080a92456347a054c499015100d6008905110c2201401a829b01861f7c82f4035806a0044258906f20a2216c3f5885d1c66137c02f84bf044a3a740389209001e044413481f31eb203d2053c0b10212004400489e5014e154c0cf8553031a12ec22291c500be448414b82891b12120486c90f700f610540b382f10365029e00881cb0012042405881dd1906111425580a702f631dc63980fd1d8215cc63a417b89760424004844500be0a246c48481129a43642b4856102f6128a053cc83014e14b488192a302d6077a0eed2ad03b9077e7608c7283bb320c0ee81df18ea14740f4814d18ed07a624d8c7283bf018425d844500be417c4568481129a11bc37b856126160bf20eec0bb2206077463b8c83029a31d20eec061191212c405d928f237605ac1a48c8320621f3c7868c748397072c00880568397002400881090162072c0ee80611df2067a0eed1650319072e084801100123be40e58061033d029e21a8c75014e32220e5c0111912002401b801109620b420ded09f113d067e63981979f8a0b5a076c5210982079c2c083a1105a19ac3ac85030a02066c30281bc816302c4084801101da0022058c005002231fc00480110162154c0c6cc892326321a076cc7b00c20632058c0b1039604240088009033e11140768061063103b607682811ffa00941fc40b1839604240088009016231ec0c6c1dd190d02c60b480b118ea)))) (q (q (q (ReplayFast.packedGroup 6 0x19600a808f00fa02cc022801104be3f941a8835524fe07940f0918f0012019405a80a918123c2c36b8399074502a684480051965023e00480b9008a0194008808f08ee01640dc8f3901e60234095408f801201140088065010f0a0c30484c12146021a046c25f06a23f92043c4c1083602e4304825f050649fc7f282d3005200942cc81e106a222d4332812b030a043c2af81d6808b00440308015008a021c68e8d2319e2333c0e2849d1a55021e0088015008a002405a808d097a39442e0808719de32642d4908d10c21e8c2f386d1093a33d2043c011002a01140048061011a11dc02c8d7f011e1c6425e8e510ba2390424980f30372019405480c90292021a064c563041a46846fa40878e32021a054ce4f02d20184572849d0e8d023e00480b51a363284676908d04b616a442d8e310c3a1c4424e8d20811b002405a807d016602340028c9d09661b72046c00519d1011600480b91eba00540088061000a341c6858ce90e32342400480b5193a12cc12d85a9091900569838011802a001400480111f8e343200ac005001200440228015011a000403e808f0c1e01dc096408d808a005430780770012004405a8e11011a16c42d980a9043201f413080cb09a2052443187e9185a33a464e8cb31d2205b419a91cd1a1d02a600880a789e2129439f81670a421552022c0a7002a004468585f11c221674977905110b638c4022802a814f005468580150022002405a85f1193a342484685a910b64bbc718825b19d201160b38521022900560048fc70023001400a80111a19005600280450022002400a80b50012000403e808f84523422039c009000201f466c8ce92002342a022c005008a00240088015016a27cc616806b898605d2022c0110012005405a8cd91a16342412b81c8802b004405980450022168c035801500e60044846800510b621bc258808e80eb049401d8179060e01d2047c0090002098430184a7185a33a403a843119661474157853b1a1e1c0c7e04075894e462c03a80cd02aa11447bd809e80e701ac00a80090002106c05c861f2556156c2b292ea80d70044039806b011e001403e8d331a6e34e43a884d0811f01f425884c910c220140358005010733646748271228501ce00a8073010600442d14083802201f400284b10c1e01dc2538ce9184e30b46158d0902a24144844885b10c22164659886f0f46365488e852d019a0714687866d25d64b3c036859d0b6244443818721044614ec4598fd51e16146c26e856f0aba2c4c5ee81730b92170c08e87a080e70044035c07d0b46015e0029089255a32ca00ac011000a343400280111a1600140088c9d0022005403e8009000202e4828885b10b23654039806b04a638c42f880051966015c46180c919d101ae8288859242a23cc10988ea80af0024000841b00ae01ac0ab835320f21c0c88683b30c2a09a42ce909b218e05ac0738f1880e7414442d807d1c62488c38c87030be212c40028009017233a412f805711c61a6465940578836097c0e94015802a01160088612802b00440028c9d21120014659852d1a1612c4266885b1c6217dc8368ce88023015c0228011002a333a02bc00908ee016425d846f0a02011409d80f3011d0056022800908ee016425d846f1ca2015c00880150ce22ef42b08b0d1a4633841138b330106083c0398f9f03462ea202bc00908ee016425d846f0a020114008813b01e6015c05480a71af902a6022801100ae12ec00480b5027611dc02c80f300ce27d40fe8cd11a5205fc13b908d24ca32f202bc057001211dc02c84bb08de14040228011027603cc0478d1c814f129c07f8bf480af002423b8059097611bc2808045002204ec0798057199e023e25381a517e9015e02284b10022002423b8059097611bc28080b5027603cc266808f148e32948448056811f216c437800908ee016425d8efb21f2129c26f91e700af32ec88b8216808b0024021c47700b2000405c8db0806b11dc0f29117091e3c9a008c0111a3e004400484bb1ca2010c6538cd1001201642dc80092112085c65e4011802212c42f8800908ee016425d8e510b8204ec079905110c2228c323826900ae094c12d8035008a33b202bd05110b638c48ed40459df643e424a824b049a079410f40118022094c25885f1001212ec72885c10276414443088a30c8e09a4022803588ee016425d846f1ca2164402b80352265015e22a80ff064d01162e085f10962414443088a30c8e09a400484771df600d624a85b90495004625885f1001212ec72885c120a2218445186450c8e0f44134885b1c620114008847721d64bbc911859d0e32455477d88d1092a1eac01a8cc319a60be420e825f25ae251434c8caa806b12c42f88009097639442e0905110c2228c323885b1c62488c23b92ef0b3a43e426f871910de01148f3800908ee3bec24a85f1006a09a42f892d71b1e33ba022c00908ee016425d846f0a0604ec02180110c1e03cc01d80bf1e723bfc0479051025219c47218efb21f22164479849301c248542b18cac8087002405a8011008612c46714043801202d4008804319ba17c400484771892170405a805920a22184451864704d23c1c1fc816b19823b4c6564043801202d4671801184ae002414d860f002a02fc00884b1090e12146688d1f02ee002423b829b0c1e00ec65e814d0642) (ReplayFast.packedGroup 6 0x351a058c0051ac1023e0028d52810700146ba407d800a341203cc00519f101de0028cda80e70014689406f800a30d202bc005193d01462198a6a809700146888013800a33240028c9f0026336c00087bb1901004e0028c9f1a26004c64080411b4e36fc68287b1107a154c75e8d151b8633e2009c005186a082a005c6d1045a16a403787b70bd900260028d131a2a395464f4005801601840028d2523ee01f4002c009000a015c8284011a38a30b2004c009000a004c05840098bca002a002c04b053601cc0288005002233ec67e84d119ee089c42d886110de1f3c402913519ce002c30180130022326c1318305210200240298c250c1e01dc0308187196214740a691e709be00e403c85b90746050493b4079849e3d2c01740518012000403c404b809601440ac404b8096014602880090026497498d4051801202d400980111935004e0098051257e002c0308d2480a301f4009c0830762004c0288083009609c4259801119f642242648cfd19622164113852d1b2a03e405983648107002c2a9807300a2004c00284b30016132c16b88610b3a201438e808280a3002c047806100a247dc69240b3801602cc408408f80a20ec4028800b24ba00142a98d0880fb004400580611a010146009801119fa0144681807319f642240e28cb1255a339a039c07d00e501460088009001601cc02c8c25096601840478cfb2112132465888591b2a085c2dc800900b2085c296800b0cda0674259860f00ee0984836819503c2050421182690486028c0b58050816705ac0e0909a811f06ac005405790b620f401b808e8027015c259801301660ff402b801300f102ce03e8056802712cc03e8013006e131c42d883d011f3d1c22484e51a35004e03e80090022004c04780b319cd023e00480110016004c2598cfb0172016425d83e10c1e01dc1308039024a023c6fb8f63060208cc65881ff06360abc207827f1a0619b416c407d8aa6002a02bc07d0016018400880730966026c02b920b1ed2346a005c009019228dc0058ca5032e0326005801119fd024e30288950a99023e0088093001101e60088cc48097004466b400b801601e4025408788e2083c6d0404b8016004466b90ab04ae4bbc0258d00803f0a1c18784628017007c0058fc505fe021c11f908c810f002407a931a803f0044004801f001633ec05a8c9b198a4234844885b196214b40088cfb2156186c8368ce6803f007c00480b900223f142198a5308f2016425d83e1011e002400880b9003e3f14219800b0192021c24e8747256229b2064c0c919da12740e78d20819333b416d8d1e810f002405a822e81030a6c0408086803f002c00f80b380220024612808f8536020401c8064803f004467d808f003e216a047c009016a00448468c9a803f0044673886f0e5a37dc658400b803e002c03cc1231f8a0b5c82b8c968017002c00f804b89a2218440287a3002233f466b82572156089c15385e904d217043be401f8016007c7e2800905ae47dc98d401f801202d4260801100e601648558cfd09a2218442e87a310a61824141849d0166340c93f825f0da200a400f81e51fca17b42f385130b82044433281670d724b1c6af400b8016023c00886710096340466b90ab095d012e00892c309d1002e008800900ce032c00480b513ea03240479193000a17c40088c23183e331464d90ab19fa414442d886110b2217403c87a31b2a214c8d98223223a32c4813816d001e012c00580a30dd2147c13a82cd1036170c43481d10cfa13fc350850e8193002400880670192032e680918103f903268c980112156038c67340b38022326c8558ce71a06096c2598490811f0024008801300ae016425d83e1041501ce008859e80af00240088013000a30b4105404584b649ba00ac5010e4a10643cb87950ac201ca008c005011e00442608057001201140008061002a342c23b8e511a4617046708ccf044e134442d886110de20143d191350bd233c42ce90f92206137c8f38cba811f001402b801100c20024685858d1a39005602b8015002218f4047820280e741a4464405780120114000801100ae12f472885c101660324030813b0b1a035c065805908ee35fc07981b900764794281831b09a2216c430886f1c62201490f807319de095c881812905e232e48e481b1043a0632039c0090022015c0228001097a39442e080c901ae01cc26840d7827e3332065c13f1a350326004801100ae02cc0228cdf0b52000466080610276163466e84bd1ca2170402c84771afe13e407981b909a2216c430885d10c6186c3d188530fd233542f4821d240647240b581110a2206a426f814923ca1b5a059c08f00ad01ce42d88611c6220143d18005002a004431e82570b52089c0a38e6d054e17a42f983ed00e502a62628193076a405a02bc009008a000402b807d000a005400882570c7a342426885a9044e216c4308e6d1c6220143d183ed1b1e0a9c2f485f300e7081c85f85ce80af01142e240158152005406480110c1239a402b80b2802b00142598045002201840398015016503260048045000201f4054c09b011f00440048045000202fc1d340658172106c9558161024a062c10d8f62808b0114008825f1fca0d448c780610012019425e8e510ba23c9c249805908ee35fc00a808f016a12f424e85030b12066c5de86510af5)) (q (ReplayFast.packedGroup 6 0x484c034c08700ca01e4004809b002602fc034863d020a10f403988c500f9025e0b691e71fa23f9a043c06500f2026c025800900d2041401e809b002602fc04b80a100b211dc77f84bb010d028605984b901421ef43df87c110963a9c05140b3829a03d2051c7cf10de03d40b691e721da3eec006846500f9028645f80b31fcd025e04d8009002602fc04b92ad0259025e31e867106c2060c2d240698012004c064811700d20196004807680ab097c316400980aa0024009809b00ca012a02ac0090972026c025816f022e1f4c07a8055094e180c0398da7230601f2032c079200603e202ac009013601940848033023a043c04d804b022e010425c87d311ae4b0407a87b10f5e1ed40b5817302e214b44378d951d4e37d495180a1029204b41398eb5221e186c1ae83f109ce13842d08fd2809b41b409640098012041431e809b00ca012c22280a300e600dc27284491076211c893807d00b200e407e80f5056616e4066806f0536114c0f0804d0212098402a812d20da056c948907d01be04047ed405584c200e402c82b303c200dc2728073089221046e285ad00de0a6c229844502a21b9487280f30e0619b40ca8633018e04a4078404d9d1e025c308812c801305ec08280790012129c037829b13ca0154004860304c20564253809b00ca01cc29980130c7a01f42ed91270b8e2124426886f0f46054c02681c70b1204e413c404d8c06098425386350b3a18dc381806f0536279482092eb00e604b40a8853f0b8e3b7c5ee85070aba2f52004c073021216a42f8809b00ca00e425c863d001201f423b8059006a13bc01784bb069e031472880f50b82053428e832302da04cc09687d51dce1a3a004c10900e6026c026849f00123e94129825b04d21474096929101e905ee04d804a8027067404d801282df026c03240158d920052018c2570061057e1be860a81a33754068415983c23e720aac3030509050603c8f1b0209025e21a84b9012e17c40af40ff8e1e0aa42d4915b17d903562d984f522dd01d63878a7322b629d2032c01301f1015607f8c00804f11fc0a0401780720152009c0130002056403b40138096004c0328017004e01d4082809f80f22a440394089894e022203ac4a7007a0994082812b00de180c7a181c700e61b6409c822d00ea00f413286031e86129c11e80ff1faa1a5c7bc863903ca45ac49e82b9164a2d040f88b1e80eb01cc03e8eed0b3a05ba013c04b0972025c08485f1004e01e421a84e50b5e101c28e814a804f04240258013002e01940828041004e01cc2d492791872225a013c06f04be058420d812b0e061c3c8e383b901e60d541a88585004e01f4036d11500e5009e17882f504be00f40b0841b047a3ebc34b8e6503ca03547ce802700c5005e0328105002e01e46fb8f0f10823714272814701ea147429c401780ea0194253812b00de01b40aa80cd002e3dec2768fd5013d01b609684a700da01cc095806f028e05ec0bc807c82f700f4230912708fe21249a1886f09be14fa036c7030e2601b433680f282f3129c11e84bb01fe3f5404f8be880eb04246fb812d04b61c640a380f50a3a14ec43a857d24450196095806f0072019403a415fa1ae11320a5cdf701e901d60a5807500f2139401b8125007201cc224883b108e449c03e8059060205e40a380f50a3a01e427280371fed01d609680b9024a00e4095806f0c7a3ce4253807d00e6449c2e3884d0f4601d4130817b01e64b4c09c871302be2dbc5ba842d0ba905ee13080b9084e161433681d7079600947b1414b825a04242f8871904b6052c91d807882bf1b447a0415380e6171c33681391dbe3d042f5826103de2dbc4538b4e829702e4084814b1eba01f20a5c0730b5201340b78fa5185204e428e825b084e03d409685850301050609f8f7281a3229c8b980ee81931eec0644069806601041128068816705b4059404b8096035a063c141063502ee175919c801700cc005404b8146012a053c16b02da39fc07a40a380e6029c03c80bb014601dc1ed921300fa154c08440bb80e6067405d81050902045c11689e91bfa282a051c0a700f200dc03985ad086a015c25c8097025601bc08e810f029604242f88dc31e76210c41d825304b615f43d18d95108e205409686150446447489387030dd201f4068805901ea05b4813851f0146081413a803902a61e8407981390e163d042e180c68297029c03c805700e616b40a5855300f9052e2548073224e21343d1814b02723b7a0a9c167083a16041dc83bd0aa20d5417a80db09d639ea068c35302be3964293906b07760ee41ec827d01a24942053c07300ae067431e80a7017e01dc462807d02a605663dd810482a710f42c640a780e6015c0ac8153014e01cc0ac80570972163403e9127009a002442782690a4e1f1481380f482a704b40a984a5029601cc09c8e111f8e167403e816f9dbe411c893415980ae12e40ce81050066045c6d38f3500fa05b40b780f482a701cc084858d0b52096c712807c800b00140a94157800a0fba0a3c00505c904fe00281a6827700141364139800a07aa098c00518c904b60028cea82570014618411d800a30ba08ac0051a2d043e0028c328213001468a4105800a320207cc005199103d60028cb481e7001468c40e3800a31c206bc0051a21032e0028d6e819300146a540b3800a) (ReplayFast.packedGroup 6 0x3a72018c10904ae062401887ff1c623eb4021c5a900e500c63ef88c8801f002c0078001020a01dc112806f02560454131908100e608ec018807d08fe176c88f4031897e05d2007c001020a1e3407a851d00f23c3c42287b910861fbc40282632102058403b82250066183c1b0819d071a36ac038800f00fa046c01880f3267a1c0c386929304d20aac1f488370eda0ee49238fdd05e2229c11b8b4880631cd488082ed03f216b4039400b801604b4084811501ae01dc91388991b8a37dc39680f4801b048c03c400b822a035c005812d0002041403b803304aa08940068079094e01f4039823b08fe3bb42e38b1b2222047a006c4e51bee03d40a38bf88017035c0008105025a002c018814701ea12fc9758517094e01dc09682550086089443a886d10e220146c88e33054e003474e4043844a095429c853b09be3a8c2ce804110021f4415382ad04d20da497a88c8808308940198e330fda04f2005c07902963c3c42187ef100a01dc112825500660004005929304d20e34151800f06f500c625f805f000205f417080cf06990036134800d1fc62322016c0d51c223b5c2d8847f1d2212fc975402982c6384476b847f097e3daa013c2590559007e1f987190061005e2b3837280270fcc38c838a8013004c0308008801714740a782948013042400b80270016026c03380bd260e035c00480f30272012403a40098136019c05e80090b0a007c23f8a50803f01cc03b930701ae0104014801f025900a6004858500ee01cc095806f0136019c05e841f02c207640ea8111024e05ac6b588ab0f5e174c6ca809d04d2182421f400b804e019c00b8009005a002c23f80d7093a03cc09c870f007a00a43a38bcf22e6373c22e402981ae03cc387813900e605840688bcf179a182414180550b52385c5e3400b805a009c020801700120a6c4f2806f00e6035c24e80f31bee03d411e803d0c120a0c2d4800b06460444096805524fe058422040278012026c01480430002009a021c02d00520024082807301ae37dc07a8081080604b2016d307002d00a600b80090086041200bc09f020a00b403981090956035c004800100f204ac03782c71076211c3048283005201f423c8557002e170426084d2805318240928039000202e402c8ef1196e0874022802903b6037c7f5816104b604b2022c2830c123b14739868f05860ea2016c1050012000405c810900f204940b192cd01e601cc00080b90b4e1b440688050803f16a474e8d9b1e5d002607c801300c2004c0848045003e00b4096800901ae041400c8fa30fc5011600f8009005a035c02280b301ea05b40828041022e08940d487e722150116304906d0926162a016c01f008a002414d809b017e00b406b83a700fa03d425b80b302da147476c83470f7a1efc42580a2808b007c9568045021204b400283f30536026c05f871904ce288451187891451011600480d6805b002406b802d00f203f407a402d86320026983801f0536026c01680c10116002423d806901e60ffc521896108f60a6c04d80c1010e029c4fe4009803e00b414d809b0182022c0048045014e01244ff4045803e00b414d809b0182022c0048e2b1c2a0192004c09b0a4213040f3829b018200243b28581074220b43ac85030a02066c18483e307b20f7c022804b0cc9022e04d801f053600b4060808b01e60ffc8d9812d085e0014766408b8b021204528402da60e04240168079014e01f45598fec810f03cc1ff829b013602fc004816b0336021c1df83e307b20f7c3b08113023228ac51d8a4f04d60b7c37886bf0f8e1e2a034c3a1105a042c034408781e60ffc0d687e11b2a3fb403e40698536160407d882d2162066c1f183df1d3d019614d804901e60ffc524402d805a007a025c469147a295c0328a42808b148426084950c0e024a016c4c100b20f8414d809b017e00e400480450116012c0348ddf005901a61d0850300d1012e290815d019a39fc2b180eb0412063c20540458536026c05f800902420114025806981361d942c0882d0eb2066c53383d907be291451f806587e620a2025cdd5005901160948121098201641f08521007205740668e7f0ac6085c356831b0422174c91881e3087e1404097402d8536012409c8a72803f01dc00980650212007c0258104803f00b4032845301361304290810900de111403985a7003e19ac07981390866370c421857d008a04b414186090d1e02342ef81e102ce1b5c068854317b1007e0398109010e007c079813900d2073c0964069888a059c034401f89820e84416810b03360f3c00f849501d9021e0398109088a057424e813900d303442198ddc80cb00b498380788097010405d402d80ee035c08480730b52002408a802d0cd603cc09c870f009604b41fb861b11a5012e956825f1fca03d41a492db0fae04d2016c009022a127403980f30272162407f8dcf17c1004e08a800982de026c025800900ca01a427280970a66021c222814100de04ac07a8039019a056c83e8037005a01f402c821702b6033483682dd1fb6078406240098012019403484e5012e03d2004c06500d2139413884450012004c31e809b017e0504037812b025a00e41f98151014228b45188a2b13e20384052878f13ce10a4519833d0a163ecc045810d145d031608080de814303340ca8299062a0852043c10900ca))) (q (q (ReplayFast.packedGroup 6 0x176419985890db203cc5df8072804746bc01a401f806a0fe41448030803708c46b587b3004d003601a802f0046003473e84c3003e00942908e4520ca129437d87630622398c00d805f1ada11fc22c401f801a00c40178e4500f200dc00f8038806f00bc011800d00be3be473181230ec612a401b401f8046003426180b71fe63c4c00f40398bca048a017c00d101e00c2011c12b0312161485c800d098600bc01885212292010c011803902c64cea01cc103067239c2011c043098606240068031250a00e42f1802b04ce048c096852122921614744803b1b16492c0119249048e419403c403b806200ec1154043898606240068031250a00e42f1802b04ce04b429091490b0a3a2401790b9084a1dfc3c181b71ce23fcc2818103038602542028d8b1dfa0daa01dc157015a06fc15f854b080900e60c4800d006200bc0b28737083e42cc8a980e723360ef41db8241119100ae01582bc805f16140c49043004b00c4006c00d1cb6016c02e80250036008c8088189098600bc24984a709b61c8c454829104ce0c4c738402f8986177c73e84a1001a396c02e805f20223bb47058293087d003603090110019007e3b18199005d000600f8000806f130c0d2402f87ca02ba00fc0b50069007688b847118a22cba004c04706b5001e082801f005e041401a920302d600240308a3700f213c400e812d0212035c05a807709be440c07a80b300e6479c11385a910ea21b443b857d100a1fbc6c887e90c3a0ab40038f0d03520f040a1401f806a014c01c801f001100be01a805300720024017801f806213c40378079003e28da017c035016a018403b82570211007e0308031095213ac27985bd005d007601b81050062067402185890eb200d4025801d0f0e20e200ec061006a02d41b08267003a007c029819d146e01e401d800909ea05dc0b4815f1572039c86f8f9301b60fcc55f8091239202ac05884511559012e3ac87911071010e018803500c202d40bb8361033a393c00e826702d22aea01bc105006a014c00484f1007213cc27580790b7a28dc254806f005f3e3c1ab4021898a0a040aa8ef71b4602bc01281bc803f054406b401d84aa01da00cc5e50039005600488c920be030c0dd9254801718246024009806a00240308a37002900260048035002a28dc2f2800a802b01e40048019001600dc01d8035016a000402980f90096116422e8493009a02cc017803b0096117401a80b500ee0184084825700a6000407c80730b52089c8eb80f3003e04b4304912924060a4c4f991e50eb210fc2c8802101d2005403d4021806a02d43048293087e014c01d804b08ba01dc03982270042010c05580d3155101360308109006a02d403b800101f201cc00f804c809700d40298f9708ee0214021c061021200d405a8077000203e4039801f025a1824149843f033e16640318e73073a03ba01bc01901ad00be01d8dff0d5216fc0484021806a02d419f843e803300d40298019098606647c240198076129422c90c9006a02d40008053003200bc3b2842f027601248678bab175e008487e80850a1a2a4a010c035016a00043b2842f02762eb401a80b500021d942178567098614845d985bb0d5e00843a1402f81e612948648035098614842c08f2320ca15342c9872f0b6d006600c802f006a129401b90c913e6130c29084a30b26010c2b091b501c63ddc3954043a19200d429084a50986128c2c9854d0e7e3efa01bc737244100be01d8765219e00d405a87650092000409c80f9006e2f845d78bd30ac207345eb85091545006601d84a5226600d402984c30a423c1c2518019020e091401740198986148425190430afe160432d80190ec500de03b83ff01e500d600480568067045424e80f280630024005401d8012018400540198a561bec251400b80ae001606b8005250a002c009c0f90212000c08a400ba50a003c974800a801f045409b807c80174a1414d89e5016a130c07c811500de041407a80b3022e04dc28e807d1ff601e425380f717d208f4005800f011204e49698aed01c22a7a007c06f053627940bc400b85362794973855b092e4102002c0d700ee002c08a8019000a004c07c800f0262014c00e821703c201bc0c8401d821202cc07a82570a3a026400e807d086e12d40218816803b014c25f84771ca219c403980350b52089c00e8af323122ac200ec039005e037406c801d2312117200cc00501f2440c08a80b30186003c084810501ea045c12b8033044a026428e801900fa03944414019915a417c0b582690352391c1534013801a003e03b800501f2003c009806f0072014c2de806a802701e4037803900a616f41319081032200dc07a80b30289003e07c8005001e04540828117002601f479e8072802749b425f91c502e9003e0828079022e3c3c42287b90061001603b800f025a03e40a88109022a001491388991d563714009872d06924b7c07a400f80ee04b407c81510032012c03c811500e60fcc007807d0b8e095411382ad0ffa2004401884710aa3a9c7c885eb0a1606ba025c01901f204b40a880371ff214740bb80f4803303e409681050032045c3f28e33006335ac039400f8d5a471425f92eb0a563002005c0d70016003c025803100ed012e0008104806304548d48030808b00f403c4031821203d404c851d006201f40238e570f5e) (ReplayFast.packedGroup 4 0x660068020800700d4008802d09e200647a98023004a000c01081b5059d006e08b801a806b004c00680f9000e019c0108461044a005c02740158e9600ac0654011802200d2001c03500060052014c029006900b601680348067000c09f402f85d200d2015c0350006048a013cf970069009646480348047417c01a40218006030a00fc003009100660018266802f000c11d4013800601da007c4bf0069002e02f80348013000c0154005890200d425f90d91892417c4568569007d000e03980350032000c0098115021202d408291151df201f2001c035202203e401a8009016a04140018073001601f433580f30032042400280f51f4e1ec4304886f25b639a406b4009806a02d40828073001601f41168019021216a40048078801700d405a8105000601cc1168019021216a433582b701f201cc09c81170bda1edc0384003806a000c00b800f098a002a00bc035000601f405a81050032042400280b7004201b408a400b806a0a240028dcb1d3616640054003806a007c05b80f9000602d408281170032004c14488c90272005c5f08dd51539000e01a801f016e03e400c810900061d940194019803200d2007c00f0069007e77b8034800b00d405a8023003e017c23f80350046007c02d805f001a14b400280a90a0a1a44341828900ba)) (q (ReplayFast.packedGroup 3 0xc0418231033a019c010847d002e282a001c001033a001c0338021000612a40028035002200f4017802c800700040038035002200ac03c8073000604b41f9801b0211000e01e802f00fd00060048003001e0004113808e801f00240198002801300d403e4003806a004400180f90002003c50784a509e200a400480172166007c96981391689003e00180f90002094c005800f090201cc03c802b00c216b400b801c800700640828017000600f42408b1b00e600f400a80450b5a2cbc3128b328033000407c400380ce005c001859d1c220062001c067002e00bc02088010006006624080191415000e00b80031402) (ReplayFast.packedGroup 1 0x1a00d403e800b000203e400380670042009c0184001802600040038067000636f40008007006a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27709 : (runProg 6 (evenMask 217) (s27709,get4 s27709 0) p27709).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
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
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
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
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1081 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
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
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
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
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2556 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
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
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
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
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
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
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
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
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 41, 50] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 42, 50] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 63] [24] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  intro h6 h8 h18 h36 h38 h44 h48 h56 h70 h74 h82 h85 h104 h108 h111 h116
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u47 := (R u111 Z2382 111)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s27709 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3547,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u27 Z941 27),(R Z4784 u8 8),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1627,(R Z5998 u104 104),Z1627,Z1627⟩,(R u101 Z2734 101)⟩,⟨⟨Z183,Z3786,Z183,Z183⟩,⟨(R u85 Z1177 85),Z4947,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R (R (R Z1870 u104 104) u108 108) u116 116),(R (R (R Z6723 u6 6) u70 70) u104 104),(R (R (R Z1870 u104 104) u108 108) u116 116),(R (R (R Z1870 u104 104) u108 108) u116 116)⟩,(R u121 Z2932 121)⟩,⟨⟨(R u91 Z544 91),Z4080,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1379 91),(R Z5228 u48 48),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u111 Z2207 111),(R (R Z6999 u6 6) u70 70),(R u111 Z2207 111),(R u111 Z2207 111)⟩,(R u121 Z3150 121)⟩,⟨⟨(R u111 Z754 111),Z4508,(R u111 Z754 111),(R u111 Z754 111)⟩,⟨Z1516,Z5587,Z1516,Z1516⟩,(R u111 Z2464 111),Z3298⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3591,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z999,(R Z4802 u8 8),Z999,Z999⟩,⟨Z1649,(R (R Z6062 u6 6) u70 70),Z1649,Z1649⟩,Z2784⟩,⟨⟨(R Z323 u8 8),Z3823,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1212,(R Z5040 u48 48),Z1212,Z1212⟩,⟨(R u101 Z1901 101),(R (R Z6895 u6 6) u70 70),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u57 Z2952 57)⟩,⟨⟨(R u74 Z593 74),Z4184,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u27 Z1396 27),Z5328,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u111 (R u101 Z2304 101) 111),(R (R Z7026 u6 6) u70 70),(R u111 (R u101 Z2304 101) 111),(R u111 (R u101 Z2304 101) 111)⟩,Z3186⟩,⟨⟨Z780,(R Z4572 u36 36),Z780,Z780⟩,⟨Z1536,(R Z5691 u48 48),Z1536,Z1536⟩,(R u18 Z2548 18),Z3319⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3637,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u85 Z1070 85),(R (R Z4845 u8 8) u56 56),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R (R Z6086 u6 6) u70 70) u116 116),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,Z2821⟩,⟨⟨(R Z404 u104 104),Z3875,(R Z404 u104 104),(R Z404 u104 104)⟩,⟨Z1239,Z5100,Z1239,Z1239⟩,⟨(R u111 (R u101 Z1998 101) 111),(R (R Z6934 u6 6) u70 70),(R u111 (R u101 Z1998 101) 111),(R u111 (R u101 Z1998 101) 111)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R Z666 u69 69),Z4312,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1427 91),Z5405,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2365,(R Z7150 u104 104),Z2365,Z2365⟩,Z3205⟩,⟨⟨Z816,(R Z4664 u48 48),Z816,Z816⟩,⟨(R u27 Z1554 27),(R (R Z5773 u36 36) u48 48),(R u27 Z1554 27),(R u27 Z1554 27)⟩,Z2594,Z3386⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3694,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u85 Z1125 85),(R (R Z4884 u8 8) u48 48),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨Z1765,(R Z6318 u104 104),Z1765,Z1765⟩,Z2856⟩,⟨⟨(R u74 Z498 74),(R Z3988 u8 8),(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5146,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u44 Z2118 44),(R (R Z6979 u6 6) u70 70),(R u44 Z2118 44),(R u44 Z2118 44)⟩,(R (R Z3103 u108 108) u116 116)⟩,⟨⟨(R u74 Z709 74),Z4412,(R u74 Z709 74),(R u74 Z709 74)⟩,⟨Z1500,(R Z5474 u48 48),Z1500,Z1500⟩,⟨(R u111 Z2415 111),(R (R Z7663 u104 104) u116 116),(R u111 Z2415 111),(R u111 Z2415 111)⟩,(R u111 Z3257 111)⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4728,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u91 Z1592 91),(R (R Z5847 u48 48) u56 56),(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2651,Z3469⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3563,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u91 Z964 91),(R Z4788 u8 8),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1631,(R (R Z6032 u6 6) u70 70),Z1631,Z1631⟩,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z187,Z3793,Z187,Z187⟩,⟨Z1184,Z4979,Z1184,Z1184⟩,⟨(R u37 Z1881 37),(R (R Z6729 u6 6) u70 70),(R u37 Z1881 37),(R u37 Z1881 37)⟩,(R u121 Z2938 121)⟩,⟨⟨(R u91 Z555 91),(R Z4108 u56 56),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1383 91),Z5255,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u44 Z2227 44),(R (R (R Z7005 u6 6) u70 70) u116 116),(R u44 Z2227 44),(R u44 Z2227 44)⟩,Z3168⟩,⟨⟨(R u111 Z759 111),(R Z4528 u48 48),(R u111 Z759 111),(R u111 Z759 111)⟩,⟨Z1520,Z5596,Z1520,Z1520⟩,(R (R Z2487 u104 104) u108 108),Z3306⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3596,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u18 Z1003 18),(R Z4811 u8 8),(R u18 Z1003 18),(R u18 Z1003 18)⟩,⟨Z1653,(R (R Z6066 u6 6) u70 70),Z1653,Z1653⟩,Z2795⟩,⟨⟨(R Z347 u69 69),Z3835,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R (R Z1225 u8 8) u56 56),(R Z5078 u36 36),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u101 Z1939 101),(R (R Z6900 u6 6) u70 70),(R u101 Z1939 101),(R u101 Z1939 101)⟩,(R u121 Z2974 121)⟩,⟨⟨(R u74 Z605 74),(R Z4239 u56 56),(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u27 Z1400 27),Z5358,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u111 (R u101 Z2313 101) 111),(R (R Z7034 u6 6) u70 70),(R u111 (R u101 Z2313 101) 111),(R u111 (R u101 Z2313 101) 111)⟩,Z3193⟩,⟨⟨(R (R Z799 u8 8) u48 48),(R Z4588 u36 36),(R (R Z799 u8 8) u48 48),(R (R Z799 u8 8) u48 48)⟩,⟨Z1542,(R (R Z5713 u36 36) u56 56),Z1542,Z1542⟩,(R u18 Z2554 18),Z3337⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3644,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u85 (R Z1089 u69 69) 85),(R (R Z4855 u8 8) u56 56),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R Z6090 u6 6) u70 70),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,(R Z2830 u56 56)⟩,⟨⟨(R Z429 u10 10),Z3881,(R Z429 u10 10),(R Z429 u10 10)⟩,⟨Z1243,(R Z5120 u48 48),Z1243,Z1243⟩,⟨(R (R (R (R Z2033 u8 8) u36 36) u38 38) u48 48),(R (R (R Z6938 u6 6) u70 70) u104 104),(R (R (R (R Z2033 u8 8) u36 36) u38 38) u48 48),(R (R (R (R Z2033 u8 8) u36 36) u38 38) u48 48)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z671,(R Z4332 u36 36),Z671,Z671⟩,⟨Z1447,Z5416,Z1447,Z1447⟩,⟨Z2371,Z7424,Z2371,Z2371⟩,Z3209⟩,⟨⟨Z820,(R Z4680 u56 56),Z820,Z820⟩,⟨(R u27 Z1564 27),(R (R Z5779 u36 36) u56 56),(R u27 Z1564 27),(R u27 Z1564 27)⟩,Z2601,Z3432⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3724,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1148,(R (R Z4890 u8 8) u56 56),Z1148,Z1148⟩,⟨Z1799,Z6564,Z1799,Z1799⟩,Z2889⟩,⟨⟨(R u74 Z504 74),(R (R Z4012 u8 8) u36 36),(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5173 u48 48),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2148,(R (R Z6983 u6 6) u70 70),Z2148,Z2148⟩,(R u57 Z3111 57)⟩,⟨⟨(R Z721 u70 70),(R Z4444 u48 48),(R Z721 u70 70),(R Z721 u70 70)⟩,⟨Z1504,Z5494,Z1504,Z1504⟩,⟨(R u111 Z2421 111),Z7695,(R u111 Z2421 111),(R u111 Z2421 111)⟩,Z3268⟩,⟨⟨(R u18 Z892 18),(R (R Z4741 u8 8) u36 36),(R u18 Z892 18),(R u18 Z892 18)⟩,⟨Z1606,(R Z5853 u56 56),Z1606,Z1606⟩,(R (R Z2670 u36 36) u56 56),Z3475⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3569,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u91 Z973 91),(R (R Z4792 u8 8) u48 48),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1641,(R (R Z6043 u6 6) u70 70),Z1641,Z1641⟩,Z2758⟩,⟨⟨Z191,Z3805,Z191,Z191⟩,⟨(R u85 Z1189 85),Z4999,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u101 Z1890 101),(R (R Z6859 u104 104) u116 116),(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R u121 Z2942 121)⟩,⟨⟨Z565,Z4144,Z565,Z565⟩,⟨(R u91 Z1388 91),(R Z5293 u48 48),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R (R u44 (R Z2245 u36 36) 44) u48 48),(R (R (R Z7010 u6 6) u70 70) u104 104),(R (R u44 (R Z2245 u36 36) 44) u48 48),(R (R u44 (R Z2245 u36 36) 44) u48 48)⟩,Z3173⟩,⟨⟨Z764,(R Z4540 u56 56),Z764,Z764⟩,⟨Z1528,(R Z5648 u56 56),Z1528,Z1528⟩,(R u121 Z2516 121),Z3310⟩⟩,⟨⟨⟨Z35,Z3615,Z35,Z35⟩,⟨Z1008,(R (R Z4819 u8 8) u48 48),Z1008,Z1008⟩,⟨Z1657,(R (R (R Z6070 u6 6) u70 70) u104 104),Z1657,Z1657⟩,Z2800⟩,⟨⟨(R Z352 u69 69),Z3858,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1230,(R Z5084 u56 56),Z1230,Z1230⟩,⟨(R u37 Z1961 37),(R (R Z6922 u6 6) u70 70),(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u121 Z2978 121)⟩,⟨⟨Z622,Z4272,Z622,Z622⟩,⟨(R u27 Z1404 27),(R Z5377 u36 36),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u101 Z2322 101),(R Z7078 u116 116),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3197⟩,⟨⟨Z805,(R Z4624 u48 48),Z805,Z805⟩,⟨Z1546,(R Z5748 u56 56),Z1546,Z1546⟩,Z2573,Z3352⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3661,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u85 (R Z1094 u69 69) 85),(R (R (R Z4861 u8 8) u36 36) u48 48),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨Z1752,(R (R Z6094 u6 6) u70 70),Z1752,Z1752⟩,Z2837⟩,⟨⟨(R u65 Z443 65),Z3886,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1247,Z5127,Z1247,Z1247⟩,⟨(R (R (R (R (R Z2037 u8 8) u36 36) u38 38) u48 48) u56 56),(R (R Z6944 u6 6) u70 70),(R (R (R (R (R Z2037 u8 8) u36 36) u38 38) u48 48) u56 56),(R (R (R (R (R Z2037 u8 8) u36 36) u38 38) u48 48) u56 56)⟩,(R u44 Z3069 44)⟩,⟨⟨Z687,(R Z4356 u56 56),Z687,Z687⟩,⟨(R u85 Z1475 85),(R Z5439 u56 56),(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2378,Z7450,Z2378,Z2378⟩,Z3233⟩,⟨⟨Z824,(R Z4696 u56 56),Z824,Z824⟩,⟨(R u27 Z1571 27),(R Z5807 u56 56),(R u27 Z1571 27),(R u27 Z1571 27)⟩,Z2632,Z3445⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3745,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨Z1158,(R Z4895 u8 8),Z1158,Z1158⟩,⟨Z1814,(R Z6628 u104 104),Z1814,Z1814⟩,(R (R Z2908 u104 104) u116 116)⟩,⟨⟨(R u74 Z509 74),(R Z4032 u8 8),(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R u74 Z1345 74),Z5178,(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R u74 Z2161 74),(R (R Z6989 u6 6) u70 70),(R u74 Z2161 74),(R u74 Z2161 74)⟩,(R u57 Z3118 57)⟩,⟨⟨Z729,Z4460,Z729,Z729⟩,⟨Z1508,(R Z5503 u56 56),Z1508,Z1508⟩,⟨(R u111 Z2427 111),(R Z7755 u116 116),(R u111 Z2427 111),(R u111 Z2427 111)⟩,(R (R Z3288 u48 48) u56 56)⟩,⟨⟨(R u18 Z901 18),(R Z4754 u8 8),(R u18 Z901 18),(R u18 Z901 18)⟩,⟨Z1618,(R Z5869 u56 56),Z1618,Z1618⟩,(R u37 Z2703 37),Z3527⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3578,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u91 Z982 91),(R Z4797 u8 8),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1645,(R (R Z6055 u6 6) u70 70),Z1645,Z1645⟩,(R (R Z2777 u38 38) u56 56)⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3814,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1199,(R (R Z5017 u36 36) u56 56),Z1199,Z1199⟩,⟨(R u101 Z1895 101),(R (R Z6890 u6 6) u70 70),(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u44 Z584 44),Z4160,(R u44 Z584 44),(R u44 Z584 44)⟩,⟨(R u91 Z1392 91),(R Z5308 u56 56),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u37 Z2281 37),(R (R (R Z7015 u6 6) u70 70) u104 104),(R u37 Z2281 37),(R u37 Z2281 37)⟩,Z3178⟩,⟨⟨(R u111 Z770 111),(R Z4556 u36 36),(R u111 Z770 111),(R u111 Z770 111)⟩,⟨Z1532,(R (R Z5665 u36 36) u48 48),Z1532,Z1532⟩,(R u121 Z2529 121),Z3314⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3620,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R (R Z1037 u82 82) u116 116),(R (R Z4834 u8 8) u56 56),(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R Z6078 u6 6) u70 70),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,Z2804⟩,⟨⟨Z396,Z3866,Z396,Z396⟩,⟨Z1234,Z5091,Z1234,Z1234⟩,⟨(R u37 Z1974 37),(R (R (R Z6928 u6 6) u70 70) u116 116),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u121 Z2982 121)⟩,⟨⟨Z644,Z4296,Z644,Z644⟩,⟨(R u91 Z1423 91),(R Z5398 u48 48),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R (R Z2351 u38 38) u48 48),(R Z7141 u116 116),(R (R Z2351 u38 38) u48 48),(R (R Z2351 u38 38) u48 48)⟩,Z3201⟩,⟨⟨Z811,(R Z4652 u48 48),Z811,Z811⟩,⟨Z1550,(R Z5763 u36 36),Z1550,Z1550⟩,(R (R Z2590 u82 82) u116 116),Z3359⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3689,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1110,(R Z4871 u8 8),Z1110,Z1110⟩,⟨Z1760,(R (R Z6098 u6 6) u70 70),Z1760,Z1760⟩,Z2845⟩,⟨⟨(R u74 Z492 74),(R Z3976 u8 8),(R u74 Z492 74),(R u74 Z492 74)⟩,⟨Z1251,Z5136,Z1251,Z1251⟩,⟨(R u121 Z2096 121),(R (R Z6973 u6 6) u70 70),(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R (R Z3099 u108 108) u116 116)⟩,⟨⟨Z701,(R Z4384 u36 36),Z701,Z701⟩,⟨(R u85 Z1487 85),Z5452,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R u111 Z2411 111),(R Z7484 u116 116),(R u111 Z2411 111),(R u111 Z2411 111)⟩,(R u111 Z3245 111)⟩,⟨⟨Z829,(R Z4712 u56 56),Z829,Z829⟩,⟨(R u91 Z1585 91),(R Z5840 u48 48),(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R Z2644 u116 116),Z3456⟩⟩,⟨⟨⟨Z176,Z3756,Z176,Z176⟩,⟨(R Z1170 u21 21),(R Z4903 u8 8),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R (R (R Z1865 u104 104) u108 108) u116 116),(R (R Z6719 u6 6) u70 70),(R (R (R Z1865 u104 104) u108 108) u116 116),(R (R (R Z1865 u104 104) u108 108) u116 116)⟩,(R u57 Z2923 57)⟩,⟨⟨(R u27 Z518 27),(R Z4044 u8 8),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1363 27),(R Z5188 u56 56),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2170,(R (R (R Z6993 u6 6) u70 70) u104 104),Z2170,Z2170⟩,(R u121 Z3138 121)⟩,⟨⟨(R Z747 u47 47),Z4484,(R Z747 u47 47),(R Z747 u47 47)⟩,⟨Z1512,Z5527,Z1512,Z1512⟩,⟨(R u111 Z2431 111),(R (R Z7804 u104 104) u116 116),(R u111 Z2431 111),(R u111 Z2431 111)⟩,Z3292⟩,⟨⟨(R u18 Z907 18),(R (R Z4761 u8 8) u48 48),(R u18 Z907 18),(R u18 Z907 18)⟩,⟨Z1623,(R (R Z5954 u6 6) u70 70),Z1623,Z1623⟩,(R u37 Z2714 37),Z3540⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3548,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u27 Z945 27),(R Z4785 u8 8),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1628,(R (R Z6029 u6 6) u70 70),Z1628,Z1628⟩,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z184,Z3787,Z184,Z184⟩,⟨(R u85 Z1178 85),(R Z4948 u56 56),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u37 Z1878 37),(R (R Z6725 u6 6) u70 70),(R u37 Z1878 37),(R u37 Z1878 37)⟩,(R u121 Z2933 121)⟩,⟨⟨(R u91 Z548 91),(R Z4084 u36 36),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1380 91),(R Z5240 u48 48),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u111 Z2214 111),(R (R Z7000 u6 6) u70 70),(R u111 Z2214 111),(R u111 Z2214 111)⟩,Z3158⟩,⟨⟨Z755,(R Z4516 u36 36),Z755,Z755⟩,⟨Z1517,(R Z5591 u48 48),Z1517,Z1517⟩,(R u111 Z2465 111),Z3299⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3593,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u18 Z1000 18),(R (R Z4806 u8 8) u48 48),(R u18 Z1000 18),(R u18 Z1000 18)⟩,⟨Z1650,(R (R Z6063 u6 6) u70 70),Z1650,Z1650⟩,Z2790⟩,⟨⟨(R Z324 u8 8),Z3824,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R Z1222 u8 8),(R Z5051 u56 56),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u101 (R Z1904 u69 69) 101),(R (R (R Z6897 u6 6) u70 70) u116 116),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,(R u57 Z2953 57)⟩,⟨⟨Z596,Z4188,Z596,Z596⟩,⟨(R u27 Z1397 27),(R Z5333 u48 48),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u101 Z2307 101),(R (R (R Z7031 u6 6) u70 70) u116 116),(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3187⟩,⟨⟨Z783,(R (R Z4576 u36 36) u56 56),Z783,Z783⟩,⟨Z1537,Z5699,Z1537,Z1537⟩,(R u18 Z2551 18),Z3326⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3639,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u85 Z1079 85),(R (R Z4849 u8 8) u36 36),(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R (R Z6087 u6 6) u70 70) u116 116),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,Z2824⟩,⟨⟨(R (R Z405 u70 70) u104 104),Z3876,(R (R Z405 u70 70) u104 104),(R (R Z405 u70 70) u104 104)⟩,⟨Z1240,Z5115,Z1240,Z1240⟩,⟨(R u111 (R u101 Z1999 101) 111),(R (R Z6935 u6 6) u70 70),(R u111 (R u101 Z1999 101) 111),(R u111 (R u101 Z1999 101) 111)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R Z668 u69 69),Z4320,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1428 91),(R Z5408 u56 56),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2366,Z7343,Z2366,Z2366⟩,Z3206⟩,⟨⟨Z817,(R Z4668 u48 48),Z817,Z817⟩,⟨(R u27 Z1558 27),(R Z5774 u36 36),(R u27 Z1558 27),(R u27 Z1558 27)⟩,Z2595,Z3388⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3696,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u85 Z1130 85),(R (R (R Z4885 u8 8) u48 48) u56 56),(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R Z1786 u36 36),Z6536,(R Z1786 u36 36),(R Z1786 u36 36)⟩,Z2857⟩,⟨⟨(R u74 Z499 74),(R Z3991 u8 8),(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z5153 u36 36) u56 56),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u44 Z2119 44),(R (R Z6980 u6 6) u70 70),(R u44 Z2119 44),(R u44 Z2119 44)⟩,Z3105⟩,⟨⟨(R u74 Z710 74),Z4416,(R u74 Z710 74),(R u74 Z710 74)⟩,⟨Z1501,(R Z5477 u56 56),Z1501,Z1501⟩,⟨(R u111 Z2416 111),Z7688,(R u111 Z2416 111),(R u111 Z2416 111)⟩,Z3259⟩,⟨⟨(R u65 Z872 65),Z4732,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u91 Z1596 91),(R (R Z5848 u48 48) u56 56),(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2656,Z3470⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3564,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u91 Z967 91),(R (R Z4789 u8 8) u36 36),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1632,(R (R Z6038 u6 6) u70 70),Z1632,Z1632⟩,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z188,Z3794,Z188,Z188⟩,⟨(R u85 Z1186 85),(R Z4984 u48 48),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u37 Z1885 37),(R (R Z6730 u6 6) u70 70),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u121 Z2939 121)⟩,⟨⟨(R u91 Z557 91),Z4112,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1384 91),(R (R Z5270 u36 36) u48 48),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u44 Z2233 44),(R (R Z7006 u6 6) u70 70),(R u44 Z2233 44),(R u44 Z2233 44)⟩,Z3169⟩,⟨⟨(R u111 Z760 111),Z4532,(R u111 Z760 111),(R u111 Z760 111)⟩,⟨Z1524,(R Z5604 u56 56),Z1524,Z1524⟩,(R u57 Z2490 57),Z3307⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3602,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u18 Z1004 18),(R Z4815 u8 8),(R u18 Z1004 18),(R u18 Z1004 18)⟩,⟨Z1654,(R (R Z6067 u6 6) u70 70),Z1654,Z1654⟩,Z2796⟩,⟨⟨(R Z348 u69 69),Z3837,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R (R Z1226 u8 8) u56 56),(R Z5081 u48 48),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R (R Z1957 u70 70) u104 104),(R (R Z6917 u6 6) u70 70),(R (R Z1957 u70 70) u104 104),(R (R Z1957 u70 70) u104 104)⟩,(R u121 Z2975 121)⟩,⟨⟨Z608,(R Z4240 u56 56),Z608,Z608⟩,⟨(R u27 Z1401 27),(R Z5369 u56 56),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u111 (R u101 Z2316 101) 111),(R (R Z7035 u6 6) u70 70),(R u111 (R u101 Z2316 101) 111),(R u111 (R u101 Z2316 101) 111)⟩,Z3194⟩,⟨⟨(R (R Z801 u8 8) u48 48),(R Z4596 u48 48),(R (R Z801 u8 8) u48 48),(R (R Z801 u8 8) u48 48)⟩,⟨Z1543,(R Z5721 u56 56),Z1543,Z1543⟩,(R u18 Z2556 18),Z3339⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3645,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u85 (R Z1091 u69 69) 85),(R Z4856 u8 8),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z6091 u6 6) u70 70),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,(R Z2831 u56 56)⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3882,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1244,(R Z5123 u56 56),Z1244,Z1244⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R Z6940 u6 6) u70 70),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z674,(R Z4344 u48 48),Z674,Z674⟩,⟨(R Z1468 u21 21),Z5431,(R Z1468 u21 21),(R Z1468 u21 21)⟩,⟨Z2374,(R Z7426 u104 104),Z2374,Z2374⟩,Z3210⟩,⟨⟨Z821,Z4684,Z821,Z821⟩,⟨(R u27 Z1565 27),(R Z5780 u36 36),(R u27 Z1565 27),(R u27 Z1565 27)⟩,Z2604,Z3437⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3727,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1154,(R Z4891 u8 8),Z1154,Z1154⟩,⟨Z1800,(R Z6570 u104 104),Z1800,Z1800⟩,Z2894⟩,⟨⟨(R u74 Z506 74),(R (R Z4023 u8 8) u48 48),(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z5174 u48 48) u56 56),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u74 Z2150 74),(R (R (R Z6984 u6 6) u70 70) u104 104),(R u74 Z2150 74),(R u74 Z2150 74)⟩,(R u57 Z3112 57)⟩,⟨⟨Z724,Z4448,Z724,Z724⟩,⟨Z1505,(R Z5495 u56 56),Z1505,Z1505⟩,⟨(R u111 Z2424 111),Z7696,(R u111 Z2424 111),(R u111 Z2424 111)⟩,Z3271⟩,⟨⟨(R u18 Z894 18),(R (R Z4744 u8 8) u48 48),(R u18 Z894 18),(R u18 Z894 18)⟩,⟨Z1608,(R Z5857 u56 56),Z1608,Z1608⟩,(R (R Z2672 u36 36) u56 56),Z3489⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3572,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u91 Z977 91),(R Z4794 u8 8),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1642,(R (R Z6044 u6 6) u70 70),Z1642,Z1642⟩,Z2771⟩,⟨⟨Z192,Z3810,Z192,Z192⟩,⟨(R u85 Z1190 85),(R Z5008 u56 56),(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u101 Z1891 101),(R (R Z6885 u6 6) u70 70),(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u121 Z2943 121)⟩,⟨⟨(R u44 Z572 44),Z4148,(R u44 Z572 44),(R u44 Z572 44)⟩,⟨(R u91 Z1389 91),(R (R Z5294 u48 48) u56 56),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R (R u44 (R Z2248 u36 36) 44) u48 48),(R (R (R (R Z7012 u6 6) u70 70) u104 104) u116 116),(R (R u44 (R Z2248 u36 36) 44) u48 48),(R (R u44 (R Z2248 u36 36) 44) u48 48)⟩,Z3174⟩,⟨⟨(R u111 Z765 111),Z4544,(R u111 Z765 111),(R u111 Z765 111)⟩,⟨Z1529,Z5650,Z1529,Z1529⟩,(R u121 Z2519 121),Z3311⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3617,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨Z1021,(R Z4823 u8 8),Z1021,Z1021⟩,⟨Z1658,(R (R (R Z6071 u6 6) u70 70) u104 104),Z1658,Z1658⟩,Z2801⟩,⟨⟨Z384,Z3859,Z384,Z384⟩,⟨Z1231,Z5085,Z1231,Z1231⟩,⟨(R u37 Z1962 37),(R (R Z6923 u6 6) u70 70),(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u121 Z2979 121)⟩,⟨⟨Z640,(R Z4276 u36 36),Z640,Z640⟩,⟨Z1420,(R (R Z5378 u36 36) u56 56),Z1420,Z1420⟩,⟨Z2329,Z7109,Z2329,Z2329⟩,Z3198⟩,⟨⟨Z807,Z4632,Z807,Z807⟩,⟨Z1547,(R Z5749 u56 56),Z1547,Z1547⟩,Z2584,Z3353⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3663,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1095,(R (R Z4862 u8 8) u36 36),Z1095,Z1095⟩,⟨Z1754,(R (R Z6095 u6 6) u70 70),Z1754,Z1754⟩,Z2839⟩,⟨⟨(R u74 Z486 74),Z3888,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨Z1248,(R Z5131 u48 48),Z1248,Z1248⟩,⟨(R u57 Z2067 57),(R (R Z6945 u6 6) u70 70),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u44 Z3071 44)⟩,⟨⟨(R Z694 u10 10),Z4360,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u85 Z1481 85),Z5441,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2379,(R (R Z7464 u104 104) u116 116),Z2379,Z2379⟩,(R Z3234 u47 47)⟩,⟨⟨Z826,Z4700,Z826,Z826⟩,⟨(R u27 Z1572 27),(R Z5811 u56 56),(R u27 Z1572 27),(R u27 Z1572 27)⟩,Z2639,Z3446⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3746,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨Z1167,(R (R Z4898 u8 8) u56 56),Z1167,Z1167⟩,⟨Z1815,(R (R Z6713 u6 6) u70 70),Z1815,Z1815⟩,(R Z2909 u104 104)⟩,⟨⟨(R u74 Z510 74),(R (R Z4035 u8 8) u56 56),(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R u74 Z1349 74),(R Z5179 u56 56),(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R u74 Z2162 74),(R (R Z6990 u6 6) u70 70),(R u74 Z2162 74),(R u74 Z2162 74)⟩,(R u121 Z3132 121)⟩,⟨⟨Z732,Z4464,Z732,Z732⟩,⟨Z1509,(R Z5504 u56 56),Z1509,Z1509⟩,⟨(R u111 Z2428 111),Z7756,(R u111 Z2428 111),(R u111 Z2428 111)⟩,(R (R Z3289 u48 48) u56 56)⟩,⟨⟨(R u18 Z904 18),(R Z4755 u8 8),(R u18 Z904 18),(R u18 Z904 18)⟩,⟨Z1620,(R Z5870 u56 56),Z1620,Z1620⟩,(R u37 Z2706 37),Z3530⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3579,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z985,(R Z4798 u8 8),Z985,Z985⟩,⟨Z1646,(R (R Z6056 u6 6) u70 70),Z1646,Z1646⟩,(R Z2778 u38 38)⟩,⟨⟨Z300,Z3816,Z300,Z300⟩,⟨Z1201,(R Z5037 u48 48),Z1201,Z1201⟩,⟨(R u101 Z1896 101),(R (R Z6891 u6 6) u70 70),(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u57 Z2948 57)⟩,⟨⟨(R u44 Z585 44),(R Z4164 u48 48),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u91 Z1393 91),(R Z5317 u36 36),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u37 Z2284 37),(R (R (R Z7023 u6 6) u70 70) u116 116),(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z3179⟩,⟨⟨Z771,(R Z4560 u36 36),Z771,Z771⟩,⟨Z1533,(R Z5680 u48 48),Z1533,Z1533⟩,Z2537,Z3315⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3632,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1038 u82 82) u116 116),(R Z4838 u8 8),(R (R Z1038 u82 82) u116 116),(R (R Z1038 u82 82) u116 116)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R (R Z6079 u6 6) u70 70),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,Z2805⟩,⟨⟨(R (R Z401 u70 70) u104 104),Z3868,(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨Z1235,(R Z5095 u48 48),Z1235,Z1235⟩,⟨(R u111 (R u101 Z1995 101) 111),(R (R Z6929 u6 6) u70 70),(R u111 (R u101 Z1995 101) 111),(R u111 (R u101 Z1995 101) 111)⟩,Z2998⟩,⟨⟨Z648,(R Z4300 u56 56),Z648,Z648⟩,⟨(R u91 Z1424 91),(R (R Z5399 u48 48) u56 56),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R (R Z2353 u38 38) u48 48),Z7142,(R (R Z2353 u38 38) u48 48),(R (R Z2353 u38 38) u48 48)⟩,Z3202⟩,⟨⟨Z812,(R Z4656 u48 48),Z812,Z812⟩,⟨Z1551,(R (R Z5769 u36 36) u48 48),Z1551,Z1551⟩,(R (R Z2591 u82 82) u116 116),Z3382⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3690,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u18 Z1113 18),(R (R Z4876 u8 8) u48 48),(R u18 Z1113 18),(R u18 Z1113 18)⟩,⟨Z1761,(R (R Z6100 u6 6) u70 70),Z1761,Z1761⟩,Z2847⟩,⟨⟨(R u74 Z495 74),(R Z3979 u8 8),(R u74 Z495 74),(R u74 Z495 74)⟩,⟨Z1253,(R Z5138 u36 36),Z1253,Z1253⟩,⟨(R u121 Z2106 121),(R (R (R Z6974 u6 6) u70 70) u104 104),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R Z3100 u116 116)⟩,⟨⟨(R u74 Z703 74),(R Z4395 u48 48),(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u85 Z1488 85),(R Z5460 u56 56),(R u85 Z1488 85),(R u85 Z1488 85)⟩,⟨(R u111 Z2412 111),Z7633,(R u111 Z2412 111),(R u111 Z2412 111)⟩,Z3246⟩,⟨⟨Z830,(R Z4716 u56 56),Z830,Z830⟩,⟨(R u91 Z1586 91),(R Z5841 u48 48),(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R Z2645 u116 116),Z3460⟩⟩,⟨⟨⟨Z177,Z3763,Z177,Z177⟩,⟨(R Z1174 u21 21),(R Z4914 u48 48),(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R (R Z1866 u104 104) u108 108),(R (R Z6720 u6 6) u70 70),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,(R u57 Z2925 57)⟩,⟨⟨(R u27 Z522 27),(R Z4048 u8 8),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1371 27),Z5196,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u44 Z2172 44),(R (R Z6995 u6 6) u70 70),(R u44 Z2172 44),(R u44 Z2172 44)⟩,(R u121 Z3142 121)⟩,⟨⟨(R Z749 u47 47),(R Z4488 u48 48),(R Z749 u47 47),(R Z749 u47 47)⟩,⟨Z1513,Z5529,Z1513,Z1513⟩,⟨(R u111 Z2432 111),(R Z7817 u104 104),(R u111 Z2432 111),(R u111 Z2432 111)⟩,Z3293⟩,⟨⟨(R u18 Z908 18),(R (R Z4764 u8 8) u56 56),(R u18 Z908 18),(R u18 Z908 18)⟩,⟨Z1624,(R (R Z5955 u6 6) u70 70),Z1624,Z1624⟩,(R Z2722 u21 21),Z3543⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3550,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u27 Z953 27),(R Z4786 u8 8),(R u27 Z953 27),(R u27 Z953 27)⟩,⟨Z1629,(R (R Z6030 u6 6) u70 70),Z1629,Z1629⟩,(R u101 Z2738 101)⟩,⟨⟨Z185,Z3789,Z185,Z185⟩,⟨Z1180,(R Z4959 u48 48),Z1180,Z1180⟩,⟨(R u37 Z1879 37),(R (R (R Z6727 u6 6) u70 70) u116 116),(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u121 Z2934 121)⟩,⟨⟨(R u91 Z550 91),(R Z4096 u48 48),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1381 91),(R Z5251 u48 48),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2220 u108 108),(R (R (R Z7001 u6 6) u70 70) u104 104),(R Z2220 u108 108),(R Z2220 u108 108)⟩,Z3161⟩,⟨⟨(R u111 Z757 111),Z4520,(R u111 Z757 111),(R u111 Z757 111)⟩,⟨Z1518,(R Z5594 u56 56),Z1518,Z1518⟩,(R u111 Z2471 111),Z3302⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3594,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u18 Z1001 18),(R (R Z4809 u8 8) u56 56),(R u18 Z1001 18),(R u18 Z1001 18)⟩,⟨Z1651,(R (R Z6064 u6 6) u70 70),Z1651,Z1651⟩,Z2792⟩,⟨⟨Z326,Z3830,Z326,Z326⟩,⟨(R Z1223 u56 56),(R Z5052 u56 56),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R u101 Z1936 101),(R (R Z6898 u6 6) u70 70),(R u101 Z1936 101),(R u101 Z1936 101)⟩,(R u57 Z2955 57)⟩,⟨⟨(R u74 Z602 74),Z4212,(R u74 Z602 74),(R u74 Z602 74)⟩,⟨(R u27 Z1398 27),Z5349,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u101 Z2310 101),(R (R (R Z7032 u6 6) u70 70) u116 116),(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3188⟩,⟨⟨Z789,(R Z4580 u36 36),Z789,Z789⟩,⟨Z1540,(R Z5703 u56 56),Z1540,Z1540⟩,Z2552,Z3331⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3641,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u85 Z1081 85),(R (R Z4852 u8 8) u48 48),(R u85 Z1081 85),(R u85 Z1081 85)⟩,⟨Z1712,(R (R (R Z6088 u6 6) u70 70) u116 116),Z1712,Z1712⟩,(R Z2827 u56 56)⟩,⟨⟨Z406,Z3879,Z406,Z406⟩,⟨Z1241,Z5116,Z1241,Z1241⟩,⟨(R u101 Z2000 101),(R (R Z6936 u6 6) u70 70),(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R Z669 u69 69),Z4327,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1429 91),(R Z5412 u56 56),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2367,Z7351,Z2367,Z2367⟩,Z3207⟩,⟨⟨Z818,(R Z4672 u48 48),Z818,Z818⟩,⟨(R u27 Z1559 27),(R (R Z5775 u36 36) u56 56),(R u27 Z1559 27),(R u27 Z1559 27)⟩,Z2597,Z3390⟩⟩,⟨⟨⟨Z139,Z3697,Z139,Z139⟩,⟨Z1136,(R (R Z4886 u8 8) u48 48),Z1136,Z1136⟩,⟨(R Z1787 u36 36),(R Z6538 u104 104),(R Z1787 u36 36),(R Z1787 u36 36)⟩,Z2858⟩,⟨⟨(R u74 Z500 74),(R Z4004 u8 8),(R u74 Z500 74),(R u74 Z500 74)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5155 u36 36),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u44 Z2128 44),(R (R Z6981 u6 6) u70 70),(R u44 Z2128 44),(R u44 Z2128 44)⟩,(R u57 Z3106 57)⟩,⟨⟨Z713,Z4428,Z713,Z713⟩,⟨Z1502,(R (R Z5490 u48 48) u56 56),Z1502,Z1502⟩,⟨(R u111 Z2417 111),Z7691,(R u111 Z2417 111),(R u111 Z2417 111)⟩,Z3264⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R Z4735 u8 8),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u91 Z1597 91),(R (R Z5849 u48 48) u56 56),(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2662,Z3471⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3566,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u91 Z970 91),(R Z4790 u8 8),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1635,(R (R Z6041 u6 6) u70 70),Z1635,Z1635⟩,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z189,Z3795,Z189,Z189⟩,⟨(R u85 Z1187 85),Z4989,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R (R u37 Z1888 37) u38 38),(R Z6821 u104 104),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,(R u121 Z2940 121)⟩,⟨⟨(R u91 Z558 91),Z4124,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1385 91),(R (R Z5273 u36 36) u56 56),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u44 Z2239 44),(R (R Z7007 u6 6) u70 70),(R u44 Z2239 44),(R u44 Z2239 44)⟩,Z3170⟩,⟨⟨Z761,Z4536,Z761,Z761⟩,⟨Z1526,Z5606,Z1526,Z1526⟩,(R u57 Z2499 57),Z3308⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3613,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u18 Z1005 18),(R Z4817 u8 8),(R u18 Z1005 18),(R u18 Z1005 18)⟩,⟨Z1655,(R (R Z6068 u6 6) u70 70),Z1655,Z1655⟩,Z2797⟩,⟨⟨(R Z349 u69 69),Z3841,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R (R Z1227 u8 8) u56 56),Z5082,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨Z1958,(R (R Z6920 u6 6) u70 70),Z1958,Z1958⟩,(R u121 Z2976 121)⟩,⟨⟨(R Z616 u108 108),Z4244,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u27 Z1402 27),(R (R Z5375 u36 36) u48 48),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u111 (R u101 Z2317 101) 111),(R (R Z7036 u6 6) u70 70),(R u111 (R u101 Z2317 101) 111),(R u111 (R u101 Z2317 101) 111)⟩,Z3195⟩,⟨⟨(R (R Z802 u8 8) u48 48),Z4604,(R (R Z802 u8 8) u48 48),(R (R Z802 u8 8) u48 48)⟩,⟨Z1544,(R (R Z5734 u48 48) u56 56),Z1544,Z1544⟩,(R u18 Z2557 18),Z3341⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3649,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u85 (R Z1092 u69 69) 85),(R Z4857 u8 8),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R Z1737 u38 38),(R (R Z6092 u6 6) u70 70),(R Z1737 u38 38),(R Z1737 u38 38)⟩,Z2833⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3883,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1245,Z5124,Z1245,Z1245⟩,⟨(R (R (R (R Z2035 u8 8) u38 38) u48 48) u56 56),(R (R (R Z6942 u6 6) u70 70) u116 116),(R (R (R (R Z2035 u8 8) u38 38) u48 48) u56 56),(R (R (R (R Z2035 u8 8) u38 38) u48 48) u56 56)⟩,Z3052⟩,⟨⟨Z675,Z4348,Z675,Z675⟩,⟨(R Z1469 u21 21),Z5432,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2376,Z7434,Z2376,Z2376⟩,Z3211⟩,⟨⟨Z822,Z4688,Z822,Z822⟩,⟨(R u27 Z1566 27),(R (R Z5783 u36 36) u56 56),(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2616,Z3441⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3742,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1155,(R Z4892 u8 8),Z1155,Z1155⟩,⟨Z1812,(R (R Z6614 u104 104) u116 116),Z1812,Z1812⟩,Z2900⟩,⟨⟨(R u74 Z507 74),(R (R Z4024 u8 8) u48 48),(R u74 Z507 74),(R u74 Z507 74)⟩,⟨Z1307,(R Z5175 u48 48),Z1307,Z1307⟩,⟨(R u74 Z2152 74),(R (R Z6986 u6 6) u70 70),(R u74 Z2152 74),(R u74 Z2152 74)⟩,(R u57 Z3116 57)⟩,⟨⟨Z726,Z4452,Z726,Z726⟩,⟨Z1506,Z5496,Z1506,Z1506⟩,⟨(R u111 Z2425 111),Z7702,(R u111 Z2425 111),(R u111 Z2425 111)⟩,Z3277⟩,⟨⟨(R u18 Z896 18),(R Z4746 u8 8),(R u18 Z896 18),(R u18 Z896 18)⟩,⟨Z1614,(R Z5858 u56 56),Z1614,Z1614⟩,(R (R Z2673 u36 36) u56 56),Z3491⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3574,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u91 Z979 91),(R (R Z4795 u8 8) u56 56),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1643,(R (R Z6053 u6 6) u70 70),Z1643,Z1643⟩,(R (R Z2774 u38 38) u56 56)⟩,⟨⟨Z193,Z3811,Z193,Z193⟩,⟨Z1193,(R (R Z5014 u36 36) u48 48),Z1193,Z1193⟩,⟨(R u101 Z1892 101),(R (R Z6886 u6 6) u70 70),(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u121 Z2944 121)⟩,⟨⟨(R u44 Z574 44),(R Z4152 u36 36),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u91 Z1390 91),(R Z5295 u48 48),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R (R u44 (R Z2249 u36 36) 44) u48 48),(R (R (R Z7013 u6 6) u70 70) u104 104),(R (R u44 (R Z2249 u36 36) 44) u48 48),(R (R u44 (R Z2249 u36 36) 44) u48 48)⟩,Z3175⟩,⟨⟨(R u111 Z766 111),Z4548,(R u111 Z766 111),(R u111 Z766 111)⟩,⟨Z1530,(R Z5659 u56 56),Z1530,Z1530⟩,(R u121 Z2523 121),Z3312⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3618,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1032,(R Z4826 u8 8),Z1032,Z1032⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R (R Z6072 u6 6) u70 70) u104 104),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,Z2802⟩,⟨⟨Z385,Z3861,Z385,Z385⟩,⟨Z1232,Z5089,Z1232,Z1232⟩,⟨(R u37 Z1970 37),(R (R (R Z6924 u6 6) u70 70) u104 104),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u121 Z2980 121)⟩,⟨⟨Z642,(R Z4288 u48 48),Z642,Z642⟩,⟨(R u91 Z1421 91),(R Z5379 u36 36),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2348,Z7118,Z2348,Z2348⟩,Z3199⟩,⟨⟨Z808,(R Z4636 u56 56),Z808,Z808⟩,⟨Z1548,(R (R Z5754 u36 36) u48 48),Z1548,Z1548⟩,(R Z2588 u116 116),Z3355⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3665,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u18 Z1106 18),(R (R (R Z4864 u8 8) u36 36) u56 56),(R u18 Z1106 18),(R u18 Z1106 18)⟩,⟨Z1755,(R (R Z6096 u6 6) u70 70),Z1755,Z1755⟩,Z2840⟩,⟨⟨(R u74 Z488 74),Z3890,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨Z1249,(R Z5134 u56 56),Z1249,Z1249⟩,⟨Z2086,(R (R Z6971 u6 6) u70 70),Z2086,Z2086⟩,(R u44 Z3072 44)⟩,⟨⟨(R u74 Z698 74),Z4364,(R u74 Z698 74),(R u74 Z698 74)⟩,⟨(R u85 Z1482 85),Z5443,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2380,(R Z7467 u104 104),Z2380,Z2380⟩,(R Z3236 u47 47)⟩,⟨⟨Z827,Z4704,Z827,Z827⟩,⟨(R u91 Z1580 91),(R Z5828 u56 56),(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R Z2641 u116 116),Z3447⟩⟩,⟨⟨⟨Z172,Z3747,Z172,Z172⟩,⟨Z1168,(R (R Z4899 u8 8) u56 56),Z1168,Z1168⟩,⟨Z1817,(R (R Z6715 u6 6) u70 70),Z1817,Z1817⟩,(R (R Z2910 u104 104) u116 116)⟩,⟨⟨(R u74 Z511 74),(R (R Z4036 u8 8) u56 56),(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R u74 Z1352 74),Z5180,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u74 Z2163 74),(R (R Z6991 u6 6) u70 70),(R u74 Z2163 74),(R u74 Z2163 74)⟩,(R u121 Z3136 121)⟩,⟨⟨Z735,Z4472,Z735,Z735⟩,⟨Z1510,Z5506,Z1510,Z1510⟩,⟨(R u111 Z2429 111),(R (R Z7772 u104 104) u116 116),(R u111 Z2429 111),(R u111 Z2429 111)⟩,(R (R Z3290 u48 48) u56 56)⟩,⟨⟨(R u18 Z905 18),(R Z4756 u8 8),(R u18 Z905 18),(R u18 Z905 18)⟩,⟨Z1621,(R Z5871 u56 56),Z1621,Z1621⟩,(R u37 Z2708 37),Z3538⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3586,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z989,(R Z4800 u8 8),Z989,Z989⟩,⟨Z1647,(R (R Z6058 u6 6) u70 70),Z1647,Z1647⟩,(R (R Z2779 u38 38) u56 56)⟩,⟨⟨(R Z321 u8 8),Z3817,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1203,(R (R Z5038 u48 48) u56 56),Z1203,Z1203⟩,⟨(R u101 Z1898 101),(R (R Z6892 u6 6) u70 70),(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u57 Z2950 57)⟩,⟨⟨(R Z586 u10 10),(R Z4176 u56 56),(R Z586 u10 10),(R Z586 u10 10)⟩,⟨Z1394,Z5321,Z1394,Z1394⟩,⟨(R u37 Z2285 37),(R (R Z7024 u6 6) u70 70),(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3180⟩,⟨⟨Z777,(R (R Z4564 u36 36) u48 48),Z777,Z777⟩,⟨Z1534,(R Z5688 u48 48),Z1534,Z1534⟩,Z2541,Z3316⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3633,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R (R Z1039 u82 82) u116 116),(R (R Z4839 u8 8) u36 36),(R (R Z1039 u82 82) u116 116),(R (R Z1039 u82 82) u116 116)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z6080 u6 6) u70 70),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,Z2806⟩,⟨⟨(R (R Z402 u70 70) u104 104),Z3873,(R (R Z402 u70 70) u104 104),(R (R Z402 u70 70) u104 104)⟩,⟨Z1236,(R Z5098 u56 56),Z1236,Z1236⟩,⟨(R u101 Z1996 101),(R (R Z6930 u6 6) u70 70),(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z660,Z4304,Z660,Z660⟩,⟨(R u91 Z1425 91),(R Z5400 u48 48),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R Z2354 u38 38),Z7143,(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3203⟩,⟨⟨Z813,(R (R Z4659 u48 48) u56 56),Z813,Z813⟩,⟨Z1552,(R (R (R Z5770 u36 36) u48 48) u56 56),Z1552,Z1552⟩,(R Z2592 u82 82),Z3384⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3691,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1119 u6 6) u21 21),(R Z4878 u8 8),(R (R Z1119 u6 6) u21 21),(R (R Z1119 u6 6) u21 21)⟩,⟨Z1762,Z6136,Z1762,Z1762⟩,Z2853⟩,⟨⟨(R u74 Z496 74),(R Z3980 u8 8),(R u74 Z496 74),(R u74 Z496 74)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5141 u48 48),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2112,(R (R Z6976 u6 6) u70 70),Z2112,Z2112⟩,(R Z3101 u108 108)⟩,⟨⟨(R u74 Z704 74),(R Z4407 u56 56),(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u85 Z1493 85),Z5462,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R u111 Z2413 111),Z7646,(R u111 Z2413 111),(R u111 Z2413 111)⟩,(R u111 Z3247 111)⟩,⟨⟨(R u18 (R u1 Z833 1) 18),(R Z4720 u56 56),(R u18 (R u1 Z833 1) 18),(R u18 (R u1 Z833 1) 18)⟩,⟨(R u91 Z1590 91),(R (R Z5843 u48 48) u56 56),(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2646,Z3463⟩⟩,⟨⟨⟨Z180,Z3767,Z180,Z180⟩,⟨(R u85 Z1175 85),(R Z4930 u48 48),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R (R Z1867 u104 104) u116 116),(R (R Z6721 u6 6) u70 70),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,(R u57 Z2929 57)⟩,⟨⟨(R u27 Z529 27),Z4052,(R u27 Z529 27),(R u27 Z529 27)⟩,⟨(R u27 Z1377 27),(R Z5201 u48 48),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u44 Z2179 44),(R (R (R Z6997 u6 6) u70 70) u116 116),(R u44 Z2179 44),(R u44 Z2179 44)⟩,(R u121 Z3143 121)⟩,⟨⟨Z752,(R Z4500 u56 56),Z752,Z752⟩,⟨Z1514,(R (R Z5547 u36 36) u56 56),Z1514,Z1514⟩,⟨(R u111 Z2433 111),Z7840,(R u111 Z2433 111),(R u111 Z2433 111)⟩,Z3294⟩,⟨⟨(R u18 Z909 18),(R (R Z4774 u8 8) u36 36),(R u18 Z909 18),(R u18 Z909 18)⟩,⟨Z1625,(R (R Z5956 u6 6) u70 70),Z1625,Z1625⟩,(R u101 Z2729 101),Z3545⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3551,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u27 Z954 27),(R Z4787 u8 8),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1630,(R (R Z6031 u6 6) u70 70),Z1630,Z1630⟩,(R u101 Z2740 101)⟩,⟨⟨Z186,Z3792,Z186,Z186⟩,⟨Z1183,(R Z4962 u56 56),Z1183,Z1183⟩,⟨(R u37 Z1880 37),(R (R Z6728 u6 6) u70 70),(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u121 Z2935 121)⟩,⟨⟨(R u91 Z554 91),Z4104,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1382 91),Z5253,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u44 Z2226 44),(R (R Z7003 u6 6) u70 70),(R u44 Z2226 44),(R u44 Z2226 44)⟩,Z3166⟩,⟨⟨Z758,Z4524,Z758,Z758⟩,⟨Z1519,Z5595,Z1519,Z1519⟩,Z2477,Z3304⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3595,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u18 Z1002 18),(R Z4810 u8 8),(R u18 Z1002 18),(R u18 Z1002 18)⟩,⟨Z1652,(R (R Z6065 u6 6) u70 70),Z1652,Z1652⟩,Z2794⟩,⟨⟨Z334,Z3833,Z334,Z334⟩,⟨(R (R Z1224 u8 8) u56 56),(R Z5066 u48 48),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u101 Z1937 101),(R (R Z6899 u6 6) u70 70),(R u101 Z1937 101),(R u101 Z1937 101)⟩,(R u121 Z2973 121)⟩,⟨⟨(R u74 Z603 74),(R Z4228 u48 48),(R u74 Z603 74),(R u74 Z603 74)⟩,⟨(R u27 Z1399 27),(R Z5356 u48 48),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u101 Z2311 101),(R (R (R Z7033 u6 6) u70 70) u116 116),(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3192⟩,⟨⟨(R Z798 u8 8),(R Z4584 u36 36),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1541,Z5705,Z1541,Z1541⟩,Z2553,Z3333⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3642,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u85 Z1083 85),(R Z4853 u8 8),(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z6089 u6 6) u70 70),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,(R Z2829 u56 56)⟩,⟨⟨(R u1 Z417 1),Z3880,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1242,(R Z5117 u36 36),Z1242,Z1242⟩,⟨(R (R (R (R Z2032 u36 36) u38 38) u48 48) u56 56),(R (R Z6937 u6 6) u70 70),(R (R (R (R Z2032 u36 36) u38 38) u48 48) u56 56),(R (R (R (R Z2032 u36 36) u38 38) u48 48) u56 56)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R Z670 u69 69),Z4328,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1430 91),(R Z5414 u56 56),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2368,(R Z7362 u104 104),Z2368,Z2368⟩,Z3208⟩,⟨⟨Z819,Z4676,Z819,Z819⟩,⟨(R u27 Z1560 27),(R Z5776 u36 36),(R u27 Z1560 27),(R u27 Z1560 27)⟩,Z2600,Z3403⟩⟩,⟨⟨⟨Z141,Z3719,Z141,Z141⟩,⟨(R (R Z1147 u70 70) u82 82),(R (R Z4888 u8 8) u48 48),(R (R Z1147 u70 70) u82 82),(R (R Z1147 u70 70) u82 82)⟩,⟨(R Z1788 u36 36),(R Z6556 u116 116),(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z2887⟩,⟨⟨(R u74 Z501 74),(R Z4008 u8 8),(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5165 u48 48),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u44 Z2129 44),(R (R Z6982 u6 6) u70 70),(R u44 Z2129 44),(R u44 Z2129 44)⟩,(R u57 Z3110 57)⟩,⟨⟨(R u74 Z716 74),(R Z4432 u36 36),(R u74 Z716 74),(R u74 Z716 74)⟩,⟨Z1503,(R Z5491 u48 48),Z1503,Z1503⟩,⟨(R u111 Z2418 111),(R Z7693 u116 116),(R u111 Z2418 111),(R u111 Z2418 111)⟩,Z3265⟩,⟨⟨(R u18 Z887 18),(R Z4737 u8 8),(R u18 Z887 18),(R u18 Z887 18)⟩,⟨(R u91 Z1598 91),(R Z5850 u48 48),(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R (R Z2668 u36 36) u56 56),Z3472⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3568,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u91 Z971 91),(R Z4791 u8 8),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1640,(R (R Z6042 u6 6) u70 70),Z1640,Z1640⟩,Z2753⟩,⟨⟨Z190,Z3799,Z190,Z190⟩,⟨(R u85 Z1188 85),(R Z4995 u48 48),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u101 Z1889 101),Z6842,(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R u121 Z2941 121)⟩,⟨⟨Z560,Z4140,Z560,Z560⟩,⟨(R u91 Z1387 91),(R Z5285 u48 48),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R (R u44 (R Z2244 u36 36) 44) u48 48),(R (R Z7008 u6 6) u70 70),(R (R u44 (R Z2244 u36 36) 44) u48 48),(R (R u44 (R Z2244 u36 36) 44) u48 48)⟩,Z3172⟩,⟨⟨(R u111 Z763 111),(R Z4539 u56 56),(R u111 Z763 111),(R u111 Z763 111)⟩,⟨Z1527,(R Z5636 u48 48),Z1527,Z1527⟩,Z2511,Z3309⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3614,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1007,(R Z4818 u8 8),Z1007,Z1007⟩,⟨Z1656,(R (R (R Z6069 u6 6) u70 70) u104 104),Z1656,Z1656⟩,Z2799⟩,⟨⟨(R Z350 u69 69),Z3854,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1228,Z5083,Z1228,Z1228⟩,⟨(R u37 Z1959 37),(R (R Z6921 u6 6) u70 70),(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u121 Z2977 121)⟩,⟨⟨Z621,Z4256,Z621,Z621⟩,⟨(R u27 Z1403 27),(R Z5376 u36 36),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u101 Z2320 101),Z7057,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3196⟩,⟨⟨(R (R Z803 u8 8) u48 48),Z4612,(R (R Z803 u8 8) u48 48),(R (R Z803 u8 8) u48 48)⟩,⟨Z1545,(R Z5747 u56 56),Z1545,Z1545⟩,(R u18 Z2560 18),Z3351⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3651,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u85 (R Z1093 u69 69) 85),(R Z4858 u8 8),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨Z1749,(R (R Z6093 u6 6) u70 70),Z1749,Z1749⟩,Z2834⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3884,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1246,Z5125,Z1246,Z1246⟩,⟨(R (R (R (R Z2036 u8 8) u36 36) u48 48) u56 56),(R (R Z6943 u6 6) u70 70),(R (R (R (R Z2036 u8 8) u36 36) u48 48) u56 56),(R (R (R (R Z2036 u8 8) u36 36) u48 48) u56 56)⟩,(R u44 Z3066 44)⟩,⟨⟨Z681,Z4352,Z681,Z681⟩,⟨Z1470,Z5438,Z1470,Z1470⟩,⟨Z2377,Z7447,Z2377,Z2377⟩,(R Z3232 u47 47)⟩,⟨⟨Z823,Z4692,Z823,Z823⟩,⟨(R u27 Z1570 27),(R Z5786 u36 36),(R u27 Z1570 27),(R u27 Z1570 27)⟩,Z2620,Z3443⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3743,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1156,(R (R Z4894 u8 8) u56 56),Z1156,Z1156⟩,⟨Z1813,(R Z6618 u104 104),Z1813,Z1813⟩,(R (R Z2906 u104 104) u116 116)⟩,⟨⟨(R u74 Z508 74),(R Z4028 u8 8),(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R Z1330 u10 10),(R Z5176 u48 48),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2160,(R (R (R Z6988 u6 6) u70 70) u116 116),Z2160,Z2160⟩,(R u57 Z3117 57)⟩,⟨⟨Z727,(R Z4456 u56 56),Z727,Z727⟩,⟨Z1507,Z5500,Z1507,Z1507⟩,⟨(R u111 Z2426 111),(R Z7745 u104 104),(R u111 Z2426 111),(R u111 Z2426 111)⟩,(R (R Z3285 u48 48) u56 56)⟩,⟨⟨(R u18 Z898 18),(R Z4748 u8 8),(R u18 Z898 18),(R u18 Z898 18)⟩,⟨Z1617,(R Z5863 u56 56),Z1617,Z1617⟩,Z2700,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3575,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u91 Z980 91),(R Z4796 u8 8),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1644,(R (R Z6054 u6 6) u70 70),Z1644,Z1644⟩,(R (R Z2776 u38 38) u56 56)⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3813,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1194,(R Z5016 u36 36),Z1194,Z1194⟩,⟨(R u101 Z1894 101),(R (R Z6889 u6 6) u70 70),(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u121 Z2945 121)⟩,⟨⟨(R u44 Z583 44),Z4156,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u91 Z1391 91),(R Z5296 u48 48),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2276,(R (R (R Z7014 u6 6) u70 70) u104 104),Z2276,Z2276⟩,Z3177⟩,⟨⟨(R u111 Z768 111),Z4552,(R u111 Z768 111),(R u111 Z768 111)⟩,⟨Z1531,Z5661,Z1531,Z1531⟩,(R u121 Z2525 121),Z3313⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3619,(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨(R Z1036 u82 82),(R Z4827 u8 8),(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z6077 u6 6) u70 70),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2803⟩,⟨⟨Z387,Z3864,Z387,Z387⟩,⟨Z1233,Z5090,Z1233,Z1233⟩,⟨(R u37 Z1971 37),(R (R Z6926 u6 6) u70 70),(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u121 Z2981 121)⟩,⟨⟨Z643,Z4292,Z643,Z643⟩,⟨(R u91 Z1422 91),Z5385,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R (R Z2350 u38 38) u48 48),Z7119,(R (R Z2350 u38 38) u48 48),(R (R Z2350 u38 38) u48 48)⟩,Z3200⟩,⟨⟨Z810,Z4640,Z810,Z810⟩,⟨Z1549,(R Z5762 u36 36),Z1549,Z1549⟩,(R (R Z2589 u82 82) u116 116),Z3357⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3668,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u18 Z1108 18),(R (R Z4867 u8 8) u36 36),(R u18 Z1108 18),(R u18 Z1108 18)⟩,⟨Z1759,(R (R Z6097 u6 6) u70 70),Z1759,Z1759⟩,Z2841⟩,⟨⟨(R u74 Z489 74),Z3891,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨Z1250,Z5135,Z1250,Z1250⟩,⟨(R u121 Z2093 121),(R (R Z6972 u6 6) u70 70),(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z3074⟩,⟨⟨Z700,Z4380,Z700,Z700⟩,⟨Z1483,(R Z5450 u56 56),Z1483,Z1483⟩,⟨Z2381,(R Z7475 u116 116),Z2381,Z2381⟩,(R Z3237 u47 47)⟩,⟨⟨Z828,Z4708,Z828,Z828⟩,⟨(R u91 Z1584 91),(R Z5832 u56 56),(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R Z2642 u116 116),Z3449⟩⟩,⟨⟨⟨Z174,Z3749,Z174,Z174⟩,⟨(R Z1169 u21 21),(R Z4901 u8 8),(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨Z1848,(R (R Z6716 u6 6) u70 70),Z1848,Z1848⟩,(R (R Z2911 u104 104) u116 116)⟩,⟨⟨Z512,(R Z4040 u8 8),Z512,Z512⟩,⟨(R Z1355 u82 82),(R Z5187 u56 56),(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨(R Z2164 u108 108),(R (R Z6992 u6 6) u70 70),(R Z2164 u108 108),(R Z2164 u108 108)⟩,(R u121 Z3137 121)⟩,⟨⟨Z738,(R Z4476 u36 36),Z738,Z738⟩,⟨Z1511,(R Z5525 u48 48),Z1511,Z1511⟩,⟨(R u111 Z2430 111),Z7794,(R u111 Z2430 111),(R u111 Z2430 111)⟩,Z3291⟩,⟨⟨(R u18 Z906 18),(R Z4757 u8 8),(R u18 Z906 18),(R u18 Z906 18)⟩,⟨Z1622,(R (R Z5953 u6 6) u70 70),Z1622,Z1622⟩,(R u37 Z2712 37),Z3539⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3589,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u18 Z992 18),(R Z4801 u8 8),(R u18 Z992 18),(R u18 Z992 18)⟩,⟨Z1648,(R (R Z6061 u6 6) u70 70),Z1648,Z1648⟩,Z2780⟩,⟨⟨(R Z322 u8 8),Z3818,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1206,(R Z5039 u48 48),Z1206,Z1206⟩,⟨(R u101 Z1899 101),(R (R (R Z6893 u6 6) u70 70) u104 104),(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u57 Z2951 57)⟩,⟨⟨(R u74 Z592 74),Z4180,(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R u27 Z1395 27),Z5324,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u37 Z2294 37),(R (R Z7025 u6 6) u70 70),(R u37 Z2294 37),(R u37 Z2294 37)⟩,Z3181⟩,⟨⟨Z778,(R Z4568 u36 36),Z778,Z778⟩,⟨Z1535,(R Z5690 u48 48),Z1535,Z1535⟩,(R u18 Z2545 18),Z3317⟩⟩,⟨⟨⟨Z88,Z3635,Z88,Z88⟩,⟨(R (R Z1041 u82 82) u116 116),(R (R Z4842 u8 8) u48 48),(R (R Z1041 u82 82) u116 116),(R (R Z1041 u82 82) u116 116)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R (R Z6085 u6 6) u70 70) u116 116),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,Z2819⟩,⟨⟨(R (R Z403 u70 70) u104 104),Z3874,(R (R Z403 u70 70) u104 104),(R (R Z403 u70 70) u104 104)⟩,⟨Z1237,Z5099,Z1237,Z1237⟩,⟨(R u101 Z1997 101),(R (R Z6931 u6 6) u70 70),(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R Z665 u69 69),Z4308,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1426 91),(R Z5404 u56 56),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R (R Z2355 u38 38) u48 48),Z7144,(R (R Z2355 u38 38) u48 48),(R (R Z2355 u38 38) u48 48)⟩,Z3204⟩,⟨⟨Z814,(R (R Z4660 u48 48) u56 56),Z814,Z814⟩,⟨Z1553,(R (R Z5771 u36 36) u48 48),Z1553,Z1553⟩,(R (R Z2593 u82 82) u116 116),Z3385⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3692,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u85 Z1123 85),(R (R Z4883 u8 8) u48 48),(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨Z1763,(R Z6140 u104 104),Z1763,Z1763⟩,Z2855⟩,⟨⟨(R u74 Z497 74),(R Z3984 u8 8),(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5144 u56 56),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2117,(R (R (R Z6978 u6 6) u70 70) u116 116),Z2117,Z2117⟩,(R (R Z3102 u108 108) u116 116)⟩,⟨⟨Z707,(R Z4408 u56 56),Z707,Z707⟩,⟨Z1496,(R Z5470 u36 36),Z1496,Z1496⟩,⟨(R u111 Z2414 111),Z7649,(R u111 Z2414 111),(R u111 Z2414 111)⟩,(R u111 Z3251 111)⟩,⟨⟨(R u18 (R u1 Z840 1) 18),Z4724,(R u18 (R u1 Z840 1) 18),(R u18 (R u1 Z840 1) 18)⟩,⟨(R u91 Z1591 91),(R Z5844 u48 48),(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2649,Z3465⟩⟩,⟨⟨⟨Z182,Z3784,Z182,Z182⟩,⟨(R u85 Z1176 85),(R Z4945 u48 48),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R (R (R Z1869 u104 104) u108 108) u116 116),(R (R Z6722 u6 6) u70 70),(R (R (R Z1869 u104 104) u108 108) u116 116),(R (R (R Z1869 u104 104) u108 108) u116 116)⟩,(R u121 Z2931 121)⟩,⟨⟨(R u27 Z531 27),Z4076,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1378 91),(R Z5204 u56 56),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2196 u47 47),(R (R Z6998 u6 6) u70 70),(R Z2196 u47 47),(R Z2196 u47 47)⟩,(R u121 Z3144 121)⟩,⟨⟨Z753,Z4504,Z753,Z753⟩,⟨Z1515,(R Z5567 u48 48),Z1515,Z1515⟩,(R u111 Z2434 111),Z3297⟩,⟨⟨Z936,(R (R Z4780 u8 8) u56 56),Z936,Z936⟩,⟨Z1626,Z5996,Z1626,Z1626⟩,(R u101 Z2732 101),Z3546⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27709 ok27709)
