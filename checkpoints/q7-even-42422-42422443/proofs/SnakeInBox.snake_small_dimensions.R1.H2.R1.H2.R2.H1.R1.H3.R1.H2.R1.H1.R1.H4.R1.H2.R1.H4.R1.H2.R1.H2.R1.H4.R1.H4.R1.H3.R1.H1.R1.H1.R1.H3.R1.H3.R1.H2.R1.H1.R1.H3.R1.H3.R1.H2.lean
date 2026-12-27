import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s27606 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 136350717116456) (lf 90119) (lf 90119)) (node (lf 128655344107682) (lf 8265105214304626065460) (lf 128655344107682) (lf 128655344107682)) (node (lf 16376365269) (lf 1062952878165819452) (lf 16376365269) (lf 16376365269)) (node (lf 2039929) (lf 7305757414586021543962) (lf 2039929) (lf 2039929))) (node (node (lf 94568470126724) (lf 139654620758136) (lf 94568470126724) (lf 94568470126724)) (node (lf 1080969475564880044) (lf 1144050658216755320) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 3542202753600629358622) (lf 8707502788712033533960) (lf 3542202753600629358622) (lf 3542202753600629358622)) (node (lf 70927023841377) (lf 8191201142220318539824) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 12684861595) (lf 9150666010240467468316) (lf 12684861595) (lf 12684861595)) (node (lf 12819325083) (lf 738665109102297096) (lf 12819325083) (lf 12819325083)) (node (lf 57731273498665) (lf 8707502790911056789516) (lf 57731273498665) (lf 57731273498665)) (node (lf 3408249) (lf 9445795936206219739228) (lf 3408249) (lf 3408249))) (node (node (lf 99517413531813) (lf 9150666016837537234984) (lf 99517413531813) (lf 99517413531813)) (node (lf 11806208975238779568176) (lf 1112516660839645198) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 4649083970763082219598) (lf 8559982882616152113166) (lf 4649083970763082219598) (lf 4649083970763082219598)) (lf 1035935129564659776))) (node (node (node (lf 11074084997) (lf 125356003328046) (lf 11074084997) (lf 11074084997)) (node (lf 15906250925) (lf 1117009268303659066) (lf 15906250925) (lf 15906250925)) (node (lf 6443155480) (lf 999920075568562268) (lf 6443155480) (lf 6443155480)) (node (lf 16980599019) (lf 990876587799576602) (lf 16980599019) (lf 16980599019))) (node (node (lf 945853788618670227) (lf 9371810764144247308312) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 134702591025317) (lf 1135039061720793200) (lf 134702591025317) (lf 134702591025317)) (node (lf 1843297) (lf 8117306057544056471560) (lf 1843297) (lf 1843297)) (node (lf 70926620958785) (lf 8560289146082511536176) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 10671579279) (lf 8412499016312405999656) (lf 10671579279) (lf 10671579279)) (node (lf 35738221912093) (lf 1112511162878771208) (lf 35738221912093) (lf 35738221912093)) (node (lf 136905372803301) (lf 8117306059743079727116) (lf 136905372803301) (lf 136905372803301)) (lf 13087801408)) (node (node (lf 6912598055) (lf 9298023798844391161900) (lf 6912598055) (lf 6912598055)) (node (lf 1728707) (lf 84669777731610) (lf 1728707) (lf 1728707)) (node (lf 16175177961) (lf 8191147080333092323342) (lf 16175177961) (lf 16175177961)) (lf 131955624009840))) (node (node (node (lf 11208351879) (lf 136352327729216) (lf 11208351879) (lf 11208351879)) (node (lf 130304812884109) (lf 9150593972437638709312) (lf 130304812884109) (lf 130304812884109)) (node (lf 9224371956933029675162) (lf 127555362209896) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141304224768221) (lf 8707655926492527198244) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 14429708439) (lf 6641584557038233780252) (lf 14429708439) (lf 14429708439)) (node (lf 1564839) (lf 9372026976508780085344) (lf 1564839) (lf 1564839)) (node (lf 15504023779) (lf 8191201120230085984264) (lf 15504023779) (lf 15504023779)) (node (lf 141303956250817) (lf 8560280145480326545468) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 12953313433) (lf 8412580081105698816040) (lf 12953313433) (lf 12953313433)) (node (lf 106115557138589) (lf 806229005090111500) (lf 106115557138589) (lf 106115557138589)) (node (lf 8255299691) (lf 8191201122429109239820) (lf 8255299691) (lf 8255299691)) (lf 1116999920173121560)) (node (node (lf 89464347826477860678582308) (lf 9371981911925203976236) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 15638012041) (lf 1044925281490239524) (lf 15638012041) (lf 15638012041)) (node (lf 2023651) (lf 8191345238716696985614) (lf 2023651) (lf 2023651)) (lf 1117018065000661092))) (node (node (node (lf 900803497552822404) (lf 17047388286) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 35737416622121) (lf 1008923977697722454) (lf 35737416622121) (lf 35737416622121)) (node (lf 139103322218709) (lf 6936606350433440595976) (lf 139103322218709) (lf 139103322218709)) (node (lf 9335178535360133824700) (lf 8560280132286187012132) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 981871590655615122) (lf 7084387479601361141788) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12416622745) (lf 9372081028500401651824) (lf 12416622745) (lf 12416622745)) (node (lf 9003074085041039229092) (lf 999873891449683976) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3408183) (lf 8707854103567829532742) (lf 3408183) (lf 3408183))) (node (node (lf 1859747) (lf 8412679160297501147176) (lf 1859747) (lf 1859747)) (node (lf 8523341883) (lf 98415686828044) (lf 8523341883) (lf 8523341883)) (node (lf 139104396091627) (lf 8560289126291302236172) (lf 139104396091627) (lf 139104396091627)) (lf 1080971124496269356)) (node (node (lf 128104984289417) (lf 1080973873409556526) (lf 128104984289417) (lf 128104984289417)) (node (lf 16107962568) (lf 999897535378866224) (lf 16107962568) (lf 16107962568)) (node (lf 16712114389) (lf 6936714446720102334490) (lf 16712114389) (lf 16712114389)) (lf 117658348077086)))) (node (node (node (node (lf 1106053) (lf 117659287601196) (lf 1106053) (lf 1106053)) (node (lf 26941055082509) (lf 9298167918430513791028) (lf 26941055082509) (lf 26941055082509)) (node (lf 122609976631495) (lf 135802303397948) (lf 122609976631495) (lf 122609976631495)) (node (lf 113643749955258445950943288) (lf 8707709964190497603610) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 351306060709052422) (lf 954855490180153368) (lf 351306060709052422) (lf 351306060709052422)) (node (lf 434227) (lf 1080981572541087830) (lf 434227) (lf 434227)) (node (lf 123710025195679) (lf 6493947543058389352456) (lf 123710025195679) (lf 123710025195679)) (node (lf 70927023808577) (lf 9445579739234849751088) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 121508719730843) (lf 9372080982320913285148) (lf 121508719730843) (lf 121508719730843)) (node (lf 35738222026805) (lf 792708304630841352) (lf 35738222026805) (lf 35738222026805)) (node (lf 66528037642341) (lf 6493947545257412608012) (lf 66528037642341) (lf 66528037642341)) (node (lf 3391869) (lf 1153043558988365918) (lf 3391869) (lf 3391869))) (node (node (lf 125905424130181) (lf 900815594528817196) (lf 125905424130181) (lf 125905424130181)) (node (lf 12953575601) (lf 1152999578522771470) (lf 12953575601) (lf 12953575601)) (node (lf 4649083970762813587502) (lf 6493992582353198022670) (lf 4649083970762813587502) (lf 4649083970762813587502)) (lf 1144021520621748288))) (node (node (node (lf 1006706695) (lf 105565196386356) (lf 1006706695) (lf 1006706695)) (node (lf 12684992653) (lf 9150620990736868098106) (lf 12684992653) (lf 12684992653)) (node (lf 6376104027) (lf 1112516666074136668) (lf 6376104027) (lf 6376104027)) (node (lf 17114816731) (lf 999883787054333978) (lf 17114816731) (lf 17114816731))) (node (node (lf 3489857554) (lf 1117002668952191000) (lf 3489857554) (lf 3489857554)) (node (lf 1098981675520925874) (lf 8486511197877514797142) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 8657838173) (lf 738665113061720072) (lf 8657838173) (lf 8657838173)) (node (lf 141304359002353) (lf 8707908134668730171440) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 14966579351) (lf 7084360464600666636328) (lf 14966579351) (lf 14966579351)) (node (lf 68723570810925) (lf 1062947927477813256) (lf 68723570810925) (lf 68723570810925)) (node (lf 128108474212521) (lf 738667312084975628) (lf 128108474212521) (lf 128108474212521)) (lf 15033983072)) (node (node (lf 11745419427) (lf 1008922876307046444) (lf 11745419427) (lf 11745419427)) (node (lf 47284235067398) (lf 806241101328810020) (lf 47284235067398) (lf 47284235067398)) (node (lf 16175177905) (lf 9445525677347623534606) (lf 16175177905) (lf 16175177905)) (lf 1035945575126450262))) (node (node (node (lf 7305658333200028598407) (lf 15034024032) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11142112670088899641358) (lf 9371972915721065496640) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 68725718605853) (lf 1153049056546578536) (lf 68725718605853) (lf 68725718605853)) (node (lf 141304224719069) (lf 8191201135623248773156) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10268893321) (lf 8412471988117571960860) (lf 10268893321) (lf 10268893321)) (node (lf 2023591) (lf 8855473108646722584676) (lf 2023591) (lf 2023591)) (node (lf 8634112179769926238370) (lf 9445579717244617195528) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 9482770504547611443392) (lf 8560289152679581302844) (lf 9482770504547611443392) (lf 9482770504547611443392))) (node (node (lf 15100780697) (lf 9371810772940340330536) (lf 15100780697) (lf 15100780697)) (node (lf 139100905971885) (lf 1112485874379390988) (lf 139100905971885) (lf 139100905971885)) (node (lf 1925347) (lf 9445579719443640451084) (lf 1925347) (lf 1925347)) (lf 116561320050716)) (node (node (lf 128104447402149) (lf 6862999539014284247086) (lf 128104447402149) (lf 128104447402149)) (node (lf 58280156708874) (lf 98417297440804) (lf 58280156708874) (lf 58280156708874)) (node (lf 2056403) (lf 9445723835731228196878) (lf 2056403) (lf 2056403)) (lf 1135039060579942512))) (node (node (node (lf 106507) (lf 126458870415456) (lf 106507) (lf 106507)) (node (lf 504438345926295596) (lf 1117015866312949856) (lf 504438345926295596) (lf 504438345926295596)) (node (lf 1008927827197329564) (lf 8559919828922833928200) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 69827243663455) (lf 8560289139485441769508) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 1286173) (lf 1008922875233304604) (lf 1286173) (lf 1286173)) (node (lf 16711688377) (lf 135802302988339) (lf 16711688377) (lf 16711688377)) (node (lf 1099008067021611172) (lf 9445777875628221857800) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3391803) (lf 9445732873716808532038) (lf 3391803) (lf 3391803))) (node (node (lf 55528357437477) (lf 9150593959243499175976) (lf 55528357437477) (lf 55528357437477)) (node (lf 12953575611) (lf 738668407637180430) (lf 12953575611) (lf 12953575611)) (node (lf 132507057823917) (lf 8707908114877520871436) (lf 132507057823917) (lf 132507057823917)) (lf 1135014320159031342)) (node (node (lf 8560081976655523119240) (lf 9298276001523035996206) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 16107962568) (lf 1044931878560006192) (lf 16107962568) (lf 16107962568)) (node (lf 16980549813) (lf 8560027925209495666714) (lf 16980549813) (lf 16980549813)) (lf 139648580960286)))) (node (node (node (node (lf 1204359) (lf 136350985551916) (lf 1204359) (lf 1204359)) (node (lf 59926672416781) (lf 9150620987438333214772) (lf 59926672416781) (lf 59926672416781)) (node (lf 1108003719927611542) (lf 990900781685899334) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 9445854497302812360888) (lf 8191246166121964421146) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10604372102) (lf 9371702677753190219800) (lf 10604372102) (lf 10604372102)) (node (lf 1482931) (lf 1080987070099226720) (lf 1482931) (lf 1482931)) (node (lf 122610245099679) (lf 8191047997842755108872) (lf 122610245099679) (lf 122610245099679)) (node (lf 70926889590897) (lf 8707755012281399296048) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 121508719730829) (lf 6641602578033813061672) (lf 121508719730829) (lf 121508719730829)) (node (lf 33539064504365) (lf 846751500763291656) (lf 33539064504365) (lf 33539064504365)) (node (lf 540493534982881380) (lf 8191048000041778364428) (lf 540493534982881380) (lf 540493534982881380)) (lf 3383707)) (node (node (lf 6641602578041397330052) (lf 8412526040109193527340) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12953559217) (lf 792718200235491354) (lf 12953559217) (lf 12953559217)) (node (lf 62129856946225) (lf 8191093037137563779086) (lf 62129856946225) (lf 62129856946225)) (lf 131954818703472))) (node (node (node (lf 4764852231) (lf 14228602938) (lf 4764852231) (lf 4764852231)) (node (lf 97318390243469) (lf 963886881375436864) (lf 97318390243469) (lf 97318390243469)) (node (lf 14832853203) (lf 1153042459476590643) (lf 14832853203) (lf 14832853203)) (node (lf 2072701) (lf 9445777885523826507802) (lf 2072701) (lf 2072701))) (node (node (lf 5838725143) (lf 1080980469002928152) (lf 5838725143) (lf 5838725143)) (node (lf 1515699) (lf 9298194958719975735382) (lf 1515699) (lf 1515699)) (node (lf 17248821471) (lf 8117360100739585015816) (lf 17248821471) (lf 17248821471)) (node (lf 141304358904001) (lf 1153018270220927024) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 122606218076303) (lf 9150395800859894513704) (lf 122606218076303) (lf 122606218076303)) (node (lf 106115557187765) (lf 98415418392584) (lf 106115557187765) (lf 106115557187765)) (node (lf 136904835670185) (lf 8117360102938608271372) (lf 136904835670185) (lf 136904835670185)) (lf 16913031292)) (node (node (lf 15503515783) (lf 8412679162496524402732) (lf 15503515783) (lf 15503515783)) (node (lf 1035945575462789314) (lf 891802890870874148) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 17248952497) (lf 8560136005003482988558) (lf 17248952497) (lf 17248952497)) (lf 1026943873429831776))) (node (node (node (lf 2684428294) (lf 17047289982) (lf 2684428294) (lf 2684428294)) (node (lf 11879702671) (lf 9298276011418640646208) (lf 11879702671) (lf 11879702671)) (node (lf 558499136593936412) (lf 135805524623468) (lf 558499136593936412) (lf 558499136593936412)) (node (lf 139104664527069) (lf 9445579732637779984420) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 32437673631771) (lf 6641602571436743295004) (lf 32437673631771) (lf 32437673631771)) (node (lf 3825639465) (lf 9372063007504822370404) (lf 3825639465) (lf 3825639465)) (node (lf 7047258149) (lf 891787500392595464) (lf 7047258149) (lf 7047258149)) (node (lf 3375401) (lf 8707908141265799938108) (lf 3375401) (lf 3375401))) (node (node (lf 123155906789528) (lf 1117002670025932840) (lf 123155906789528) (lf 123155906789528)) (node (lf 9298023808194401697948) (lf 990890333708189708) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 68727060930661) (lf 8707754992490189996044) (lf 68727060930661) (lf 68727060930661)) (lf 1080971123556745246)) (node (node (lf 101716705222821) (lf 9297969756748374245422) (lf 101716705222821) (lf 101716705222821)) (node (lf 15705260226) (lf 846775148047990832) (lf 15705260226) (lf 15705260226)) (node (lf 1728691) (lf 9445732842930482954254) (lf 1728691) (lf 1728691)) (lf 1144052856904466556))) (node (node (node (lf 1879154698) (lf 131956697071716) (lf 1879154698) (lf 1879154698)) (node (lf 132503030849709) (lf 1117018065336205412) (lf 132503030849709) (lf 132503030849709)) (node (lf 1826911) (lf 5682236760618164142088) (lf 1826911) (lf 1826911)) (node (lf 1153061709118619870) (lf 8707908128071660404772) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 33537051025421) (lf 9150593952646429409308) (lf 33537051025421) (lf 33537051025421)) (node (lf 9150449853405299277976) (lf 806221308240166920) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 1108013067185963206) (lf 5682236762817187397644) (lf 1108013067185963206) (lf 1108013067185963206)) (node (lf 3408193) (lf 8560289170271767347292) (lf 3408193) (lf 3408193))) (node (node (lf 450388552724029474) (lf 8855464068462118993960) (lf 450388552724029474) (lf 450388552724029474)) (node (lf 12819325103) (lf 1112485874513608718) (lf 12819325103) (lf 12819325103)) (node (lf 1080994218402152620) (lf 9445795892225754628108) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 1116999922052169780)) (node (node (lf 11745468579) (lf 8265006135112823734324) (lf 11745468579) (lf 11745468579)) (node (lf 14295916691) (lf 891816092325429308) (lf 14295916691) (lf 14295916691)) (node (lf 991351) (lf 6936768489915630878746) (lf 991351) (lf 991351)) (lf 105564391079976)))) (node (node (node (node (lf 1597587) (lf 102266258800686) (lf 1597587) (lf 1597587)) (node (lf 59927477723149) (lf 9150449853951027707962) (lf 59927477723149) (lf 59927477723149)) (node (lf 6510272537) (lf 1044943977214443590) (lf 6510272537) (lf 6510272537)) (node (lf 8523849851) (lf 9445624763136495632410) (lf 8523849851) (lf 8523849851))) (node (node (lf 1204243) (lf 954865385784950808) (lf 1204243) (lf 1204243)) (node (lf 1482805) (lf 1117018066141511780) (lf 1482805) (lf 1482805)) (node (lf 1008928926708973726) (lf 9445426594857286320136) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 70926889525313) (lf 8560280138883256778800) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 52228882882575) (lf 9297933724652820332584) (lf 52228882882575) (lf 52228882882575)) (node (lf 68723570860061) (lf 1112497968739041288) (lf 68723570860061) (lf 68723570860061)) (node (lf 132506789404901) (lf 9445426597056309575692) (lf 132506789404901) (lf 132506789404901)) (lf 13087522846)) (node (node (lf 8412526040113556504708) (lf 8412553061706957799468) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 17248559289) (lf 1112510064575086618) (lf 17248559289) (lf 17248559289)) (node (lf 70926084186217) (lf 9445471634152094990350) (lf 70926084186217) (lf 70926084186217)) (lf 117661972848726))) (node (node (node (lf 10134560903) (lf 123158187999296) (lf 10134560903) (lf 10134560903)) (node (lf 130304007577741) (lf 1144030866470584384) (lf 130304007577741) (lf 130304007577741)) (node (lf 16846151899) (lf 122057804071006) (lf 16846151899) (lf 16846151899)) (node (lf 68726792364093) (lf 7305703376888051138596) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14429659287) (lf 9298167903037351002136) (lf 14429659287) (lf 14429659287)) (node (lf 2023609) (lf 9298185957018279116896) (lf 2023609) (lf 2023609)) (node (lf 1843421) (lf 792708308590264328) (lf 1843421) (lf 1843421)) (node (lf 141304224686305) (lf 8707755018878469062716) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 8191210140077751713934) (lf 8412553059507934543912) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 103916399665309) (lf 639588116323221516) (lf 103916399665309) (lf 103916399665309)) (node (lf 9150666052578913616040) (lf 792710507613519884) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 963877532842246168)) (node (node (lf 57727649128485) (lf 8855464070661142249516) (lf 57727649128485) (lf 57727649128485)) (node (lf 1035945575395639430) (lf 990890335318802468) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 2056437) (lf 8117459183229922230286) (lf 2056437) (lf 2056437)) (lf 1117015865977405536))) (node (node (node (lf 110512261111943) (lf 15436775526) (lf 110512261111943) (lf 110512261111943)) (node (lf 12819226767) (lf 125358554284132) (lf 12819226767) (lf 12819226767)) (node (lf 123709890977949) (lf 5239505895649074839560) (lf 123709890977949) (lf 123709890977949)) (node (lf 9445872513900345131228) (lf 8707755005684329529380) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 102815008792731) (lf 6862999529118679597084) (lf 102815008792731) (lf 102815008792731)) (node (lf 8120639529) (lf 9298276032309361573990) (lf 8120639529) (lf 8120639529)) (node (lf 134706081112293) (lf 990866692194926600) (lf 134706081112293) (lf 134706081112293)) (node (lf 3375413) (lf 9445795918614033694780) (lf 3375413) (lf 3375413))) (node (node (lf 11208532131) (lf 1026937274548125736) (lf 11208532131) (lf 11208532131)) (node (lf 4362592303) (lf 1044933529236733964) (lf 4362592303) (lf 4362592303)) (node (lf 558507933760831532) (lf 8560280119092047478796) (lf 558507933760831532) (lf 558507933760831532)) (lf 1008913530189774888)) (node (node (lf 128105521160357) (lf 8486367060699206123566) (lf 128105521160357) (lf 128105521160357)) (node (lf 7449862223) (lf 1112497971423395888) (lf 7449862223) (lf 7449862223)) (node (lf 8121131061) (lf 1062927584767868942) (lf 8121131061) (lf 8121131061)) (lf 123155772080156))) (node (node (node (lf 94568470126724) (lf 139653412798566) (lf 94568470126724) (lf 94568470126724)) (node (lf 132503030833321) (lf 1117019164847833190) (lf 132503030833321) (lf 132503030833321)) (node (lf 69825364451415) (lf 7305550239107557474312) (lf 69825364451415) (lf 69825364451415)) (node (lf 1148555360443547838) (lf 9445795905419894161444) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 6241361933) (lf 9150611967044938924060) (lf 6241361933) (lf 6241361933)) (node (lf 12819341499) (lf 806222407751811080) (lf 12819341499) (lf 12819341499)) (node (lf 1108012517094375590) (lf 7305550241306580729868) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3482023) (lf 8707908158857985982556) (lf 3482023) (lf 3482023))) (node (node (lf 99517145063587) (lf 8855473075661373751336) (lf 99517145063587) (lf 99517145063587)) (node (lf 17114325167) (lf 990869989521514510) (lf 17114325167) (lf 17114325167)) (node (lf 62129856929839) (lf 6936669404126758780942) (lf 62129856929839) (lf 62129856929839)) (lf 1144021520219095098)) (node (node (lf 15772115119) (lf 9298023803242437673012) (lf 15772115119) (lf 15772115119)) (node (lf 134155184283858) (lf 1112510066856788028) (lf 134155184283858) (lf 134155184283858)) (node (lf 2040055) (lf 8560081968405024210970) (lf 2040055) (lf 2040055)) (lf 123156577386536))))) (node (node (node (node (node (lf 155655) (lf 138549740404776) (lf 155655) (lf 155655)) (node (lf 128655344124066) (lf 8855401024664405458996) (lf 128655344124066) (lf 128655344124066)) (node (lf 1761367) (lf 1112518862949941308) (lf 1761367) (lf 1761367)) (node (lf 8121131113) (lf 8117414153830718210074) (lf 8121131113) (lf 8121131113))) (node (node (lf 1171471) (lf 139654889193596) (lf 1171471) (lf 1171471)) (node (lf 1080969475564880040) (lf 1008923978503028822) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 4649011904371877330974) (lf 639585921259388936) (lf 4649011904371877330974) (lf 4649011904371877330974)) (node (lf 70927023841345) (lf 8560136023695180660784) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 14832345243) (lf 9298239962830412316700) (lf 14832345243) (lf 14832345243)) (node (lf 16845856923) (lf 806234502379896840) (lf 16845856923) (lf 16845856923)) (node (lf 66528037642343) (lf 639588120282644492) (lf 66528037642343) (lf 66528037642343)) (node (lf 3449251) (lf 9445777922907221852254) (lf 3449251) (lf 3449251))) (node (node (lf 95119098552453) (lf 9372026945722454507560) (lf 95119098552453) (lf 95119098552453)) (node (lf 96718788228421268288241712) (lf 1062947927880466446) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 4649083970763082219566) (lf 8707556835206096961550) (lf 4649083970763082219566) (lf 4649083970763082219566)) (lf 1080971125838446656))) (node (node (node (lf 11074117765) (lf 136351119769646) (lf 11074117765) (lf 11074117765)) (node (lf 12684992677) (lf 8265105217603160948794) (lf 12684992677) (lf 12684992677)) (node (lf 8053768216) (lf 1044956066809086003) (lf 8053768216) (lf 8053768216)) (node (lf 16980599003) (lf 9445723842328297963546) (lf 16980599003) (lf 16980599003))) (node (node (lf 1946361875) (lf 116561655562264) (lf 1946361875) (lf 1946361875)) (node (lf 134702859460773) (lf 1144046260975550576) (lf 134702859460773) (lf 134702859460773)) (node (lf 6510338141) (lf 8191093033839028895752) (lf 6510338141) (lf 6510338141)) (node (lf 70926084087873) (lf 8707863098672456384560) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 12819095707) (lf 9150368779262130241576) (lf 12819095707) (lf 12819095707)) (node (lf 68723839311917) (lf 1044933528968298504) (lf 68723839311917) (lf 68723839311917)) (node (lf 132506789388489) (lf 8191093036038052151308) (lf 132506789388489) (lf 132506789388489)) (lf 1638595)) (node (node (lf 11342766243) (lf 1026930677746794540) (lf 11342766243) (lf 11342766243)) (node (lf 1859779) (lf 98416626352154) (lf 1859779) (lf 1859779)) (node (lf 132507057856689) (lf 8560081961807954444302) (lf 132507057856689) (lf 132507057856689)) (lf 136353670520952))) (node (node (node (lf 13355835527) (lf 138551351017536) (lf 13355835527) (lf 13355835527)) (node (lf 8707709976289488437388) (lf 9298167925027583557696) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1810525) (lf 135805256188008) (lf 1810525) (lf 1810525)) (node (lf 139105067180253) (lf 792723701753053220) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 14429642887) (lf 6862945485923151052828) (lf 14429642887) (lf 14429642887)) (node (lf 1564823) (lf 9298276029010826690656) (lf 1564823) (lf 1564823)) (node (lf 15772459235) (lf 8560136001704948105224) (lf 15772459235) (lf 15772459235)) (node (lf 141303419248833) (lf 8707854098070271393852) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 15100797081) (lf 8486367057400671240232) (lf 15100797081) (lf 15100797081)) (node (lf 139101174472885) (lf 1112473779751305228) (lf 139101174472885) (lf 139101174472885)) (node (lf 15906726115) (lf 8560136003903971360780) (lf 15906726115) (lf 15906726115)) (lf 878294296783290396)) (node (node (lf 89464347826474012186542088) (lf 9150666019036560490540) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 127556839325832) (lf 1062947929356861476) (lf 127556839325832) (lf 127556839325832)) (node (lf 2023635) (lf 8560280120191559106574) (lf 2023635) (lf 2023635)) (lf 1117019164512288870))) (node (node (node (lf 900812293645844612) (lf 123159664394326) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 35737416605737) (lf 1026938376207237206) (lf 35737416605737) (lf 35737416605737)) (node (lf 123709890928797) (lf 7305541231908302716936) (lf 123709890928797) (lf 123709890928797)) (node (lf 9445872510601273245884) (lf 8707854084876131860516) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 981886983952629915) (lf 8412553052910864777244) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 16711622837) (lf 135798813253640) (lf 16711622837) (lf 16711622837)) (node (lf 1062977070778040484) (lf 9445732839631948070920) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3424567) (lf 990900777055387718) (lf 3424567) (lf 3424567))) (node (node (lf 1351717) (lf 8486466136592473571368) (lf 1351717) (lf 1351717)) (node (lf 4228243487) (lf 135799082172428) (lf 4228243487) (lf 4228243487)) (node (lf 132507057873069) (lf 8707863078881247084556) (lf 132507057873069) (lf 132507057873069)) (lf 878307492130979886)) (node (node (lf 128105521160329) (lf 1117002670428586030) (lf 128105521160329) (lf 128105521160329)) (node (lf 1835208) (lf 1112511165563125808) (lf 1835208) (lf 1835208)) (node (lf 16712114357) (lf 7305649328194964455450) (lf 16712114357) (lf 16712114357)) (lf 123155906297886)))) (node (node (node (node (lf 1204357) (lf 123156845821996) (lf 1204357) (lf 1204357)) (node (lf 59926672416805) (lf 9150611980239078457396) (lf 59926672416805) (lf 59926672416805)) (node (lf 122609976533143) (lf 1153024867290284083) (lf 122609976533143) (lf 122609976533143)) (node (lf 136905641238713) (lf 846761399723458586) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 351306061715726346) (lf 7895963151853741735960) (lf 351306061715726346) (lf 351306061715726346)) (node (lf 483379) (lf 1117010369560117334) (lf 483379) (lf 483379)) (node (lf 140202833862871) (lf 6936669400828223897608) (lf 140202833862871) (lf 140202833862871)) (node (lf 70927023743073) (lf 8117459201921619902512) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 12684861581) (lf 954855490582806558) (lf 12684861581) (lf 12684861581)) (node (lf 35738222026797) (lf 806241099449761800) (lf 35738222026797) (lf 35738222026797)) (node (lf 62129454227497) (lf 6936669403027247153164) (lf 62129454227497) (lf 62129454227497)) (node (lf 3416479) (lf 1062977062791118952) (lf 3416479) (lf 3416479))) (node (node (lf 99517413499013) (lf 8412499018511429255212) (lf 99517413499013) (lf 99517413499013)) (node (lf 17248559295) (lf 1153019920428040206) (lf 17248559295) (lf 17248559295)) (node (lf 1974385) (lf 6936714440123032567822) (lf 1974385) (lf 1974385)) (lf 14228717579))) (node (node (node (lf 4764803079) (lf 14228553780) (lf 4764803079) (lf 4764803079)) (node (lf 15906349229) (lf 9298239979323086733370) (lf 15906349229) (lf 15906349229)) (node (lf 6241869851) (lf 1062970470351863900) (lf 6241869851) (lf 6241869851)) (node (lf 17114816699) (lf 9445732849527552720922) (lf 17114816699) (lf 17114816699))) (node (node (lf 3489890322) (lf 963886878691082264) (lf 3489890322) (lf 3489890322)) (node (lf 1098979476296319140) (lf 9150593984532266614870) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 15101321437) (lf 9445471630853560107016) (lf 15101321437) (lf 15101321437)) (node (lf 141304359002305) (lf 1044931877956026416) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 12819095695) (lf 7896017203845363302440) (lf 12819095695) (lf 12819095695)) (node (lf 68723570810909) (lf 1062924286836965384) (lf 68723570810909) (lf 68723570810909)) (node (lf 136905372803273) (lf 9445471633052583362572) (lf 136905372803273) (lf 136905372803273)) (lf 15302418532)) (node (node (lf 15503515811) (lf 1026937274816561196) (lf 15503515811) (lf 15503515811)) (node (lf 56080328089606) (lf 792723702357032996) (lf 56080328089606) (lf 56080328089606)) (node (lf 17248952553) (lf 7305757407988951777294) (lf 17248952553) (lf 17248952553)) (lf 1080981571400237142))) (node (node (node (lf 1122313) (lf 15302459492) (lf 1122313) (lf 1122313)) (node (lf 11142328850567662002214) (lf 9371981922920320254016) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 68725987057693) (lf 1153057309863182440) (lf 68725987057693) (lf 68725987057693)) (node (lf 141304224653533) (lf 8560136017098110894116) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 12416393353) (lf 8486258964412544385052) (lf 12416393353) (lf 12416393353)) (node (lf 2023575) (lf 9150621013826612281444) (lf 2023575) (lf 2023575)) (node (lf 1876069) (lf 8117459179931387346952) (lf 1876069) (lf 1876069)) (node (lf 9482761497348356702400) (lf 8707863105269526151228) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 15101075613) (lf 1026930677478359080) (lf 15101075613) (lf 15101075613)) (node (lf 139100905971869) (lf 846775145632071692) (lf 139100905971869) (lf 139100905971869)) (node (lf 2056427) (lf 8117459182130410602508) (lf 2056427) (lf 2056427)) (lf 1080971123422527516)) (node (node (lf 97318121824393) (lf 7084360467899201519662) (lf 97318121824393) (lf 97318121824393)) (node (lf 1794243) (lf 135800692785188) (lf 1794243) (lf 1794243)) (node (lf 2056371) (lf 8560289127390813863950) (lf 2056371) (lf 2056371)) (lf 1144046259834699888))) (node (node (node (lf 122891) (lf 136354475212896) (lf 122891) (lf 122891)) (node (lf 504438345926295592) (lf 1135030264822464608) (lf 504438345926295592) (lf 504438345926295592)) (node (lf 1135030266232520860) (lf 8707493781512778776584) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 115457138711704186634747966) (lf 8707863092075386617892) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 1946378253) (lf 1026937273742819356) (lf 1946378253) (lf 1946378253)) (node (lf 12416524441) (lf 135802974158899) (lf 12416524441) (lf 12416524441)) (node (lf 1892455) (lf 1062924286232985608) (lf 1892455) (lf 1892455)) (node (lf 3506491) (lf 8707908146763358076998) (lf 3506491) (lf 3506491))) (node (node (lf 55528894308389) (lf 9298167911833444024360) (lf 55528894308389) (lf 55528894308389)) (node (lf 12953575599) (lf 806234502782550030) (lf 12953575599) (lf 12953575599)) (node (lf 139104396091565) (lf 1044912086746726412) (lf 139104396091565) (lf 139104396091565)) (lf 116561320247348)) (node (node (lf 8560118005452542083208) (lf 7084387492795500675124) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 49483795292178) (lf 1062947930162167856) (lf 49483795292178) (lf 49483795292178)) (node (lf 16443547861) (lf 8707601877799440515098) (lf 16443547861) (lf 16443547861)) (lf 94569274638376)))) (node (node (node (node (lf 1335431) (lf 138550008840236) (lf 1335431) (lf 1335431)) (node (lf 33538124849165) (lf 9298239976024551850036) (lf 33538124849165) (lf 33538124849165)) (node (lf 1108007568553853078) (lf 1112510067527876678) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1153058410315284664) (lf 8560181047596826542106) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 11678113926) (lf 954857689203441688) (lf 11678113926) (lf 11678113926)) (node (lf 1532083) (lf 1117015867118256224) (lf 1532083) (lf 1532083)) (node (lf 140202699612319) (lf 8559982879317617229832) (lf 140202699612319) (lf 140202699612319)) (node (lf 70926889590881) (lf 891809490625151024) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 990895282651873420) (lf 8264916056523206393896) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 33539064504349) (lf 846775145363636232) (lf 33539064504349) (lf 33539064504349)) (node (lf 504460889471877160) (lf 8559982881516640485388) (lf 504460889471877160) (lf 504460889471877160)) (lf 3539327)) (node (node (lf 8412526040113757855906) (lf 9150395803058917769260) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 141300197728433) (lf 806241100657721370) (lf 141300197728433) (lf 141300197728433)) (node (lf 70926084202601) (lf 8560027918612425900046) (lf 70926084202601) (lf 70926084202601)) (lf 136352865214584))) (node (node (node (lf 4764917767) (lf 123157785346106) (lf 4764917767) (lf 4764917767)) (node (lf 130304007577765) (lf 1008922877649223744) (lf 130304007577765) (lf 130304007577765)) (node (lf 16846135515) (lf 1153057309057876060) (lf 16846135515) (lf 16846135515)) (node (lf 70926889492573) (lf 1062934181837635610) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 10268893331) (lf 1117009266021957656) (lf 10268893331) (lf 10268893331)) (node (lf 1564857) (lf 9371981935014948159574) (lf 1564857) (lf 1564857)) (node (lf 1843423) (lf 8191147077034557440008) (lf 1843423) (lf 1843423)) (node (lf 141304224751857) (lf 8117459208518689669180) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 122608365592731) (lf 9297969753449839362088) (lf 122608365592731) (lf 122608365592731)) (node (lf 106115557187757) (lf 135798813736968) (lf 106115557187757) (lf 106115557187757)) (node (lf 9150666052579048063144) (lf 8191147079233580695564) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 17047249022)) (node (node (lf 8486285992611741450374) (lf 8412724198492798189612) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 963880284776317062) (lf 891811143516471332) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1153054011597586608) (lf 8707709957593427836942) (lf 1153054011597586608) (lf 1153054011597586608)) (lf 1035951072684589152))) (node (node (node (lf 21991843241990) (lf 14363033686) (lf 21991843241990) (lf 21991843241990)) (node (lf 97318524477583) (lf 9372062987713613070400) (lf 97318524477583) (lf 97318524477583)) (node (lf 68175962783772) (lf 1153051258992459884) (lf 68175962783772) (lf 68175962783772)) (node (lf 139104664527037) (lf 8117459195324550135844) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 3320549056651515281418) (lf 6862963500321660567580) (lf 3320549056651515281418) (lf 3320549056651515281418)) (node (lf 8120639541) (lf 9372081021903331885156) (lf 8120639541) (lf 8120639541)) (node (lf 7315693605) (lf 8191345235418162102280) (lf 7315693605) (lf 7315693605)) (node (lf 3457321) (lf 1044938475025793084) (lf 3457321) (lf 3457321))) (node (node (lf 123158188507292) (lf 1144024267790204968) (lf 123158188507292) (lf 123158188507292)) (node (lf 9298023808194401632412) (lf 1112510063635562508) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 68726792429613) (lf 891789699415851020) (lf 68726792429613) (lf 68726792429613)) (lf 1116999920575774750)) (node (node (lf 97318121808009) (lf 7084387489496965791790) (lf 97318121808009) (lf 97318121808009)) (node (lf 6375989319) (lf 1112492473865175088) (lf 6375989319) (lf 6375989319)) (node (lf 9224480056518695862450) (lf 8707908115977032499214) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 14228324376))) (node (node (node (lf 2952896522) (lf 136354743648356) (lf 2952896522) (lf 2952896522)) (node (lf 106114751783081) (lf 1135032463845720164) (lf 106114751783081) (lf 106114751783081)) (node (lf 69825498701911) (lf 6051171642093026263048) (lf 69825498701911) (lf 69825498701911)) (node (lf 1153061709118619838) (lf 1044925280886259748) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 51129237069837) (lf 9298167905236374257692) (lf 51129237069837) (lf 51129237069837)) (node (lf 1531963) (lf 630578722608611336) (lf 1531963) (lf 1531963)) (node (lf 1108013067185963174) (lf 6051171644292049518604) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3522881) (lf 8707863122861712195676) (lf 3522881) (lf 3522881))) (node (node (lf 450388552992464930) (lf 9150611973642008690728) (lf 450388552992464930) (lf 450388552992464930)) (node (lf 12819325087) (lf 846754799298174990) (lf 12819325087) (lf 12819325087)) (node (lf 1135039063399415980) (lf 1152998479011627020) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 1144021519816441908)) (node (node (lf 12550791341) (lf 8412580087702768582708) (lf 12550791341) (lf 12550791341)) (node (lf 14698602707) (lf 1112497972228702268) (lf 14698602707) (lf 14698602707)) (node (lf 1040503) (lf 7305703371390492999706) (lf 1040503) (lf 1040503)) (lf 13423149096)))) (node (node (node (node (lf 1597603) (lf 13423198254) (lf 1597603) (lf 1597603)) (node (lf 11879686309) (lf 9298023806540972556346) (lf 11879686309) (lf 11879686309)) (node (lf 8120885273) (lf 1062958375723958342) (lf 8120885273) (lf 8120885273)) (node (lf 8389615675) (lf 8191345245313766752282) (lf 8389615675) (lf 8389615675))) (node (node (lf 221203) (lf 954868684319883288) (lf 221203) (lf 221203)) (node (lf 4094074917) (lf 1135032464651026532) (lf 4094074917) (lf 4094074917)) (node (lf 1144037465621479582) (lf 6493992579054663139336) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 70926889394241) (lf 8707854091473201627184) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 52231030431759) (lf 9371720700947792756776) (lf 52231030431759) (lf 52231030431759)) (node (lf 35738221977645) (lf 990866690986631176) (lf 35738221977645) (lf 35738221977645)) (node (lf 136905372803303) (lf 6493992581253686394892) (lf 136905372803303) (lf 136905372803303)) (lf 13087604776)) (node (node (lf 8412526040113757855876) (lf 9297996777246626889772) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 17248559281) (lf 1112511164086730778) (lf 17248559281) (lf 17248559281)) (node (lf 62129722695729) (lf 6936768483318561112078) (lf 62129722695729) (lf 62129722695729)) (lf 123159530987616))) (node (node (node (lf 11208302727) (lf 125357211287616) (lf 11208302727) (lf 11208302727)) (node (lf 103915460010125) (lf 8486466149786613104704) (lf 103915460010125) (lf 103915460010125)) (node (lf 14967070875) (lf 1153043562411065438) (lf 14967070875) (lf 14967070875)) (node (lf 114852675792889672658288700) (lf 8117360116132747804708) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10671546515) (lf 9371954879332323426328) (lf 10671546515) (lf 10671546515)) (node (lf 1564851) (lf 9150621011627589025888) (lf 1564851) (lf 1564851)) (node (lf 17248821469) (lf 9445525674049088651272) (lf 17248821469) (lf 17248821469)) (node (lf 141304224686273) (lf 891816087694917692) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 10671595673) (lf 9150422822457658785832) (lf 10671595673) (lf 10671595673)) (node (lf 139100906021045) (lf 806222408020246540) (lf 139100906021045) (lf 139100906021045)) (node (lf 1925227) (lf 9445525676248111906828) (lf 1925227) (lf 1925227)) (lf 1008913529116033048)) (node (node (lf 57728185999397) (lf 9150611975841031946284) (lf 57728185999397) (lf 57728185999397)) (node (lf 15638012103) (lf 999897534573559844) (lf 15638012103) (lf 15638012103)) (node (lf 2007267) (lf 8191246159524894654478) (lf 2007267) (lf 2007267)) (lf 1135030264486920288))) (node (node (node (lf 110511187370117) (lf 16107864176) (lf 110511187370117) (lf 110511187370117)) (node (lf 855780697969049742) (lf 131955624050800) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 139103053766869) (lf 5682227753418909384712) (lf 139103053766869) (lf 139103053766869)) (node (lf 9445872513900345131196) (lf 891802893555384356) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 120409073885339) (lf 7084360458003596869660) (lf 120409073885339) (lf 120409073885339)) (node (lf 8120639513) (lf 9372063008604333998182) (lf 8120639513) (lf 8120639513)) (node (lf 130307766132901) (lf 9445723832432693313544) (lf 130307766132901) (lf 130307766132901)) (node (lf 3391797) (lf 1153024867290693692) (lf 3391797) (lf 3391797))) (node (node (lf 1351843) (lf 1080980470076669992) (lf 1351843) (lf 1351843)) (node (lf 4362592287) (lf 1112516660705427468) (lf 4362592287) (lf 4362592287)) (node (lf 558506284292014124) (lf 8707854071681992327180) (lf 558506284292014124) (lf 558506284292014124)) (lf 1080971124227833896)) (node (node (lf 128104447385737) (lf 9298023799943902789678) (lf 128104447385737) (lf 128104447385737)) (node (lf 6375989263) (lf 990888681219186736) (lf 6375989263) (lf 6375989263)) (node (lf 8389566517) (lf 9445795893325266255886) (lf 8389566517) (lf 8389566517)) (lf 136349911810076))) (node (node (node (lf 10470137988) (lf 138554572243056) (lf 10470137988) (lf 10470137988)) (node (lf 132504104607917) (lf 1117024662405972080) (lf 132504104607917) (lf 132504104607917)) (node (lf 69825364451359) (lf 8117206978352254140424) (lf 69825364451359) (lf 69825364451359)) (node (lf 2105473) (lf 1153011673151160356) (lf 2105473) (lf 2105473))) (node (node (lf 6241624093) (lf 9298185919634883772444) (lf 6241624093) (lf 6241624093)) (node (lf 105016045559963) (lf 639585921863368712) (lf 105016045559963) (lf 105016045559963)) (node (lf 1908841) (lf 8117206980551277395980) (lf 1908841) (lf 1908841)) (node (lf 3391859) (lf 1044956067211837532) (lf 3391859) (lf 3391859))) (node (node (lf 125905424130211) (lf 9150620980841263448104) (lf 125905424130211) (lf 125905424130211)) (node (lf 17114325151) (lf 990890333842407438) (lf 17114325151) (lf 17114325151)) (node (lf 69826572574767) (lf 7305604285601620901902) (lf 69826572574767) (lf 69826572574767)) (lf 109964250579008)) (node (node (lf 102266259734690) (lf 9371810779537410097204) (lf 102266259734690) (lf 102266259734690)) (node (lf 14765695186) (lf 999902477677985843) (lf 14765695186) (lf 14765695186)) (node (lf 2089207) (lf 8707655920994969059354) (lf 2089207) (lf 2089207)) (lf 125355600674856))))) (node (node (node (node (node (lf 286727) (lf 139649252048936) (lf 286727) (lf 286727)) (node (lf 1417261) (lf 9371909858729212428340) (lf 1417261) (lf 1417261)) (node (lf 6376054867) (lf 103361475477555) (lf 6376054867) (lf 6376054867)) (node (lf 8658034793) (lf 8191201130125690634266) (lf 8658034793) (lf 8658034793))) (node (node (lf 207182076540174342) (lf 6641584554839210524696) (lf 207182076540174342) (lf 207182076540174342)) (node (lf 1080969475564863656) (lf 1026938377012543574) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 4649011904371608895518) (lf 9445372551661757775880) (lf 4649011904371608895518) (lf 4649011904371608895518)) (node (lf 70927023808625) (lf 8707709976285125509168) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 103914386186381) (lf 9298275991627431346204) (lf 103914386186381) (lf 103914386186381)) (node (lf 9224227824150620029082) (lf 738665113665699848) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 62129454243881) (lf 9445372553860781031436) (lf 62129454243881) (lf 62129454243881)) (node (lf 3539321) (lf 1062971565232980062) (lf 3539321) (lf 3539321))) (node (node (lf 125905692598437) (lf 9298275998224501112872) (lf 125905692598437) (lf 125905692598437)) (node (lf 11806492703664705601592) (lf 1112518859862933518) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 4132570630350539702318) (lf 693632415322816526) (lf 4132570630350539702318) (lf 4132570630350539702318)) (lf 1116999922857476160))) (node (node (node (lf 90169349832837) (lf 139649654702126) (lf 90169349832837) (lf 90169349832837)) (node (lf 11611185293) (lf 9298167921729048674362) (lf 11611185293) (lf 11611185293)) (node (lf 8053850136) (lf 1044956071842349148) (lf 8053850136) (lf 8053850136)) (node (lf 16980598971) (lf 8560289133987883630618) (lf 16980598971) (lf 16980598971))) (node (node (lf 3557007385) (lf 963880281621315608) (lf 3557007385) (lf 3557007385)) (node (lf 846777897163571364) (lf 1135043459767304312) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 70925010329693) (lf 8560027915313891016712) (lf 70925010329693) (lf 70925010329693)) (node (lf 4759827492747350900800) (lf 999895881682239536) (lf 4759827492747350900800) (lf 4759827492747350900800))) (node (node (lf 14966579355) (lf 9297942731852075089960) (lf 14966579355) (lf 14966579355)) (node (lf 68723839311901) (lf 1112516660436992008) (lf 68723839311901) (lf 68723839311901)) (node (lf 132506789388457) (lf 8560027917512914272268) (lf 132506789388457) (lf 132506789388457)) (lf 1736899)) (node (node (lf 11745435815) (lf 1035937877001551916) (lf 11745435815) (lf 11745435815)) (node (lf 1630279) (lf 135800021696538) (lf 1630279) (lf 1630279)) (node (lf 17248952557) (lf 8707655914397899292686) (lf 17248952557) (lf 17248952557)) (lf 138552693776508))) (node (node (node (lf 13355901063) (lf 139650862661696) (lf 13355901063) (lf 13355901063)) (node (lf 1433647) (lf 9371954901322555981888) (lf 1433647) (lf 1433647)) (node (lf 68725987057755) (lf 1153049056546455603) (lf 68725987057755) (lf 68725987057755)) (node (lf 139105067180221) (lf 7305757420083579682852) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1253401) (lf 7084306414808068325404) (lf 1253401) (lf 1253401)) (node (lf 2023615) (lf 9372063005305799114848) (lf 2023615) (lf 2023615)) (node (lf 15772475619) (lf 8707709954294892953608) (lf 15772475619) (lf 15772475619)) (node (lf 9482770506747171569856) (lf 990895279497248828) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 15101075615) (lf 9150449844055423057960) (lf 15101075615) (lf 15101075615)) (node (lf 106115557073053) (lf 806234502648332300) (lf 106115557073053) (lf 106115557073053)) (node (lf 16846266603) (lf 8707709956493916209164) (lf 16846266603) (lf 16846266603)) (lf 878300893853155356)) (node (node (lf 97318121824421) (lf 9372026947921477763116) (lf 97318121824421) (lf 97318121824421)) (node (lf 745551) (lf 1112518861339328548) (lf 745551) (lf 745551)) (node (lf 2023603) (lf 8707854072781503954958) (lf 2023603) (lf 2023603)) (lf 1135033563021803622))) (node (node (node (lf 900812294652502150) (lf 139652339056726) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 62125695672361) (lf 1117010368754810966) (lf 62125695672361) (lf 62125695672361)) (node (lf 139103053717661) (lf 8117197971152999383048) (lf 139103053717661) (lf 139103053717661)) (node (lf 2089087) (lf 990882085357715492) (lf 2089087) (lf 2089087))) (node (node (lf 981886983818403986) (lf 9297996768450533867548) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12953526441) (lf 135799215906830) (lf 12953526441) (lf 12953526441)) (node (lf 1099005867797004452) (lf 8707908112678497615880) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3522871) (lf 9445723866517553774662) (lf 3522871) (lf 3522871))) (node (node (lf 24741763391523) (lf 8412724196293774934056) (lf 24741763391523) (lf 24741763391523)) (node (lf 8523341871) (lf 1153019920293822476) (lf 8523341871) (lf 8523341871)) (node (lf 139104127639781) (lf 999876090472939532) (lf 139104127639781) (lf 139104127639781)) (lf 1080971124630487086)) (node (node (lf 6789194545579406164104) (lf 9150620984139798331438) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1966280) (lf 1044931877552939056) (lf 1966280) (lf 1966280)) (node (lf 16980549861) (lf 8117306067439661121562) (lf 16980549861) (lf 16980549861)) (lf 136350046027806)))) (node (node (node (node (lf 1335429) (lf 126455380754476) (lf 1335429) (lf 1335429)) (node (lf 33538393350157) (lf 9298185932829023305780) (lf 33538393350157) (lf 33538393350157)) (node (lf 1108007568553951430) (lf 1153024867290767420) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 141303956185273) (lf 9445579727140221845530) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 2877899257575230226438) (lf 8264898033328603856920) (lf 2877899257575230226438) (lf 2877899257575230226438)) (node (lf 417827) (lf 1135024768069632086) (lf 417827) (lf 417827)) (node (lf 123710025162911) (lf 7305604282303086018568) (lf 123710025162911) (lf 123710025162911)) (node (lf 70927023743041) (lf 8191246178216592326704) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 14832345229) (lf 9297915704756752678942) (lf 14832345229) (lf 14832345229)) (node (lf 35738222026781) (lf 792708309194244104) (lf 35738222026781) (lf 35738222026781)) (node (lf 66527500738601) (lf 7305604284502109274124) (lf 66527500738601) (lf 66527500738601)) (node (lf 3539325) (lf 1153049056546504808) (lf 3539325) (lf 3539325))) (node (node (lf 125905692565637) (lf 6862999537914772619308) (lf 125905692565637) (lf 125905692565637)) (node (lf 12953559225) (lf 1152999578523328526) (lf 12953559225) (lf 12953559225)) (node (lf 62129856946281) (lf 7305649321597894688782) (lf 62129856946281) (lf 62129856946281)) (lf 14228717763))) (node (node (node (lf 1543626759) (lf 138550545711156) (lf 1543626759) (lf 1543626759)) (node (lf 15906218125) (lf 116561655889984) (lf 15906218125) (lf 15906218125)) (node (lf 6376087579) (lf 1112518865097424988) (lf 6376087579) (lf 6376087579)) (node (lf 16846119099) (lf 8707908122574102265882) (lf 16846119099) (lf 16846119099))) (node (node (lf 3489890328) (lf 1008922874964869144) (lf 3489890328) (lf 3489890328)) (node (lf 1098981675319574692) (lf 9371954913417183887446) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 141302345490653) (lf 6936768480020026228744) (lf 141302345490653) (lf 141302345490653)) (node (lf 141304358969585) (lf 9445777897618454413360) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 14966579343) (lf 8264952085320225423400) (lf 14966579343) (lf 14966579343)) (node (lf 68723570745373) (lf 1112518859460280328) (lf 68723570745373) (lf 68723570745373)) (node (lf 136905372803241) (lf 6936768482219049484300) (lf 136905372803241) (lf 136905372803241)) (lf 16107724912)) (node (node (lf 11745419399) (lf 1117009267364134956) (lf 11745419399) (lf 11745419399)) (node (lf 127008023060679) (lf 846766893926080548) (lf 127008023060679) (lf 127008023060679)) (node (lf 141303419314353) (lf 8117414147233648443406) (lf 141303419314353) (lf 141303419314353)) (lf 1117010368419266646))) (node (node (node (lf 21991843241990) (lf 15436677222) (lf 21991843241990) (lf 21991843241990)) (node (lf 11879702695) (lf 9150666030031676768320) (lf 11879702695) (lf 11879702695)) (node (lf 68176164135002) (lf 129749754937395) (lf 68176164135002) (lf 68176164135002)) (node (lf 141304224653501) (lf 8707709969688055742500) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 101165338640520) (lf 9150341751067296202780) (lf 101165338640520) (lf 101165338640520)) (node (lf 9076653869361316282518) (lf 9150666049822886068324) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 7315726437) (lf 8191246156226359771144) (lf 7315726437) (lf 7315726437)) (node (lf 3383707) (lf 999902478752006204) (lf 3383707) (lf 3383707))) (node (node (lf 15101075609) (lf 1035937876733116456) (lf 15101075609) (lf 15101075609)) (node (lf 7084401006900703232156) (lf 891811141905858572) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 1941613) (lf 8191246158425383026700) (lf 1941613) (lf 1941613)) (lf 1116999920441557020)) (node (node (lf 128104984289447) (lf 7896017207143898185774) (lf 128104984289447) (lf 128104984289447)) (node (lf 1925315) (lf 1153019921904435236) (lf 1925315) (lf 1925315)) (node (lf 1859795) (lf 8707863079980758712334) (lf 1859795) (lf 1859795)) (lf 1135043458626453624))) (node (node (node (lf 221195) (lf 139653010145376) (lf 221195) (lf 221195)) (node (lf 97318524526761) (lf 1035953272043389028) (lf 97318524526761) (lf 97318524526761)) (node (lf 1135028616763703452) (lf 630578722004631560) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 115457138711704186634616894) (lf 999889284612472868) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 4093878299) (lf 1144030864054665244) (lf 4093878299) (lf 4093878299)) (node (lf 16711622825) (lf 16576790579) (lf 16711622825) (lf 16711622825)) (node (lf 61029942616135) (lf 9445795890026731372552) (lf 61029942616135) (lf 61029942616135)) (node (lf 3522875) (lf 1044943972583931974) (lf 3522875) (lf 3522875))) (node (node (lf 55528894341157) (lf 9371954888128416448552) (lf 55528894341157) (lf 55528894341157)) (node (lf 12953575583) (lf 792711603165724686) (lf 12953575583) (lf 12953575583)) (node (lf 139104127590573) (lf 9445777877827245113356) (lf 139104127590573) (lf 139104127590573)) (lf 1008913530995081268)) (node (node (lf 8560118009301034123400) (lf 8264979113515059462196) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 14430150867) (lf 98418102747184) (lf 14430150867) (lf 14430150867)) (node (lf 16443547829) (lf 738675008666370074) (lf 16443547829) (lf 16443547829)) (lf 98967321215016)))) (node (node (node (node (lf 1597575) (lf 139649520484396) (lf 1597575) (lf 1597575)) (node (lf 59927477723173) (lf 8265006138411358617658) (lf 59927477723173) (lf 59927477723173)) (node (lf 9076798001593970114710) (lf 999907980940656710) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1121531563521933496) (lf 8707755000186771390490) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 11678236815) (lf 8412490000317058220056) (lf 11678236815) (lf 11678236815)) (node (lf 1466531) (lf 1135030265627770976) (lf 1466531) (lf 1466531)) (node (lf 140202699579551) (lf 8707556831907562078216) (lf 140202699579551) (lf 140202699579551)) (node (lf 70926889590849) (lf 9445624775231123537968) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 1302559) (lf 8412490009113151242280) (lf 1302559) (lf 1302559)) (node (lf 68723570860085) (lf 891787497708085256) (lf 68723570860085) (lf 68723570860085)) (node (lf 540489686490841128) (lf 8707556834106585333772) (lf 540489686490841128) (lf 540489686490841128)) (lf 13087473688)) (node (node (lf 8412490009117514285188) (lf 9297969755648862617644) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 17248559293) (lf 846761396367941658) (lf 17248559293) (lf 17248559293)) (node (lf 62129856913457) (lf 8707601871202370748430) (lf 62129856913457) (lf 62129856913457)) (lf 138551888470140))) (node (node (node (lf 4765048839) (lf 136351925076026) (lf 4765048839) (lf 4765048839)) (node (lf 103915728511117) (lf 1080980471687282752) (lf 103915728511117) (lf 103915728511117)) (node (lf 14832853147) (lf 1112516666208354398) (lf 14832853147) (lf 14832853147)) (node (lf 70926889492541) (lf 1153006175593021466) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 10671562903) (lf 1135023664531472408) (lf 10671562903) (lf 10671562903)) (node (lf 1515687) (lf 9372026971011221946454) (lf 1515687) (lf 1515687)) (node (lf 17248821471) (lf 8560081958509419560968) (lf 17248821471) (lf 17248821471)) (node (lf 141304224751841) (lf 8191246184813662093372) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 122606218043535) (lf 7084387486198430908456) (lf 122606218043535) (lf 122606218043535)) (node (lf 106115557187741) (lf 1153019920025387016) (lf 106115557187741) (lf 106115557187741)) (node (lf 9150634525732254580904) (lf 8560081960708442816524) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 878307490654584856)) (node (node (lf 1384489) (lf 8486511174787770613804) (lf 1384489) (lf 1384489)) (node (lf 1035937878814244998) (lf 1112497970618089508) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 111830139851395718072385586) (lf 846754802653691918) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 1080987063388209163))) (node (node (node (lf 2684551177) (lf 15034122336) (lf 2684551177) (lf 2684551177)) (node (lf 105015240155279) (lf 9372081002112122585152) (lf 105015240155279) (lf 105015240155279)) (node (lf 68176164134940) (lf 140749501890670) (lf 68176164134940) (lf 68176164134940)) (node (lf 139104664395965) (lf 8191246171619522560036) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 3320675157441081655306) (lf 7084324429206577840156) (lf 3320675157441081655306) (lf 3320675157441081655306)) (node (lf 4362543145) (lf 9150666050922397696102) (lf 4362543145) (lf 4362543145)) (node (lf 130307766132963) (lf 8560280116893024223240) (lf 130307766132963) (lf 130307766132963)) (node (lf 3522857) (lf 9445777904215524180028) (lf 3522857) (lf 3522857))) (node (node (lf 123158188507288) (lf 963886879764824104) (lf 123158188507288) (lf 123158188507288)) (node (lf 9298010295745849426076) (lf 999897532962947084) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 558507933760831588) (lf 9445624755439914237964) (lf 558507933760831588) (lf 558507933760831588)) (lf 1144021518340046878)) (node (node (lf 128104984289445) (lf 9150422825756193669166) (lf 128104984289445) (lf 128104984289445)) (node (lf 7449731143) (lf 891809487940640816) (lf 7449731143) (lf 7449731143)) (node (lf 2007157) (lf 1044913186258354190) (lf 2007157) (lf 2007157)) (lf 92369446043676))) (node (node (node (lf 24191134965770) (lf 138553766936676) (lf 24191134965770) (lf 24191134965770)) (node (lf 132503030849705) (lf 1144039663100477540) (lf 132503030849705) (lf 132503030849705)) (node (lf 53332690001951) (lf 6493893499862860808200) (lf 53332690001951) (lf 53332690001951)) (node (lf 9445881521099733975230) (lf 9445777891021384646692) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 51131384569883) (lf 9371954881531346681884) (lf 51131384569883) (lf 51131384569883)) (node (lf 11585104751533025091634) (lf 1112466082901360648) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 9076843046387410583718) (lf 6493893502061884063756) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3547567) (lf 999920070938050652) (lf 3547567) (lf 3547567))) (node (node (lf 450388552992489509) (lf 9298185926231953539112) (lf 450388552992489509) (lf 450388552992489509)) (node (lf 17114325179) (lf 846775145766289422) (lf 17114325179) (lf 17114325179)) (node (lf 1135037413930598572) (lf 6051225688587089690638) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 1080971125435793466)) (node (node (lf 15772016813) (lf 8855301945472603127860) (lf 15772016813) (lf 15772016813)) (node (lf 14430134419) (lf 990895278289027123) (lf 14430134419) (lf 14430134419)) (node (lf 974951) (lf 8117360110635189665818) (lf 974951) (lf 974951)) (lf 14228455464)))) (node (node (node (node (lf 873787397950718084) (lf 14228504622) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 12685025453) (lf 9371810782835944980538) (lf 12685025453) (lf 12685025453)) (node (lf 8120967193) (lf 1112518863621029958) (lf 8120967193) (lf 8120967193)) (node (lf 8523833403) (lf 8560280126788628873242) (lf 8523833403) (lf 8523833403))) (node (node (lf 10403111059) (lf 8265006119719660945432) (lf 10403111059) (lf 10403111059)) (node (lf 93091568025198314593337380) (lf 1080990368634110054) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1144037465621446814) (lf 6936714436824497684488) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 70926621089889) (lf 990888682427482160) (lf 70926621089889) (lf 70926621089889))) (node (node (lf 10551960982613777399830) (lf 6641611585233067819048) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 35738221977629) (lf 1112510063367127048) (lf 35738221977629) (lf 35738221977629)) (node (lf 132506789404873) (lf 6936714439023520940044) (lf 132506789404873) (lf 132506789404873)) (lf 13087703092)) (node (node (lf 3154452519) (lf 8412580083304722071596) (lf 3154452519) (lf 3154452519)) (node (lf 9445602264933595545776) (lf 1112516661644951578) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 70926084186161) (lf 7305703364793423233038) (lf 70926084186161) (lf 70926084186161)) (lf 125358553464843))) (node (node (node (lf 13355786375) (lf 126456722931776) (lf 13355786375) (lf 13355786375)) (node (lf 130304812884133) (lf 8412724209487914467392) (lf 130304812884133) (lf 130304812884133)) (node (lf 14698569883) (lf 1153057309192093790) (lf 14698569883) (lf 14698569883)) (node (lf 114852565098911132447113276) (lf 8191147092427720228900) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 14429642899) (lf 9372080980121890029592) (lf 14429642899) (lf 14429642899)) (node (lf 1466535) (lf 9150666047623862812768) (lf 1466535) (lf 1466535)) (node (lf 2105569) (lf 7305757404690416893960) (lf 2105569) (lf 2105569)) (node (lf 141304224555201) (lf 9445624781828193304636) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 12953313437) (lf 9297996775047603634216) (lf 12953313437) (lf 12953313437)) (node (lf 139100906021021) (lf 639588120886624268) (lf 139100906021021) (lf 139100906021021)) (node (lf 7449976939) (lf 7305757406889440149516) (lf 7449976939) (lf 7449976939)) (lf 1035935126880305176)) (node (node (lf 57727112224777) (lf 9371972904725949218860) (lf 57727112224777) (lf 57727112224777)) (node (lf 13490512009) (lf 1112511164757819428) (lf 13490512009) (lf 13490512009)) (node (lf 2007251) (lf 8707754993589701623822) (lf 2007251) (lf 2007251)) (lf 1144037463741677664))) (node (node (node (lf 110512261243017) (lf 16644735096) (lf 110512261243017) (lf 110512261243017)) (node (lf 1450033) (lf 136353670561912) (lf 1450033) (lf 1450033)) (node (lf 121510733455517) (lf 6051162634893771505672) (lf 121510733455517) (lf 121510733455517)) (node (lf 9445872513900345000124) (lf 9445624768634053771300) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 120409073901723) (lf 8412526031313100505116) (lf 120409073901723) (lf 120409073901723)) (node (lf 12953526453) (lf 9298276037806919712880) (lf 12953526453) (lf 12953526453)) (node (lf 134706081079461) (lf 8560289124092278980616) (lf 134706081079461) (lf 134706081079461)) (node (lf 3473717) (lf 8191345269503022563398) (lf 3473717) (lf 3473717))) (node (node (lf 15235063971) (lf 1117009267095699496) (lf 15235063971) (lf 15235063971)) (node (lf 8523358271) (lf 1062947927746248716) (lf 8523358271) (lf 8523358271)) (node (lf 558507933760782380) (lf 990868891218182156) (lf 558507933760782380) (lf 558507933760782380)) (lf 1116999921246863400)) (node (node (lf 101716705222793) (lf 1026930677881012270) (lf 101716705222793) (lf 101716705222793)) (node (lf 7449731087) (lf 990890336124108848) (lf 7449731087) (lf 7449731087)) (node (lf 16980582645) (lf 1152999578523254798) (lf 16980582645) (lf 16980582645)) (lf 138548935098396))) (node (node (node (lf 11543879812) (lf 139654083887216) (lf 11543879812) (lf 11543879812)) (node (lf 864788446912544936) (lf 1135039060915486832) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 69825364418591) (lf 8190993954647226564616) (lf 69825364418591) (lf 69825364418591)) (node (lf 70927023841401) (lf 7305757426680649449520) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 51131384569869) (lf 9150620974244193681436) (lf 51131384569869) (lf 51131384569869)) (node (lf 12685107355) (lf 806229004821676040) (lf 12685107355) (lf 12685107355)) (node (lf 62129454243941) (lf 8190993956846249820172) (lf 62129454243941) (lf 62129454243941)) (node (lf 3539315) (lf 9445777921807710224476) (lf 3539315) (lf 3539315))) (node (node (lf 99517413499043) (lf 9298194933431208296488) (lf 99517413499043) (lf 99517413499043)) (node (lf 1581121) (lf 1112510063769780238) (lf 1581121) (lf 1581121)) (node (lf 69826438324327) (lf 8117261024846317568014) (lf 69826438324327) (lf 69826438324327)) (lf 116561320345664)) (node (node (lf 128654538801314) (lf 116561655791668) (lf 128654538801314) (lf 128654538801314)) (node (lf 16376307922) (lf 1044938474622779443) (lf 16376307922) (lf 16376307922)) (node (lf 2023655) (lf 792718204194914330) (lf 2023655) (lf 2023655)) (lf 126455112319016))))) (node (node (node (node (node (lf 18692905713670) (lf 14228488236) (lf 18692905713670) (lf 18692905713670)) (node (lf 33538393350181) (lf 8412724202890844700724) (lf 33538393350181) (lf 33538393350181)) (node (lf 6376054855) (lf 103366106398780) (lf 6376054855) (lf 6376054855)) (node (lf 8121032761) (lf 8560136011600552755226) (lf 8121032761) (lf 8121032761))) (node (node (lf 351297264616030214) (lf 6862945483724127797272) (lf 351297264616030214) (lf 351297264616030214)) (node (lf 1466419) (lf 1035945576267300950) (lf 1466419) (lf 1466419)) (node (lf 4649007398023202455582) (lf 6051225685288554807304) (lf 4649007398023202455582) (lf 4649007398023202455582)) (node (lf 70927023808609) (lf 846773494351364144) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 121506572230797) (lf 9372062967922403770396) (lf 121506572230797) (lf 121506572230797)) (node (lf 1548349) (lf 1112479277041090568) (lf 1548349) (lf 1548349)) (node (lf 66527500754985) (lf 6051225687487578062860) (lf 66527500754985) (lf 66527500754985)) (node (lf 3375485) (lf 9445795937305731367006) (lf 3375485) (lf 3375485))) (node (node (lf 125906229469349) (lf 9372080988917983051816) (lf 125906229469349) (lf 125906229469349)) (node (lf 12953575613) (lf 98415821045774) (lf 12953575613) (lf 12953575613)) (node (lf 4649083970763082022958) (lf 9445426598155821203470) (lf 4649083970763082022958) (lf 4649083970763082022958)) (lf 1135014321366990912))) (node (node (node (lf 1105927) (lf 102266661453876) (lf 1105927) (lf 1105927)) (node (lf 15906218149) (lf 9298185936127558189114) (lf 15906218149) (lf 15906218149)) (node (lf 1794139) (lf 1044956067815817308) (lf 1794139) (lf 1794139)) (node (lf 17114816747) (lf 8707863086577828479002) (lf 17114816747) (lf 17114816747))) (node (node (lf 1879244818) (lf 1008916277895102488) (lf 1879244818) (lf 1879244818)) (node (lf 9002857885867424759972) (lf 1144052858045317244) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8657838175) (lf 8707601867903835865096) (lf 8657838175) (lf 8657838175)) (node (lf 4759827490548327645248) (lf 9445732861622180626480) (lf 4759827490548327645248) (lf 4759827490548327645248))) (node (node (lf 10671546511) (lf 6862999535715749363752) (lf 10671546511) (lf 10671546511)) (node (lf 33538661785629) (lf 1062924286098300936) (lf 33538661785629) (lf 33538661785629)) (node (lf 136904835899561) (lf 8707601870102859120652) (lf 136904835899561) (lf 136904835899561)) (lf 14362894422)) (node (node (lf 15503532199) (lf 1144024268058640428) (lf 15503532199) (lf 15503532199)) (node (lf 56080865017927) (lf 792723697793630244) (lf 56080865017927) (lf 56080865017927)) (node (lf 141303419347121) (lf 792711607125147662) (lf 141303419347121) (lf 141303419347121)) (lf 1008923977362178134))) (node (node (node (lf 13356032135) (lf 1736904) (lf 13356032135) (lf 13356032135)) (node (lf 61026184060943) (lf 9298185939426093072448) (lf 61026184060943) (lf 61026184060943)) (node (lf 53332555816989) (lf 1153049059969204328) (lf 53332555816989) (lf 53332555816989)) (node (lf 139105067049149) (lf 8117414159328276348964) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 204809) (lf 954855490448588828) (lf 204809) (lf 204809)) (node (lf 1368215) (lf 9372081019704308629600) (lf 1368215) (lf 1368215)) (node (lf 15504007331) (lf 846751504118808584) (lf 15504007331) (lf 15504007331)) (node (lf 9482770506746634698944) (lf 9445723861019995635772) (lf 9482770506746634698944) (lf 9482770506746634698944))) (node (node (lf 12953297049) (lf 9298023796645367906344) (lf 12953297049) (lf 12953297049)) (node (lf 139101174472877) (lf 806241099718197260) (lf 139101174472877) (lf 139101174472877)) (node (lf 1941739) (lf 846753703142064140) (lf 1941739) (lf 1941739)) (lf 878307490923020316)) (node (node (lf 92919941079177) (lf 9372062976718496792620) (lf 92919941079177) (lf 92919941079177)) (node (lf 876635) (lf 90167335870500) (lf 876635) (lf 876635)) (node (lf 2056419) (lf 990869990729809934) (lf 2056419) (lf 2056419)) (lf 1117024662070427760))) (node (node (node (lf 900812294652502148) (lf 125359358771296) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 504430099387744296) (lf 1144031966519083094) (lf 504430099387744296) (lf 504430099387744296)) (node (lf 1135030266232520916) (lf 8190984947447971807240) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 70927023726687) (lf 9445723847825856102436) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 981886983952621714) (lf 9298023790048298139676) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12953526425) (lf 135800021213210) (lf 12953526425) (lf 12953526425)) (node (lf 1099008066820260004) (lf 1044909887723470856) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3359035) (lf 8707863110767084290118) (lf 3359035) (lf 3359035))) (node (node (lf 29140078370853) (lf 8486511172588747358248) (lf 29140078370853) (lf 29140078370853)) (node (lf 8523341855) (lf 1153057303689166860) (lf 8523341855) (lf 8523341855)) (node (lf 139104396091621) (lf 9445732841830971326476) (lf 139104396091621) (lf 139104396091621)) (lf 1116999921649516590)) (node (node (lf 8560118009301034123428) (lf 9298194936729743179822) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1966304) (lf 1044933531652653104) (lf 1966304) (lf 1966304)) (node (lf 16980549845) (lf 8191093043734633545754) (lf 16980549845) (lf 16980549845)) (lf 138549069316126)))) (node (node (node (node (lf 1597573) (lf 131952938975276) (lf 1597573) (lf 1597573)) (node (lf 59927477755949) (lf 9371972909123995729972) (lf 59927477755949) (lf 59927477755949)) (node (lf 1108007568553951382) (lf 990900775847247923) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1153058410315284712) (lf 8117459189826991996954) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 96217938911367) (lf 9297915701458217795608) (lf 96217938911367) (lf 96217938911367)) (node (lf 417811) (lf 1026943874570682464) (lf 417811) (lf 417811)) (node (lf 140202833862815) (lf 8117261021547782684680) (lf 140202833862815) (lf 140202833862815)) (node (lf 70927023611969) (lf 8560181059691454447664) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 14832607389) (lf 1117009266424610846) (lf 14832607389) (lf 14832607389)) (node (lf 68723839311931) (lf 1112485874110955528) (lf 68723839311931) (lf 68723839311931)) (node (lf 66528037642281) (lf 8117261023746805940236) (lf 66528037642281) (lf 66528037642281)) (lf 3359103)) (node (node (lf 125906229436549) (lf 7084360466799689891884) (lf 125906229436549) (lf 125906229436549)) (node (lf 141300197728441) (lf 738675004706947098) (lf 141300197728441) (lf 141300197728441)) (node (lf 70926084202605) (lf 8117306060842591354894) (lf 70926084202605) (lf 70926084202605)) (lf 123158725681248))) (node (node (node (lf 2617368583) (lf 105565599039546) (lf 2617368583) (lf 2617368583)) (node (lf 103915728511141) (lf 1008916280579457088) (lf 103915728511141) (lf 103915728511141)) (node (lf 14967087323) (lf 120953661784115) (lf 14967087323) (lf 14967087323)) (node (lf 9372081034554964132026) (lf 1044919783328120858) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 2080579607) (lf 1026937273474383896) (lf 2080579607) (lf 2080579607)) (node (lf 93696104730989123072213014) (lf 9150621006130030886998) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 15101321437) (lf 7305703361494888349704) (lf 15101321437) (lf 15101321437)) (node (lf 141304358969537) (lf 1062946276465541168) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 14966841503) (lf 8412526037910170271784) (lf 14966841503) (lf 14966841503)) (node (lf 4575080794194715181084) (lf 74774173081608) (lf 4575080794194715181084) (lf 4575080794194715181084)) (node (lf 132506789159081) (lf 7305703363693911605260) (lf 132506789159081) (lf 132506789159081)) (lf 16644595832)) (node (node (lf 15503581351) (lf 1135023665873649708) (lf 15503581351) (lf 15503581351)) (node (lf 127008023044231) (lf 846775147242684452) (lf 127008023044231) (lf 127008023044231)) (node (lf 16175145137) (lf 8191201123528620867598) (lf 16175145137) (lf 16175145137)) (lf 1144031966183538774))) (node (node (node (lf 1610686470) (lf 16644636792) (lf 1610686470) (lf 1610686470)) (node (lf 12819243183) (lf 9298239982621621616704) (lf 12819243183) (lf 12819243183)) (node (lf 52782799994908) (lf 129754385465452) (lf 52782799994908) (lf 52782799994908)) (node (lf 141304224522429) (lf 846766897281597476) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1269787) (lf 9297915703657241051164) (lf 1269787) (lf 1269787)) (node (lf 4362543157) (lf 9298276031209849946212) (lf 4362543157) (lf 4362543157)) (node (lf 59930430971941) (lf 8707754990291166740488) (lf 59930430971941) (lf 59930430971941)) (node (lf 3490079) (lf 9445732868219250393148) (lf 3490079) (lf 3490079))) (node (node (lf 105563720745112) (lf 1080973873006903336) (lf 105563720745112) (lf 105563720745112)) (node (lf 9298023808194401697964) (lf 1112497969007476748) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 68726792478765) (lf 8560181039900245147660) (lf 68726792478765) (lf 68726792478765)) (lf 1135014318951071772)) (node (node (lf 128104447402121) (lf 9150395804158429397038) (lf 128104447402121) (lf 128104447402121)) (node (lf 1925339) (lf 846773490995847216) (lf 1925339) (lf 1925339)) (node (lf 1859763) (lf 999877189984567310) (lf 1859763) (lf 1859763)) (lf 1144050657881211000))) (node (node (node (lf 1155085) (lf 126459138850916) (lf 1155085) (lf 1155085)) (node (lf 106114751783085) (lf 1080989268317175908) (lf 106114751783085) (lf 106114751783085)) (node (lf 1135030266232471708) (lf 9445363544462503018504) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 141304358756543) (lf 9445732855025110859812) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 6241361947) (lf 8265105201110486532124) (lf 6241361947) (lf 6241361947)) (node (lf 16711622809) (lf 630578718045208584) (lf 16711622809) (lf 16711622809)) (node (lf 61029942616103) (lf 1152996279988371464) (lf 61029942616103) (lf 61029942616103)) (node (lf 3375425) (lf 1062958371093446726) (lf 3375425) (lf 3375425))) (node (node (lf 450384154677518370) (lf 8486529186987256873000) (lf 450384154677518370) (lf 450384154677518370)) (node (lf 17114341567) (lf 806241099852414990) (lf 17114341567) (lf 17114341567)) (node (lf 1135039063399416036) (lf 1062926485256241164) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 1080971125033140276)) (node (node (lf 8560118009301034107016) (lf 8855274923874838855732) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 14698586323) (lf 891816085010481203) (lf 14698586323) (lf 14698586323)) (node (lf 16443416757) (lf 9445471640749164757018) (lf 16443416757) (lf 16443416757)) (lf 102265856147496)))) (node (node (node (node (lf 1335443) (lf 98967723868206) (lf 1335443) (lf 1335443)) (node (lf 59926403915789) (lf 8855301948771138011194) (lf 59926403915789) (lf 59926403915789)) (node (lf 8120967255) (lf 1112511167039520838) (lf 8120967255) (lf 8120967255)) (node (lf 1153058410315186360) (lf 891797395997245466) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 95668115988614) (lf 954862087250018328) (lf 95668115988614) (lf 95668115988614)) (node (lf 1466515) (lf 1080989269122482276) (lf 1466515) (lf 1466515)) (node (lf 1144037465621479638) (lf 693629116787933192) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 70926889525345) (lf 8191345257408394657840) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 52228882915343) (lf 9150359772062875484200) (lf 52228882915343) (lf 52228882915343)) (node (lf 33539064438813) (lf 891811141637423112) (lf 33539064438813) (lf 33539064438813)) (node (lf 540493534982864936) (lf 693631315811188748) (lf 540493534982864936) (lf 540493534982864936)) (lf 13087506460)) (node (node (lf 8412526037914533249156) (lf 7084387488397454164012) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12953526449) (lf 990876586591281178) (lf 12953526449) (lf 12953526449)) (node (lf 70926084202545) (lf 738668411596603406) (lf 70926084202545) (lf 70926084202545)) (lf 139651400097918))) (node (node (node (lf 9597689991) (lf 138550948364346) (lf 9597689991) (lf 9597689991)) (node (lf 130304812916909) (lf 1135023667215827008) (lf 130304812916909) (lf 130304812916909)) (node (lf 14967070931) (lf 1062971569863491678) (lf 14967070931) (lf 14967070931)) (node (lf 70926889361469) (lf 6936768495413189017636) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 10268893319) (lf 8486466127796380549144) (lf 10268893319) (lf 10268893319)) (node (lf 1515671) (lf 9150612004428334268512) (lf 1515671) (lf 1515671)) (node (lf 17248821469) (lf 8707655911099364409352) (lf 17248821469) (lf 17248821469)) (node (lf 141304224751809) (lf 8560181066288524214332) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 122608365592719) (lf 954865386858692648) (lf 122608365592719) (lf 122608365592719)) (node (lf 139101174472891) (lf 1153057303420731400) (lf 139101174472891) (lf 139101174472891)) (node (lf 9150666052579047833768) (lf 8707655913298387664908) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 116561320017944)) (node (node (lf 26940786647049) (lf 8486529189186280128556) (lf 26940786647049) (lf 26940786647049)) (node (lf 8486466154191170060422) (lf 990882084149420068) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 2023669) (lf 9445579720543152078862) (lf 2023669) (lf 2023669)) (lf 1080987068958376032))) (node (node (node (lf 110511187370119) (lf 15302557796) (lf 110511187370119) (lf 110511187370119)) (node (lf 11745419407) (lf 123159531028576) (lf 11745419407) (lf 11745419407)) (node (lf 139103322218715) (lf 140754065293422) (lf 139103322218715) (lf 139103322218715)) (node (lf 139104127525053) (lf 8560181053094384680996) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 3320675158540593283082) (lf 954857689471877148) (lf 3320675158540593283082) (lf 3320675158540593283082)) (node (lf 3825541145) (lf 9372026979807314968678) (lf 3825541145) (lf 3825541145)) (node (lf 130307497681061) (lf 8707854069482969071624) (lf 130307497681061) (lf 130307497681061)) (node (lf 3440943) (lf 1062952873535307836) (lf 3440943) (lf 3440943))) (node (node (lf 123158188490904) (lf 1008922876038610984) (lf 123158188490904) (lf 123158188490904)) (node (lf 9298023808193998979228) (lf 1112511163147206668) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 504463088763568172) (lf 8191345237617185357836) (lf 504463088763568172) (lf 504463088763568172)) (lf 878307491728326696)) (node (node (lf 101716168319113) (lf 9297996778346138517550) (lf 101716168319113) (lf 101716168319113)) (node (lf 5302181903) (lf 891811144321777712) (lf 5302181903) (lf 5302181903)) (node (lf 8389599349) (lf 9445777878926756741134) (lf 8389599349) (lf 8389599349)) (lf 14228357148))) (node (node (node (lf 95118293049477) (lf 139653278580836) (lf 95118293049477) (lf 95118293049477)) (node (lf 132504104607919) (lf 1080990367828803686) (lf 132504104607919) (lf 132504104607919)) (node (lf 69825498701855) (lf 6936615357632695353352) (lf 69825498701855) (lf 69825498701855)) (node (lf 1153061708849987774) (lf 1062939679395774500) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 4093878285) (lf 8486529180390187106332) (lf 4093878285) (lf 4093878285)) (node (lf 94905178124558541550665754) (lf 639585917299965960) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1108013067185733798) (lf 6936615359831718608908) (lf 1108013067185733798) (lf 1108013067185733798)) (node (lf 3514795) (lf 9445732885811436437596) (lf 3514795) (lf 3514795))) (node (node (lf 95119098552483) (lf 9371972902526925963304) (lf 95119098552483) (lf 95119098552483)) (node (lf 12819226783) (lf 891811142040076302) (lf 12819226783) (lf 12819226783)) (node (lf 1135039063399366828) (lf 6493947546356924235790) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 1116999922454822970)) (node (node (lf 15772115117) (lf 9150449850652492824628) (lf 15772115117) (lf 15772115117)) (node (lf 14698569875) (lf 990895284127760444) (lf 14698569875) (lf 14698569875)) (node (lf 974935) (lf 8191147086930162090010) (lf 974935) (lf 974935)) (lf 117659019165736)))) (node (node (node (node (lf 9463472261) (lf 123156980039726) (lf 9463472261) (lf 9463472261)) (node (lf 11879686285) (lf 1026937275756085306) (lf 11879686285) (lf 11879686285)) (node (lf 8053850198) (lf 108863664537670) (lf 8053850198) (lf 8053850198)) (node (lf 17114833147) (lf 8707854079378573721626) (lf 17114833147) (lf 17114833147))) (node (node (lf 14161240211) (lf 9298023787849274884120) (lf 14161240211) (lf 14161240211)) (node (lf 103916265447589) (lf 1117019165653139558) (lf 103916265447589) (lf 103916265447589)) (node (lf 1144036915530088606) (lf 7305649318299359805448) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 70926621089857) (lf 9445723854422925869104) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 10671579287) (lf 7084333443002902364200) (lf 10671579287) (lf 10671579287)) (node (lf 68723839311925) (lf 999897532694511624) (lf 68723839311925) (lf 68723839311925)) (node (lf 132506789404841) (lf 7305649320498383061004) (lf 132506789404841) (lf 132506789404841)) (lf 13087752250)) (node (node (lf 6912548903) (lf 8855301941074556616748) (lf 6912548903) (lf 6912548903)) (node (lf 1630403) (lf 1062947928685772826) (lf 1630403) (lf 1630403)) (node (lf 70926084153393) (lf 8117360104038119899150) (lf 70926084153393) (lf 70926084153393)) (lf 125358554243172))) (node (node (node (lf 10134610055) (lf 131954281152576) (lf 10134610055) (lf 10134610055)) (node (lf 130303739076749) (lf 8855446067257749012544) (lf 130303739076749) (lf 130303739076749)) (node (lf 16846119067) (lf 1062977067421630568) (lf 16846119067) (lf 16846119067)) (node (lf 141304224768237) (lf 8560081973902582349860) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 10671546503) (lf 6346436651858344083484) (lf 10671546503) (lf 10671546503)) (node (lf 1466519) (lf 9298240000213807661152) (lf 1466519) (lf 1466519)) (node (lf 7181492323) (lf 8117414143935113560072) (lf 7181492323) (lf 7181492323)) (node (lf 141303956250849) (lf 8191345264005464424508) (lf 141303956250849) (lf 141303956250849))) (node (node (lf 15100797085) (lf 8265006128515753967656) (lf 15100797085) (lf 15100797085)) (node (lf 106115557138605) (lf 1112467182681440268) (lf 106115557138605) (lf 106115557138605)) (node (lf 7449960547) (lf 8117414146134136815628) (lf 7449960547) (lf 7449960547)) (lf 1080971123154092056)) (node (node (lf 57727649128457) (lf 9150620983040286703660) (lf 57727649128457) (lf 57727649128457)) (node (lf 128106595147913) (lf 1044925280483172388) (lf 128106595147913) (lf 128106595147913)) (node (lf 2007219) (lf 9445624756539425865742) (lf 2007219) (lf 2007219)) (lf 1080989267981631588))) (node (node (node (lf 756688309476966532) (lf 16913170556) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 26941189365801) (lf 139652205445246) (lf 26941189365801) (lf 26941189365801)) (node (lf 139103053766813) (lf 6493884492663606050824) (lf 139103053766813) (lf 139103053766813)) (node (lf 9445872513899808129212) (lf 8191345250811324891172) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 837756402579759250) (lf 9297969746852769595420) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12416622761) (lf 9372063014101892137072) (lf 12416622761) (lf 12416622761)) (node (lf 1099008067021611234) (lf 8707863076682223829000) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 3359031) (lf 8560280150977884684358) (lf 3359031) (lf 3359031))) (node (node (lf 1368227) (lf 1135023665605214248) (lf 1368227) (lf 1368227)) (node (lf 4228341791) (lf 76973196337164) (lf 4228341791) (lf 4228341791)) (node (lf 132507057873125) (lf 9445723834631716569100) (lf 132507057873125) (lf 132507057873125)) (lf 1135014319756378152)) (node (node (lf 128105521225897) (lf 1035937877135769646) (lf 128105521225897) (lf 128105521225897)) (node (lf 16175079625) (lf 1112510066051481648) (lf 16175079625) (lf 16175079625)) (node (lf 16712114405) (lf 6493992588950267789338) (lf 16712114405) (lf 16712114405)) (lf 14228373534))) (node (node (node (lf 11544002701) (lf 138555109113976) (lf 11544002701) (lf 11544002701)) (node (lf 1080961229026328744) (lf 1144046260170244208) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 4649011904371877396558) (lf 8559928836122088685576) (lf 4649011904371877396558) (lf 4649011904371877396558)) (node (lf 70927023841393) (lf 8117414165925346115632) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 10537361549) (lf 9298194926834138529820) (lf 10537361549) (lf 10537361549)) (node (lf 16845873339) (lf 1112473779482869768) (lf 16845873339) (lf 16845873339)) (node (lf 66527500755045) (lf 8559928838321111941132) (lf 66527500755045) (lf 66527500755045)) (node (lf 3375481) (lf 1062970465721352284) (lf 3375481) (lf 3375481))) (node (node (lf 125906229436579) (lf 9371981909726180720680) (lf 125906229436579) (lf 125906229436579)) (node (lf 70922862567473) (lf 1044933529370951694) (lf 70922862567473) (lf 70922862567473)) (node (lf 69826438291503) (lf 8191048001141289992206) (lf 69826438291503) (lf 69826438291503)) (lf 1008913531800387648)) (node (node (lf 128655344124076) (lf 1008922876843917364) (lf 128655344124076) (lf 128655344124076)) (node (lf 134155184283858) (lf 1044938479656304700) (lf 134155184283858) (lf 134155184283858)) (node (lf 2023639) (lf 9445525683944693301274) (lf 2023639) (lf 2023639)) (lf 131952670539816))))))
set_option maxRecDepth 524288 in
private def p27606 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xabe38182ae8dd31c2c38446e38e161ba22dac6fd0b690abe37182ae9e330f5c0358f189f1717e47c546178d82185a0d3c5fd034d3e5e1fa8f969ecf17ec7b3452785da149a7b8c5fd1ee112562fd84949e9b17e47a64f478bf23d1a7acc5f91eb13d3e2fc8f4e9e9317f47a441ef8bfa07ba1dcc39f07710ec61cf83b08ce317ec33846798bf619e2339c5fb0ce518562fc86148c2317e4308460f8bf2183a33bc5fb0ced028614b80a08c2717e430942a985220aa227ac5fd09e926062fe898089f317f427c44f18bfa13c2279c5fd09e513de2fe84f6876f0e7c1db43b3873e0eca264c3a309913c462ff8f10881b17fc20644158bfe1052207c5ff081d104e2ff84128b8b17147d74f65844e3d9282dc2510242025282cc0431e4d415e03480eb00e9415610d8f4aa0a7181428b5051805240b2827c21b03293dee0c885ed1ef52b7e3338adea05710cc8154fb180423ec2826c2530599412e10d825102b607ec7a5854b060a0252824c6670b0d3e7621784af1f39411e20383a8838306740e05045842e01ca821c62504014106035804f010e40fe062811502a140de01c9036a07b043481dc21f00fd40e60348070a06f00ec16650358a7a161a0e0c051009e0b5c0e05033821a40c600f807aa05f040c331502d818e013a033c1e100cb019400480668df712dc1f346e18c7211420ecc2af0b6a1bec370419b83b20b320c9c19b001a064a815c4310ba540a6002804ca04f078c1665025853602aa372c2af0dea1b9204bc04104ae025a80fc5390a6e130427c4bf9887604c480f4bf797ee2fe41664ad585262b52811c3c508a540861728156a03f038480ec011012119d63148674a03726144b58687130d3fbe31b8feea0330834039501784b20b3280ac5ff007e104a182c29306e60c1241cc84510721a1c420501385260c12808c6350c723722208c5ff082107de0fb83d0a01f056c100500d818a029a805c1bf1e651bde00981948d9f1bdc36750099ff6174a803c4cb0aad40161fd885aa007031c800c1bf00a93ffe24b85ff018210427e1c0c700a9127e24f849901220fb47e14ffd82b6065a7fdc3a30a920f427fcc54b1fef15242e94f8f885e3e3a7c2c5ff1f093fd604d80a69fe7009c0274ff1824a3eda7f7c4a915293fb6254844c9fd712e41f14fe98876038a7f3c0210196075c0334fc580463f127f2c3a30ba53f8e1128f4a9fc3056c0fd4fdf82b606427eec0ff00f53f6e49e830912653f6625284509faf0df41344fd5801603927e9c3cf04053f460db8d1e9f9f08947ad4fcd89620f9a7e5c03701253f26107820d1aa13f1e00980929f8b08940404fc3807e10427e0cfb51f7f00240484fbd844a06427ddc5e70cb53ee601b80909f6f10ec0704fb5821a01ea24fc5ff0bf6127a7d9c5ff0bf6125a7d8c15b00393ebe15e85cf09e53eb626881bd0a253eae08781569f530bf40714fa78446056c0ca4fa5842201ca7d1c22f04f90e2e1c5839905993e8614b829500393e7e09080e09f3b04b424c4f9b824e04ac1664f99879e12627cbc0bd081d1b7e2fd83750dbd19d62fd86749f2b0a4417082a89f2712f43654f91856e0acc09c4f8f895e11aa7a8c5f91ea1185e2fc82e90a56185a7c6c5f90c2d3cc62fc8f309f170bbc79847118a5a3e2a17bc28b05ed1c3e388870e9f1717e417686109f1310b408b80d29f0f195c2354f518a623d427c2c3ed08211bce37986f50e191b9e38886e69eef14947bb41a78a3e069c27a4f6f89aa174a293c5f90a4e184278ec5f91edd07060e082af1e3a1b427c1c0fb1a1d3e062fd861f0ce11be6148834305ba17a415446d38df21b4a7bfc56b0cbd3df62f2865c855b0a441564f7b85220b741544f798db61c027bbc5e50ace137c7bac5c70cb13dce2fc85e305c6184236dc70b0db51b7e31586748d9b1b3436f82ae9ee306bc27b4f6f8bba18427b6c5ed05551bbe37783809ed717ec1bc86769ed30a4c2fd862b0ba50a9e14882a685570a4415542f585160bd27b3c61f0ce53d962a38f4b82b607f2462c3ed07f9198e21a80e0854b0a44152465f8cc616e432f44e9918a24a41898934898f17e47a541ab8bfa06ac26384f289c7138c2dd84e895bb252449f8687128929365268add0d062b7a7b1c9b1082e26ca7b0c5eb09bd3d7e17581ec9ebb1334289423f847e3d6e011807c9eb30ba430b43b5873e0ed27abc5f91ea30bb430b44019ea20b0c33b43fb87f616f42004f558b7217241fc4f53846201f27a8c5fb081e172433841ef834e13da0f4c1e9056a07ba7a7c2ed0c2922b645688b29e9b0bbc30b4f4b85de18524aec95d12ae105c4aa48ad915a22ae20b88aa9e9306bc26084f29e8f177c3074495818212541bd840f0b9219d27a2c20900e53d0e2cd8f41899a155a79fc1bd00a13cf62a383d09e7716a41f34f39848e0222039c06900e53cde2d085709e6b06dc799c02b00a13cc62ee86129e5f0034796c22d00f9022603580889e5706e4268816e9e53087c03e4f2784a2024a792c013001a3c8e0f080628df71c2c37d4f218b22155a78fc2af0db23c7638886de9e37074c0314f198062022278bc1db00c53c5606482cc95ab0dd43158304930306bc27c44fd89fa2b54285897a89fb13f428089809e27107420b88af150a3c4605c840e9e1f077c0e682cc83070f340bb81830039) (q (ReplayFast.packedGroup 6 0xec00e431786420c9c18b89ea91a3234c4a888d1061223524a8c8d3061a0c4c4c7494d94f22544281894c91a7234c4c6831d132d268647d8d369337043c1a94995a37e26844ca8309133546fe8df8997062a263a8dfc30f063e26328dec0b5027146ee05b80b300392dde014802b16ed46e6087864f08dd3ec61e58fb091570f6c45551b783720a6c0ba51b5805200c463151b3813633c28d8c0bd003946be20783b8950717bc1554a65950634b2530c219042e38da47dc8fb1d0a084c72048fb841a082472648e3840e349a404c80b1012105c40848a99a4a134c6b448a78c9217ac237408580520212452c8a511c6229c20b88a891c7106c20c8a68914b2984452841d14c906360c684e289eb13d453648dd91f6237418a88e2a35b06fc0dc8ca6a3570844105820f1a3944a62ec91288dcf1b9c3834a798a1e141453c5025813640928d4c031005232ba545c3cf010200341004a83842a346a537c43107f922b607b90388c1322b43048a8b08322a4a304c60908362a0a285d1a90a1629bc2868a7a8a17142c2878a70a353253c4a885091295469e10885910ab1469608a8498a34741cc73051a18c7211528cfc21900e546760e080728473007c11c519b8cce120a8ccc111232f08d403f5195801601ea8c9c25107220a028c8c43b024a12628c7d06901560c54229518d8c72114a8c5c42b212d462611691878a8e08028c2c3bd07c5460e0908090a30304847dc41c180523ef40438051009e0d8c057825f038145fe072917d802e08028bdc0eb1bd145e601583a8a2ef03cc81c5175832206542908f72a2e716e430945318a623d3a8b8c1af09e545be00e8fa103520b328b6c6210c460f428b5c009002606628b4c12b0129459e0868468a2cb1b2436385dd1e9d458e2678556a2c312e41f3515f86d2404a8aec04301250e1635483791ecd0d76341835d0709456e2db85c307f929b65368951129a13fc4a54a6da2b614342838a6ca2b729e42808a70a2b316841f04fd988523f62825d05b20953d2e10d815b079e10d42198f4b0402093c809515786f619e28aac6310ae53e66234842707913d4e0118f528dbb3e6424b837b0ce51b4e36986dca2a70f3c2b851518206453e21a8468a29b043487c514b886a03928a4c0f30856113a8a3c0eb207145161d48419014d450e0968090a2830f3c2b7513f818e029a89ec39b050944ee04d90aaa27312b42355137836e05bc0028050a26b18948095133836a09fa09ac1350121447e21c911ea26300c41eb8086a25f100c1d9512d848e022a794c01f1e513ce61ee8f38a257041c03d512985a617c288ec20b2239449689280a6a24f11ac23485e70c42174a892c003009d448e315837586ea19ca11cc23900f9448601590d6a23f152c1e8511d89a63c8288dc4070901446606084129e4314f47905117806e3c9a813c1cf204d44562178f3ca2270f641e4504d81224134049501784ae405a888c135026e0b32826c3772099443e1fa8410a21b000c053510b885e119a884c17f0039441e0d583b8a20b004c0cb51038a8e08842d18570a09f056c8275101837a3cca87fc1fd0402069487ec37104b543ee252844ca1f308e403f50f7813603ac05350f582c21322869c5e321a543ce2f182a8a1cb101c87250f185ca079a877c24d03f943b61ed8117011543ae0968fb8a1d310b484250e7880613ac1dc50e587aa13b41d34adf8c0a2b7a871cf6502b608041b8825b056a069486e506587ba00c483250e1813603ac37a50df82c2139286ec191032a137415450db8c0a164c28b50d9a056174c2a283d0a1af0f5483250d5844215c2861c3db2185434e1718612a1a3005c0ca50cf87ba427c04450cd886610d480950cb8a8e08840fe50c9840a15c2863c20500e5431621e85d2a10b03ac84250c3822e021a860c5470ae142fe00f8f2ca17b08840f085a304fd42ee33c86c6a1731b2c364861f0cf142de1ba862b0cf13dbe26c8f6ea16b130427950b3812200fc16650b187da103a857c01f00f90bc680985b90b8e18941788572a15b168c272507587ba41d2853c1bf00a10bc62d190a685430a8417850ab885a034a854c429089d3c560658f14a10f10a484350a789ca15d2852c4030751428e2d184db0ae14286312900ea13f09147b2509d86e2404a84dc4a908a9426601e8060a12f026c07780d2a12b18b41825093859a02fe05d80bf0039424608a8086a11f18c42ad508d87f6215a845c54f08a5422601480c70099421e251844ea10b026c069508380da41b2840c429079141fe81b805ea0fb134c2ab507b8a7a41b283cc06b20ef14f41e4507580523ce2839c0f9207141c6046853b048a4152389c6ed0e2541be06481caa0db10ac1e4506b81f201d2834c42b20cf026c06a506589da0eaa831c02103a6017a830c24d0599417e0148086a0bb00a40274fbd80520222379c6f30c753ebe00180d69f1300c48234f19848e3c62455c1170dea000c04341dd8a7a091c2c341cb83960774166470b80620ea2384c04301211c0e07490388dfb008c7de46f580da3e22336c5ef07f910062fd84008c13107445545f18be218222f9c5f30cd919ae2f9866a81af01b406b40d580da0352069c06d01a5022e035808a853b0a2414e408580d60212046c06b0119021e035808680eb01a403a46ed8dea1bb236ac6f50da9) (ReplayFast.packedGroup 6 0x151c867c6570ae941be01880069eb3195c2a385729d9f2bb401490ce989b076c032448188521202617c39f1e792f1e17e917d01bd15e62bc8088974317b426f4b5f8042498a033c3c100ce16bc0f0926107d12cbe1de8fea95db2cbc5af903901d22cbc5af8ecf01f203dc0758c2f180a2e8425c8073086a11ac32b8c4d08d22bb41438217178e478c2a482fd224e0fc40724f1b885e12bc2344edb8b4a15ca76ac029000d2cbe7678ed500522cbc00f807901d20a3c14480aa9dab01ac147828d000d3b3e767822d189a08945e3820509a60a3414481729d9f431c5af41cb839601848378062839700ec01c8f1503960192763c337067a053a706c1251c193a2610e82f9049e07ea706c43b020203826dbc54705f207fa6a4c4ed0b09332625583e684973d646a4824b19923a246db80371f72450c8c081151d9e43a47064ebd8b520f92744c24b19923a241de8feb1d8e3d648398d489d133a2476a8ebd00623b6a76cc0211e353a267ac8d4900e6394693c8e891eb235241258cc9040a08441048ed91ca249fe01081db02b6136c0ca527984963324933c5af22670f041f250a185de184a820c4ed0a253d661258cc92082383404d903101d2499c00f8fb51d8e0fec215918b014e113c08a80c5083a12840aa8f5910b9425e12390ec9db7435c76d5041849633247f9c01f1fb9092e1258d491fe612e41fd902d018e1f4c014814902863efc6db4ff3849635241f190511b6e40b4013802b2286024475e8ecf022a04841dd8e0d1daa10b484b8ec71f863ed40de927884973fcc25c84b31d8e3b3c81c80f31c1a092c6db81210e12024475e802724e13fce8508ff31d8e41046db913307cd49ee01490a6a26742842d49132a0830f9c2d085a91daa3a240df8f331d7a1c24090903901e638327f9c7031fe6451c7064ff3a08236dc0908ff2a08300a493d9040a14341cc76384b9207241cc7638ed9208a394407480eb1c1a10d4234846b0bce01cc32d82050c42428222bc45707a1428e1198547214549f61e88fe587423f920fbc107086a01ec03f800b001e07dc072527980463942899d2791d1144962f0860ea12b09148994fe388520f4c1e44f55805649c2606c0c72249302e2a381fc86c7037484a42d7814a0152125c42907b600a4044808702320d8c2388f551c1a01ac6058c0d00a2013c16b819d055e1b5c1e490731a9203fc29d819d048a3f8c72881b71d12092c87c853d1db13d560418ecf1eaa0f6c043527b87ba3b6a93cd0751db549de2d783e8a4eb050c03051138852444a939c20900e9499e00f83c124e601949338060a4e740c41e0814907c5499e013801f20620f049338db71db6078479c8e88a4cf00dc7dc813b00c119ae1b0861d05ea1c4c3354f79a4ce3de48944fbf9f7e01ea938c3d3208d49be25e83e6a4db03e407b8cbea4d719dc36f836f06a518ee30d863aa4d303ac0778d5a9f2b17bc7ca45f185b217c292ec36124b914c62f085308a5b14b47ab52678bb20a72798c6b705d23cc2932c10f24bd498e0e98194a4c305341424f559b6e045c767498d9eaa263292fc64f08d517ce30e85f2830f0b7c2f681870555497630e84770be549662f19258a4b7026c055525985c61852153c2e30bc60a9a92bc64d0ae5495625c8468a4a7195c2b94f87821e3e1a928c39f0742471a927c7290039131e2f084c6a49b06bc12d466f8cde04bc24d524b87f62152924c1e700c9491e42792459e9a3d5c03252439ea23d3402f46a586fe18dc352511b8852446a920c021053e075c0c85201803e480291fc26705aa09a291ec0610a5e017a91dc64f0b6548c621792309f5310d40848fa8a473088c0c95237859a405c17c81faa46b0bf406f5233808600727f9c4b902a202440628ff2a46312ac24d522f85e6419a916c0f700e9417e1ed905ea45708a403f5229804608ec03e522780861c241d9811508061202912c4b307c5488e35d8156a4430a6c07688c0a43f04b47e0521d85c20a9290dc03d00c50c0618081faa433148c27151eb843e47aa90bc3fb108d3c761778f1c8def002437b5215802606ac1da43ab87aa0eaa909c66715894846010904ea41f0ef4906c03d0769482e26084f0a41307ec00b80e4a40f031425081549f570e447d55205813a047c070520385be0a92900c10b00f147fe0e38159032147f60e98284a3f708f42a391e2a3f3137426b85d28b0f024c1228586827f04fc38451f785c203328fac2fd03fd47ce1d0843d07a11c2e1eb870aa3e316841f251ef8cae12e4087857508d6137426b902aa3db089c80751eb84a201f4004809285e3087c2a3807d001a07f4100824f05e147a6120807ea3cf007c8d2c22900f91c2e018870b010e100c8d251e580523cfa8f1c15b05fa08028f0c3cf0ac211b21d5c02b0755477e3188554a3bb12ac1f151db8122055401f8041071547661f691d78182103a8eac5191e91474e0908708a3a312c42d283e0a39f04b438451cd820e453a52ec60514b9472e2178496a393010c1d951c781721042882d10500bd471629781e8a387100c8e0c3d70e1546fe7cd8fb8a0bf045c82f4a79844a01f24f5c0f7042601d24cbc10d00fd02ce05980a0931f195c32a84de931b11842f38658891f123c46ac37b0ced234e4698d93099a3652469c4d109a6374a193c40f0c110c860ac83cb0042))) (q (q (ReplayFast.packedGroup 6 0x34a96acb8f05fa04041e780e2a5a7100c57252ab8b224aaa968c53d0b094b3e14d80ed01554b36013902ca59700248c152c189a6085496052c9885603bc22752c79d323a2c2768e9ca58b01b483d52c38bfe17ec24e52c18c72157295fc20521394af63558f66a577101c3cc52b98bda0aa295bcf95055217a42374ae98042032c57452b586d60e72959c5c301414ac629e9112a0530f6483b416fa05205ba957c53d07aa0f2289bc4d3041644da956c36f0ced1326063842082bb05742645139885e44e2955c20f0c724aa629e855884bf0f5427684cd0b2214f42ab851304be1612953c11523154a9629e91e0a54714f48f652a18b9a137a94fc31f1da94a762699292813b027400e529b85220a540cb4a79803e29e294cc291052a16fc2e784df032d4a5e0eb81c705991b4636686d103854a5605a82cca52714f42ab501d8372144a7eac131203a039a545c363040507260ad8a8a833707240cd4a8b85fa088c0fd410584520bf40828a8b1faa020293cc43501c547b60368882a3c3134c1058556a2fb00dc0108fa0a2f300dc02183c2a213095404a836d050143560c79108a1a3002c868506985220a540cc498193020eec2794135807e04d2767c39106ad30161e7857297f701048264bf584aa02525edc5fd0bfe010c1dc4bcf8aee47842ba4bad885610a46484b7987220e6c93c4b73872e077c1424b6d8a8e43525b4c23724a52b961ea9178910710b41e4428f83a247b2146c29105260d52143c297052603920b9c5470add01c6863807111060a3c5b6817320322dca0b9c07111060a3c5b68ae5050e0a34144907316f2195c08784b908d60f3c8f7857516d2132c1048172972f13b45cac667080e2aca331c103024240743314b9182b64272574c1d700bd2b9e2f583fc851f01c4147828d00d22e445ca84b922c245f45cb8ae90ace3d1481c80e908d6001c2188433004e01cc5738091041a4a5a5cbcb9522c216940388b9122fa2f6c8a18091024204ac33b901917f64a54602906904952e565c88071179e3b3c5749039172e45dc07e8b94972f2fd40788b9695d33d1414381210122004481c80e900e6038406f820d087a18b457491f917592f6e5c88009002600fc039820d25252f3e5e78bdb250703f481c4b9180e20a3c145828d00d24a0c25c8657021e11bc23583ef079e109c21a843300e615d400380270122045406b8b9104122b9a862c43f21894276100909d03f94a5e147828b022a04b406b842d17f54a561048547175a15d47b28b110c864272949cae9050e3d145d68f650332065416f9016a2fb22b45e74ecfa2fa01c4767517da2fa4a0e941907325254a0e0808121178f151c5e3527f8a8e15d2935c3cf0ae93b3e8398ecea2c7083407e80749d9f3b3c5fa40719106458c03844258c0a10928ffc12d012947b614f8192a3c716e42e384e4a1673e6c85951b9869e03641ab51638a8e09447e381fca1eb0a341448170a1bf06d479950bd8a8e080458890dea117195c0878f8ea0930f648244ad789da164c3338ad6a0df0f048f8407180e222b45b950698cce20527acc66710f901c62d48f5920e641a40348bf501ee01c2834d0730b52220c5bc854704a215cc0ff833705013e5e10c80749f130f5c7de449f8e12127a4a8cf8124d50bc611f82f0862f0c5c4a84f79842e458a792c3c7211507762c881dc9e470f047914ed585a63de2337c4b50cdd36de1eb8f8894c308445304c318b621bea607c22724fd2f561e08f24976f08ac6db4bb1804247fa2f9c3610be52e3e11191e2963712ec8dc4b1581de41a2588c54723d92bb62a490f495070b845414aeb81723e12571c5ff1f2d149e2ef852691072c4483982870a8e08ac5758883171e195c2ba8b1b1e8a41bc58a839f15da3cf483a843108662b8c8fc8b00963701ac147828d1daa2c22441cb1b15d62c44115854711062eda58dcb110456151c58d86570b4215ca58dcbb115d641cc5ed8b1b20ea2bb25d8cb110456151c2d1925315d641cc5c7c06b051e0a3476a8b1a95d7303c5978aea95cf0a1c5c78ae723f12bae6078547162208ac32b8c31217a41bc5ea8f45050e2bac8f78bb097ab151c2ba8bd5241e3d240d581fc981f303c85ecc31162208ac2a3927f217a195c2b985750a461464837920d17aa3d145d850bd962208ac93f8c3120e64a0c5ed4c31962208ac2a38c311107195c2d48572908b22044228695110530c66188c0f962208ac2a3907320de303c85e9293a28e2e5a85ec2fd040206ac9074c31962208ac2a385a324a641cc85e8c31181d4a461c88284a17b00c41eb8089048a42f258ac06b051e0a3476a8b14a51f0aa40c94ecfa0322f6a611c39f07a12ede8398b1b184647947678bb6a51b0f747de4ed9807a0ef476c4bfd877647c2588c8ad16212fbe21a8c2e8a67434c2994b1196222ff48398bf5228e2e5421a928d185e2fba946c03121ae2bb2588d28f179e4a440148b1100624a32948cf3915d94a3e2a3907317ea451c5ca8ae9050e08842d185710ae6179426a864323e747cc2e9528d97de30c61df8c30a0df01ac147828d20dd4a2e2598f3aa5130ef41f25287877a3af2942c39f22294a0e7a28bb6a50310d4081846aa4c7048c7d44c31965e41cc75e8bdb007a0f948f883fb0b4a308c6188f45176e0084031852d14b949861b5825aa2fb) (ReplayFast.packedGroup 6 0x372e29d825120a9312e7cb904a9893412c622c3911f452d7e253840709912c8e5918072964b09448ff4b23810a081459181d5163b2c748254b238432085c10280850b5e45848c98e46963b0e44128827c957310a4226498f95722b3c3508a4690f70874830487387b60f2229ac63326590a7e2738534851b172432c414f81d623d208fc33b040102ae0e99210810b01cc0a7887b204602ac042828d0e060864266824b0b32153408f90511d66496c762428d84321c0c2a6811f20e63b0208fc15b1e9612e472884690bce196c310862526610216381854d10f6053c102815b1d12408c055811f07224d0414f8085131e0a3214fc02103a62d7c0c8829105464c84439428d899a0814034828d19b233bc2cc925a851b0e449a0815b1d1214f41ee8d99079218c41468ecf06a60a7c17e8b1d0c6610ac64c4b1d963a323c16692dd261e12cc669498f829e0e449a0815b1d1221ec81184b91baa4c3c0a98631022a2c8c01081d316be49040c8898f052217041664b23899a366467785990aaa0f1c29d9085171e325a08fc391015608140a7816310f6408c0ad8e892682047c7868c4b188e311462483dd10e6070467448738042074c98f411f8e06053c102839110f602ac9a0811f02b63a24042887316463c7477d8ce724b6162c8fe4b238c6218cc1468ecf19aa30a414f802103a64c0a439c4b91baa3eac3188f1d1886310478a8ce6823f056c10284cb051e2d7c381820507224d040ad8e8910e640e48398c25185203ac1668e1d023e4b52439c39109724c3c0668faa83932c9459182cc815708640a7887b204602ac6d8824b099a16646da853d0aaa496c3188dad1e9621ca055c20520460e440e484cd1b9637746cc8631261603a408781011b92361c04d8b1501560bcc98a530b87220d4c6ea82f305fa372458a8d86a4b718cc07c932a9bab0e4425c815306a64be41b98dd49b9707242cc84cd043208140a78dcb0a9e18cc381863102b63a241c88ecf06a60a3414f82fd1baa4d045be8dc71afa0b3496e930f096637026eac4b9261e054c7c781389b97056c2aa83c70a764c2c99880eb245d2e0606280ac83930e44102814f10f6408c6eb8dd50a7a163c5c085550c6218cc6e1810f13363b3c17e8299053e36040e4925a970321ec0a78dd502b63a245c08b7f07220814265828f26820b346e58dc30972043c9875341838a4186126827c8393056c7448b8116fe03a407c80eb1b8636040e48435240a418298ec6311ca13ace6cc8633197e3b648328eb29e3b14f42c785549ca312e42354d998a7a16342aa414f90f6408c6cc814f00e537be07b8ec0829f085c10c931d029e0e446f7414fa63a086410b814f1bdf392c1258e4f0b3201a429e83dd0aaa0f243188633084e391c439c4b910cf1c0c235414fa63a085c81c80e90a9a138c425814f1cf639d483980eb0a7a16347338def0aaa12e431892f8829f20ec0a7859910e20f7c43381570d361a8443a8f1d10e5053e728858f1ce50216014905d00a203140da814f010a09f298ec219042e1334725839120e6398425c810f02ae054c0628115263a4174652533f87ba39ca98ecb2f2262395a728c8711cea0f7c739931d10cd36660398e510722153443d88d309c6408c6cc532b9e4a15526ccc2171b2636642cc884b107621c41ef88671b2e4c7634d853d0aa9394682280730432362a43dd023265601cc10282170b5e019c43d8e5107220a0414281b5263a42242d78069194232a429e93372226328a98ec3910b5e12e4087931d261e054c5838b0306ee3c3a728c219042e414464e487b8b5e081403382190a9a07547cb827f1ca209148b0865f10f64a348398ec490f7331c65f858f0c6621ea99ec29105260d3299dc21d04f94ce66688db719c14cc610d82008e1710bc385532ba04616bc9959331040a085c10c8d991b160e441408d97048a163c29e93372092364299bc4b307cd4cc699585af2046458499852ff9b1a00ac97f5331a0d64cc299ac4d30ab60f1c7f6533389660fa2998cd8f1b924c9c6e3532b8b5e408c0ea8f97265608647288db522c214f42c7854d00d2197c6d6863309522afc88984b31b5d4cbe269855ca65716bc0ea8f97265601d2996c58f25514cae8b080f720d636b2994cdab1eaa36ba993c4d3264b163c9494f9787223e5a991c5f90bf61b22990c5c109bd4c7e9209302a63b01cc102931b850a06d48445319824a040417e8fe8a62f3eac8fb930fa61e055a98ac299069d4c4e29e8f40a623085c835530f816a054a811c5b124dd372e29e82191b6201a42a980f920460f24889842b1b96360409492d4a61b16c4983530b8a7614f46da8b8f1b09112603483c90ab6112403a5309a18a039a983c4bd07d14c161e083e8a6073c5483f5301a0e631ea7cbc22f050914e607e8f96898314e429b84c109cd021608a824501094bfe9388d908c1b183406645ad873616b410d8284a5fb11ac0748074a5f716ac37d52f9886a04242354c1397b6304a885c4ab22154bde01b8f16a5eb14f42c68f40a5e713342c69040a4f3040c93c52f188524632977c10f08d54bb61e991eca5d7043c23752e981d638b2973c12125a94b9616e82cc9e2f008478b52cba5963f72971c29b01da02b2970c42b255d4b7e06380ef014d4b761ec91eca5b700ac81652d987b24a8a96bc09b01da)) (q (ReplayFast.packedGroup 6 0x54a0b8c1d30dee064c8318299170102ce81c899b02e201c401f907301ee02cc7618b2f1d7207068328ed6816701c40b8820509f602cc038907309f600fc27181c11cc6134484641c181d208141c88171133603ac01f8b2f097237547d581530caa032c08a82ab069a44c417e8e1482e305c44cd9039007e03a48288ed5165a2ca407b80eb198a32541c8843524c648140e084b902a631146758115048a0f7404541c183a20714166417180e200fc0b8803f05ae41440e042d7a0720e4401f82d7040a03a499e8e891da90b5e10280e9267a47945e2907301d6398c3238dea82e313ec6408d9511a606f479f9039000a0b5c0b84301849e0c020e0cca723ca084c662407180e63bac5dd81c1000e01c204ccbcf0ae101c6839807119aa4a2c1fd8847077a39d2038d07300e20f6c9458ef080e341cc613807101313bae5dd80071dd53c2e8c5809b2592045490380a69dd741cc6e14c49807a0ef41d94bbb83822da62d491608383001c01f8dd3038241cc77c41c1807e4144672803f09722cbc7858eeb07ba00c40e0810f072242440a941c1807e22b47684099838240e2003c099000e228e1e08ebc81cb027c07245a3813e0ff20b2d16f035a0b32051c0c71145001e04c85a318922da48398007220640e4074926d01d608dc5dd8c8e800f41cc04c85a300d200a4039820520723c3407b84db211241740da80a3000e05949488e469e1b440c04c4b6980e62da404c4c49813201cc5b4930120e631225ddd29107220bf40c3834c96d3168c5b49103207203dc5dd84b90a520fa2433cc0510cd026604c8073040a019a29cc4351f5214e417e9208813302642d7803f20a2458476a40998b5e00fc64080c722c2371483580f9210e08140538dcd0132000c04d84b300a6360c0da843b024a0a14073849b07120e6c31586729dab41cc66b41c1805201a40e0905d2112059405180069d132cb432380eb1929266e01f899b115a36ca4cdc03f20e637145c28b83040a0e4481c80eb1b06191e21a810f05fa266c07286470caa005c04f8ff704012f3e2a38bce9ceb3bc46db8ede9cab410c84e4de398460f0a385c4ab0e15372e7c58f3102ad36f6110857296db16a45b64c578c6e3f62625c4ab1e752ab620384a70cce2ab2624c5a3251637041478f551b71310e6678db719bd30d66de8f551b992f3e17e85730ca642f25ddc2050b5e2eec147928b04fe09145e78c3507ae3ef46db8cc0986b32f49468eba979f4ca463b4bbb840a16bc01f8db3198a3b5c1ee8bba9797454c21e8f6e9777422484a8fbc8b87170c1fc4b698b46151c5b44b258cce260a591c3dd085a045c8cd4b1d8cae2f3a524d0d30c26177c0cb49c589620fa229bc5fd0bf214da1c9c3930509270e14882950321267e1de921a8167074c01080ab02b63a24920819105220a8c26f85c10b9a0e8c261907f206e00745c780b28a730454122808a8677009c86b428f87760f9213ec29125c909b633e8ed4810b199441c86890d1e21aa01fc085007e2eec7e5403f807e01ca129c293052a080a0e6d0b922ca3d3c2dc8678807f07340428205042e094c5dd826d012609bc04a8041007e315462b812b163a0744166426d839a09bc73d42538432085c10281cd010a14f45dd915d23fe09b40498095004e0104090825304de092c62281b504fa4bcc70c92dd1dd109f6102854d067509be1cd85b10501094e12985b11cea435c72e426d96f216bc14041cd810a445c0e64253850209fc1cb81ea839b021413e8a4904a62c9404281cd1882310c5dd8093012a01047cd81d11891094e524827d010a073412991ff012a0484136822f16464c94266853d179509b633d808504fa292412991ff012a04ac33b8093008200248ae9325099a132c0e686f720d207448598c350cce0f0c4d34253a64a1334265858f010a073433d854d04aa094c33b826d04e208bc8b08c4b0cbe18d429c8ae10cce3bc2136c58f04de0244591826c84df19ec37b916b04ea09cc7b9899f138a1a244e1426d848a14f40908127011e09bc1368bca84df163c29e9049186909b61478391209a4cb414882930c620d3a129c25504a6450c09684b300124b0c13781d104da41a48594c4ba64a133429a8ec097973b2496e8e06973b03ac7124a4984fa0734042854d040a29242cc8b9c9493081413e8085039a19ec2a68b9d099a094404991ff012a004c020803f025619dc2a6905514922ef629d8554973b094419d4a49a096415458e81fb072215240da81d10526145c91b867d0d2a16dc26f8a48867702540908115012600fc02080130012412c82a8b1d03f60f3c2a481d1052648dc2db8b9d09be462c0cc8c29067612e49774bbb84a2021213ec073010a416410b8205010a09f45dd8e5b04a2024c8ff8095002639b409081fd07a637b429d91ec977714f4128809323fe0254013812121ae378c96e8e5484fb086410b8205010a073472b8ca51c9609441c890df04f92c962cc8dcb1e812c8e31a932c839b02142d781cd03aa312a0e6c0850b5e2c8c0e685350c664cdc5928b73894a2ae2592c633266a39b20e6c5af0cf6081410b910916e62c9433b8ecf039a2eec5de8bcb179242ca5dec58f1eb12eee5dd8bbd21653b3e102825104fd3ace269855a84df450c09684b323fe04d4004801300821bdc12a929b032e0b3413782e102a9) (ReplayFast.packedGroup 6 0x469a178ce811fae35046d78ecb21f203fc1784daf9fae35042d18ebf22f636bc035821f00fe03fc7668e0507ba41ea8bdcfd723d635027ebc5a320e63afa2d1cfd7198240cc6a085a3228e3812896c20525e9403e1168eca9faf12e41f18fd71d9240361dd92db1d693f5e76685a31c0a3f5c8a38d409faf265c102822d25ea3b2a7c6c3dd22593dd62d480b29e9f05447c681528b47168c660866320a236ba2d1cb2f23023ad46d784b9086a168a739c48d216139c61e08aa78b564c1a51cc6330c72092a51bc0e9206128d651a8a3714721a645534a378cfe1a3451b4a35954228d43418aa29cd3088c8074e619f7200dc93a4e57843a0a12725c4a31e9d38fe10880749bd308448354d9395d2405a692c58d09da14f41ea8584994b08248354bc187f62f025fcc3790ce52f0627180d314b12b862f28f7509cd2986005801100c523ee53088fa94a3004c0068062949b08241088e62914b104c45249f386e20802454c3fb14b51a164228685149a22a44f946858d0a1a3433f8a5091531a7c34488a893e71a1433e8a4e91531a5457045398cfa1a1c5214323857e174420742e584e60b9495a424186460ca44f940d39152013e26684d11a4d00b629c8d2501a6395c1208d93005a39847da9033021a265c25c916100123294102858b012609141388e3f0056013c0628fd702ad00b629c8d25259637a40168e6906a3128c964424181a62fe472b40d394020ef465280d320a2364a069c5391a4a457450083bd194a2f041f392cb1bd21c2408a918b1cc2265c1388e3f040a043404d802d1cd210b4122858b018e09a406b80d301520df418682f30532392c1a8824124752f0629c8d25094212e473092c9205a37a401492cb1b2528067f592168a73468c5e08d93140239c4652802d1cd2417c6f4810300e622b410285391c9539c65978e571782364c5fcc02d1b6e39a25e0d03901f23984331917a977f06bc84a4481880e128c24046d181f64bc2045c43b184500b60458e610da232940168d2514022efc5e08bf9233a364a5fccbf9239e395a5fcce7315ca100c7ce46d1805a349473991dd11de38fc1de8e5720723c6407480eb1b262fe46f4408b805a41cc69240898a921382016c02f0059021e088922a805f042c915402da01a00b46c9802f0012450a017c07d1c9640340168d931cc239cc8f5822d1c7e4aac738402d9ce6021c5008bbf1782022c044802f005200b4652801f1e5201f471f8205045a39c42c881dd247e099c1b386d0811739cc7308245048e38fc10f807f00fa00340fd82f3162a03fc6f440879402022c0438247005238fc7948ca4a01b392c9a284af021a487c8198fb51b263294005902f1bd2026c9a38115201a05429a3c0291402021a9a2c0e901da01ec6f4800b205f049481751978216465a99fc2f31629288e03e800d21392806500933f1b25280651191cf14014a7e38483e3091a47227c6c2e7019928065008e56944739a41ec8e7294030f5473948efa22e01c2470c6c10a421842468c695253d1b4e14e86d303850c6e28d860f1f1a16ec15a84f2862f17442df83f8862323bc5118313140102de4688317016e236418588da816f0c6c18888e0816b02d405b80909a1734fc0778d0aa68719f44215341810a21b299ec2c7056a03322d1c1031ca211a42f39131022a168c817461d81260ddc04842f58c3a0bd216fc021032a0b7c94b903701394cee078820d00e94cd61fa80bd01414cc6083903aa6570a54149821b03f54ca602183b4a5cb10ec149829725c94c8632b92eaa63f06f40dc8b0aa56f08f495b51e9821647a298ad18915e148ce14a8297073e48ca143c103050d4c2e2688ba8a6030a4c1488391045e0d32977c293052208d497752f9848e313a979c29316214bbe1c8834ca5cb049407342538a8e094a95bc2930522195c087835492230a6c488528d80e62d7292dc2930522239c46d5237852a151c149820305760af412d521b840a461a909c22b230f0a541499186a4230c744935209844a481e15e82bb052a0a4c12d81fa905f0a4c1488829905220bc18a8842a35f2cc40db8bc8a3130a54149918893df0c7c18789eea34315342e785bf0522058c14d821509a6139c4c85193852a0a4c1109186a2cb086c7d4c1d31f51442608382869fab10ec7ea48e791ce0c54470510382120a1a86fd073168d0a1e21a8286a1b30a4c14890d921be28941848a08a1bf0a4c148830f063e27b286cc293052227c450a83151485432e0398b46a17b136486c4f7b9ef6348a84ac4c509e5424617092b6a11b084c83550898c663c72831c0fb234141867aa8d66a0bb17a41564aab8c0a101c55550558c0a1442826c3d50cce129c2038484a09716a414250438c0a484a820c4cf1eb12d0e2e4865a817302e42094b4196862d041664ff784a2432a7d4c02113853e8e26890409f1713b44064f7b8cce34aa7b0d21d00c93d664db89150a0e26ea7a7c42901e6113a0bac4d102e9380e0758e029e7f094499d4f31989e31441664f0d8ba217148d74eeb8cce21b2744cf6d069d39d632b92f894f7085c03a4a77843a07f24a7c4b11e7525364a68a7b14ee141c4a74dd581ee03ac6454c278bd60fe42e684e4977718c48854b819ec217341fe40b3816601ca4cdc1d30042056c7bd80aa884b16c499b42d7895210920e2c1250966)))) (q (q (q (ReplayFast.packedGroup 6 0x78e1b482e1055216e42db915f0bda056c14881e300320b7c06641e38282051c17082a906d216dc13e85b922be038419080cc829f45c41dc40cf83c639fc0a782f10852033c65684a3089e03a42268bd31c6e39f46cd806b07b60f247e28d2d00e63ef42a78245212939f60678cad029e0bc40f18e7f1eaa39f40218709230604548c58df097a7033c656814f05e2078c73f8f551cfa10a4251844f01d203e496480c71a5a37c4210807b2596100c0048d9b076600a41dd81cf1d05078e0678cad221a12e40a782f10cc645846f881e322ba3a1c96c81c10b4a092c7b584a71dd5078e73e814f05e2033c7aa8cac829f033c0a790bd1cf9073e0de8052829f473c067910d1959033e0a780cf1fd60f047418b2f202a39f2067cfd71a5a053c25990eb1b3639fc0678df12322100c8e08e7d02270ef491240cf819e10ac87b9085022640fa0a7c1cf17a6366c0f1824b05e23f5c69684a7201e0194743866723023ee47e58df10276050c7b5814e97a7078c12581cf05e2129c8078065018a36dc73e803d225e10820f1c1e3204e39f20f1c2f1074a39c476b41cf97a62f440e781db03ae071c7418eb51f36078c6cd4eb59f72366c0e781db1d06078e743902720ca39f20e7cbd317a2449c0f181cf204e3ad48df8d9a9d6b39f47eb8d2d201e443c75a906b1fd639fa813cfd7204e34b2893d00f224e366c8c08fb91be204547f5918b1cfd449e8078fd71a5a449c8138e7ca24f38dc74184d11fae443c1218eb509c6268a7ebd0331cfe449c6cd90eb25963f5c1785127803e3f746f8809b206639fc81880e91e164b240a59185014e39f420c91c0a21f443c7434fd98c663f62887d06f20ca3a0a886d0511b35127e255842f025a33248ff9231093e0e1488550bda5b632b2855c547044e2c440ad85710ae6137426b8e550c4a47ca84acf65038141ee21a8c22a04f41cc5978e7ea01f0ef48075015a1d6366c8328e86a01f0bc41e08ed69faf0d446f84ed79cfa3a0c8728e869da3183c7a385dd0add3b362918b809d97189c3384ec3880e129c20f4ebf834a096a758c0ef1e153ab6384901501213a9e2a381fe9ce72b2471d8e7319412b265648e99036e3352564c1b9037a32c2504c39f078525e65048309148514262e685c70881141628289728a07140c284897109fe25e2284c50d0a0e2b22281c50f0a0614244b743af95c600741d780c3082536a60b5802c8c87190c2b0865124f932ee259812d026a025475f8ec308213036009808f040522ce45888890a1e22ca51bcc0d197628dc8288da89d3f179c4624e95813637fe07680a6946f303465d80c7146e3a7c3318dff21ee34ec90f8fc1132e3a9c08a842d25ae3b5a606ca371d3e3b2c74a8c0d1d4e43ac7f58da9078200c475690d71d613b2e51b8b2f1d3d30366068a371d3e3a541e984071b6e0ea46d480031f72045485586631bfd303651b8e9f01d240c469d80eb165e37fc74a86631d9528de51b8ed11d4d28de7668c0d146e48948758da91d9a007c1de8fdd1fad403604d914525913f5e6ff8e951f3b026c964803107ae451276bc22904953b467668ed1210d303665d8ecd181a3b4607780fb1bfe04141254ecda0e634ea5c8c54717213b2e6db8da882eb0a6c0ba4ec38b9210dc5fc849a9d7f126424e843917f11b9e37382f69d7314340b588d08d7f1afc18d4eb5838246ac47d8d2c9d0b06dc739c1bf00593936269802c8a731a2429c4bc784562f1a4c0c1af130107761ee81dc9c9312bc75a48e185d22382704c10b25dd0bd61b082f49c0b0f0497b4db3818239ca05ec0bd221d161e1ec85869a8b0f642c44cc5847a47ba601c3cf224d0136886804c9803483c00f91330a3e267a0e0cc011b6607048288cc4838335141de8eb918063b4460081c11b6535166018ed107c612f41258605248d300e1e083e31c923a146008db307823b5c123922505e239c4125866709720fec4308f6b103930066018c011c9a35146628fb9078204ac09383e3204e050c0324d459c0a3b0c75f8d4525963824764c09b25bd3afe8398ec29c9b38147618e491d0a3b447268cc51d7e0bc48e7900b1d713afe7618e4d198a3d5475c8709022a04848c58e089c9b46047dc92a71c1112061e984809c0b198c7048e05198a40cc7dc90eb1a8a045487482f09c0b3fac70283bb25f63ae47aa82f1026a04b48ff8f9d082248c42e48bf89c0b012c3318e0922c23fac7248e851da20f0c8bc81bf0e1245748e78115024e095c75f83b903563d2427990950b9a16ec2e3909d040a01cc6a28fcf1c9a47141fe8e0512b13afe178842d0972103c21883ed22ce42146a24e499d92331475f8ecb1a8a3d4c72680c720b236cc0148e4900a606f47684ecba0b202ca75fcebf198a3b2688b80b31e52351275fceb90056392476890d71dad3ad621791669d0311d41784e498b5e0a3c75c802b266e49c41784e0589a2134c7684d41877649da660c03d1e2d288e26a90bc8b4739542ba42f19fae3504178900f05e208142d18ec925ea3b32178c5a31d923f5c6a082f104ba42bc7ad807f198207a472484d1036e1fec8f184e30a8e03fc51145a39fae35042d18ebf1c0a392474085a10b563b34765824b0c663d6c102932c9d0344cc660900d07c9381676682f11c0a44747654e0585e241bc66085a1051e3cd475a4daf8a7a) (ReplayFast.packedGroup 6 0x168441081db057a0aec12d82bf0092060e14a8293052e481c0c1820290430af415881e5241e0aec2e5867304b60afc46188211e622f24269884a9043208446384d310bd231e5c18f191835230e5f68ba917d6134c410c86f104215fc43b48c1a0fa0702432c51f0b89217e5b58f19176520de88e8b6a906b008494d470f975e06dc58946ff89a62ea2361c29305220c3427486c10d861bfc18a831911811bfe1498291124e0cac461430d85260a4437f830d24211bfe149829111820c2446146c38cf60a4c14886b10d761b0c4c3893d126626144b583132252233c37f813d0e1e49744864833928e25d44be86c109fe2612418c29305223f6c1498291061e0c7c493482d8c6a496c50d831313f11f7e59a80b916251f6e01092988d3b0af415d82b1057e13340e4467590021ff427f87fa8bdb4cbc30286310a050fd64b9896512ee1a1c3354343948e28341848a26867f3a1415e82bb05620afc0e481b9160509f631a837f128d0996011929a830f20b4184883682b32e2c5ba80b986fe20ba04bca3d0d2a2ada03cc07923ed020665880f918bd01e60a6807901020d04198834305c205041c383951eda061c0c7809702b2015c05c415988de17b41fe83a107e2435204bc3fb05220b840408331068205041c380791eda05fc0c78097029a0e441ca833f24020fd40c383430fbe099451b815917be34c481b806304fa23a434e85231d3218143ed427d81d637d47f480e30cea09f23efc29105c20204198834102820e1c03c8f6d02fe063c04b814d07ea061c4ae43f58bfe494481b801d15c63fa499a426581020cfc132808100f2025c0a6839505c23db40bf818f030e0e1c0a0834106620d0c0ac80b907ea1f5a05cc29100c6298401d903701be2b3405c43f580ae1f7c42d872510ba215441880d10a46007420b87e110a60fd47f48f1084cb099440347e7878213923f2c0eb1bed1f8e1d0846b07fd1a7634e89050d2e240234ec69d120502262af80888c5f18bc7f2470d8782138a2e1c67d10090b0685684e680f301e48fb41a39a7618cc69b407981020cfc03c8a830bde0b0414881a3070e170c78a41a38042068a374c6e902d21c323eec0ef1a1101e60a6807907c51f669348e1e84fb11f474b40978bc6020417083950c2501e603c8081067e201a03cd1f704fa05343ec82c1012e020419f834100ba016c03c87dd1d3634c410b8fa71c751f761c880808fb302041a0834302b11c060be88ea84fb0b8413e80cc8dd3235c4d7844b135109f6040838702820534374833f06820cc41a1805d00b61c048688ad101be2b3405c827c8e03020419f9201029a0b0404b834106861c02386c95f12ae112c4634701900e056437346ed8d261a044e346e7949a1b9a374c39501011b9e6ad820b1a4118ee1e5801c8aef10d421880a0858305340408341068611bc541834106860cc423583cf1cd1068e0e38ad081734b0c05c4097812e2b340408343067e49ac1a08331029a05041c3839501c6068c13e80b98bf217fc23e8b9b187a0b0405c409781020d0c19f80970aee0cc413b8ea68bab0b245fd417998be34d40de8d1a82b30c843eb4097a3ee05e4040833f012e2a0c0ac80210329153e3f080f91a32181468942c18582153c06887d90d261f722a7c8370d2620ca160c7e30d261f9a05cc7db106a03443f2409781020d0c19f8341029a2c741608141072a025c2ba83e3079e15141de8673093602e43eb83211b823a5c76e8f191de9078e25484a31acd068e935849a82f3020419f81a503460cc40fd408183c6153c04081a502f24872040c6f9010102e623880b908f9020617090f31f2a217c0a3814d1f2a11bc42a886505c22b4c2a782c1073a19ec0a081e31f2a112c040890f14420d7c06883190c360bdc376870d0552175431d408190ca112c1708ad30a9e0b041ce867b0282053416481e31f2a0a442eb86e70dd2143428787010632033c0dc81bf1c8e32fc81b8021055216f42f68f13152e1ac404047019f2a0b8495c8a1e8dd319ec22585d70be21c0437488310c770c6431d46e7921624dc1af80d10632186c373863a8a0b23d428288f891eb23d446484ff119523d6283850d11ed070e16c819d0385153e2a788659f2a051c3eb41818d261a04483417982f206040fd45b7841e350a27ac4fb09e9153e0a685b682fb2a3c2258a9a810303a4848921d1fd2153c47e808102fa00741e5849a8b6f03a42db836d11ea078c43280df01c6005c7e9486581d2424490e8fcf11f90c86190885e8fd3033c07e80f51a111f8670e86051c4511f623e88650fd211cc3f0486588ea11dc43245b785c216da47ac2e106d616de2db827c8a9f0b842a748f38d0e2422478c8f111e619f447a49038d26240a569c2e115a603325e9c69304952b4e17082a90bda02ac90e4ad182b206522dbc5b705512b3e07e80f1173123f647e8acf01f2380a567c8fd1a15218e6a180f91d8111f6436886308fa1f8a566c5fb06de09f2565c6870d262b4a47ec0f701da3e0a466c67d12d91fce427850d0fe5153e15485bd0141141647e85011199140e5688acf0d022ada0f1c1e3243913f628184fd159a141456543ad88961e6a190c44b10a9078e7ca82e1055216dc2de829106d205340f181f30316060413e85e302b6033481b806303660b7c42a8853082e217216fc3ad0821)) (q (ReplayFast.packedGroup 6 0x67c1588fcf03ca173c2df82bb052201dc273808f16522f0c0e081b705360c34494892f073a1344361408f830601240cf82bd05620794047858b0a7a070c8f08bae8387173c2df84e7057a0ac40f285cb05760a4c14881c3067e16ac32d839d04ca0dfc4164265853e2cd20e1c2bb05620a4c148830d09d20e742d586c30d761714266883311ba0cac497408f8b9e16fc27382bd05760ac415f8291235e3cc45e48c070536134c49740778092060c1588fcf0b960aec2e882bf00ee48cc1328015011e02540fa83d103860e7496584bd021a1ac422084110939070e13e82bd0092060c0cf82b103ca070c417870f0fe1070e13e82bd0092060c0cf82b103ca070c1bf8831067e16ac3ef829f836e2f3213ec5cb0b7e117c33041c38092067c2e585d1180e2c4c5f8912117fe16ac965810d19761102047c04903063f3c13282bd0b9e01dc91984f9033e0ac40f2858b0b9616fc15d8293011e303409e853b04fa16ac339865b053e070c41888c1175d070e149829104c2070c387429f853e20bc387429f85260a4448f8935128624a44a489470afe0c54603427d8b9e16fc270833f04fa1fc419f829305221fec3f787ed0d3a0c246038bf122422ffa13ecb29187e306c8808bc284cb01dc15e819f056207942e785bf01223e84273813d0e5609942d5833f0e35099613284d316520704629837f036e1d5a132c5bf0b96196c5e18baf179a0dfc31a8786833f173c2df8fb9006e42bc00f90311f420894273872b04ca2f0c266819f005909960cf84d309a230fa0cfc13b2479060e0398b472312060c0398b47033e162c2ab8bea833f067c5f584d304773f3c5d4419f8b4208fc9858be683072fb42e585bf057a0aec15882930a7a2fac2d085a51622461c90985c517ce19cc51b861103ce2ea42b4856b17a20e7453683df21b213440accacb0a0502e630285028093012405c923702b2432c2658beb04ca1bfa0acc0b90b1648dc5f5929317d902e602482bd0576096c2c585cb0b7e0ac415f8159017213ec11d827d053e067c1688f310b4a19cc308818318a90b460cf81590476483c13e82bd0576096c78c825318350a7e15e82bb04b60a54149824704a6080c627853b053e48248f08bc8853f2d847bc8bc9200e20d213ec15901720af415d825b170e094c97a8b8284770af415d825b033e08ec1298b828477067c15e82bb04b60ac415f823b00523ce41298f308477067c0ac80b909f60af415d825b0b9616fc1588b311652091c2d286730c222cd40c1c18307be207c41186871049067e0ac80b9057a0aec12d82950526080c29d8f42830b14f47a141598092171428c85ab0b4205645c38b83030a2be413e819e830b20d441b4159857a173c27c85c50a3a056401e83b3244a0c8a0acc5c50b4213ac2c5815916622ca412383dd25a10566024907505b2171415d85a1057e0af41588f310a3209948d78bc909a61fea05cc2bd05760ac415f8185017216ac16840b9830a0af415d825b0562056491b85b304760eec1ce83b501722cc4123829e817316fc2e5865b20ea02e462a423b82b20f7c0c2858b0b660eec29583b504762ca483a8c4e847708ec598853d00e647845789229160508ee15f85d1082241d440482d9226e08ec5e443b595f22ddc816427d97062e2c2e585bf05760ac4903920904522dac1ce865b16ea06dc13e41598576061415e82b1057e0564168cc4116fe41d40e441598576172c02485bf05620a5414885a102b2481c168824725f231541da807316c21bf411491af073a196c6038635128d0ed61bf8c0704520b660398b6085a30af415d825b10350a7e5948b350b9616fc15d82b116260e7432d83b482b30aec1588159073a481c114819e82b3168490385cb0b7e01cc59d822902b1067e0398b3a830b01240c2819f0b4216ac1e085cf0b7e0a7c136c5bf0562184a0cfc2bd0576096c6208253005a447461f4185809601240108835138615a40c2819f2531070e40b83091031067e0b182bd0576096c2e585bf05620a4c14885ab0a420e7432d81c3033e247c4e589d313b2276c16885db0be1067e149829105b20b540cf89d113ae27a44f383090bb209b20cfc2d505260a4436a89e513aa273c0cf830f0bb61b4a36ac29305221a54468824b061e272216cc91d1246234449241c3838609844188c07048e2dd20e1c2bb0b9619cc14982910386294c4fd8a55143a292c4a482d90bae17c618a826d833e1b4a0e1c26d108606741498291038627dc50c82d10bb60c5436941c38bae070c33e86d50e0a17c2136c293052224a449a8945128e0c5413641858092008411189c280b32fb42768bd680930ac415e804903ce0a4c58880588307277c4c489e30ad213fc4ee405985620af402481ed03ce0aec12d818500b2060a410c8c317cd061602482b1057a079c4108185240d208602482b1057a07b4432920f1042217c461cbed25ea2faa42fc85f25ea231a42fc2bd05760ac415f8f31099a212a410cbe718822dfc78c8c18809321942e585bf05760ac4292852f0b561684410804917da315442f839d0cb602e605c8c0690bf088c90343b586fe18d44ed404990ca149429785ab0b422084024807324122d1a024c8650a4a14bc2d585a110420a4402483b522d6009c79c82bb0b9616fc1588223073a056632d815880932194292852f0b56) (ReplayFast.packedGroup 6 0x12410285a90b62070c1688163061a2d7403b8096861b01242d785a903860b4418685bf0b9e058c27082b10b62184415d85cb0ce6171410282950526085c62981fb04ea09dc53683df010a19d443c850110ed0c365ac8217187d0b462d785a90092081414a829305a20c345e142d1809208142d485b105a201dc22f42d18b5216bc0248205052a0a4c168830d861a0b4e2e785bf0522137c0c942d183860124102829505260a4404b834f04ee07ea0e1c5af0b7e16c402482050ba20afc8578f5300fa0024168832b038600b45e48bcd160644845d990891b323c341fe8bbb1771070e16885b10b5216bc02482050b9616fc14a82930522085416981c317fd0b4e2d78049040a3d4c168832b0b5216fc2e784e1057a0ac485781eb0b62184415d85cb0ce617141488a6d07be0b4c0de8167166a283c503868714150b4e02482d1042a16bc1028f53065616a42df85cf09c20af415890af03d616c430882bb0b9619cc2e2825d05260a444b98939125e25bc4bb896505a60fd417a83610afe1a1c37189210de209dc1c1894085a316bc2d485bf0b9e3d4c2708049040a0af415890af03d616c430882bb0b9619cc2e28b2905b230fc62981bd14da13444b983df12ee1a1c4b2429f96a23c2c5a041c383f609dc1a791990cb1025e04b821704322eba04bcb45042a2d2a03bc3910685012614f80970092173c2e585bf05760ac414885af0b5216c42e28c3f18a619cc3088077076a457413a827109be17640c981c309fe3d6203bc0490b5e0ac42df85b10c220aec2e5867309ea0a7c2d481c118a630fc2e28097222e0b4403b85cf09da176413d8279045e13845e18a6d037a0f7c56e897f0d1225ea2ecc9a5138226fc1ef8687136913d6024829f012e445c168807709ea0ed42d785a9224230fa27ac307012e0124149829122ba09dc138899508bf172c2df85a90b62196a1dac29f009216a460d43438b9616fc1498291069e0d340878658853f01242d78049012e01dc2c591eb0a7a00fc7a08b58838726ec48b8993137e05662808da8812f01dc02485cf0b9616fc15d82b1038616bc2d485b10b8a19cc30880971f5242bc27082c1076a0cac4db89bd137615fc344898b04ee267204bc0490b52025c10f82c0812f01242df85b10b52172c04b821d0cb5025e02485af053e070c2d485bf0b9e138419580770b62171490783b504f209ec15886110576172c33982bd0686025c1ef84f5043a2ffa04bc98f02b2025a1dad2f5188d0d0e02485a90b5e16fc2e7829f09c209ec2d8807725ea0a4c1488c47005a18d4269834286571334726430d84ea07ea14fc21b0091070e02485a903860a7c160c0b316b90a7e02485af03860a7c01f8b58838701242d780490b9e16fc1868163058216a415e82b1061a058c0f585bf0386184415d85cb0ce6171403b80490b160cac2688a6d1eb24bd41ef827b046a0b44629865b037a09f2195d29d187d0c3602485a905b20a7c7a9802c85b33d4c5e142d18b522ca214fc0770b164c4a0e1c5b1009101de024858b0b9616fc15d82b10b5e16a42d886730c22315403b81c3053e0b4410d82bb057e0af41588f311882173c2df84e11792133c2f642d185760afc15e82b11e6231042e285cf0b7e3ea4270904117910a7e0248077222e16a413c90af01662d820e1c077009216bc15885bf05760afc15e85a91e6231042e783df038609e40e984e11792133c4d141c3809216a42d885af07be01dc15885bf0c2231042e285cf14da1f6c2704077809216c42d782b10b7e18442d48c410b8a173c03b83df0386137c53641c380920a5414981c280ef2cc40248295052601dc0e1c27504f207ea03bc04905760afc15e82b10b523cc42d78c4100ee06f45e48f53030700fc5b04077809216c462a85af056216fc30882bb0b9619cc2d4807704f6244c48d8687122d01de62a82bb0b9619cc2df8add04fa196c10e89130d42245a024c18300ee16842e28049241e4ca41ef829e830701dc2d082b10b7e1694308818300920af414981c305a207b458885cf0b7e0af415d82b1057e139427a8c1903923cd401642d187c60af41588fb925e6050c92441c3809201dc2d082b10b7e169430885cf057a0aec14a85d105220a5c1ef81c305a23ee401b918125e6079c3f39189230e484c2b5839d07fa0b647d0863b00be1cac233813b11fa1d143a687430e9e3ae43a342d98b7e17441fe82bf00b60c9a168c0770b420f0a14fc2b1057a01dc2d081ed0b7e169430882bb0b9619cc0c1829323122c448c39213067e15ac1ce827d00e62d9213ecadd20361a0c34a869b1589070e2d28cba811f13ac6a2407780ee4a3403b81c3011d09961328b60838716ac0c181c316c206145ac4265a5ea2d620e1cfa50305067e1e083e2825b30847aa8c10811f01cc2d98077030601242c58b6116ca14f409682450386023c8a18009033e0f8a0e1c53d0966023a096c07700923f2c578915d012a2d340968f5516a9067e2c582910a4614bc7fe91e11689023e8248b5480ef01dc114807f022216fc2e883ff100d01de15e80490306067c1588fcf03ca173c2df8295052601dc10084e70a76023c0e1870f175e134c48a41c383060af415881e5011e16fc2c585cb05760a4c14891a11e8200b42d5865b073a2652047c29116522f0c0e081b7122101de15e80490306))) (q (q (ReplayFast.packedGroup 6 0x7b217fc54b05fe39a21c1c0371f610d7621b83d085b3168426c82d90ae50d3e1f991f886870f7c43542a98bd20aa20d4c1a904b50cfe4f08f6b14fd0cf62538aaa861b0acc12d42e38b1a3de2026c0c7015a059c02642df9fee09447e342d98c8a174a169c06b10e50b46144835b1e3e0a52160c2e90c21036e31680db22bd0aae22586f306b90a7e1bb9092853b0ddc94a42958bb60c7c14e42738bc60b8c15540c3818646c2132d1bb00f1090619e913483f73b2c7c0857283d716bc147418380160382096c3bd07c1025e318845080b301dc04b81eb00b24c54594405980b2025c03b85bf0562174415f8291025a382406683fd03060b640e080c70536225a096c1eb00b2025c09641eb80b2464c04b807700b201241498b29018e02cc87b9161173e30ac7ea80f9210e30da0e4c46107f1060e8c98058825b464c5ae409780b2025c03b818305620af415f82bb025a07247a981eb0656173c2df854d09ce01242e88615019a0ff428584fd05be22cc542841b1531060e03b8059012e3d4c158812d0656173c2df854d09ce174415f80cd07fa031c457412d80b2025c024828f0b9e16fc2a68f5309ce01dc2e882bf025a2c5c58184d308220ff45428407266e2c7a096c059012e012414782bf00ee09042e785bf0a9a3d4c27382b10ba203341fe812c82a301241f3412d80920aec15f93371c1204b4884810d097204e40a8412d857e1744208854d0092172c2df82bb0cc2060c0fd812d04ca12f41cd90ba84cb16fc15886131472106c552424180b247ac04b41838a9a01242e585bf0cc222bc45885511169025e132854d00b2173c2df82bd05760ac415f803f0306137c5ac84cd012e09041c8930101d2043c080829e84830a440c98b4b052a4cac5b082730482366214ac04905260a444cc89b9132216641848b650736267204bcb590b7e15342e784df00ee2bc402c8049057a0ac40f58b45252206f404b89148307016401f826500920a4414a826d03050a5602c803f009209942a685cf0b7e132c27381d51f2e0a145a5839b16ca18d478e8b6084cb01642e785bf0a9a099410d84e684cb0a541028059007e099214ac05904360164024803f03072d142698183077645849868294830701dc02c803f15e2012415e82bb05620afc5a68f5516aa4b946648b4116a201b421592af03050a565a8854d0b9616fc32c8b650c6629ca0c1c18300b109b60ea819280ef01dc02c91170b9e16fc14a826d09ca464c79482d105820cac024858d10e10b4688b807116b109b614a8059232609b214ad16500b109b62df805900920f040f084c107d212f4136407780924cdc03b423b8656215a0fdca85151a154454441e581f2421a03bc077183e00f41de8323076501de61c8db700b2445c5c3405980b22d1c03b8bdd050e451c5c94077a1be016611d81e500b2483c2e2807720de2faa02cc05900ef15342e781e500ee08140b185bf09a6208427381fa84a70f0499941fb8782212a02cc2bd0b9e13e40f281630b7e2fac8378be709ca134402c886e83cb07942e582bb03f62f5c14a8be1064647241d8924d0cf22fb45b783dd00d6094c0b185cf0b7e2fac27384d30a7a298c53a847907910a560f28049266507ee0fd8b0a83cb07945f38b0b07762f5c0fdc02b24e22f84024933683cb058c2e785bf09f61394268931f09f60af40b182b103ca012415d8293052224e449781fb17d6151c909856f17a20c244a0839d0d6e171427e41fb857a058c15881e5263e01244b8858d17d901de8c381fb168e2fac03b807283f72fac03b81630b9e16fc15882bf215e2c2c27384d3019a031c44a40778092085c10a8b47019e041403f83e71726044425092c917b90126024807703f60d3c5f582951752085c10a8b47067e033a14ac07705a207ec5f385ab069e2fac0248205052a0a441868193033245ac29782d2861b01dc0fd82d117ce16ac1a78beb0092081414a82910a4a148c0c8800905a7008c5a38219019e481c1a183e3028a02420fdc049040a461c16981fb00920c34105820f168a2ebc19fc049038708140e1430d85a607ec0248205061a2f0a169c1fb00920844104921b178507ee0248205230e01240fd8211041a07048398c2b2206451c5cf41fb867e0b4c03b8049040a0a5414881fb036a1494297851f0332008c578920726522d34015805115e10d8653a8a710cfa15520fdc33f05a601dc02482050b160a5414982910322064c01184cb0a42148c28c8b5d240e07ec1008b612652091429d85ab169a2d941ea90890aaa40d48248b510cfa1a045aa84ab14d10b4e03b8049040a0af415881ed05a50cfe0b182d10092081401089c303b60d3c61f8211067e2d62168c049040a461c16884fb00ee012410285cf0b7e0af4158836117d6085c5d482d303da008426f906886c30b4427d80770092081415e82b1052a0a4c1088209076a2f0a168c4fb00ee012410282bd05620a5414982d1069e0d841c1833f168a0ed6903820105a60f348be81ec867f01241078077040a173c2df82bd0562174485781ed05a60cfc5d784e100fe044419583ff12b10e0e03b823b168d0d8603b8049040a0af41588bc316ba0b4c85781ec869f486c02442d1809208148c38077009208141688beb061b2d7410381c303810b4603b8049040a085410580cf168e070e085807e80ef) (ReplayFast.packedGroup 6 0x115e37e800f0aca159c22b83e08dff092c1068a368dfb15b42b284db0042195c0068de3086a3952311c0210046136c6af8c651ab234c42cf8567037e06242b2856d24a60fec4ad434f8bfe188c1a745f185d617c2379c0050fba34c2375c15b04464902371c893083a26b236ac5eb17011b4e3b486950ecd02760eb802100ca29441708190807300e404e43ef87de0fe2367c36d06d602521adc0af06b61b32120c5e114bd036606c837304811aee2ef88e08d5f10bc235411d800a343a068c0d10239063e23892ac82ff0c4c18a88fe80af2a0c336817f031e0fc48dd90d500ae47da334c235215d198688f90088ae316942b8462d80da4b822f8c1a50539171626881b920a512ee266855c88bf10cc8b6846c867b2af455f8695147d04be25d925e804b19e436240058be203ac07c806f01d2001447e8c8f025e37d488b8391067a055c012805d016608dc825402587d24c342d78024867b03e400280eb025e37d403785f1191e12f42598e1b067a009447e821d00cd04be07c800501d617c4647812f097a12cc70d9217067b388c1e083bd0fc23b0c707412f825e0f041de8e1d1c1e0cf46be90eb1c364394710433d9e323882097c3e900e608241088de51c3e303c2d28025a48a1f844274005804a03ac2f880051f4a00fc6444005836203ac01280f701d204bc002845f007e0cf459780690b8a4abc2138e510c6236bc6cc8df88b8b384c6f984f784224bd219ecb2f067a458488b8069099a381c70986b1255e127e2138e5088bf03a40758025025e0014597854d010602cc27b845f099a1b3c6fc445f88be37e48728df2825f12e42178f8f1e364cdc2f383fd118a172424c8497025e1aa4339433d899a3602002c0eb165e009401f833d1c2e38a49388005004e36145d18ba51c5e37f47e58fb9024e08447958d931bd90cf60758b2f004a3e946f98db70fc9009607580f701d2009419e849f0b8a38cc5978e1501063c640598dfa8b8b2cbc25c85c50cae192c6e58e071c02382c12586051e32164c06785a918962af425382f08b8b12e4728846f079e10c41fe85eb218e15d227bce111e3237da24fc33d01d612e42f880e91baa324c64a8657211639449758c91079e10c4219849f0b4a32648928671192e129c821449f95ce15ba19ec5f101d603a40d88afd1baa2bfc64a86570b4239441e583cf0b8a15ba0d8c4b9033d00962f880eb0362009213ec1b91f4506c625c9161033e168464a416587824562012c0f701d617c436984b900de03a40d8839f074a2cbc57e8c9315fe325463886bb0d5e18b432b908b22c20f8c021870922ba47146438e5125d6169430e8127037210cc01291250ce232642bb827d071a05920d8c0f701d617c436984b901d206c46468d7b1c2a3ee487583e70cae045470885a51ca2385c1ec8e19084e129c8cd41b181d612e42f881b11926360497486611f720f9c08a85a51c5e413471841b181ee03ac2f886d30362360c8458d7f21ca36120d8c0eb0be203dc24f81b11c4e439471942ab8c0a3b0a0d8c4b9093e458407486570b4a3944975843108664494206867103620aac714833d1c6906c627b8f710362024a155c4ed0cd2326471582ab1f7119a63028ad915b61a0455d42ab89da101c5598aaf15522ac434086690c06181c20e82ab116e050451d46d38972322c6bc81c1165e41bc7e58fb921d60f9c2d28e011c0e3dc47b5911905e2382c5cb824a8d9f3e9497446758a8e08ac929462d8cae33141e78e508be341442f843b18bfe17f41d845f18c5a17c407580f701d219d436786d3093e1b547aa87e48dab12e436a91211c151b5602583911f564c3c06682eb1e7d1b4e25c804b1af235dc1c8815702a64c3c0668f91211602ca367c4b90d7635dc361cf3b01651aee27d84b922c21abc6f88df300861c248ae86b11ca211bc21883fd05ee16ec0a746b18cae48ea357c4b9093e13ec61890591c02385c70c8e111f560e4430284a70cce3d340a98ac5025619da34ec03f038119d62f880eb097218b434e916107c61abc6fc8675007e38b2357c5af077637ca34ec5f101d618b433a869d016635da34ec5f101d6031c24f869d1eaa389234ec49f22c216bc97d87e5146e101c25384208ceb12e479d91610b4237e2316c62d205919868b085a1093e3892316c5f101d603dc074862c8c8b08ac2a38f3d0b8a433a316cfa5005618b425c80270c8a45841f191430cc238047088e151c26195c2d2846f1c32449430284a7068519868b080c717b619848008e2c8cc301240638f452002381c016854719891916015862d018e40046c0462d9f4a18b231dc5a107760f82316c4b922c20f8c2d083bb1c2917c607580f900de17c46fa862d1f4a1f62316cdf50c7616845fe862c8c77400c70e45f181f201bc2f885a9007e1f62316d3371c1e3d5470d45f180de23f407580f9007e387c11b9291036a3f0a2f6cae724d517a65628ac70d2a29122ecc083016517162188a228aff4cfc5884551801e01f228cc0fb0c72114c1e385548a1710a431990fa89f3057c12b8c0a8923026c215918e86bf45b47dd4097812e15ca17bc49123ad04761af82f7023a1b3c37544f582022f1a270c42f24c9130607f903a84e30024138809288f328e454d42e38a7a0b8a22fc2111e41112e10580ce87eb39542b943b58d5e19ca186c1a5061a)) (q (ReplayFast.packedGroup 6 0x1d22068c0af032e0f2c1d0839f01a20b0c15d836f06da0da40d083870f7a1de43aa849b0bc610543b987af062a3a02068c0d1015e185c1f140d1831e02bc174839d079a0f2c00d81a704020cd423583cd00361e4c1e685730aa20c9c0cb80d1015e00641aa81990dbe1d3c3d48e0d0f361a5c3b0874b0f7e0eb42a987d8834f063c05782e9073a0d143d483270f361a5c3d0418f864e065c3cf80d1071202bc1749173076903463e586970f7902be0588721064e1cbc34981970036003c00a8019249e0c9c349826101d20f2c00c8145029a038438c87330e2a02bc0d3871e815f02bc30d8319031e0342130c72b02961c5a0d3cad5079a006c315833317f207f20cbc1970e620c9c33e872e83430f341e582c506d218ba0cbc327032e05ac3d2867f0f41065e0cb861702d61e320cbc66501620c9c3c3877f0cfe1e0c1ef877a81630c9c1be80b10cca1a0c3bf868d07be1e52058c32706fa02c43a280b1064e0d241be83df0e8502c605887a502d70e843e141598a564492058c3270d36069c058816b0ed21e045fc85b90e2205620b5c1a1034e09843c483270d321e82058c1a7064e02c40b5848f0d1a0f7c3cb416b864e1a6c0b54159832e0562058c1a7064e1a6c058816b8f0214b4144815982b21ec4167816a85130c9c3c081978a561e3a0acc4cb0eb2006c0078f7309e2065c3b681590f6509861d085e1052a1d341fc40b1851202c20b5c5270a421d9a058c1a7064e1a641d183a10d1a1d943a8848b06b21eac2fb80b102d61efc29385df0eb642847b482d5033a098439f877505160c3c1ad86ee82d70c9c34c87911ea21d6c86982d5033a1dbc0b582d0859f15a43ae42958742118c3e2428987be1c8a0d3c3270d2a1cba0d0c1a121a60c9c34a81a70f460e842f783fe834f03a41e583a10c3d068619280e9064e1a541be83cb07460e841cf87bb088611ac23687b70e8619b43b88289059e176c052873515d61eb41fe85f70b7217ac5fc87c10da60d641c08757034e1d1c0d086db0d9a1b64383829509a618f430d83750eed1b6e05881430ea50e061ac82cf02d6098414a86db0de20e023ddc3270d361a641fd87a10f361e261ef878c8ed71dac05287368eff1da43c487870d021dfa3dbc3cb07421f0c23647818f021f2435187ba8f031a6434d87b68cdb1e0434a86890fa1187e336846c8bf717ec30f80491fc91f1e1d083f88ebb0e8c2ef852109bd066600d800f0eba0662245c3a1073e122a3e2c5e107f11d3e1d185df09cd1d3619383cb07421d3c23686950e9a1f0e2f083fc8f530f2c2f087e2868f0f3400d83468f3f09ec1e6801b04ee07f23c9c33104011e1629587228ed31da43e8868f0f751da634d86830f790d263b487cd0d421eea08fc349023d07262f381c88f031f3c34187cc86f70dec7b34347866e0d1c10047698d2a1a6c3dc47358e821a5439a4763879a006c95a839d06d2080a278c3a3073e13c2245c48b08191d7e2fd861f1fc90a5616782948da71b4c3b147578eae1d7a3b3c3a30036003c8ba85df09c91d7629381908e8f1d1c3e247578eae1a543ae47478f861a543c047458ef61e4c34a87948e871d0c3e487c70d2a1e0a346c7450d1a1a643e847458f961a0c3e447438e861e1c34887848e871a7c34c87cc8e7b0e841cf872f083a105c38a91c70e4d1cae00d800f002a0064927471b9ede15ba387c5ef05591c160029038864f0c9c39246ff8a7a0cac2ab449181da1242193c3a10dfe0c9c1fd87050e1d1bfe0078fb507f50c9e387832718de03a41fd81031a32179604d913e864f179425c83fb07420e7c2f284b3081a0c9c00786ff00f6355495d8d668dff0e841cf85e509661034007801502921e64030805f0e6e3d4420d87a28bcb17941f183c10e361e6c37f87a28e37003c00a92428dff0e841cf841d082e1cdc8e387988bcb0fec1f183c107ce0c9c1d183a1073e40cc6aa8d6d0bca44946b984f109da1ecc3e1841d082e1cf48e387a88bcb35b45b3804907960e8c23386431ae213343cf85e509bd0c9e193865d87f61c92193c65d01d2003c1d0801509723fac8b0810f0e361bfc0489143024e04ec02f8f51064d1bfe7ba86ff00e91c6e32e83a10e0b0ff42dc8465021e040c25c83cd00364afc1e592fc8cbb197438787048cbb1c5c32e824b00320014706870f07420e7c20680f91dee4aec772470f87960e841fd83fd0bce3942382c3cb24a9197607b87168c47239c2b6c309063e239222bc5bd16850f860808121178d0d3e17e822b22fd0a5e2d28fcc83131694937409f852e027c8fc409787c2159c2b68565230e025c326800918460d3c0c443e189b60f8401083c283130ee42fe90aa812f159c1f385670bca15b42b28457230e1c142fe84a10312003c1e8916d084e19748fc843d2522025c00284570c62113431140978312179422b800f22da19742b685670aca4a441e88427094240e404b86228e0b0f84010800f0012136c2b283d1069e0ee41e143e18ace062438d83e10e0a1ad438747058e36062426d85650ace1c14768894c8e371c6c25983e08e370f8422b80210046136c318872b0e863094778871b1eaa3b7a38dc0090aca1c6c6114743894241cc6ac8ab91ac11cae66a907318d10b0635b82c08e370d3c1d9470f929a1c1626b84db22e23d921f0c56707c11bf66b08f551a9d) (ReplayFast.packedGroup 6 0x48bc588467f880e2ad233ec603019d18963128f7c8aa7084c03940998456151c2a9809888a318dc2284579a16e3dac75342d387ba15e4169455382020a2e2a9828a8cdb199c72746618dc626a232ed33d1ebd039608080e481c70404071464f8a8e089c2b9462b85aa3afa308c6770ce20acc2dc8610837710bc0dd45d59e8e18aa1dad1e907690af615e85d482bb135c0ae42d989aa0b62321c0490c850e0690983808bab0b1c2ea4649a39e32ea323c5eb1d9919160a48064827302fc09c445181fa1142320ca69145e1a2442841c7800a071a04ec02100c6027481b4177806e024430e8021056e0b2c05a80bf02ee41fa296cd2f0a5a3a2a0e3cd4b01de343203cc021058e0ad40e38bb100f241fa31ec811102619f440a462f80e2353a064c0c900f22ec478a462b9ee63d5c0c94085907202149a086a111010c261848a1713ea0c54527452790c6149c07d8d588c474cd400e433d867a188c561869f1485188e34c86970d222902187c62311b2237c18788da839321140e493431081170e40185c31001187e80d88cd12d10606478818111e624122f4c7f3109514e62f4853915861a0c520461b810a211218fc31f12f2289218fc61b063e0c5450a461b93da0c3c4f84607930a24ec18a8930861327bc50983091455061e4148187061e0c7c41340e1a18a03822fdc5fb127d180e07d844e8bf725ac341896c8bef38f410682f081af035c001808c8bdf084c6c5820d1b11178e1098e3b041a391a2f0c2131c72083472242138426082406745db894a42a22a1c54318d1168e14d89fc82eb06e410381748adb01c462c4553887e2f2a1dac22d076a03fc03f441381f6315a061c0c308251396080828a8693478c27240a1858e0ad401d80a10691139628484410b7a13922a1c543037231722a8c1bd1c810c9619289328a8b0fdc05045439d0a05e229bcf5519f9086610c8211019d0a060a981570be20a02298c1d3188914b607e80ce8a4f03e46f74521a0e63bfa278c15b017d138611e90ce895b100c8c84493844e4302247ccf520ca34d21d6c545075905762a1815c881b0fcc20641d98c0e180c0ec448b8a8e08ac8fa447784560bc2238c433066511b66c7911719410e7e1cf800488cb4c6400244638a760cca1cec39d02ad1186018902c88bf0d7c7c7444b996e479472043ff9d3608fc71d4225845a089473143f985660a921fac09b259d0f462488eb107360e4412543cd892237b21e5c22d0a8e3cbc2d143b5845a151c79783f4875f03fc7f843ad88720cca1d1cf191d310e7e21a839e8743151c11590ce873f0424145439d85ba0a92073c0bd01cd0e260828d8a869f0414178432f840e0a6c31b832e80730d3c220400f801e00e21c0c00f0c890dd6007845e80af003c02b436f801e19821afc00f06bd02fe00780be853f003c14f4265801e0992061c00f01850db600791ba86d3003c1d7435d801e45f21adc00f22290d660078fa0869f003c8b64349801e45ba1a3c00f223d0d160078f3c8667003c1e8401d801e00720ffc2f904b207fa193c4930ced0c768cf80ce85ef10c421991f924d50ba6832807085cf22b406742c3a4063d82160c117226106a6100837703510ae62a383f4855f03f437042038a8e080a154c64b218e219a0e4c6830d1221fa0ddc00f09560f447fd8fb318050686002807482a306ec15740af9d0a3a840df81bd1c79006e10a844a802b005477c8e9b0b2a3bfa00ac0151d32163474e40158b22166c77d400f8e4a07240d087210cba02bc00784650e49003e32e80af07961c5c23485e7002a0c9c327864100361c7418e8151001d006e057865d0c82192432783a307420a442e982b9055100662d583c2802b1ca40d08721015e1a8c347872d0bf61cca007c01b0032003c00a924f015e0f2c1d183a10ebe174c3998fb305860bc20d0c2e7015e1c942f381a1001e006c00a80190f8e118492782c105d20acc3b142c1803600640078015058202ba174c2e7015e1c942f381a1064e0e7415882e90ebe1cbc343873285cf0d1c05741a18736097405780590e4a179c3af873303420b9c39441c9815e0e840e442e7815e0e840e4872485a30b9c14e41a1864e02bc343868b0e5e1cb43c281a085870ccc16842c18d7a1adc16140af8582003c00a80af00be018c17b83450a56131c39243458e5e0d1416080af003600640078015249e017c92884170e4d0d16160800f002a02bc03183df05ed0cd626884d31d5102be17b8731015e16ac5048722866711c423983330e4d0bde398926f015d0b4623b8718859f070447d88e313410b0639880af24de1cc405782c107be12dc1fd878c858302bc1f182c105ee0b4416742f785ee14c439b879908321e6a17bc33505ee1e9c20e87ac866b1cec3a084170e710b3e1e583a1073e103420880c109350b061f182cf05810cce1d0839f0182105218cc04b07850bde20d84190f710b561b88b1085a31ab400d800f002a006416142cf8a5e1c8a161c73d249d0b0602e8a0885770f3c36e4295863a15b2145c547069d04be087812e85130e841ae4261895a13820d3ce6107c506862ee82c081b70cd406d419987e60bda0cbc36f257902be31880ae831f08ac5e7416b850e191a0a5c537203d034610d899a8163081c8db40af81a202c4057816b0ef9034605780d1029605ac0a690d30ed6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7746a6404f809e02e40b8ccff20a231a205cc4b901723164063912119f23cec8b08c311a02162c68284cd0c0a40b4013851121ce108a05cc25d00b205c425c8f3b017105c625c83c323ba4c341f4884902e221342768d4d094e35520b8d20b03de0c6c2f4404f84ba2cbc0278cf919fe0f54276848f1a024bd429e858d040a34942c082450cca09bc094875c809f2cbc1b78b2f04ba123c5978623009e0f7403584b90a7a163426685570792081421385550c62394423380e90daa05c2027cb2f009e0dbe6a78db70e163582027cb2f04ba123c597804f06de188e8328d5086df0f74035858d08be0dbc37f810f042a419469e445fa0ca347a225c59315bd102e8ef8f8e86e71a24562436f8a7a0f246cc842726390d7e1fd8cd506be08fc7ad912d19ad0d7e66a859504ba07a47398ca112b64a943668cd70c0a169466d434da5ea08147ad8e7300a50cb600f803d077a3fcc311427984f20ca67a99023065a0ca477c8cd51dfa00b429e858f0656155c102804d01d201fa196c5a907690ca67a983fb09c63d4c19480c7069a4bd4102807f0216197c196434d9cc63c042688605115e3d3454c432d818e163426692f5152e29644578a9b07be3d340568a8f17a62a62194cf531942335c97a8205042a01fc0858cbe84f3007c857928904f2267a056c329065a02b2182c3bd1db23af45e042a18b1e1cba13bcb2f1f6a265c8b08023043a08b413b427b8c0a134428142778b16081437f8ea90896369210ed161097204344cb9199229a30c4998827b02ae054c98780cd1f22117c724416b886a190c94040b9986212e405c928122a2456c0b5835e81732cbc6189161097202e41508391021e3eac39a821d02a60d5c1a6837304ed0a8668a809b165e31ac0638dff038102e659783dd00d612e429e92f5099a0f246cc84270c620ccc728846701d2043c36a915b224a0a8418282751d960dbc05c824a86df0ca40564305860a013468e4305842a18d469542a198de18d434e42779ece46f432a91cb118a1c7213acf4b0666152c10d84b90576102c20481bb06de0c147f08bf904ee09d4127824d24620b3409d82a0860b448c18292308ee30f740469035022a1994918476f86f6125a3b6c5a522c11dae2ca8d1f09a206e405885171a7a151c302865704563b6c6aa405780423d940ad822705aa18ac12d8fdf013a065415a90dd20fe015c990476989a240723b3d0331f6a008c653475f891e1d9c3af8d9f20ca3a623b3ccfb20ca3562247c411091e2da4697448f8822123a3b2c3c307c51d7e11c83c31d79123e3af848e8ec7199c51b475f8ebe33fc6258761806249c46b0475f98961d7683290e519f91d6e67d8d5920ca352a3acc53d0b1a08542ab4411a0660f0c7f542499a4a0f542c684ed0a7a16041b290d7006200d41244129895610bc918849702523e14208871d08ae442a3abc3fb14ad1d565ed8b4e8ea70ce431581908b4f169c89e47519bea005c0674281873644f499182808e9f04146fd46f1819e1bc451b4107886a041a1c9c23507251c4e10a80fb0e211b6e010815b04ae1bac14f45ff8db634ba2f9d1ab14c9041e083846a893b1c4c2f941d983b240bc09285ff224602f424e4309a5020c223a6cd0d263235323a5c50b1d491d260d590ef21691d1e66184cf19391d1621d83328e872efc199473b8e76319a328c2270a8e0e842ba8651251d1d0669f82071a41060e0838435030644aa39fd083190d1cf68398c6c870308ac1d0838109f242d239dd0ed18b5011e2a38013008e080487e8c0a8e732c447b2834506e2433239bc63108991cd60878391262d1cce6328eb118b51cc664a8eb119ad1cbe31a87288e5b124464b472b8922325234ec69d18c11ca610a932e8e4f04146444725877214741d9425584aa45a2391cf551aa502b606380ac8e43420c6f3471f87f6296238ec10f1e351c668278ba11fbd05ae1c8816a8e2f147457645ff824a49e20b5c21d02d50ede2ff83b68e2b199c6b644f588861bca272c6671a890dde17e854709ca13d410081990026441a162c6310567151c6de416182c207f2045c5470115005e909822b0a8e122c17e8201002e057c0b0825b24c20b1415983772612194c74485748e2318e42698453078e156a050c2c901411c1e78a81548de318d431b8e9a8ddf18dc84d40d7885a045c06b46e380e616e6106821103810a9e1f68466804b0ab415382a505ba16e401246e1914e29ba36fcfa51dc11b762158d108db73f240e082111a791b661c586c48da71ae491146cd89a206e428b4269841a09a2365c547045643fa19fc667067d1af67a690d31eae3d1c88240e58446043c21a92d505fa03945c7816b0a92051460146b79eca0e3616a924c870f0e341c382cc8c470ecc90a86228d57166c25d43098d8e1b2c56a9259061111962329038880b0494080815283b312d4092902f02064a0405e81530d56127208dc42b0852384208cc47f0236046420281d88d5b001493946a3800a113a350cd592316344a34fc105019d0ede2fe83b68d2f0864039447b843201d20eed07903ba11ec7c64543a2323ab217dce850a85048e0f487ea81c7048c17d80e28d232efc1dc43bf877e3302346d05119650da690a8368867b199c253867b15824ab47c0861106791a2e0028d5d01de345a344cecb0ce218a631483328d0f) (ReplayFast.packedGroup 6 0xb8c1b741b1a0a2110c005836903620c241cf8f450972104465b85a106b6151c33a8cb3042636dc82b8caf20f63222208c53d042e29ec2698005211e4a021cfcc9b0746091c1ad8547194636dc8768c9f20f6321a1b5caad049506c60d8830886d30c24221800700150c26221800b06d60da4184802d073e41d4208854706b63a847aa90e11d1e41ec6fc4411a0ea0ffe8228ea8873f32d425c82471f4a33944f58cc3211639d466e90ed19250c26828844300160dac1b4839f061207a425c8553021e422c73a800507fe06e4104822b117d0ffe0028cb311563222184cc9b048e165425c8309211639d465190ed190d0c2625c8c9d04d20df41bf8cab0c961694184439fa0a20e8c1718cb7048e16540dc839e8747326c7d28ca6873f0824133436b8886002c1b4836b165e0e7c7a284b91d1e27ac067810f1b6e47047508403085e09840cb8f8e873f3d142a9810f09720b8c1b786572642422c73a876d224a28dc344800503010dbe8328e9086d700b41b78b2f06d63c647d29039073e39621b7c02d165e0dac78c8e450bc248b21b5d0651c710da6221800b06cb12e436140ad899a4bd40568d9886bf083c7a1434d8372099a19fc58d0dfd0b761de8c4906d2483a132c5af03aa008476c8bd507823c8c62683e9007612c40a58a490c164282124cc6718d207ec2ea844b18dd06768328d5480ef097403b81d30042086c0ad87191fbe0a1413f85c105ba09941b5907e81cf448c073415189a213b41ea853d0b1a092469290d70a26160436b8365033a00cc0a842c381a6353c6a88d1f0eb234f20e1d0651ad1060e22f802c809f013c0058183069a3f3c0e18d9f1b1e44741ff8dc483873f3c161835f03860dbc8f4810b067e01fc14782050b1616ac1d18e9b264e28da1b7c35f0586070c1ff833f051e162c2d583a306dd0ffe2d083b4867f0ffc19f90751b6e3a2a1ffce9720ea334a0e1d3370b1616ac2d083a31d3628dc1b784d303864c921d1d075254a335a1b7ce9b019e1bc439442c3878240c408582c3244a3fcc6008e71003e0d7c1fd83a307fe3cb470f836f1e010ffe6db911d1d150e8e2d182f086bf38ec1af837ba0ea32821afc3c11fe648941af436f894e2c8a1afce3b1cbe425c6f2434d809e002c0c181eb0b5e4cdc10e834d1b7231ec7aa8dc0869b16bc1da821d0b5e4cdc0f5833f069a3b846db8ef2869b07ac2d793370a7a0f7403580c707920d346db842d0982383a1a6d03b01d203fc7fa8e1a867f334c6db8cca843b16bc81883c103c219141f441838016013c67d818304390cb62cb833e83070cb46988183067b2ff46ad4183830641d463241838b220eec6608182865b0eec2d7930d17fa357c6ad83fb0653163c52d421d801633ec027821d18ca352c83a8d310b5e3d5499b8d56843b002c02783c1242d060e29e91e11a4102e646281968017013c0d880b9132e08b4086812904f23f1410e800b03060ca497f911d18690ca66ce8f551b41060e6398c75223a3202005c00b20ea04340948997040a09e47e28183067a310a156cdb7199d060e6518db7193d002e0868129043a09e4194810d1f8a09e4094832d132e081403d800b097208a4067834d0306452c08391cd0606446485b81f30bce0ab432d85ab067a3a44751829b080e280c4e6857b14090d3619e81dd1bf50cf61ee806b0a7a3acc318849f07910cb671e8db71c710ca66578db7196502e605c804e832f1dbc24c412984f210bc66492fb0b42065c09440b98362089413c8329065a33e4063853704f210bc66480b925f616848d98129032e03a4053432d865a0ca413c90751a6636dc697432d865209e42178cc901724bec2d08129032e03a42f28d0d1e323422194c27918b2317c123817104f2318c0188cc90b1616843b88c6a84f30eec7f54277a0ea34ca0cbc4b91ca20dec0cb8152844b16bc8b041dd818e3a520c6cd511b6e358a0b8cc631b6e319a05cc4af085e040c90281251e9d013e02780b902e206346e1905119a906360c683fb04f207741128d9f018e06fc3e9865d0fe908960ee802920ea07741fd80c70fa60d3499e8f5f07fe2b243fa41dd86be32c20c6c329031a332c6dc90751d1506360c68f19224231ea0c6d121196105c667d905118c902e602780b9065a05c46e18edf1e520e8a0b8c0b9215e0814196804f1e5205c497a822d1dc105c6102804f09da05c42ca92f50ed208920b8c04f0ebe4bd474d40b9809e02e40b5c3bd242d02e63ad804f809e04347e29033132e08140b580b922c2162c37f822d19ca41d46e9416b821a3f14819816b03d2265c7da80b9045a165410286ff031a46b43fd88d309a241d4653416b84ba02e613b8410809f013c05c816b19fe34d483a8c6882d705ac67a900318b105ae0f78595048e05c425c907503ba31ac0b5928518ce0dbc19e8c6e86df192c940873a82d707746358af50b2a091c25c85a502d631bc62d86050d9a317439c908b21da319a0eec59507ba14f426692f5041e31840ee810f0816319a0f7d05118bd05c60b881ef18b2448467c41ef83de34bc83a8c6283df3c648908c5e8173013c05c8cff1a6a2cbc78c8d4e8173013c59784b901722cec67a8b3f19f21654276876919e6097c02b8d0081732cbc25c90651a5e2d345a780b900ae1daa05ccd2f0b2a0f746a8853d099a4bd42ff810f0816)) (q (ReplayFast.packedGroup 6 0x199c23f4253a6223a8a0e1c25313d636dc0678bd903863a442d08e4b013237ca129c4a917c645246fb908d019e070c75185a1013107967388a37078238f43338db71c72312420083fb14bd068e71d8e97034632c401490451d3616842a381e51d160eec31d8c23097a109c51b86890cce0b4c53f41e5a08a3a6c0398f890582084c122848b1be9068e7388a371b6e3a2c5fe8340830701ac0278d33169210a4251844f089a444c318853b0a7a34dc2d083330ae615bc11584d509b243143f440e383460c240d182e3048e013c0c1911d01c610a42518db7023235a46a7920f077a4a2427584110b161c546a2411987ba01ac0dc859509a243d41e487690d9a14fc2a085f509de15f408c848281c735840718595241e13ac3b44183848e348c01684290b2a07940c1920f077a13ac2088f7b1a8907961ee806b20ee349a0d1c1a303ca41cc1a58e3a83cb07a40278d3302f234d468d84a309a2079425e90db146d07964b28c2712ad068e0d1825303ca0da41a98c49241e0ef490a928908220f8c1fd86bf146e100452e8ea113d6199c07c80cf11da1b2c32243538746423421484a31b6e421c067844d1d1e03a40798631045637cc17e835306fa0e541b78a3687473a848328e8c86d30794271844906d107960f28e3c84a73a6471d8e9709a236dc74583bd07f6296487089eb0ea2138a0d1c3dd00d6013c699842909460f246db853d1a5e34dc62483bd080610443b1847e82db019c0d884b302da068c129845f093241d46528b0707462c0c2d08547068e0a247b790c920d5126683a8f1905d218ec665445fa0ea317488e8c6b0c760e7e8da8f3884a712cc0cf41a382da019c0d88059034607bc839825286f741440408a7b196d094e5ef8e3b208a3a6c2d08547068e0ccc1448f6f218e454a0d1c4b304a60f0473891f10b1628dc0d1834106ef12a492543419c763a6c0e1c217264d068e0278d1b034634dc29e84d30aa905b603381b102da070c184c3091e8a41cc1bd430983d20c2483a911d18d231ac0dc85950d9a13443028c6f0b4a256c6138970861300b493d8c5c8387070c171cf451e3241cc1fd8e53077a211a0e1c04f05c612cc0e183e3266e0ef42c585a50612353c6b691c109524b2420191911a250c262e2819c83870b8c271911d01a6070c6a883bd0e3d0b8e016811308bd05b603381b102da0c241a082e3069612cc1fd839f20d640e4102821306ee13d21cfc3c323a228dc2548a5685c70e7c65a82e3196d0d2e74c91e519610d068398e3a861334d468d91e518bd05b62598499095e133c18493370b4a0fec51b84a901f223a41a08a8f00ea05b410943418abe0ccc213844e82db05a40b6895713fe3d5c1a5834115262a5434a8a32861312bc26784e3061211261de83fb066a2962184c3dd06123aa419a853d042e1122267ce9920ca044c74544af805a41940898e38893334d483281131a5d123e78c8edc882316949834405a63237e21bdc37b1c750ba665881c59f4a335a033c1b100ce001c161907307f602cc2d48305080a0ba4038841123ca164c2479289038a334a247c1c51db9104677e8ee523ca4a2466d440587f600b4733859310b50c1625e8f3a85874a2c0594171863621a2080d06d1a31028e6a78d690c5a344a033c1b1009e028c945830507f6019c0808bfd1e76358425092c90852344c22784110a4d04062d482c3020205c4162c2c516e50cfe6db8c62858746d494585a918ce031c02981b504424a4489e82f11ace18dc07d909a80cf0fec94585a900ce3cec25e833f23ca0b0c637433fa3ca319a182c0a3251616a40d8804f25120fec18288a30ec218ba182d28901c604040b882c38b2607163338689154505c66db8d548203128c25e885481c741946a640a38362013c03382c3060a0fec0e285af01c60eec6a0930d266604046358d711ac6028c5b9814d14b61a64516410180d614f419f91131acd038e0718c6b1aa23d546b184b315ca3b2420191911a29038e2d783fb00ce0f7407181710202123c2c7863315422b842698a96820314f42d784b30202420c3898d1904962de4202417182e231bc25981018b1e12a454840e38a7a16bc1ee806b097a0e6c24c849f01c642046a640e39eaa0f248418713084e344417880e3020242e40ab930f0c19127e2d79336893305c43998713080a1a720e2c3dd00d635a429e87130792350c84184290722344c6b081010389123e8308d54867f163c3198a5b131a29f2073d19101ce126a182c3fb24ce138c06988568587013c03382c307f60c148f28c6a860b13ec27183dd00d614f4267858d152e29642d883df151e0cfc1e484a9088e013463742c389f6013c83282c3077a2f02161c4fb07ba01ac6a882c30a7a420c1e484290e99019e033928b1a460c140168bfd065336dc68f430580ce4a2c69184a3085216a479d83fb097a113c3018d2b1ef603a468e8593154608dc4a8406780ce349c182802d0b5e123c1dd930d07f60ca4695448f98ba14f41ee8d1f1eaa348c25990831a0e4b4c8c843059a4e14f41ee806b09f616341fd84e31782133454b83df0aaa0f242228a8e80cf349c182802d00ce39c410285351a550c1627d830508bd112e2549148882308dc1bb43ff995e3e94667439fa0ea47941ff436f8b2618148328e8d0cce129c353436986123a846db8e8e8613) (ReplayFast.packedGroup 6 0xefc0ed8c4d1e2e3f9c52880c5007629240a580491f4a28dc0e784a716461a5c6db8e8b17b237cc9319036839f3a5c5f1919f206e0bc493190f71bed02ae041804f001e019c010800705ba0734041804f1f4a02ac18e8db717b243840728df2839b3e941d1400f8a7a020c033800700d63b6401f800f009e444c092cd4d20ca358203bc22f072212f42d8826f1f2e093c0e6400f83a63b640108e7107823c8c5ea85af1fce00ec524814a800f01dc0038125001e0eb48f48547045a3cbc84e41258106001c037804f088601dc007812520ea073c64a87310e564b240e084a9072a33b20e7c3dd0a7a44740e792290e7d073e08092ab191504960038077001e4cdc041806f009e049401781c10e5600a47648dfb0b5e3d4c0638e2d039e37aa092c007266e162c041806f009e0494914810b00fe081411a86ff0b5614d451b41258a7a001c041806f009e110c1fd8077001e4cdc1ee806b079210ac1098125019d084e22185af1ea6408c27181ef8cbe07ba092c58b0c724b0428c8559099a08147ad8ddf0b5e00b2007c4b3024a10ec07f92051e9d001e0418067001e001c23280b883cb16840ddc4db092502f68fc8193023e49aa05cc547068e1d140d14007800e02e4041800f20d611942dc40b9a0a2001c041800f04ba01dc174842f0106003c003825d096601dc7d2903900e62ca407485b91e3206ec235812f07fe10240cb408b8b42151c113918721560a240ce4007800e020c839800e800f001c94584b30106019c0078077017a18ec8d4902d19621c2c65740078106003c83990510106003c259807700ce02f400382e9196e10bc8cf80cf021e098438e846b0caa02e203bc08300ee3f3c04180770116489400f903307f646947ee806f009e3cb41e0870d047607040f284911c5907960ba84911bd5022e04180771f9e020c03b806f009e007c819807d096646148d29225266e0fec1e0858b03ca033c109808b052e15ac7f78a368427033c29e832b0c7215520f7c32b08f107960418f2900ed005e8fd801683a3085438841cb80421af206bc3db01ad039614380e483870f4c88d41b1842617da0cac37f0329068e1138b90833f0ad415e419d85b23cda0cac0fb065d05de15f81768307165413e40bd82c60f7416180bd196a2fa45f2919c817b0b0c8288cb1085e02f41a28cb6817b14f418e84cd0b1a043c20540a3896610bc7d98c3104360d1c19985d5057609d4204810f037501de00780770966067c12381130146110c1fd84b307ba01ac40e88551ee24cdc42c90390642111c1c283c90afa2182051c1131e323e9425980a3052e038c1ad81c72071028e77081d90e0901de007806700ee028c22181a28147076c01084b304ca0f04738899f1fd6313407180c521ee37d203bc067001e01dc08982c30146056c2598021052e2c447b28227266e0d1c51b86bd01c6448c31581950322159c5c883310305028e04580a30202101418e40a381160c74080931920ca37ca03bc059001e019c259918500ee02ac1ad80a3011502ae74c90651d15028e66485b304c20c72045ce9120ca3aa2007c0670146013c007839f20ea02ac62d931918c24aac0458c6a815710ac08080ef0d0e31aa007c4b3033e044c00792e50155003e259802102b602ac092843b2322038c00792c3017a19bc00e803b07161c1a055c02104ba013c05585471eca0a2416a80a18142096a055c0ab020205563118d6882030f7496240ab9a26419468640a380ce055405180ab03de12cc6a040ab87ba02ac62f8029009e317c2598d350202049421d93192322126c0678403018e199402984230a1a141c28785190b12427c69b410198be013c7648d08815712cc10d815b0202049421d83010156126a080c04f251612cc22183fb020231ac7648d14820314f41ee806b079210ac68984cd0b1a36648448101088a16c454840ab868e4cdc2d886728147013c051849f03dd028e05584b307864a2c98680e3014612cc986844307f6295c254819c82ab044c02c804f0886019c0aa81a3896609947388377146d055603b80ab9a6a4194697407783a64a2c25980210436056c03b80ab0e3216c42e085c70986038c0aa909c830712a429c417b83a205ec1b680cc82db10a425182ae82ab14c43758391045e074c0ad887b053e074c126824f26063c540e5839702aa0f7c8fe40e7897a16c414040e3824a10ec073409987ba41e2047c54716da08843a440678362019c0b680e30306023c8398f45048e397c7d28e630b423c6472983bb0c7612f41968e66811f091c071808f013241d488e8c6718d60cfc2d0863b077612f41968c6e8133013c1238e7103c644740d18db70132483c5fe84eb1ae2165c27240999ce22d345a78d511aaa16842cb86672592343404c86a51a79068e73883c11ace358c2cb85a11151023e1238d2320ea31747388d2b1ef6165c194808f241d060e0d8806702da038c27d83dd00b2060c0d181e504a6070c1dd83b1051610a4251837b0b42456425e8a3708a2033c2a3822b22aa1132145d03900e6411407480f3040a084c7518df70b420a2a0e1d1a9038628dc2d582d31b6e2f6481c90c3208a14b46f980991d210b4e5f1903900e645dc82280e9040a084c6fb828b1d45094e64d8bab174e46720f2c0e30306068c1ee8e71146e12a40f281c318922ff420182530852))) (q (q (ReplayFast.packedGroup 6 0x1c7d28e931b6e4cdc7524249825a001c6a980071b6e4cdc6b24247a05a31b211dccc9044336dc6b2412d82320884096822f8106001c059822f046b4144675422f800e41447d28cb884430464096814b800e046e8288c6c8233046c25984bd0972019c2ec80070232052c10dcf051b6e3bba0a5c0071f4a1d2c51b411b800e12cc25e84b90236085483980070295046e00380ab042a41cc003811b1cc908566ae8d6f1aca142c6b942139ab2134469041fd8bce0fba0f7c30f052a0c920f1d0330ece33b42e28ce4823f007c818811f0292461207ac42b01ea114a0e7c3c7032107362de828c83530fec52e8a36833b12a453541918c663fb20c6c0ef08a505ee31985990aa905762d2864b096e11ac0ae9140807300e4199415d88d61b842374155800e3a4c6db8ea48297414466c4139a45a0702092cd6f1a8e0d7c6b5411f877a426208dceff208a357208cc0071dea04166db8ee282033bfc1088d5c80cf001c0338d6481cf3c6c74f8f8e81af12ac2178fff2461030e8288cb880cf36dc6a940479a9a142c6aa403d96223d940ad875300d500ee11592130a8e483c1de803d18920edc61783f3033a06ac60589f32499005e2a3822b05fa122c0d48bc6801f16ac4e24007800e41cc01d40078076001c251800f00ce08fc00b80471622030c17e907525923422061c03b000e128c2148017008e41d433e4007801e019c11f80170096011c0038124802f003c033823f00ce011c01d800f000e020c06184290946035c9648c5b002e180c63040d78106003c0238007013b00842a38227230e2c447b2815b00d60dc431582fd04b604e40c882c9023e0ce4198809d0ae60f7c0a940c398ce02ac8378d4d0eba3582033c00f0106019c04cd1e90a8e08b479783b500fe302c10085a101fe27cc80991e30795011e01d800f000e020c04c8047060a012c22180c281a3031c16b40c38b522c447b2815b16da093c32780c3012e0bf47cb813902f63b1a04cc03b0886003c00385a9008e3d4c11990a3011a0c14124408d846616a40e985a72522030a023c00f0b52020c1da80668077414404c800f011a00ec041804f00de019c0038cb11e32332c2a3822716223d940238c2306e20e341dc825b07e60b1c20740998106013c0378067001e079425c808d0076020c027806f00ce003c0038098818716a45888b6d0c4a193a046c08d001e020c027806f00ce08cc01d80070b522da485183fb060a07ec061931b07222c440ad8b6d0c9e0ae41818f7c8187336c66a86670b262a8a046c00f0076001c5b4905119a500ee0078083009e01bc033803b0186001c010808d00d5030e041804f00de019c00380ab018603442478e9681a312e4061800f0106013c037806720de001c05583a31e32305c60a80568187003c041804f00de00ec03340998a8e089c8c38b111eca056c87f8371071a096c0ae82c705920ad499e865109ba18548158c231bc62292046c23d015600842a39187002e2c447b2815b21fe42dc1b880c30322096c09c811f059211f432783df013901de010806b8a8e089c871403b846616a40e991fd1f2e0342007c00f1f9e01ac01d8083001e01bc02780770852128c046809920ea113c07d905f0e9e070204cc099094610a46538cb72592046464a8ce5051e04142d581c1082633b204cc2ad20ea3d54748408d8106003c037804f00ee01ac2518429089e03a407d807f046a070203bc06b0076020c007806f009e001c66f90751d463b242608e2680d7020c007806f009e01ac29e9113001e3f3c01d800700ee41d488e8ca280ef003c041806f009e110c1fd800700ee02340f59023232e138c22181ee80ef020c007806f009e001c03b808d9c7a0404389834f1bed01de003803b001e020c037804f098214f41ee872109a602642158bad023600a486b8f3321121c4c71281b51c560bc42d783928077020c007806f009e001c00f90311fe64694074803b0382421c2488e26807740c4074908705e207448c6842b1bce3d4c9558df6801f01dc83980770076003c0418067000e0f740358b5d18d6358c01490750852128c2278d37089a03a4889853b0436056c0fe820101ce09141798d71011a035c31b81151a2a4b540e040778106019c007803b009e01dc83a8b2d031a335a03bc0830166414465b403b80ee41cc01d40ab80420efc16e403b801e020c03380071ac602ac1df803a8157003c003808300ce008416e815480ef01dc007808300ce001c02780ab0296091c78c81cd07820efc78b8fe70dbe306c60e901921da40dc0e092631c29073601082dd0dbe30740c6d03900e6001407285b882973a6c5978db71d2102ae0038ea31de62cbc78c8ee680ef003c0418067000e3b64059818c807736dc6a8400f8106019c003806b0a7a003c01d80ab0296444c03b414b8106019c007803b015614f4003806b2226049613b8c668157020c0278fa50156020c027905105d22c3c8708c8901ca0c72055c083009e001c03bcfa50d1900ee29e808300d600fc02791130106019c01d85af007e013c00381d51f2e0bc483185ad03c500ee041803f009e14f4033800707ba01ac1e484291ac213342c690890aaa359c31c807705e1003e0418067000e0084007803b01560f042219216815714f403582dd22260734092403b801e020c0338021000e013c0558e710782) (ReplayFast.packedGroup 6 0x36b46e28d8f23f600ec35b8c0f1eca00843158d7d1b72370c01e80eb09da232a03cc007040a036c03c90af19f6083410882091b5a37146c791fb228e35f203cc20500f202ee8578fb91f961b9c1ae80bb0b72084461686da8177081485786e706ba3f2c7dc8d5b16a6083c36d8d3e80f301e4104803704ba3ee405d80c90042017c05a854702b62c44199801d01ba1512064cfb9022a178c2a38333084e0f848428de481773f2c12281b504d501e610290af006e2d445a9906f1f723f2c30e8079034a151c19980c9252e02ec1c140c984ba084c3a081e721e20384176883f1076357c7bb8327039101e601b8205215e18745a98fcb1f7241bc5a880c90fe21ffc2d28d5f00f2084c2a387fb0666159c35d83270b8501e6010807905a2017a064c037215e41bc7e58b5116a618746ac81b91a42008402f899f1a963dc427680c91079036e102825d02aa335c06a80db18c903560aa8cd7041a082465f8ca123f6151c5888c8f06660bcc04d8005084e035206dc0db0b42401206dcf5b1ce607a403f8f2f0fe2151c1a280db040105561028211041631947ad8ca0825304a4199414f8a7a13b42c0414b8b2e2c92096c5c70a924272094c2bb092e10e43138332824b07a4033896d0c223e04956896912d61a5449f40e18b4a027e2a3822b24ad025e2d285471eca2c44113864f05aa15c4326863f2026025c04f80e0814714f4051411b899a366208ccff902c2174a08bd1971ea6408c08b81c11c1628e4215818c822f124407d8e3303a237b2089c0ff232a0eba070cf6502b60b5400e81ad04b502ae35b920e8147163c82440a1a2ae1b1204ec0f9009a41aa04cc043239e457438485090332053a046c211042e326a041c5f3059d019e17d817880af04347e24031847e0262003d051000d00a63188684800f001c02b8083006232a439e8029000e47a46638067197205d467385a117fa4cdc99c4067a1f203fc3964031a0e6019c0148007011a42fc018408d823e483c9448bfd1a5234e4275858b0ed235aa033c02925164a1c11c907300cd020e02b8029000e08fc39e80290886020c046806b804202742a38b111eca01ac98c828905f20282018c443000e00c203bc1130155015e00380a300ae01dc66c8e651d3a03847a28d5c81c342fc014407780ae028c0038077195232e40708f4518d9038604c802880ef01dc3828b2f00ee045c25c82870206453c940915b0bce0ff42e683f101c2045403991310bc1045e25c80290cae043c9908e51086204161fe85eb074101de8198b2f0052001c6a980771a2e0b041ad8d6480ef40cc59784b903b2019a02bc0a30052001c11f80571aba40e400280f723f63b1202bc029000e015c0618077115a331a03bc0290186020c03b40c38972195c11e92b7021e4bac728915b05ed015e25c8029047e001c0418b6316c2015c63640a38052001c94580a319b23bd4943810481472da4014c029000e028c0618eff046a007c7f991a51c6612440e040c3814600a408b8fcf000e00bc82880c2822f007c03d80e9023e3f748d28fcf000e041c08b87130799045e0038ebb1f3a382a083cec51cca0fd471040c399b232a43898cc6814700a40039033014608d4819810d132e0814061863120a2001c65c86ab19ce09e409493388187043481984b91f1e041c8288007192e338404d86f5005e03b466340a3a07a00a60518029000e1484061802901460552061c0290146067401480c3014700a41178b2f000e028c7778db70e163c12051c0290232020c05981170b162cbc3188007024a028c8ee83c10d62086425d870b1dd9028e00380a282332cbc6648083000e02cc10d8007024a028e7d28ea48053045c00380290492052c01880a31aba093408984a31ac9028e35c84b3042900c66a98db71aca12cc0184029800e35bc08b8029000e046c6a9846118da028c25c8db71aca10bc91283c1238216cc20186a9092d00a600384b90c6200a46a980a30b6236dc6b2842f2386065a051c007047500a600384b916c245845978d411862162c6368d6b1ae600a426686050aaa145c29d81bd20f634a40518d16822f045c08c8007025a05ac290419d800e14820b5c00702d62cbc1278eee82d7001c11a412d822e0464096816b02ab3e9401f80071d26055474e83d701f241ac10c8f2521064c646fe416b8232045c09680c3807e001c828816b018637a466c412da5021c12092c03f1f4a001c6db8e928187001c06141178232001c08b8d53024a36dc6b28031800e357401883d72382100c8c88d170d164032092c007022e354c0188247000e045c6a9812d0232067469c8221085e1abc8ee810f0782118c0924221800e08820cec0072502345c01883d71ade16c42d78d731ad618142668db701363594357910b23ba03a40ac8647228a2ada08bc0071ade04b408c81171a72046c6ae8253022631b493d8d6b077616ac6b986330339094e0038119025a35bc08d8d5d022e34e46b284a3049a31b410a927b0b5635aa126c3bd0ead046e0038b2f0235045e0038d410b6235ac6b98605022e357431984a9152a2b0c0ac8a6a822f001c6a08d6b0b6235cc30284cd0092162c9408b2f1a2e31b40148517037a34a4051c1170146359208bc3db022e41c48f6412d823204b41248007049a3bbc290824f800e4a043858e3305823c12126c0830166)) (q (ReplayFast.packedGroup 6 0xd4055828509da1adc1fd8a9c81570544055803482a33cec03285a9057212cc25e8235058a093a058c1e5006901e62de92a0806b02c401a828504c601e411c928b028f08d4019804e80f3098c058825d038a00d4142814705ae013c0198151046a096c259807904a618b4572814d895a0aba058c24d038a098c058911d047102c6131824d038a00d4142804f0066060c11a825b0966059479a8252806b02c41dd91f101620eec03282b9038a08e401a824f0c66053493b84b316e608d20a6c633049a082c2ce932e806b08e405883bb006a094c0e2930d226e0932058c065057200d412981c504b606f42688263016208e488e858d2112046c1268517049e18c41cd86010b623e4a058c263006a094c0e2825b09a206f40c490db049d0196221804f04c500d60e2803504b60ef490684eb00ca093426887690b16166c2cf8239049e02c404f828a80cb071401a825b09a20ef494384e304c6013c221871e806b0ef4131804f006a228c2d7930503c208e40328713029a395c145403584c6093488e91f1047100ce0a382d70003101c1e984a3085249c41d381c308fe107c210844d0002000c019803506ce18642eb82db1fc60fac37284bf0b69001e003856c85d3001c2f742e3800e0e2216ec00711a50b660038b8485af001c59e42d5800e361a169c00719010b460038c82859f001c6e242c9800e35f2163c0071b490b060038d9e857b001c63a42bb800e2dc215cc00719f50ad60038db48567001c6bc42af800e33c2156c0071b090a7e0038d76852b001c6ba428f800e35fa146c0071b450a2e0038cf6850f001c6d64285800e33e2140c00718f109f60038db884ef001c6c44275800e31ea137c00718ed09ae0038afa84d3001c6394263800e340a12dc00719fd094e0038c58849f001c682424d800e33d2124c007167d091e0038d82847f001c6e1423b800e372211cc0071a0108d60038cfc8467001c6e7422f800e369a116c0071bb9088e0038dc68443001c6d5421b800e36c210ac0071b75084e0038da0841f001c63e4203800e37320ffc0071ba107f60038d9c83cf001c6df41d9800e37620e8c00718fd07260038dd6838b001c67941ad800e365a0d4c0071b2906760038d8c832f001c6c7418d800e376a0c2c007190905e60038d9082ef001c5be416b800e2e320aac00716f5051e0038b388247001c59d40db800e2e2206ac00715ed0326429885d08361f4a05fc689156902ee25c83e8802b005401e80bb017e3a6c8378e9901920f942d29245035103261de80071b3e02fc74d906f258e3f2c7b88e8b1f7206248758a3711aa3a5c2a18b94817f001c6cf8fcb048a02fc1e083bd1d32349474540bf800e367c0d3801f004234c471d8a7b23021bca05dc007007a445c7948cfb1eea23bc05992871b7213b405d846d09a243946e0894f1b92164c82a40bb83a6008411982851fbe1be415940798b5e4c1201ec03d19ae0054658800718f600fc8f58c64807b001c00a8cb118f600f40098ff6807b001c00a8cb11e4e31ea01dc3df14cd005603c80150b2200ec05d803d1c0a14f453c80bf1e86356205fc03d017603240108fb902b602fc7e58257006e18741ae807515d246048598acf17ed03267028fcb1f720d7411186db0bfa304c7c58c288177001c01e8a7901a900f601e80bb223a055205dc0070192363c1e090af23ce40c46d680bb226616ac7bf80db202201940a388428177001c1bf80ba81b7001c6d685ab1efe149480884d310e9032600f83c1034d00f60c2911d0059005603c80150076032406d803d1df23f2c1228123069a398a091c0db007a3f2c01b8c2d1df230ac01081a7077a3b847b884ed101a05dc6c9403d81b6151c0919213045607fc27c8fb91f960384199832702d62c4401e86db066e17e431e8c3282d70ccc8759181069215d40fe88068247151c06d812302c30584588412381b642fc00a8155024635644f58ec082ab01cc69041239f9609141a640db800e036a064c00700f2005401d80c901b7371485f80d580e633ea064c07920de0f0470281a71cc6007c7a28d5a802b165c12e80c9002a39c478040c98b2a165c83781891df902ee7388dc880f302ec66a8595007601e40c28cd68177032405d800718f63f3c650911d19ae3cb42a3822d1e5e002403f82010ae6036404840bb98ca02ec2cb8cdb0b22335c039820d01c232fa064c58b0b4202ec66b8c65223a3f3c65040bb838a01e601d80c9000e0354650825d18f602ec6328547066601e41158cbf04d2091404a809306c6004c10140d5847e01cc63240c98076032465f80d5047a062466d8b1122462054333868f19a612cc40540d5807632840648cbf04ba08ac03c40c986fe062466d40bb845a01e640785a11592048a01dc0790076055466b80bb194208241038c6523d232fa05dc2051eb60354632403b84c6081401d80bb04c600ec01b8205215e03245a88b531f723f2c837861d1ab2036c01081a7077a352c7b884ed0ffa13c494b40db840a098c01d90af20de35643a0854701c20ccc1f086490132355c8728d4a81930814131803b04ba082406484f90a8e2c4406d81619f720d8c19940db86fa00f637582ff23f6008401b815b003a3d94588854706ba3ee40708333053e448c61983f7088212242fc80848077001c102825d215e33ec10682110412) (ReplayFast.packedGroup 6 0xfb4601404f811602e402780bd096610bc09480e7021e03a401f847a817b12cc217812906b600640738103228e091a027c019009d02e621784b302520d6c00c81d90172003c08680e6817300648cf82b5021e039a045c01901160b3c05c8223266e008c7ba800e81730064160808b059e088c011814681170d1c25980b900323cec2a382c105121d1416480d7011602f411f40d7802a088a05ec2c11eca065c0dc823b09f600c400782090a8e05dc0aa804b03d202f4143822b176e046448986530aea246433985df0dd902f6018933b001d02e600c84b3068e035c0aa817703c20f3c21b81d5059e3cec1608223002a012c045830d03ca065c05c822702b602f20f2c0311e8a003a045c1770c76022c13e8f35032d075600c80d703aa088a0f0c01901ae0ccc1118547059e075601181d481af0d1c259842f06b604a40f08bf901ae0fb438e81e481af0d6c8b091dd0b660eec06b41e588ae0a9a0f0c019085e0ccc0fa899706ca003a0eac00f007e07267d282c08033006432441a79d0a15420c6cf450059006625a90eb2286010c1f3801907c505ae2ee8658823f0614107866705a1027601881c101f60b3a032c5692431013608f8ce302c239bc0328d6702d6013403a406583fe01948f58a3680cb06346b381ff259638ac03280ed005e092a032c1611cde027478184d1031a359c08f825d03d2338c0de81a7049600c40858064834f0584737809d02ea3c0a0c6c161039105ae0ff80f9000a198c77b409d82c239bc08f8ce303fe05ac51b85af22c23bdc1e88e2b259602746b3416b82d63ba40b08e6f023e3cd4671416b823e338c13c816a82c3047c6718161031a45840b5c16b1ded05860b08fcf1acd058661e8c3b20e63bdc0b081a70b66151c6628738834f063483982791ded063608f8ce325b63ba20b0c5a9007e3c1a08fcf0903fe30f40c68f0720de3c0c08f8ee9034e39bc7e58245222e28dc7dc8c3b07aa13b42ca85850a761b6c0b041a783fe0634783906f1e06047c7749117146e060c784411f83fe445c51b83bd023e069c6b3802103933d14737418d83fe3f2c7dc818d1dd20ef4624920f034e008473784d307ca0f8c8ea8db310ad06360ff9117146e06347818e051cde4474784418d83fe445c51b825f1e1105ae0ff804323063b2471540db83ce0724872835b03fd00ce1de81e70066003c06d816b000207fc25980e322ee0b52019c033217e063201ac0350d361a3c4c341d38396008c16841cf806232da0e5c03105a5071625b82a883872cdc5998123894e048a0a6c4b91f0d02fe20380be8247199c2c5814c810b048c042419b8cce05320bdc4b707ce4bec0504137826e2fd20b2c03104a5054e08a8483090a109c20186911bc5054618d8372826304c47ea874503f202520a6c86d10a20f7c43e41479f4a003a097c0310046080a050c10f097216cc358812f22720e5421983e3024602840a9413387a60f647494123821e185c0ab8f4d098e2c6a07acd6318d63d546a840d196ae2d3c7aa8af48163350c6308d47224234f2055d1570cf20de404a4097a31637e2022c01519b100d64a48681128d008e02280ff00fe087c0228fdd004600d404b869f1fba008c88e82e2812f1c4c9558276808b00d40228077012e18e407a4097806a00cc0178ec904dd01de14f8f53232e0a5438982b280cb138c46440459f9e00d4019911d04d23b2414a403580de013a019d0af040a012c29e9033002a00cc8f385570b2216342ad8639019e087410d4033809640cc00a90af0a9a00cc1e082dd046248a4266828d2556086a019d2252066012c00a903101d2047c00f853d1fba00cc843821480670f548439083051d003e01a824d001e0a141318097047200cc12f825a8067011412980650572003c1428033046a0f0403b85ab049e12a4259875680ef011412983c100ca098c04b8239006a09342c888a8808b019415c800f050a00cc11a8263012e08e4015862d055e12cc022403584c6003c14283d500ca0ae404b8239006a01dc05584b10162096c1328253005618b40a683a8816301dc2d88263001e0a141ea8097047214f401a858d09da448497a858504a6081412281d304fd02ae0078285028e098a03bc263001e0a140a380970472019415c824f0c66098c2c7800f050a14f401a807704a602ac0ea85af255208142aa83ab099613ac299826c80ef00d413280aa808b098c007828507aa42948c8400f80ca0ae401a800f055e3b2403b8252801f019404b8239001e096c13182b9008a08d408d863926320a2a022c0970472019415c825b04c6046c31c828b25ea081431884cd0a7a00d496e92b1210e0abc07482fd171e0d542a483fb0546137c3ce400f808a100c1dd812304a6034411a80b1001e093a091c3bf006902c603282b909521322022c3bb04c6019415c8097047200d409182490766004402280b1049e163c31980d1046a12a4954844d040a10ac78e8455055e132c0748fb70dee04cc0cd40b1877602c411a80d180ca0ae404b823904c64ac41fd878a816316ac1dd89c48157096c03282b9012e08e412784cd039e05ea04bc26302a200d412480ab012e093a055c065057202ac12980b101a2096a055c035015601dc14240ab8162096c05585a5049e181401a81cb00ca054427686b707f62a7a055c0650162096c0a8824d0b2a)))) (q (q (q (ReplayFast.packedGroup 6 0x4164667409f800e019c047822519c9023e0038067011e33aa009cf270026094404a833314ee2a2a047c067000e023c66782d306763c9a047c00700ce41641694067807e023c033804f18ca00646338aef15e6000482c8c62811f019c128804f011e00fc636408f80ce023c2d7915d003200fc0278c6718d24394631408f8032013c047803f18cd023e618804f00ce0f9401f8c6f07ce128400c8c6d0cce163c0478c630a8602fa047c66707b2010c384915d03d6054a033c04f001e02cc003c18900321a24027808f008a45840038c6d18de048c6334007811e01148b0818900321a240338007013e331c091824a813f023c02284b91e764064071400780ce006400387391945023e0c480670032110c047926d210e0bc43778ce2811f013c6378c6708263182033c0670032001c651820f0186334c0c4816109524b240734067803206240338657029a0f3c21884330ce2023c95b823d09c230140e191f8811f019c18381190312001c0278c5d1956321c07580a680cf06240038067195632842528429160a2c040278c5d04d2000435191d3193d019e033808f008a12942148736811f01140c4806723f62c4464c83371d61019e11e927f009e135c26e864f0092157c022833300ce2bd4862857f18b5019e0c4804523f62c441798067162a3262033c429094a1a8a003c00700ce0b7c06a400780ce035427d804f000d019e04780e101fa038c10480450216019c2d28117013d03f603385a5022e0b7c04fc09f04dd023e03385a5022e013c04f8c6080cf0064027808f001e0b7c027808f18de03846328c67094a31b4333868918d2164c0b181e900ce04944c183df12a5023e08b816301fa07441378019023e023c07181e9041206e411585791235023e07e818501c2044c00c820f03a2045c13781630b5208dc0fd8b6d011e2b5c1408c2f031e0d2207ec0e1022600f416f80e301fa49ca089c2d102260b7c071411381c2097410482d1008a042e07e807481c3058c00c812916d2038c0f4810b02ca074410481b901c208ac2bc811f1235042e0b18129029a2da40f480e309724c8421986570032013c0c491611fd602ac0858159022631a46368c6700ce31bc3668667130e1a4c30f411396d2044a094c4b9022e013c1378c611e76044a08cc4b90cc639d4137402587f2009208bc9eb009e003c0b1804f13d631a42688019022e038c0f48067040e31b42ca8189009e31b46338c6f0d12199c48d89830ad225da08bcebd22f23c9a07ec0d501c603a400280fd02421c245e38cc71986060c65e411381c60824356866320d60112085c10b19d21654677410b8b2e167c67340df8a8e3b4206acbfd01c6168400c80df01aa09ac140820f0002458413a40df80321684027916101be318c5798aef18ca000463340df8b420f9c25091610032037c669916322920bc4073c3e11921037e2d09161008a16841f384a108521134227863101d2001409091830022009c7cf80df24e20f3c21f843d05262c6438d40e3961a2c2400c8cb301c632c40858bfd01cd042e07182bd0a8e0ccc085804323060262085c0191966038c6588b09161a039e0008cae81c706242a3833322c212e47f585a1196a0f0c00c8cb3146e32e433382bd00861c240cc84a70c0a05441dc40a78cae1db400c91610972043c34485a1264244940c0404f809e029c07181ce814f074c02780e70216021c053410b809e038c0738307197214f40858c9b09a60a8400d8557146e162c37d410b80ae039e02780e31962074c07380a70da2124465981311911039e0e9804f01c646940048091022a462c39340e3a3d6074a053d1eb019d013e0188019009e074c9658fcf005e329c6548ca3190e327407686d1227600f408a8fc0809f097402780a700623fac0b181cb22c247142c5899700ca198c64a810d09723f0400c80bd19ca078c0dc84d1119205ec07681c0817b337c1dd92fb199e150c67688d5155a33aa053c04f010e447405381f707ea325a053d11d198d013e02780a7017a00bc13740bd80624b2c05e8c950382042c9538fbe817b0064965802f19160bc407780bd1fb2092a05ec20b02c649bc2d58cc70e8e3c82053c04f005e32fa027c0450062013c053819519d9029e93785ab02ea3392027c1d3259603ec81292ab192d00ce0b883428033013c00c8033006201de839800e806700cc027801900ee0b1c839800f004608ba03bc019014e044c00780772071029e00c80a7048e006402780bd1bd2003a05ec01900460ab2053c04f08860fec027809b01de489499b92c91d62185c053841d10b9022e0778e3e80ef03e4027403380ee4a2c00c8033017a074c007403389660f8c212928b009e110c00c918501c6022c007866907f6197c08b802300663fbc0e040bd807e0b4a03bd28b04ba013c00c808b001e044c7648077048d022e00c82c2809f013c25a80bd0032039c007842f021a11ac937833300921aa42a4808b092d039e0948119009e006421280e7058d04a608c80bd009e0984212831c8233039c05e804f04c21b8a073c297009d02f602784b5003202e400780bd01ce3cec1608119041a027c1434119803202e4081c073001d039e00c80b9001e0b3c0e48019017200fc00740bd8032013c05c800f0b5616942d8823f059e088c27b82c0817300c416780230445022e2178fb31e36) (ReplayFast.packedGroup 6 0x2f600981ec806f00dc00140bb802607a205cc0131c8102ce0098e3c8163004c7214095812a000a048c0910005024e0498002814f049c001409f8256000a04ec0131a71025e0098d2e811f004c69a40438086000a046c0131fa234ba038c88900e2255a045c9670832258a008c011011622f434d88a081171a04347889e810b405c001408392c225dc23989648103004c74281a71d5101fe03f888f110e0c54442407f91222234445888708e6127417a407188322552007c013001d01b60018041034a024a02bc0031ee2024a022c4590276182201fc6670c0a015a01ec00323924ca48ae870903321d0a01dc667007619fa009c013007a1c12009c00323d6004a011c1c101f603b470f40138032000c0098045222e416407a401380060944041807f0026000c04a915d0106097402c8019033e445c1cb813d2166008c0684013800647ac001808522ba020c03f85af0b62445c000808b02ae03a401f8fab016201b4041807f003216bc31a8012807f000c041807f22ba00642d78071007e18cc7ec80808117020c03f80190b5e12e4038803f0c66004e0098080807f020c03f85af007e3562042c003012a45740498019010601fc2d886770b5e097402c819f222e050c09d81410046034485982ef22f221440388641094e1a04040408384aa000a03fc3e522c201fc1cb8003222e094482c828303be0f0a03fc00304ba01640cf90b3059647ac03f40819aca046c6b0407f8006097402c819f007a0b345a08b530eaa18b45b140138006004c001803d222e000403b8f551a1901de97692dd1aa501c600185af0b62445c000806d9ae635b48908d5480d726042628509066501a60de87fa80cf19e43138470807f000c88b8001007e35748908d4a802714ec009403b8cce101c01d8aac80af2a04120860e80ab129c0cd404585be000a01ed05b0005008e001807b04e201fa00bc0971d31004645d88b90d062272007c8fb0105002e02483870109001e1de800080070064003800f000600440059086802304bc119400b8016005a003d0730007001c06b80b9018e003c81c902d00e600f400182050152015414c81b502ce065c0c9801120020b047ba9290802308fc03884db05823e94167400b81d203e4818800e800f001c5b48007016640f40074007800e002c02280728017001c221800f0022002c0ec4011804640cc0084045840a01144cb800e808b011410885b904120b640d480e50e090116102801905760b1c1098997001e086410b827701ca001414f842d20ce0bcc734853b25ba08ba003c031001e001c022820505ce12e40a68657264210c42f64007800e000496d8031001e0114104820d00ae0674061822080af00c40078c2f086a1c12003c0070b420f0405d40458062040a003c031001e12e4003828d008a00b4061901904350116018800f041227ac0d08e750435001e5978019000e084c11790e503f9001e597806b000e00c400780190b2a015c0ce80450d9a057430280da80af060c8728178809f19dc342404581d2043c1748074807b03e407b8286805317342dd83fc800f00c4003800e802f01dc0088023088600640979087005e0272008c001000e003c0088223002e3b2407f82ac802f00441118007001e00a400b82b48053001c017800e802f00c40ec8fc50e2606b2008c001000e003c0638011045e3d4c8cc9331035a0ad497182ac802300040638007001e00c40ec899700ae08140d681b709a605ba003c0110446001c1178b69000e02cc1174011800e08bc059801125060ad2008c007045e16a411b807109f600641828391252208cc0fd822d1eae00a45b940079f4a07640038fa503b2006480c82b5046608b42538011044612e473a91470559004612e9039229203a400b82ac800f16940e2907304450006008800705a6013c00780011f4a0af2008c06901d2013c033804518ca00f4077801118b501a6027804500ce319400c908718cd01160368069008a01d4000808c808b00f4033804500d24b9c00080811972022c64b40818032023c053808b192101b6033808080d3001c0338ed4807b019c034803d00da027c835406d807a0004003804f18d6317c9558c6080d3001c67580670032013c0228ce1198e05b4636406780ce198c034806d013f000400385b9043232da036c66300e601a600c804f18ce316c036842d000e013c635902918d9019e25c80670002001c034810f06ea11bc234865508623fac8b080490142148c38b85d280d3019c00c8007009e2bd45968b33164201a429e83d91f324b740848afe80cf027c0338fa5017e00640038cdf07a60b4c67583fb080e0ea401390e519ca12e47f580bd012102fe00380bf199e334429e8019199a0f6404f828100d20fec3318883191902fe070809f07760fec0338001000e02fc2dc817b0b664582070cfeb07f502fe039809f809e003c1fd800718d600646338c6d0a7a4b743318c5a8103011400280e9010249b4008d1830242004491a4081809e03e4007406780ce0114000804f0102027a053c001009e317c002809f800200648438cb2811f01a495840678002001c65b8cb90a7a006465983d900020af400c8cb30cc647b46444001800e013c0338c6b05a62ca4596808f19ca16bc04f8cd70002337c09a813701f23c3c76780748003001c033809f19ae0b4c5958b270002)) (q (ReplayFast.packedGroup 6 0x76c000405b80b60002051c3c10001007e00f8000804300840004037806e0002022c45d008902760f784e8804b4174012409782020422047d0a70025015e28e8056811300e47ae4087a016004a040c0410365018601b806080c700dc031405f806e017a035d06f01a901a60aa8c1c80b305545f9404f82aa2ed201cc1bf002500ce02183b88037055405f4013802600e404b804302ca051c098804b003205e48b0801b17fa06241f283e700d602ec04c80df0942013c61186310aca13f40898ab901cd006e0098097008605e400c801b0066043c08c811325b2042a019d1610262029c00c83bb154e05641f4816f092a103c8ec8145039a28d200dc03909f600cc04e801a806713ec04b804302f2006401c8081037a02bc05892d901d9006e01c84fb09c6012c05d801322c2025c09880a7008605e400c81471296006c01986010a2a13ac1dc840f0b7a1724307861522ae12f41cc86c6806701ac27e401b8026458427d804b007202ec2718097008605e404c8147184613ec5df862107ce13f435a816a8027025c2c580130a7600cc0b683bb003601643188561030a01a42aa811880d3016404b803302da0eec00985610036061401c8087009604fc03440878abe138a02cc01b012e04c402180330772030401c804b02da04fc1ef83bb00260f3c00c840f23b216f4233808900b2039c0b884d112b1016600c80970262010c01983b90182103c2e491570072004c0b683bb0b7a02241ef91d902f2006c025813f00b206140be80e080b316942b1860f01b604f43748700803700e405880970086004c29d801b25ba05e4076403380260f3c01c8097028e09145df8345077616ac0b3816f006602c405c80a3016500ce00980970a96051c5df85ab17f205bc1dd816703ea147c1e7834501fa475429d858b0066016426981170cce269c0b4895280b329d41b08667022d00ce00980970a96051c5df85ab17f205bc1dd83cf068a03f48ea853b0b1604ac26983608027162c04b813101ba13ac0098fad012e04c406e801309f606ac07e8147035e13ac2c58039048a055402c80b10066169405c803d18464bd429e83df0236081431882010b0a160c1b183d90cca02cc06d838f02c100ce01c80970262037400984fb02de181401e8033094e006a019c3df09d600ca00dc0190165004e04b813101ba00e402180870026006c0164087812e051c275858b048a2ff42d2810f02de006427281128027025c09880dd0b16010c009801b81f61c92009c097007204c408a81ab021e046437f82050036085c100808f05fa021c00940fd8b1600e404b8131022a0c6c2d286c10d6603f428d810f005a046492c853d20fa081400d821706ae46e40478111002503f618d85a5012e051c30091d509d6162c01c804b09f602ec07e80b9010206143fd40fd89f60cac28840dd808603f2027c189028a013a04ec32b030a02e201cc097013a2ff40a38131008600f407a80ff079e06641dc8f4913022c4411385cd01ba15d400c803881ff025c617809c81eb2fbc617813102aa010c0cc8433077206540d1409d813a025c1dd8159026203fc24680f481ff027404b83bb07c503d604b804302f212e409b8fc501e903f61dc80fb8332308a04ec0190139036e362861b02dd027604b804302f20272027c04f02dd027604b80db028e03ac098815500b2029c25c9161025202841c580cf013a06648588c2308ce11a40fa81f90d6604ec33080c711360c2c44c409da2c2028404b804302b6051c09880a701f60074067805902aa03ac094838b1f9e05941dc8bbf09e6308c09690cd040a062c04e8631030d02769168123011e046c04e40fb80864cd42bb83b9177e308a06dcfcf01b603d607a8103228e03f207ac19301c3421c764812681b7025c02181788007000c2a5862881af199c09a4097a5b6025c00c80d6812f025c7aa80e101ea45840a885a1024a04cc06d92a3023d03d67aa809701c203be25c804b0ec9025e00c809725b6035a04bc097029a03d409280ef09223ac42ed80cf072a05ba07ac097029a10a401583d3075203ec2ed844f02de11d4239818924de462c07f858b0b5603d40a7810a812f3d54839809681f7064c07d802f019d067e1ec8142815702646174035806a17ea00bc42f0819004e0098016800702ac00140a18026028206ac01301a904ce0098132833b150c00140998132000a0cdc0130bfd065e3aa8002832b0e040014193802613d20c7c0130361006e009801a815f004c057418580260cd20bdc6cf000505e68c1800282ef3ab40014175a3b6000a0b8c0131ce5033e00980ce82df004c51b40b5816a000a0b6d3290005059e94f800282cb18740014161a222000a0aed2e7000505668e4800282ab2f6c0014153a166000a0a8c663000505369658002828f45740014143a44e000a09fc013238904de09f8002826b161c00141318e12000a097cfc1000504ae0098eae8253004c2d94127802637da020c041000504960098df28247004c69b412180263a6a08fc0131d2104660098ea8822f004c751411380263a82087c0131d55042e0098df88213004c74e4103802634c207fc0131bf503f60098df481eb004c6fe40ed8026377a075c2570005039e0098e9881cb004c12140e384b2000a070c0131d15036e0098e9281af004c74640d180263a3a05fc01317b1) (ReplayFast.packedGroup 6 0x6c00c803702f201ac0c480bb0062024408a80bd048a008c254802700961a2c0e390e523163442025d0870dba113a013c4a9229203e4843844f024e384471483c5078e167c6a44023809a008c2408d548047128c24091491c31006e00d80290046012c8a3802680974b340bc4027823a40e2011c01b00520004015803909f60fec0c49039011e1fd4079802701720bb40bc854f10b9006e01880018002006400d814d005e0704011804b00c6077470f4063a10e3b24713404b829a00dc05e801f012201f405381f103ea00742a283328037000400c801b1ab600a46b18037094605e49648d1480370004839812100e61b9c2dc815d228e387a000c0010092012c0098037017a024408a80a700c61b4406784810a16421c00d816f01d212f41ca815701660212031c013006e024408a81790032462c093404b8092012c7e78051006e02f405880af0122029c031808516c62d6c12f819680c737a40004055804202c405e804902b60214029d2b30039012e000804b00a6015403180518052084402840638002015421484a3006e02440bc811500c612040e3868b000e067a031d0870001015602a801f00f603a48434055805e01040a68429094601247aa844d009e18e451c806d1d623782029c0010096082c368911d00a6421c074805500f600bc00f8ec91c150156000804b210e082c029911d0d15012e025820b223a014c89b80370122045400c918b1c51014e0a68179006e01460398028809700640258de7029a3e94691404b9d9200dc9538090800300640008013009600a40a68fcf005e041c88e8e5f0a7a0f6488e91ed1bc9012e0008fa50025000600c8037002a02440bc81150002028c003804b00de153477a8e211df63b8c06a8097085a01d415583d324e2121c078866b1f5d012e00a8d5d1f9e012a000c037012205e405e8049009600840008063018a04ec2f88fc516a643dc5cc404b806e05e400a8e6502123884105905707ea35740178ec4808f03a400c858b0b5625440238e791cee0154735404782ba0012021c18d00e640e410885b902ba4ba201fc26700a209140138092805700a400c8013005601ca01ec19902ed00ae0158345041200b401e804301ea05e404c403d86322802015c345084e151c5fe85a1037645841f384a100e6081410485730c6211347298f551cbd00a60098019008e00ac014803d0312000c02583192242353401f8d5480970064009802900561bf201ec013003200a401586fd002600640238029007a44846a8403da23a097c97a803d1a3e05740cd403d8a7a097c6a680771a1900ce071809f012900a6014804302f200f40198d5b1ac60d4468a4033805204c4053804302f2011c015859100a6022426684eb0066103c8ec8079152e012c09440538a7a037a025c4bd02aa13340018052807b00a4021817902ca0554023802b22c212e403380a10252012c29e80e1007a014c2db404b9a2a07740e0403d8b1603842ab4029828e04c40158189007a012c8b084b901ea30bc7428061079e066406e8981063600a44ae404b8056010c0bc80aa808f011c0158d5d01de011c6ae802b0086059403381311ad612e48b08b63009613ac01980dd0332151c0658d6f099a014a025d1610b1602243b48d6f01ea34a2023c0db0262045402181792316345a015c02b0096020421484a3089a011c6a98bfd077635bc55386331ae5011e015804b0102128c214844d0c620f6402383bb0285011e0238d51031216848f881bb0d1205cc6aa808d0a52052a023c0470b224ac425e85ab0f690206040809b25b2354c13c8d5c8137026c6a58d510b42458204dc27906790206040804304f205e468740819a960544686404b80563534021827917fa0eec0bc8d571ac62a9c688804d08560642015c3a501b6012c01591611fd6054429785231eaa358c688911d1a46031c04d8e9501520bc414c923880570f5401590470096355c6b1911d1a4618b468892ab02ba0bc2025c1890b420f9c8b084a10a8e0d142138f551aae013422686310c6e11dc2b94049809245840258317009216fc15883e7003212f40a483230c260322025c31705620afc14887d7014a012c04040a58b9e00dc1ac80210b7e00642e585d102f211041a284e7003e0c8c05f8317038e214c42b8847080e028c1958c36810320ac05287d280830104075809280db05ec1cc815280a7004c2a684fb0b36022401c84eb00da145c30080530d920e540bd8399015a054a029c0390026166c28b8601011213ac03684fb0092020406280b501ce014c36c816d005618c408d8d528103004c2cd808909d601b402480390a2e18040ba80a701b21b62036c0eb00da057c04040d98026166c31886d301b2046c2aa855d0a760814105820102b634a2073c3df0092162c06280b500a6009c01580930122065c07586d9063218c45de80dc81c314f419584cd1f9e00640a880df9ac24b7468940b980da02e206dc7231ac9035677184071de902c601080b30162017a068cfeb0632033613c80a122c1032e1a2812881830344089810f080e199c55683df156902fe0038158815b2d2c5ae8b61015a2d62057c021015e028c03140bd806e024a05dc0070079012e02580cc8173012c05e4061809602ea000c0610001018e031800080bf017c00040b381960002058c1d70001017602e8000815f))) (q (q (ReplayFast.packedGroup 5 0x67403380a3003a016c84e82050ad215ac00280090496004c0b78071037248b46954009800600dc0488001097245841a2843302a2151c2188015213a15ac00c8feb0146001c0b28067033a015c0c48031001643340538545003a016c1028569000a11bc09e8427022a162c01a861b002209cc004831f002e03041bf84191461005e20c8a870a022a12004c2f1019e006c0dc8d1d210a3782002c45d224a1c3c002800905e2005c00dced3155a3ada00bc4a704f618143368ac48013060400486050c0e140c2808a2902fe2842004c009094e0c4420380f71a9d0016026824b000a48b46b6400582de001403f80830c0e13fc0454015820a4c82009cd6d210a38c2002c505037200146954009973a3582001c0030062004c0008029000600ac7a280090017030c39c4009868a00cc02080390032062434491610b4212e47f5804900c21fe44028009010e013c0a982b700160134239803d0fed002e01c8061100a0064333800b031e01ca004c189003239ec2538e6c8007006c00980011fd645842c5801900463ed44cb8fcf005e00241028003223a1bfc1dd85ab002a005c17886352551005e29e80d6802b01347aa8e5c8007000401189971f6a002404981f3097204340178fcf004e3fac8b080650032000c00d8013002e19ec97d832b1d0a00544978939119225dc189866a802f000401189971f6a002404981f506663fac7e7916100ca0064001801b002612e409483bb0a5e005c01291371cd900960128e5b16be39ea012c4d3036e020a011c01b00a2004a00dc01b005200640018023002600048b0858b0032067413c80cd008616e401c803e8047008c0b18013003600a40009161207201cc10285b9008e0342011c01b00521c0c009801b005200048b0858b02a23fac00c8023019a03442d5852f005a00140db87d48047004c00d86e30051006e009800122c2162c25c8feb003204bc0868fb5132e3f3c05380090452000c04981c103ea0ccc218801b004604a41dd852f0a56009c20a802d036e0a6c0124027804e0a92016ce6b1cee396401d8e78804f0b841ce4025925a24ac20b89308047070400984b902a2006497d8025002a3a1471692210059006e00089971f6a002404981f5066601040f98229038200647e79161025e027c08680130972012427d8039002a04a4012801b02a601b40ab809d007a0bbc22d895c803701a45e2818318a1005605c82eb2041000600c80010312006c01b806b012205e405d81150062008c00a86a1004e01342258e24804f128c24091491c25005600a8efa8047000400d8019006e05e40188091022a008c00a8ef51c4243a46ae40238002) (ReplayFast.packedGroup 3 0x3c020800a800f00047f580030146458400280a1006e02440538007003206740b284b902a201240208009001702c4010815b00a6054a004d21901ca00244d989b11ec610644dd89ab098e2252004c4cd0272034a002c003006e024400c80011fd6001c0ce80bd014612e40c4800500ba3d5c1a28431002a0b940228156800b0004001800b068a10c402084b9031200647f58007033a00dc0b280bd00ce02440248015219a001400681f100be02cc09d8141243a0a7405b805918120dac1784005868a000c01b8165000212e42188015219a054404880a70a8a002c21984270a8e00c40c481151fd6458400380570032)) (q (ReplayFast.packedGroup 1 0xc002801f1f69001600091611fd60544001800501460284005858b0012001c0d08d690dfe35aa005c0370122029c02a4009806e024405381650092) (ReplayFast.packedGroup 0 0x2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27606 : (runProg 6 (evenMask 217) (s27606,get4 s27606 0) p27606).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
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
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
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
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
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
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 41, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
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
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [24, 58] 0 1 (by decide))
  have Z5882 := (m.poolC false [6] [24, 58] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [24, 58] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [24, 58] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [24, 58] 0 1 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 6] [58] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [58] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 53] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6165 := (m.poolC false [6, 63] [24] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6167 := (m.poolC false [6, 63] [58] 0 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6387 := (m.poolC false [17, 51] [58] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6479 := (m.poolC false [23, 51] [58] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6517 := (m.poolC false [29, 51] [24] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6529 := (m.poolC false [29, 63] [24] 0 0 (by decide))
  have Z6531 := (m.poolC false [29, 63] [58] 0 0 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6659 := (m.poolC false [45, 51] [58] 0 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6669 := (m.poolC false [45, 63] [24] 0 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6697 := (m.poolC false [51, 63] [24] 0 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6699 := (m.poolC false [51, 63] [58] 0 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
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
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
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
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h34 h36 h38 h44 h72 h74 h80 h85 h98 h102 h103 h104 h108 h119
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u34 (R u10 (R u1 Z44 1) 10) 34)
  have u16 := (R u80 Z777 80)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u44 (R u34 (R u10 Z2132 10) 34) 44)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have u162 := (R (R (R (R u34 (R (R Z1734 u2 2) u33 33) 34) u36 36) u38 38) u42 42)
  have u194 := (R u162 Z3632 162)
  have u195 := (R u162 Z3633 162)
  have u197 := (R u162 Z3635 162)
  have u199 := (R u162 Z3637 162)
  have u201 := (R u162 Z3639 162)
  have u202 := (R u201 Z3756 201)
  have u180 := (R Z3799 u202 202)
  have u182 := (R Z3816 u202 202)
  have u200 := (R u199 Z3823 199)
  have u183 := (R Z3824 u202 202)
  have u198 := (R u197 Z3854 197)
  have u193 := (R u194 Z3866 194)
  have u196 := (R u195 Z3868 195)
  have u192 := (R Z3888 u196 196)
  have u129 := (R Z3317 u193 193)
  have u132 := (R Z3352 u196 196)
  have u134 := (R Z3375 u198 198)
  have u135 := (R Z3382 u193 193)
  have u138 := (R Z3417 u200 200)
  have u141 := (R Z3441 u193 193)
  have u146 := (R Z3495 u202 202)
  have u152 := (R Z3546 u196 196)
  have u158 := (R Z3601 u198 198)
  have u163 := (R Z3642 u193 193)
  have u165 := (R Z3661 u193 193)
  have u169 := (R Z3697 u193 193)
  have u172 := (R Z3726 u196 196)
  have u174 := (R Z3745 u198 198)
  have u175 := (R Z3750 u193 193)
  have good : Claims4 f s27606 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4796 u8 8) u72 72),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z5625,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R (R (R Z2169 u74 74) u98 98) u108 108),Z6522,(R (R (R Z2169 u74 74) u98 98) u108 108),(R (R (R Z2169 u74 74) u98 98) u108 108)⟩,⟨Z3052,Z7344,Z3052,Z3052⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),(R (R Z4902 u8 8) u72 72),(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨(R Z1251 u72 72),(R Z5787 u36 36),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R Z2404 u175 175),Z6745,(R Z2404 u175 175),(R Z2404 u175 175)⟩,⟨Z3267,Z7638,Z3267,Z3267⟩⟩,⟨⟨(R u80 Z700 80),Z5187,(R u80 Z700 80),(R u80 Z700 80)⟩,⟨(R u85 Z1487 85),Z5973,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2651,Z6898,Z2651,Z2651⟩,⟨Z3859,Z7841,Z3859,Z3859⟩⟩,⟨⟨Z920,Z5412,Z920,Z920⟩,⟨(R Z1627 u16 16),Z6156,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R Z2827 u183 183),Z7064,(R Z2827 u183 183),(R Z2827 u183 183)⟩,Z4536⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4820 u8 8) u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u85 Z1125 85),(R Z5677 u42 42),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R (R u44 (R (R Z2245 u36 36) u42 42) 44) u172 172),Z6654,(R (R u44 (R (R Z2245 u36 36) u42 42) 44) u172 172),(R (R u44 (R (R Z2245 u36 36) u42 42) 44) u172 172)⟩,⟨(R u121 Z3136 121),(R Z7386 u119 119),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R Z455 u74 74),Z5011,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1348,(R Z5812 u42 42),Z1348,Z1348⟩,⟨Z2435,Z6800,Z2435,Z2435⟩,⟨Z3283,Z7678,Z3283,Z3283⟩⟩,⟨⟨(R u80 Z752 80),Z5334,(R u80 Z752 80),(R u80 Z752 80)⟩,⟨Z1514,Z6012,Z1514,Z1514⟩,⟨Z2684,Z6953,Z2684,Z2684⟩,(R (R Z4008 u8 8) u72 72)⟩,⟨⟨(R u27 Z954 27),Z5462,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z6285 u119 119),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u104 Z2897 104),Z7113,(R u104 Z2897 104),(R u104 Z2897 104)⟩,(R Z4608 u42 42)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4856 u8 8) u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1141,Z5735,Z1141,Z1141⟩,⟨Z2325,(R Z6694 u119 119),Z2325,Z2325⟩,⟨Z3187,Z7509,Z3187,Z3187⟩⟩,⟨⟨(R u91 Z557 91),Z5075,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1387 91),Z5849,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u121 Z2516 121),Z6834,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3308,Z7719,Z3308,Z3308⟩⟩,⟨⟨(R u80 Z809 80),Z5367,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1538,Z6038,Z1538,Z1538⟩,⟨(R u37 Z2714 37),Z6987,(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z4112⟩,⟨⟨Z1011,Z5502,Z1011,Z1011⟩,⟨(R u104 Z1863 104),Z6387,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u121 Z2936 121),Z7158,(R u121 Z2936 121),(R u121 Z2936 121)⟩,Z4684⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R (R Z4875 u8 8) u42 42) u72 72),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1206,(R Z5761 u36 36),Z1206,Z1206⟩,⟨Z2367,Z6720,Z2367,Z2367⟩,⟨Z3209,Z7553,Z3209,Z3209⟩⟩,⟨⟨(R Z666 u69 69),Z5127,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1423 91),Z5871,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2589,(R Z6876 u119 119),Z2589,Z2589⟩,⟨Z3574,Z7784,Z3574,Z3574⟩⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z5391,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u27 Z1566 27),(R Z6094 u119 119),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2781,Z7027,Z2781,Z2781⟩,Z4356⟩,⟨⟨Z1034,(R Z5547 u36 36),Z1034,Z1034⟩,⟨(R u104 (R (R Z2058 u102 102) u103 103) 104),Z6474,(R u104 (R (R Z2058 u102 102) u103 103) 104),(R u104 (R (R Z2058 u102 102) u103 103) 104)⟩,⟨(R u121 Z2975 121),Z7309,(R u121 Z2975 121),(R u121 Z2975 121)⟩,(R (R Z4776 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4805 u8 8) u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1107,Z5636,Z1107,Z1107⟩,⟨Z2207,(R Z6528 u119 119),Z2207,Z2207⟩,⟨Z3074,Z7350,Z3074,Z3074⟩⟩,⟨⟨(R (R Z323 u8 8) u135 135),(R Z4943 u42 42),(R (R Z323 u8 8) u135 135),(R (R Z323 u8 8) u135 135)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5792 u42 42),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2412,Z6767,Z2412,Z2412⟩,⟨Z3271,Z7642,Z3271,Z3271⟩⟩,⟨⟨Z707,Z5192,Z707,Z707⟩,⟨Z1501,Z5981,Z1501,Z1501⟩,⟨Z2658,Z6920,Z2658,Z2658⟩,⟨Z3874,(R Z7848 u119 119),Z3874,Z3874⟩⟩,⟨⟨Z925,(R Z5421 u36 36),Z925,Z925⟩,⟨(R u80 Z1640 80),Z6165,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R Z2831 u183 183),Z7083,(R Z2831 u183 183),(R Z2831 u183 183)⟩,Z4552⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4827 u8 8) u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u85 Z1129 85),Z5699,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u37 Z2278 37),Z6660,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z3143 121),(R Z7390 u119 119),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R (R (R u10 (R Z483 u2 2) 10) u42 42) u138 138),(R Z5018 u36 36),(R (R (R u10 (R Z483 u2 2) 10) u42 42) u138 138),(R (R (R u10 (R Z483 u2 2) 10) u42 42) u138 138)⟩,⟨(R Z1356 u74 74),Z5818,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u44 Z2447 44),(R Z6804 u119 119),(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3292,Z7682,Z3292,Z3292⟩⟩,⟨⟨(R u80 Z757 80),Z5341,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1518,Z6018,Z1518,Z1518⟩,⟨Z2689,(R Z6957 u119 119),Z2689,Z2689⟩,(R (R Z4024 u8 8) u72 72)⟩,⟨⟨(R u91 Z973 91),(R Z5474 u42 42),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R (R (R Z1787 u33 33) u36 36) u163 163),Z6354,(R (R (R Z1787 u33 33) u36 36) u163 163),(R (R (R Z1787 u33 33) u36 36) u163 163)⟩,⟨(R u104 Z2901 104),Z7117,(R u104 Z2901 104),(R u104 Z2901 104)⟩,Z4632⟩⟩,⟨⟨⟨Z139,(R (R (R Z4861 u8 8) u36 36) u72 72),Z139,Z139⟩,⟨(R Z1169 u21 21),Z5742,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨Z2339,Z6699,Z2339,Z2339⟩,⟨Z3196,Z7517,Z3196,Z3196⟩⟩,⟨⟨(R u80 Z596 80),Z5082,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨(R u91 Z1391 91),Z5853,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2537,Z6838,Z2537,Z2537⟩,⟨Z3315,Z7723,Z3315,Z3315⟩⟩,⟨⟨(R u80 Z816 80),Z5372,(R u80 Z816 80),(R u80 Z816 80)⟩,⟨Z1544,Z6056,Z1544,Z1544⟩,⟨(R u101 (R u85 Z2745 85) 101),Z6991,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩,(R Z4156 u42 42)⟩,⟨⟨Z1019,Z5509,Z1019,Z1019⟩,⟨(R (R (R u37 (R Z1888 u33 33) 37) u38 38) u165 165),(R Z6394 u119 119),(R (R (R u37 (R Z1888 u33 33) 37) u38 38) u165 165),(R (R (R u37 (R Z1888 u33 33) 37) u38 38) u165 165)⟩,⟨(R u121 Z2940 121),Z7162,(R u121 Z2940 121),(R u121 Z2940 121)⟩,Z4716⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R (R Z4884 u8 8) u72 72),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R (R Z1225 u8 8) u152 152),(R Z5771 u36 36),(R (R Z1225 u8 8) u152 152),(R (R Z1225 u8 8) u152 152)⟩,⟨(R Z2377 u102 102),Z6727,(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨Z3225,Z7557,Z3225,Z3225⟩⟩,⟨⟨Z671,(R Z5158 u42 42),Z671,Z671⟩,⟨(R u91 Z1427 91),Z5910,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2593 u98 98),Z6880,(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨Z3591,Z7790,Z3591,Z3591⟩⟩,⟨⟨Z896,Z5400,Z896,Z896⟩,⟨(R u91 Z1580 91),Z6113,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2792,Z7031,Z2792,Z2792⟩,Z4416⟩,⟨⟨Z1038,Z5584,Z1038,Z1038⟩,⟨(R u104 (R (R Z2063 u72 72) u102 102) 104),Z6479,(R u104 (R (R Z2063 u72 72) u102 102) 104),(R u104 (R (R Z2063 u72 72) u102 102) 104)⟩,⟨(R u121 Z2979 121),Z7316,(R u121 Z2979 121),(R u121 Z2979 121)⟩,(R (R Z4783 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4810 u8 8) u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1111,Z5644,Z1111,Z1111⟩,⟨(R Z2220 u108 108),Z6578,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨Z3100,Z7365,Z3100,Z3100⟩⟩,⟨⟨(R (R (R Z348 u69 69) u72 72) u103 103),Z4951,(R (R (R Z348 u69 69) u72 72) u103 103),(R (R (R Z348 u69 69) u72 72) u103 103)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5798 u42 42),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2421,Z6774,Z2421,Z2421⟩,⟨Z3275,Z7657,Z3275,Z3275⟩⟩,⟨⟨Z717,Z5314,Z717,Z717⟩,⟨Z1505,Z5985,Z1505,Z1505⟩,⟨(R (R Z2668 u36 36) u180 180),Z6927,(R (R Z2668 u36 36) u180 180),(R (R Z2668 u36 36) u180 180)⟩,Z3881⟩,⟨⟨Z930,Z5437,Z930,Z930⟩,⟨(R u80 Z1646 80),Z6245,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨Z2863,Z7090,Z2863,Z2863⟩,(R Z4576 u36 36)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R (R Z4840 u8 8) u42 42) u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1133,(R Z5717 u42 42),Z1133,Z1133⟩,⟨(R u101 Z2307 101),Z6669,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3158,Z7394,Z3158,Z3158⟩⟩,⟨⟨(R u27 Z531 27),(R Z5025 u42 42),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1378 91),Z5830,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u104 Z2469 104),Z6823,(R u104 Z2469 104),(R u104 Z2469 104)⟩,⟨Z3299,(R Z7687 u119 119),Z3299,Z3299⟩⟩,⟨⟨Z765,Z5349,Z765,Z765⟩,⟨Z1527,(R Z6022 u119 119),Z1527,Z1527⟩,⟨Z2693,Z6976,Z2693,Z2693⟩,(R (R Z4044 u8 8) u72 72)⟩,⟨⟨(R u91 Z982 91),Z5482,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R Z1812 u103 103),Z6365,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u104 Z2905 104),Z7124,(R u104 Z2905 104),(R u104 Z2905 104)⟩,Z4652⟩⟩,⟨⟨⟨(R (R (R (R Z164 u2 2) u8 8) u36 36) u132 132),(R (R (R Z4867 u8 8) u36 36) u72 72),(R (R (R (R Z164 u2 2) u8 8) u36 36) u132 132),(R (R (R (R Z164 u2 2) u8 8) u36 36) u132 132)⟩,⟨(R u85 Z1177 85),Z5750,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R (R Z2353 u38 38) u174 174),(R Z6704 u119 119),(R (R Z2353 u38 38) u174 174),(R (R Z2353 u38 38) u174 174)⟩,⟨Z3201,Z7521,Z3201,Z3201⟩⟩,⟨⟨Z621,Z5089,Z621,Z621⟩,⟨(R u27 Z1396 27),Z5861,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u34 Z2557 34),(R Z6854 u119 119),(R u34 Z2557 34),(R u34 Z2557 34)⟩,⟨Z3508,Z7727,Z3508,Z3508⟩⟩,⟨⟨(R u80 (R Z825 u72 72) 80),(R Z5379 u36 36),(R u80 (R Z825 u72 72) 80),(R u80 (R Z825 u72 72) 80)⟩,⟨Z1549,Z6078,Z1549,Z1549⟩,⟨Z2764,Z7006,Z2764,Z2764⟩,Z4240⟩,⟨⟨Z1026,Z5519,Z1026,Z1026⟩,⟨(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103),Z6450,(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103),(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103)⟩,⟨(R u121 Z2944 121),Z7166,(R u121 Z2944 121),(R u121 Z2944 121)⟩,Z4732⟩⟩,⟨⟨⟨(R (R (R (R Z269 u2 2) u8 8) u38 38) u134 134),(R (R Z4890 u8 8) u72 72),(R (R (R (R Z269 u2 2) u8 8) u38 38) u134 134),(R (R (R (R Z269 u2 2) u8 8) u38 38) u134 134)⟩,⟨Z1231,(R Z5776 u36 36),Z1231,Z1231⟩,⟨Z2382,Z6732,Z2382,Z2382⟩,⟨(R Z3258 u119 119),Z7561,(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨Z679,Z5175,Z679,Z679⟩,⟨Z1446,Z5954,Z1446,Z1446⟩,⟨(R Z2641 u119 119),Z6885,(R Z2641 u119 119),(R Z2641 u119 119)⟩,⟨Z3615,Z7833,Z3615,Z3615⟩⟩,⟨⟨(R (R Z907 u2 2) u146 146),Z5404,(R (R Z907 u2 2) u146 146),(R (R Z907 u2 2) u146 146)⟩,⟨(R u91 Z1590 91),Z6124,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2802 u102 102),Z7035,(R Z2802 u102 102),(R Z2802 u102 102)⟩,Z4460⟩,⟨⟨(R u85 Z1069 85),Z5601,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R u121 Z2100 121),Z6498,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7332,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩,(R (R Z4788 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4814 u8 8) u72 72),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1115,Z5660,Z1115,Z1115⟩,⟨(R u44 Z2230 44),Z6586,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u57 Z3106 57),Z7369,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z406,(R Z4993 u42 42),Z406,Z406⟩,⟨Z1307,(R Z5804 u42 42),Z1307,Z1307⟩,⟨(R Z2430 u103 103),Z6778,(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨Z3279,Z7674,Z3279,Z3279⟩⟩,⟨⟨Z742,Z5325,Z742,Z742⟩,⟨Z1510,Z5996,Z1510,Z1510⟩,⟨Z2674,Z6931,Z2674,Z2674⟩,(R (R Z3984 u8 8) u72 72)⟩,⟨⟨Z934,Z5448,Z934,Z934⟩,⟨(R u80 Z1651 80),Z6272,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z2870,Z7094,Z2870,Z2870⟩,(R Z4592 u42 42)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4852 u8 8) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1137,(R Z5724 u42 42),Z1137,Z1137⟩,⟨(R u101 Z2316 101),(R Z6682 u119 119),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3178,Z7503,Z3178,Z3178⟩⟩,⟨⟨(R u91 Z548 91),Z5040,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1382 91),Z5841,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u104 (R u80 Z2476 80) 104),(R Z6827 u119 119),(R u104 (R u80 Z2476 80) 104),(R u104 (R u80 Z2476 80) 104)⟩,⟨Z3304,Z7702,Z3304,Z3304⟩⟩,⟨⟨Z776,Z5357,Z776,Z776⟩,⟨Z1532,Z6029,Z1532,Z1532⟩,⟨Z2699,(R Z6980 u119 119),Z2699,Z2699⟩,Z4092⟩,⟨⟨Z1002,Z5495,Z1002,Z1002⟩,⟨(R Z1817 u103 103),Z6378,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u121 Z2931 121),Z7139,(R u121 Z2931 121),(R u121 Z2931 121)⟩,Z4664⟩⟩,⟨⟨⟨Z177,(R (R (R Z4871 u8 8) u42 42) u72 72),Z177,Z177⟩,⟨(R u85 Z1188 85),(R (R Z5755 u36 36) u42 42),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z2359,Z6713,Z2359,Z2359⟩,⟨Z3205,Z7536,Z3205,Z3205⟩⟩,⟨⟨Z647,Z5115,Z647,Z647⟩,⟨(R u27 Z1403 27),Z5866,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2578,(R Z6872 u119 119),Z2578,Z2578⟩,⟨Z3563,Z7731,Z3563,Z3563⟩⟩,⟨⟨(R u65 Z859 65),(R Z5384 u42 42),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u27 Z1558 27),Z6086,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R (R Z2777 u38 38) u182 182),Z7023,(R (R Z2777 u38 38) u182 182),(R (R Z2777 u38 38) u182 182)⟩,Z4288⟩,⟨⟨Z1030,Z5537,Z1030,Z1030⟩,⟨(R u37 Z1972 37),Z6460,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u57 Z2950 57),(R Z7170 u119 119),(R u57 Z2950 57),(R u57 Z2950 57)⟩,(R (R Z4761 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R (R Z4897 u8 8) u72 72),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1240,(R Z5780 u36 36),Z1240,Z1240⟩,⟨Z2394,Z6739,Z2394,Z2394⟩,⟨(R Z3263 u119 119),Z7565,(R Z3263 u119 119),(R Z3263 u119 119)⟩⟩,⟨⟨(R u10 Z689 10),Z5180,(R u10 Z689 10),(R u10 Z689 10)⟩,⟨(R u85 Z1475 85),Z5958,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R Z2646 u119 119),Z6892,(R Z2646 u119 119),(R Z2646 u119 119)⟩,⟨Z3830,Z7837,Z3830,Z3830⟩⟩,⟨⟨Z911,Z5408,Z911,Z911⟩,⟨(R u91 Z1597 91),Z6145,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2810,Z7057,Z2810,Z2810⟩,Z4512⟩,⟨⟨(R u85 Z1083 85),Z5606,(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨(R (R Z2164 u98 98) u108 108),Z6512,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7339,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩,(R (R Z4792 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4797 u8 8) u72 72),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z5628,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨Z2170,Z6524,Z2170,Z2170⟩,⟨(R u44 Z3066 44),Z7347,(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨Z300,(R (R Z4903 u8 8) u72 72),Z300,Z300⟩,⟨(R Z1252 u72 72),(R Z5789 u42 42),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R Z2406 u175 175),(R Z6746 u119 119),(R Z2406 u175 175),(R Z2406 u175 175)⟩,⟨Z3268,Z7639,Z3268,Z3268⟩⟩,⟨⟨(R u80 Z701 80),Z5188,(R u80 Z701 80),(R u80 Z701 80)⟩,⟨(R u85 Z1493 85),Z5974,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2652,(R Z6899 u119 119),Z2652,Z2652⟩,⟨Z3861,Z7845,Z3861,Z3861⟩⟩,⟨⟨Z921,Z5414,Z921,Z921⟩,⟨Z1628,Z6158,Z1628,Z1628⟩,⟨(R Z2828 u183 183),Z7065,(R Z2828 u183 183),(R Z2828 u183 183)⟩,Z4540⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4823 u8 8) u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u85 Z1126 85),Z5680,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R (R u44 (R (R Z2247 u36 36) u42 42) 44) u172 172),Z6657,(R (R u44 (R (R Z2247 u36 36) u42 42) 44) u172 172),(R (R u44 (R (R Z2247 u36 36) u42 42) 44) u172 172)⟩,⟨(R u121 Z3137 121),Z7387,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u10 Z460 10),(R (R Z5012 u36 36) u42 42),(R u10 Z460 10),(R u10 Z460 10)⟩,⟨Z1351,(R Z5813 u42 42),Z1351,Z1351⟩,⟨(R u44 Z2436 44),Z6801,(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3284,Z7679,Z3284,Z3284⟩⟩,⟨⟨(R u80 Z753 80),Z5337,(R u80 Z753 80),(R u80 Z753 80)⟩,⟨Z1515,Z6014,Z1515,Z1515⟩,⟨Z2685,Z6954,Z2685,Z2685⟩,(R (R (R Z4012 u8 8) u36 36) u72 72)⟩,⟨⟨(R u91 Z964 91),(R Z5467 u36 36),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z6286 u119 119),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2898,Z7114,Z2898,Z2898⟩,(R Z4612 u42 42)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4857 u8 8) u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1147,Z5736,Z1147,Z1147⟩,⟨Z2329,(R Z6696 u119 119),Z2329,Z2329⟩,⟨Z3192,(R Z7510 u119 119),Z3192,Z3192⟩⟩,⟨⟨(R u91 Z558 91),Z5076,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1388 91),Z5850,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u121 Z2519 121),Z6835,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3310,Z7720,Z3310,Z3310⟩⟩,⟨⟨(R u80 Z810 80),Z5368,(R u80 Z810 80),(R u80 Z810 80)⟩,⟨Z1539,Z6040,Z1539,Z1539⟩,⟨(R u101 Z2732 101),Z6988,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z4128⟩,⟨⟨Z1013,Z5503,Z1013,Z1013⟩,⟨(R (R Z1868 u98 98) u108 108),Z6390,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R u121 Z2937 121),Z7159,(R u121 Z2937 121),(R u121 Z2937 121)⟩,Z4700⟩⟩,⟨⟨⟨(R Z190 u72 72),(R (R Z4876 u8 8) u72 72),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1212,(R Z5762 u36 36),Z1212,Z1212⟩,⟨Z2368,Z6722,Z2368,Z2368⟩,⟨Z3210,Z7554,Z3210,Z3210⟩⟩,⟨⟨(R Z668 u69 69),Z5132,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1424 91),Z5874,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2590 u98 98),Z6877,(R Z2590 u98 98),(R Z2590 u98 98)⟩,⟨Z3575,(R Z7785 u119 119),Z3575,Z3575⟩⟩,⟨⟨Z883,Z5392,Z883,Z883⟩,⟨(R u27 Z1570 27),(R Z6096 u119 119),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2783,Z7028,Z2783,Z2783⟩,Z4380⟩,⟨⟨Z1035,(R Z5548 u36 36),Z1035,Z1035⟩,⟨(R u104 (R (R (R Z2059 u72 72) u102 102) u103 103) 104),Z6476,(R u104 (R (R (R Z2059 u72 72) u102 102) u103 103) 104),(R u104 (R (R (R Z2059 u72 72) u102 102) u103 103) 104)⟩,⟨(R u121 Z2976 121),Z7311,(R u121 Z2976 121),(R u121 Z2976 121)⟩,(R (R Z4777 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4806 u8 8) u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1108,Z5640,Z1108,Z1108⟩,⟨Z2214,Z6529,Z2214,Z2214⟩,⟨Z3093,(R Z7351 u119 119),Z3093,Z3093⟩⟩,⟨⟨(R (R Z324 u8 8) u135 135),Z4944,(R (R Z324 u8 8) u135 135),(R (R Z324 u8 8) u135 135)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5793 u42 42),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2414,Z6768,Z2414,Z2414⟩,⟨Z3272,Z7654,Z3272,Z3272⟩⟩,⟨⟨(R u80 Z711 80),(R Z5199 u42 42),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨Z1502,Z5982,Z1502,Z1502⟩,⟨Z2660,Z6921,Z2660,Z2660⟩,⟨Z3875,(R Z7849 u119 119),Z3875,Z3875⟩⟩,⟨⟨Z926,Z5425,Z926,Z926⟩,⟨(R u80 Z1642 80),Z6166,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2859,Z7084,Z2859,Z2859⟩,(R (R Z4553 u36 36) u42 42)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z4829 u8 8) u42 42) u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u85 Z1130 85),Z5703,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u37 Z2285 37),Z6662,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z3144 121),Z7391,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R (R (R u10 (R Z484 u2 2) 10) u42 42) u138 138),(R Z5021 u42 42),(R (R (R u10 (R Z484 u2 2) 10) u42 42) u138 138),(R (R (R u10 (R Z484 u2 2) 10) u42 42) u138 138)⟩,⟨(R Z1357 u74 74),Z5820,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R u104 Z2463 104),Z6805,(R u104 Z2463 104),(R u104 Z2463 104)⟩,⟨Z3294,(R Z7683 u119 119),Z3294,Z3294⟩⟩,⟨⟨(R u80 Z758 80),Z5344,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1519,Z6019,Z1519,Z1519⟩,⟨Z2690,Z6958,Z2690,Z2690⟩,(R (R Z4028 u8 8) u72 72)⟩,⟨⟨(R u91 Z977 91),(R Z5475 u42 42),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R (R (R Z1788 u33 33) u36 36) u163 163),Z6355,(R (R (R Z1788 u33 33) u36 36) u163 163),(R (R (R Z1788 u33 33) u36 36) u163 163)⟩,⟨(R u104 Z2902 104),Z7119,(R u104 Z2902 104),(R u104 Z2902 104)⟩,Z4636⟩⟩,⟨⟨⟨Z141,(R (R (R Z4862 u8 8) u36 36) u72 72),Z141,Z141⟩,⟨(R Z1170 u21 21),Z5746,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨Z2345,Z6700,Z2345,Z2345⟩,⟨Z3198,Z7518,Z3198,Z3198⟩⟩,⟨⟨(R u80 Z608 80),Z5083,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨(R u91 Z1392 91),Z5854,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2541,Z6850,Z2541,Z2541⟩,⟨Z3316,Z7724,Z3316,Z3316⟩⟩,⟨⟨(R u80 Z819 80),(R Z5376 u36 36),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨Z1545,Z6058,Z1545,Z1545⟩,⟨(R u101 (R u85 Z2746 85) 101),Z7003,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩,Z4176⟩,⟨⟨Z1021,Z5510,Z1021,Z1021⟩,⟨(R u101 Z1898 101),(R Z6396 u119 119),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u121 Z2941 121),Z7163,(R u121 Z2941 121),(R u121 Z2941 121)⟩,Z4720⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R (R Z4886 u8 8) u72 72),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R (R Z1226 u8 8) u152 152),(R Z5772 u36 36),(R (R Z1226 u8 8) u152 152),(R (R Z1226 u8 8) u152 152)⟩,⟨(R Z2379 u102 102),Z6728,(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨Z3233,Z7558,Z3233,Z3233⟩⟩,⟨⟨(R u10 Z676 10),(R Z5159 u42 42),(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u91 Z1428 91),Z5918,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2594,(R Z6881 u119 119),Z2594,Z2594⟩,⟨Z3595,Z7791,Z3595,Z3595⟩⟩,⟨⟨Z898,Z5401,Z898,Z898⟩,⟨(R u91 Z1584 91),Z6114,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2794,(R Z7032 u119 119),Z2794,Z2794⟩,(R Z4436 u42 42)⟩,⟨⟨Z1039,Z5587,Z1039,Z1039⟩,⟨(R (R (R Z2086 u33 33) u42 42) u169 169),Z6482,(R (R (R Z2086 u33 33) u42 42) u169 169),(R (R (R Z2086 u33 33) u42 42) u169 169)⟩,⟨(R u121 Z2980 121),Z7317,(R u121 Z2980 121),(R u121 Z2980 121)⟩,(R (R Z4784 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4811 u8 8) u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1112,Z5648,Z1112,Z1112⟩,⟨(R Z2221 u108 108),Z6580,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R Z3101 u108 108),Z7366,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R (R (R Z349 u69 69) u72 72) u103 103),(R Z4957 u42 42),(R (R (R Z349 u69 69) u72 72) u103 103),(R (R (R Z349 u69 69) u72 72) u103 103)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5799 u42 42),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2424,Z6775,Z2424,Z2424⟩,⟨Z3276,(R Z7658 u119 119),Z3276,Z3276⟩⟩,⟨⟨(R Z722 u74 74),Z5320,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1506,Z5986,Z1506,Z1506⟩,⟨(R (R Z2670 u36 36) u180 180),Z6928,(R (R Z2670 u36 36) u180 180),(R (R Z2670 u36 36) u180 180)⟩,Z3886⟩,⟨⟨Z931,Z5440,Z931,Z931⟩,⟨Z1647,Z6246,Z1647,Z1647⟩,⟨Z2864,Z7091,Z2864,Z2864⟩,(R Z4580 u36 36)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4842 u8 8) u72 72),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1134,(R Z5718 u42 42),Z1134,Z1134⟩,⟨(R u101 Z2310 101),Z6672,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3172,(R Z7395 u119 119),Z3172,Z3172⟩⟩,⟨⟨(R u91 Z541 91),(R Z5026 u42 42),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1379 91),Z5831,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u104 (R u80 Z2470 80) 104),Z6824,(R u104 (R u80 Z2470 80) 104),(R u104 (R u80 Z2470 80) 104)⟩,⟨Z3301,Z7699,Z3301,Z3301⟩⟩,⟨⟨Z766,Z5350,Z766,Z766⟩,⟨Z1528,(R Z6024 u119 119),Z1528,Z1528⟩,⟨Z2695,Z6977,Z2695,Z2695⟩,(R (R Z4048 u8 8) u72 72)⟩,⟨⟨Z985,Z5488,Z985,Z985⟩,⟨(R Z1813 u103 103),Z6366,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R Z2907 u119 119),Z7125,(R Z2907 u119 119),(R Z2907 u119 119)⟩,Z4656⟩⟩,⟨⟨⟨(R (R (R Z165 u2 2) u36 36) u132 132),(R (R (R Z4868 u8 8) u42 42) u72 72),(R (R (R Z165 u2 2) u36 36) u132 132),(R (R (R Z165 u2 2) u36 36) u132 132)⟩,⟨Z1180,Z5751,Z1180,Z1180⟩,⟨(R (R (R Z2354 u38 38) u42 42) u174 174),Z6706,(R (R (R Z2354 u38 38) u42 42) u174 174),(R (R (R Z2354 u38 38) u42 42) u174 174)⟩,⟨Z3202,Z7533,Z3202,Z3202⟩⟩,⟨⟨(R Z640 u141 141),Z5090,(R Z640 u141 141),(R Z640 u141 141)⟩,⟨(R u27 Z1398 27),Z5862,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u34 Z2560 34),Z6869,(R u34 Z2560 34),(R u34 Z2560 34)⟩,⟨Z3512,(R Z7728 u119 119),Z3512,Z3512⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),(R Z5381 u36 36),(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨Z1550,Z6080,Z1550,Z1550⟩,⟨Z2771,(R Z7007 u119 119),Z2771,Z2771⟩,Z4244⟩,⟨⟨Z1027,Z5521,Z1027,Z1027⟩,⟨(R u37 Z1969 37),Z6452,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u121 Z2945 121),Z7167,(R u121 Z2945 121),(R u121 Z2945 121)⟩,(R (R (R Z4742 u8 8) u42 42) u72 72)⟩⟩,⟨⟨⟨(R (R (R (R Z270 u2 2) u8 8) u38 38) u134 134),(R (R Z4891 u8 8) u72 72),(R (R (R (R Z270 u2 2) u8 8) u38 38) u134 134),(R (R (R (R Z270 u2 2) u8 8) u38 38) u134 134)⟩,⟨Z1232,(R Z5777 u36 36),Z1232,Z1232⟩,⟨Z2388,Z6734,Z2388,Z2388⟩,⟨(R Z3259 u119 119),(R Z7562 u119 119),(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩,⟨⟨Z680,Z5176,Z680,Z680⟩,⟨Z1447,Z5955,Z1447,Z1447⟩,⟨(R Z2642 u119 119),Z6887,(R Z2642 u119 119),(R Z2642 u119 119)⟩,⟨Z3619,Z7834,Z3619,Z3619⟩⟩,⟨⟨(R (R Z908 u2 2) u146 146),Z5405,(R (R Z908 u2 2) u146 146),(R (R Z908 u2 2) u146 146)⟩,⟨(R u91 Z1591 91),Z6125,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2803 u102 102),(R Z7036 u119 119),(R Z2803 u102 102),(R Z2803 u102 102)⟩,Z4468⟩,⟨⟨(R u85 Z1070 85),Z5602,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u121 Z2102 121),Z6500,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7334,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩,(R (R (R Z4789 u8 8) u36 36) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R (R Z4816 u8 8) u36 36) u72 72),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u85 Z1122 85),Z5661,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u44 Z2233 44),Z6590,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u57 Z3112 57),Z7383,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),(R Z5003 u42 42),(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨(R u10 Z1324 10),(R Z5805 u42 42),(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨(R Z2432 u103 103),Z6794,(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨Z3280,Z7675,Z3280,Z3280⟩⟩,⟨⟨Z744,Z5326,Z744,Z744⟩,⟨Z1511,Z6005,Z1511,Z1511⟩,⟨Z2678,Z6947,Z2678,Z2678⟩,(R (R Z3988 u8 8) u72 72)⟩,⟨⟨Z935,Z5452,Z935,Z935⟩,⟨(R u80 Z1652 80),Z6276,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨Z2872,Z7107,Z2872,Z2872⟩,(R Z4596 u42 42)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4853 u8 8) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1138,Z5727,Z1138,Z1138⟩,⟨(R u101 Z2317 101),Z6686,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3181,Z7506,Z3181,Z3181⟩⟩,⟨⟨(R u91 Z550 91),Z5041,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1383 91),Z5844,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u80 Z2477 80),Z6828,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3305,(R Z7703 u119 119),Z3305,Z3305⟩⟩,⟨⟨(R u80 Z804 80),Z5360,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1533,Z6030,Z1533,Z1533⟩,⟨Z2700,Z6981,Z2700,Z2700⟩,Z4096⟩,⟨⟨Z1004,Z5496,Z1004,Z1004⟩,⟨(R u104 Z1850 104),Z6382,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u121 Z2932 121),Z7140,(R u121 Z2932 121),(R u121 Z2932 121)⟩,Z4668⟩⟩,⟨⟨⟨Z182,(R (R (R Z4872 u8 8) u42 42) u72 72),Z182,Z182⟩,⟨(R Z1199 u119 119),(R (R Z5757 u36 36) u42 42),(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z2361,Z6715,Z2361,Z2361⟩,⟨Z3206,(R Z7537 u119 119),Z3206,Z3206⟩⟩,⟨⟨Z654,Z5116,Z654,Z654⟩,⟨(R u27 Z1404 27),Z5867,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2580,Z6873,Z2580,Z2580⟩,⟨Z3564,(R Z7732 u119 119),Z3564,Z3564⟩⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R Z5386 u42 42),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u27 Z1559 27),Z6088,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R (R Z2778 u38 38) u182 182),Z7024,(R (R Z2778 u38 38) u182 182),(R (R Z2778 u38 38) u182 182)⟩,Z4300⟩,⟨⟨Z1031,Z5540,Z1031,Z1031⟩,⟨(R u37 Z1973 37),Z6469,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u57 Z2953 57),Z7171,(R u57 Z2953 57),(R u57 Z2953 57)⟩,(R (R Z4765 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),(R (R Z4899 u8 8) u72 72),(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨Z1242,(R Z5783 u36 36),Z1242,Z1242⟩,⟨Z2398,Z6742,Z2398,Z2398⟩,⟨Z3264,(R Z7566 u119 119),Z3264,Z3264⟩⟩,⟨⟨(R u10 Z690 10),Z5181,(R u10 Z690 10),(R u10 Z690 10)⟩,⟨Z1476,Z5959,Z1476,Z1476⟩,⟨Z2647,Z6895,Z2647,Z2647⟩,⟨Z3835,(R Z7838 u119 119),Z3835,Z3835⟩⟩,⟨⟨Z913,Z5409,Z913,Z913⟩,⟨(R u91 Z1598 91),Z6146,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2815,Z7059,Z2815,Z2815⟩,(R Z4516 u36 36)⟩,⟨⟨(R u85 (R Z1089 u69 69) 85),Z5607,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R (R (R Z2165 u74 74) u98 98) u108 108),Z6513,(R (R (R Z2165 u74 74) u98 98) u108 108),(R (R (R Z2165 u74 74) u98 98) u108 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7340,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩,(R (R Z4793 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4798 u8 8) u72 72),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1095,Z5631,Z1095,Z1095⟩,⟨(R u44 Z2171 44),(R Z6525 u119 119),(R u44 Z2171 44),(R u44 Z2171 44)⟩,⟨(R u44 Z3069 44),Z7348,(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨(R (R Z321 u8 8) u135 135),Z4939,(R (R Z321 u8 8) u135 135),(R (R Z321 u8 8) u135 135)⟩,⟨(R Z1253 u72 72),(R Z5790 u42 42),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R Z2407 u175 175),Z6747,(R Z2407 u175 175),(R Z2407 u175 175)⟩,⟨Z3269,Z7640,Z3269,Z3269⟩⟩,⟨⟨Z705,Z5190,Z705,Z705⟩,⟨Z1496,Z5975,Z1496,Z1496⟩,⟨Z2654,Z6900,Z2654,Z2654⟩,⟨Z3864,(R Z7846 u119 119),Z3864,Z3864⟩⟩,⟨⟨Z922,Z5415,Z922,Z922⟩,⟨(R Z1629 u16 16),Z6160,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R Z2829 u183 183),(R Z7066 u119 119),(R Z2829 u183 183),(R Z2829 u183 183)⟩,Z4544⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u98 98),(R (R Z4825 u8 8) u72 72),(R (R Z87 u74 74) u98 98),(R (R Z87 u74 74) u98 98)⟩,⟨(R u85 Z1127 85),Z5691,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R (R u44 (R (R Z2249 u36 36) u42 42) 44) u172 172),Z6658,(R (R u44 (R (R Z2249 u36 36) u42 42) 44) u172 172),(R (R u44 (R (R Z2249 u36 36) u42 42) 44) u172 172)⟩,⟨(R u121 Z3138 121),Z7388,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u10 Z471 10),(R Z5013 u36 36),(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R Z1354 u74 74),(R Z5814 u42 42),(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨Z2438,Z6802,Z2438,Z2438⟩,⟨(R Z3288 u192 192),(R Z7680 u119 119),(R Z3288 u192 192),(R Z3288 u192 192)⟩⟩,⟨⟨(R u80 Z754 80),Z5338,(R u80 Z754 80),(R u80 Z754 80)⟩,⟨Z1516,Z6016,Z1516,Z1516⟩,⟨Z2686,Z6955,Z2686,Z2686⟩,(R (R (R Z4016 u8 8) u42 42) u72 72)⟩,⟨⟨(R u91 Z967 91),(R Z5468 u36 36),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1765,(R Z6288 u119 119),Z1765,Z1765⟩,⟨(R u104 Z2899 104),Z7115,(R u104 Z2899 104),(R u104 Z2899 104)⟩,(R Z4616 u42 42)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4858 u8 8) u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1148,Z5737,Z1148,Z1148⟩,⟨Z2332,Z6697,Z2332,Z2332⟩,⟨Z3193,Z7513,Z3193,Z3193⟩⟩,⟨⟨Z565,Z5077,Z565,Z565⟩,⟨(R u91 Z1389 91),Z5851,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u121 Z2525 121),Z6836,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3313,(R Z7721 u119 119),Z3313,Z3313⟩⟩,⟨⟨(R u80 Z813 80),Z5370,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨Z1540,Z6046,Z1540,Z1540⟩,⟨(R u101 Z2734 101),Z6989,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z4140⟩,⟨⟨Z1016,Z5505,Z1016,Z1016⟩,⟨(R u37 Z1879 37),Z6392,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u121 Z2938 121),Z7160,(R u121 Z2938 121),(R u121 Z2938 121)⟩,Z4704⟩⟩,⟨⟨⟨(R Z192 u72 72),(R (R Z4882 u8 8) u72 72),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1214,(R Z5765 u36 36),Z1214,Z1214⟩,⟨Z2374,Z6725,Z2374,Z2374⟩,⟨Z3211,(R Z7555 u119 119),Z3211,Z3211⟩⟩,⟨⟨(R Z669 u69 69),Z5136,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1425 91),Z5882,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R Z2591 u98 98),Z6878,(R Z2591 u98 98),(R Z2591 u98 98)⟩,⟨Z3579,Z7786,Z3579,Z3579⟩⟩,⟨⟨Z884,Z5397,Z884,Z884⟩,⟨(R u27 Z1571 27),Z6098,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2784,(R Z7029 u119 119),Z2784,Z2784⟩,Z4408⟩,⟨⟨Z1036,Z5578,Z1036,Z1036⟩,⟨(R u104 (R (R (R Z2060 u72 72) u102 102) u103 103) 104),Z6477,(R u104 (R (R (R Z2060 u72 72) u102 102) u103 103) 104),(R u104 (R (R (R Z2060 u72 72) u102 102) u103 103) 104)⟩,⟨(R u121 Z2977 121),Z7314,(R u121 Z2977 121),(R u121 Z2977 121)⟩,(R (R Z4781 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4808 u8 8) u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1109,Z5641,Z1109,Z1109⟩,⟨(R Z2217 u108 108),Z6531,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨Z3096,Z7352,Z3096,Z3096⟩⟩,⟨⟨(R Z326 u135 135),Z4945,(R Z326 u135 135),(R Z326 u135 135)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5794 u42 42),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2415,Z6770,Z2415,Z2415⟩,⟨Z3273,Z7655,Z3273,Z3273⟩⟩,⟨⟨(R u80 Z712 80),Z5206,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨Z1503,Z5983,Z1503,Z1503⟩,⟨Z2662,Z6923,Z2662,Z2662⟩,⟨Z3879,(R Z7851 u119 119),Z3879,Z3879⟩⟩,⟨⟨Z928,Z5431,Z928,Z928⟩,⟨(R u80 Z1644 80),Z6167,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2860,Z7086,Z2860,Z2860⟩,(R (R Z4556 u36 36) u42 42)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4836 u8 8) u72 72),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u85 Z1131 85),(R (R Z5708 u36 36) u42 42),(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u37 Z2291 37),Z6664,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z3150 121),Z7392,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R (R (R u10 (R Z485 u2 2) 10) u42 42) u138 138),(R Z5022 u42 42),(R (R (R u10 (R Z485 u2 2) 10) u42 42) u138 138),(R (R (R u10 (R Z485 u2 2) 10) u42 42) u138 138)⟩,⟨(R Z1358 u74 74),Z5822,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨Z2464,Z6818,Z2464,Z2464⟩,⟨Z3295,Z7684,Z3295,Z3295⟩⟩,⟨⟨(R u80 Z759 80),Z5345,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨Z1520,Z6020,Z1520,Z1520⟩,⟨Z2691,Z6971,Z2691,Z2691⟩,(R (R Z4036 u8 8) u72 72)⟩,⟨⟨(R u91 Z979 91),(R Z5478 u42 42),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1799,Z6357,Z1799,Z1799⟩,⟨Z2903,Z7122,Z2903,Z2903⟩,Z4640⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u8 8) u132 132),(R (R (R Z4863 u8 8) u36 36) u72 72),(R (R (R Z162 u2 2) u8 8) u132 132),(R (R (R Z162 u2 2) u8 8) u132 132)⟩,⟨(R u85 Z1175 85),Z5747,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R (R (R Z2350 u38 38) u42 42) u174 174),(R Z6701 u119 119),(R (R (R Z2350 u38 38) u42 42) u174 174),(R (R (R Z2350 u38 38) u42 42) u174 174)⟩,⟨Z3199,Z7519,Z3199,Z3199⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z5085,(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨(R u91 Z1393 91),Z5857,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u34 Z2553 34),Z6851,(R u34 Z2553 34),(R u34 Z2553 34)⟩,⟨Z3341,(R Z7725 u119 119),Z3341,Z3341⟩⟩,⟨⟨(R u80 Z822 80),(R Z5377 u36 36),(R u80 Z822 80),(R u80 Z822 80)⟩,⟨Z1547,Z6066,Z1547,Z1547⟩,⟨Z2753,Z7004,Z2753,Z2753⟩,Z4180⟩,⟨⟨Z1022,Z5513,Z1022,Z1022⟩,⟨(R u101 Z1899 101),Z6398,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u121 Z2942 121),Z7164,(R u121 Z2942 121),(R u121 Z2942 121)⟩,Z4724⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R (R Z4888 u8 8) u72 72),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1228,(R Z5774 u36 36),Z1228,Z1228⟩,⟨(R Z2380 u102 102),(R Z6729 u119 119),(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3234,(R Z7559 u119 119),Z3234,Z3234⟩⟩,⟨⟨(R u10 Z677 10),(R Z5164 u42 42),(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R u91 Z1429 91),(R Z5946 u119 119),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2600,Z6882,Z2600,Z2600⟩,⟨Z3596,(R Z7792 u119 119),Z3596,Z3596⟩⟩,⟨⟨Z901,Z5402,Z901,Z901⟩,⟨(R u91 Z1585 91),Z6121,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2797,Z7033,Z2797,Z2797⟩,Z4444⟩,⟨⟨Z1040,Z5591,Z1040,Z1040⟩,⟨(R u121 Z2093 121),(R Z6486 u119 119),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2981 121),(R Z7318 u119 119),(R u121 Z2981 121),(R u121 Z2981 121)⟩,(R (R Z4786 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4812 u8 8) u72 72),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1113,Z5656,Z1113,Z1113⟩,⟨Z2222,Z6582,Z2222,Z2222⟩,⟨(R Z3102 u108 108),Z7367,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R (R (R Z350 u69 69) u72 72) u103 103),Z4960,(R (R (R Z350 u69 69) u72 72) u103 103),(R (R (R Z350 u69 69) u72 72) u103 103)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5800 u42 42),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2427,Z6776,Z2427,Z2427⟩,⟨Z3277,Z7659,Z3277,Z3277⟩⟩,⟨⟨Z724,Z5321,Z724,Z724⟩,⟨Z1507,Z5993,Z1507,Z1507⟩,⟨(R (R Z2671 u36 36) u180 180),Z6929,(R (R Z2671 u36 36) u180 180),(R (R Z2671 u36 36) u180 180)⟩,(R (R Z3976 u8 8) u72 72)⟩,⟨⟨Z932,Z5441,Z932,Z932⟩,⟨(R u80 Z1648 80),Z6249,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨Z2866,Z7092,Z2866,Z2866⟩,(R Z4584 u36 36)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4846 u8 8) u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1135,(R Z5721 u42 42),Z1135,Z1135⟩,⟨(R u101 Z2311 101),Z6676,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3173,(R Z7397 u119 119),Z3173,Z3173⟩⟩,⟨⟨(R u91 Z544 91),(R Z5027 u42 42),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1380 91),Z5834,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u80 Z2471 80),Z6825,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3302,Z7700,Z3302,Z3302⟩⟩,⟨⟨Z768,Z5352,Z768,Z768⟩,⟨Z1529,Z6026,Z1529,Z1529⟩,⟨Z2697,Z6978,Z2697,Z2697⟩,Z4080⟩,⟨⟨Z989,Z5489,Z989,Z989⟩,⟨(R Z1814 u103 103),Z6368,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u57 Z2929 57),(R Z7126 u119 119),(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z4657⟩⟩,⟨⟨⟨(R (R (R (R Z167 u2 2) u8 8) u36 36) u132 132),(R (R (R Z4869 u8 8) u42 42) u72 72),(R (R (R (R Z167 u2 2) u8 8) u36 36) u132 132),(R (R (R (R Z167 u2 2) u8 8) u36 36) u132 132)⟩,⟨Z1182,Z5752,Z1182,Z1182⟩,⟨(R (R (R Z2355 u38 38) u42 42) u174 174),(R Z6710 u119 119),(R (R (R Z2355 u38 38) u42 42) u174 174),(R (R (R Z2355 u38 38) u42 42) u174 174)⟩,⟨Z3203,Z7534,Z3203,Z3203⟩⟩,⟨⟨(R Z643 u141 141),Z5091,(R Z643 u141 141),(R Z643 u141 141)⟩,⟨(R u27 Z1399 27),Z5863,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2568,Z6870,Z2568,Z2568⟩,⟨Z3515,Z7729,Z3515,Z3515⟩⟩,⟨⟨(R u80 (R Z828 u72 72) 80),(R Z5382 u42 42),(R u80 (R Z828 u72 72) 80),(R u80 (R Z828 u72 72) 80)⟩,⟨Z1551,Z6082,Z1551,Z1551⟩,⟨(R (R Z2774 u38 38) u182 182),Z7008,(R (R Z2774 u38 38) u182 182),(R (R Z2774 u38 38) u182 182)⟩,Z4252⟩,⟨⟨Z1028,Z5529,Z1028,Z1028⟩,⟨(R u37 Z1970 37),Z6457,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2946,(R Z7168 u119 119),Z2946,Z2946⟩,(R (R Z4752 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u38 38) u134 134),(R (R Z4892 u8 8) u72 72),(R (R (R Z272 u2 2) u38 38) u134 134),(R (R (R Z272 u2 2) u38 38) u134 134)⟩,⟨Z1234,(R Z5778 u36 36),Z1234,Z1234⟩,⟨Z2389,Z6736,Z2389,Z2389⟩,⟨Z3260,Z7563,Z3260,Z3260⟩⟩,⟨⟨Z681,Z5177,Z681,Z681⟩,⟨(R Z1469 u21 21),Z5956,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2644,Z6889,Z2644,Z2644⟩,⟨Z3620,(R Z7835 u119 119),Z3620,Z3620⟩⟩,⟨⟨(R (R Z909 u2 2) u146 146),Z5406,(R (R Z909 u2 2) u146 146),(R (R Z909 u2 2) u146 146)⟩,⟨(R u91 Z1592 91),Z6126,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2804 u102 102),Z7054,(R Z2804 u102 102),(R Z2804 u102 102)⟩,Z4500⟩,⟨⟨(R u85 Z1072 85),Z5604,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R u121 Z2106 121),Z6509,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7337,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩,(R (R (R Z4790 u8 8) u42 42) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R (R Z4817 u8 8) u42 42) u72 72),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u85 Z1123 85),Z5662,(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R u44 Z2242 44),Z6592,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u57 Z3118 57),Z7384,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u65 Z443 65),Z5005,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1329,(R Z5807 u42 42),Z1329,Z1329⟩,⟨(R Z2433 u103 103),Z6795,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3281,(R Z7676 u119 119),Z3281,Z3281⟩⟩,⟨⟨(R Z747 u16 16),Z5327,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1512,Z6008,Z1512,Z1512⟩,⟨Z2679,Z6948,Z2679,Z2679⟩,(R (R Z4000 u8 8) u72 72)⟩,⟨⟨(R u27 Z941 27),Z5458,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1654,Z6280,Z1654,Z1654⟩,⟨Z2874,Z7109,Z2874,Z2874⟩,(R Z4597 u42 42)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4854 u8 8) u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1139,Z5732,Z1139,Z1139⟩,⟨(R u101 Z2320 101),Z6688,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3183,Z7507,Z3183,Z3183⟩⟩,⟨⟨(R u91 Z554 91),Z5056,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1384 91),Z5847,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u104 (R u80 Z2481 80) 104),Z6830,(R u104 (R u80 Z2481 80) 104),(R u104 (R u80 Z2481 80) 104)⟩,⟨Z3306,Z7704,Z3306,Z3306⟩⟩,⟨⟨(R u80 Z806 80),Z5361,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1536,Z6031,Z1536,Z1536⟩,⟨(R u37 Z2703 37),Z6983,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z4104⟩,⟨⟨Z1005,Z5498,Z1005,Z1005⟩,⟨(R u104 Z1851 104),Z6384,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u121 Z2933 121),Z7142,(R u121 Z2933 121),(R u121 Z2933 121)⟩,Z4672⟩⟩,⟨⟨⟨Z187,(R (R (R Z4873 u8 8) u42 42) u72 72),Z187,Z187⟩,⟨Z1201,(R (R Z5758 u36 36) u42 42),Z1201,Z1201⟩,⟨Z2362,Z6717,Z2362,Z2362⟩,⟨Z3207,Z7538,Z3207,Z3207⟩⟩,⟨⟨Z660,Z5121,Z660,Z660⟩,⟨(R u91 Z1421 91),Z5869,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2585,Z6874,Z2585,Z2585⟩,⟨Z3568,Z7782,Z3568,Z3568⟩⟩,⟨⟨(R u65 Z866 65),(R Z5387 u42 42),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u27 Z1560 27),Z6090,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R (R Z2779 u38 38) u182 182),(R Z7025 u119 119),(R (R Z2779 u38 38) u182 182),(R (R Z2779 u38 38) u182 182)⟩,Z4304⟩,⟨⟨Z1032,(R Z5545 u36 36),Z1032,Z1032⟩,⟨(R u37 Z1974 37),Z6470,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2973 121),(R Z7172 u119 119),(R u121 Z2973 121),(R u121 Z2973 121)⟩,(R (R Z4766 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),(R (R Z4900 u8 8) u72 72),(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨(R Z1248 u72 72),(R Z5784 u36 36),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2401,Z6743,Z2401,Z2401⟩,⟨Z3265,Z7634,Z3265,Z3265⟩⟩,⟨⟨Z691,Z5184,Z691,Z691⟩,⟨(R u85 Z1481 85),Z5966,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2648,Z6896,Z2648,Z2648⟩,⟨Z3841,Z7839,Z3841,Z3841⟩⟩,⟨⟨Z914,Z5410,Z914,Z914⟩,⟨Z1606,Z6148,Z1606,Z1606⟩,⟨Z2817,Z7062,Z2817,Z2817⟩,(R Z4520 u42 42)⟩,⟨⟨(R u85 (R Z1091 u69 69) 85),(R (R Z5608 u36 36) u42 42),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R (R (R Z2167 u74 74) u98 98) u108 108),Z6517,(R (R (R Z2167 u74 74) u98 98) u108 108),(R (R (R Z2167 u74 74) u98 98) u108 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7341 u119 119),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩,(R (R Z4794 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u33 33) u129 129),(R (R (R Z4804 u8 8) u42 42) u72 72),(R (R (R (R u1 Z18 1) u2 2) u33 33) u129 129),(R (R (R (R u1 Z18 1) u2 2) u33 33) u129 129)⟩,⟨Z1106,Z5632,Z1106,Z1106⟩,⟨(R u44 Z2175 44),(R Z6526 u119 119),(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u44 Z3072 44),Z7349,(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨(R (R Z322 u8 8) u135 135),Z4940,(R (R Z322 u8 8) u135 135),(R (R Z322 u8 8) u135 135)⟩,⟨Z1254,(R Z5791 u42 42),Z1254,Z1254⟩,⟨(R Z2408 u175 175),Z6765,(R Z2408 u175 175),(R Z2408 u175 175)⟩,⟨Z3270,(R Z7641 u119 119),Z3270,Z3270⟩⟩,⟨⟨Z706,Z5191,Z706,Z706⟩,⟨Z1500,Z5976,Z1500,Z1500⟩,⟨Z2656,Z6918,Z2656,Z2656⟩,⟨Z3873,Z7847,Z3873,Z3873⟩⟩,⟨⟨Z924,Z5417,Z924,Z924⟩,⟨(R u80 Z1635 80),(R Z6162 u119 119),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R Z2830 u183 183),Z7067,(R Z2830 u183 183),(R Z2830 u183 183)⟩,Z4548⟩⟩,⟨⟨⟨Z88,(R (R Z4826 u8 8) u72 72),Z88,Z88⟩,⟨(R u85 Z1128 85),Z5696,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨Z2276,Z6659,Z2276,Z2276⟩,⟨(R u121 Z3142 121),Z7389,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R (R (R u10 (R Z481 u2 2) 10) u42 42) u138 138),(R Z5014 u36 36),(R (R (R u10 (R Z481 u2 2) 10) u42 42) u138 138),(R (R (R u10 (R Z481 u2 2) 10) u42 42) u138 138)⟩,⟨Z1355,(R Z5816 u42 42),Z1355,Z1355⟩,⟨(R u44 Z2441 44),Z6803,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨(R Z3289 u192 192),Z7681,(R Z3289 u192 192),(R Z3289 u192 192)⟩⟩,⟨⟨(R u80 Z755 80),Z5340,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1517,Z6017,Z1517,Z1517⟩,⟨Z2688,Z6956,Z2688,Z2688⟩,(R (R Z4020 u8 8) u72 72)⟩,⟨⟨(R u91 Z971 91),(R Z5472 u36 36),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R (R (R Z1786 u33 33) u36 36) u163 163),Z6353,(R (R (R Z1786 u33 33) u36 36) u163 163),(R (R (R Z1786 u33 33) u36 36) u163 163)⟩,⟨Z2900,(R Z7116 u119 119),Z2900,Z2900⟩,Z4624⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R (R Z4859 u8 8) u36 36) u42 42) u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1158,Z5741,Z1158,Z1158⟩,⟨Z2333,Z6698,Z2333,Z2333⟩,⟨Z3194,Z7516,Z3194,Z3194⟩⟩,⟨⟨(R u44 (R u10 Z580 10) 44),(R Z5079 u42 42),(R u44 (R u10 Z580 10) 44),(R u44 (R u10 Z580 10) 44)⟩,⟨(R u91 Z1390 91),Z5852,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u121 Z2529 121),(R Z6837 u119 119),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3314,Z7722,Z3314,Z3314⟩⟩,⟨⟨(R u80 Z815 80),Z5371,(R u80 Z815 80),(R u80 Z815 80)⟩,⟨Z1541,Z6054,Z1541,Z1541⟩,⟨(R u101 (R u85 Z2736 85) 101),(R Z6990 u119 119),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩,Z4148⟩,⟨⟨Z1018,Z5507,Z1018,Z1018⟩,⟨(R u37 Z1885 37),(R Z6393 u119 119),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u121 Z2939 121),(R Z7161 u119 119),(R u121 Z2939 121),(R u121 Z2939 121)⟩,Z4712⟩⟩,⟨⟨⟨(R Z193 u72 72),(R (R Z4883 u8 8) u72 72),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R (R Z1224 u8 8) u152 152),(R Z5767 u36 36),(R (R Z1224 u8 8) u152 152),(R (R Z1224 u8 8) u152 152)⟩,⟨(R Z2376 u102 102),Z6726,(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨Z3219,Z7556,Z3219,Z3219⟩⟩,⟨⟨(R Z670 u69 69),Z5146,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1426 91),Z5890,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R Z2592 u98 98),(R Z6879 u119 119),(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨Z3589,Z7788,Z3589,Z3589⟩⟩,⟨⟨Z894,Z5398,Z894,Z894⟩,⟨(R u27 Z1572 27),Z6100,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2790,Z7030,Z2790,Z2790⟩,Z4412⟩,⟨⟨Z1037,Z5579,Z1037,Z1037⟩,⟨(R u104 (R (R (R Z2061 u72 72) u102 102) u103 103) 104),Z6478,(R u104 (R (R (R Z2061 u72 72) u102 102) u103 103) 104),(R u104 (R (R (R Z2061 u72 72) u102 102) u103 103) 104)⟩,⟨(R u121 Z2978 121),Z7315,(R u121 Z2978 121),(R u121 Z2978 121)⟩,(R (R Z4782 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4809 u8 8) u72 72),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1110,Z5642,Z1110,Z1110⟩,⟨(R Z2219 u108 108),Z6577,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R Z3099 u108 108),Z7364,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z343,Z4950,Z343,Z343⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5796 u42 42),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2418,Z6773,Z2418,Z2418⟩,⟨Z3274,Z7656,Z3274,Z3274⟩⟩,⟨⟨(R u80 Z713 80),(R Z5282 u42 42),(R u80 Z713 80),(R u80 Z713 80)⟩,⟨Z1504,Z5984,Z1504,Z1504⟩,⟨Z2665,Z6926,Z2665,Z2665⟩,Z3880⟩,⟨⟨Z929,Z5432,Z929,Z929⟩,⟨Z1645,Z6237,Z1645,Z1645⟩,⟨Z2861,Z7089,Z2861,Z2861⟩,(R Z4564 u36 36)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4838 u8 8) u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1132,(R Z5710 u36 36),Z1132,Z1132⟩,⟨(R u101 Z2304 101),(R Z6665 u119 119),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3155,(R Z7393 u119 119),Z3155,Z3155⟩⟩,⟨⟨(R u27 Z518 27),(R Z5023 u42 42),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1377 27),Z5829,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u80 Z2465 80),Z6820,(R u80 Z2465 80),(R u80 Z2465 80)⟩,⟨Z3297,(R Z7685 u119 119),Z3297,Z3297⟩⟩,⟨⟨(R u80 Z760 80),Z5346,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R Z1526 u158 158),(R Z6021 u119 119),(R Z1526 u158 158),(R Z1526 u158 158)⟩,⟨Z2692,Z6973,Z2692,Z2692⟩,(R (R Z4040 u8 8) u72 72)⟩,⟨⟨(R u91 Z980 91),(R Z5479 u42 42),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1811,Z6358,Z1811,Z1811⟩,⟨(R u104 Z2904 104),Z7123,(R u104 Z2904 104),(R u104 Z2904 104)⟩,Z4648⟩⟩,⟨⟨⟨(R (R (R (R Z163 u2 2) u8 8) u36 36) u132 132),(R (R (R Z4865 u8 8) u36 36) u72 72),(R (R (R (R Z163 u2 2) u8 8) u36 36) u132 132),(R (R (R (R Z163 u2 2) u8 8) u36 36) u132 132)⟩,⟨(R u85 Z1176 85),Z5748,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R (R (R Z2351 u38 38) u42 42) u174 174),(R Z6702 u119 119),(R (R (R Z2351 u38 38) u42 42) u174 174),(R (R (R Z2351 u38 38) u42 42) u174 174)⟩,⟨Z3200,(R Z7520 u119 119),Z3200,Z3200⟩⟩,⟨⟨Z618,Z5086,Z618,Z618⟩,⟨(R u27 Z1395 27),Z5860,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2554,Z6853,Z2554,Z2554⟩,⟨Z3465,Z7726,Z3465,Z3465⟩⟩,⟨⟨(R u80 (R Z824 u72 72) 80),(R Z5378 u36 36),(R u80 (R Z824 u72 72) 80),(R u80 (R Z824 u72 72) 80)⟩,⟨Z1548,Z6068,Z1548,Z1548⟩,⟨Z2762,Z7005,Z2762,Z2762⟩,Z4184⟩,⟨⟨Z1025,Z5518,Z1025,Z1025⟩,⟨(R u101 Z1901 101),Z6449,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u121 Z2943 121),(R Z7165 u119 119),(R u121 Z2943 121),(R u121 Z2943 121)⟩,Z4728⟩⟩,⟨⟨⟨Z247,(R (R Z4889 u8 8) u72 72),Z247,Z247⟩,⟨Z1229,(R Z5775 u36 36),Z1229,Z1229⟩,⟨(R Z2381 u102 102),Z6730,(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨Z3247,Z7560,Z3247,Z3247⟩⟩,⟨⟨(R u10 Z678 10),Z5165,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u91 Z1430 91),Z5953,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2601,(R Z6883 u119 119),Z2601,Z2601⟩,⟨Z3614,(R Z7794 u119 119),Z3614,Z3614⟩⟩,⟨⟨(R (R Z906 u2 2) u146 146),Z5403,(R (R Z906 u2 2) u146 146),(R (R Z906 u2 2) u146 146)⟩,⟨(R u91 Z1586 91),Z6122,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2800 u102 102),(R Z7034 u119 119),(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z4456⟩,⟨⟨Z1041,Z5594,Z1041,Z1041⟩,⟨(R u121 Z2096 121),Z6497,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2982 121),Z7319,(R u121 Z2982 121),(R u121 Z2982 121)⟩,(R (R Z4787 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4813 u8 8) u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1114,Z5659,Z1114,Z1114⟩,⟨(R u44 Z2229 44),Z6584,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R Z3103 u108 108),(R Z7368 u119 119),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R (R Z352 u69 69) u103 103),(R Z4982 u42 42),(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5803 u42 42),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2429 u103 103),(R Z6777 u119 119),(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨Z3278,Z7673,Z3278,Z3278⟩⟩,⟨⟨Z739,Z5324,Z739,Z739⟩,⟨Z1508,Z5994,Z1508,Z1508⟩,⟨(R (R Z2673 u36 36) u180 180),(R Z6930 u119 119),(R (R Z2673 u36 36) u180 180),(R (R Z2673 u36 36) u180 180)⟩,(R (R Z3980 u8 8) u72 72)⟩,⟨⟨Z933,Z5443,Z933,Z933⟩,⟨(R u80 Z1649 80),Z6269,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2868,(R Z7093 u119 119),Z2868,Z2868⟩,(R Z4588 u36 36)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4847 u8 8) u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1136,(R Z5723 u42 42),Z1136,Z1136⟩,⟨(R u101 Z2313 101),Z6678,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3174,Z7501,Z3174,Z3174⟩⟩,⟨⟨(R u91 Z546 91),Z5031,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1381 91),Z5840,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u104 Z2475 104),Z6826,(R u104 Z2475 104),(R u104 Z2475 104)⟩,⟨Z3303,Z7701,Z3303,Z3303⟩⟩,⟨⟨Z770,(R Z5354 u42 42),Z770,Z770⟩,⟨Z1530,Z6028,Z1530,Z1530⟩,⟨Z2698,Z6979,Z2698,Z2698⟩,(R Z4088 u42 42)⟩,⟨⟨Z1001,Z5494,Z1001,Z1001⟩,⟨Z1815,Z6377,Z1815,Z1815⟩,⟨(R u121 Z2930 121),Z7127,(R u121 Z2930 121),(R u121 Z2930 121)⟩,Z4660⟩⟩,⟨⟨⟨Z176,(R (R (R Z4870 u8 8) u42 42) u72 72),Z176,Z176⟩,⟨(R u85 Z1186 85),(R (R Z5754 u36 36) u42 42),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z2358,(R Z6712 u119 119),Z2358,Z2358⟩,⟨Z3204,Z7535,Z3204,Z3204⟩⟩,⟨⟨(R Z644 u141 141),(R Z5093 u42 42),(R Z644 u141 141),(R Z644 u141 141)⟩,⟨(R u27 Z1402 27),Z5865,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2574,Z6871,Z2574,Z2574⟩,⟨Z3539,(R Z7730 u119 119),Z3539,Z3539⟩⟩,⟨⟨(R u80 (R Z829 u72 72) 80),(R Z5383 u42 42),(R u80 (R Z829 u72 72) 80),(R u80 (R Z829 u72 72) 80)⟩,⟨Z1552,Z6084,Z1552,Z1552⟩,⟨(R (R Z2776 u38 38) u182 182),Z7022,(R (R Z2776 u38 38) u182 182),(R (R Z2776 u38 38) u182 182)⟩,Z4272⟩,⟨⟨Z1029,Z5530,Z1029,Z1029⟩,⟨(R u37 Z1971 37),Z6458,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u57 Z2947 57),Z7169,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R (R Z4759 u8 8) u42 42) u72 72)⟩⟩,⟨⟨⟨Z290,(R (R Z4893 u8 8) u72 72),Z290,Z290⟩,⟨Z1236,(R Z5779 u36 36),Z1236,Z1236⟩,⟨Z2392,Z6737,Z2392,Z2392⟩,⟨(R Z3262 u119 119),(R Z7564 u119 119),(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨(R u10 Z688 10),Z5178,(R u10 Z688 10),(R u10 Z688 10)⟩,⟨Z1470,Z5957,Z1470,Z1470⟩,⟨(R Z2645 u119 119),Z6890,(R Z2645 u119 119),(R Z2645 u119 119)⟩,⟨Z3763,Z7836,Z3763,Z3763⟩⟩,⟨⟨Z910,Z5407,Z910,Z910⟩,⟨(R u91 Z1596 91),Z6134,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2805 u102 102),Z7056,(R Z2805 u102 102),(R Z2805 u102 102)⟩,Z4504⟩,⟨⟨(R u85 Z1077 85),Z5605,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R u121 Z2109 121),Z6510,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7338,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩,(R (R Z4791 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R (R Z4819 u8 8) u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u85 Z1124 85),(R Z5674 u42 42),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R (R u44 (R (R Z2244 u36 36) u42 42) 44) u172 172),(R Z6594 u119 119),(R (R u44 (R (R Z2244 u36 36) u42 42) 44) u172 172),(R (R u44 (R (R Z2244 u36 36) u42 42) 44) u172 172)⟩,⟨(R u121 Z3132 121),Z7385,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u65 Z450 65),Z5010,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1344,(R Z5808 u42 42),Z1344,Z1344⟩,⟨(R Z2434 u103 103),Z6797,(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨Z3282,Z7677,Z3282,Z3282⟩⟩,⟨⟨(R u80 Z751 80),Z5329,(R u80 Z751 80),(R u80 Z751 80)⟩,⟨Z1513,Z6010,Z1513,Z1513⟩,⟨Z2680,Z6950,Z2680,Z2680⟩,(R (R Z4004 u8 8) u72 72)⟩,⟨⟨(R u27 Z945 27),Z5460,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6282,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2877,Z7112,Z2877,Z2877⟩,(R Z4600 u42 42)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4855 u8 8) u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1140,Z5734,Z1140,Z1140⟩,⟨(R u101 Z2322 101),Z6690,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3186,Z7508,Z3186,Z3186⟩⟩,⟨⟨(R u91 Z555 91),Z5073,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1385 91),Z5848,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u57 Z2499 57),Z6833,(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3307,Z7718,Z3307,Z3307⟩⟩,⟨⟨(R u80 Z807 80),Z5366,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨Z1537,Z6032,Z1537,Z1537⟩,⟨(R u37 Z2712 37),Z6986,(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z4108⟩,⟨⟨Z1008,Z5500,Z1008,Z1008⟩,⟨Z1854,Z6385,Z1854,Z1854⟩,⟨(R u121 Z2934 121),Z7144,(R u121 Z2934 121),(R u121 Z2934 121)⟩,Z4680⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (R (R Z4874 u8 8) u42 42) u72 72),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1202,(R (R Z5760 u36 36) u42 42),Z1202,Z1202⟩,⟨Z2365,Z6719,Z2365,Z2365⟩,⟨Z3208,Z7552,Z3208,Z3208⟩⟩,⟨⟨(R Z665 u69 69),Z5125,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1422 91),Z5870,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2588 u98 98),Z6875,(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨Z3572,Z7783,Z3572,Z3572⟩⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R Z5388 u42 42),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u27 Z1565 27),(R Z6093 u119 119),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2780,Z7026,Z2780,Z2780⟩,Z4308⟩,⟨⟨Z1033,(R Z5546 u36 36),Z1033,Z1033⟩,⟨(R u104 Z2054 104),Z6472,(R u104 Z2054 104),(R u104 Z2054 104)⟩,⟨(R u121 Z2974 121),Z7308,(R u121 Z2974 121),(R u121 Z2974 121)⟩,(R (R (R Z4775 u8 8) u42 42) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),(R (R Z4901 u8 8) u72 72),(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨(R Z1250 u72 72),(R Z5785 u36 36),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R Z2403 u175 175),Z6744,(R Z2403 u175 175),(R Z2403 u175 175)⟩,⟨Z3266,Z7637,Z3266,Z3266⟩⟩,⟨⟨(R u80 Z699 80),Z5185,(R u80 Z699 80),(R u80 Z699 80)⟩,⟨(R u85 Z1482 85),Z5968,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2649,Z6897,Z2649,Z2649⟩,⟨Z3858,(R Z7840 u119 119),Z3858,Z3858⟩⟩,⟨⟨Z918,Z5411,Z918,Z918⟩,⟨Z1621,Z6154,Z1621,Z1621⟩,⟨Z2824,Z7063,Z2824,Z2824⟩,Z4528⟩,⟨⟨(R u85 (R Z1092 u69 69) 85),(R Z5618 u42 42),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R (R Z2168 u74 74) u98 98),Z6518,(R (R Z2168 u74 74) u98 98),(R (R Z2168 u74 74) u98 98)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7342,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩,(R (R Z4795 u8 8) u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27606 ok27606)
